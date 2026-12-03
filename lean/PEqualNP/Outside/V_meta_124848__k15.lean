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
namespace PEqualNP.Outside.V_meta_124848__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def f8:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>f8 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,f8 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,f8 k (nu - 1) (insert z av))
def h6:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>h6 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,h6 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,h6 u (un - 1) (insert z av0) av)
def Hn (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def k9 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Hn bop uop isU A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def f4:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (k9 bop uop false s z s'/\f4 nu zs s') \/
   (0 < nu/\k9 bop uop true s z s'/\f4 (nu - 1) zs s')
variable {bop uop goal}
theorem B6 {k nu1 nu2:ℕ} {av:Finset α} (h:f8 bop uop goal k nu1 av) (hle:nu1 ≤ nu2) :
  f8 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hle)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail hle⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem R8 {k n nu1 nu2:ℕ} {av:Finset α} (h:f8 bop uop goal k nu1 av)
  (hle:k ≤ n) (hnu:nu1 ≤ nu2):f8 bop uop goal n nu2 av:=by
 have h1:f8 bop uop goal k nu2 av:=B6 h hnu
 induction hle with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem E5 {k nu:ℕ} {av1 av2:Finset α} (h:f8 bop uop goal k nu av1) (hsub:av1 ⊆ av2) :
  f8 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem Ai {u un:ℕ} {av0 av1 av2:Finset α}
  (h:h6 bop uop u un av0 av1) (hsub:av2 ⊆ av1):h6 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,ha,z,hz,ih tail⟩)
theorem Gk {u un m mn:ℕ} {av0 av:Finset α}
  (hr:h6 bop uop u un av0 av) (hb:f8 bop uop goal m mn av) :
  f8 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using B6 (E5 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
  . have hsub:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,hsub ▸ ih tail⟩)
theorem Fw {u un:ℕ} {av0 av:Finset α} (h:h6 bop uop u un av0 av) :
 h6 bop uop (u+1) un av0 av:=Or.inl h
theorem Fz {u un:ℕ} {av0 av:Finset α} (h:h6 bop uop u un av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  h6 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,x,hx,w,hw,ih tail⟩)
theorem Ga {u un:ℕ} {av0 av:Finset α} (h:h6 bop uop u un av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  h6 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . have heq:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [heq] using ih tail⟩)
theorem Fu {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:h6 bop uop u un av0 s) (hs:k9 bop uop isU s z s') :
  h6 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases hok with ⟨a,b,hab,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using Ai (Fz hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 | true =>
  rcases hok with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using Ai (Ga hr ha hz) (Finset.insert_subset_insert z hsub)
theorem Fv {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:f4 bop uop goal nu1 zs s) (hle:nu1 ≤ nu2) :
  f4 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
  . exact ⟨s',Or.inl ⟨hst,ih htl hle⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,hst,ih htl (by omega)⟩⟩
theorem Gi {k nu:ℕ} {av:Finset α} (h:f8 bop uop goal k nu av) :
  ∃ zs:List α,zs.length ≤ k/\∃ s ⊆ av,f4 bop uop goal nu zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,Fv htr (by omega)⟩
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
theorem Fo {nu:ℕ} {zs:List α} {s:Finset α} (h:f4 bop uop goal nu zs s) :
  f8 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hseq,rfl⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hseq,rfl⟩,htl⟩⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,E5 hb hsub⟩)
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,rfl,hz⟩
    exact Or.inr (Or.inr ⟨hpos,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,E5 hb hsub⟩)
theorem l4 {nu:ℕ} {zs:List α} {s:Finset α} (h:f4 bop uop goal nu zs s) :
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
theorem aA (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:f4 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
theorem aB (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:f4 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
theorem Ak (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:f4 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,hout,rfl,rfl⟩,htl⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,hout,rfl,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
    have ht:=l4 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
    have ht:=l4 htl;rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le ({a}:Finset α) rest
    simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def J9 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,Hn bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def h7:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (J9 bop uop false ls s z s'/\h7 nu z zs s') \/
   (0 < nu/\J9 bop uop true ls s z s'/\h7 (nu - 1) z zs s')
variable {bop uop goal}
theorem i5 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:h7 bop uop goal nu ls zs s) :
  f4 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
  . exact ⟨s',Or.inr ⟨hpos,⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
theorem aJ {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:h7 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  h7 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,hpc,hout,hs,rfl⟩,htl⟩ | ⟨_,⟨A,rest,hok,_,hout,hs,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=l4 (i5 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest
    have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];rw [hs] at hc;simp only [List.length_cons] at hc;omega
    exact ⟨insert z rest,Or.inl ⟨⟨{a,b},rest,⟨a,b,hab,rfl,hz⟩,hpc,hout,hs,rfl⟩,ih htl hcard'⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=l4 (i5 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,rfl,_⟩
    have hu:=Finset.card_union_le ({a}:Finset ℕ) rest
    rw [hs] at hc;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
lemma bH {isU1 isU2:Bool} {s0 s1 f0:Finset ℕ} {z1 z2:ℕ}
  (h1:k9 bop uop isU1 s0 z1 s1) (h2:k9 bop uop isU2 s1 z2 f0)
  (hnot:¬ J9 bop uop isU2 z1 s1 z2 f0) :
  (∃ s' ⊆ s0,k9 bop uop isU1 s' z1 f0) \/
  (z2 < z1/\∃ sm,k9 bop uop isU2 s0 z2 sm/\k9 bop uop isU1 sm z1 f0):=by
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
def F0:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\F0 xs ys)
 | _,_=>False
lemma aI (pfx:List ℕ) {xs ys:List ℕ} (h:F0 xs ys) :
  F0 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma bS:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ F0 ys xs:=by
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
lemma aU {u1 u2:ℕ} {p q:List ℕ} {s0 s1 f0:Finset ℕ}
  (h1:m0 bop uop u1 p s0 s1) (h2:m0 bop uop u2 q s1 f0) :
  m0 bop uop (u1+u2) (p++q) s0 f0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma bI {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 f0:Finset ℕ} {z:ℕ}
  (h1:m0 bop uop un p s0 s1) (h2:k9 bop uop isU s1 z f0) :
  m0 bop uop (un+isU.toNat) (p++[z]) s0 f0:=by
 apply aU h1
 cases isU with
 | false=>exact ⟨f0,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨f0,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Zu {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:m0 bop uop u1 p s0 s1) (h2:f4 bop uop goal u2 q s1) :
  f4 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma aC {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:m0 bop uop un p s0 s) :
  h6 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 f0:Finset ℕ),
   h6 bop uop u un0 av0 s1->m0 bop uop un1 p s1 f0 ->
   h6 bop uop (u+p.length) (un0+un1) av0 f0:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 f0 hr htr
   rcases htr with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 f0 hr htr
   rcases htr with ⟨sm,⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
   . have hr':=Fu hr hst
     have res:=ih (u+1) un0 un1 sm f0 (by simpa using hr') htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Fu hr hst
     have res:=ih (u+1) (un0+1) (un1 - 1) sm f0 (by simpa using hr') htl
     have heq:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [heq] at res
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s hsub h
lemma Zw:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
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
lemma aS {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ f4 bop uop goal nu_tot zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,f4 bop uop goal nu_tot ys s')->¬ F0 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx ≤ nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   m0 bop uop un_pfx pfx s0 s ->
   f4 bop uop goal nu_sfx sfx s ->
   h7 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum heq_full hlen hreach htr
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl ≤ nu_sfx ->
    k9 bop uop isU2 s z2 s_next ->
    f4 bop uop goal nu_tl sfx s_next ->
    J9 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    h7 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 hst2 htr_tl
   have hpor2:J9 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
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
      Zw prev_rev.reverse un_pfx z1 s0 s (hp ▸ hreach)
     rcases bH hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:h6 bop uop prev_rev.reverse.length u_prev av0 s' :=
        Ai (aC hs0 hr_prev) hs'sub
       have htr_short:f4 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨hst_short,by simpa using htr_tl⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_short,by simpa using htr_tl⟩⟩
       have hb_tl:f8 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using Fo htr_short
       have hb_all:f8 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        B6 (Gk hr_av hb_tl) (by omega)
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=Gi hb_all
       have hlt_t:zs'.length < t:=by
        rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
       exact hmin_len zs' hlt_t s_w hs_w htr_w
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have htr_tail:f4 bop uop goal (isU2.toNat+(isU1.toNat+nu_tl)) (z2::z1::sfx) s_prev:=by
        have h1:f4 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨hst_b,by simpa using htr_tl⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_b,by simpa using htr_tl⟩⟩
        cases isU2 with
        | false=>exact ⟨sm,Or.inl ⟨hst_a,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_a,by simpa using h1⟩⟩
       have htr_ys:f4 bop uop goal nu_tot ys s0 :=
        Fv (Zu hr_prev htr_tail) (by omega)
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:F0 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact aI prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':m0 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=bI hreach hst2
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
theorem bM {k nu:ℕ} {av0:Finset ℕ} (h:f8 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length ≤ k/\∃ s ⊆ av0,h7 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=Gi h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,f4 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t ≤ k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,f4 bop uop goal nu zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ f4 bop uop goal nu zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  bS t (fun xs=>∃ s ⊆ av0,f4 bop uop goal nu xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=aS hs hmin_len hlex_min zs [] 0 nu s (by omega) rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end Por
section Lists
theorem cY {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem dG {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem Af {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 cY L f c h1 h2
theorem u4 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 dG L f s c h1 h2
theorem a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem dA {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem R0 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Hf {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma f6 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma f3 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma o8 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem e1 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def c1 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma S2 (x l:ℕ):c1 x l=(x/64^l) % 64:=by
 unfold c1
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma l6 (x:ℕ):c1 x 0=x % 64:=by rw [S2];simp
lemma l5 (x l:ℕ):c1 x (l+1)=c1 (x/64) l:=by
 rw [S2,S2,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma x9 (x y l:ℕ):c1 (x&&&y) l=c1 x l&&&c1 y l:=by
 unfold c1
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma K1 (x y l:ℕ):c1 (x|||y) l=c1 x l|||c1 y l:=by
 unfold c1
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Ft:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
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
  have h0:x % 64+y % 64 < 64:=by simpa [l6] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,c1 (x/64) l+c1 (y/64) l < 64:=fun l hl=>by
   simpa [l5] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [l6,l6,l6,hmod]
    | succ l=>rw [l5,l5,l5,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma i3:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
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
  have h0:y % 64 ≤ x % 64:=by simpa [l6] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,c1 (y/64) l ≤ c1 (x/64) l:=fun l hl=>by
   simpa [l5] using hle (l+1) (Nat.succ_lt_succ hl)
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
     have hhd:b % 64 ≤ a % 64:=by simpa [l6] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [l5] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [l6,l6,l6,hmod]
  | succ l=>rw [l5,l5,l5,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def g0:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g0 L
def g3 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*g3 K rest
lemma x6:∀ (L x:ℕ),x < 64^L ->
  (x&&&g0 L=g0 L<->∀ l < L,32 ≤ c1 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [g0]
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
  unfold g0
  have hm:(32+64*g0 L) % 64=32:=by omega
  have hd:(32+64*g0 L)/64=g0 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32 ≤ v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [l6];exact h0
    | succ l=>rw [l5];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [l6] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [l5] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma R1 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K ≤ 30) (hLb:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 19+K) :
  g3 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,c1 (g3 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [g3],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold g3
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [l6];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [l5]
     have hdiv:((32+K - p.2)+64*g3 K rest)/64=g3 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma J4 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Bc {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u|||v) ≤ 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Ax {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u&&&v) ≤ 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma bY {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma bB {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma bK {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma bZ {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u|||x)|||(v&&&y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma cA {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u&&&x)|||(v|||y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma B7 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def d2 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d9 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f7 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Hd (M a b:ℕ):d2 M a b=d2 M b a:=by
 simp [d2,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma l7 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma m5 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma K0 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma y0 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Gb {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:f7 M' av (a&&&M')) (hb:f7 M' av (b&&&M'))
  (hz:z ∈ d2 M a b) :
  f7 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ d2 M' a' b'):=by
 simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [l7] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,l7];simpa [Nat.and_self] using hb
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
       . rw [ha1,Nat.or_comm,y0 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,y0 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Gc {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:f7 M' av (a&&&M')) (hz:z ∈ d9 M a) :
  f7 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d9 M' a'):=by
 simp only [d9,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [K0 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def d8 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma n7 (M' w:ℕ):d8 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold d8;simp
theorem Fn {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   f4 (d2 M) (d9 M) target nu zs s ->
   (∀ w ∈ s,f7 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>d8 M' w=true)).card ≤ zs.length /\
    f8 (d2 M') (d9 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av htr hinv
  change s={target} at htr;subst htr
  have hnf:d8 M' target=false:=by
   cases h:d8 M' target
   . rfl
   . rcases (n7 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>d8 M' w=true)=∅:=by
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
    have hinv_rest:∀ w ∈ rest,f7 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>d8 M' w=true)).card ≤
      (rest.filter (fun w=>d8 M' w=true)).card +
      (if d8 M' a=true then 1 else 0)+(if d8 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>d8 M' w=true))
      (rest.filter (fun w=>d8 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>d8 M' w=true)).card ≤
       (if d8 M' a=true then 1 else 0)+(if d8 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>d8 M' w=true)).card =
      (rest.filter (fun w=>d8 M' w=true)).card+(if d8 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:d8 M' a=true->d8 M' b=true->d8 M' z=true:=by
     intro hfa hfb
     rw [n7] at hfa hfb ⊢
     simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [l7]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [m5]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:d8 M' a=true\/d8 M' b=true\/d8 M' z=true
    . have hz_in:f7 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (n7 M' a).mp hfa with h0 | h1
         . simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [l7,h0];left;simp
           . rw [m5,h0,Nat.zero_or];exact hb_inv
         . simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [l7,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [m5,h1,Nat.or_comm,y0 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (n7 M' b).mp hfb with h0 | h1
         . simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [l7,h0];left;simp
           . rw [m5,h0,Nat.or_zero];exact ha_inv
         . simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [l7,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [m5,h1,y0 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (n7 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,f7 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:d8 M' a <;> cases hfb:d8 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':d8 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':d8 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':d8 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases Gb av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,f7 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,f7 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have hinv_rest:∀ w ∈ rest,f7 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:d8 M' z=d8 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,n7,n7,K0 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>d8 M' w=true)).card ≤
      (rest.filter (fun w=>d8 M' w=true)).card+(if d8 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if d8 M' a=true then {a} else ∅)
      (rest.filter (fun w=>d8 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>d8 M' w=true)).card =
      (rest.filter (fun w=>d8 M' w=true)).card+(if d8 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:d8 M' a=true
    . have hz_in:f7 M' av (z&&&M'):=by
       rcases (n7 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,f7 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,B6 hb' (by omega)⟩
    . rcases Gc hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,f7 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,B6 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z rest,f7 M' (insert (z&&&M') av) (w&&&M'):=by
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
def x0:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*x0 l
theorem As (l:List Bool) (i:ℕ):(x0 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [x0]
 | cons b l ih =>
  cases i with
  | zero=>simp only [x0,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [x0];cases b
   . simp
   . simp;omega
def m8 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=x0 (pairs.map fun pq=>w.testBit pq.1)
def m7 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=x0 (pairs.map fun pq=>w.testBit pq.2)
lemma Gp {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma l9 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (m8 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [m8,As,Gp]
lemma l8 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (m7 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [m7,As,Gp]
lemma dN (pairs:List (ℕ×ℕ)) (a b:ℕ):m8 pairs (a&&&b)=m8 pairs a&&&m8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,l9,l9,l9]
 split_ifs <;> simp
lemma dW (pairs:List (ℕ×ℕ)) (a b:ℕ):m8 pairs (a|||b)=m8 pairs a|||m8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,l9,l9,l9]
 split_ifs <;> simp
lemma dL (pairs:List (ℕ×ℕ)) (a b:ℕ):m7 pairs (a&&&b)=m7 pairs a&&&m7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,l8,l8,l8]
 split_ifs <;> simp
lemma dU (pairs:List (ℕ×ℕ)) (a b:ℕ):m7 pairs (a|||b)=m7 pairs a|||m7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,l8,l8,l8]
 split_ifs <;> simp
lemma dO {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  m8 pairs (M^^^a)=(2^pairs.length - 1)^^^m8 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,l9,l9]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma dM {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  m7 pairs (M^^^a)=(2^pairs.length - 1)^^^m7 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,l8,l8]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def K2 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def Ay (pq:ℕ×ℕ):Bool :=
 Nat.beq (pq.1/6) (pq.2/6)||Nat.beq (pq.1 % 6) (pq.2 % 6)
def o4 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Ay (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Ay (p,q)).map fun q=>(p,q))
lemma An (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ o4 M target cells<->pq ∈ K2 M target cells:=by
 simp only [o4,K2,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter]
 constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Ay (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Ar (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ o4 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 rw [An] at hpq
 simp only [K2,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end Encoding
def c6:ℕ:=9223372036854775807
def B9:ℕ:=1267650600228229401496703205375
def Zq {α:Type} (b:Bool) (f:Bool->α):α :=
 Bool.rec (motive:=fun _=>α) (f false) (f true) b
lemma F5 {α:Type} (b:Bool) (f:Bool->α):Zq b f=f b:=by
 cases b <;> rfl
structure Y where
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
def i2 (w:Y):Prop :=
 w.lo0=w.lo&&&c6/\w.hi0=w.hi&&&c6/\w.s00=w.s0&&&c6
lemma p9 (x y:ℕ):(x&&&c6)&&&(y&&&c6)=(x&&&y)&&&c6:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases x.testBit r <;> cases y.testBit r <;> cases c6.testBit r <;> rfl
lemma o3 (x y:ℕ):(x&&&c6)|||(y&&&c6)=(x|||y)&&&c6:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases x.testBit r <;> cases y.testBit r <;> cases c6.testBit r <;> rfl
lemma v5 (x y:ℕ):(x&&&c6)^^^(y&&&c6)=(x^^^y)&&&c6:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor]
 cases x.testBit r <;> cases y.testBit r <;> cases c6.testBit r <;> rfl
structure e7 where
 ls:ℕ
 pz:ℕ
 ws:List Y
 deriving DecidableEq
section FastEval
def c4 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def B2 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem i7 (n:ℕ) (f:ℕ->Bool):c4 n f=f n:=by cases n <;> rfl
theorem y5 {α:Type} (n:ℕ) (f:ℕ->α):B2 n f=f n:=by cases n <;> rfl
def f5 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem i0 (x y:Bool):f5 x y=(x||y):=by cases x <;> rfl
def i4 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def C3 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem dP (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i4 ls a b s=true:=by
 unfold i4;simp only [e1]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem dE (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):C3 ls a s=true:=by
 unfold C3;simp only [e1]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def d7 (d:Bool) (w:Y):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b6 (d:Bool) (ws:List Y):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (d7 d w) ih) ws
theorem C1 (d:Bool):b6 d []=0:=rfl
theorem m6 (d:Bool) (w:Y) (ws:List Y):b6 d (w::ws)=(d7 d w)|||b6 d ws:=rfl
theorem R7 (d:Bool) (l1 l2:List Y):b6 d (l1++l2)=b6 d l1|||b6 d l2:=by
 induction l1 with
 | nil=>simp [C1]
 | cons x xs ih=>simp [m6,ih,Nat.or_assoc]
theorem u7 (d:Bool) (ws:List Y) (r:ℕ) :
  (b6 d ws).testBit r=ws.any (fun w=>(d7 d w).testBit r):=by
 induction ws with
 | nil=>simp [C1]
 | cons w ws ih=>simp [m6,ih]
def E6 (m60:ℕ) (ws:List Y):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun r0 sA=>Nat.beq (Nat.lor r0 sA) m60)
  (fun w tl ih =>
   B2 (Nat.land w.hi w.s1) (fun wA =>
   B2 (b6 true tl) (fun suf =>
   fun r0 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (c4 (Nat.lor r0 w.s0) (fun r1 =>
      c4 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (f5
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
        (Nat.beq r1 r0))))
     true (Nat.beq (Nat.lor r0 sA) m60))))
  ws
def v2 (m60:ℕ) (ws:List Y):Bool :=
 Bool.rec (motive:=fun _=>Bool) (E6 m60 ws 0 0) true (Nat.beq (b6 false ws) m60)
def Bm (z:ℕ) (ws:List Y):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem dX (z:ℕ) (ws:List Y):Bm z ws=(ws.map Y.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (Bm z xs) true (Nat.beq z x.tt)=_
  rw [e1,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def h5 (cell z:ℕ) (ws:List Y):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Bm z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem Gq {cell z:ℕ} {ws:List Y} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map Y.tt) :
  h5 cell z ws=true:=by
 unfold h5;simp only [e1,dX]
 have b0:Nat.beq z 0=false:=by
  cases h:Nat.beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:Nat.beq z cell=false:=by
  cases h:Nat.beq z cell
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map Y.tt).contains z=false:=by
  cases h:(ws.map Y.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,Bool.false_eq_true,↓reduceIte]
def m3 (xs acc:List Y) (k:List Y->Bool):Bool :=
 List.rec (motive:=fun _=>List Y->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem F1 (xs:List Y):∀ acc k,m3 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change m3 xs (x::acc) k=_;rw [ih];simp
def o1 (target:ℕ) (ws:List Y):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem Gy (target:ℕ) (ws:List Y):o1 target ws=(ws.map Y.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [o1];rfl
  | cons _ _=>simp [o1]
def o5 (nb:Bool) (target ngoal:ℕ) (ws:List Y):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (f5 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (f5 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def v4 (nb:Bool) (cell target ngoal:ℕ) (ws:List Y):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (f5 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c4 (Nat.land a.tt b.tt) fun ab =>
     c4 (Nat.lor a.tt b.tt) fun aob =>
      f5 (Nat.beq a.tt target)
      (f5 (Nat.beq b.tt target)
      (f5 (Nat.beq ab target)
      (f5 (Nat.beq aob target)
       (Bool.rec (motive:=fun _=>Bool) false
        (f5 (Nat.beq ab ngoal)
        (f5 (Nat.beq aob ngoal)
         (c4 (Nat.xor cell a.tt) fun na =>
         c4 (Nat.xor cell b.tt) fun nbw =>
          f5 (Nat.beq (Nat.land na b.tt) target)
          (f5 (Nat.beq (Nat.lor na b.tt) target)
          (f5 (Nat.beq (Nat.land a.tt nbw) target)
             (Nat.beq (Nat.lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (c4 (Nat.land a.tt b.tt) fun ab =>
      c4 (Nat.lor a.tt b.tt) fun aob =>
       f5 (Nat.beq a.tt target)
       (f5 (Nat.beq b.tt target)
       (f5 (Nat.beq c.tt target)
       (f5 (Nat.beq (Nat.land ab c.tt) target)
       (f5 (Nat.beq (Nat.lor aob c.tt) target)
       (f5 (Nat.beq (Nat.lor ab c.tt) target)
       (f5 (Nat.beq (Nat.land aob c.tt) target)
       (f5 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (f5 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (f5 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def v7 (ws:List Y):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem dV (ws:List Y):v7 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change v7 _+1=_+1;rw [ih]
def C2 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List Y->Bool) (ls z:ℕ) (c:List Y):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (v2 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (b6 false c) m60))
  chkT
def F4 (d:Bool):List Y->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=F4 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,f0::_=>Nat.lor (d7 d w2) f0::rest
  | _,[]=>[0]
def d5 (ws:List Y):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def Bg (ws:List Y):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
def e0 (ws:List Y):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s00 ih) ws
theorem n8 (ws:List Y):d5 ws=b6 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (d5 ws)=Nat.lor w.s0 (b6 false ws);rw [ih]
theorem dD (ws:List Y):Bg ws=b6 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (Bg ws)=Nat.lor w.s1 (b6 true ws);rw [ih]
theorem Aw {ws:List Y} (h:∀ w ∈ ws,i2 w) :
  e0 ws=d5 ws&&&c6:=by
 induction ws with
 | nil=>simp [e0,d5]
 | cons w ws ih =>
  have hw:=h w (by simp)
  have htl:=ih (fun x hx=>h x (by simp [hx]))
  change (w.s00|||e0 ws)=(w.s0|||d5 ws)&&&c6
  rw [hw.2.2,htl,o3]
def At (m60 m63:ℕ) (next:ℕ->ℕ->List Y->Bool)
  (a b:Y) (pmCut0:ℕ) (pre mid post:List Y) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
 c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
 c4 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
  Bool.rec (motive:=fun _=>Bool) false
   (c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
    c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
    c4 (Nat.xor zlo zhi) fun zs1 =>
    c4 (Nat.land zlo zs1) fun zs0 =>
     Bool.rec (motive:=fun _=>Bool) false
      (m3 mid post fun m=>m3 pre m fun r =>
       next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩::r))
      (Nat.beq (Nat.lor (Nat.lor (Nat.lor (d5 pre) (d5 mid)) (d5 post)) zs0) m60))
   (Nat.beq (Nat.lor (Nat.lor pmCut0 (e0 post)) zs00) m63)
def Au (cell m60 m63 guard pz:ℕ) (next:ℕ->ℕ->List Y->Bool) (ws:List Y)
  (a b:Y) (pmCut0:ℕ) (pre mid post:List Y) (isOr:Bool) (tt:ℕ):Bool :=
 c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 c4 (Nat.lor x y) fun zc =>
 c4 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (At m60 m63 next a b pmCut0 pre mid post isOr tt x y zc pz0)
    (h5 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def q7 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool) (ws:List Y)
  (a b:Y) (pmCut0:ℕ) (pre mid post:List Y) (isOr:Bool):Bool :=
 c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Au cell m60 m63 guard pz next ws a b pmCut0 pre mid post isOr tt)
   (i4 ls a.tt b.tt tt)
def y3 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool) (ws:List Y)
  (a:Y) (pre:List Y) (rem mid:List Y) (pmCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List Y->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut0 =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut0 b.s00)) true
     (q7 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post true))
    true
    (q7 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post false))
  rem mid pmCut0
def B8 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool) (ws:List Y)
  (rem pre:List Y) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List Y->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s00)) true
    (y3 cell m60 m63 guard ls pz next ws a pre rest [] preCut0))
  rem pre preCut0
def Gf (m60:ℕ) (next:ℕ->ℕ->List Y->Bool)
  (a b:Y) (pmCut:ℕ) (pre mid post:List Y) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 c4 (Nat.xor zlo zhi) fun zs1 =>
 c4 (Nat.land zlo zs1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
    c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
    c4 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
     m3 mid post fun m=>m3 pre m fun r =>
      next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩::r))
   (Nat.beq (Nat.lor (Nat.lor pmCut (d5 post)) zs0) m60)
def Gg (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List Y->Bool) (ws:List Y)
  (a b:Y) (pmCut:ℕ) (pre mid post:List Y) (isOr:Bool) (tt:ℕ):Bool :=
 c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 c4 (Nat.lor x y) fun zc =>
 c4 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Gf m60 next a b pmCut pre mid post isOr tt x y zc pz0)
    (h5 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def E4 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool) (ws:List Y)
  (a b:Y) (pmCut:ℕ) (pre mid post:List Y) (isOr:Bool):Bool :=
 c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Gg cell m60 guard pz next ws a b pmCut pre mid post isOr tt)
   (i4 ls a.tt b.tt tt)
def R2 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool) (ws:List Y)
  (a:Y) (pre:List Y) (rem mid:List Y) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List Y->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (E4 cell m60 guard ls pz next ws a b pmCut pre mid post true))
    true
    (E4 cell m60 guard ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def R3 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool) (ws:List Y)
  (rem pre:List Y) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List Y->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (R2 cell m60 guard ls pz next ws a pre rest [] preCut))
  rem pre preCut
def Hj (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List Y->Bool)
  (a b:Y) (pmCut:ℕ) (pre mid post:List Y) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 c4 (Nat.xor zlo zhi) fun zs1 =>
 c4 (Nat.lor (Nat.lor pmCut (Bg post)) zs1) fun baseZ =>
  let mk:=fun (k:Y->List Y->Bool) =>
   c4 (Nat.land zlo zs1) fun zs0 =>
   c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
   c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
   c4 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    m3 mid post fun m=>m3 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩ r
  f5
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>C2 m60 false (Nat.beq sz maxNext) next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble (Nat.sub sz 1) maxNext))
  (f5
   (Bool.rec (motive:=fun _=>Bool) false
    (c4 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>C2 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ a.s1) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble sz maxNext))
  (f5
   (Bool.rec (motive:=fun _=>Bool) false
    (c4 (Nat.sub pz0 b.c) fun pzb =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>C2 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pzb (nw::b::r))
       (Nat.beq (Nat.lor baseZ b.s1) m60))
      (Nat.beq (Nat.land pzb guard) guard))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (c4 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>C2 m60 (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next tt pzab (nw::a::b::r))
      (Nat.beq (Nat.land pzab guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))))
def Hk (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List Y->Bool) (ws:List Y)
  (a b:Y) (pmCut:ℕ) (pre mid post:List Y) (isOr:Bool) (tt:ℕ):Bool :=
 c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 c4 (Nat.lor x y) fun zc =>
 c4 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Hj m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (h5 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def F2 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool) (ws:List Y)
  (a b:Y) (pmCut:ℕ) (pre mid post:List Y) (isOr:Bool):Bool :=
 c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Hk cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (i4 ls a.tt b.tt tt)
def S6 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool) (ws:List Y)
  (a:Y) (pre:List Y) (rem mid:List Y) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List Y->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (F2 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (F2 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def Bb (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool) (ws:List Y)
  (rem pre:List Y) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List Y->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
    (S6 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def Ha (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List Y->Bool)
  (a b:Y) (pmCut:ℕ) (pre mid post:List Y) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 c4 (Nat.xor zlo zhi) fun zs1 =>
 c4 (Nat.land zlo zs1) fun zs0 =>
 c4 (Nat.lor (Nat.lor pmCut (d5 post)) zs0) fun baseZ =>
  let mk:=fun (k:Y->List Y->Bool) =>
   c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
   c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
   c4 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    m3 mid post fun m=>m3 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩ r
  f5
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble (Nat.sub sz 1) maxNext))
  (f5
   (Bool.rec (motive:=fun _=>Bool) false
    (c4 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>next tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ a.s0) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble sz maxNext))
  (f5
   (Bool.rec (motive:=fun _=>Bool) false
    (c4 (Nat.sub pz0 b.c) fun pzb =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>next tt pzb (nw::b::r))
       (Nat.beq (Nat.lor baseZ b.s0) m60))
      (Nat.beq (Nat.land pzb guard) guard))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (c4 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>next tt pzab (nw::a::b::r))
      (Nat.beq (Nat.land pzab guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))))
def Hb (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List Y->Bool) (ws:List Y)
  (a b:Y) (pmCut:ℕ) (pre mid post:List Y) (isOr:Bool) (tt:ℕ):Bool :=
 c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 c4 (Nat.lor x y) fun zc =>
 c4 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Ha m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (h5 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def E8 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool) (ws:List Y)
  (a b:Y) (pmCut:ℕ) (pre mid post:List Y) (isOr:Bool):Bool :=
 c4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Hb cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (i4 ls a.tt b.tt tt)
def S0 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool) (ws:List Y)
  (a:Y) (pre:List Y) (rem mid:List Y) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List Y->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (E8 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (E8 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def Av (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool) (ws:List Y)
  (rem pre:List Y) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List Y->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (S0 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def g7 (pre mid post:List Y):List Y:=pre.reverse++(mid.reverse++post)
def o2 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List Y):List e7 :=
 if chkT then (if Nat.beq (b6 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if v2 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem cO (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List Y->Bool) (ls pz:ℕ) (c:List Y) :
  C2 m60 chkT chkS next ls pz c=(o2 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold C2 o2;simp only [e1]
 cases chkT <;> cases chkS <;> cases Nat.beq (b6 false c) m60 <;> cases v2 m60 c <;> simp
def g5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List Y)
  (a b:Y) (sa sb pmCut:ℕ) (r post:List Y) (isOr:Bool):List e7 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !i4 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !h5 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let zlo0:=if isOr then Nat.lor a.lo0 b.lo0 else Nat.land a.lo0 b.lo0
 let zhi0:=if isOr then Nat.lor a.hi0 b.hi0 else Nat.land a.hi0 b.hi0
 let zs00:=Nat.land zlo0 (Nat.xor zlo0 zhi0)
 let nw:Y:=⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (b6 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then o2 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then o2 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then o2 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then o2 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def h9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List Y) (a:Y) (sa:ℕ) (pre:List Y) :
  List Y->List Y->ℕ->List e7
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=d7 d b
  let r:=g7 pre mid post
  g5 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  g5 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  h9 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def g9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List Y):List Y->List Y->ℕ->List e7
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=d7 d a
  h9 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  g9 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma R9 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem Hc (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool)
  (ws:List Y) (a b:Y) (pmCut:ℕ) (pre mid post:List Y) (isOr:Bool) :
  F2 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (g5 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g7 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold F2 Hk Hj g5 g7
 simp only [i7,e1,F1,i0,cO,dD,Bool.true_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases i4 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases h5 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          R9,hd,Bool.and_assoc]
 . cases i4 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases h5 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          R9,hd,Bool.and_assoc]
theorem cH (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool)
  (ws:List Y) (a:Y) (pre:List Y) :
  ∀ rem mid pmCut,
   S6 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (h9 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (S6 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (F2 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
   true
   (F2 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  rw [e1,e1,ih,Hc,Hc]
  simp only [h9,d7,e1,List.any_append]
  cases (g5 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g7 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (g5 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g7 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Gv (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool)
  (ws:List Y) :
  ∀ rem pre preCut,
   Bb cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (g9 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bb cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s1)) true
   (S6 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  rw [e1,ih,cH]
  simp only [g9,d7,e1,List.any_append]
  cases (h9 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Gu (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool)
  (ws:List Y) (a b:Y) (pmCut:ℕ) (pre mid post:List Y) (isOr:Bool) :
  E8 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (g5 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (g7 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold E8 Hb Ha g5 g7
 simp only [i7,e1,F1,i0,o2,n8,Bool.false_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases i4 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases h5 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          R9,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
 . cases i4 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases h5 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          R9,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem bX (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool)
  (ws:List Y) (a:Y) (pre:List Y) :
  ∀ rem mid pmCut,
   S0 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (h9 cell m60 guard false maxNext sz ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (S0 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (E8 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
   true
   (E8 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  rw [e1,e1,ih,Gu,Gu]
  simp only [h9,d7,e1,List.any_append]
  cases (g5 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (g7 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (g5 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (g7 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Go (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool)
  (ws:List Y) :
  ∀ rem pre preCut,
   Av cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (g9 cell m60 guard false maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (Av cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (S0 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  rw [e1,ih,bX]
  simp only [g9,d7,e1,List.any_append]
  cases (h9 cell m60 guard false maxNext sz ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Gn (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool)
  (ws:List Y) (a b:Y) (pmCut0:ℕ) (pre mid post:List Y) (isOr:Bool) :
  q7 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post isOr=true ->
   (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0
    (Nat.lor (d5 pre) (d5 mid)) (g7 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws)=true:=by
 unfold q7 Au At g5 g7
 simp only [i7,e1,F1,n8,o2,Bool.false_and]
 have hble0:Nat.ble (Nat.sub (Nat.succ maxNext) 1) maxNext=true:=by
  rw [Nat.ble_eq];change maxNext.succ - 1 ≤ maxNext;omega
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
theorem bJ (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool)
  (ws:List Y) (a:Y) (pre:List Y) :
  ∀ rem mid pmCut0,
   y3 cell m60 m63 guard ls pz next ws a pre rem mid pmCut0=true ->
    (h9 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid
     (Nat.lor (d5 pre) (d5 mid))).any (fun s=>next s.ls s.pz s.ws)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ h;simp [y3] at h
 | cons b post ih =>
  intro mid pmCut0 h
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (y3 cell m60 m63 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut0 b.s00)) true
    (q7 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post true))
   true
   (q7 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post false)=true at h
  rw [e1,e1] at h
  simp only [h9,d7,e1,List.any_append,Bool.or_eq_true]
  split_ifs at h with hf ht
  . left;left;exact Gn cell m60 m63 guard maxNext ls pz next ws a b pmCut0 pre mid post false hf
  . left;right;exact Gn cell m60 m63 guard maxNext ls pz next ws a b pmCut0 pre mid post true ht
  . right
    have hcut:Nat.lor (Nat.lor (d5 pre) (d5 mid)) b.s0=Nat.lor (d5 pre) (d5 (b::mid)):=by
     change ((d5 pre|||d5 mid)|||b.s0)=(d5 pre|||(b.s0|||d5 mid))
     rw [Nat.or_assoc,Nat.or_comm (d5 mid) b.s0]
    rw [hcut]
    exact ih (b::mid) (Nat.lor pmCut0 b.s00) h
theorem Gh (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool)
  (ws:List Y) :
  ∀ rem pre preCut0,
   B8 cell m60 m63 guard ls pz next ws rem pre preCut0=true ->
    (g9 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre (d5 pre)).any
     (fun s=>next s.ls s.pz s.ws)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ h;simp [B8] at h
 | cons a rest ih =>
  intro pre preCut0 h
  change Bool.rec (motive:=fun _=>Bool)
   (B8 cell m60 m63 guard ls pz next ws rest (a::pre) (Nat.lor preCut0 a.s00)) true
   (y3 cell m60 m63 guard ls pz next ws a pre rest [] preCut0)=true at h
  rw [e1] at h
  simp only [g9,d7,e1,List.any_append,Bool.or_eq_true]
  split_ifs at h with hi
  . left
    have h0:Nat.lor (d5 pre) (d5 [])=d5 pre:=by
     change d5 pre|||0=d5 pre;simp
    rw [← h0]
    exact bJ cell m60 m63 guard maxNext ls pz next ws a pre rest [] preCut0 hi
  . right
    have hcut:Nat.lor (d5 pre) a.s0=d5 (a::pre):=by
     change d5 pre|||a.s0=a.s0|||d5 pre;rw [Nat.or_comm]
    rw [hcut]
    exact ih (a::pre) (Nat.lor preCut0 a.s00) h
theorem Fy (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool)
  (ws:List Y) (a b:Y) (pre mid post:List Y) (isOr:Bool)
  (ha:i2 a) (hb:i2 b) (hpre:∀ w ∈ pre,i2 w) (hmid:∀ w ∈ mid,i2 w)
  (hpost:∀ w ∈ post,i2 w) :
  (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0
   (Nat.lor (d5 pre) (d5 mid)) (g7 pre mid post) post isOr).any
   (fun s=>next s.ls s.pz s.ws)=true ->
  q7 cell m60 (Nat.land m60 c6) guard ls pz next ws a b
   (Nat.lor (e0 pre) (e0 mid)) pre mid post isOr=true:=by
 unfold q7 Au At g5 g7
 simp only [i7,e1,F1,n8,o2,Bool.false_and]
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
 have hpm0:Nat.lor (e0 pre) (e0 mid)=(Nat.lor (b6 false pre) (b6 false mid))&&&c6:=by
  change e0 pre|||e0 mid=(b6 false pre|||b6 false mid)&&&c6
  rw [Aw hpre,Aw hmid,n8,n8,o3]
 have hpost0:e0 post=b6 false post&&&c6:=by
  rw [Aw hpost,n8]
 intro h
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,hble0,hble1,hble2,
  Bool.true_and,Bool.false_and,List.append_nil] at h ⊢
 . split_ifs at h with hp hg hf hm60
   . simp at h
   . simp at h
   . simp at h
   . have hm60':=Nat.beq_eq.mp hm60
     have hzs00:Nat.land (Nat.land a.lo0 b.lo0) (Nat.xor (Nat.land a.lo0 b.lo0) (Nat.land a.hi0 b.hi0)) =
       (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))&&&c6:=by
      change (a.lo0&&&b.lo0)&&&((a.lo0&&&b.lo0)^^^(a.hi0&&&b.hi0)) =
       ((a.lo&&&b.lo)&&&((a.lo&&&b.lo)^^^(a.hi&&&b.hi)))&&&c6
      rw [ha.1,hb.1,ha.2.1,hb.2.1,p9,p9,v5,p9]
     have hm63:Nat.beq (Nat.lor (Nat.lor (Nat.lor (e0 pre) (e0 mid)) (e0 post))
       (Nat.land (Nat.land a.lo0 b.lo0) (Nat.xor (Nat.land a.lo0 b.lo0) (Nat.land a.hi0 b.hi0))))
       (Nat.land m60 c6)=true:=by
      rw [Nat.beq_eq,hpm0,hpost0,hzs00]
      change (((b6 false pre|||b6 false mid)&&&c6)|||(b6 false post&&&c6)) |||
       (((a.lo&&&b.lo)&&&((a.lo&&&b.lo)^^^(a.hi&&&b.hi)))&&&c6)=m60&&&c6
      rw [o3,o3];exact congrArg (·&&&c6) hm60'
     have hp':i4 ls a.tt b.tt (Nat.land a.tt b.tt)=true:=by simpa using hp
     have hg':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard=true:=by simpa using hg
     have hf':h5 cell (Nat.land a.tt b.tt) ws=true:=by simpa using hf
     simp only [hp',hg',hf',hm63,hm60,↓reduceIte];simpa using h
   . simp at h
 . split_ifs at h with hp hg hf hm60
   . simp at h
   . simp at h
   . simp at h
   . have hm60':=Nat.beq_eq.mp hm60
     have hzs00:Nat.land (Nat.lor a.lo0 b.lo0) (Nat.xor (Nat.lor a.lo0 b.lo0) (Nat.lor a.hi0 b.hi0)) =
       (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))&&&c6:=by
      change (a.lo0|||b.lo0)&&&((a.lo0|||b.lo0)^^^(a.hi0|||b.hi0)) =
       ((a.lo|||b.lo)&&&((a.lo|||b.lo)^^^(a.hi|||b.hi)))&&&c6
      rw [ha.1,hb.1,ha.2.1,hb.2.1,o3,o3,v5,p9]
     have hm63:Nat.beq (Nat.lor (Nat.lor (Nat.lor (e0 pre) (e0 mid)) (e0 post))
       (Nat.land (Nat.lor a.lo0 b.lo0) (Nat.xor (Nat.lor a.lo0 b.lo0) (Nat.lor a.hi0 b.hi0))))
       (Nat.land m60 c6)=true:=by
      rw [Nat.beq_eq,hpm0,hpost0,hzs00]
      change (((b6 false pre|||b6 false mid)&&&c6)|||(b6 false post&&&c6)) |||
       (((a.lo|||b.lo)&&&((a.lo|||b.lo)^^^(a.hi|||b.hi)))&&&c6)=m60&&&c6
      rw [o3,o3];exact congrArg (·&&&c6) hm60'
     have hp':i4 ls a.tt b.tt (Nat.lor a.tt b.tt)=true:=by simpa using hp
     have hg':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard=true:=by simpa using hg
     have hf':h5 cell (Nat.lor a.tt b.tt) ws=true:=by simpa using hf
     simp only [hp',hg',hf',hm63,hm60,↓reduceIte];simpa using h
   . simp at h
theorem aE (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool)
  (ws:List Y) (a:Y) (pre:List Y) (ha:i2 a) (hpre:∀ w ∈ pre,i2 w) :
  ∀ rem mid,(∀ w ∈ rem,i2 w)->(∀ w ∈ mid,i2 w) ->
   (h9 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid
    (Nat.lor (d5 pre) (d5 mid))).any (fun s=>next s.ls s.pz s.ws)=true ->
   y3 cell m60 (Nat.land m60 c6) guard ls pz next ws a pre rem mid
    (Nat.lor (e0 pre) (e0 mid))=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ _ h;simp [h9] at h
 | cons b post ih =>
  intro mid hrem hmid h
  have hb:i2 b:=hrem b (by simp)
  have hpost:∀ w ∈ post,i2 w:=fun w hw=>hrem w (by simp [hw])
  simp only [h9,d7,e1,List.any_append,Bool.or_eq_true] at h
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (y3 cell m60 (Nat.land m60 c6) guard ls pz next ws a pre post (b::mid)
     (Nat.lor (Nat.lor (e0 pre) (e0 mid)) b.s00)) true
    (q7 cell m60 (Nat.land m60 c6) guard ls pz next ws a b (Nat.lor (e0 pre) (e0 mid)) pre mid post true))
   true
   (q7 cell m60 (Nat.land m60 c6) guard ls pz next ws a b (Nat.lor (e0 pre) (e0 mid)) pre mid post false)=true
  rw [e1,e1]
  rcases h with (hf | ht) | hr
  . rw [Fy cell m60 guard maxNext ls pz next ws a b pre mid post false ha hb hpre hmid hpost hf];simp
  . rw [Fy cell m60 guard maxNext ls pz next ws a b pre mid post true ha hb hpre hmid hpost ht];simp
  . have hcut:Nat.lor (Nat.lor (d5 pre) (d5 mid)) b.s0=Nat.lor (d5 pre) (d5 (b::mid)):=by
     change ((d5 pre|||d5 mid)|||b.s0)=(d5 pre|||(b.s0|||d5 mid))
     rw [Nat.or_assoc,Nat.or_comm (d5 mid) b.s0]
    have hcut0:Nat.lor (Nat.lor (e0 pre) (e0 mid)) b.s00=Nat.lor (e0 pre) (e0 (b::mid)):=by
     change ((e0 pre|||e0 mid)|||b.s00)=(e0 pre|||(b.s00|||e0 mid))
     rw [Nat.or_assoc,Nat.or_comm (e0 mid) b.s00]
    rw [hcut] at hr;rw [hcut0]
    have hih:=ih (b::mid) hpost (fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw' <;> [exact hb;exact hmid w hw']) hr
    rw [hih];split_ifs <;> rfl
theorem Fp (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool)
  (ws:List Y) :
  ∀ rem pre,(∀ w ∈ rem,i2 w)->(∀ w ∈ pre,i2 w) ->
   (g9 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre (d5 pre)).any
    (fun s=>next s.ls s.pz s.ws)=true ->
   B8 cell m60 (Nat.land m60 c6) guard ls pz next ws rem pre (e0 pre)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ _ h;simp [g9] at h
 | cons a rest ih =>
  intro pre hrem hpre h
  have ha:i2 a:=hrem a (by simp)
  have hrest:∀ w ∈ rest,i2 w:=fun w hw=>hrem w (by simp [hw])
  simp only [g9,d7,e1,List.any_append,Bool.or_eq_true] at h
  change Bool.rec (motive:=fun _=>Bool)
   (B8 cell m60 (Nat.land m60 c6) guard ls pz next ws rest (a::pre) (Nat.lor (e0 pre) a.s00)) true
   (y3 cell m60 (Nat.land m60 c6) guard ls pz next ws a pre rest [] (e0 pre))=true
  rw [e1]
  rcases h with hi | hr
  . have h0:Nat.lor (d5 pre) (d5 [])=d5 pre:=by change d5 pre|||0=d5 pre;simp
    have h00:Nat.lor (e0 pre) (e0 [])=e0 pre:=by change e0 pre|||0=e0 pre;simp
    rw [← h0] at hi;rw [← h00]
    rw [aE cell m60 guard maxNext ls pz next ws a pre ha hpre rest [] hrest (fun _ h=>nomatch h) hi];simp
  . have hcut:Nat.lor (d5 pre) a.s0=d5 (a::pre):=by
     change d5 pre|||a.s0=a.s0|||d5 pre;rw [Nat.or_comm]
    have hcut0:Nat.lor (e0 pre) a.s00=e0 (a::pre):=by
     change e0 pre|||a.s00=a.s00|||e0 pre;rw [Nat.or_comm]
    rw [hcut] at hr;rw [hcut0]
    have hih:=ih (a::pre) hrest (fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw' <;> [exact ha;exact hpre w hw']) hr
    rw [hih];split_ifs <;> rfl
theorem Fx (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool)
  (ws:List Y) (a b:Y) (pmCut:ℕ) (pre mid post:List Y) (isOr:Bool) :
  E4 cell m60 guard ls pz next ws a b pmCut pre mid post isOr =
   (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g7 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold E4 Gg Gf g5 g7
 simp only [i7,e1,F1,n8,o2,Bool.false_and]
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
 . cases i4 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases h5 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (b6 false post)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) m60 <;> simp
 . cases i4 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases h5 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (b6 false post)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) m60 <;> simp
theorem aD (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool)
  (ws:List Y) (a:Y) (pre:List Y) :
  ∀ rem mid pmCut,
   R2 cell m60 guard ls pz next ws a pre rem mid pmCut =
    (h9 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (R2 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (E4 cell m60 guard ls pz next ws a b pmCut pre mid post true))
   true
   (E4 cell m60 guard ls pz next ws a b pmCut pre mid post false)=_
  rw [e1,e1,ih,Fx cell m60 guard maxNext,Fx cell m60 guard maxNext]
  simp only [h9,d7,List.any_append]
  cases (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g7 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g7 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Q8 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List Y->Bool)
  (ws:List Y) :
  ∀ rem pre preCut,
   R3 cell m60 guard ls pz next ws rem pre preCut =
    (g9 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (R3 cell m60 guard ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (R2 cell m60 guard ls pz next ws a pre rest [] preCut)=_
  rw [e1,ih,aD cell m60 guard maxNext]
  simp only [g9,d7,List.any_append]
  cases (h9 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem cK (d:Bool):∀ ws:List Y,
  F4 d ws=match ws with | []=>[] | _::tl=>b6 d tl::F4 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold F4
   simp only [ih];rfl
def Ho (m60 m63 guard:ℕ) (maxNext sz:ℕ) (next0:ℕ->ℕ->List Y->Bool)
  (a:Y) (preCut0:ℕ) (pre post:List Y) (tt pz0:ℕ):Bool :=
 (c4 (Nat.xor m60 a.lo) fun zlo =>
  c4 (Nat.xor m60 a.hi) fun zhi =>
  c4 (Nat.land a.hi a.s1) fun zs0 =>
  c4 (Nat.lor (Nat.lor preCut0 (d5 post)) zs0) fun baseZ0 =>
  let mk:=fun (k:Y->List Y->Bool) =>
   c4 (Nat.xor m63 a.lo0) fun zlo0 =>
   c4 (Nat.xor m63 a.hi0) fun zhi0 =>
   c4 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    m3 pre post fun r=>k ⟨tt,zlo,zhi,zs0,a.s1,zlo0,zhi0,zs00,a.b,a.a,a.c⟩ r
  f5
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>next0 tt pz0 (nw::r))
     (Nat.beq baseZ0 m60))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (c4 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>next0 tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ0 a.s0) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble (Nat.succ sz) maxNext)))
def Hp (cell m60 m63 guard:ℕ) (maxNext sz pz:ℕ) (next0:ℕ->ℕ->List Y->Bool) (ws:List Y)
  (a:Y) (preCut0:ℕ) (pre post:List Y) (tt:ℕ):Bool :=
 c4 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Ho m60 m63 guard maxNext sz next0 a preCut0 pre post tt pz0)
    (h5 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def T0 (cell m60 m63 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List Y->Bool) (ws:List Y)
  (a:Y) (preCut0:ℕ) (pre post:List Y):Bool :=
 c4 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Hp cell m60 m63 guard maxNext sz pz next0 ws a preCut0 pre post tt)
   (C3 ls a.tt tt)
def Bj (cell m60 m63 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List Y->Bool) (ws:List Y)
  (rem pre:List Y) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List Y->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (T0 cell m60 m63 guard maxNext sz ls pz next0 ws a preCut0 pre post))
  rem pre preCut0
def C0 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List Y) (a:Y) (preCut0:ℕ) (r post:List Y):List e7 :=
 let tt:=Nat.xor cell a.tt
 if !C3 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !h5 cell tt ws then [] else
 let m63:=Nat.land m60 c6
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let zlo0:=Nat.xor m63 a.lo0
 let zhi0:=Nat.xor m63 a.hi0
 let zs00:=Nat.land zlo0 (Nat.xor zlo0 zhi0)
 let nw:Y:=⟨tt,zlo,zhi,zs0,a.s1,zlo0,zhi0,zs00,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (b6 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def q8 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List Y):List Y->List Y->ℕ->List e7
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  C0 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  q8 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
theorem dQ (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List Y->Bool)
  (ws:List Y) (a:Y) (preCut0:ℕ) (pre post:List Y) :
  T0 cell m60 (Nat.land m60 c6) guard maxNext sz ls pz next0 ws a preCut0 pre post =
   (C0 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any
    (fun s=>next0 s.ls s.pz s.ws):=by
 unfold T0 Hp Ho C0
 simp only [i7,e1,F1,i0,n8]
 cases C3 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
     cases h5 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append]
       congr 1
       . cases Nat.ble sz maxNext <;>
         cases Nat.beq (Nat.lor (Nat.lor preCut0 (b6 false post)) (Nat.land a.hi a.s1)) m60 <;> simp
       . cases Nat.ble (Nat.succ sz) maxNext <;>
         cases Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) guard) guard <;>
         cases Nat.beq (Nat.lor (Nat.lor (Nat.lor preCut0 (b6 false post)) (Nat.land a.hi a.s1)) a.s0) m60 <;> simp
theorem Hi (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List Y->Bool)
  (ws:List Y) :
  ∀ rem pre preCut0,
   Bj cell m60 (Nat.land m60 c6) guard maxNext sz ls pz next0 ws rem pre preCut0 =
    (q8 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool)
   (Bj cell m60 (Nat.land m60 c6) guard maxNext sz ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (T0 cell m60 (Nat.land m60 c6) guard maxNext sz ls pz next0 ws a preCut0 pre post)=_
  rw [e1,ih,dQ]
  simp only [q8,List.any_append]
  cases (C0 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
def S3 (cell target m60 m63:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ)
  (next0:ℕ->ℕ->List Y->Bool) (ls pz:ℕ) (ws:List Y):Bool :=
 c4 (v7 ws) fun sz =>
  c4 (Nat.succ nk) fun maxNext =>
   f5 (o1 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (Av cell m60 guard maxNext sz ls pz next0 ws ws [] 0)
      (Bool.rec (motive:=fun _=>Bool)
       (B8 cell m60 m63 guard ls pz next0 ws ws [] 0)
       (R3 cell m60 guard ls pz next0 ws ws [] 0)
       isSmall)
      (Nat.beq sz (Nat.succ maxNext)))
     (Nat.beq (d5 ws) m60))
def S5 (cell target m60 m63:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ)
  (next0 next1:ℕ->ℕ->List Y->Bool) (ls pz:ℕ) (ws:List Y):Bool :=
 c4 (v7 ws) fun sz =>
  c4 (Nat.succ nk) fun maxNext =>
   f5 (o1 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (f5 (Bb cell m60 guard maxNext sz ls pz next1 ws ws [] 0)
        (Bj cell m60 m63 guard maxNext sz ls pz next0 ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool)
       (B8 cell m60 m63 guard ls pz next0 ws ws [] 0)
       (R3 cell m60 guard ls pz next0 ws ws [] 0)
       isSmall)
      (Nat.beq (d5 ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def i6 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List Y->Bool)×(ℕ->ℕ->List Y->Bool) :=
 B2 (Nat.land m60 c6) fun m63 =>
  Zq (Nat.ble m60 B9) fun isSmall =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List Y->Bool)×(ℕ->ℕ->List Y->Bool))
    (fun _ _ ws=>o1 target ws,fun _ _ ws=>o1 target ws)
    (fun k ih =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List Y->Bool)×(ℕ->ℕ->List Y->Bool))
      (fun _ _ ws=>o5 false target ngoal ws,fun _ _ ws=>o5 true target ngoal ws)
      (fun k1 _ =>
       Nat.rec (motive:=fun _=>(ℕ->ℕ->List Y->Bool)×(ℕ->ℕ->List Y->Bool))
        (fun _ _ ws=>v4 false cell target ngoal ws,fun _ _ ws=>v4 true cell target ngoal ws)
        (fun k2 _ =>
         Prod.rec (motive:=fun _=>(ℕ->ℕ->List Y->Bool)×(ℕ->ℕ->List Y->Bool))
          (fun ih0 ih1 =>
           (S3 cell target m60 m63 isSmall guard (Nat.succ (Nat.succ k2)) ih0,
            S5 cell target m60 m63 isSmall guard (Nat.succ (Nat.succ k2)) ih0 ih1))
          ih)
        k1)
      k)
def f9 (cell target ngoal m60 guard:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List Y):Bool :=
 if nb then (i6 cell target ngoal m60 guard k).2 ls pz ws
 else (i6 cell target ngoal m60 guard k).1 ls pz ws
theorem R4 (cell target ngoal m60 guard k:ℕ) :
  i6 cell target ngoal m60 guard (k+3) =
   (S3 cell target m60 (Nat.land m60 c6) (Nat.ble m60 B9) guard (k+2)
    (i6 cell target ngoal m60 guard (k+2)).1,
    S5 cell target m60 (Nat.land m60 c6) (Nat.ble m60 B9) guard (k+2)
    (i6 cell target ngoal m60 guard (k+2)).1
    (i6 cell target ngoal m60 guard (k+2)).2):=by
 unfold i6;rw [y5,F5]
def m2 (cell m60 guard nk:ℕ) (p:Bool×e7):List (Bool×e7) :=
 let sz:=v7 p.2.ws
 let maxNext:=Nat.succ nk
 if !p.1||Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (b6 false p.2.ws) m60 then
   (g9 cell m60 guard false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (g9 cell m60 guard true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (q8 cell m60 guard maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
theorem cT (cell target ngoal m60 guard k2:ℕ) (p:Bool×e7) :
  f9 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (o1 target p.2.ws||(m2 cell m60 guard (Nat.succ (Nat.succ k2)) p).any
    (fun q=>f9 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases hnb:p.1
 . unfold f9 m2
   simp only [hnb,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,R4]
   unfold S3
   simp only [i7,i0,e1,n8,Go,Bool.or_eq_true]
   intro h
   rcases h with hg | hrest
   . exact Or.inl hg
   . right
     cases hc:Nat.beq (b6 false p.2.ws) m60
     . simp [hc] at hrest
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at hrest ⊢
       cases hsz:Nat.beq (v7 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
       . simp only [hsz,↓reduceIte,Bool.false_eq_true] at hrest;exact hrest
       . simp only [hsz,↓reduceIte] at hrest
         rw [Nat.beq_eq.mp hsz]
         cases hm:Nat.ble m60 B9
         . simp only [hm,↓reduceIte,Bool.false_eq_true] at hrest
           exact Gh cell m60 (Nat.land m60 c6) guard (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz
            (i6 cell target ngoal m60 guard (Nat.succ (Nat.succ k2))).1 p.2.ws p.2.ws [] 0 hrest
         . simp only [hm,↓reduceIte] at hrest
           rw [Q8 cell m60 guard (Nat.succ (Nat.succ (Nat.succ k2)))] at hrest
           exact hrest
 . unfold f9 m2
   simp only [hnb,↓reduceIte,Bool.not_true,Bool.false_or,R4]
   unfold S5
   simp only [i7,i0,e1,n8,Gv,Hi,Bool.or_eq_true]
   intro h
   rcases h with hg | hrest
   . exact Or.inl hg
   . right
     cases hsz:Nat.beq (v7 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . simp only [hsz,↓reduceIte,Bool.false_eq_true,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true] at hrest ⊢
       exact hrest
     . simp only [hsz,↓reduceIte] at hrest ⊢
       cases hc:Nat.beq (b6 false p.2.ws) m60
       . simp [hc] at hrest
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at hrest ⊢
         rw [Nat.beq_eq.mp hsz]
         cases hm:Nat.ble m60 B9
         . simp only [hm,↓reduceIte,Bool.false_eq_true] at hrest
           exact Gh cell m60 (Nat.land m60 c6) guard (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz
            (i6 cell target ngoal m60 guard (Nat.succ (Nat.succ k2))).1 p.2.ws p.2.ws [] 0 hrest
         . simp only [hm,↓reduceIte] at hrest
           rw [Q8 cell m60 guard (Nat.succ (Nat.succ (Nat.succ k2)))] at hrest
           exact hrest
theorem bW (cell target ngoal m60 guard k:ℕ) (nb:Bool) (st0:e7)
  (hlow:∀ w ∈ st0.ws,i2 w) :
  (o1 target st0.ws||(m2 cell m60 guard (k+2) (nb,st0)).any
   (fun q=>f9 cell target ngoal m60 guard (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   f9 cell target ngoal m60 guard (k+3) nb st0.ls st0.pz st0.ws=true:=by
 cases nb
 . unfold f9 m2
   simp only [Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,R4]
   unfold S3
   simp only [i7,i0,e1,n8,Go,Bool.or_eq_true]
   intro h
   rcases h with hg | hrest
   . exact Or.inl hg
   . right
     cases hc:Nat.beq (b6 false st0.ws) m60
     . simp [hc] at hrest
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at hrest ⊢
       cases hsz:Nat.beq (v7 st0.ws) (Nat.succ (Nat.succ (k+2)))
       . simp only [hsz,↓reduceIte,Bool.false_eq_true];exact hrest
       . simp only [hsz,↓reduceIte]
         rw [Nat.beq_eq.mp hsz] at hrest
         cases Nat.ble m60 B9
         . exact Fp cell m60 guard (Nat.succ (k+2)) st0.ls st0.pz
            (i6 cell target ngoal m60 guard (k+2)).1 st0.ws st0.ws [] hlow (fun _ h=>nomatch h) hrest
         . rw [Q8 cell m60 guard (Nat.succ (k+2))];exact hrest
 . unfold f9 m2
   simp only [↓reduceIte,Bool.not_true,Bool.false_or,R4]
   unfold S5
   simp only [i7,i0,e1,n8,Gv,Hi,Bool.or_eq_true]
   intro h
   rcases h with hg | hrest
   . exact Or.inl hg
   . right
     cases hsz:Nat.beq (v7 st0.ws) (Nat.succ (Nat.succ (k+2)))
     . simp only [hsz,↓reduceIte,Bool.false_eq_true,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true] at hrest ⊢
       exact hrest
     . simp only [hsz,↓reduceIte] at hrest ⊢
       cases hc:Nat.beq (b6 false st0.ws) m60
       . simp [hc] at hrest
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at hrest ⊢
         rw [Nat.beq_eq.mp hsz] at hrest
         cases Nat.ble m60 B9
         . exact Fp cell m60 guard (Nat.succ (k+2)) st0.ls st0.pz
            (i6 cell target ngoal m60 guard (k+2)).1 st0.ws st0.ws [] hlow (fun _ h=>nomatch h) hrest
         . rw [Q8 cell m60 guard (Nat.succ (k+2))];exact hrest
theorem aK (cell target ngoal m60 guard k2:ℕ) (ps:List (Bool×e7))
  (hgoal:ps.all (fun p=>!o1 target p.2.ws)=true)
  (hkids:(ps.flatMap (m2 cell m60 guard (Nat.succ (Nat.succ k2)))).all
   (fun q=>!f9 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!f9 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at hgoal hkids ⊢
 intro p hp
 have hg:o1 target p.2.ws=false:=by simpa using hgoal p hp
 rw [Bool.not_eq_true']
 cases h:f9 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso
   have himp:=cT cell target ngoal m60 guard k2 p h
   rw [hg,Bool.false_or,List.any_eq_true] at himp
   obtain ⟨q,hq,hnq⟩:=himp
   have hm:q ∈ ps.flatMap (m2 cell m60 guard (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩
   have:=hkids q hm
   simp [hnq] at this
theorem Q9 (cell target ngoal m60 guard k2:ℕ) (rs:List e7)
  (hgoal:rs.all (fun s=>!o1 target s.ws)=true)
  (hkids:(rs.flatMap (fun s=>m2 cell m60 guard (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!f9 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!f9 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=aK cell target ngoal m60 guard k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using hgoal)
  (by simpa [List.flatMap_map,Function.comp] using hkids)
 simpa [List.all_map,Function.comp] using h1
def d6 (ws:List Y):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def q9 (m60 guard binit k:ℕ) (l:List Y):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (d6 l)) guard) guard &&
 Nat.beq (b6 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then v2 m60 l else true)
end FastEval
section Soundness
def K4 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,c1 x l ≤ 1/\(c1 x l=1->P l)
structure c9 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:Y):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=m8 pairs w.tt
 hhi:w.hi=m7 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 hlo0:w.lo0=w.lo&&&c6
 hhi0:w.hi0=w.hi&&&c6
 hs00:w.s00=w.s0&&&c6
 ha:K4 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:K4 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma cW {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:Y}
 (hw:c9 M pairs lanes w):i2 w:=⟨hw.hlo0,hw.hhi0,hw.hs00⟩
lemma u6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:Y}
  (hw:c9 M pairs lanes w) :
  K4 w.c lanes.length (fun l=>d8 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ B7 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,K1]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=Bc ha1 hb1
 refine ⟨h1,fun he=>(n7 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma x7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:Y}
  (hw:c9 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,l9,l8]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma R5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:Y}
  (hw:c9 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,l9,l8]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma J7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:Y}
  (hw:c9 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,l9,l8]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma dS {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:Y}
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
 . rw [l7,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,dN]
 . rw [ha.hhi,hb.hhi,dL]
 . dsimp only;rw [ha.hlo0,hb.hlo0,p9]
 . dsimp only;rw [ha.hhi0,hb.hhi0,p9]
 . dsimp only;rw [ha.hlo0,hb.hlo0,ha.hhi0,hb.hhi0,p9,p9,v5,p9]
 . refine ⟨B7 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [K1]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=Bc u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [l7]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨J4 ha.hb.1,fun l hl=>?_⟩
   rw [x9]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=Ax u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [l7,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma dY {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:Y}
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
 . rw [m5,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,dW]
 . rw [ha.hhi,hb.hhi,dU]
 . dsimp only;rw [ha.hlo0,hb.hlo0,o3]
 . dsimp only;rw [ha.hhi0,hb.hhi0,o3]
 . dsimp only;rw [ha.hlo0,hb.hlo0,ha.hhi0,hb.hhi0,o3,o3,v5,p9]
 . refine ⟨J4 ha.ha.1,fun l hl=>?_⟩
   rw [x9]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=Ax u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [m5,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨B7 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [K1]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=Bc u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [m5]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,y0 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,y0 (by rw [Nat.and_assoc,Nat.and_self])]
lemma dT {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:Y}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:c9 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let m63:=m60&&&c6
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
 . rw [ha.hlo,dO (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,dM (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,l9,l8]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . dsimp only;rw [ha.hlo0,v5]
 . dsimp only;rw [ha.hhi0,v5]
 . dsimp only;rw [ha.hlo0,ha.hhi0,v5,v5,v5,p9]
   rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,l9,l8]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> cases c6.testBit r <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [K0 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [K0 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma aM {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:Y}
  (ha:c9 M pairs lanes a) (hb:c9 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c1 (a.c&&&b.c) l ≤ c1 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,x9,K1]
 . exact bB h1 h2 h3 h4
 . exact bK h1 h2 h3 h4
lemma dI (M p q a b z:ℕ) (hz:z ∈ d2 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma dR (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d9 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d9,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma E9 (M p q a b z:ℕ) (hz:z ∈ d2 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma dB (M p q a b z:ℕ) (hz:z ∈ d2 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma E3 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List Y} (hwf:∀ w ∈ ws,c9 M pairs lanes w)
  (h:f4 (d2 M) (d9 M) target nu zs (ws.map Y.tt).toFinset) :
  b6 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [u7,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=aA (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (dI M pairs[r].1 pairs[r].2) (dR M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [J7 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d7 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [J7 (hwf w hw)] at hwr;simp [hr] at hwr
lemma Al {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List Y} (hwf:∀ w ∈ ws,c9 M pairs lanes w)
  (h:f4 (d2 M) (d9 M) target 0 zs (ws.map Y.tt).toFinset) :
  b6 false ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [u7,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=aB (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (E9 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [x7 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [x7 (hwf w hw)] at hwr;simp [hr] at hwr
lemma J6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List Y} (hnd:(ws.map Y.tt).Nodup)
  (hwf:∀ w ∈ ws,c9 M pairs lanes w)
  (h:f4 (d2 M) (d9 M) target nu zs (ws.map Y.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k+1) :
  b6 false ws=2^pairs.length - 1:=by
 have hcard_le:=l4 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [u7,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Ak (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (E9 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [x7 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [x7 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Zv {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),f4 (d2 M) (d9 M) target nu zs s->s.card=zs.length ->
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
    have htcard:=l4 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w,hw,hd⟩:=Ak (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (E9 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases E9 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases E9 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases dB M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
        . have hRrest:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
          have hSrest:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
          exact ⟨R',S',hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),hdisj,hcov⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=l4 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
    obtain ⟨w,hw,hd⟩:=Ak (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (E9 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma S4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List Y) (hwf:∀ w ∈ rest,c9 M pairs lanes w)
  (R S:Finset ℕ) (r0 sA:ℕ)
  (hR:R ⊆ (rest.map Y.tt).toFinset) (hS:S ⊆ (rest.map Y.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor r0 sA) (b6 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,f3,f3]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,u7,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [J7 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [J7 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(d7 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(d7 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [J7 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma aG {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List Y),(ws.map Y.tt).Nodup->(∀ w ∈ ws,c9 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (r0 sA:ℕ),
   R ⊆ (ws.map Y.tt).toFinset->S ⊆ (ws.map Y.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) ->
   E6 (2^pairs.length - 1) ws r0 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S r0 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,f3];apply Nat.eq_of_testBit_eq;intro r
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
  have hnd':w.tt ∉ rest.map Y.tt/\(rest.map Y.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (B2 (Nat.land w.hi w.s1) (fun wA=>B2 (b6 true rest) (fun suf =>
   fun r0 sA=>Bool.rec (c4 (Nat.lor r0 w.s0) (fun r1=>c4 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (f5
     (Bool.rec false (E6 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (E6 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (E6 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (E6 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 r0))))
    true (Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1))))) r0 sA=true
  simp only [y5,i7,e1]
  by_cases hdone:Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map Y.tt).toFinset->A.erase w.tt ⊆ (rest.map Y.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length ≤ r->(Nat.lor r0 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [f3,Nat.testBit_lor,x7 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length ≤ r->r0.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [f3,Nat.testBit_lor,f6,R5 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor r0 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [f3,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [f3,Nat.testBit_lor,x7 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),r0.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [f3,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [f3,Nat.testBit_lor,f6,R5 hwf_w];simp [hr,hu1,hu2]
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
       . right;left;rw [f3,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,f3,Nat.testBit_lor,x7 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [f3,Nat.testBit_lor,f6,R5 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=S4 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
         . left;rw [f3,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [f3,Nat.testBit_lor,x7 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,f3,Nat.testBit_lor,f6,R5 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=S4 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,i0,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map Y.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=S4 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map Y.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=S4 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma Aj {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List Y} (hnd:(ws.map Y.tt).Nodup)
  (hwf:∀ w ∈ ws,c9 M pairs lanes w)
  (h:f4 (d2 M) (d9 M) target nu zs (ws.map Y.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k) :
  v2 (2^pairs.length - 1) ws=true:=by
 unfold v2;rw [e1]
 by_cases h0:Nat.beq (b6 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=l4 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=J6 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Zv hp zs nu (ws.map Y.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact aG ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma Am {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List Y}
  (hnd:(ws.map Y.tt).Nodup)
  (h:f4 (d2 M) (d9 M) target nb.toNat zs (ws.map Y.tt).toFinset) (hle:zs.length ≤ 1) :
  o5 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=R0 hnd h
  simp [o5,i0,ha]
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
    have hs':(ws.map Y.tt).toFinset={a,b}:=by simpa using hs
    have hlen:ws.length=2:=by
     rw [← List.length_map Y.tt,← List.toFinset_card_of_nodup hnd,hs',Finset.card_pair hab]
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
     simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [o5,i0,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [o5,i0,Bool.or_eq_true,Nat.beq_eq,f6];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [o5,i0,Bool.or_eq_true,Nat.beq_eq,f3];right;rw [h1,h2,Nat.or_comm,← he]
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
     have hs':(ws.map Y.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=R0 hnd hs'
     simp only [d9,Finset.mem_filter,Finset.mem_singleton] at hz
     have hae:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
     simp [o5,i0,hx,hae]
lemma Gd {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List Y}
  (hnd:(ws.map Y.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:f4 (d2 M) (d9 M) target nb.toNat zs (ws.map Y.tt).toFinset) (hle:zs.length ≤ 2) :
  v4 nb M target (M^^^target) ws=true:=by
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
 . have hr1:=Am hnd h h1
   cases ws with
   | nil=>simp [o5] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [v4,o5] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [o5,i0,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [v4,i7,i0,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [o5] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=l4 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    have hex2:∃ isU1 isU2 s1 f0,
      isU1.toNat+isU2.toNat ≤ nb.toNat /\
      k9 (d2 M) (d9 M) isU1 (ws.map Y.tt).toFinset z1 s1 /\
      k9 (d2 M) (d9 M) isU2 s1 z2 f0/\f0={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨f0,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩ | ⟨hp1,hs1,⟨f0,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩⟩
     . exact ⟨false,false,s1,f0,by simp,hs1,hs2,htl⟩
     . exact ⟨false,true,s1,f0,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,false,s1,f0,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,true,s1,f0,by cases nb <;> simp at hp1 hp2,hs1,hs2,htl⟩
    obtain ⟨isU1,isU2,s1,f0,hnu12,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩:=hex2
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
       simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
       simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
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
       simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
       have htz:target=z1&&&w\/target=z1|||w:=by
        rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact hz2.1
        . rcases hz2.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have habsorb:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [v4,i7,i0,Bool.or_eq_true,Nat.beq_eq,f6,f3]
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
        simp only [v4,i7,i0,Bool.or_eq_true,Nat.beq_eq,f6,f3,o8]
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
        simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
        have htz:target=z1&&&w\/target=z1|||w:=by
         rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact hz2.1
         . rcases hz2.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [v4,i7,i0,Bool.or_eq_true,Nat.beq_eq,f6,f3,o8]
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
       simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
       have htz:target=z1&&&c\/target=z1|||c:=by
        rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact hz2.1
        . rcases hz2.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [v4,i7,i0,Bool.or_eq_true,Nat.beq_eq,f6,f3]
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
def e5 (ws:List Y) (l:ℕ):ℕ:=(ws.map fun w=>c1 w.c l).sum
lemma aT {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List Y} (hnd:(ws.map Y.tt).Nodup) (hwf:∀ w ∈ ws,c9 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  e5 ws l ≤ ((ws.map Y.tt).toFinset.filter (fun t=>d8 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [e5]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(u6 hwf_w).2 l hl
  simp only [e5,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map Y.tt).toFinset.filter (fun t=>d8 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:d8 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold e5 at iht;omega
  . have hc0:c1 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
def l3 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List Y):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  c1 pz l ≤ 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu ≤ 1 /\
   h6 (d2 M_l) (d9 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,f7 M_l av (w.tt&&&M_l)) /\
   c1 pz l+lb_l+e5 ws l=32+u+k
lemma bC {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List Y}
  (h:l3 avM_fn lanes k nu2 pz ws) (hle:nu1 ≤ nu2) :
  l3 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩
 obtain ⟨h62,u,un,av,hun,hr,hav,heq⟩:=h.2 l hl
 exact ⟨h62,u,un,av,by omega,hr,hav,heq⟩
lemma J8 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f8 (d2 p.1) (d9 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List Y}
  (hnd:(ws.map Y.tt).Nodup) (hwf:∀ w ∈ ws,c9 M pairs lanes w)
  (hinv:l3 avM_fn lanes k nu pz ws)
  (htr:f4 (d2 M) (d9 M) target nu zs (ws.map Y.tt).toFinset) (hle:zs.length ≤ k) :
  pz&&&g0 lanes.length=g0 lanes.length:=by
 rw [x6 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map Y.tt).toFinset,f7 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Fn hsub_l ht0_l ht1_l zs nu (ws.map Y.tt).toFinset av htr hav_fs
 have hb_all:=Gk hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2 ≤ u+m:=by
  by_contra hlt
  exact hno (R8 hb_all (by omega) hun)
 have hfc:=aT hnd hwf hl
 omega
lemma aP {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List Y} {a b:Y} :
  ∀ (l1 acc:List Y) (accCut:ℕ) (post:List Y) (c:e7),
   (c ∈ g5 cell m60 guard d maxNext sz ls pz ws a b (d7 d a) (d7 d b)
      (Nat.lor accCut (b6 d l1)) (g7 pre (l1.reverse++acc) post) post false \/
    c ∈ g5 cell m60 guard d maxNext sz ls pz ws a b (d7 d a) (d7 d b)
      (Nat.lor accCut (b6 d l1)) (g7 pre (l1.reverse++acc) post) post true) ->
   c ∈ h9 cell m60 guard d maxNext sz ls pz ws a (d7 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,h9,List.mem_append,List.reverse_nil,C1,f3,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,h9,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d7 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,m6,f3,Nat.or_assoc] using hc
lemma aQ {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List Y} {a b:Y} :
  ∀ (l0 acc:List Y) (accCut:ℕ) (l1 post:List Y) (c:e7),
   (c ∈ g5 cell m60 guard d maxNext sz ls pz ws a b (d7 d a) (d7 d b)
      (Nat.lor (Nat.lor accCut (b6 d l0)) (b6 d l1)) (g7 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ g5 cell m60 guard d maxNext sz ls pz ws a b (d7 d a) (d7 d b)
      (Nat.lor (Nat.lor accCut (b6 d l0)) (b6 d l1)) (g7 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ g9 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,g9,List.mem_append,List.reverse_nil,C1,f3,Nat.or_zero] at hc ⊢
  left;exact aP l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,g9,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d7 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,m6,f3,Nat.or_assoc] using hc
lemma bT {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List Y} {a:Y} :
  ∀ (l0 acc:List Y) (accCut:ℕ) (post:List Y) (c:e7),
   c ∈ C0 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut (b6 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ q8 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,q8,List.mem_append,List.reverse_nil,C1,f3,Nat.or_zero] at hc ⊢
  left;exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,q8,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut y.s0) post c
  simpa [List.reverse_cons,List.append_assoc,m6,d7,f3,Nat.or_assoc] using hc
lemma Gr {l1 l2:List Y} (hp:l1.Perm l2) (l:ℕ):e5 l1 l=e5 l2 l :=
 (hp.map _).sum_eq
lemma Zz {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List Y} {a b nw:Y} (isOr:Bool)
  (hwf_a:c9 M pairs lanes a) (hwf_b:c9 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ d2 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:l3 avM_fn lanes (k+1) nu pz ws)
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
  l3 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,c1 pz0 l ≤ 62 /\
   c1 pz0 l+c1 nw.c l=c1 pz l+c1 (a.c&&&b.c) l):=by
 have hac_bl:=u6 hwf_a
 have hbc_bl:=u6 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=J4 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact B7 (B7 hwf_a.ha.1 hwf_b.ha.1) (J4 hwf_a.hb.1)
  . exact B7 (J4 hwf_a.ha.1) (B7 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,c1 nw.c l ≤ 1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,x9,K1]
  . exact bZ h1 h2 h3 h4
  . exact cA h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,c1 (a.c&&&b.c) l ≤ 1:=by
  intro l hl;rw [x9]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (Ax h1 h2).1
 have hadd:=Ft lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=i3 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=aM hwf_a hwf_b isOr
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
    h6 (d2 M_l) (d9 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),f7 M_l av' (w.tt&&&M_l)) /\
    c1 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+e5 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:e5 ws l=c1 a.c l+c1 b.c l+e5 r l:=by
   rw [Gr hperm l];simp only [e5,List.map_cons,List.sum_cons];omega
  have hsum_nwr:e5 (nw::r) l=c1 nw.c l+e5 r l:=by
   simp only [e5,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:c1 a.c l=0/\c1 b.c l=0
  . rcases Gb av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,hun,Fw hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:c1 (a.c&&&b.c) l=0:=by rw [x9,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,hun,Fz hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:c1 (a.c&&&b.c) l=0:=by rw [x9,hboth0.1,hboth0.2];rfl
        omega
  . have hone:c1 a.c l=1\/c1 b.c l=1:=by omega
    have hz_in:f7 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (n7 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [l7,h0];left;simp
         . rw [m5,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [l7,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [m5,h1,Nat.or_comm,y0 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (n7 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [l7,h0];left;simp
         . rw [m5,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [l7,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [m5,h1,y0 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,hun,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(bY hca1 hcb1).2 hone
      rw [x9] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=i3 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:e5 (nw::b::r) l=c1 b.c l+e5 (nw::r) l:=by
    simp only [e5,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=i3 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:e5 (nw::a::r) l=c1 a.c l+e5 (nw::r) l:=by
    simp only [e5,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=i3 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=i3 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:e5 (nw::a::b::r) l=c1 a.c l+c1 b.c l+e5 (nw::r) l:=by
    simp only [e5,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma aH {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List Y} {a nw:Y}
  (hwf_a:c9 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d9 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:l3 avM_fn lanes (k+1) 1 pz ws)
  (hge32:∀ l < lanes.length,32 ≤ c1 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  l3 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,c1 pz0 l ≤ 62/\c1 pz0 l=c1 pz l - c1 a.c l):=by
 have hac_bl:=u6 hwf_a
 have hsub0:=i3 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 ≤ 1 /\
    h6 (d2 M_l) (d9 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),f7 M_l av' (w.tt&&&M_l)) /\
    c1 (pz - a.c) l+lb_l+e5 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:e5 ws l=c1 a.c l+e5 r l:=by
   rw [Gr hperm l];simp only [e5,List.map_cons,List.sum_cons]
  have hsum_nwr:e5 (nw::r) l=c1 a.c l+e5 r l:=by
   simp only [e5,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:c1 a.c l=0
  . rcases Gc (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Fw hr_av,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Ga hr_av ha' hz',?_,by omega⟩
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
    have hz_in:f7 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,K0 (hL_sub _ hmem)]
     rcases (n7 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
 . have hsa:=i3 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:e5 (nw::a::r) l=c1 a.c l+e5 (nw::r) l:=by
    simp only [e5,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma cL {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f8 (d2 p.1) (d9 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List Y}
  (hnd:(ws.map Y.tt).Nodup) (hwf:∀ w ∈ ws,c9 M pairs lanes w)
  (hinv:l3 avM_fn lanes (k+3) nb.toNat pz ws)
  (hpor:h7 (d2 M) (d9 M) target nb.toNat ls zs (ws.map Y.tt).toFinset)
  (hle:zs.length ≤ k+3) (hng:ws.map Y.tt≠[target]) :
  ∃ (c:e7) (nb':Bool),
   (if !nb||Nat.beq ws.length (k+4) then
     b6 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ g9 M (2^pairs.length - 1) (g0 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ g9 M (2^pairs.length - 1) (g0 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ q8 M (2^pairs.length - 1) (g0 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length ≤ k+2 /\
    (c.ws.map Y.tt).Nodup/\(∀ w ∈ c.ws,c9 M pairs lanes w) /\
    l3 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    h7 (d2 M) (d9 M) target nb'.toNat c.ls zs' (c.ws.map Y.tt).toFinset:=by
 have htr:=i5 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=R0 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=g0 lanes.length
  have hge32:∀ l < lanes.length,32 ≤ c1 pz l :=
   (x6 lanes.length pz hinv.1).mp (J8 hL_ok hnd hwf hinv htr hle)
  have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at hle;omega
  have hmem_chk:∀ (nu_c:ℕ) (rest:Finset ℕ) (htl_tr:f4 (d2 M) (d9 M) target nu_c zs' (insert z rest))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List Y),
    (cws.map Y.tt).Nodup->(∀ w ∈ cws,c9 M pairs lanes w) ->
    (cws.map Y.tt).toFinset=insert z rest ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ o2 m60 chkT chkS cls cpz cws:=by
   intro nu_c rest htl_tr chkT chkS cls cpz cws hnc hwfc hfc hT hS
   unfold o2;cases chkT
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=Aj hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=J6 hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases hpor with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
            ⟨hpos,⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩⟩
  . have htl_tr:=i5 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htr_card:=l4 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have ha_mem:a_tt ∈ ws.map Y.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have hb_mem:b_tt ∈ ws.map Y.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
    obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
    have hwab:wa≠wb:=fun he=>hab_tt (congrArg Y.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:Y} {l0 l1 post:List Y},
      nu_out ≤ nb.toNat ->
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map Y.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ d2 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      h7 (d2 M) (d9 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List Y,(cws.map Y.tt).Nodup->(∀ w ∈ cws,c9 M pairs lanes w) ->
       (cws.map Y.tt).toFinset=insert z rest->b6 d cws=m60) ->
      ∃ c ∈ g9 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length ≤ k+2 /\
        (c.ws.map Y.tt).Nodup/\(∀ w ∈ c.ws,c9 M pairs lanes w) /\
        l3 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        h7 (d2 M) (d9 M) target nu_out c.ls zs' (c.ws.map Y.tt).toFinset:=by
     intro d nu_out a b l0 l1 post hnu_le hws hset hz' hpor_ab htl_por_out hcut_c
     have htl_tr_out:=i5 htl_por_out
     let r:=l0++l1++post
     have hperm:ws.Perm (a::b::r):=by
      rw [hws]
      have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle
      have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have hnd_abr:((a::b::r).map Y.tt).Nodup:=(hperm.map Y.tt).nodup_iff.mp hnd
     have ha_nr:a.tt ∉ r.map Y.tt:=fun hm=>(List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
     have hb_nr:b.tt ∉ r.map Y.tt:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
     have hr_nd:(r.map Y.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
     have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp hnd_abr).1 (by simp [he])
     have hr_len:ws.length=r.length+2:=by simpa using hperm.length_eq
     have hwf_a:c9 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:c9 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,c9 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:h5 M z ws=true :=
      Gq hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:i4 ls a.tt b.tt z=true:=dP ls a.tt b.tt z hpor_ab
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
     let nw:Y:=⟨z,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,za,zb,zc⟩
     have hwf_nw:c9 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact dS hwf_a hwf_b
      . subst hz_eq;exact dY hwf_a hwf_b
     have henne:∀ v,v ∈ r.map Y.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v
      have hbase:(ws.map Y.tt).toFinset=insert a.tt (insert b.tt (r.map Y.tt).toFinset):=by
       ext x;simp [(hperm.map Y.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map Y.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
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
     have hli:=Zz (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm (bC hinv hnu_le) hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map Y.tt).Nodup/\(∀ w ∈ cws,c9 M pairs lanes w) /\
       (cws.map Y.tt).toFinset=insert z rest/\cws.length ≤ k+3:=by
      have hz_nr:z ∉ r.map Y.tt:=fun hm=>hzr (henne z |>.mp hm).1
      have hz_na:z≠a.tt:=fun he=>hout (hset ▸ by simp [he])
      have hz_nb:z≠b.tt:=fun he=>hout (hset ▸ by simp [he])
      cases hka:keepA <;> cases hkb:keepB
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::r).map Y.tt).Nodup:=List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
        have hfs_c:((nw::r).map Y.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have hlen_c:(nw::r).length ≤ k+3:=by
         rw [← List.length_map Y.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::r,pz0,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::b::r).map Y.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_nb,hz_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩
        have hfs_c:((nw::b::r).map Y.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have hlen_c:(nw::b::r).length ≤ k+3:=by
         rw [← List.length_map Y.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::r).map Y.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
        have hfs_c:((nw::a::r).map Y.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have hlen_c:(nw::a::r).length ≤ k+3:=by
         rw [← List.length_map Y.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::b::r).map Y.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nb,hz_nr],List.nodup_cons.mpr ⟨by simp [hab',ha_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩⟩
        have hfs_c:((nw::a::b::r).map Y.tt).toFinset=insert z rest:=by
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
         rw [← List.length_map Y.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
     obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:=h_cws_def
     have hstep_inv':l3 avM_fn lanes (k+2) nu_out cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=J8 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr_out) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [x6 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(x6 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hsub_le:c1 cpz l ≤ c1 pz0 l:=by
       rw [hcpz_eq]
       have hac_bl:=u6 hwf_a;have hbc_bl:=u6 hwf_b
       have h31:∀ j < lanes.length,31 ≤ c1 pz0 j:=by
        intro j hj
        have hq:c1 pz0 j+c1 nw.c j=c1 pz j+c1 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=hge32 j hj
        have:=(u6 hwf_nw).2 j hj |>.1
        omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(i3 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(i3 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=i3 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=i3 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=h31 j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have hcut:b6 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (b6 d l0)) (b6 d l1)) (b6 d post)=b6 d r:=by
      simp [r,R7,Nat.or_assoc]
     have hbin:⟨z,cpz,cws⟩ ∈ g5 M m60 gd d (k+3) ws.length ls pz ws a b (d7 d a) (d7 d b)
       (Nat.lor (Nat.lor 0 (b6 d l0)) (b6 d l1)) r post isOr:=by
      unfold g5
      have hpor':i4 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [f6,f3,← hz_eq] using hpor_b
      have hfr':h5 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [f6,f3,← hz_eq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
      have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b6 d l0)) (b6 d l1)) (b6 d post)) (if d then zs1 else zs0) =
        d7 d nw|||b6 d r:=by
       rw [hbase_cut,f3,Nat.or_comm];cases d <;> rfl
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
        Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩:Y)=nw:=by
       cases isOr <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,zlo0,zhi0,zs00,za,zb,zc,f6,f3,o8]
      have hz_if:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       cases isOr <;> simp [hz_eq]
      have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))=pz0:=by
       cases isOr <;> rfl
      simp only [hpz0_if,hcond_pz0,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b6 d l0)) (b6 d l1)) (b6 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        d7 d nw|||b6 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,f6,f3,o8] using hbase_eq
      rw [hnw_eq,hz_if,hbase_if]
      simp only [List.mem_append]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
      . subst hcws_eq;subst hcpz_eq
        left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (d7 d nw|||b6 d r) m60=true:=by simpa [Nat.beq_eq,m6] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d7 d nw|||b6 d r) (d7 d b)) m60=true:=by
         rw [Nat.beq_eq,f3,← hcut,m6,m6]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d7 d nw).testBit i <;> cases (b6 d r).testBit i <;> cases (d7 d b).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d7 d nw|||b6 d r) (d7 d a)) m60=true:=by
         rw [Nat.beq_eq,f3,← hcut,m6,m6]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d7 d nw).testBit i <;> cases (b6 d r).testBit i <;> cases (d7 d a).testBit i <;> rfl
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
     have hmem_out:⟨z,cpz,cws⟩ ∈ g9 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ g9 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply aQ l0 [] 0 l1 post ⟨z,cpz,cws⟩
       have hrEq:g7 (l0.reverse++[]) l1.reverse post=r:=by simp [g7,r]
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
    . have hcut_ws:b6 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
       . cases nb with
         | false=>exact Al hp hwf htr
         | true=>simp at hnb0
       . exact J6 hp hnd hwf htr hle (Nat.beq_eq.mp htight)
      have htl_por0:h7 (d2 M) (d9 M) target 0 z zs' (insert z rest):=by
       rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
       . cases nb with
         | false=>simpa using htl_por
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
         have hwr:ws.length ≤ rest.card+2:=by
          rw [← List.length_map Y.tt,← List.toFinset_card_of_nodup hnd,hs]
          have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
          have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have hclen:(insert z rest).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem hzr];omega
         exact aJ htl_por hclen
      have hcut_child:∀ (cws:List Y),(cws.map Y.tt).Nodup->(∀ w ∈ cws,c9 M pairs lanes w) ->
        (cws.map Y.tt).toFinset=insert z rest->b6 false cws=m60:=fun cws _ hwfc hfc =>
       Al hp hwfc (hfc ▸ i5 htl_por0)
      obtain ⟨l0,l1,post,hws | hws⟩:=Hf hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws hs hz hpor_pair htl_por0 hcut_child
        exact ⟨c,false,by simp [hmono,hcut_ws,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws (by rw [hs,Finset.pair_comm]) (Hd M wa.tt wb.tt ▸ hz) (by tauto) htl_por0 hcut_child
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
      obtain ⟨l0,l1,post,hws | hws⟩:=Hf hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws hs hz hpor_pair htl_por (fun _ _ hwfc hfc=>E3 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws (by rw [hs,Finset.pair_comm]) (Hd M wa.tt wb.tt ▸ hz) (by tauto) htl_por (fun _ _ hwfc hfc=>E3 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at hpos
    | true =>
     have htl_por0:h7 (d2 M) (d9 M) target 0 z zs' (insert z rest):=by simpa using htl_por
     have htl_tr0:=i5 htl_por0
     have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
     have htr_card:=l4 htl_tr0
     rw [Finset.card_insert_of_notMem hzr] at htr_card
     have ha_mem:a_tt ∈ ws.map Y.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
     have hz_props:=Finset.mem_filter.mp hz
     have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
     have hws_le:ws.length ≤ k+3:=by
      rw [← List.length_map Y.tt,← List.toFinset_card_of_nodup hnd,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have hfr:h5 M z ws=true :=
      Gq hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_u:C3 ls a.tt z=true:=dE ls a.tt z (by
      rcases hpor_c with h0 | hm | hlt
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr hlt))
     obtain ⟨l0,post,hws⟩:=List.append_of_mem ha_in
     let r:=l0++post
     have hperm:ws.Perm (a::r):=by rw [hws];exact List.perm_middle
     have hnd_ar:((a::r).map Y.tt).Nodup:=(hperm.map Y.tt).nodup_iff.mp hnd
     have ha_nr:a.tt ∉ r.map Y.tt:=(List.nodup_cons.mp hnd_ar).1
     have hr_nd:(r.map Y.tt).Nodup:=(List.nodup_cons.mp hnd_ar).2
     have hr_len:ws.length=r.length+1:=by simpa using hperm.length_eq
     have hwf_a:c9 M pairs lanes a:=hwf a ha_in
     have hwf_r:∀ w ∈ r,c9 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     let m63:=m60&&&c6
     let zlo0:=m63^^^a.lo0
     let zhi0:=m63^^^a.hi0
     let nw:Y:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,zlo0,zhi0,zlo0&&&(zlo0^^^zhi0),a.b,a.a,a.c⟩
     have hwf_nw:c9 M pairs lanes nw:=by
      subst hzeq
      exact dT (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
     have henne:∀ v,v ∈ r.map Y.tt<->v ∈ rest/\v≠a.tt:=by
      intro v
      have hbase:(ws.map Y.tt).toFinset=insert a.tt (r.map Y.tt).toFinset:=by
       ext x;simp [(hperm.map Y.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map Y.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← hbase,← hs]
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
     have hli:=aH (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have hz_nr:z ∉ r.map Y.tt:=fun hm=>hzr (henne z |>.mp hm).1
     have hz_na:z≠a.tt:=fun he=>hout (hs ▸ by simp [he])
     let cws:=if keepA then nw::a::r else nw::r
     let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
     have hnd_c:(cws.map Y.tt).Nodup:=by
      cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . exact List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
     have hwfc:∀ w ∈ cws,c9 M pairs lanes w:=by
      cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw
     have hfc:(cws.map Y.tt).toFinset=insert z rest:=by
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
      rw [← List.length_map Y.tt,← List.toFinset_card_of_nodup hnd_c,hfc,Finset.card_insert_of_notMem hzr];omega
     have hcpz_gd:cpz&&&gd=gd:=J8 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr0) hle'
     have hpz0_gd:(pz - a.c)&&&gd=gd:=by
      rw [x6 lanes.length (pz - a.c) hpz0_lt]
      intro l hl
      have h32c:=(x6 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
      cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=u6 hwf_a
        have hsa:=i3 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have hcut0:b6 false cws=m60:=Al hp hwfc (hfc ▸ htl_tr0)
     have hbase_cut:Nat.lor (Nat.lor 0 (b6 false l0)) (b6 false post)=b6 false r:=by
      simp [r,R7]
     have hun:⟨z,cpz,cws⟩ ∈ C0 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (b6 false l0)) r post:=by
      unfold C0
      have hpor':C3 ls a.tt (Nat.xor M a.tt)=true:=by simpa [o8,← hzeq] using hpor_u
      have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hfr':h5 M (Nat.xor M a.tt) ws=true:=by simpa [o8,← hzeq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
      have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,
        Nat.xor (Nat.land m60 c6) a.lo0,Nat.xor (Nat.land m60 c6) a.hi0,
        Nat.land (Nat.xor (Nat.land m60 c6) a.lo0) (Nat.xor (Nat.xor (Nat.land m60 c6) a.lo0) (Nat.xor (Nat.land m60 c6) a.hi0)),
        a.b,a.a,a.c⟩:Y)=nw:=by
       simp [nw,hzeq,m63,zlo0,zhi0,f6,o8]
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (b6 false l0)) (b6 false post)) (Nat.land a.hi a.s1) =
        d7 false nw|||b6 false r:=by
       rw [hbase_cut,f3,Nat.or_comm];rfl
      rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
      cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
      . left
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
        have hcut_b:Nat.beq (d7 false nw|||b6 false r) m60=true:=by simpa [Nat.beq_eq,m6] using hcut0
        simp [hle_b,hcut_b]
      . right
        have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d7 false nw|||b6 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,f3,← hcut0,m6,m6]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         change ((d7 false nw).testBit i||(b6 false r).testBit i||(d7 false a).testBit i) =
             ((d7 false nw).testBit i||((d7 false a).testBit i||(b6 false r).testBit i))
         cases (d7 false nw).testBit i <;> cases (b6 false r).testBit i <;> cases (d7 false a).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have hmem_un:⟨z,cpz,cws⟩ ∈ q8 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ q8 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply bT l0 [] 0 post ⟨z,cpz,cws⟩
       simpa [r] using hun
      rwa [← hws] at htmp
     have hne_cap:Nat.beq ws.length (k+4)=false:=by
      cases hb:Nat.beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [hne_cap,hmem_un,m60,gd],zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por0⟩
theorem Gj {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f8 (d2 p.1) (d9 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List Y),
   (ws.map Y.tt).Nodup->(∀ w ∈ ws,c9 M pairs lanes w) ->
   l3 avM_fn lanes k nb.toNat pz ws ->
   h7 (d2 M) (d9 M) target nb.toNat ls zs (ws.map Y.tt).toFinset ->
   zs.length ≤ k ->
   f9 M target (M^^^target) (2^pairs.length - 1) (g0 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=R0 hnd hpor
  cases nb <;> simp [f9,i6,y5,F5,Gy,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . unfold f9 i6;simp only [y5,F5,Bool.false_eq_true,↓reduceIte];exact Am hnd (i5 hpor) hle
   . unfold f9 i6;simp only [y5,F5,↓reduceIte];exact Am hnd (i5 hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . unfold f9 i6;simp only [y5,F5,Bool.false_eq_true,↓reduceIte];exact Gd hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (i5 hpor) hle
    . unfold f9 i6;simp only [y5,F5,↓reduceIte];exact Gd hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (i5 hpor) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    apply bW M target (M^^^target) (2^pairs.length - 1) (g0 lanes.length) k nb ⟨ls,pz,ws⟩
     (fun w hw=>cW (hwf w hw))
    rw [Bool.or_eq_true]
    by_cases hg:ws.map Y.tt=[target]
    . left;simp [Gy,hg]
    . right
      obtain ⟨c,nb',hmem,zs',hle',hnc,hwfc,hinvc,hporc⟩:=cL hp hL_ok hnd hwf hinv hpor hle hg
      unfold m2
      simp only [dV]
      by_cases hmono:(!nb||Nat.beq ws.length (k+4))=true
      . simp only [hmono,↓reduceIte] at hmem ⊢
        obtain ⟨hcut_ws,rfl,hcb⟩:=hmem
        have hcb_eq:Nat.beq (b6 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr hcut_ws
        simp only [hcb_eq,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true]
        exact ⟨c,hcb,ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
      . simp only [hmono,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true,List.any_eq_true] at hmem ⊢
        rcases hmem with ⟨rfl,hcb⟩ | ⟨rfl,hcu⟩
        . left;exact ⟨c,hcb,ih true c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
        . right;exact ⟨c,hcu,ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def u9 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*u9 tt rest
def v0 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*v0 tt rest
lemma aW (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  K4 (u9 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [u9],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold u9
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [l6];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*u9 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,f6] using he
    | succ l =>
     rw [l5]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*u9 tt rest)/64 =
       u9 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma aX (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  K4 (v0 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [v0],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold v0
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [l6];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*v0 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,f6] using he
    | succ l =>
     rw [l5]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*v0 tt rest)/64 =
       v0 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma K3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List Y} (hwf:∀ w ∈ ws,c9 M pairs lanes w) (hlen:ws.length ≤ 63) :
  d6 ws < 64^lanes.length /\
  ∀ l < lanes.length,c1 (d6 ws) l=e5 ws l/\e5 ws l ≤ ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [d6,e5,S2],by simp [e5]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=u6 hwf_w
  have hadd:=Ft lanes.length w.c (d6 rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change c1 (w.c+d6 rest) l=c1 w.c l+e5 rest l /\
   c1 w.c l+e5 rest l ≤ rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def f2:ℕ:=36
def b2:ℕ:=68719476735
def f1:ℕ:=7938485736
lemma dC:b2=2^f2 - 1:=by decide +kernel
lemma y2 (r:ℕ):b2.testBit r=decide (r < f2):=by
 rw [dC,Nat.testBit_two_pow_sub_one]
def Hg:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def eT (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def v6:List (List Bool):=Hg.map eT
def U:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def I9 (M:ℕ):Finset ℕ:=(U.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def a7 (M k:ℕ):Prop:=¬ f8 (d2 M) (d9 M) (f1&&&M) k 1 (I9 M)
def F3 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:Y):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (m8 pairs w.tt)&&Nat.beq w.hi (m7 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.lo0 (Nat.land w.lo c6)&&Nat.beq w.hi0 (Nat.land w.hi c6) &&
 Nat.beq w.s00 (Nat.land w.s0 c6) &&
 Nat.beq w.a (u9 w.tt lanes)&&Nat.beq w.b (v0 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def J0 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):Y :=
 let lo:=m8 pairs w
 let hi:=m7 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let lo0:=Nat.land lo c6
 let hi0:=Nat.land hi c6
 let s00:=Nat.land s0 c6
 let a:=u9 w lanes
 let b:=v0 w lanes
 ⟨w,lo,hi,s0,s1,lo0,hi0,s00,a,b,Nat.lor a b⟩
def n9:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then n9 xs acc else n9 xs (x::acc)
lemma S1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:Y}
  (h:F3 M pairs lanes w=true):c9 M pairs lanes w:=by
 unfold F3 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,f6,f3,o8] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,hlo0⟩,hhi0⟩,hs00⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,hlo0,hhi0,hs00,?_,?_,hc⟩
 . rw [ha];exact aW w.tt lanes
 . rw [hb];exact aX w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def e2 (Y:List (List Bool)) (i:ℕ):ℕ:=x0 (Y.map fun w=>w.getD i false)
theorem cB (Y:List (List Bool)) (i r:ℕ) :
  (Y.map fun w=>w.getD i false).getD r false=(Y.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases Y[r]? <;> simp
theorem p7 (Y:List (List Bool)) (i r:ℕ) :
  (e2 Y i).testBit r=(Y.getD r []).getD i false:=by
 rw [e2,As,cB]
theorem Ba {Y:List (List Bool)} {r:ℕ} (h:r < Y.length):Y.getD r [] ∈ Y:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem Az {Y:List (List Bool)} {r:ℕ} (h:Y.length ≤ r):Y.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem cD {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem cC {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Gw (Y:List (List Bool)) (g:Gate) (r:ℕ) :
  (Y.map (fun w=>step w g)).getD r []=if r < Y.length then step (Y.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < Y.length
 . simp [h]
 . simp [h]
theorem Bd {Y:List (List Bool)} {L:ℕ} (hl:∀ w ∈ Y,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):e2 (Y.map (fun w=>step w g)) i=e2 Y i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [p7,p7,Gw]
 by_cases h:r < Y.length
 . simp only [h,↓reduceIte];rw [cD (by rw [hl _ (Ba h)];exact hi)]
 . simp only [h,↓reduceIte];rw [Az (Nat.le_of_not_lt h)]
theorem cN {Y:List (List Bool)} {L:ℕ} (hl:∀ w ∈ Y,w.length=L) {i:ℕ}
  (hi:L ≤ i):e2 Y i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [p7,Nat.zero_testBit]
 by_cases h:r < Y.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (Ba h)];exact hi)
 . rw [Az (Nat.le_of_not_lt h)];rfl
theorem dH {Y:List (List Bool)} (hN:Y.length=f2) (i r:ℕ) (hr:f2 ≤ r) :
  (e2 Y i).testBit r=false:=by
 rw [p7,Az (by omega)];rfl
lemma He {x:ℕ} (hx:∀ r,f2 ≤ r->x.testBit r=false):x&&&b2=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,y2]
 by_cases h:r < f2 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Hh {x:ℕ} (hx:∀ r,f2 ≤ r->x.testBit r=false):x|||b2=b2:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,y2]
 by_cases h:r < f2 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def Be (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2
theorem v3 {Y:List (List Bool)} {L:ℕ} (hl:∀ w ∈ Y,w.length=L)
  (hN:Y.length=f2) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < f2->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(Y.getD r []).getD i false)) /\
   (f2 ≤ r->z.testBit r=false)) :
  e2 (Y.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [p7,Gw]
 by_cases h:r < Y.length
 . simp only [h,↓reduceIte]
   have:=cC (w:=Y.getD r []) (g:=g)
   rw [hl _ (Ba h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Hm:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def p8 (gs:List Gate):ℕ :=
 (gs.filter fun g=>Hm g.op).length
lemma Zx (C:Circuit):p8 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold p8 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 cases g.op <;> rfl
theorem cQ {Y:List (List Bool)} {L:ℕ} (hl:∀ w ∈ Y,w.length=L)
  (hN:Y.length=f2) (av:Finset ℕ) (hinv:∀ i,f7 b2 av (e2 Y i))
  (g:Gate) (hg:Be g) :
  ∃ z,(f7 b2 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ d2 b2 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ d9 b2 a)) /\
   e2 (Y.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=dH hN
 have hmk:∀ r,f2 ≤ r->b2.testBit r=false:=fun r hr=>by rw [y2];simp;omega
 have hmk':∀ r,r < f2->b2.testBit r=true:=fun r hr=>by rw [y2];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨b2,Or.inl (Or.inr (Or.inl rfl)),v3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),v3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨b2,Or.inl (Or.inr (Or.inl rfl)),v3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨e2 Y i,Or.inl (hinv i),v3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [p7,GateOp.eval],hi i r⟩
  . refine ⟨e2 Y i,Or.inl (hinv i),v3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [p7,GateOp.eval],hi i r⟩
  . refine ⟨b2^^^e2 Y i,?_,v3 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:b2^^^e2 Y i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:b2^^^e2 Y i=b2
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,e2 Y i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,p7,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨e2 Y i&&&e2 Y j,?_,v3 hl hN _ _ ?_⟩
    . by_cases hz0:e2 Y i&&&e2 Y j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:e2 Y i&&&e2 Y j=b2
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,He (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,He (hi i)];exact hinv i
            . by_cases he:e2 Y i=e2 Y j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [p7,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨e2 Y i|||e2 Y j,?_,v3 hl hN _ _ ?_⟩
    . by_cases hz0:e2 Y i|||e2 Y j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:e2 Y i|||e2 Y j=b2
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,Hh (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,Hh (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:e2 Y i=e2 Y j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [p7,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨b2^^^e2 Y i,?_,v3 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:b2^^^e2 Y i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:b2^^^e2 Y i=b2
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,e2 Y i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,p7,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def K5 (gs:List Gate) (Y:List (List Bool)):List (List Bool) :=
 gs.foldl (fun Y g=>Y.map (fun w=>step w g)) Y
theorem cU (gs:List Gate) :
  ∀ Y,K5 gs Y=Y.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro Y;simp [K5]
 | cons g gs ih=>intro Y;show K5 gs (Y.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem cV (tgt:ℕ) (gs:List Gate) (hg:∀ g ∈ gs,Be g)
  (ht0:tgt≠0) (ht1:tgt≠b2) :
  ∀ (L:ℕ) (Y:List (List Bool)) (av:Finset ℕ),(∀ w ∈ Y,w.length=L)->Y.length=f2 ->
   (∀ i,f7 b2 av (e2 Y i))->∀ o,e2 (K5 gs Y) o=tgt ->
   f8 (d2 b2) (d9 b2) tgt gs.length (p8 gs) av:=by
 induction gs with
 | nil =>
  intro L Y av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro L Y av hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=cQ hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ Y.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 hw0]
  have hN':(Y.map (fun w=>step w g)).length=f2:=by simp [hN]
  have hnc_le:p8 gs ≤ p8 (g::gs):=by
   unfold p8;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hnot,a,ha,hz⟩
  . have hinv':∀ i,f7 b2 av (e2 (Y.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [Bd hl g hi];exact hinv i
    exact Or.inl (B6 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) hnc_le)
  . have hinv':∀ i,f7 b2 (insert z av) (e2 (Y.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [Bd hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     B6 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) hnc_le⟩)
  . have hinv':∀ i,f7 b2 (insert z av) (e2 (Y.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [Bd hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:p8 (g::gs)=p8 gs+1:=by
     unfold p8;rw [List.filter_cons,if_pos (by simp [Hm,hnot])];simp
    have hsub:p8 (g::gs) - 1=p8 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     hsub.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma dZ:v6.length=f2:=by decide +kernel
lemma Hl:∀ w ∈ v6,w.length=12:=by decide +kernel
lemma Gl:f1≠0/\f1≠b2/\f1&&&b2=f1:=by decide +kernel
lemma dK:(List.range 12).all (fun i =>
 let x:=e2 v6 i
 Nat.beq x 0||Nat.beq x b2||(U.map (fun u=>Nat.land u b2)).contains x)=true:=by decide +kernel
def y1 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem bG (i j w k:Nat) :
  (y1 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [y1]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [y1,if_pos h] using h
   . simp only [y1,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [y1,if_pos h] using h.symm
   . simp only [y1,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold y1
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def g4:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>y1 i j (g4 xs w)
def Aq:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Aq xs)
theorem J5 (xs:List (Nat×Nat)) (w k:Nat) :
  (g4 xs w).testBit k=w.testBit (Aq xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (bG i j _ k).trans (ih _)
theorem bE (xs:List (Nat×Nat)):Function.Injective (g4 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(Aq xs).surjective k
 simpa only [J5] using congrArg (fun z:Nat=>z.testBit j) eq
theorem bD (xs:List (Nat×Nat)) (a b:Nat) :
  g4 xs (a&&&b)=g4 xs a&&&g4 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [J5,Nat.testBit_land]
theorem bN (xs:List (Nat×Nat)) (a b:Nat) :
  g4 xs (a|||b)=g4 xs a|||g4 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [J5,Nat.testBit_lor]
theorem bF (xs:List (Nat×Nat)) (a b:Nat) :
  g4 xs (a^^^b)=g4 xs a^^^g4 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [J5,Nat.testBit_xor]
theorem aY (xs:List (Nat×Nat)):g4 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [J5]
theorem Fr (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  f8 (d2 m) (d9 m) g k nu s ->
  f8 (d2 (g4 xs m)) (d9 (g4 xs m))
   (g4 xs g) k nu (s.image (g4 xs)):=by
 let f:=g4 xs
 have fi:Function.Injective f:=bE xs
 have z0:f 0=0:=aY xs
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
      . exact Finset.mem_insert.mpr (Or.inl (bD xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (bN xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hpos,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (bF xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def g2 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ f8 (d2 M) (d9 M) (f1&&&M) k 1 (g2 M A)
def y4:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::y4 xs (am/2) else y4 xs (am/2)
def B (am:ℕ):List ℕ:=y4 U am
theorem bA {M k:ℕ} (h:a7 M k):V M U k:=h
theorem Ge {M k:ℕ} (h:V M U k):a7 M k:=h
theorem cZ {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):g2 M A ⊆ g2 M A':=by
 intro x hx
 simp only [g2,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem Fs {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (E5 hb (cZ h))
theorem aR {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':V M A' k):V M A k :=
 Fs (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem R6 (L:List ℕ):∀ (am a:ℕ),a ∈ y4 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [y4] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [y4] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Zy (am:ℕ) {M k:ℕ} (h:a7 M k):V M (B am) k :=
 Fs (fun a ha=>R6 U am a ha) h
def a2 (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K->S ⊆ g2 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ h7 (d2 M) (d9 M) (f1&&&M) 1 0 zs S
theorem Ag {M K:ℕ} {A:List ℕ} (h:a2 M A K []) :
  V M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=bM hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem bV (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:a2 M A' K req) (h2:a2 M A K (w::req)):a2 M A K req:=by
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
   simp only [g2,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def K6 (M:ℕ) (req:List ℕ) (l:List Y):Bool :=
 req.all (fun r=>(l.map Y.tt).contains (Nat.land r M))
def g1 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List Y :=
 let pairs:=o4 M target (List.range f2)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (n9 raw []).map (J0 pairs lanes)
def u8 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List Y)
  (A:List ℕ):Bool :=
 let pairs:=o4 M target (List.range f2)
 Nat.beq (Nat.land M b2) M &&
 Nat.beq target (Nat.land f1 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g0 lanes.length) &&
 Nat.beq binit (g3 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land f1 p.1) 0&&!Nat.beq (Nat.land f1 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K)) &&
 decide (inpw.map Y.tt).Nodup &&
 inpw.all (F3 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map Y.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def a3 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=o4 M target (List.range f2)
 Nat.beq (Nat.land M b2) M &&
 Nat.beq target (Nat.land f1 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g0 lanes.length) &&
 Nat.beq binit (g3 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land f1 p.1) 0&&!Nat.beq (Nat.land f1 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K))
theorem bP (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List Y)
  (A:List ℕ) :
  u8 M target ngoal m60 guard binit K lanes inpw A =
   (a3 M target ngoal m60 guard binit K lanes &&
   decide (inpw.map Y.tt).Nodup &&
   inpw.all (F3 M (o4 M target (List.range f2)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map Y.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem Gt:∀ (xs acc:List ℕ) (y:ℕ),y ∈ n9 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [n9]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [n9,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [n9,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem bQ:∀ (xs acc:List ℕ),acc.Nodup->(n9 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [n9];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [n9,if_pos hc];exact ih acc h
  . rw [n9,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem eS (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(J0 pairs lanes w).tt=w:=rfl
theorem cR (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (J0 pairs lanes)).map Y.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,eS]
theorem Gz (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (g1 M target lanes A).map Y.tt =
   n9 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 cR _ _ _
theorem cP {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  F3 M pairs lanes (J0 pairs lanes y)=true:=by
 unfold F3 J0
 simp only [hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem Gx {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:Y}
  (hw:w ∈ g1 M target lanes A) :
  ∃ x ∈ A,w=J0 (o4 M target (List.range f2)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [g1,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(Gt _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem Ap {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a3 M target ngoal m60 guard binit K lanes=true) :
  u8 M target ngoal m60 guard binit K lanes (g1 M target lanes A) A=true:=by
 rw [bP,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Gz];exact bQ _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=Gx hw
   exact cP (by rw [f6,f6,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((g1 M target lanes A).map Y.tt).contains (Nat.land x M))=true
   rw [Gz]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (Gt _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=Gx hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=dA ha hl
theorem aZ {M K:ℕ} {A req req':List ℕ}
  (hsub:req'.all (fun r=>req.contains r)=true) (h:a2 M A K req'):a2 M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp hsub r hr))) hpor
theorem Zt {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:V M A K) :
  a2 M A K req:=by
 intro zs S hle hS _ hpor
 exact h (E5 (R8 (Fo (i5 hpor)) hle (le_refl 1)) hS)
theorem Gs {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List Y}
  {A req:List ℕ}
  (hchk:u8 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>K6 M req l&&q9 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length ≤ K->¬ h7 (d2 M) (d9 M) target 1 0 zs (l.map Y.tt).toFinset) :
  a2 M A K req:=by
 unfold u8 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f6,o8,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=o4 M target (List.range f2)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Ar M target (List.range f2)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f8 (d2 p.1) (d9 p.1) (target&&&p.1) (p.2 - 1) 1 (g2 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=f1&&&p.1:=by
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
 have hl_nd:(l.map Y.tt).Nodup:=by
  have hsubl:(l.map Y.tt).Sublist (inpw.map Y.tt):=List.Sublist.map Y.tt List.filter_sublist
  exact hnd_inpw.sublist hsubl
 have hwf_l:∀ w ∈ l,c9 M pairs lanes w:=fun w hw =>
  S1 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map Y.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [g2,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':h7 (d2 M) (d9 M) target 1 0 zs (l.map Y.tt).toFinset:=hl_fs ▸ hpor
 have htr':=i5 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=l4 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=R1 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=K3 hwf_l (by omega)
 have hsub_bi:=i3 lanes.length (g3 K lanes) (d6 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:l3 (fun M'=>g2 M' A) lanes K 1 (binit - d6 l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,g2 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - d6 l)&&&guard=guard:=by
  rw [hguard]
  exact J8 (avM_fn:=fun M'=>g2 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=E3 hpairs hwf_l htr'
    rw [hl,C1] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < f2,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < f2
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,y2] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < f2,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < f2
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
         rw [Nat.testBit_land,y2] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,An,K2,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:q9 m60 guard binit K l=true:=by
  unfold q9
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,f6]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact E3 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact J6 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact Aj hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:K6 M req l=true:=by
  simp only [K6,List.all_eq_true,f6,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>K6 M req l&&q9 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
theorem aL {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List Y}
  {A:List ℕ}
  (hchk:u8 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hSingle:q9 m60 guard binit K inpw=true ->
   !f9 M target ngoal m60 guard K true 0 (Nat.sub binit (d6 inpw)) inpw=true) :
  a2 M A K A:=by
 unfold u8 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f6,o8,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=o4 M target (List.range f2)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Ar M target (List.range f2)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f8 (d2 p.1) (d9 p.1) (target&&&p.1) (p.2 - 1) 1 (g2 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=f1&&&p.1:=by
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
 have hwf_l:∀ w ∈ inpw,c9 M pairs lanes w:=fun w hw=>S1 (hwf_inpw w hw)
 have hl_fs:(inpw.map Y.tt).toFinset=S:=by
  rw [← hl_eq]
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [g2,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':h7 (d2 M) (d9 M) target 1 0 zs (inpw.map Y.tt).toFinset:=hl_fs ▸ hpor
 have htr':=i5 hpor'
 have hcard_l:inpw.length ≤ K+1:=by
  have:=l4 htr'
  rw [List.toFinset_card_of_nodup hnd_inpw,List.length_map] at this;omega
 have hbi:=R1 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=K3 hwf_l (by omega)
 have hsub_bi:=i3 lanes.length (g3 K lanes) (d6 inpw) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:l3 (fun M'=>g2 M' A) lanes K 1 (binit - d6 inpw) inpw:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,g2 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - d6 inpw)&&&guard=guard:=by
  rw [hguard]
  exact J8 (avM_fn:=fun M'=>g2 M' A) hL_props hnd_inpw hwf_l hinv_l htr' hzs_le
 have hne:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=E3 hpairs hwf_l htr'
    rw [hl,C1] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < f2,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < f2
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,y2] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < f2,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < f2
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
         rw [Nat.testBit_land,y2] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,An,K2,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:q9 m60 guard binit K inpw=true:=by
  unfold q9
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,f6]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq inpw.length (K+1)
    . simp only [Bool.not_false];exact E3 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact J6 hpairs hnd_inpw hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact Aj hpairs hnd_inpw hwf_l htr' hzs_le h
    . rfl
 have h1:=Gj (avM_fn:=fun M'=>g2 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - d6 inpw) zs inpw hnd_inpw hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=hSingle hok
 change !f9 M target ngoal m60 guard K true 0 (binit - d6 inpw) inpw=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem x5 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hRoot:([⟨0,Nat.sub binit (d6 (g1 M target lanes A)),g1 M target lanes A⟩]:List e7).all
   (fun s=>!f9 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a2 M A K A :=
 aL (Ap hchk) hL (fun _=>by simpa using hRoot)
theorem aO {K m:ℕ}
  (hprop:U.all (fun x=>(Nat.land x b2==x)&&(x != 0)&&(x != b2))=true)
  (h:a2 b2 (B m) K (B m)) (zs:List ℕ) (hk:zs.length ≤ K) :
  ¬ h7 (d2 b2) (d9 b2) f1 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b2=x/\x≠0/\x≠b2:=by
  have hp:=List.all_eq_true.mp hprop x (R6 U m x hx)
  simpa [Bool.and_eq_true,f6,and_assoc] using hp
 have ht:f1&&&b2=f1:=Gl.2.2
 rw [← ht]
 apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
theorem a1 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':V M A' k):V M A k:=aR h h'
theorem X (am:ℕ) {M k:ℕ} (h:a7 M k):V M (B am) k:=Zy am h
theorem Z {M k:ℕ} (h:a7 M k):V M U k:=h
theorem a8 {M k:ℕ} (h:V M U k):a7 M k:=h
theorem b5 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:a2 M A' K req) (h2:a2 M A K (w::req)):a2 M A K req:=bV w hA h1 h2
theorem b4 {M K:ℕ} {A req req':List ℕ} (hsub:req'.all (fun r=>req.contains r)=true) (h:a2 M A K req'):a2 M A K req:=aZ hsub h
theorem r5 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:V M A K):a2 M A K req:=Zt req h
theorem e3 {M K:ℕ} {A:List ℕ} (h:a2 M A K []):V M A K:=Ag h
theorem h8 {a b:Bool} (h:(a&&b)=true):a=true:=(Bool.and_eq_true a b ▸ h).1
theorem g6 {a b:Bool} (h:(a&&b)=true):b=true:=(Bool.and_eq_true a b ▸ h).2
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=h8 (h8 (h8 h))
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=g6 (h8 (h8 h))
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=g6 (h8 h)
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=g6 h
def S9 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>Nat.land a M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
lemma Fm {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ S9 M A<->x ∈ g2 M A:=by
 simp only [S9,g2,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,f6]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def N (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::N (n/4096)
def J (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (g4 xs M) M' &&
 Nat.beq (g4 xs (Nat.land f1 M)) (Nat.land f1 M') &&
 (S9 M A).all (fun x=>(S9 M' A').contains (g4 xs x))
theorem O {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (hchk:J xs M M' A A'=true)
  (h:V M' A' k):V M A k:=by
 unfold J at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,f6,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12⟩:=hchk
 intro hb
 have hb':=Fr xs M (f1&&&M) k 1 (g2 M A) hb
 rw [hM,hT] at hb'
 apply h
 apply E5 hb'
 intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
 exact Fm.mp (h12 x (Fm.mpr hx))
lemma Ao:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(y4 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,hnd=>by
  rw [List.nodup_cons] at hnd
  unfold y4
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun hmem=>hnd.1 (R6 xs (m/2) x hmem),Ao xs (m/2) hnd.2⟩
  . exact Ao xs (m/2) hnd.2
def e4 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 Nat.beq (Nat.land M_sub b2) M_sub &&
 !Nat.beq (Nat.land f1 M_sub) 0 &&
 !Nat.beq (Nat.land f1 M_sub) M_sub &&
 Nat.ble K ((A.filter (fun u=>d8 M_sub u)).length+K_sub)
theorem e8 {M_sub K_sub K m:ℕ}
  (hprop:U.all (fun x=>(Nat.land x b2==x)&&(x != 0)&&(x != b2))=true)
  (hnd:U.Nodup)
  (hKill:e4 M_sub K_sub K (B m)=true)
  (hL:V M_sub (B m) K_sub) :
  a2 b2 (B m) K (B m):=by
 unfold e4 at hKill
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f6] at hKill
 obtain ⟨⟨⟨hM_sub,ht0_b⟩,ht1_b⟩,hlen_ge⟩:=hKill
 have ht0:f1&&&M_sub≠0:=fun h=>by simp [h] at ht0_b
 have ht1:f1&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:f1&&&b2=f1:=Gl.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b2=x/\x≠0/\x≠b2:=by
  have hp:=List.all_eq_true.mp hprop x (R6 U m x hx)
  simpa [Bool.and_eq_true,f6,and_assoc] using hp
 intro zs S hzs_le hS_sub hreq hpor
 rw [ht] at hpor
 have hS_eq:S=(B m).toFinset:=by
  ext x
  constructor
  . intro hx
    have hav:=hS_sub hx
    simp only [g2,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hav
    rcases hav with ⟨⟨u,hu,rfl⟩,_,_⟩
    rw [(valid hu).1];exact List.mem_toFinset.mpr hu
  . intro hx
    have hu:=List.mem_toFinset.mp hx
    have hr:=hreq x hu
    rwa [(valid hu).1] at hr
 subst hS_eq
 have htr:=i5 hpor
 have hav_fs:∀ t ∈ (B m).toFinset,f7 M_sub (g2 M_sub (B m)) (t&&&M_sub):=by
  intro t ht_in
  have hu:=List.mem_toFinset.mp ht_in
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,hbm⟩:=Fn hM_sub ht0 ht1 zs 1 (B m).toFinset (g2 M_sub (B m)) htr hav_fs
 have hnd_m:(B m).Nodup:=Ao U m hnd
 have hflt_eq:((B m).toFinset.filter (fun w=>d8 M_sub w=true)) =
   ((B m).filter (fun w=>d8 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>d8 M_sub w=true)).card =
   ((B m).filter (fun w=>d8 M_sub w)).length:=by
  rw [hflt_eq,List.toFinset_card_of_nodup (hnd_m.filter _)]
 have hmc_le_k:mc ≤ K_sub:=by omega
 exact hL (R8 hbm hmc_le_k (le_refl 1))
def E7 (m60 guard K:ℕ) (req:List ℕ) (M:ℕ) :
  List Y->List ℕ->ℕ->ℕ->ℕ->List Y->List e7
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List e7) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List e7) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (v2 m60 l) (Nat.beq len K))
       (Nat.beq (b6 false l) m60)
       (Nat.beq len (K+1))))
    (!acc.isEmpty&&Nat.beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List e7) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List e7)
       (Bool.rec (motive:=fun _=>List e7) []
        (E7 m60 guard K req M ws sufsTl len pz cut1 acc)
        (Nat.beq (Nat.lor cut1 suf) m60))
       []
       (req.any (fun r=>Nat.beq (Nat.land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List e7) []
       (B2 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List e7) []
         (B2 (Nat.lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List e7) []
           (E7 m60 guard K req M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (Nat.beq (Nat.lor cut1' suf) m60))
         (Nat.beq (Nat.land pz' guard) guard))
       (Nat.ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def m1 (m60 guard binit K:ℕ) (req:List ℕ) (M:ℕ) (inpw:List Y):List e7 :=
 E7 m60 guard K req M inpw (F4 true inpw) 0 binit 0 []
lemma cM (l1 l2:List Y):d6 (l1++l2)=d6 l1+d6 l2:=by
 induction l1 with
 | nil=>simp [d6]
 | cons w ws ih=>change w.c+d6 (ws++l2)=(w.c+d6 ws)+d6 l2;omega
lemma cX {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:Y}
  (hw:c9 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,l9,l8]
 have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma Ah {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List Y} (hwf:∀ w ∈ ws,c9 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r) :
  (b6 d ws).testBit r=false:=by
 rw [u7]
 simp only [List.any_eq_false]
 intro w hw
 have h1:=cX (hwf w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(hwf w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma Fq {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List Y} (hwf:∀ w ∈ ws,c9 M pairs lanes w) (h:b6 false ws=2^pairs.length - 1) :
  b6 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) h
   rw [hm,u7,List.any_eq_true] at hf
   obtain ⟨w,hw,hws0⟩:=hf
   rw [u7,List.any_eq_true]
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true at hws0
   rw [(hwf w hw).hs0,Nat.testBit_land,Bool.and_eq_true] at hws0
   exact hws0.2
 . have hge:pairs.length ≤ r:=by omega
   rw [Ah hwf r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma Fk {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List Y} (hsub:l2.Sublist ws)
  (hwf1:∀ w ∈ l1,c9 M pairs lanes w) (hwfw:∀ w ∈ ws,c9 M pairs lanes w)
  (hfull:b6 true (l1++l2)=2^pairs.length - 1) :
  Nat.lor (b6 true l1) (b6 true ws)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 change ((b6 true l1)|||(b6 true ws)).testBit r=_
 rw [Nat.testBit_lor]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) hfull
   rw [hm,R7,Nat.testBit_lor,Bool.or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [u7,List.any_eq_true] at h2
     obtain ⟨w,hw,hwr⟩:=h2
     have hws:(b6 true ws).testBit r=true:=by
      rw [u7,List.any_eq_true]
      exact ⟨w,hsub.subset hw,hwr⟩
     rw [hws,Bool.or_true]
 . have hge:pairs.length ≤ r:=by omega
   rw [Ah hwf1 r hge,Ah hwfw r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma aV {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K)
  {p q:List Y} (hwf_p:∀ w ∈ p,c9 M pairs lanes w) (hwf_q:∀ w ∈ q,c9 M pairs lanes w)
  (hlen:(p++q).length ≤ K+1)
  (hg:(g3 K lanes - d6 (p++q))&&&g0 lanes.length=g0 lanes.length) :
  (g3 K lanes - d6 p)&&&g0 lanes.length=g0 lanes.length:=by
 have hbi:=R1 K lanes (by omega)
  (fun r hr=>⟨(hL_bnd r hr).1,by have:=(hL_bnd r hr).2;omega⟩)
 have hwf_pq:∀ w ∈ p++q,c9 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact hwf_p w hp
  . exact hwf_q w hq
 have hsc_pq:=K3 hwf_pq (by omega)
 have hsc_p:=K3 hwf_p (by simp at hlen;omega)
 have hsub_pq:=i3 lanes.length (g3 K lanes) (d6 (p++q)) hbi.1 hsc_pq.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_pq.2 idx hidx).1];have:=(hsc_pq.2 idx hidx).2;omega)
 have hsub_p:=i3 lanes.length (g3 K lanes) (d6 p) hbi.1 hsc_p.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_p.2 idx hidx).1];have:=(hsc_p.2 idx hidx).2;simp at hlen;omega)
 rw [x6 lanes.length _ hsub_pq.1] at hg
 rw [x6 lanes.length _ hsub_p.1]
 intro idx hidx
 have h1:=hg idx hidx
 rw [hsub_pq.2 idx hidx,(hsc_pq.2 idx hidx).1] at h1
 rw [hsub_p.2 idx hidx,(hsc_p.2 idx hidx).1]
 have hle_sl:e5 p idx ≤ e5 (p++q) idx:=by
  clear h1 hsub_pq hsub_p hsc_pq hsc_p hbi hg hwf_pq hwf_p hwf_q hlen
  induction p with
  | nil=>simp [e5]
  | cons w ws ih=>simp only [List.cons_append,e5];exact Nat.add_le_add_left ih _
 omega
lemma Fl {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K) :
  ∀ (ws acc l2:List Y),
   l2.Sublist ws ->
   ((acc.reverse++ws).map Y.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,c9 M pairs lanes w) ->
   K6 M req (acc.reverse++l2)=true ->
   q9 (2^pairs.length - 1) (g0 lanes.length) (g3 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,g3 K lanes - d6 (acc.reverse++l2),acc.reverse++l2⟩:e7) ∈
    E7 (2^pairs.length - 1) (g0 lanes.length) K req M ws (F4 true ws)
     acc.length (g3 K lanes - d6 acc.reverse) (b6 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 hsub _ hwf _ hok
  cases hsub
  simp only [List.append_nil] at hwf hok ⊢
  unfold q9 at hok
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,f6] at hok
  obtain ⟨⟨⟨⟨hne,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=hok
  have hacc_ne:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at hne
   | cons _ _=>rfl
  have hcut1:b6 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Fq hwf hnc
  unfold E7
  have hcond1:(!acc.isEmpty&&Nat.beq (b6 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [hacc_ne,hcut1]
  have hcond2:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (v2 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
    (Nat.beq (b6 false acc.reverse) (2^pairs.length - 1))
    (Nat.beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [e1,Bool.false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [e1,↓reduceIte]
       have hKeq:acc.length=K:=Nat.beq_eq.mp h2
       simp [hKeq] at hdj;exact hdj
   . simp only [e1,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [hcond1]
  change (⟨0,g3 K lanes - d6 acc.reverse,acc.reverse⟩:e7) ∈
   Bool.rec (motive:=fun _=>List e7) [] [⟨0,g3 K lanes - d6 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (v2 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
     (Nat.beq (b6 false acc.reverse) (2^pairs.length - 1))
     (Nat.beq acc.length (K+1)))
  rw [hcond2]
  exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 hsub hnd hwf hreq hok
  have hwf_acc:∀ x ∈ acc.reverse,c9 M pairs lanes x:=fun x hx=>hwf x (List.mem_append_left _ hx)
  have hwf_w:c9 M pairs lanes w:=hwf w (List.mem_append_right _ (List.mem_cons_self))
  have hwf_ws:∀ x ∈ ws,c9 M pairs lanes x:=fun x hx=>hwf x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hwf_l:∀ x ∈ acc.reverse++l2,c9 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact hwf_acc x ha
   . exact hwf x (List.mem_append_right _ (hsub.subset hl))
  have hok_u:=hok
  unfold q9 at hok_u
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,f6] at hok_u
  have hcut_full:b6 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Fq hwf_l hnc
  rw [cK true (w::ws)]
  unfold E7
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
      . exact hnd2.1 ((List.Sublist.map Y.tt hsub').subset h_in_l2)
   have hsuf_ok:Nat.lor (b6 true acc.reverse) (b6 true ws)=2^pairs.length - 1 :=
    Fk hsub' hwf_acc hwf_ws hcut_full
   simp only [hnot_req,hsuf_ok,Nat.beq_refl,e1,Bool.false_eq_true,↓reduceIte]
   have hnd':((acc.reverse++ws).map Y.tt).Nodup:=by
    have hsub_all:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact hnd.sublist (hsub_all.map Y.tt)
   have hwf':∀ x ∈ acc.reverse++ws,c9 M pairs lanes x:=fun x hx=>by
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
   have hsum_w:d6 (w::acc).reverse=d6 acc.reverse+w.c:=by
    rw [List.reverse_cons,cM];change d6 acc.reverse+(w.c+0)=_;omega
   have hpz_eq:Nat.sub (g3 K lanes - d6 acc.reverse) w.c =
     g3 K lanes - d6 (w::acc).reverse:=by
    rw [hsum_w];exact Nat.sub_sub _ _ _
   have hwf_wacc:∀ x ∈ (w::acc).reverse,c9 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact hwf_acc x ha
    . exact hwf_w
   have hwf_l2':∀ x ∈ l2',c9 M pairs lanes x:=fun x hx=>hwf_ws x (hsub'.subset hx)
   have hgd_pref:(g3 K lanes - d6 (w::acc).reverse)&&&g0 lanes.length =
     g0 lanes.length:=by
    apply aV hK15 hL_bnd hwf_wacc hwf_l2'
    . rw [happ];exact hok_u.1.1.1.2
    . rw [happ];exact hok_u.1.1.2
   have hcut1_eq:Nat.lor (b6 true acc.reverse) w.s1=b6 true (w::acc).reverse:=by
    rw [List.reverse_cons,R7]
    change (b6 true acc.reverse)|||w.s1=(b6 true acc.reverse)|||(w.s1|||0)
    simp
   have hsuf_ok:Nat.lor (b6 true (w::acc).reverse) (b6 true ws)=2^pairs.length - 1:=by
    apply Fk hsub' hwf_wacc hwf_ws
    rw [happ];exact hcut_full
   simp only [hlen_succ,e1,↓reduceIte,y5,hpz_eq,f6,hgd_pref,Nat.beq_refl,hcut1_eq,hsuf_ok]
   have hnd':(((w::acc).reverse++ws).map Y.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using hnd
   have hwf':∀ x ∈ (w::acc).reverse++ws,c9 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using hwf
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [happ];exact hreq) (by rw [happ];exact hok)
   simpa [happ] using hres
theorem bO {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List Y}
  {A req:List ℕ}
  (hchk:u8 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hRoots:(m1 m60 guard binit K req M inpw).all
   (fun s=>!f9 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a2 M A K req:=by
 have hchk0:=hchk
 unfold u8 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f6,o8,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=o4 M target (List.range f2)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Ar M target (List.range f2)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f8 (d2 p.1) (d9 p.1) (target&&&p.1) (p.2 - 1) 1 (g2 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=f1&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=fun p hp=>⟨(hL_chk p hp).1.2,(hL_chk p hp).2⟩
 have hwf_all:∀ w ∈ inpw,c9 M pairs lanes w:=fun w hw=>S1 (hwf_inpw w hw)
 apply Gs hchk0 hL
 intro l hl zs hzs_le hpor'
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist inpw:=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,binit - d6 l,l⟩:e7) ∈ m1 m60 guard binit K req M inpw:=by
  unfold m1
  rw [hm60,hguard,hbinit]
  have h1:=Fl hK15 hL_bnd inpw [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,hguard,hbinit] using hok_l)
  simpa [d6,b6] using h1
 have hwf_l:∀ w ∈ l,c9 M pairs lanes w:=fun w hw=>hwf_all w (hl_sub.subset hw)
 have hl_nd:(l.map Y.tt).Nodup:=hnd_inpw.sublist (hl_sub.map Y.tt)
 have htr':=i5 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=l4 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=R1 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=K3 hwf_l (by omega)
 have hsub_bi:=i3 lanes.length (g3 K lanes) (d6 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:l3 (fun M'=>g2 M' A) lanes K 1 (binit - d6 l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,g2 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
 have h1:=Gj (avM_fn:=fun M'=>g2 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - d6 l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨0,binit - d6 l,l⟩ hmem_gen
 change !f9 M target ngoal m60 guard K true 0 (binit - d6 l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem a9 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hRoots:(m1 m60 guard binit K req M (g1 M target lanes A)).all
   (fun s=>!f9 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a2 M A K req :=
 bO (Ap hchk) hL hRoots
theorem c2 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hRoots:(m1 m60 guard binit K [] M (g1 M target lanes A)).all
   (fun s=>!f9 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  V M A K :=
 Ag (a9 hchk hL hRoots)
theorem g8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,a7 p.1 (p.2 - 1))
  (hRoots:(m1 m60 guard binit K [] M (g1 M target lanes U)).all
   (fun s=>!f9 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a7 M K :=
 Ge (c2 hchk (fun p hp=>bA (hL p hp)) hRoots)
abbrev o7 (cell target ngoal m60 guard k:ℕ) (s:e7):Bool :=
 !f9 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev S8 (cell target ngoal m60 guard k:ℕ) (q:Bool×e7):Bool :=
 !f9 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a5 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (m1 M60 GD BI K req M (g1 M T L A)).all (o7 M T NG M60 GD K)
theorem cI {K m60 ngoal:ℕ} {masks:List ℕ}
  (hchk:a3 b2 f1 ngoal m60 0 0 K []=true)
  (hprop:U.all (fun x=>(Nat.land x b2==x)&&(x != 0)&&(x != b2))=true)
  (hcov:(m1 m60 0 0 K [] b2 (g1 b2 f1 [] U)).all
   (fun s=>masks.any (fun m=>s.ws.map Y.tt==B m))=true)
  (every:∀ m ∈ masks,a2 b2 (B m) K (B m)) :
  a7 b2 K:=by
 have hchkA:=Ap (A:=U) hchk
 have hchk0:=hchkA
 unfold u8 at hchkA
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f6,o8,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=o4 b2 f1 (List.range f2)
 have hwf_all:∀ w ∈ g1 b2 f1 [] U,c9 b2 pairs [] w :=
  fun w hw=>S1 (hwf_inpw w hw)
 apply Ge
 apply Ag
 apply Gs hchk0 a4
 intro l hl zs hz hp
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist (g1 b2 f1 [] U):=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,0 - d6 l,l⟩:e7) ∈
   m1 m60 0 0 K [] b2 (g1 b2 f1 [] U):=by
  unfold m1
  have h1:=Fl (lanes:=[]) hK15 (fun _ h=>by cases h)
   (g1 b2 f1 [] U) [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,g0,g3] using hok_l)
  rw [hm60]
  simpa [d6,b6,g0,g3] using h1
 have h:=List.all_eq_true.mp hcov ⟨0,0 - d6 l,l⟩ hmem_gen
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact aO hprop (every m hm) zs hz hp
abbrev ac:=[(46892494891,10),(46892321515,10)]
abbrev ad:=[(988286650,10),(732695275,10)]
abbrev ae:=[(988282938,9)]
abbrev af:=B 4031
abbrev ag:=B 3967
abbrev ah:=B 3839
abbrev ai:=B 3071
abbrev aj:=B 4094
abbrev ak:=B 3583
abbrev al:=B 4091
abbrev an:=B 4087
abbrev ao:=B 4093
abbrev ap:=B 2047
abbrev aq:=B 4063
abbrev ar:=B 4079
abbrev au:=B 3067
abbrev aw:=B 4015
abbrev ax:=B 3070
abbrev ay:=B 3835
abbrev az:=B 3582
abbrev aF:=B 3551
abbrev aN:=B 4023
abbrev bc:=B 3951
abbrev bd:=B 4027
abbrev be:=B 3063
abbrev bf:=B 3055
abbrev bg:=B 3831
abbrev bh:=B 4030
abbrev bi:=B 3575
abbrev bj:=B 3999
abbrev bk:=B 3823
abbrev bl:=B 2039
abbrev bn:=B 3966
abbrev bo:=B 2045
abbrev bp:=B 3963
abbrev bq:=B 3838
abbrev br:=B 3959
abbrev bs:=B 4029
abbrev bt:=B 3039
abbrev bu:=B 2043
abbrev bv:=B 3935
abbrev bw:=B 3567
abbrev bx:=B 3965
abbrev bz:=B 3837
abbrev bL:=B 2046
abbrev bR:=B 3069
abbrev ca:=0x7fffffffffffffff
abbrev cb:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev cc:=17452565520
abbrev cd:=0x7ffffffffffffffffffffffff
abbrev ce:=1056964608
abbrev cf:=2181570690
abbrev cg:=16515072
abbrev ch:=67645734912
abbrev ci:=34905131040
abbrev cj:=0x3fffffffffffffffffffffffffffffffffffff
abbrev ck:=8726282760
abbrev cl:=0xffffffffffffffffffffffff
abbrev cm:=258048
abbrev cn:=1090785345
abbrev co:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev cp:=0x820820820820820820
abbrev cq:=0xffffffffffffffff
abbrev cr:=46903590955
abbrev cs:=0x820820820820820820820
abbrev ct:=0x20820820820820820
abbrev cu:=0xfffffffffffffffffffffffff
abbrev cv:=0xfffffffffffffffffffffffffffffffffffffff
abbrev cw:=0xfffffffffffffff
abbrev cx:=0x20820820820820820820
abbrev cy:=0x820820820820820
abbrev cz:=0x20820820820820
abbrev da:=4363141380
abbrev db:=66588503998
abbrev dc:=63265308730
abbrev dd:=32723560320
abbrev de:=0x20820820820820820820820820820
abbrev df:=1005567739
abbrev dg:=0x820820820820820820820820820
abbrev dh:=0x7ffffffff
abbrev di:=0x7ffffffffffffffffffffff
abbrev dj:=732695275
abbrev dk:=57797726261
abbrev dl:=46903593707
abbrev dm:=0x820820820820
abbrev dn:=63265312442
abbrev dp:=0x20820820820
abbrev dq:=46892497643
abbrev dr:=30072225792
abbrev ds:=55616679987
abbrev dt:=46903593664
abbrev du:=56706990080
abbrev dv:=18538893312
abbrev dw:=30064887552
abbrev dx:=29444126400
abbrev dy:=65431392060
abbrev dz:=64356335296
abbrev ea:=37590138915
abbrev eb:=29444124699
abbrev ec:=28360310784
abbrev ed:=10740039690
abbrev ee:=0xffffffffffffff
abbrev ef:=7938485736
abbrev eg:=23622410240
abbrev eh:=20719939584
abbrev ei:=0x820820820
abbrev ej:=0x20820820820820820820820820820820820820820820820820
abbrev ek:=64340865083
abbrev el:=45108166698
abbrev em:=60143190550
abbrev en:=56707203124
abbrev eo:=36516134946
abbrev ep:=0xfffffffff
abbrev er:=59978772535
abbrev es:=55629840435
abbrev et:=55616679936
abbrev eu:=46182173419
abbrev ev:=0x6826006415d68e274445015c2ca6c3
abbrev ew:=511305600
abbrev ex:=460175040
abbrev ey:=65431146300
abbrev ez:=60712550418
abbrev fa:=53448478720
abbrev fb:=43528749059
abbrev fc:=31632773120
abbrev fd:=25875726848
abbrev fe:=21474919680
abbrev ff:=869216307
abbrev fg:=6445313448
abbrev fh:=60780990999
abbrev fj:=56707203072
abbrev fk:=55834787892
abbrev fl:=44034162729
abbrev fm:=988286650
abbrev fo:=687865897
abbrev fp:=0x7fffffffffffff
abbrev fq:=66537905984
abbrev fr:=65431142460
abbrev fs:=30064885760
abbrev ft:=6847833472
abbrev fu:=3374841896
abbrev fv:=2552758312
abbrev fw:=0x20820820
abbrev fx:=0x820820
abbrev fy:=583275027
abbrev fz:=422292712
abbrev ga:=64340623419
abbrev gb:=46892494891
abbrev gc:=44711280681
abbrev gf:=40802344998
abbrev gg:=32723558400
abbrev gh:=20724842496
abbrev gi:=306709632
abbrev gj:=9814671369
abbrev gk:=3272343552
abbrev gl:=53435633664
abbrev gm:=43528749571
abbrev gn:=43520102915
abbrev gp:=32723435520
abbrev gq:=23991508992
abbrev gr:=20719939603
abbrev gu:=19629416448
abbrev gv:=11995709451
abbrev gw:=822284288
abbrev gx:=3374844136
abbrev gy:=55834574900
abbrev gz:=46892494848
abbrev ia:=306782208
abbrev ib:=30072227584
abbrev ic:=27269632000
abbrev ie:=23997186048
abbrev ig:=22906490880
abbrev ii:=21810462720
abbrev ij:=18253681728
abbrev ik:=5654118432
abbrev il:=3372394728
abbrev im:=3271569408
abbrev io:=0x7980441ca7dc6623504d68dd85b81a
abbrev ip:=988524218
abbrev iq:=318844928
abbrev ir:=153354816
abbrev it:=66588500030
abbrev iu:=60712550930
abbrev iv:=57797509173
abbrev iw:=55616471091
abbrev ix:=52613349425
abbrev iy:=52143607829
abbrev iz:=46892321472
abbrev ja:=38168166435
abbrev jb:=32723437440
abbrev jc:=29451204288
abbrev jd:=11811205120
abbrev je:=0x20820820820820820820820
abbrev jf:=9817030656
abbrev jg:=596377600
abbrev jh:=323825664
abbrev ji:=49404185518
abbrev jj:=47244643116
abbrev jk:=45801799722
abbrev jl:=44711283305
abbrev jm:=30534534912
abbrev jn:=29451202560
abbrev jo:=29444015808
abbrev jp:=20401172480
abbrev jq:=19634061312
abbrev jr:=11811205131
abbrev js:=0x7fffffffffffffffffffffffffffffffffff
abbrev jt:=587345955
abbrev ju:=0x20820
abbrev jv:=6391296
abbrev jw:=63265550010
abbrev jx:=60712817152
abbrev jy:=57996435510
abbrev jz:=54525952000
abbrev ka:=52613550129
abbrev kb:=47244823296
abbrev kc:=45108169386
abbrev kd:=32212377630
abbrev ke:=28353496704
abbrev kf:=28353495066
abbrev kg:=26850201600
abbrev kh:=22900985856
abbrev kk:=11814043648
abbrev kl:=704645802
abbrev km:=187432960
abbrev kn:=2552761512
abbrev ko:=0x4d47e004264e35a1c84d27de04034c6581c664d7106cf751
abbrev kp:=0xfffff
abbrev kq:=956538489
abbrev kr:=822083633
abbrev ks:=698616384
abbrev kt:=579076611
abbrev ku:=323747840
abbrev kv:=234939264
abbrev kw:=187433664
abbrev kx:=153618664
abbrev ky:=62292230202
abbrev kz:=58888249398
abbrev la:=46903767040
abbrev lc:=46182170667
abbrev ld:=44711283264
abbrev lf:=40349356032
abbrev lg:=30541873152
abbrev lh:=30072111104
abbrev li:=30064885788
abbrev lj:=30064771100
abbrev lk:=27263080000
abbrev ll:=27263078425
abbrev lm:=26843648025
abbrev ln:=25082032128
abbrev lp:=22900985877
abbrev lq:=11998593024
abbrev lr:=0x74171368761f6cd5c450a4a25502c21a024e4433218c0
abbrev lu:=0x71068e75118779f49360d3190016cf
abbrev lv:=0x4947a000230e61a188
abbrev lw:=0x2c75c15434c550248058475944d8df
abbrev lx:=3643518144
abbrev ly:=1005326075
abbrev lz:=7456512
abbrev ma:=687868521
abbrev mb:=50344128
abbrev md:=443025024
abbrev me:=374865920
abbrev mf:=0x81420e85255e0c024c6d83c67d31cd8962908d72d1
abbrev mg:=0x59989340d71f10128749a79430e6200021885dd8d789b71540f5a110328979c6163104a200418a798792
abbrev mh:=65446874880
abbrev mi:=64440483900
abbrev mj:=60733538836
abbrev ml:=60699971603
abbrev mm:=55629840384
abbrev mo:=52177162263
abbrev mq:=52122877971
abbrev mr:=44711448576
abbrev ms:=44034165312
abbrev mt:=44023417449
abbrev mu:=32723435550
abbrev mv:=30534533148
abbrev mw:=28998217728
abbrev mx:=26850203200
abbrev my:=26843545625
abbrev mz:=25803362323
abbrev nc:=20724842515
abbrev nd:=0x8628a49259659658618a28a28a2
abbrev nf:=9814708224
abbrev ng:=9052194
abbrev nh:=0x20820820820820820820820820
abbrev ni:=971480640
abbrev nj:=851968000
abbrev nl:=511182720
abbrev nm:=184594432
abbrev nn:=0xa068e21a5d215e8c074c2d84465530df8416cd2593c712271029c5d58e11432cf45b7497512dd
abbrev np:=7801610272
abbrev nq:=67628687422
abbrev nr:=64440241980
abbrev ns:=58902183990
abbrev nt:=56720621620
abbrev nv:=54525952050
abbrev nx:=53687094450
abbrev ny:=53435633713
abbrev nz:=50176125870
abbrev oa:=50175934510
abbrev ob:=4697853224
abbrev oc:=45097159338
abbrev od:=40812150822
abbrev oe:=3640893480
abbrev og:=3640762376
abbrev oh:=3506962464
abbrev oi:=31625170944
abbrev oj:=28360417280
abbrev ol:=26843649600
abbrev oo:=23991418880
abbrev oq:=22900899840
abbrev os:=20719861760
abbrev ot:=14180155392
abbrev ou:=14176800768
abbrev ov:=11274987
abbrev ow:=11012778
abbrev ox:=0xffffffff
abbrev oy:=0x940a068e21a0524de7c064c1d83460d355f8416cd2593c711612271029c1571637512dd
abbrev oz:=784001966
abbrev o0:=721423083
abbrev o6:=587202595
abbrev pa:=2884299
abbrev pb:=15208122
abbrev pc:=0x4043c344538030134281e81f7166d575769261365440a3c944b346387308658699
abbrev pd:=1006636860
abbrev pe:=988282938
abbrev pf:=721599211
abbrev pg:=60747436544
abbrev ph:=60699967507
abbrev pi:=53435433009
abbrev pj:=52110037011
abbrev pk:=49404373934
abbrev pl:=46903590912
abbrev pm:=44034162688
abbrev pn:=44023414825
abbrev po:=43528749568
abbrev pp:=41439879206
abbrev pt:=405382528
abbrev pu:=38168309795
abbrev pv:=36507361314
abbrev pw:=35442130977
abbrev px:=31632656192
abbrev py:=28360312448
abbrev ra:=25842438144
abbrev rb:=22548665664
abbrev rc:=218157888
abbrev rd:=20719861779
abbrev re:=15032442880
abbrev rf:=13086228492
abbrev rg:=11995754496
abbrev rh:=10737459210
abbrev ri:=105923072
abbrev rj:=0x823925965965961861862
abbrev rk:=0x8228e4924924924924862
abbrev rl:=51118272
abbrev rm:=0x68e4d27de04064c3581c67106cf751
abbrev rn:=0x64c1c63587de4d204068e6cf710751
abbrev ro:=0x4117055978a311d28b6826416c3600
abbrev rp:=0x2ca8e25d645015c7441887a049430e01a60218779f49330d6190010180db
abbrev rq:=0x209249248618628a28a2
abbrev rr:=0x1438e12962d52571921d321475b44f
abbrev rt:=939527736
abbrev ru:=822287473
abbrev rv:=805309488
abbrev rx:=579338274
abbrev ry:=5790469440
abbrev rz:=5790334976
abbrev sc:=374956032
abbrev sd:=3640655912
abbrev se:=3506642976
abbrev sf:=3506511872
abbrev sg:=3374844096
abbrev sh:=0x3ffff
abbrev si:=66521915200
abbrev sj:=64424759100
abbrev sk:=63265308672
abbrev sl:=61069066296
abbrev sn:=54539059250
abbrev so:=51130368
abbrev sp:=47982837760
abbrev sq:=46182173376
abbrev sr:=45801802410
abbrev ss:=45801802368
abbrev su:=37581107235
abbrev sv:=37581107200
abbrev sw:=32220119070
abbrev sx:=28360312474
abbrev sy:=28353496730
abbrev s2:=27917289114
abbrev s3:=26843648000
abbrev s4:=23622410262
abbrev s5:=20724843712
abbrev s6:=15036055566
abbrev s7:=14683704
abbrev s8:=11998593035
abbrev s9:=11995710144
abbrev ta:=11814043659
abbrev tb:=10907811840
abbrev tc:=10905231360
abbrev td:=0x8a39249249249248a2
abbrev te:=0x8238e4924924921862
abbrev tf:=0x8228e3924924924921
abbrev tg:=0x218e39248618a28a2
abbrev th:=0x259259a59649678a48e49659659669a69a69a69a28a28e38e3
abbrev ti:=872415284
abbrev tj:=822284337
abbrev tk:=698616425
abbrev tm:=596377635
abbrev tn:=486659904
abbrev tp:=318844947
abbrev tq:=187432971
abbrev tr:=9663677001
abbrev ts:=16510910
abbrev tu:=116480
abbrev tv:=11451115
abbrev tw:=1006882620
abbrev tx:=0x60670a0c56cb25d8633d15570c12476d985f3cd5536c9688
abbrev ty:=0x5015c24804c558454369975a5d35d481f8e02072c838d44e
abbrev tz:=0x4117051178a359d28b5847166826946416536c36d5600612
abbrev ua:=0x24c3c66d885e5520c01cd3ce2486da8605540c224f2902d1
abbrev ub:=0xa020e5520de84024c6d83c65d315f8c12cd759447122290
abbrev uc:=0x407de7166d575765261369470a6c974b60664768865834c
abbrev ud:=6817434
abbrev ue:=60143190038
abbrev uf:=57797726208
abbrev ug:=56706990132
abbrev uh:=55834791220
abbrev ui:=53687091250
abbrev uj:=52613550080
abbrev uk:=52190773270
abbrev ul:=52143603732
abbrev um:=49404370990
abbrev uo:=49085337600
abbrev uq:=49073541120
abbrev ur:=47256354816
abbrev ut:=45812809728
abbrev uu:=45097156650
abbrev uv:=44034333248
abbrev uw:=43520102403
abbrev ux:=42958324227
abbrev uy:=42530402343
abbrev uz:=39258832932
abbrev va:=38177341440
abbrev vb:=38168309760
abbrev vc:=35433482337
abbrev vd:=32220241920
abbrev ve:=30541874944
abbrev vf:=30072112896
abbrev vg:=29451093696
abbrev vh:=2884288
abbrev vi:=28353495040
abbrev vj:=26843649625
abbrev vk:=25807819264
abbrev vl:=23628177408
abbrev vm:=22548664320
abbrev vn:=13086277632
abbrev vo:=13086229248
abbrev vp:=0x9259a49658e3861
abbrev vq:=0x8e38e18628a28a2
abbrev vr:=0x24e1da2c22941a06cd74171361f0d111702384c892550
abbrev vs:=0x5416000e11a0c835245e4183c65df5995477626ca2e1
abbrev vt:=0x4902115509b10f7c68d281888c64875470e2d328d591
abbrev vu:=852172850
abbrev vv:=805503024
abbrev vw:=800852975
abbrev vx:=732871360
abbrev vy:=715655808
abbrev vz:=596520960
abbrev wc:=477103872
abbrev wd:=453097179
abbrev we:=408946176
abbrev wf:=357912576
abbrev wg:=323826880
abbrev wh:=323825683
abbrev wi:=255591360
abbrev wj:=12250030
abbrev wk:=12061614
abbrev wl:=0x64c7c63581de4d204068e8086cf84971088a7518cb
abbrev wm:=0x4947a030200e61a1883415d68e244415075c2ca3c3
abbrev wn:=0x3fffffffffffff
abbrev wo:=0x20924924924862
abbrev wp:=0x147a048230e61a1880531161558e15c344f75b2c9
abbrev wq:=9666072576
abbrev wr:=7989120
abbrev wt:=6445309992
abbrev wu:=4563599392
abbrev wv:=3643385024
abbrev ww:=3372392488
abbrev wx:=3223849192
abbrev wy:=1039654720
abbrev wz:=62174760960
abbrev xc:=59992965175
abbrev xd:=54525955250
abbrev xe:=49073359680
abbrev xf:=47982837804
abbrev xg:=47244640300
abbrev xh:=46892318763
abbrev xi:=44722028544
abbrev xj:=40802347430
abbrev xk:=38654708004
abbrev xl:=37590141155
abbrev xm:=30064887580
abbrev xn:=28991139867
abbrev xo:=27924103194
abbrev xp:=27269531200
abbrev xq:=27262977625
abbrev xr:=25769805336
abbrev xt:=23991509014
abbrev xu:=21474918420
abbrev xv:=20724920320
abbrev xw:=15270993920
abbrev xx:=15036112910
abbrev xy:=14913080
abbrev xz:=14377014
abbrev ya:=11995710155
abbrev yb:=0x8e08a28a28a2
abbrev yc:=0x8238a28e38e0
abbrev yd:=0x68e60c64d7106cf751
abbrev ye:=0x59289e10040c718286
abbrev yf:=0x5568620c43d06dc24a
abbrev yg:=0x4947a000230e61a1885d68e214445075c2ca
abbrev yh:=0x1887a049430e00261a
abbrev yi:=988520506
abbrev yj:=954207800
abbrev yk:=852176050
abbrev yl:=838860850
abbrev ym:=784001920
abbrev yn:=755161920
abbrev yo:=704817834
abbrev yp:=6923930
abbrev yq:=6817408
abbrev yr:=647651328
abbrev yu:=583274515
abbrev yv:=583008786
abbrev yw:=583008274
abbrev yx:=553650273
abbrev yy:=503441280
abbrev yz:=419432025
abbrev zd:=405515432
abbrev ze:=238551936
abbrev zf:=218104640
abbrev zg:=167813760
abbrev zh:=150995529
abbrev zi:=0xfffffffffffffffffffffffffffffffffff
abbrev zj:=0x238a28e38e0
abbrev zk:=6847963176
abbrev zl:=45760
abbrev zm:=41610
abbrev zn:=13107250
abbrev zo:=0x81485255e0c03cc6d82467d38968d7
abbrev zp:=0x6946527de04034c4d81c67166d5757
abbrev zq:=0x6416826007057446c35978a328b411
abbrev zr:=0x59971340d89f10128751a5dd55b498
abbrev zt:=0x4c758954a5cb5084868a140f10371b
abbrev zu:=0x3823003415d68e244415075c2ca3c3
abbrev zv:=0x2ca8e25d64506416c3744705682600
abbrev zw:=0x2ca8e25d645015c74409a0590180db
abbrev zx:=0x10171359928789f40d6946d5612757
abbrev zy:=0xd50120942c78df1535c175944d116
abbrev zz:=0x940d501235105765d4c51cb7e3116
abbrev L0:=0x940120531161558e15c344f75b2c9
abbrev L6:=0x407de4d849955b59c51a5dd1c634c
abbrev St:=0x259669a69a69a69a69a6924861862
abbrev aa0:=0x259659659a69a69a69a69a3861861
abbrev aa1:=0x218638e38e39249249249248628a0
abbrev aa2:=0x147a048230e61a1880531160d5157
abbrev aa3:=954437120
abbrev aa4:=822086769
abbrev aa5:=738200364
abbrev aa6:=732692523
abbrev aa7:=715827840
abbrev aa8:=620908544
abbrev aa9:=620757029
abbrev ab0:=460173312
abbrev ab1:=436315802
abbrev ab2:=151032384
abbrev ab3:=0x149951a4d85dd59c55b79f18730d
abbrev ab4:=67628691328
abbrev ab5:=66588246078
abbrev ab6:=64356331520
abbrev ab7:=63366479611
abbrev ab8:=63250104378
abbrev ab9:=62292467770
abbrev ac0:=62292233914
abbrev ac1:=62159588928
abbrev ac2:=62159585337
abbrev ac3:=60780724246
abbrev ac4:=60733522452
abbrev ac5:=60733521940
abbrev ac6:=59978772480
abbrev ac7:=58902187446
abbrev ac8:=57811619893
abbrev ac9:=57811619840
abbrev ad0:=56720834560
abbrev ad1:=55630049280
abbrev ad2:=54774411315
abbrev ad3:=54774202419
abbrev ad4:=53448478769
abbrev ad5:=52110036992
abbrev ad6:=52089327616
abbrev ad7:=51254587392
abbrev ad8:=50164067200
abbrev ad9:=49404182574
abbrev ae0:=47983020800
abbrev ae1:=47256177452
abbrev ae2:=47244820480
abbrev ae3:=46892497600
abbrev ae4:=46892321515
abbrev ae5:=45801971754
abbrev ae6:=45108338730
abbrev ae7:=44722031168
abbrev ae8:=44722028585
abbrev ae9:=44711451200
abbrev af0:=44034165353
abbrev af1:=43596661254
abbrev af2:=40812306432
abbrev af3:=40812153254
abbrev af4:=39258832896
abbrev af5:=38654855424
abbrev af6:=38177341475
abbrev af7:=38168168675
abbrev af8:=33814216704
abbrev af9:=32715696000
abbrev ag0:=31625172800
abbrev ag1:=30534533120
abbrev ag2:=30064772892
abbrev ag3:=29444015835
abbrev ag4:=28353601536
abbrev ag5:=27924104858
abbrev ag6:=27917287450
abbrev ag7:=26843547225
abbrev ag8:=25875726336
abbrev ag9:=25875709974
abbrev ah0:=25875709952
abbrev ah1:=25807818752
abbrev ah2:=25803362816
abbrev ah3:=25769820182
abbrev ah4:=23628177430
abbrev ah5:=21810382080
abbrev ah6:=19629342738
abbrev ah7:=17213427731
abbrev ah8:=17213427712
abbrev ah9:=16361717775
abbrev ai0:=15036055552
abbrev ai1:=14176748352
abbrev ai2:=11995709440
abbrev ai3:=10737418890
abbrev ai4:=0x9a69a69a69a68e39249248618a2
abbrev ai5:=0x9659e79e79e79249658a28a28e3
abbrev ai6:=0x9249249249249249248618628a2
abbrev ai7:=0x8a28a49259659658618a28a28a2
abbrev ai8:=0x8638e38e39249249249248628a0
abbrev ai9:=0x229658a59a69e28e38e38e4925
abbrev aj0:=0x228a49259659658618a28a28a2
abbrev aj1:=8915106
abbrev aj2:=2622090
abbrev aj3:=0x228a2
abbrev aj4:=9666036288
abbrev aj5:=6847832064
abbrev aj6:=6847725576
abbrev aj7:=6847725568
abbrev aj8:=6711410720
abbrev aj9:=6579464616
abbrev ak0:=6442557448
abbrev ak1:=4697623848
abbrev ak2:=4697620520
abbrev ak3:=4563402784
abbrev ak4:=3643383808
abbrev ak5:=3640763584
abbrev ak6:=3506962432
abbrev ak7:=3506642944
abbrev ak8:=3221749792
abbrev ak9:=2150105096
abbrev al0:=15470331
abbrev al1:=1359151104
abbrev al2:=10750569
abbrev al3:=0x9a69a69a69a49249218618a2
abbrev al4:=0x820820820820820820820820
abbrev al5:=0x24925965
abbrev al6:=0x228e49259618a28a28a38e0
abbrev al7:=0x219249248618618a28a28a2
abbrev al8:=0x218a4924924924924924862
abbrev al9:=939524152
abbrev am0:=920346678
abbrev am1:=920125494
abbrev am2:=872628276
abbrev am3:=869219571
abbrev am4:=835129344
abbrev am5:=715653162
abbrev am6:=698784320
abbrev am7:=646988294
abbrev am8:=596520995
abbrev am9:=583270931
abbrev an0:=528349120
abbrev an1:=494262080
abbrev an2:=494260224
abbrev an3:=486659933
abbrev an4:=469763840
abbrev an5:=460173339
abbrev an6:=443023386
abbrev an7:=425985600
abbrev an8:=422055144
abbrev an9:=352407552
abbrev ao0:=323749056
abbrev ao1:=285941792
abbrev ao2:=285278208
abbrev ao3:=269164576
abbrev ao4:=187478016
abbrev ao5:=184550091
abbrev ao6:=170394240
abbrev ao7:=137013672
abbrev ao8:=0xa299628a28e3924924925
abbrev ao9:=0x9a59e59a38e38e59628e3
abbrev ap0:=0x9249259618a28a28a38e0
abbrev ap1:=0x9248a38e4924924921862
abbrev ap2:=0x8a4924924924924924862
abbrev ap3:=0x8649259618a28a28a38e0
abbrev ap4:=0x8628e4924924924924862
abbrev ap5:=0x8619249248618628a28a2
abbrev ap6:=0x8238638e4924924924862
abbrev ap7:=6555200
abbrev ap8:=0x249259618a28a28a38e0
abbrev ap9:=0x248a38e38e49249218a2
abbrev aq0:=0x23925965965961861862
abbrev aq1:=0x238638e4924924924862
abbrev aq2:=0x228e4924924924924862
abbrev aq3:=0x218e39218a4924924862
abbrev aq4:=0x209238e4924924924921
abbrev aq5:=0x208e3924924924924862
abbrev aq6:=0x208e38e18618a28a28a2
abbrev aq7:=0x208e38618618a28a28a2
abbrev aq8:=(dv,5)
abbrev aq9:=(gj,5)
abbrev ar0:=(ea,6)
abbrev ar1:=(fo,5)
abbrev ar2:=(pa,6)
abbrev ar3:=(jg,5)
abbrev ar4:=(ia,5)
abbrev ar5:=(ks,6)
abbrev ar6:=(ja,6)
abbrev ar7:=(iq,5)
abbrev ar8:=(im,5)
abbrev ar9:=(gu,5)
abbrev as0:=(gc,7)
abbrev as1:=(du,5)
abbrev as2:=(km,5)
abbrev as3:=(jq,4)
abbrev as4:=(jf,5)
abbrev as5:=(eo,4)
abbrev as6:=(kk,5)
abbrev as7:=(gw,5)
abbrev as8:=(dr,6)
abbrev as9:=(o6,5)
abbrev at0:=(ni,9)
abbrev at1:=(nf,5)
abbrev at2:=(ky,7)
abbrev at3:=(kv,6)
abbrev at4:=(kl,6)
abbrev at5:=(kf,6)
abbrev at6:=(jv,5)
abbrev at7:=(jt,6)
abbrev at8:=(jp,5)
abbrev at9:=(ib,8)
abbrev au0:=(gk,5)
abbrev au1:=(fm,9)
abbrev au2:=(fl,7)
abbrev au3:=(fk,6)
abbrev au4:=(vh,5)
abbrev au5:=(ud,6)
abbrev au6:=(nm,5)
abbrev au7:=(nj,5)
abbrev au8:=(my,5)
abbrev au9:=(md,6)
abbrev av3:=(lz,6)
abbrev av4:=(kw,6)
abbrev av5:=(ku,4)
abbrev av6:=(jz,5)
abbrev av7:=(ix,5)
abbrev av8:=(ii,4)
abbrev av9:=(ig,7)
abbrev aw0:=(ec,6)
abbrev aw1:=(dj,9)
abbrev aw2:=(pk,11)
abbrev aw3:=(ip,10)
abbrev aw4:=(wr,7)
abbrev aw5:=(tu,5)
abbrev aw6:=(s7,6)
abbrev aw7:=(rl,5)
abbrev aw8:=(ow,6)
abbrev aw9:=(ov,8)
abbrev ax0:=(ou,6)
abbrev ax1:=(ms,6)
abbrev ax2:=(kr,4)
abbrev ax3:=(kg,6)
abbrev ax4:=(jr,6)
abbrev ax5:=(jk,6)
abbrev ax6:=(jd,5)
abbrev ax7:=(ir,5)
abbrev ax8:=(gz,9)
abbrev ax9:=(gr,7)
abbrev ay0:=(gl,7)
abbrev ay1:=(gi,5)
abbrev ay2:=(en,9)
abbrev ay3:=(2665,5)
lemma e6:U.all (fun x=>(Nat.land x b2==x)&&(x != 0)&&(x != b2))=true:=by decide +kernel
lemma e9:U.Nodup:=by decide +kernel
abbrev Zr:List (ℕ×ℕ):=[]
abbrev Zs:List (ℕ×ℕ):=[]
abbrev Yu:=[aq8,at8,ar9]
abbrev Yv:List (ℕ×ℕ):=[]
abbrev Yw:List (ℕ×ℕ):=[]
abbrev Yx:=[(eh,8),ay0,at8,ar9,aq8,as7,(uj,4),ar7]
abbrev Yy:List (ℕ×ℕ):=[]
abbrev Yz:=[(fs,5),aw5]
abbrev Za:=[(ot,8),(gv,8),(s6,8)]
abbrev Zb:=[(ol,7),(ab2,5),at1,aq8]
abbrev Zc:=[(688036416,8),(ma,8),(rt,8),(237177,8),(170560,5),(553785408,5),(rv,5),ay3,(ru,8)]
abbrev Zd:=[(vv,5),ar4]
abbrev Ze:List (ℕ×ℕ):=[]
abbrev Lx:List (ℕ×ℕ):=[]
abbrev Ly:=[(687868480,4)]
abbrev Zf:=[(mt,7),as0,(yx,5),(vc,5),ay3,ar1,(zh,5),aq9,(ld,6)]
abbrev Zg:=[as5]
abbrev Zh:=[(54526156850,9),(et,9),(tj,7),(su,7),as7,(sv,5),at7,(35433615393,4),(35987263488,5),(ka,6)]
abbrev Lw:=[ay0,(vb,7),ar7,at8,as7,(sv,5),aq8,ar8]
abbrev Lz:=[(am5,6),(698613801,6),(tq,6)]
abbrev Ma:List (ℕ×ℕ):=[]
abbrev Mb:=[(ld,6),(ai1,5)]
abbrev Mc:=[(xd,8),(56706993460,8),(851971250,8),(af3,8),(23997187456,8),(872418612,6),(56706993408,6),(851971200,6),(nx,6),(13110450,6),(9963942,6),(374867328,6)]
abbrev Md:=[(yj,9),(wk,9),(pd,9),(nl,9),(ac7,11)]
abbrev Me:List (ℕ×ℕ):=[]
abbrev Mf:=[(eo,5),(pw,5)]
abbrev Mg:List (ℕ×ℕ):=[]
abbrev Mh:List (ℕ×ℕ):=[]
abbrev Mn:=[as1]
abbrev Iq:=[(fj,7),(fk,7),as1,(gy,5),av8,(uz,5),(ug,8)]
abbrev Mi:List (ℕ×ℕ):=[]
abbrev Mj:=[(ed,4)]
abbrev Kc:=[(fk,7),(fj,7),(gy,5),as1,av8,(uz,5),(xu,5),(am2,6),(af4,5)]
abbrev Kd:=[(fk,7),(fj,7),(gy,5),as1,av8,(uz,5)]
abbrev Mk:=[(tp,6)]
abbrev Ml:=[av5]
abbrev Mm:=[(fr,9),(61069069880,9),(ag2,7),(47982840576,7),(lj,5),(sp,5),(jm,6),(vo,4),(rf,5),(jj,6)]
abbrev Mo:=[(lg,7),(lh,5),(ai0,5),(ie,6)]
abbrev Mp:=[(gp,9)]
abbrev Mq:=[(oq,5),(eg,5),(oo,4),(gq,6),(kh,6)]
abbrev Ib:=[aw9,(yx,5),ay3,ar1,as9,ar3,(zh,5),ax7,au4,as2,aw7,(tm,8)]
abbrev Jq:=[aw9,(yx,5),ay3,ar1,as9,ar3,(zh,5),ax7,au4,as2,aw7,(o0,9)]
abbrev Jr:=[aw9,(yx,5),ay3,ar1,as9,ar3,(zh,5),ax7,au4,as2,aw7]
abbrev Mr:=[ay0]
abbrev Ms:=[(et,9),(vz,7),(fa,8),ar3,au0,(jh,6)]
abbrev Mt:=[(nv,8),(sx,10),(fm,10),(ac0,10),(al9,5),(rv,5),(402654744,5),(3640,5),at5,(xr,5)]
abbrev Mu:List (ℕ×ℕ):=[]
abbrev Mv:=[(lj,5),(ag6,5),(15032385550,5),(rh,5),(114716,4)]
abbrev Mw:=[ar4]
abbrev Mx:=[(ke,7),(436209306,7),(ah6,5)]
abbrev My:=[(md,8),(28360310810,9),(sy,9),(we,5),(19629343872,5),(ah6,5)]
abbrev Mz:=[(sx,11)]
abbrev Na:=[(xu,5),(eg,5),(re,5),(fs,5),(li,7)]
abbrev Nb:=[(nv,8),(kc,9),(ag5,9),(fm,10)]
abbrev Nc:=[(yj,10)]
abbrev Iu:=[as0,au2,as9,ar1,ar3,au0,as2,as6,aq9,as4,ar0,(tm,8)]
abbrev Ke:=[as0,au2,as9,ar1,ar3,au0,as2,as6,aq9,as4,ar0,(ea,7)]
abbrev Ky:=[as0,au2,as9,ar1,ar3,au0,as2,as6,aq9,as4,ar0,(s8,9)]
abbrev Lh:=[as0,au2,as9,ar1,ar3,au0,as2,as6,aq9,as4,ar0,(gv,7)]
abbrev Li:=[as0,au2,as9,ar1,ar3,au0,as2,as6,aq9,as4,ar0]
abbrev Nm:=[(xf,7),(mv,7),(sp,5),as1,(gy,5),(lj,5)]
abbrev Ih:=[(jh,7),(wh,8),(zn,5),ar4,(ku,5),au7,ar7,(9175075,5),ar3,(ng,5),(vz,6),at7,(am8,9)]
abbrev Ii:=[(jh,7),(wh,8),(zn,5),ar4,(ku,5),au7,ar7,(9175075,5),ar3,(ng,5),(vz,6),at7]
abbrev Nd:=[(kc,9),(63250108090,10),(fm,10),(dc,10),(oc,7),(s2,7),(rv,5),(36507224226,5),(aj1,5),(2730,5),(37077647394,5),(rx,5),(eo,5),(xr,5),(ai3,5),(aj2,5),(ed,5),aw6,at5]
abbrev Nf:=[(ey,11)]
abbrev Ng:List (ℕ×ℕ):=[]
abbrev Nh:=[(ke,6),(s9,5)]
abbrev Ni:=[(eg,4)]
abbrev Io:=[at3,au9,(wc,6),(ze,6),av3,(yy,7),aw4,(sc,5),ar4,ay1]
abbrev Kb:=[at3,au9,(wc,6),(ze,6),av3,(yy,7),aw4,(sc,5),ay1,ar4]
abbrev Kz:=[at3,au9,(wc,6),(ze,6),av3,(yy,7),aw4,(sc,5),(nl,9)]
abbrev La:=[at3,au9,(wc,6),(ze,6),av3,(yy,7),aw4,(sc,5)]
abbrev Nj:=[(kb,8),(dw,8),ay2,(47983017984,7),(li,7),(tw,9),(fs,5),aw5,(am2,6),(ae2,5)]
abbrev Nk:=[(jm,8),ay2,(xf,7),(tw,9),(738380544,6),(aa5,6),(pd,8),(vo,5),(an4,5)]
abbrev Nl:=[(jj,8),ay2,(mv,7),(tw,9),(2860,5),(469763868,6),(116508,6),(pd,8),(12884902668,5)]
abbrev Nn:=[(fk,7),(xk,5),(fe,5)]
abbrev No:=[(kb,7),(jj,7),(dw,7),(li,7),(uh,8),(xg,5),(2860,5),aw5]
abbrev Np:=[aw0,(lg,6),(15270936576,6),(ie,6)]
abbrev Nq:=[ay2,(fr,9),(65431392000,10),(sj,10),(kb,7),(jm,7),(mv,7),(xf,7),(xm,8),(pd,8),aw5,(fs,5),(183040,5),(an4,5),(2860,5),(ah5,5),(xk,5),(xg,5)]
abbrev Nr:=[(dn,12)]
abbrev Ns:=[at1,aq9,aq8]
abbrev Nt:=[(eh,8),(rg,8),(ll,9),(gv,7),ar7,at1,(os,5)]
abbrev Nu:=[(eb,11)]
abbrev Nv:=[(ag6,5),(xr,5),(ai3,5)]
abbrev Oa:=[(eh,6),(tp,5),(rd,5),(20401172499,5)]
abbrev Hs:=[(pu,8),av6,(pv,5),(ui,5),ar9,ar7,(os,5),ar8,at7,ar6,ax9,(iw,9)]
abbrev Jl:=[(pu,8),av6,(pv,5),(ui,5),ar9,ar7,(os,5),ar8,at7,ar6,ax9,(et,9)]
abbrev Jm:=[(pu,8),av6,(pv,5),(ui,5),ar9,ar7,(os,5),ar8,at7,ar6,ax9]
abbrev Nw:=[(fr,9),(jj,7),(jm,7),(pd,8),(xk,5),(ah5,5)]
abbrev Nx:=[(af6,9)]
abbrev Ny:=[(s8,9)]
abbrev Nz:=[(s8,9)]
abbrev Ob:=[(xh,8),(lc,8),ax5,ar6,(fl,6),(gv,6),(lq,6),(ta,6),(pl,7),(ut,5),(xi,5),(va,5)]
abbrev Oc:=[(lm,8),(ac2,9),ax8,(ds,10)]
abbrev Od:=[(ds,11)]
abbrev Oe:=[(mr,8),(xn,9),(54761041971,9),(855846963,9),as7,ax4,(su,6)]
abbrev Of:=[(lj,5),(sp,5),(rf,4)]
abbrev Il:=[as0,(iw,8),av7,(pn,5),ar1,au8,aq9,(rd,5),(ac2,9)]
abbrev Jw:=[as0,(iw,8),av7,(pn,5),ar1,au8,aq9,(rd,5),(gv,7),(os,5)]
abbrev Kt:=[as0,(iw,8),av7,(pn,5),ar1,au8,aq9,(rd,5),(iw,9)]
abbrev Ku:=[as0,(iw,8),av7,(pn,5),ar1,au8,aq9,(rd,5)]
abbrev Ia:=[(lm,7),(ll,8),at1,au6,aq9,ax6,au8,aq8,ar7,at8,ar8,ax4,ax9,(xn,9)]
abbrev Jp:=[(lm,7),(ll,8),at1,au6,aq9,ax6,au8,aq8,ar7,at8,ar8,ax4,ax9,(ll,9)]
abbrev Km:=[(lm,7),(ll,8),at1,au6,aq9,ax6,au8,aq8,ar7,at8,ar8,ax4,ax9,(lm,8)]
abbrev Kn:=[(lm,7),(ll,8),at1,au6,aq9,ax6,au8,aq8,ar7,at8,ar8,ax4,ax9]
abbrev Og:=[ax8,(et,9),(ga,10),(62159818809,10),(eb,10),(jt,7),(mr,7),(ka,7),(lm,7),as7,ar1,(44023582720,5),(sv,5),(pn,5),av7,ax6]
abbrev Oh:=[(tm,8),(pl,9),(lc,9),(ut,6),(el,6),(fl,6),(rx,5)]
abbrev Oi:=[(la,11)]
abbrev Oj:=[(dt,11)]
abbrev Ht:=[(iz,8),(pm,5),ax7,au4,as4,as2,as6,aw7,au0,(ld,6),ax1,(s9,5),(ae7,9)]
abbrev Hu:=[(iz,8),(pm,5),ax7,au4,as4,as2,as6,aw7,au0,(ld,6),ax1,(s9,5)]
abbrev Ok:=[(ec,8),(gh,8),(jh,8),(ke,8),(dt,10),(la,10),av6,ar4,(mb,5)]
abbrev Ol:=[(dx,11)]
abbrev Om:=[(ex,11)]
abbrev If:=[(ol,7),(lk,8),aq8,(ij,5),at8,at1,ax6,(ab2,5),au6,(zl,5),ar8,(mb,5),(s9,5),(jo,7),(rg,8)]
abbrev Ig:=[(ol,7),(lk,8),aq8,(ij,5),at8,at1,ax6,(ab2,5),au6,(zl,5),ar8,(mb,5),(s9,5),(jo,7)]
abbrev On:=[(py,9),(xv,9),(la,10),(ex,10),(dx,10),(dt,10),(ec,7),(gh,7),(mw,8),(28998108864,8),(tc,5),ar3,ar9,ay1,au7,av6,(28991141568,7),(7190208,7)]
abbrev Oo:=[(fk,7),(ur,7),(47256174636,7),(li,7),(dr,7),(xg,5)]
abbrev Op:=[(mr,7),(44034330624,7),(fa,8),(ic,8),as7,(uj,5),(pm,5),as4,(s3,5),aq8]
abbrev Oq:=[(ln,9),(fr,9),(16357847040,9),(mi,10),(28998217755,10)]
abbrev Os:=[ax8,(lf,7),(af4,5),(re,5),ax0]
abbrev Ot:=[(nl,9),(kv,7),(lz,7),(zg,5),at6,aw5,(58240,5)]
abbrev Ou:=[ax8,as0,(jt,7),aq9,(pn,5),ax4,(su,6)]
abbrev Ov:=[(ew,10),(jb,10)]
abbrev Ir:=[(jk,7),(pu,8),(rh,5),(uu,5),(tc,5),(ai2,5),au6,ar8,(pv,5),ar6,at7,(ae5,8),(gv,6),ax8]
abbrev Is:=[(jk,7),(pu,8),(rh,5),(uu,5),(tc,5),(ai2,5),au6,ar8,(pv,5),ar6,at7,(ae5,8),(gv,6)]
abbrev Ow:=[(jb,10),(gq,7),at9,(ew,9),at6,ar9,as8,(fs,4)]
abbrev Ox:=[(rh,5),(ed,5)]
abbrev Hy:=[(ec,7),(vd,8),(tc,5),(tb,5),ar9,ar4,(me,5),(xw,7),(oj,8),(vi,5),(vl,6),(ie,6),(ec,8)]
abbrev Hz:=[(ec,7),(vd,8),(tc,5),(tb,5),ar9,ar4,(me,5),(xw,7),(oj,8),(vi,5),(vl,6),(ie,6)]
abbrev Oy:=[(py,9),(gg,10)]
abbrev Ij:=[au2,(mt,7),aw9,(vc,5),(pm,5),as6,au4,ar0,(al2,6),ax1,(ta,6),(lc,9)]
abbrev Js:=[au2,(mt,7),aw9,(vc,5),(pm,5),as6,au4,ar0,(al2,6),ax1,(ta,6),(ea,7),(tr,5)]
abbrev Jt:=[au2,(mt,7),aw9,(vc,5),(pm,5),as6,au4,ar0,(al2,6),ax1,(ta,6)]
abbrev Oz:=[(jb,10),(dw,7),(dr,7),(ew,9),aw5,(re,5),(fe,5)]
abbrev Pa:=[ax0,(kh,6),(ag1,4),(fs,4),(27263078400,5)]
abbrev Pb:=[(ag7,6)]
abbrev Pc:=[(sy,8),(ao5,6),(gv,6),(ag7,6),(jo,7),(ya,7),(xq,7),(tr,4)]
abbrev Pd:=[(dw,7),(32212379520,8),(ew,9),(gg,9),aw5,(eg,5),(21480161280,5),(re,5),(28353603200,7),as8]
abbrev Pe:=[(jb,10)]
abbrev Pf:=[(nl,9)]
abbrev Pg:=[(gg,10)]
abbrev Ph:=[(py,9)]
abbrev Pi:=[(jm,6),(kh,6),(dw,6),(ol,6),ax0,(rc,6),(lk,7),(22900987200,7),(31625054016,7),(tn,7),av8,(ag1,4),(s3,4),(54080,4),(oi,7)]
abbrev Pj:=[(ve,8),at9,(gp,8),(af9,9),(ew,9),at3,(ke,6),(gq,6),(sc,5)]
abbrev Pk:=[(la,10)]
abbrev Rs:List (ℕ×ℕ):=[]
abbrev Qc:=[(gh,6),(rd,5),(20406075411,4)]
abbrev Im:=[ay0,(ka,7),(iv,8),as7,(aa8,5),(aa9,5),av7,aq8,(lf,6),(lp,7),(tj,6),(iv,9)]
abbrev Jy:=[ay0,(ka,7),(iv,8),as7,(aa8,5),(aa9,5),av7,aq8,(lf,6),(lp,7),(tj,6),(lf,7)]
abbrev Jz:=[ay0,(ka,7),(iv,8),as7,(aa8,5),(aa9,5),av7,aq8,(lf,6),(lp,7),(tj,6)]
abbrev Pl:=[(dk,10)]
abbrev Pm:=ae
abbrev Pn:=ae
abbrev Po:=ae
abbrev Pp:=[(45812809770,9)]
abbrev Pq:=[(ab8,8),(pe,8),(tb,5),(ed,5),(954204216,6),(am5,6),(an6,6)]
abbrev Pr:=[(ff,10)]
abbrev Ps:=ad
abbrev Pt:=ad
abbrev Pu:=[(we,5),at6,ay1,ar4]
abbrev It:=[at4,(ma,6),ar5,aw8,av4,ar2,(tk,8),(51118083,5)]
abbrev Kg:=[at4,(ma,6),ar5,aw8,av4,ar2,aw9,as9]
abbrev Lb:=[at4,(ma,6),ar5,aw8,av4,ar2,ar1,(rx,5)]
abbrev Lc:=[at4,(ma,6),ar5,aw8,av4,ar2]
abbrev Pv:List (ℕ×ℕ):=[]
abbrev Pw:List (ℕ×ℕ):=[]
abbrev Je:=[au1,(aa7,7),(aa3,7),(yp,7),(xy,7),(yo,7),(ab1,7),(yk,7),(yi,7),(fm,10)]
abbrev Ki:=[au1,(aa7,7),(aa3,7),(yp,7),(xy,7),(yo,7),(ab1,7),(yk,7),(yi,7),(ng,5),ar4]
abbrev Kj:=[au1,(aa7,7),(aa3,7),(yp,7),(xy,7),(yo,7),(ab1,7),(yk,7),(yi,7)]
abbrev Px:=[(ff,10),(kq,9),(ex,9),(tv,9),aw3]
abbrev Py:=[(am8,9),(ex,10)]
abbrev Pz:=[(o0,9),(pb,9)]
abbrev Qa:=[(fm,10)]
abbrev Qb:=[(ff,10)]
abbrev Jj:=[(rg,6),aw0,(lq,6),(eh,6),(jh,6),(gh,6),(oj,7),(ic,7),(ab0,7),(mw,7),(ag4,5),(ao4,5),(ic,8)]
abbrev Jk:=[(rg,6),aw0,(lq,6),(eh,6),(jh,6),(gh,6),(oj,7),(ic,7),(ab0,7),(mw,7),(ag4,5),(ao4,5)]
abbrev Ik:=[ax5,(el,6),at5,aw0,(sk,7),at2,as5,as3,(sl,5),(al9,5),(el,7)]
abbrev Qp:=[av6,au7,(yl,5),as3]
abbrev Jx:=[ax5,(el,6),at5,aw0,(sk,7),at2,as5,as3,(sl,5),au7,(sn,7)]
abbrev Ks:=[ax5,(el,6),at5,aw0,(sk,7),at2,as5,as3,(sl,5),(ec,7)]
abbrev Lf:=[ax5,(el,6),at5,aw0,(sk,7),at2,as5,as3,(sl,5),(ab8,8),(pe,8)]
abbrev Lg:=[ax5,(el,6),at5,aw0,(sk,7),at2,as5,as3,(sl,5)]
abbrev Qd:=[aw8,au5,ar2,(ap7,4),(1625,4)]
abbrev Ic:=[au1,aw1,(al0,8),ax2,(1625,4),(ap7,4),av5,(aa4,5),(yz,5),(an7,5),(ao0,5),(dj,10)]
abbrev Id:=[au1,aw1,(al0,8),ax2,(1625,4),(ap7,4),av5,(aa4,5),(yz,5),(an7,5),(ao0,5)]
abbrev Ie:=[(pf,9),at0,(vx,9),(tv,9),(ff,9),(wd,9),aw3,(ly,10),(rt,6),aw6,au9,au5,ar2,(ru,7),(wg,7),aw1,au1,(ex,10)]
abbrev Ju:=[(pf,9),at0,(vx,9),(tv,9),(ff,9),(wd,9),aw3,(ly,10),(rt,6),aw6,au9,au5,ar2,(ru,7),(wg,7),aw1,au1,(dj,10)]
abbrev Kq:=[(pf,9),at0,(vx,9),(tv,9),(ff,9),(wd,9),aw3,(ly,10),(rt,6),aw6,au9,au5,ar2,(ru,7),(wg,7),aw1,au1,(o0,9)]
abbrev Kr:=[(pf,9),at0,(vx,9),(tv,9),(ff,9),(wd,9),aw3,(ly,10),(rt,6),aw6,au9,au5,ar2,(ru,7),(wg,7),aw1,au1]
abbrev Qv:=[(pv,5),(ng,5),(ui,5),(zn,5),(af2,6),(vl,6)]
abbrev Qw:=[(ld,6)]
abbrev Qx:=[(453095451,8),(an6,6),(tq,6),(ab0,7)]
abbrev Qy:=[(zm,5),(aj2,5),(3728270,7),aw4]
abbrev Qz:=[(32212379550,10),(kb,7),(jy,9),(ab9,9),(15978300,9),(38664290304,5),(53687296050,6),au3,aw2]
abbrev Ra:=[(ac0,10),(ji,10)]
abbrev Rb:=[(ny,8),(fa,7),(835129393,7)]
abbrev Rc:=[(s4,5)]
abbrev Iy:=[(wj,9),aw6,au5,(116508,6),(xy,7),aw4,(xz,6),at6,(pb,8)]
abbrev Iz:=[(wj,9),aw6,au5,(116508,6),(xy,7),aw4,(xz,6)]
abbrev Rd:=[(ji,10),(vf,7),(ab5,9),(ts,10),at6,(25776096768,5),as8]
abbrev Re:=[(mi,10),(gf,7),(15032442894,7),(kc,8),(49404370944,8),(ed,5)]
abbrev Rf:=[(pb,9),(wk,9)]
abbrev Jh:=[(gp,8),at5,(mv,6),(s6,6),(sw,7),(rf,4),(mv,7)]
abbrev Ji:=[(gp,8),at5,(mv,6),(s6,6),(sw,7),(rf,4)]
abbrev Iw:=[(um,9),au3,(li,6),as8,at2,(sw,7),(xz,6),(ab5,9)]
abbrev Kk:=[(um,9),au3,(li,6),as8,at2,(sw,7),(xz,6),(ab9,9)]
abbrev Kl:=[(um,9),au3,(li,6),as8,at2,(sw,7),(xz,6)]
abbrev Rg:=[(pb,8),at9,(xm,8),(nr,9),(it,10),at6,at2]
abbrev Rh:=[(ji,10)]
abbrev Ri:=[(kc,9)]
abbrev Rj:=[(mi,10)]
abbrev Rk:=[(wk,9)]
abbrev Rl:=[(47256357632,8),(ae1,8),(xm,8),at9,(wj,9),(um,9),(oc,6),(gf,6),(58254,6),au5,aw2]
abbrev Qe:=[ax8,(ac6,10),(dx,10),(si,11),(29451202587,11),(ac8,11),(58888252854,11),aw2,(df,12),(kb,7),(vj,8),(mx,8),(kq,9),(ab4,12),(jy,9),(tw,9),(ab7,12)]
abbrev Qf:=[(ow,8),(kw,8),(lq,8),(tk,9)]
abbrev Qg:=[(dt,11)]
abbrev Qh:=[(cr,11)]
abbrev Qi:=[as0,au2]
abbrev Qj:=[(tm,8),(lc,9),(ae7,9),(ae8,8),(tk,8),as4,(51118083,5),ax7,ar2,(xl,7),(aj4,5)]
abbrev Qk:=[(dj,10),(dt,10),(cr,10),(eu,10),(tk,8),as2,aw7,au0,ax7,as4,(aj1,5),(10488360,5),(42960161280,5),(aj4,5),(vy,6),ar2,ar0,(ta,6),(fl,6)]
abbrev Ql:=[(ad9,9)]
abbrev Qm:=[(am4,6)]
abbrev Qn:=[(fj,6)]
abbrev Qo:=[(fa,8),(ig,8),(am4,6),(ad0,7)]
abbrev Hx:=[(mx,8),(vg,9),(dx,9),(ex,9),(jn,9),ay1,ar9,(we,5),aq8,at6,(ij,5),ax3,(xp,7),(dx,10)]
abbrev Jn:=[(mx,8),(vg,9),(dx,9),(ex,9),(jn,9),ay1,ar9,(we,5),aq8,at6,(ij,5),ax3,(xp,7),(ex,10)]
abbrev Jo:=[(mx,8),(vg,9),(dx,9),(ex,9),(jn,9),ay1,ar9,(we,5),aq8,at6,(ij,5),ax3,(xp,7)]
abbrev Qq:=[as1,(gy,5)]
abbrev Hq:=[(ie,7),(yl,5),(ti,5),av6,as1,au7,(oo,5),(me,5),(sn,7),(nt,7),(nv,8)]
abbrev Hr:=[(ie,7),(yl,5),(ti,5),av6,as1,au7,(oo,5),(me,5),(sn,7),(nt,7)]
abbrev Qr:=[(ns,10)]
abbrev Qs:=[(zg,5),(ao6,5),(238609280,7),(12249984,7)]
abbrev Qt:List (ℕ×ℕ):=[]
abbrev Qu:=[(ex,9),(ew,9),(an1,9),(yq,5),ar4,(me,5),(wc,6),(an2,6)]
abbrev Rm:=[(mh,10),(ac9,10),(jc,11),(xc,11),(an0,11),(db,12)]
abbrev Rn:=[(ng,5),ar4,(am1,7)]
abbrev Ro:=[(ka,7),ar0]
abbrev Rp:=[ar0]
abbrev Rq:=[(ad9,9),(gp,9),(mi,10),(ur,7),(dr,7),ay2,(am0,9),(jy,9),(58902405120,9),(ie,6),(41449685030,7),(ai0,5),(am1,7),(od,6)]
abbrev Iv:=[(kh,7),(ny,8),(lp,8),aq8,(oq,5),(vm,5),(vv,5),(ti,5),as1,au3,(fj,6),(iv,9)]
abbrev Kf:=[(kh,7),(ny,8),(lp,8),aq8,(oq,5),(vm,5),(vv,5),(ti,5),as1,au3,(fj,6),ay2]
abbrev Kw:=[(kh,7),(ny,8),(lp,8),aq8,(oq,5),(vm,5),(vv,5),(ti,5),as1,au3,(fj,6),ay0,as7,(xu,5)]
abbrev Kx:=[(kh,7),(ny,8),(lp,8),aq8,(oq,5),(vm,5),(vv,5),(ti,5),as1,au3,(fj,6)]
abbrev Rr:List (ℕ×ℕ):=[]
abbrev Ix:=[ax0,(lg,6),(ot,6),ax3,as8,(ic,7),(oi,7),av9,(vn,4),(wq,4),av8,(wf,4),(ic,8)]
abbrev Kh:=[ax0,(lg,6),(ot,6),ax3,as8,(ic,7),(oi,7),av9,(vn,4),(wq,4),av8,(wf,4),(ig,8)]
abbrev Ld:=[ax0,(lg,6),(ot,6),ax3,as8,(ic,7),(oi,7),av9,(vn,4),(wq,4),av8,(wf,4),(dr,7),(lg,7)]
abbrev Le:=[ax0,(lg,6),(ot,6),ax3,as8,(ic,7),(oi,7),av9,(vn,4),(wq,4),av8,(wf,4)]
abbrev Jf:=[(wj,9),at4,(aa5,6),(vy,6),at3,(yr,4),(ym,9)]
abbrev Jg:=[(wj,9),at4,(aa5,6),(vy,6),at3,(yr,4)]
abbrev In:=[(si,11),(uv,8),at9,(mh,9),at0,(uo,9),(px,9),(fc,9),(wy,10),ar5,av3,(fa,7),av9,(wz,10)]
abbrev Jv:=[(si,11),(uv,8),at9,(mh,9),at0,(uo,9),(px,9),(fc,9),(wy,10),ar5,av3,(fa,7),av9,(ig,8),(an1,9)]
abbrev Ko:=[(si,11),(uv,8),at9,(mh,9),at0,(uo,9),(px,9),(fc,9),(wy,10),ar5,av3,(fa,7),av9,(fj,7)]
abbrev Kp:=[(si,11),(uv,8),at9,(mh,9),at0,(uo,9),(px,9),(fc,9),(wy,10),ar5,av3,(fa,7),av9]
abbrev Rt:=[(ln,9),(dk,10),(ds,10),(ey,10),(jb,10),(kz,10),(jc,11),(xc,11),(df,12),(fq,12),(db,12),(an3,9),(fe,5),(ka,6)]
abbrev Ru:=[(11537196,7),(ag2,7),(vf,7),(60144225848,8),(ae1,8),(47256174592,5),(7341824,5),(lj,5)]
abbrev Rv:=[(yn,9),(wk,9),(wi,9),(nr,10),(dc,10)]
abbrev Rw:=[(dj,10)]
abbrev Rx:=[(iv,9),(kq,10),(eu,10),(ff,10),(kz,10),(uy,10),(vw,11),(ab4,12),(uf,8),(15179385,9),(mm,7)]
abbrev Ry:=ac
abbrev Rz:=[(o0,9),(11995754507,9)]
abbrev Sa:=[(jl,9),ax8]
abbrev Sb:=ac
abbrev Sc:=[(o0,9)]
abbrev Sd:=[(ae9,9)]
abbrev Se:=[(jl,9)]
abbrev Sf:=[(xh,8),(sr,8),(pu,8),(pf,9),(46171077355,9),(ae3,9),(gc,6),at4,(oc,6),ax5,at7,ar6,ax4,(ao5,6),(44023585344,6),(mr,6),(vb,6),(ss,6)]
abbrev Jc:=[(lq,6),av4,ar5,(vy,6),(ss,6),ax1,(pl,7),(iz,7),(sq,7),(va,5),aw7,as4,(iz,8)]
abbrev Jd:=[(lq,6),av4,ar5,(vy,6),(ss,6),ax1,(pl,7),(iz,7),(sq,7),(va,5)]
abbrev Ja:=[(cr,10),(sr,8),(af0,8),(dt,9),at4,(ma,6),ar5,(oc,6),(mt,6),aw8,av4,ar2,(af7,7),(iz,7),(xl,7),(sq,7),(ya,7),aw1,(o0,9)]
abbrev Jb:=[(cr,10),(sr,8),(af0,8),(dt,9),at4,(ma,6),ar5,(oc,6),(mt,6),aw8,av4,ar2,(af7,7),(iz,7),(xl,7),(sq,7),(ya,7),aw1]
abbrev Sg:=[(iv,9),(iw,9)]
abbrev Sh:=[(ln,9),ay2]
abbrev Si:=[(ac6,10)]
abbrev Sj:=[(dk,10),(ds,10)]
abbrev Sk:=[(ds,10),(uf,8),(kz,9),(uy,9),(fj,6),(lf,6),(40349204517,6),au3,(gq,6),(kh,6),(889409589,7)]
abbrev Hv:=[aw2,(ae0,8),(sr,8),(ad8,9),(oa,9),(oz,10),at3,(ss,6),(pp,7),(ao6,5)]
abbrev Hw:=[aw2,(ae0,8),(sr,8),(ad8,9),(oa,9),(oz,10),at3,(ss,6),(pp,7)]
abbrev Ip:=[ar0,(pi,6),ar6,(nc,7),(mm,7),ax2,av5,as3,as5,(gh,7),(zn,5)]
abbrev Ka:=[ar0,(pi,6),ar6,(nc,7),(mm,7),ax2,av5,as3,as5,(yl,5),au7,(sn,7)]
abbrev Kv:=[ar0,(pi,6),ar6,(nc,7),(mm,7),ax2,av5,as3,as5,(af6,9)]
abbrev Lj:=[ar0,(pi,6),ar6,(nc,7),(mm,7),ax2,av5,as3,as5,ar3,(iw,8)]
abbrev Lk:=[ar0,(pi,6),ar6,(nc,7),(mm,7),ax2,av5,as3,as5]
abbrev Sl:=[(dq,11),(dl,11),(er,11),aw2,(32723560350,12),(df,12),(fq,12),(vj,8),(mx,8),(ny,8),(lc,8),(49073356845,8),(uf,8),at9,(gp,8),(wd,9),(vx,9),(es,9),(ff,9),(tw,9),(ey,10),(dd,11),(cr,10),(ab7,12),(wg,7),(vg,9),aw3,at0,(dc,9),(uq,8),(pf,9),(it,10),(ae3,9)]
lemma b7:((((((((((J (N 0x14360664768874970a6cb60c64d68e6cf7107516126536947557166d78e1) fo 2665 aj aj)&&(J (N 0x88010128370458240589f1a16224a032349859921b69c51a39d48650750958a4c834b5935153d740d40f390) fe fo ai aj))&&(J (N 0x843a281051669c20a35f3e131e463) fe fe ah ai))&&(J (N lv) ij fe af ah))&&((((J (N 0x10070629841e88c59274b46364735f6c93e16883a0) dv ij ai af)&&(J (N 0x8038120280350468550640728888958a70b38c40e7cf4d06515927956178187d989a85b79c85d89e8a08e1) eg zm ah aj))&&(J (N 0x4941a078230e01a60861e1801df1c11d95562628443d00dc6ca6e12432e32c52dd) zl eg af ah))&&(J (N 0x60640d70729989f59310140e28871a8a059410244f7492db8e15d514370a) gw zl af af)))&&((((J (N 0x10028641871e88c5920441ca35c6627d04d608520b39d6a381151708320981b3a168f515) eg gw ai af)&&(J (N 0x1887a049430e61a00218b7a349731161d005) jp eg ai ai))&&(J (N 0x71029c0427e064e4d41da3481cd1d96cf25b60c1987512dd) gu fe ai ai))&&(au.all (fun a=>ai.contains a))))&&((((J (N 0x35904d39a08e41d5971118a370528b3db0cf11c11031800c) ec el ag ag)&&(J (N 0x8121339950781f68d0c42563dc54a8626d01923182d745d) dw ec ah ag))&&(J (N lv) ol dw af ah))&&(J (N 0x60664768844f7492db8e15d514370a) gl ol af af)))&&(((((((J (N 0x3403c641845e3926446ca7626967c584b8170c7093215) gl gl al af)&&(J (N 0x620d009601c14a0427e084e7d479a8c84df54d4995c756131b44949e7465e3) ed eg aj ai))&&(J (N 0x3c44034453403013828627de6d671575765261369440a3c944b3063473883d034c) dv ed al aj))&&(J (N 0x3003413824433c44056066476887496ca70b40f4506126536947157566d78e18e2) gw 2665 al aj))&&((((J (N 0x88010641829e70c5928c414a45c2e27505d645d7c17c73598438493db80280839a) uj kr U U)&&(J (N 0x7d44e004264e35a1c84d27de04034c6581c67d364d8967108556cf8d7751) gi fe ag ah))&&(J (N 0x4013d331934739f44d88485679c38a8228d08020d401a8c814e84349b3c95cf78030674c44b) jd gi al ag))&&(J (N 0x34f34e3504d54d44d661e6616e06a276371f6007036426c474568160668970864a74b6c7) iq jd al al)))&&((((au.all (fun a=>al.contains a))&&(J (N 0x7944a000218e61a30885255e0c024c6d83c67d31cd8962908d55e11432cf75b449) nl et bR au))&&(J (N 0x14010575871d5d25978de8a32c628b44c411) wi nl bs bR))&&(e4 wi 9 14 bs)))&&((((e4 nl 9 14 bR)&&(J (N 0x3803013423c34444052062072ca34c38d5125135d669869975c81e81f8e2) tu 2665 al aj))&&(ay.all (fun a=>ah.contains a)))&&(ay.all (fun a=>al.contains a)))))&&(((((((J (N 0x60c48668d50739981f21308170f58941b8a12951037515cb) ec dw bc ay)&&(J (N 0x1947a048230e01a6081d27de4c034c0586460536411d92568625443d00dc6ca2d58e15c344f15b7491577452dd) jj ec bq bc))&&(J (N zq) jm jj bk bq))&&(J (N 0x60a4a219631079c0046c85602543ce85a0c278b1a361731149d00548761f79330d1990018496d5) ot jm aF bk))&&((((J (N 0x8018428c07858847c351955a5d849d59c4db2132542d21972961d585f8602c638d3ce44c) gv jj aF bq)&&(J (N 0x7818428c07c58848036196da7581932542d21d72962158df8de2c72c630d3ce44c) s6 jj aF bq))&&(J (N 0x5c15025804c54845437597182df22029e1e31a226144d40c) 1022365500 ah9 (B 3581) aF))&&(e4 1022365500 10 14 (B 3581))))&&((((J (N 0x61f6606de7626a172331935a3d845c39b41d3873c834644a30940b4934945525d60010020c0144) 688036416 eh bo au)&&(J (N 0x6a068220e5526de84024c0d83c65530df6c13cd8592475d67628c42d015c44a24f163745) ma eh bo au))&&(J (N 0x6a068220e5526de84024c0d83c659371f88128d1194075d67628c42d015c44a0e16c32d1) rt eh bo au))&&(J (N 0x7980441ca7dc6623504d60451cb65d7e33514d77d985b81a) mb ij af af)))&&((((J (N 0x6063cd6c725985f5530c13ce2486da8605540c26c970a74b) ab2 mb af af)&&(J (N 0x4947a000230e19a6081d95568620c43d025c6ca2dd) nf fe af ah))&&(J (N 0x60670a74b6476c9688) dv ij af af))&&(J (N 0x4a04c254e5da58859219e1c024c2d828659329f28184d8d98875562628443d045c3ca2613c315b2e32c52d1) 237177 lk ao af))))&&(((((((J (N 0x2401c12021832842c53c634738830940a44b3cc5526d885e) 170560 2665 ao aj)&&(J (N 0x2ca7628d64505dc14418862079430e49a0025e375718749f61330d7990016e16d5) 553785408 fe ap ai))&&(J (N 0x2ca7628d61505dc4442c85e075444e8da14215165f65304d61e61200c6e16d50cf) rv fe ap ai))&&(J (N 0x2401c12021832842c53cc5526d885e) 2665 2665 ao aj))&&((((J (N 0x64c4c63587de1d204068e50870f58941b8a12951037515cb) oj lk ag af)&&(J (N 0x6817137476df60d8048966dc8ca8627908141480e000e1438d575b2c92e118f1402d27585c68de2cc8d744b) jo oj ar ag))&&(J (N 0x1c06416433447c24c519e61f1e13221a04a32d87594db45c49a5dd28644734940a30858b3525d53d6454390) ru jo ap ar))&&(bo.all (fun a=>ao.contains a))))&&((((bo.all (fun a=>ap.contains a))&&(e4 kq 10 14 bo))&&(J (N 0x8181339920751f68d1448d645c2ca5e27501435d575b2c98e144f1408d24582c65de74c) af5 gi ah ag))&&(J (N 0x4e3481da6427d44e064d04715114b15d8d700c00601879211010a11c8960cf0c90db855) ng af5 ag ah)))&&((((J (N 0x59971340d89f10128771a59440e8a01022885dd59b71540f8a1103289498) vv ng ai ag)&&(J (N 0x10171359940729f88d88a4226943883a06d53c93e161230631e75744b463) ia gi ai ag))&&(J (N 0x8146827926007d36418d65e274445015c2ca8556c3) 54526156850 vu bu au))&&(J (N wm) mt dw af ah))))=true:=by decide +kernel
lemma d1:((((((((((J (N 0x1803062443ca6dc8620d05562c544b3c10c76d985f24d553202388) gc gl af af)&&(J (N 0x3014826037841854475c87498ca4ce64f7d069581685c) yx 2665 af aj))&&(J (N 0x6003187442ca45c8e21505d644545d6413596c33db68239a) vc ij af af))&&(J (N 0x97a149560319b30f1468de5d27402d844c2c88e05d414275a44e1478df5d37412d944d74b74510a704) 2665 zf af ak))&&((((J (N 0x49462078200e31a18831e6005536df8410cd3d92475d67628c415045c2ca3e16c3463745) fo eg af ah)&&(J (N 0xc15532596c785f3cd00449619c60a7a23100c25546da2488603ce00349561b1897a130f1982dd) ir gi ak ag))&&(J (N 0x97a119548361b30f48601208809404705314b15710a116) zh ir af ak))&&(J (N 0x4947a030200e19a6083411d95568623c40d025c6ca4452dd) gj fe af ah)))&&((((J (N 0x5d44a05c24ce55a58875261e54064c6d87062d371f5811cd2592878d66e274471085c6ca1551615c38cf5db7494577632c5) 687868480 gk U U)&&(J (N 0x39468e3527de04064c4d81c665364d4167103d56cf457751) kc jl ag af))&&(J (N ro) py kc ag ag))&&(J (N 0x5a229052020e4df1cd0034a118f79561b3095e32d1) xv py ag ag)))&&((((J (N 0x1ce19a2422d42a03193c145341f3d124b01d0c50d71236c06d271e844856543) et xv al ag)&&(J (N 0x2c08c645815e74c5d228488a41c8c58cb1c17c73592438493db20280839a) tj gl ap af))&&(J (N 0x7594535cd15f8c12c76da3d454e0e08422486dd5573d18630c524b41612231201e) gf el ap ag))&&(J (N 0x30e0024947a061a18830f0034957a161b189) su gf ap ap)))&&(((((((J (N 0x44f44e4505d55d45d68e18e08e21431421442c92c82ca75b75a75c) sv jd al al)&&(J (N 0x60604464a1dc7e23504d60c56cb25d8633d1557688) 715 kr U U))&&(J (N 0x3004813026031847853464c74886494ca7cb38c50d68f4908116925536146d565685769871b89d81e85f8a1) so 715 U U))&&(J (N 0x3a06825d245e7408cc1582c635f6415d68e214445075c2ca5d54617438cf15b2c9) eo so U U))&&((((J (N 0x59971310d41f8812875da75414e4608c22c88d116371b59588f12140328959c49800c01e) fj od U U)&&(J (N zw) fk fj U U))&&(J (N 0x7633500444d66627dc1ca30e00249462079a18830f0034957a161b18961e) jt fk U U))&&(J (N 0x940a068201201e6001535df74144d8d92c77561628c44505dc2ca8d57615c344f15b2c9) 35433615393 so U U)))&&((((J (N 0x4d47e034204e65a1c84d27de04034c6581c63415568623c40d06dc24a5d58e144314f75b2c9445) uu fs ag ah)&&(J (N 0x990d310d15f0076d470e7606086dd5575915630c548b85588f78989630a792) eo uu aj ag))&&(J (N 0x8417c27808058c488389985a7987dd81c8db8d38947928577d681581f8e08a386224724824b24a3cd3ce3d13d0) 13089374208 eo aq aj))&&(J (N 0x69f21e5223a10a36d939a25855c3db0dd3c73883c64ca34904b0d30940525d64551573cc0500110010c0144) ae2 13089374208 ah aq)))&&((((J (N 0xe09415a1020480e018f0552db2831c91e101245840034635e3512978dd8857cb1e311629c4ca0620531d9) tr ae2 aj ah)&&(J (N 0x4043003824433c134534f44d5d55d370a6066887496c764b65b7598e18df) 35987263488 tr al aj))&&(J (N rp) ka fj U U))&&(bu.all (fun a=>al.contains a)))))&&(((((((bu.all (fun a=>ap.contains a))&&(J (N 0x8847838058408c17c27e381f49551751340a30938b3c644734861b69d69935138d) ey ds bz bu))&&(e4 ey 10 14 bz))&&(J (N zz) ex kq bx bo))&&((((e4 ex 10 14 bx)&&(J (N io) vb gl af af))&&(J (N 0x451cb65d7e33514d7) iq gw af af))&&(J (N lv) jp eg af ah)))&&((((J (N io) sv gw af af)&&(J (N 0x7867c780884988a8cb) im mb af af))&&(J (N yf) gz et af af))&&(J (N 0x3463d845e3924002592df21328155a5e0582761703162) ae9 gz al af)))&&((((J (N 0xc0cf08e11015104d0120d5094116157053) jl ae9 aj al)&&(J (N 0x2401812831c42022c555e49f5a14e25205e36d86d971b2862475925533cc3cd40f) yj jl ao aj))&&(J (N 0x2192d318d29f24175460e7206c24915a354500f12161c49631032200418a78c) pb kc ao ag))&&(J (N 0x20a82251639008469c) wk pb ao ao))))&&(((((((J (N 0x28720a89f8227136d569675765461268d6cf65075170e60c101084) pd pb ao ao)&&(J (N 0x20a20b8228235165173903916416c368470574260075c69d) nl pb ao ao))&&(J (N 0x3cc6c65580de25284038d68751909f21380140e70859a12029488240f28971b12159588345074a5dc1622d68c4) tq ld ak af))&&(J (N 0x6c32c68de5d274015844c2c88e05d414275a44e641745704) am5 tq ak ak))&&((((J (N zy) 698613801 tq ak ak)&&(J (N 0x30835a4424143e06077417136df00b1170e33cc7866d80c089285e88a562849) xd aa6 ao ak))&&(J (N 0x8181f51320769938d) 56706993460 xd ao ao))&&(J (N 0x5a25615e349e4df520) 851971250 xd ao ao)))&&((((J (N 0x7d488284e8da7881d228024c2d858154d5d95d68e27046d075c2ca5d58e174374f15b2c9751) ai1 rb U U)&&(J (N 0xd45606c224e85a3c80524de6401cc7d834665305f1565e27442d08dc44a6d50e1757163) vd xe ag af))&&(J (N 0x5845e24d051655c48a50216004e0da0084812df1cd0132591875c38e12cf1558db78945e18c2d8763) af3 vd ao ag))&&(J (N zv) 23997187456 af3 ao ao)))&&((((J (N 0x5a048254e4da5c85d229e18024c1d82c655341f2413cd3d94475567224446d03dc74a3e17438c94632c5751) nx ld ao af)&&(J (N 0x28728920a71f6616a27636e061e6937156d67576546126cd68f65075170e60c101103084) 872418612 nx ao ao))&&(J (N 0x1a12952c321b1cf8928c08187cc2888a05945c259a4ce28789f71374159958d11711d111416) 56706993408 tq ao ak))&&(J (N 0x2ca4df5615e25a352049e4506416c3744705682600) 851971200 nx ao ao))))=true:=by decide +kernel
lemma c0:((((((((((J (N 0x4df5615a25e352049e) 13110450 nx ao ao)&&(J (N 0x20a4df5615225e35a049e39008469c) 9963942 nx ao ao))&&(J (N 0x20a20b4df5615225a35e049e5d65173903916416c368470574260075c69d) 374867328 nx ao ao))&&(J (N pc) lf ea al aj))&&((((J (N 0x38c08f50e21081168d51201519679761309e0e10202620e36df1432c47416867496081ca6cb64765c) dr lf ah al)&&(J (N L0) fk dr ah ah))&&(J (N 0x5d68e214445075c2ca) ur dr ah ah))&&(J (N 0x69440f71559b1032898a140c59271810028689e757716653) fj ur ah ah)))&&((((J (N tz) du gy ai ap)&&(J (N 0x20a6a251639081c08476365f61e6e1) du du ah ai))&&(J (N 0x34e1c865a0427d44e044d2c77591418d35df8d7792896855) me du ag ah))&&(J (N zx) me me ai ag)))&&((((J (N 0x843a269051681c20a6a068e0c13df6cd5538592476e16cf31e60c463751) lh me ah ai)&&(J (N L0) gy lh ah ah))&&(J (N 0x3144a000260e79a18861231e41359f10170d8992877164223d53e16cf457463751) ii so U U))&&(bk.all (fun a=>ah.contains a))))&&(((((((J (N 0x4053573a33dd30b0560a20dc00a7d485a788559487609) xu gy al ap)&&(J (N 0x5944e048258e55a5c88927de7c04cc8588c641335f40158d3d94471164220dc14a0d53e13c3749157463445) tp xo ax be))&&(J (N 0x810931190c701f14d38415641c3ca32245050215a5484a05ce5433db1a12cf1405d24582c645e74c5c5463) am2 tp ay ax))&&(J (N pc) af4 pw al aj))&&((((ah.all (fun a=>a==cm||ay.contains a))&&([cm,ce].all (fun r=>(cm::[ce]).contains r)))&&(ah.all (fun a=>a==ce||bk.contains a)))&&([ce].all (fun r=>(ce::[]).contains r))))&&((((J (N 0x64a6a26166d07447c879484e8c204b0170d119324d54c) fr en aq ah)&&(J (N 0x22020220e59229e88010c7184065d32df8c114d7594475562628440d06dc3ca0e13c324f4632c5) 61069069880 gr aF ax))&&(J (N 0x8540e054224e3da6c879201e18c1987d305f1cd1d989612229029c0d50e16cf25b8d71632d12dd) ag2 dr ak ah))&&(J (N 0x8546e054224e0da3c879261e60018c7d365f6411cd8d67625c42d015c44a6d50e1757163) 47982840576 dr ak ah)))&&((((J (N 0x3d10c55578636dd24b3cd0c155385f6d9247) lj gy ak ap)&&(J (N 0x3d16c50d786355d24b3d05446d68620dc24a6826943cd0c155385f6d92476c36d5600612) sp gy ak ap))&&(J (N ty) ku kr U U))&&(J (N 0xa021a5d215e8c044c2d87465530df8413cd2596c712229c5d58e114344f75b2c9) s7 gh U U))))&&(((((((J (N 0x55b5dd0444dc6567e21ca35004265a4d47e01c834e4d9498) kl s7 U U)&&(J (N 0x20718b6816c36056427407043993db31d35a45841c38d31151349781f7a3) rc kl U U))&&(J (N 0x64c7c63581de4d204068e80870f88941b2a15951037518cb) gq rc U U))&&(J (N 0x10159389940771f28d0c255485a3c86e024e7983068dd44b) ke gq U U))&&((((J (N 0x81f69920751338d081) jm ke U U)&&(J (N 0x7944a000218e61a30885255e0c024c6d83c685355f0c124d6d93c75568620c43d06dc24a85524f8d72d1) vo so U U))&&(J (N 0x8417c27808058c48835594da49851d5dc59b8938547927d78168d581f8e08a386224724824b24a3cd3ce3d13d0) rf eo aq aj))&&(J (N zw) gf gq U U)))&&((((J (N 0x7595d32cd15f8c14476da55424e0e08423c86dd5573d18630c524b29012218c01e) jj gf U U)&&(aF.all (fun a=>aq.contains a)))&&(aF.all (fun a=>ak.contains a)))&&(J (N 0x5d41608c22ce75a4485d28de14044c7582c65530df84124d6d93c71222905d51618c32cf75b4491632d1) ds ey bh aF)))&&((((e4 ds 10 14 bh)&&(J (N 0x9951338d69f80120711a59440e72088228871d5974118a310528b0db0e111c12201801e) nv ug ax bk))&&(J (N yd) lg dr ah ah))&&(J (N 0x5094a15c34db58f8068c07d888c2c21da28e2c78df5d314115910d745711704) ai0 ir an ak))))&&(((((((J (N zq) ie od U U)&&(bg.all (fun a=>ah.contains a)))&&(bg.all (fun a=>an.contains a)))&&(J (N 0x1140e000e05a14859255e10058c4d85c67136df70d7478968620c45506dc8ca8d52611435cf75b2c98d72d1) sx af8 ax bg))&&((((J (N rm) oq eg ah ah)&&(J (N 0x8ca7968107dc8447487e061468e65a6c21977511dd24518779f49360d4995413123c03d56cf) oo ii U U))&&(J (N lu) kh gq U U))&&(J (N 0x7941a030248e01a6088d22de4405cc1587467d31df3411cd1d98562623c45500dc6ca7551618c32cf5db4494574637457512dd) ov ln af ah)))&&((((J (N wp) ix lh af ah)&&(J (N io) o6 ix af af))&&(J (N 0x49462078200e31a18831e60059371f88110d4192875d67628c415045c2ca5d516144374f8db2c9) jg lh af ah))&&(J (N 0x4897a119500361b30f5084c75cb58a) ir ir af ak)))&&((((J (N 0x60648c04464a1dc7e24d03560c56cb25d8635513d768850e) vh gw af af)&&(J (N 0x4891a179500361b30f78649e4c81e07d404265a34e7c74df5cb5e358a5a2) km zf af ak))&&(J (N 0x48c49e4cd4df50e52054f5615905a25d15e3) rl mb af af))&&(J (N 0x4845834c55405c15025624a15e359e4df5204d718a1891cb61c61b65d31030f351) tm nv aN ax))))=true:=by decide +kernel
lemma a6:((((((((((aN.all (fun a=>af.contains a))&&(J (N 0x4e054258e5da4881de24028c2d884188d8d93c445c15b) o0 jl ao af))&&(bs.all (fun a=>af.contains a)))&&(bs.all (fun a=>ao.contains a)))&&((((af.all (fun a=>a==4032||bs.contains a))&&([4032,cg].all (fun r=>(4032::[cg]).contains r)))&&(af.all (fun a=>a==cg||aN.contains a)))&&([cg].all (fun r=>(cg::[]).contains r))))&&((((J (N 0x7d478288e8da84805210c1580c658d5d954745c3ca2db) dj dj aj af)&&(J (N 0x10071859289e28640c) fm dj aj aj))&&(J (N 0x49462078230e01a18801e60059371f88140d1192875d67628c445015c2ca5d58e114344f75b2c9763745) vz dr af ah))&&(J (N 0x48c78649e4cd7c74df50e80852054f84956159088a5a25d18cb5e3) gk mb af af)))&&((((J (N 0x30e18861a0024947a03d124b6dd0c55578633d024a6dc0c4556862) jr gf U U)&&(J (N 0x4503515d64d719e2612202e21e329f1440451ca1cb75c65d) 104025 jr U U))&&(J (N 0x5844805024c35415c534f70a6066886496c774b7e1) jh 104025 U U))&&(J (N 0x860d815e04c11250a55c5e24d080b85d7d108120725981f20d51368968f388) ac0 ad1 aj af)))&&(((((((J (N 0x10071859289e28640c) al9 fo aj aj)&&(J (N 0x88028641871e10c5928c42ca45c7621505d64458dd4637c135935f8433db3e180239a3a0) rv ij ai af))&&(J (N 0x10110228728860c70d64e6cf6907516126937146d565675789f8a0) 402654744 zm aj aj))&&(J (N 0x10010110228628728840c40d40e59259359471871971a89e89f8a0) 3640 2665 aj aj))&&((((J (N 0x59442010270e89a28859271e10088c4182865533df0c16cd8592476e16cf463751) kg ie U U)&&(J (N 0x64c3461d87de0524c01cd64768e6880946cf6c90d571070a11675174b157) kf kg U U))&&(J (N 0x15b09512104900f69772364b6118167ca79004265a2147e01c818e1d348d192) xr lj aj ak))&&(ax.all (fun a=>aj.contains a))))&&((((ax.all (fun a=>ai.contains a))&&(e4 dn 11 14 ax))&&(J (N 0x81468e21a7d24de04064c1d834685355f0c16cd2593c789671029c8558d77512dd) md eh bf au))&&(J (N 0x4265a4d47e01c834e) ag6 lj ak ak)))&&((((J (N ko) vi fs ag ah)&&(J (N 0x10159389928771f40d0c255485a2486e03ce7988dd) oo vi ai ag))&&(J (N 0x24a8625563d00dc6c409a24b8635573d16dd0c505924685e5523cc0d86c0) 15032385550 oo ak ai))&&(J (N 0x8406c13c32445423c561f3211a24a032335b1dc4da35d40958840b39539744f) rh fo ak aj))))&&(((((((J (N 0x89e86235939a4183dc31b45d3473883c630a40944b3533943124163d545704d08e10c0d000f1510c00c4) 114716 an9 az au)&&(az.all (fun a=>ak.contains a)))&&(J (N 0x8147e088284e79a8c885235e4003cc3d84467d358154d8595c78960d00dc14a6cf7498d7751) 28360310810 kd bf az))&&(J (N 0xd111706309d00b3d00c43d636239c30a84e0423547e07da78854d0c13d33df5594876cf85560960c61261e) el gf aj ap))&&((((J (N 0x6416826006c574470371d6dc1d32141922572d629586386228b24a3d13d0) ke el ar aj)&&(J (N oy) 436209306 jh bf au))&&(J (N 0x405a25615e34de49f5207166d575765261369470a6c974b64660768834c) rx pw aj aj))&&(J (N 0x6416826007057446c37d38147928978d685528b411) ah6 rx ar aj)))&&((((bf.all (fun a=>ar.contains a))&&(J (N 0x5a229029c0c256024e8543da6c80c185f6cd5532593c756149e18c1985e32d12dd) we fe ai ai))&&(J (N 0x7101c87e04d464e35a0421cb7e34d735165d04564d60c6cf) 19629343872 fe ai ai))&&(bf.all (fun a=>ai.contains a))))&&((((J (N ev) dn dn bL bf)&&(J (N 0x446626e176361e71f6a04d61ca350) nv nv bn ax))&&(J (N L6) kc jl aj aj))&&(J (N yf) re eg ah ah))))&&(((((((J (N 0x940120531160d5157) li dr ah ah)&&(J (N 0x8844008822835817057d034c58e1cf4cd6517964d27d419561780a7868888897c768b8dc6588da8db8627de) ag5 kd bn ay))&&(bn.all (fun a=>aj.contains a)))&&(J (N 0x1806013027831844851c66473487c960a4cb7cc6cd3ce84f7905516d26938548157d685769875981a8db8dc85d81e8df8a1) yj et az au))&&((((J (N wm) fl dr af ah)&&(J (N 0x79848c0441ca7dc6624d03560c524b85d6e35513d781a50e) kk gw af af))&&(J (N 0x4891a179500361b30f78649e5085204c74df5cb5e358a5a2) jf ir af ak))&&(J (N 0xc0cf08e15011104d5d68e22ca75c) fl kg U U)))&&((((J (N 0x8847c37858c08418024d54971c918b65b61d34f311) ea fl U U)&&(bh.all (fun a=>af.contains a)))&&(bh.all (fun a=>aj.contains a)))&&(J (N 0x8848408027838c17c53cc44d2962522141952d31d76d8759) s8 jl aq aj)))&&((((bj.all (fun a=>af.contains a))&&(bj.all (fun a=>aq.contains a)))&&(J (N 0x940a038268e0524de34064c7d81c60d355f3c16cd8592476d63e28445500dc24a8556e16c36cf157163445751) gv jh aw au))&&(aw.all (fun a=>af.contains a)))))=true:=by decide +kernel
lemma b8:((((((((((af.all (fun a=>a==ce||aw.contains a))&&([63,cg,ce,ch].all (fun r=>(ce::[63,cg,ch]).contains r)))&&(af.all (fun a=>a==ch||bj.contains a)))&&([63,cg,ch].all (fun r=>(ch::[63,cg]).contains r)))&&((((af.all (fun a=>a==63||bh.contains a))&&([63,cg].all (fun r=>(63::[cg]).contains r)))&&(J (N 0x41445a3423083e030f2952db1c31891a134c1121580400461de3518978dd7c51cb06389c4c44ca4e20597c7) 63250108090 cr aj af))&&(J (N 0x35335f00431661c18a4a27903943a000379561b18932148f457463) jh ec ag ag)))&&((((J (N 0x940a068e0524de7c064c3581c60d355f8416cd3d92471161227101555e18c374f45b2c9157163) wh fa ag af)&&(J (N 0x34e1c805a6427d44e041128b11d7058975a30187920db855) zn du ag ah))&&(J (N 0x34735f40a4223883a03c93e130631e44b463) ia gi ag ag))&&(J (N 0x1d37c729688a21480800319561b7894a130f7927862d78cb) ku vi ag ag)))&&((((J (N 0x34e1c865a0427d44e08d7792896855) nj du ag ah)&&(J (N 0x1ca6627d63504dc04418862079430e49a00218b4a361731179d0054df6536e16d5) iq eg ag ai))&&(J (N 0x401c66584de7cc3520441ca65c3624d07d65e35d156154f52050e) 9175075 ix ag af))&&(J (N 0x34e1c865a0427d44e08d740c28671810089259e855) jg du ag ah)))&&(((((((J (N lw) vz jt U U)&&(J (N 0x8e08804d04715114b00c0060d03ca6dc24455686224f0c9) xf fj ah ah))&&(J (N 0x9468e01260c05364d1167100d56cf157751) mv dr ah ah))&&(J (N 0x3d024a6dc0c4556862) sp du ah ah))&&((((J (N 0x940120531160d5157) lj lh ah ah)&&(J (N 0x69462074270e65a6c86128c088c7d88466d385f2c128d1d92472568625c42506dc54a6d544324f7577512dd) am8 fr ar ah))&&(bc.all (fun a=>ag.contains a)))&&(bc.all (fun a=>ar.contains a))))&&((((ag.all (fun a=>a==ce||bc.contains a))&&(J (N 0x6144a000230e79a18879261e71359f10140d8992878967226d56e1757763) kz ff ai ag))&&(J (N 0x620d009615c00a0427e084e7d48da7884df54d5d948756145b30949e2d85e3) dc kz aj ai))&&(J (N 0xc56dd1d32141922572962d58633d1) oc el aj aj)))&&((((J (N 0x1440030052e21a126329e1df2202562951972d21d321418a2c918b75c61b61d45030f311) s2 ea aj aj)&&(J (N 0x461580de10c0920441ca2dc2621d021664b6e36516970c17c76d985f24d8133e13958083a0) rv gw aj af))&&(J (N rr) 36507224226 ed aj aj))&&(J (N 0x1435a25e156349e4df5202962d52571921d32142c975b44f) aj1 ed aj aj))))&&(((((((J (N 0x401c634c4d26587de) 2730 2665 aj aj)&&(J (N 0x7d38147928d7896855) 37077647394 rx aj aj))&&(J (N rr) ai3 eo aj aj))&&(J (N 0x1df22019e2e32a2261) aj2 ed aj aj))&&((((aj.all (fun a=>a==ck||az.contains a))&&([cf,ck,cc,ci].all (fun r=>(ck::[cf,cc,ci]).contains r)))&&(aj.all (fun a=>a==cf||bn.contains a)))&&([cf,cc,ci].all (fun r=>(cf::[cc,ci]).contains r))))&&((((aj.all (fun a=>a==cc||ax.contains a))&&([cc,ci].all (fun r=>(cc::[ci]).contains r)))&&(aj.all (fun a=>a==ci||bL.contains a)))&&([ci].all (fun r=>(ci::[]).contains r))))&&((((e4 dn 11 14 az)&&(az.all (fun a=>aj.contains a)))&&(e4 dn 11 14 bL))&&(J (N 0x4505d68e21442ca75c) kb dw ay ay))))&&(((((((J (N 0x6946d5612757716653) 47983017984 ur ah ah)&&(J (N rn) kv rc U U))&&(J (N 0x24a8623d65506dc0c42488605543ce6da0c224b8633d75516dd0c5353312) lq eh U U))&&(J (N 0x1df22019e2e32a2261) kw lq U U))&&((((J (N zy) ma kw U U)&&(J (N L6) ow ma U U))&&(J (N 0x4505d68e26006c36827447056412ca) md ow U U))&&(J (N 0x50e54f58c41271810028689e41159771d10528b8a35904cd) wc rc U U)))&&((((J (N 0xc42625508566dc3ca22050e2141df4cd1d33e125519e48c1922e35d12d7) ze gq U U)&&(J (N 0x5845004825434c15c538c20669881e) lz 104025 U U))&&(J (N 0x4941a078200e31a60859229e88010c41870659341f70128d8991075562628440d03dc6ca2e32c52d12dd) yz rb U U))&&(J (N 0x6477496cb68860670a14344f5d58e1) aa4 yz U U)))&&((((J (N 0x2401d829e2cc2128447dc8d08166c51cb65d7e36516970c12470d985f6cd0933c339538239a) s9 aa4 U U)&&(J (N 0x71f42029e5a112335a1d84db05d30848900b3533943124163950973ce0d10c2) s5 jo U U))&&(J (N oy) yp s5 U U))&&(J (N 0x38408050220368180538c58e28f70d8915121956137972066c784b6987dd81e) tn yp U U))))=true:=by decide +kernel
lemma b9:((((((((((J (N rn) yy tn U U)&&(J (N 0x58c28641871e89210088d28759941f71310150e51a52054f55b56171089c5a25d15dd5e3) wr tn U U))&&(J (N 0x5944e048254e59a5c88927de7c084c4d88c641335f8413cd5594471168623c40d085c14a8556cf749157463445751) eg gk U U))&&(J (N 0x5045a24d055649c5ca6824a064e6d461a7486414df3d33194476036e130f61501b14948061e8c67455e3757) sc s4 U U))&&((((J (N zx) gi gi ai ag)&&(J (N 0x4d43607c21ce65a0485523de84024c6d80c65d345f8c12cd7591475562623c40d06dc84a0e124324f1632c52d1) yn et ak af))&&(J (N 0x50e54f58c41271810028689e4d135765d0451cb7e3) nl yn ak ak))&&(U.all (fun a=>a==ck||ak.contains a))))&&(((([cf,ck,cc].all (fun r=>(ck::[cf,cc]).contains r))&&(U.all (fun a=>a==cf||ag.contains a)))&&([cf,cc].all (fun r=>(cf::[cc]).contains r)))&&(U.all (fun a=>a==cc||ai.contains a))))&&(((([cc].all (fun r=>(cc::[]).contains r))&&(J (N 0x4947a060230e01a1886415d68e274445015c2ca6c3) tv ew U U))&&(J (N 0x20681e51208069838c) wj tv U U))&&(J (N zr) tw wj U U)))&&(((((((J (N 0x38c20669881e51208040d28771989f593101) tu zl ah af)&&(J (N 0x2073813c344534230040469951381f) 738380544 kl U U))&&(J (N 0x20708169938d51381f) aa5 kl U U))&&(J (N 0x38c20681851e69208040d28789959f71310151a52085b56159c5a28dd5e3) pd ov ah af))&&((((J (N 0x75370d6df68160775a5d458e5605c24886dd8d789186354578b61b79528f2614831898962a228430a792180) vo uu ar ag)&&(J (N 0x806813822035048052066c73c854a84b50c70d40e54f59089159261379769871a7dd81e8a0) an4 zm ah aj))&&(bk.all (fun a=>ar.contains a)))&&(J (N 0x8008120620738c38d51251369869981e81f) 2860 2665 aj aj)))&&((((J (N 0x946a001261e0d36df5413cd8592475568620c43d06dc24a0d56e1157763) gv gh U U)&&(J (N 0x10008129e21f2611a21e02e371869959251340c38d) 469763868 gv U U))&&(J (N 0x8038c51220669881e) 116508 104025 U U))&&(J (N 0x810c50c46996dd6dc8137d47928578d689521f1e019e2632e22a120738d3d13d0) 12884902668 eo aj aj)))&&((((bq.all (fun a=>ah.contains a))&&(bq.all (fun a=>aj.contains a)))&&(J (N 0x5d68e214445075c2ca) kb dw ah ah))&&(J (N zu) jj dw ah ah))))&&(((((((J (N 0x8e09a04d05915115d00c01811011c0cf0db) xk af5 ah ah)&&(J (N 0x3823003415568623c40d06dc24a5d58e144314f75b2c9445) xg fs ah ah))&&(J (N 0x8042035056800813828622615636de21f3e05562d575251345424a7063c74086dc69931a38d) 2860 ed ah aj))&&(J (N ev) 65431392000 sj ah ah))&&((((J (N yd) jm dw ah ah)&&(J (N zo) ec gh U U))&&(J (N 0x59472010240e89a28861e5536df0c13cd859247763) lg ie U U))&&(J (N 0xc48625503d66dc24a50e4cd48c5d1) 15270936576 gq U U)))&&((((J (N 0x1448e25d075645c2ca50e69400179f48d6133191871438e174f4555db2c960c612) uf gp U U)&&(J (N 0x24a8625563d06dc0c424785f5533cd6d90c1) uq uf U U))&&(J (N 0x84e79489a8c27c831541b44334934c1922982c01c67de3511d759d1c54cb7e329628464a1c1) ib uq U U))&&(J (N yh) mx ib U U)))&&((((J (N 0x120530940d5116157) vj mx U U)&&(J (N 0x8038c51220669881e) xm vj U U))&&(J (N 0x22020221a19e1801985d32df8c144d1597475562628443d00dc6ca5d57612c344f8db149) 183040 eg ah ah))&&(J (N yd) ah5 fe ah ah))))&&(((((((ah.all (fun a=>a==63||bq.contains a))&&([63,4032,cm,ce].all (fun r=>(63::[4032,cm,ce]).contains r)))&&([4032,cm,ce].all (fun r=>(ce::[4032,cm]).contains r)))&&([4032,cm].all (fun r=>(cm::[4032]).contains r)))&&((((ah.all (fun a=>a==4032||bz.contains a))&&([4032].all (fun r=>(4032::[]).contains r)))&&(e4 dy 11 14 bq))&&(e4 dn 11 14 bn)))&&((((e4 jw 12 14 aj)&&(J (N 0x3a068e4d235e04064c7d81c659341f10170d8992873e16cf463751) eh eh aw au))&&(J (N 0x3a068e4d235e04064c7d81c65533df0c16cd8592475568620c43d06dc24a3e16cf463751) rg eh aw au))&&(J (N 0x6947206c264e75a60875259e5404cc5d87466d311f0c10cd1595477168448508dc8ca1553c345b4494452dd) os fe ar ah)))&&((((aw.all (fun a=>ar.contains a))&&(J (N 0xdf06009e1220211636d96da6d83c734838640a30944b3133d435241639545738d30e3cc0010c2) lm s2 bj az))&&(J (N 0x5d41608c274e45a2c85d28de14044c7582c65530df8416cd3d92471227105d51618c374f45b2c9163751) ac2 kd bj az))&&(J (N 0x60601264705368809444f7492db8e11555c370a116) ny mx U U))))=true:=by decide +kernel
lemma b3:((((((((((J (N io) pu ny U U)&&(J (N 0x34e1c865a0424d47e0) jz du ag ah))&&(J (N 0x7d38148d7855896792) pv ng ag ag))&&(J (N 0x34e1c805a6424d47e041128b11d7055978a30180db) ui du ag ah))&&((((J (N 0x7d334789640a8143888553c97923068d744b) gu gi ag ag)&&(J (N ko) os eg ag ah))&&(J (N wl) im mb ag af))&&(J (N 0x10024994da5185dd59c55b51349479f7a018718830d30e) ja od U U)))&&((((J (N 0x6816136c775f70d3843163ca4620140c816000349561b4895e130f1922de2d7) tp sc U U)&&(J (N ko) rd s4 U U))&&(J (N lv) 20401172499 s4 U U))&&(J (N 0x3cc44e3515525d44d70de02116012206309f0420452462c81cb6d875a65d) iw fr aj aq)))&&((((bn.all (fun a=>ag.contains a))&&(bp.all (fun a=>ag.contains a)))&&(bp.all (fun a=>al.contains a)))&&(ag.all (fun a=>a==cm||bp.contains a))))&&((((((([63,cm].all (fun r=>(cm::[63]).contains r))&&(ag.all (fun a=>a==63||bn.contains a)))&&([63].all (fun r=>(63::[]).contains r)))&&(J (N lr) cr ds ar ag))&&((((J (N 0x9416000210e05a0c811245e30040c3583c60d32df3c128d1d92474165e20dc54a1558e14435cf2db8c9763) cr ey aj ah)&&(J (N ab3) cr cr an ar))&&(J (N 0x5c42c38c07414424a21a161f3202957134146c73c835a) af6 iw ap aj))&&(J (N zp) cr cr ag af)))&&((((J (N 0x8809a8023cd0c72598415536df3d184b0dd6c55572630060187803d06ca85c2445560e2) am6 xv ak ag)&&(J (N 0x50e09480854f0d584948c0127864d105765d3457cb1e305035665c4c41ca7e27c7) s8 am6 ak ak))&&(J (N 0x4e35465a4c21c87e00cf0d500c0121511574d005665c3441ca7e2) xh uq U U))&&(J (N 0x407de4d849955b59c51a5dd4864c754958a5085cb4d234c) lc xh U U)))&&((((J (N uc) jk fl U U)&&(J (N 0x48c54f50e5905d14cd) ta jr U U))&&(J (N 0x5c159349950759f54d74471661c68a4a26d014275401a1485e00ce2c301519b14976114f8c07985c674c445) pl gr U U))&&(J (N 0xc15538592473df6cd00449679c18a3226101425d48da2c846074e3db3e131831e45d463) xi sc U U))))&&(((((((J (N 0x1894a161500379b30f1c64de6520407d834c1c87e04d404265a34e4df6535e37575a2716) va xi U U)&&(J (N 0xc00c46d86dc7d38148528d779689589e86224624a3cc3d0) ut va U U))&&(U.all (fun a=>a==ch||aq.contains a)))&&([63,cg,ce,ch,cn,cf,ck,ci].all (fun r=>(ch::[63,cg,ce,cn,cf,ck,ci]).contains r)))&&(((([63,cg,ce,cn,cf,ck,ci].all (fun r=>(ck::[63,cg,ce,cn,cf,ci]).contains r))&&(U.all (fun a=>a==cn||af.contains a)))&&([63,cg,ce,cn,cf,ci].all (fun r=>(cn::[63,cg,ce,cf,ci]).contains r)))&&([63,cg,ce,cf,ci].all (fun r=>(cf::[63,cg,ce,ci]).contains r))))&&((((U.all (fun a=>a==ci||ap.contains a))&&([63,cg,ce,ci].all (fun r=>(ci::[63,cg,ce]).contains r)))&&(U.all (fun a=>a==cg||an.contains a)))&&([63,cg,ce].all (fun r=>(cg::[63,ce]).contains r))))&&((((U.all (fun a=>a==63||aj.contains a))&&([63,ce].all (fun r=>(63::[ce]).contains r)))&&(U.all (fun a=>a==ce||ar.contains a)))&&(J (N lr) ds cr U U))))&&(((((((J (N 0x38c44f4505125d55d681e8e18e20801431446867496086ca70b64771b75c) mr dw bd ay)&&(J (N 0x27a030e49461a188) xn kd bd ay))&&(J (N 0x1435d575b2c98e144f) 54761041971 xn bd bd))&&(J (N 0x4408014335038c44f4d65125d51ca2062c97dc81879a8db89985d) 855846963 kd bd ay))&&((((J (N 0x30e18861a0024947a0) su gf U U)&&(bd.all (fun a=>af.contains a)))&&(J (N 0x3c48620d05566dc24a3820c185f3cd5536d92473c3300445) rf ii U U))&&(J (N 0x18902149578361b30f2c81605d48c275a44e05f122) iv fr af ak)))&&((((J (N 0x4d47e004234e65a1c8) iw iv af af)&&(J (N 0x4947a030200e61a1883415568623c40d06dc24a5d58e144314f75b2c9445) pn fs af ah))&&(J (N aa2) my lh af ah))&&([63,ce,ch].all (fun r=>(63::[ce,ch]).contains r))))&&(((([ce,ch].all (fun r=>(ce::[ch]).contains r))&&([ch].all (fun r=>(ch::[]).contains r)))&&(J (N 0x4947a000230e19a6081d929c5d58e114344f2db749) 62159818809 sj af ah))&&(J (N aa2) lm dr af ah))))=true:=by decide +kernel
lemma c7:((((((((((J (N 0x147a048230e19a6080531d911629c1558e15c344f2db749) ic uh af ah)&&(J (N 0x120530940d5116157) ll ic af af))&&(J (N 0x6063cd6c725985f5530c168870a74b) nm zl af af))&&(J (N 0x4947a000230e61a1885568620c43d06dc24a) jd eg af ah))&&(((([cm,ce,ch].all (fun r=>(ch::[cm,ce]).contains r))&&([cm,ce].all (fun r=>(ce::[cm]).contains r)))&&(af.all (fun a=>a==cm||bd.contains a)))&&([cm].all (fun r=>(cm::[]).contains r))))&&((((J (N wp) ka dr af ah)&&(J (N io) jt ka af af))&&(J (N 0xc424a6dc8623d05560c12476d985f3cd553) mr gl af af))&&(J (N lv) s3 fs af ah)))&&((((J (N 0x4502ca75c8e25d6144) 44023582720 s3 af af)&&([63,cm,ce,ch].all (fun r=>(cm::[63,ce,ch]).contains r)))&&([ce,ch].all (fun r=>(ch::[ce]).contains r)))&&(e4 ek 11 14 bj)))&&(((((((J (N 0x9f16011e0620e10235195da5984dc55b49d14700804608a0c910b0131140921560d505738d44e40c450) tm ug bl bk)&&(J (N 0x940201420ce05a1080128c084c7d88860537416cd7071568e25c455075c14a0d54434492c5) pl gr bl ax))&&(J (N 0x5d416044274e8da2c85d245e7408cc1582c65530df3c16cd8592475d67628c415045c2ca3e16c3) lc gp bl bg))&&(J (N 0x68268e60060c64164d5d68e274415045c2ca6c36cf445751) ut xo bl be))&&((((J (N 0x81438268e85255e3c06cc0d82467d334164d8d65e244475015c2ca6c36cf745751) el gh U U)&&(J (N 0x58a5e25164904dc54454816009400e05a0c24cb76305761165d6c50c74df55318d0d92412460de6d20cc5588406c95610cf) rx du an ai))&&(bl.all (fun a=>an.contains a)))&&(J (N 0x59456058248e5da4c81120de58058c1580467136df5c114d7597474163e245c14a1552614435cf2db749763) ey cr bt bl)))&&((((e4 ey 10 14 bt)&&(e4 ey 10 14 aF))&&(J (N 0x68720908b38880650a7410834428c05c469b35a7d84dc38f84c550515892821) cr ds (B 2015) bh))&&(e4 cr 10 14 (B 2015))))&&((((e4 dy 11 14 (B 3807))&&((B 3807).all (fun a=>ah.contains a)))&&(J (N vr) la eb bv aw))&&(J (N 0x88a8628167907dc8c47883e039430e35a4428cb0e345701105d7c76df35360d3c655e312849) dt eb br aw))))&&(((((((J (N zo) gh ec bc bc)&&(J (N 0x51f4e055e5a24a15e36996d83873483c640a30944b0810c0) jh jm bc bk))&&(J (N 0x60c68d20739981f5130816cf710751) ke dw bc ay))&&(J (N 0x4d47e004234e65a1c8) iz xe af af))&&((((J (N yg) pm lh af ah)&&(J (N 0x2841832c52401c12025a24a15e355e4df52061b30f) ms fl U U))&&(J (N 0x54355b58511d7178a328b41170459c50251a48101961379f18730d600498) ae7 ag5 aN bn))&&(J (N zp) dt dt ag af)))&&((((J (N mf) la dt ak af)&&(J (N 0x1c96614d50437db34f61e6a0763722) la la ag ak))&&(J (N rn) mb mb ag af))&&(J (N ub) dx kq bp bo)))&&((((J (N nn) kq dx ap af)&&(J (N 0x1160941cb7e305735165d4c50120d5) ex kq ag ap))&&(J (N rm) dx dx ag af))&&(J (N 0x7d389681400379561b1894a130f8d7) gh ec ag ag))))&&(((((((J (N 0x27a030e49461a188) mw vd ag ag)&&(J (N 0x34c1c64d87de65204051a55b4502ca5dc8e2756144) 28998108864 iz ag af))&&(J (N 0x4d97d305f51a8140a055d8573d10e36c524b85b0d559c89612249879201e) tc ng ag ag))&&(J (N 0x7416026407056846c38d979a7d889d81c85b8138d48927977d685545f32035e4233a23e12c71882c628b) xj s5 U U))&&((((J (N 0x6d925354d0df8413c775a2d45ce1608c24486dd3d72518630c554b25524f29629012219218c01e) ae6 xj U U)&&(J (N 0x4cc1cf04e6507d159229511471689765329e2610e06e22631df70018370260428564160620970868a60b6476d875c) 28991141568 ae6 U U))&&(J (N 0x7cc34f04e6504d11cd8926551147167172937e102062262319f1801c31c26c46452411c868a6cb69b65a75c) 7190208 ae6 U U))&&(ag.all (fun a=>a==4032||bx.contains a))))&&(((([4032,cm,cg,ce,ch].all (fun r=>(4032::[cm,cg,ce,ch]).contains r))&&([cm,cg,ce,ch].all (fun r=>(cm::[cg,ce,ch]).contains r)))&&([cg,ce,ch].all (fun r=>(ce::[cg,ch]).contains r)))&&(ag.all (fun a=>a==cg||br.contains a))))&&(((([cg,ch].all (fun r=>(cg::[ch]).contains r))&&(ag.all (fun a=>a==ch||bv.contains a)))&&(e4 dz 12 14 bv))&&(bv.all (fun a=>ag.contains a)))))=true:=by decide +kernel
lemma d4:((((((((((J (N 0x40c214379088c84e8cf7cd8114965545d518a2482c961c6da75b8e08e1) ln et aq al)&&(J (N 0x7c784980a78b8888c63533d53963174144526416c3684605702740) 16357847040 pb aq ao))&&(J (N zu) 47256174636 dr ah ah))&&(J (N 0x8948c284e79a7c87127406cc6462932c124d5c4550443) mi mi aq ah))&&((((J (N yg) 44034330624 dr af ah)&&(J (N 0x4947a000230e61a1885d58e114344f75b2c9) uj fs af ah))&&(J (N vr) 28998217755 wz aq af))&&(e4 ek 11 14 bd)))&&((((e4 et 9 14 au)&&(J (N 0x24a8625563d06dc0c42488605543ce6da0c2) gz et (B 3579) au))&&(e4 gz 9 14 (B 3579)))&&(e4 ds 10 14 bu)))&&((((e4 dy 11 14 ay)&&(e4 dx 10 14 bp))&&(J (N 0xc40c23d03ce55655424a2486dc6da862860) gz et al al))&&(J (N 0x38c51281e080206698) re jd al al)))&&(((((((J (N 0x8088497868cb88a7c7) ou rc U U)&&(J (N 0x10328940f59571b8a1) ac6 ad7 al al))&&(J (N 0x5605c248e4da5883de4403584066df7417072622c48c3) dx dx al af))&&(J (N tz) gq gf ai ap))&&((((J (N 0xc42623d08566dc54a2202141df1d356125519e1922e32d7) kv gq ak ai)&&(J (N 0x8545600c224e6da3c879218c7d31cd8962908d72d1) lz dw ak ah))&&(J (N ua) zg mb ak af))&&(J (N 0x20129325919f2cd50455c4a25d00da02014e62174f8cc) yq gi ao ag)))&&((((J (N 0x3c754a84b0c86c635f3e14e236306065e41341711471244d14e74c141680759) jv yq ak ao)&&(J (N 0x24c3c66d885e5520c028d40771989f5931013ce2486da8605540c224f2d1) tu zl ak af))&&(J (N ua) 58240 zl ak af))&&(J (N 0x1462078218e49a3080d26de84024c5583c611371f88128d5994071567628c42d05dc44a7551615c32cf8db4498d7745) jb gb ak af)))&&((((J (N 0x4e34865a1c24d47e01cd04715114b00c0060d03ca6dc24455686224f0c9) jk fj ag ah)&&(J (N 0x7d38146dd8573d15630c524b896792) rh ng ag ag))&&(J (N wl) ai2 zl ag af))&&(J (N 0x64c3461d87de4d20406cd3c725985f5530c168e68871070a75174b) nm zl ag af))))&&(((((((J (N 0x4c1c63587de6524c04cd05908e09a0940cf0db0d51502ca45c8e27565c45d115d) ae5 ic ag af)&&(J (N 0x5d97532cd15f8c144759a71428e12088240871d5974118a310528b71b59540f8a110328949c61619002278430a) ji gb ap ag))&&(J (N ro) jb ji ai ap))&&(J (N 0x5a22900c256024e8546da3c80c185f3cd5536d924756124f49e18c5e32d1) jv fe ai ai))&&((((J (N 0x38c20669881e51208038d20769981f513081) dr kg U U)&&(J (N 0x3443a23163dc44a7c279485a8c80130d91470037a130f49549b5c9612746757) fs ii U U))&&(J (N 0x7d37c70c48566dc54a2623d00c22546da8485603ce7927868d78cb) tb gi ag ag))&&(J (N 0x7d37cd81480e6dd8575513e30c524b3d584f89689079278c) ed ng ag ag)))&&((((J (N 0x6826006417046c3745) xw xx ag ag)&&(J (N 0x144a060218e79a3080524de6401cc7d83460d355f6c124d8593c71565e27442d08dc44a757163) vl ld ag af))&&(J (N 0x18718800100249955b5dd4da51859c50d54f5d148e4cc59079f7a0) al2 kl U U))&&(J (N 0x30e49401a6021887a00db41159711d70528b8a3059) lc gp aN bg)))&&((((J (N 0x38c20609881e5126800590db4502ca15c8e25d6744) jb eu ah af)&&(J (N 0x1d92932cd21f24118719a71474e1a06c260829d59759172354548b49b41558f2a158330961c8966101a228478a318792180) lz el ao ag))&&(J (N 0x34738940a44b3c83064df5215a25e356049e08369b) dw lz al ao))&&(J (N 0x4945605c248e4da5883123de4403584064530df1415cd1591074162622c42dc3d58c38db745) 32212379520 lk al af))))&&(((((((J (N 0x5845004825434c15c571068c60e6cf64d75120681e) ve vj U U)&&(J (N 0x81f6992070930540121160d515704d08e00c1100cf151081) sy ve U U))&&(J (N 0x19e1df2612a22202e3) ao5 gv U U))&&(J (N 0x110249959a4d85dd51c55b7938947d28d781685579f8a018728830d40e) pi od U U))&&((((J (N tx) ag7 pi U U)&&(J (N 0x6446a27106166dc74a7c268e79485a8c864d0130d91476cf31544960c5c6751) ag1 ii U U))&&(J (N 0x59442010288e29a7085523de0c084c2586c659389f10140d7192875568620c43d06dc24a3e125b4632dd) 27263078400 rb U U))&&(J (N 0x940e010204e01a1480126de70064c74611355f58110d7195c70d68628445506dc8ca1552618c35cf75b2c98d72d1) ya oi U U)))&&((((J (N 0x2408413c25446c578730848a60b78c7cd7ce84f4d06517928137d48557d669779889981a85b7dc7dd8df8a0) tr 715 U U)&&(J (N 0x48048c5845905c55d150120769981f08d39354354f38250e) px ag3 U U))&&(J (N 0x29f72041e5a25a11231d91da3584dc29b05d2472883c654a5890cb5535943920973cd3ce3d00110c10c20c4) gg px U U))&&(J (N 0x34738940a3cb44830635f4614223a33e031e3533d541645739431238f39108308569b69d) eg yq al ao)))&&((((J (N 0x3443e231039631c44a4c256048e49a5c87c185f78d5533d98c784300f79b14960c7468c5751) 21480161280 me al ai)&&(J (N 0x6df5603de2620e34da3581dc05d58840610b392097011) 28353603200 jo U U))&&(J (N 0x4845225d055c4ca7828ce85a7c81812cd25960374f14c) jb jb an ai))&&(J (N 0x79488284e8da7c801289e1000cc15804605328124d2d91165505dc1558e15c36cf75b2c9751) gg sj aq ah))))=true:=by decide +kernel
lemma c5:((((((((((J (N 0x6406016c36847427057de8228e04d849955b51c5da59d1c620a2c84d234c39044e) py jl ar aj)&&(J (N 0x81f39935a31841c3db45d2073533943124163d545738d081) dw ke U U))&&(J (N yh) ol dw U U))&&(J (N 0x24c2981de2122c054d2075994df5135c184e89a5208c241b5614435a27445e3) lk tn U U))&&((((J (N 0x68c70665e6d274050d5876d94df5535c14085203d44428895618c35a22c45e3) 22900987200 tn U U)&&(J (N 0x81f69920751338d081) 31625054016 jo U U))&&(J (N 0x84c7c679881e8928c03cd3c785939f41344124e3c825a3e02942c26cf84971574371070a89c5c475174b8dd) s3 so U U))&&(J (N 0x2622d621019c1c43e045431a34224b8638573d179d7c524755f8533cd4998416de6d26c00e1) 54080 ii U U)))&&((((J (N rm) af9 ag0 U U)&&([4032,cm,cg,ce,ch,cf,da,ck,cc].all (fun r=>(ce::[4032,cm,cg,ch,cf,da,ck,cc]).contains r)))&&([4032,cm,cg,ch,cf,da,ck,cc].all (fun r=>(ch::[4032,cm,cg,cf,da,ck,cc]).contains r)))&&(U.all (fun a=>a==4032||ao.contains a))))&&(((([4032,cm,cg,cf,da,ck,cc].all (fun r=>(4032::[cm,cg,cf,da,ck,cc]).contains r))&&([cm,cg,cf,da,ck,cc].all (fun r=>(cg::[cm,cf,da,ck,cc]).contains r)))&&(U.all (fun a=>a==cm||al.contains a)))&&([cm,cf,da,ck,cc].all (fun r=>(cm::[cf,da,ck,cc]).contains r))))&&(((((((U.all (fun a=>a==da||ah.contains a))&&([cf,da,ck,cc].all (fun r=>(da::[cf,ck,cc]).contains r)))&&([cf,ck,cc].all (fun r=>(cf::[ck,cc]).contains r)))&&([ck,cc].all (fun r=>(cc::[ck]).contains r)))&&(((([ck].all (fun r=>(ck::[]).contains r))&&(J (N 0x6446a27107566dc60a7c268e8d485a7881c179f60d2d32591876036cf4553091801522c5751) si dd U U))&&(J (N 0x5044a25504dc5ca2021a024e5d41da2c81c161f6cd7472433214491808c62c5) 29451202587 ab6 al ak))&&(J (N 0x18a32279649061c0042c84608d45ce75a1425e345718749f31378d6190013e13d5) aa8 du af ai)))&&((((J (N 0x79808420a81c6a23905168dd08120769981f38d51308320981b6a138f515) aa9 ix af af)&&(J (N 0x18a32249679061c0042c84605d48ce75a14218779f49330d61900131e3e1) lf fj U U))&&(J (N 0x5d915344d75f8c12c749a01430e62078218859d11741172388528b89b71540f12158328901c7963104a260418a018792) 13045809 yr U U))&&(J (N 0x88c84f80e7907d18cd1120d50940160571532861cb71865d) 20406075411 13045809 U U)))&&((((J (N 0x7416026407056846c38d979a7d889d81c85b8138d48927977d685545f32035e4233a23e134738830644b40a3c944d30e44c411) pp nc U U)&&(J (N 0x11989340d71f58128701a79430e62048218859d71741112388528b49b61530f02178318989c11612279801201e) wh pp U U))&&(J (N 0x40800c204361068c6ce64f70d7516966d26547156137576ca64670860968774b79c81885a7db8998dd) lp wh U U))&&(J (N mg) tj gf U U))))&&(((((((J (N 0x8169951381f20738d) iv iw aj aj)&&(bd.all (fun a=>al.contains a)))&&(J (N vs) dk dk al af))&&(J (N 0x7d48c284e89a78835285e4403cc4183c65c154d5995477446d06ca2c324f2d1) pe vu bw au))&&((((J (N 0x7d488284e8da78835285e4003cc4583c658154d5d95470d015c0ca24f2db2d1) pe vu az au)&&(J (N 0x3cc84f24e5500d16cd55289529411771385e1a002361f0c02c27412466876d8) pe vu bi au))&&(J (N 0x2c05c18c21437444454877882c960a30b54d84e44f6d07925138148d569685769989a75b81f) 45812809770 kd aF ay))&&(J (N 0x1c87e04d404265a34e) ab8 fr ak ak)))&&((((J (N ye) pe aa6 ak ak)&&(J (N 0x84c5466d83de2520c07cd4c73ce2486da8605540c284f54989058a8d15cb) tb mb ak af))&&(J (N 0x8490d56c37c61de0526404d834c1c87e06544c205a34e7c78cb15774588a116704) ed ir ak ak))&&(J (N 0x1445d675c2ca8e24501435d575b2c98e144f1405d27582c68de44c) af2 vl ag ag)))&&((((J (N 0x1517630903845166a281c20a0cd3c15536df85924700c61e) 954204216 af2 ak ag)&&(J (N 0x28689e59210071840c2888a059410271a40e28b8a359710571d411) an6 tq ak ak))&&(ak.all (fun a=>a==ch||aF.contains a)))&&([63,cg,ce,ch].all (fun r=>(ch::[63,cg,ce]).contains r)))))&&(((((((ak.all (fun a=>a==cg||bi.contains a))&&(ak.all (fun a=>a==63||az.contains a)))&&(ak.all (fun a=>a==ce||bw.contains a)))&&(J (N 0x20e2481da2c22941a01cd6c774171361f2d10cb11702318c84689229054a24f) ff dc al ak))&&((((J (N 0x4408035038c6566926146d57137571ca2067dc81879a85b8998dd7e281e) 58888252854 am3 al al)&&(J (N 0x1805909a0db4502ca15c8e25d6744) pk dd U U))&&(J (N 0x5845434c54805c15027e31cb65d351) fm fm an aj))&&(J (N lw) dj dj an aj)))&&((((J (N 0x4944a04c258e5da5480124de04010c1580c61535df64170d7596c711612270445c3ca0d50e16c32db157763) kq ex al ai)&&(J (N 0x7948c288e7da8485c058c4d854674170d6c74443ca2c3) ex ex al ai))&&(J (N 0x5ce45475a1422c88e054f48c5904cd) ks rc U U))&&(J (N 0x48c54f50e5905d14cd19e2612202a22e31df) pa jr U U)))&&((((J (N 0x4cc54651859e5c064d6c769971f51374168e3c84204426cf2a12c37108c4751) tk ov an af)&&(J (N 0x5845434c54805c15027226e166361e75f6a070a6c974b60664768865d351) 51118083 pw an aj))&&([63,cg,cn].all (fun r=>(63::[cg,cn]).contains r)))&&([cg,cn].all (fun r=>(cn::[cg]).contains r)))))=true:=by decide +kernel
lemma d0:((((((((((J (N ye) fm dj U U)&&(J (N 0x1df1e035e0626614e325925a3d80dc55d2c74c844614a5495cb5d439209644d44e010141142) yo jo U U))&&(J (N lw) aa7 yo U U))&&(J (N 0x5c44805025435814c545044d7566126946d57136572ca2c78e28df) aa3 yp U U))&&((((J (N nn) xy s5 U U)&&(J (N 0x443506566126946d57137571ca7e2) ab1 yp U U))&&(J (N ye) fm dj ai af))&&(J (N 0x61370d69f7416c779488e8c28480171110cb19528f316) ex ex ar ag)))&&((((J (N 0x940121538df5c144d7592c71160d5) ff ff ap ag)&&(J (N yf) rg eh U U))&&(J (N mf) oj s5 U U))&&(J (N 0x30030178348460218541e49f8a15a27202a335831949b4dc31a1dd3c640758954a48858b39235335551631439744c3cd390) mw xq U U)))&&((((J (N 0x84c0ce5502516cd8921142977130201a361f205681747) ic mw U U)&&(J (N 0x58c70641829e89210050d68739921f81308188e40859a72029410270f88929b5a14151035d174b5dd5e3) ab0 tn U U))&&(J (N 0x59472010288e29a4085526de0c084c2583c659329f10170d41988742229029c2616cf7637512dd) ag4 rb U U))&&(J (N 0x48932119578361b00f01e3004c83601d47c265a04e05f3415cb46344558a422404) ao4 ai1 U U)))&&((((((([cn].all (fun r=>(cn::[]).contains r))&&(J (N 0x946a021a01261e1980d36df5413cd2598475562620c43d085c6ca1557615c344f2db8c97632dd) pf jn U U))&&(J (N 0x58c28f88e11011170d1957940160176132210a20a369f2c31447412ca6c775c) ni tv U U))&&(J (N lw) vx pf U U))&&((((J (N 0x8d981378d8818475da48e5825486117056cb61b49530f7a140330901000a18c) mm pp U U)&&(J (N 0x4df52055e5a24a15e36d82463cc0c0) sk mm U U))&&(J (N ro) xt pp U U))&&(J (N 0x5815135d948751f54d09615c00a0a20d08148da78884e1438d575b6095e174f7922d82cc45d) ky xt U U)))&&((((J (N 0xa038259211e40088c71828605f3414224040e13c3163445) jq so U U)&&(J (N 0x4143da30234846071560364976111204615e8977cb4ca) sl xi U U))&&(J (N 0x5a21c84e07d434e65a0425e349e561) nj du ai ai))&&(J (N 0x1c87e04d434e65a042) jz du ai ai)))&&((((J (N 0x10028689871e40c5920441ca7dc6623504d68dd7d985b81a) yl ix ai af)&&([63,cf,ck,cc].all (fun r=>(ck::[63,cf,cc]).contains r)))&&([63,cf,cc].all (fun r=>(cf::[63,cc]).contains r)))&&([63,cc].all (fun r=>(cc::[63]).contains r)))))&&(((((((J (N 0x8d97d384d81f8817875da81454e5824888d76d170560b85540330989600a792) kz dc U U)&&(J (N 0x1ca6627d63504dc04418862079430e49a0027637574df65349e6126e16d5) ff kz U U))&&(J (N zz) wd ni U U))&&(J (N 0x58c54f48e5105d14cd51259429e2611a02222e31df10010220628871871a) ud jr U U))&&((((J (N 0x4805814c25435045c528728848c50d58e54f4d05d171971a89f8a0) ap7 715 U U)&&(J (N tx) 1625 kr U U))&&(J (N 0x7941a000248e31a60889229e10058c41870671341f10128d8995878562620c45503dc6ca8d72e32d12dd) an7 rb U U))&&(J (N 0x6c764974b68860670a5414c35c55024805844cd54f5d150e48c59055385f) ao0 yz U U)))&&((((J (N 0x28610071840c59289e) rt ma U U)&&(J (N 0x30e18849a00279462040d28759910189371f5dd8d779879289c89655b855) ru xj U U))&&(J (N 0x43223e146341e35f3a049618a61c) wg s5 U U))&&(J (N 0xa020e5520de84024c6d83c65d315f8c12cd7594475568620c43d06dc24a0e124f) o0 et ak af)))&&(((([63,4032,cm,cg,ce,cn,cf,ck,cc,ci].all (fun r=>(ck::[63,4032,cm,cg,ce,cn,cf,cc,ci]).contains r))&&([63,4032,cm,cg,ce,cn,cf,cc,ci].all (fun r=>(cn::[63,4032,cm,cg,ce,cf,cc,ci]).contains r)))&&([63,4032,cm,cg,ce,cf,cc,ci].all (fun r=>(cf::[63,4032,cm,cg,ce,cc,ci]).contains r)))&&([63,4032,cm,cg,ce,cc,ci].all (fun r=>(ci::[63,4032,cm,cg,ce,cc]).contains r)))))&&((((((([63,4032,cm,cg,ce,cc].all (fun r=>(cc::[63,4032,cm,cg,ce]).contains r))&&([63,4032,cm,cg,ce].all (fun r=>(4032::[63,cm,cg,ce]).contains r)))&&([63,cm,cg,ce].all (fun r=>(ce::[63,cm,cg]).contains r)))&&([63,cm,cg].all (fun r=>(cm::[63,cg]).contains r)))&&(((([63,cg].all (fun r=>(cg::[63]).contains r))&&(J (N 0x31441a3424483e079589b7c38c95984c05c629d1c5644) kb kb al ah))&&(J (N 0x1140e000204e01a14859255e5804cc1185c64133df4014194478968625443d00dc8ca8d52615c344f15b2c91632dd) 32212379550 gg al ag))&&(J (N 0x11416004e01a0c871275e64c6c641345f3c75e254a2e1) jy jy al ag)))&&((((J (N 0xa020e21a5520de84024c3d86c65d315f8c12cd45974712229029c5d58e114374f2db4492d12dd) 453095451 ac1 ak af)&&(J (N 0x3093a145540335b78681e8d28807d838c8082d42821da88729f15310111940d28b8a375770511d41188a116) ab9 an5 al ak))&&(J (N 0x1d31df2142206dd2573d15630c584b8552612962a219219e) zm ng ag ag))&&(J (N 0x1d31cd1df21420e2206dd2575513e30c584b85524f2962902a219218c19e) aj2 ng ag ag)))&&((((J (N 0x22021a19e1981df1d92a229c26125b2e32dd) 3728270 xx ag ag)&&(J (N 0x5944a05825ce4da5488928808cc7d88464138df5c144d4593c71161505dc0ca0d52cf2db751) 15978300 7989150 al ag))&&(J (N 0x39446030234e41a3c831215e04c1180c641375f10164d7196c77165e254a4558e114374f5db8c97572e3751) 38664290304 lh al ah))&&(J (N 0x3473c940a44b3883063533d5416457394312) 53687296050 nx al ao))))=true:=by decide +kernel
lemma c8:((((((((((J (N 0x3143e038234e45a4080120de34004c15810635355f5d95871566e24445d075c74a4552615c314f2db749763) ji gb aj af)&&(J (N 0x59154552349d4cb3c43a231c34a84279a7c824119901b) ji ji an ap))&&(J (N 0x59472010288e41a28861e60c5536df0c184d3d92474227103e16cf763751) ie dr ai ah))&&(J (N 0x5ca5224d055c4848c87ce85a78244b7e34d73513dd3053472591813c685e55224c6d86c00db) vf ie an ai))&&((((J (N 0x18a32201661079c4842c846015474e8da5c276375118761f49378d3190010123e10d56cf) fa xt U U)&&(J (N mg) 835129393 pp U U))&&(J (N 0x4143a04423ce35a3088923de8c084c7d83c671335f7416cd6c74225c455054a2c324f4632d1) ab5 ad4 an ai))&&(J (N 0x840621500960dc00a5024e05ce55a4885c135f44d1533d93071434618cf5d545b7895c08de74c1524584467632d1) xz ah4 U U)))&&((((J (N 0x10028671889e40c592) pb ov ai af)&&(J (N 0x2c42831851c02412025e25a14a34de55f5204564153173523d339418a2c91cb1c635c31b3dd41845939a3d034f35134c) jv ed ao aj))&&(J (N zt) jv jv an ao))&&(J (N 0x4c155359950749f5cd50425629c20a1a22d048285419a8087a08ce54385b48902114f48079874c5c52dd8cb) 25776096768 me an ag)))&&((((J (N 0x8478c97ca88b8087868df8a10d31550561170940123cd44f4501411036d975b75c) gf lz aq ao)&&(J (N 0x8878497ca8cb8087861130d505615709401240d719) 15032442894 lz aq ao))&&(J (N vt) kc ov aq af))&&(J (N 0x7948c284e89a7c80128de1400cc11804611389f7416cd7197071568e25c455015c5ca7558e12c324f5db1492d7445) 49404370944 uh aq ah)))&&(((((((J (N 0x8878497ca8cb8087861130d505615709401204d0cf11015108e00c101719) ed jv aq ao)&&(J (N 0x8181f69920751338d) mv kf U U))&&(J (N 0x3533946dd3d75518630c524b416312) s6 gf U U))&&(J (N 0x39436040230e3da4483124de5805585c63538818598c74160dc14a3d5749457) sw nc U U))&&(((([da].all (fun r=>(da::[]).contains r))&&(J (N 0x5d456058248e5da4c84523de4004583461530df10140d5991078d68628443d055c0ca2d526115b7571632c5) nr mu U U))&&(J (N ev) um gg U U))&&(J (N 0x11442058270e89a28801231e60c0d33df5416cd8592477227106e16cf157463751) li ie U U)))&&(((([cm,cg].all (fun r=>(cm::[cg]).contains r))&&(J (N 0x50e54f48c4d135765d0451cb7e33504d665c0441ca7e24cd) wi yn ak ak))&&(J (N 0x6c32c68de5d274015844c682641704) wk wi ak ak))&&(J (N 0x2ca8e25d645014475c) 47256357632 ib U U)))&&((((J (N 0x2ca8e25d604d0cf15011108e00c75c) ae1 ib U U)&&(J (N rr) oc el U U))&&(J (N 0x1df2206dd5573d12630c584b2a219e) 58254 gf U U))&&([63,4032,cm,cg,ch,cf,da,ck,cc,ci].all (fun r=>(ck::[63,4032,cm,cg,ch,cf,da,cc,ci]).contains r)))))&&((((((([63,4032,cm,cg,ch,cf,da,cc,ci].all (fun r=>(da::[63,4032,cm,cg,ch,cf,cc,ci]).contains r))&&([63,4032,cm,cg,ch,cf,cc,ci].all (fun r=>(cf::[63,4032,cm,cg,ch,cc,ci]).contains r)))&&([63,4032,cm,cg,ch,cc,ci].all (fun r=>(ci::[63,4032,cm,cg,ch,cc]).contains r)))&&([63,4032,cm,cg,ch,cc].all (fun r=>(cc::[63,4032,cm,cg,ch]).contains r)))&&(((([63,4032,cm,cg,ch].all (fun r=>(4032::[63,cm,cg,ch]).contains r))&&([63,cm,cg,ch].all (fun r=>(ch::[63,cm,cg]).contains r)))&&([63,cm,cg].all (fun r=>(cg::[63,cm]).contains r)))&&([63,cm].all (fun r=>(63::[cm]).contains r))))&&((((J (N ev) ab4 db U U)&&(J (N lv) ab7 db U U))&&(J (N 0x7408c61582de5cc4526c484a0dc2625503d66417c74cd68280850e) ow eh bi au))&&(J (N 0x1df22019e2622a12e36dc3533943123d64154570c4) kw eh bi au)))&&((((J (N 0x8626dc24a3533943123d64154570c4) lq eh bi au)&&(J (N 0x5470cb3c86c684a5c14427408c449931a79c4cd54f5d14ce48c7d051381681f) tk o0 ak ao))&&(bi.all (fun a=>ak.contains a)))&&(J (N 0x4814c25005c558454351949a4d85dd59c55b79f7a018718830d30e) jf ed an aj))))&&(((((((J (N 0x4c04815025435845c51c664c60d68e6cf7107517de) ir zm an aj)&&(J (N 0x24c3c65586de8520c03cd24785955f6d30c120e51a52024f2d044a5dc7628d61448dd5e3) iz mw U U))&&(J (N 0x79f49951a4d859c55b5dd18730d001) sq iz U U))&&(J (N vt) xl sq U U))&&((((J (N 0x5845c35454c04815028e17de2962d52571d21932142c91c675b65844f34c) aj4 eo an aj)&&(aN.all (fun a=>an.contains a)))&&(J (N 0x5c05864d855e48c5128c488a7dc8625508168cb05d0e35d10977c76df4cd69384980f21550e) dt eb an af))&&(J (N yh) eu ji an an)))&&((((J (N ty) km fo an aj)&&(J (N 0x4895615155c34db58f49e2122c01d828c1c84e069474265a70e65f8c188d5e37571115a2716) rl zf an ak))&&(J (N 0x5004815424c35845c56866076c864970a74b80c78d84e7cf8908d15525136d869985e81f) gk zm an aj))&&(J (N 0x5c15024805855444c375971d6dc2d32141922972561d525f22019e1e32e22a144d4113d0) aj1 ed an aj)))&&((((J (N 0x5845434854c05c15022a22611a31de2df2204d74d21cb1c661d65831134c) 10488360 ed an aj)&&(J (N 0x5844835455c04c15022a21a12632de1df2202962d51972521d321418918b61b61d30f311) 42960161280 pw an aj))&&(J (N 0x2841c32c518024120272266176361e6df6a04d534f) vy el U U))&&(an.all (fun a=>a==cn||aN.contains a)))))=true:=by decide +kernel
lemma c3:(((((((((([cn,cf,ck,ci].all (fun r=>(cn::[cf,ck,ci]).contains r))&&(an.all (fun a=>a==ci||bl.contains a)))&&([cf,ck,ci].all (fun r=>(ci::[cf,ck]).contains r)))&&(an.all (fun a=>a==cf||br.contains a)))&&(((([cf,ck].all (fun r=>(cf::[ck]).contains r))&&(an.all (fun a=>a==ck||bi.contains a)))&&(e4 dl 11 14 aN))&&(J (N 0x9a0db01841159711d70528b8a3059) ad9 gp bg bg)))&&((((J (N 0x75971374d6df6816075da59470e5605824888dd8976d186354578b79b29560f26148318979c41619062278430a318792180) mh oa be bg)&&(J (N 0x5844805025435c14c544d2c77598df) am4 tp be ax))&&(J (N 0x88c28671841e5921007cd84e2486da3e05540c28cf2c975b4615d51438d1) ig fa ai af))&&(be.all (fun a=>ai.contains a))))&&((((J (N mf) vg jn U U)&&(J (N 0x7d31cd81420e8d72d161b79518f4a1003309896290) dx ex ai ai))&&(J (N 0x10028671841e88c59246335f3e13a0) ij ij ai af))&&(J (N 0x48c18f48e79001160d59229579489611771329e2611a02620e36df2802032421842456812c928874771875b71a75c) xp mw U U)))&&(((((((ai.all (fun a=>a==ce||bf.contains a))&&(ai.all (fun a=>a==cm||au.contains a)))&&(J (N 0x41170559712389d28b3906845160a281c20a64165f6c36e160061e) ti gy ai ap))&&(J (N 0x7987d940e28889a72059410285b8dd) nt nt ai ah))&&((((ai.all (fun a=>a==63||ax.contains a))&&(J (N 0x4d91d31c151a21420255d2573d18636c50cb25b0d559c296284498192180) zg ng ag ag))&&(J (N 0x1d30c42566dc54a8623d00c25546da2488603ce2551922d7) ao6 gi ag ag))&&(J (N 0x1df1c12202022e32c52612432a228419e180) 238609280 xw ag ag)))&&((((J (N 0x5ce4c849a50259456044d4473195c14133df2d119d40529726318c4807126de5840e224f543) 12249984 xj U U)&&(J (N 0x11941370d59f88128709a39408e0a001d3176114a378518b0db3d50cf0e189c89611012279879200c01e) an3 ym ai ag))&&(J (N 0x48049e5845a25c55e34c14df543561502520) an1 an3 ai ai))&&(J (N zt) yq yq an ao)))&&((((be.all (fun a=>an.contains a))&&(e4 dl 11 14 bi))&&(bi.all (fun a=>an.contains a)))&&(e4 cr 10 14 bl))))&&(((((((J (N 0x5475c94ca58b5084865df5a15624e352049e0d31550561170940123cd44f4506d975b75c) ng jv an ao)&&(J (N 0x5475894ca5cb50848659f4e15625e352049e6d37156567576946123cd40f6c170364474568260071971b) ia jv an ao))&&(J (N 0x54e5da5824884e045b4033093612d82801de705663062) am1 nt an ah))&&(J (N 0x20681e51208069838c) jy ad2 ah af))&&((((J (N ev) 58902405120 jy ah ah)&&(J (N 0x1e12152c319b28f2064de5125c051858c28836039444259a40e3538c135988d45745d11141c) 41449685030 ad3 an af))&&(e4 nq 12 14 bg))&&(e4 dt 10 14 br)))&&((((e4 dl 11 14 an)&&(e4 eb 10 14 aw))&&(e4 dn 11 14 bf))&&(J (N ev) jw jw ar aj)))&&((((e4 jw 12 14 bw)&&(bw.all (fun a=>ar.contains a)))&&(e4 jw 12 14 (B 2031)))&&((B 2031).all (fun a=>ar.contains a)))))&&(((((((e4 dy 11 14 bk)&&(e4 jw 12 14 bc))&&(e4 jw 12 14 ar))&&(e4 ek 11 14 af))&&((((J (N 0x80840f59571b1038892a17863514d765d0457cb1e3) ln yn ai ak)&&(J (N lu) kh gq ai ai))&&(J (N 0x88c28671841e1125807cd05384e2486da3e00d45428cf2c975b4611555c38d1157) lp fa ai af))&&(J (N lu) oq eg ai ai)))&&((((J (N lu) vm oo ai ai)&&(J (N 0x84e7948da8827c831545b4033495d85804c670564b04a) en fr aq ah))&&(bt.all (fun a=>ai.contains a)))&&(bt.all (fun a=>aq.contains a))))&&(((([63,cm,ch].all (fun r=>(cm::[63,ch]).contains r))&&(ai.all (fun a=>a==ch||bt.contains a)))&&([63,ch].all (fun r=>(ch::[63]).contains r)))&&(J (N 0x1ce34865a7c24d40602cd4477598c15d315f2d18c524c3c66d88405520de290884) ey ds U U))))=true:=by decide +kernel
lemma d3:((((((((J (N 0x4502ca75c8e25d6144) uv mx U U)&&((J (N zv) mh nr U U)&&(J (N ev) oa mu U U)))&&((((J (N 0x49961300d79f30118751a08e5dd15155b0cf61c4963107a200418a49800c) uo oa U U)&&(J (N 0x50e80854f84948c7865d18cb59088a4cd7c7) ot rc U U))&&(J (N 0x11671009468e15775118779f01360d3194810d56cf) ig xt U U))&&(J (N 0x3144a000260e79a18861231e3d355f0c16cd8592476d63e20c485055c24a8556e16cf457463751) vn so U U)))&&((((J (N 0x7983cd2478596df5530c13ce2486da8605540c285b89c8dd) wq so U U)&&([cn,da,cc].all (fun r=>(da::[cn,cc]).contains r)))&&([cn,cc].all (fun r=>(cc::[cn]).contains r)))&&([cf].all (fun r=>(cf::[]).contains r))))&&((((J (N 0x1e11952c321b28f1c67de7d28c081888c1c84e07d45c27da58e65f74170d28b72389744559d4115a2716404) wy oz U U)&&(J (N 0x8545603c224e6da0c879230018c7d33411cd8d65e24442d075c14a24324f2c52d1) 11537196 dw ak ah))&&(J (N 0x8545600c224e3da6c879218c1987d31cd1d989629029c6cf25b8d72d12dd) vf dr ak ah))&&(J (N 0x81438220e21a85255e3c024c0d86c655385f2416cd3d90c78d65e24442d015c74a8556c36cf25b2c5751) 60144225848 fa ak af)))&&(((((J (N 0x8545600c23ce6da2487927d38d65e214445075c2ca) 47256174592 lh ak ah)&&((J (N 0x8545600c224e3da6c879218c1987d31cd1d95568620c46d025c3ca8558d72d12dd) 7341824 fs ak ah)&&(J (N 0x44e5d475a8c22c816030f49561b7831890218847c1) iv fr ap ah)))&&((((J (N 0x30e0024947a061a188) eu ji ap ap)&&(J (N 0x2c08c14437445c221e81f3a16a25205e329869941b59a20730948851335538d) kz dc ap aj))&&(J (N 0x1462030248e19a78811271e40058c2988860d36df3c154d2598471557614435cf2db8c9) uy nr ap ak))&&(J (N 0x44c5d28de7406c36827046056412c6) vw vw ap af)))&&((((J (N zr) 1022611200 ym ai ag)&&(J (N rp) 15179385 1022611200 ap ai))&&(e4 dy 11 14 ah))&&(e4 dz 12 14 ag)))&&((((J (N 0x2cc4465d815e7528c024d3c75590df6d384120e51a0a044f2c975b8e15d514329059c122) gb eu ap af)&&(J (N ub) ae4 gb ap ag))&&(J (N 0x948080d584901278635105765d4c57cb1e33504d665c0441ca7e20537c7) 11995754507 am6 ak ak))&&(J (N 0x6d51c67de6520404d834c694757716) ae4 eu ag af))))&&(((((J (N 0x81f8e209905a01815c0db11d2072ca0530940121160d515708d04e00c1500cf111) sr ve U U)&&((J (N 0x2ca8e25d645015c7441887a049430e01a6020590db) 46171077355 af9 U U)&&(J (N 0x8403c66d80de24c55288440a7c534b65d0631d14d7802388) ae3 pf U U)))&&((((J (N uc) gc el U U)&&(J (N 0x2ca1888e27a05d649445030e14400275c61a) 44023585344 dw U U))&&(J (N 0x8ce5d475a1424482e078f49561b0033091a118c7862d18cb89088a7cd7c7) mr rc U U))&&(J (N 0x18a32249679061c0042c84605d48ce75a14218b7a349731161d00535f3e1) vb gq U U)))&&((((J (N 0x6d56c31c67de6524c005834c1c87e00546424da34e757745716704) ss ms U U)&&([63,4032,cm,cn,cf,ck,ci].all (fun r=>(63::[4032,cm,cn,cf,ck,ci]).contains r)))&&([4032,cm,cn,cf,ck,ci].all (fun r=>(cm::[4032,cn,cf,ck,ci]).contains r)))&&([4032,cn,cf,ck,ci].all (fun r=>(4032::[cn,cf,ck,ci]).contains r))))&&(((([cn,cf,ck,ci].all (fun r=>(cf::[cn,ck,ci]).contains r))&&([cn,ck,ci].all (fun r=>(cn::[ck,ci]).contains r)))&&([ck,ci].all (fun r=>(ck::[ci]).contains r)))&&(J (N 0x2ca1888e27a05d649404d0cf15011100e08c75c61a) af0 ib U U))))&&(((((J (N 0x1430408e17de2962d52571d219321475b65844f34c) mt el U U)&&((J (N 0x4e01de3620616635da2d845c15b48830a00939609510f) af7 iz U U)&&(J (N vs) dk dk ar ai)))&&((((J (N lr) ds cr ar ag)&&(J (N 0x71f6206de6627616a341931a3d835c45b39d40744838634a3093cb1130140d20561550970c2140) uy mh U U))&&(J (N ab3) 40349204517 od U U))&&(J (N 0x45f36041e3223e13a375975a71838744830640a3c934b1530541120160d509740c081142) 889409589 mm U U)))&&(((([63,cm,ce,ch].all (fun r=>(ce::[63,cm,ch]).contains r))&&(J (N 0x8e235939a31845c3db41d2ca3533943124163d5457450144) ae0 ve U U))&&(J (N 0x79f8e231939a35845c3db41d1872ca3533943124163d545730d450001144) ad8 px U U))&&(J (N 0x5909a11d5974118a370528b0db018) 32723560350 nz U U)))&&((((J (N 0x8e0940cf0d500c01215115711011604d053) 49073356845 uq U U)&&([cn,cf,cc,ci].all (fun r=>(cn::[cf,cc,ci]).contains r)))&&([cf,cc,ci].all (fun r=>(ci::[cf,cc]).contains r)))&&([cf,cc].all (fun r=>(cc::[cf]).contains r)))))=true:=by decide +kernel
lemma j6:(((((((a3 2665 2152 513 255 0 0 4 Zr)&&(a3 zm 41096 514 255 0 0 4 Zs))&&(a3 eh sf ah8 sh ju aj3 7 Yu))&&(a3 el 2150105128 42958061570 kp 0 0 6 Yv))&&((((a3 kr 285212704 536870929 511 0 0 3 Yw)&&(a3 et ak7 ad5 dh dm 0x9259249248a1 9 Yx))&&(a3 fs 4295065600 25769820160 511 0 0 4 Yy))&&(a3 dw 4295066880 25769820672 kp 2080 2210 7 Yz)))&&((((a3 ah9 7669809160 8691908615 cq ju aj3 10 Za)&&(a3 lk 1493271616 25769808384 ox fx 0x8a28a0 7 Zb))&&(a3 kq 419662952 536875537 fp cz 0x229659658a28a2 10 Zc))&&(a3 vu ao3 yw ep 2080 2275 8 Zd)))&&((((a3 zf 150995264 67109376 255 0 0 4 Ze)&&(a3 gk 3238526976 33816576 255 0 0 3 Lx))&&(a3 ld 1224738880 43486544384 kp 32 33 5 Ly))&&(a3 jl 1224738920 43486544385 dh cz 0x228e38e38e3861 8 Zf)))=true:=by decide +kernel
lemma j7:(((((((a3 od 6442975264 34369175558 kp 32 33 5 Zg)&&(a3 ds se pj cq cy vp 10 Zh))&&(a3 et ak7 ad5 dh dm 0x8e38e38e3861 8 Lw))&&(a3 aa6 153616424 579076099 ep ju 0x21861 7 Lz))&&((((a3 rb 5368776000 17179889664 sh 0 0 4 Ma)&&(a3 xe 5519706432 43553653248 dh 2080 2209 7 Mb))&&(a3 ac7 6711414176 uk cd cp 0x9249249249228a28a2 10 Mc))&&(a3 b2 ef fh cb fw 0x23965965 14 Md)))&&((((a3 pw 1073741856 34368389121 255 0 0 4 Me)&&(a3 ea ak8 34368389123 kp 2080 2145 6 Mf))&&(a3 gy 4294967328 51539607572 255 0 0 4 Mg))&&(a3 uz 4295098400 34963734532 32767 0 0 4 Mh)))&&((((a3 ug ak3 52143587348 sh 32 34 7 Mn)&&(a3 en wu ul dh dp 0x208e48e3861 8 Iq))&&(a3 ed ak9 8589934594 255 0 0 3 Mi))&&(a3 xo ak9 25773998098 kp 32 33 5 Mj)))=true:=by decide +kernel
lemma j8:(((((((a3 en wu ul dh cz 0x238a38e48e3861 8 Kc)&&(a3 en wu ul dh ei 0x8e48e3861 8 Kd))&&(a3 gr sf ah7 ep 32 34 8 Mk))&&(a3 gh ak6 17217880064 kp 32 33 5 Ml))&&((((a3 ey ak1 ac4 cq cy vp 10 Mm)&&(a3 gp aj7 ah0 ep fx 0x8a38e1 8 Mo))&&(a3 af8 7938244608 25875972096 ee 32 32 9 Mp))&&(a3 ln 7801479168 17280552960 dh fw 0x218638a2 7 Mq)))&&((((a3 dj kx kt ca cp 0x864924924924924921 9 Ib)&&(a3 dj kx kt ca cp 0x824924924924924921 9 Jq))&&(a3 dj kx kt ca ct 0x24924924924924921 9 Jr))&&(a3 fa al1 ad6 dh 32 32 7 Mr)))&&((((a3 ad1 3507167232 52122882048 cq ei 0x8e49218a0 9 Ms)&&(a3 dn kn iu cu cy 0x9a59a69a6861863 11 Mt))&&(a3 an9 ao2 67129344 511 0 0 3 Mu))&&(a3 kd ak0 ah3 ep fw 0x248e38e3 8 Mv)))=true:=by decide +kernel
lemma j9:(((((((a3 jh 285810688 38014976 kp 32 33 6 Mw)&&(a3 sy 2550137992 25803358738 ep ju 0x23861 8 Mx))&&(a3 sx 2552759432 25807553042 ee ei 0x965961862 10 My))&&(a3 dn kn iu cu 32 32 11 Mz))&&((((a3 kd ak0 ah3 ep fw 0x218e38e3 8 Na)&&(a3 dn kn iu cu fx 0x8628a3 11 Nb))&&(a3 dn kn iu cu 32 33 11 Nc))&&(a3 cr fu fb cq cp 0x8639249249249248a2 9 Iu)))&&((((a3 cr fu fb cq cp td 9 Ke)&&(a3 cr fu fb cq cp 0x8239249249249248a2 9 Ky))&&(a3 cr fu fb cq cp td 9 Lh))&&(a3 cr fu fb cq ct 0x239249249249248a2 9 Li)))&&((((a3 fr ak2 ac5 dh ei 0x8e38e3861 8 Nm)&&(a3 ff ao1 yu ca cx aq5 9 Ih))&&(a3 ff ao1 yu ca cp 0x8e3924924924924862 9 Ii))&&(a3 dn kn iu cu de St 11 Nd)))=true:=by decide +kernel
lemma k0:(((((((a3 dy ob mj cd 32 32 11 Nf)&&(a3 eh sf ah8 sh 0 0 5 Ng))&&(a3 jo 3640657088 25803358720 ox 2080 2144 6 Nh))&&(a3 s4 6442524672 17179885590 kp 32 32 4 Ni))&&((((a3 ew pt ri cw cy vq 8 Io)&&(a3 ew pt ri cw cy vq 8 Kb))&&(a3 ew pt ri cw cz 0x1f8e18628a28a2 8 Kz))&&(a3 ew pt ri cw dm 0x8e18628a28a2 8 La)))&&((((a3 dy ob mj cd cy 0x9a59a68a49228e3 11 Nj)&&(a3 dy ob mj cd cz 0x269a39658a48a3 11 Nk))&&(a3 dy ob mj cd cz 0x268e59668a48a3 11 Nl))&&(a3 uh 4295167264 51539623956 dh ju 0x228a0 7 Nn)))&&((((a3 sj 4295200040 60129559060 ca dm 0x9249218a28a2 9 No)&&(a3 gp aj7 ah0 ep fx 0x861861 7 Np))&&(a3 dy ob mj cd dg ai4 11 Nq))&&(a3 jw 2552999080 iu zi 32 32 12 Nr)))=true:=by decide +kernel
lemma k3:(((((((a3 ll 1493270536 25769807889 dh ju 0x238e3 8 Ns)&&(a3 eb og mz ca dp 0x259658e18a2 10 Nt))&&(a3 ek oe ml cd 32 32 11 Nu))&&(a3 s2 2147484808 25769804306 kp ju aj3 7 Nv))&&((((a3 gr sf ah7 ep fx 0x861860 6 Oa)&&(a3 ds se pj cq cp tf 9 Hs))&&(a3 ds se pj cq cp tf 9 Jl))&&(a3 ds se pj cq ct 0x228e3924924924921 9 Jm)))&&((((a3 ey ak1 ac4 cq ei 0x9248628a0 9 Nw)&&(a3 cr fu fb cq 32 32 9 Nx))&&(a3 cr fu fb cq 32 32 9 Ny))&&(a3 cr fu fb cq 32 32 9 Nz)))&&((((a3 cr fu fb cq cp 0x9249228e38e38e3861 9 Ob)&&(a3 ek oe ml cd fx 0x8628a3 11 Oc))&&(a3 ek oe ml cd 32 32 11 Od))&&(a3 ek oe ml cd dp 0x259668a28a3 11 Oe)))=true:=by decide +kernel
lemma k4:(((((((a3 fr ak2 ac5 dh ju 0x238a2 7 Of)&&(a3 ga sd ph ee cz wo 9 Il))&&(a3 ga sd ph ee cy 0x922924924924862 9 Jw))&&(a3 ga sd ph ee cz wo 9 Kt))&&((((a3 ga sd ph ee dm 0x924924924862 9 Ku)&&(a3 eb og mz ca cs rk 9 Ia))&&(a3 eb og mz ca cs rk 9 Jp))&&(a3 eb og mz ca cs ap4 9 Km)))&&((((a3 eb og mz ca cx aq2 9 Kn)&&(a3 ek oe ml cd al4 al3 11 Og))&&(a3 cr fu fb cq dp 0x25924921862 10 Oh))&&(a3 dz lx jx cj 32 33 12 Oi)))&&((((a3 dz lx jx cj 32 33 12 Oj)&&(a3 dt sg po ca cx aq4 9 Ht))&&(a3 dt sg po ca cp 0x9238e4924924924921 9 Hu))&&(a3 dz lx jx cj cz 0x279e78a2924924 12 Ok)))=true:=by decide +kernel
lemma k5:(((((((a3 dz lx jx cj 32 33 12 Ol)&&(a3 dz lx jx cj 32 33 12 Om))&&(a3 dx ak5 ah2 fp je al8 9 If))&&(a3 dx ak5 ah2 fp cs ap2 9 Ig))&&((((a3 dz lx jx cj dg ai5 12 On)&&(a3 mi 4297293864 60143190036 ca ei 0x9228a28a2 9 Oo))&&(a3 wz 1495498752 60679262208 cq cy 0x9249249248618a2 9 Op))&&(a3 b2 ef fh cb fw al5 14 Oq)))&&((((a3 ad7 7667359744 43587227648 ee fw 0x239248a0 9 Os)&&(a3 ew pt ri cw dp 0x249249228a0 9 Ot))&&(a3 gb ww uw ca dp 0x238e49228a0 9 Ou))&&(a3 dd ft fd cl 2080 2080 10 Ov)))&&((((a3 gb ww uw ca cs ap6 9 Ir)&&(a3 gb ww uw ca cx aq1 9 Is))&&(a3 dd ft fd cl dm 0x9a49658628e0 10 Ow))&&(a3 xx 6445113352 8590999558 dh 2080 2145 6 Ox)))=true:=by decide +kernel
lemma k6:(((((((a3 gg aj5 ag8 ca cx aq3 9 Hy)&&(a3 gg aj5 ag8 ca cp 0x8e39218a4924924862 9 Hz))&&(a3 dd ft fd cl 2080 2081 10 Oy))&&(a3 eu wx ux ca cp 0x8238e38e49249218a2 9 Ij))&&((((a3 eu wx ux ca cx ap9 9 Js)&&(a3 eu wx ux ca ct 0x238e38e49249218a2 9 Jt))&&(a3 dd ft fd cl dp 0x259658638e0 10 Oz))&&(a3 oi 5788237824 25836933120 dh fw 0x218a2820 6 Pa)))&&((((a3 xq 1493173320 25769804305 dh 32 32 6 Pb)&&(a3 ag3 3640657096 25803358739 ca dm 0x9218618a28a0 8 Pc))&&(a3 dd ft fd cl cy 0x9239659658618a3 10 Pd))&&(a3 dd ft fd cl 32 32 10 Pe)))&&((((a3 dd ft fd cl 32 33 10 Pf)&&(a3 dd ft fd cl 32 32 10 Pg))&&(a3 dd ft fd cl 32 33 10 Ph))&&(a3 ag0 5788239168 25836933632 cw je al7 8 Pi)))=true:=by decide +kernel
lemma k7:(((((((a3 dd ft fd cl cz 0x259249218628a2 10 Pj)&&(a3 ab6 3643514880 60712816640 cd 32 32 10 Pk))&&(a3 yr 663552 646987776 sh 0 0 3 Rs))&&(a3 nc ak6 17217880083 dh ju 0x22860 6 Qc))&&((((a3 dk ik iy ca cp 0x8238a39249249218a2 9 Im)&&(a3 dk ik iy ca cp 0x8a38a39249249218a2 9 Jy))&&(a3 dk ik iy ca ct 0x238a39249249218a2 9 Jz))&&(a3 ac8 ik 52157501461 di 32 32 10 Pl)))&&((((a3 dc fv ez ca 32 32 9 Pm)&&(a3 dc fv ez ca 32 32 9 Pn))&&(a3 dc fv ez ca 32 32 9 Po))&&(a3 dc fv ez ca 32 32 9 Pp)))&&((((a3 dc fv ez ca dp 0x238e3924861 9 Pq)&&(a3 am3 285945056 yu cd 32 32 10 Pr))&&(a3 df fz fy cj 2080 2145 11 Ps))&&(a3 df fz fy cj 2080 2145 11 Pt)))=true:=by decide +kernel
lemma i8:(((((((a3 ex 422159552 38015488 fp fx 0x8e38e3 8 Pu)&&(a3 dj kx kt ca dm yb 8 It))&&(a3 dj kx kt ca dm yb 8 Kg))&&(a3 dj kx kt ca dm 0x8e38a28a28a2 8 Lb))&&((((a3 dj kx kt ca ei 0x8a28a28a2 8 Lc)&&(a3 yk 269167776 yw wn 0 0 6 Pv))&&(a3 yi 405512232 yw cw 0 0 6 Pw))&&(a3 ip zd yv di cy 0x7e28a28a28a28a0 9 Je)))&&((((a3 ip zd yv di ct 0x249228a28a28a28a0 9 Ki)&&(a3 ip zd yv di cz 0x228a28a28a28a0 9 Kj))&&(a3 df fz fy cj fw 0x218a28a1 11 Px))&&(a3 df fz fy cj 2080 2146 11 Py)))&&((((a3 df fz fy cj 2080 2210 11 Pz)&&(a3 df fz fy cj 32 33 11 Qa))&&(a3 df fz fy cj 32 33 11 Qb))&&(a3 jn ak4 ah1 cw cx aq7 8 Jj)))=true:=by decide +kernel
lemma i9:(((((((a3 jn ak4 ah1 cw cp 0x8e38618618a28a28a2 8 Jk)&&(a3 dc fv ez ca ct tg 8 Ik))&&(a3 sn 2416443424 52122615826 ox fx 0x8a1861 6 Qp))&&(a3 dc fv ez ca ct tg 8 Jx))&&((((a3 dc fv ez ca cy 0x8639248618a28a2 8 Ks)&&(a3 dc fv ez ca ct 0x208239248618a28a2 8 Lf))&&(a3 dc fv ez ca cz 0x239248618a28a2 8 Lg))&&(a3 al0 2624744 12845587 ee fw 0x238e1861 7 Qd)))&&((((a3 ly an8 am9 cd cp 0x7e4924925965961820 9 Ic)&&(a3 ly an8 am9 cd ct 0x24924925965961820 9 Id))&&(a3 df fz fy cj dg nd 11 Ie))&&(a3 df fz fy cj dg nd 11 Ju)))&&((((a3 df fz fy cj dg ai7 11 Kq)&&(a3 df fz fy cj nh aj0 11 Kr))&&(a3 jy 6443180064 51553255446 ca ei 0x8a28e38e3 8 Qv))&&(a3 ac1 1493175360 60666413568 dh 32 33 7 Qw)))=true:=by decide +kernel
lemma j0:(((((((a3 an5 422158344 38014995 ca fx 0x8628a0 8 Qx)&&(a3 7989150 2729352 5259798 ca fx 0x8618e3 8 Qy))&&(a3 db fg em co cz 0x209659a28a2921 11 Qz))&&(a3 db fg em co 2080 2145 11 Ra))&&((((a3 ad4 1359151136 52089327633 wn ju 0x21860 8 Rb)&&(a3 ah4 6443048960 17185128470 dh 32 32 5 Rc))&&(a3 ts 2862504 13648406 cl cz 0x219238a28e38e0 9 Iy))&&(a3 ts 2862504 13648406 cl dp zj 9 Iz)))&&((((a3 db fg em co dp 0x259a6862921 11 Rd)&&(a3 db fg em co ei 0x9a38e4921 11 Re))&&(a3 db fg em co 2080 2210 11 Rf))&&(a3 mu aj6 ag9 ca dp 0x219218a28a0 8 Jh)))&&((((a3 mu aj6 ag9 ca ei 0x9218a28a0 8 Ji)&&(a3 it wt ue cu dm yc 9 Iw))&&(a3 it wt ue cu dm yc 9 Kk))&&(a3 it wt ue cu dp zj 9 Kl)))=true:=by decide +kernel
lemma j1:(((((((a3 db fg em co dp 0x249a18a38e3 11 Rg)&&(a3 db fg em co 32 33 11 Rh))&&(a3 db fg em co 32 34 11 Ri))&&(a3 db fg em co 32 33 11 Rj))&&((((a3 db fg em co 32 34 11 Rk)&&(a3 db fg em co ct 0x209659658a28e38e3 11 Rl))&&(a3 b2 ef fh cb nh ai9 14 Qe))&&(a3 dl gx gm cd fx 0x8a38e3 11 Qf)))&&((((a3 dl gx gm cd 32 32 11 Qg)&&(a3 dl gx gm cd 32 32 11 Qh))&&(a3 ae8 1226833960 43495194625 ep 2080 2080 7 Qi))&&(a3 dl gx gm cd ct 0x269259a69a38e28a3 11 Qj)))&&((((a3 dl gx gm cd de aa0 11 Qk)&&(a3 oa 6579290152 43596644358 ca 32 32 9 Ql))&&(a3 fa al1 ad6 dh 32 33 7 Qm))&&(a3 ad0 4563599360 52157235200 ox 32 32 6 Qn)))=true:=by decide +kernel
lemma j2:(((((((a3 ac9 5654118400 52157501440 cw fx 0x8a3861 9 Qo)&&(a3 jc wv vk di cs rj 10 Hx))&&(a3 jc wv vk di cs rj 10 Jn))&&(a3 jc wv vk di cx aq0 10 Jo))&&((((a3 nt ak3 52157218836 0x7ffffff 2080 2145 6 Qq)&&(a3 ns aj8 uk fp ct 0x218a2924924924922 9 Hq))&&(a3 ns aj8 uk fp cy 0x8a2924924924922 9 Hr))&&(a3 xc 7801929760 52191035415 di 32 32 10 Qr)))&&((((a3 ym 137013632 646988288 ca fx 0x8618e3 8 Qs)&&(a3 an2 421625856 72634368 ep 0 0 5 Qt))&&(a3 an0 422159808 106189312 cl dm 0x924965961861 10 Qu))&&(a3 b2 ef fh cb ei 0x8a38e3924 14 Rm)))&&((((a3 am0 ao3 651182102 cw ju 0x218e3 8 Rn)&&(a3 ad2 3221954592 51552456723 ca 2080 2209 8 Ro))&&(a3 ad3 ak8 51552452627 ox 32 32 6 Rp))&&(a3 nq zk ac3 cv cs ao9 12 Rq)))=true:=by decide +kernel
lemma j3:(((((((a3 dk ik iy ca cp te 9 Iv)&&(a3 dk ik iy ca cp te 9 Kf))&&(a3 dk ik iy ca cs ap1 9 Kw))&&(a3 dk ik iy ca ct 0x238e4924924921862 9 Kx))&&((((a3 wf ao2 72634368 sh 0 0 3 Rr)&&(a3 fc rz ra cq cx rq 8 Ix))&&(a3 fc rz ra cq cx rq 8 Kh))&&(a3 fc rz ra cq cs ap5 8 Ld)))&&((((a3 fc rz ra cq cp 0x9249248618628a28a2 8 Le)&&(a3 oz ao7 am7 cd dp 0x209638e38e0 9 Jf))&&(a3 oz ao7 am7 cd ei 0x9638e38e0 9 Jg))&&(a3 fq ry pg cv cs ap3 11 In)))&&((((a3 fq ry pg cv je al6 11 Jv)&&(a3 fq ry pg cv cs ap0 11 Ko))&&(a3 fq ry pg cv cx ap8 11 Kp))&&(a3 b2 ef fh cb cs ao8 14 Rt)))=true:=by decide +kernel
lemma j4:(((((((a3 nr 4297067816 60143174164 ca dm 0x9249218628a2 9 Ru)&&(a3 b2 ef fh cb fw al5 14 Rv))&&(a3 vw 153618920 647234055 cu 32 32 10 Rw))&&(a3 b2 ef fh cb ct 0x279668a3924924925 14 Rx))&&((((a3 dq il gn cl 2080 2080 10 Ry)&&(a3 dq il gn cl 2080 2145 10 Rz))&&(a3 dq il gn cl 2080 2145 10 Sa))&&(a3 dq il gn cl 2080 2080 10 Sb)))&&((((a3 dq il gn cl 32 33 10 Sc)&&(a3 dq il gn cl 32 33 10 Sd))&&(a3 dq il gn cl 32 33 10 Se))&&(a3 dq il gn cl dg ai6 10 Sf)))&&((((a3 dt sg po ca cx aq6 8 Jc)&&(a3 dt sg po ca cy 0x8e18618a28a28a2 8 Jd))&&(a3 dl gx gm cd de aa1 10 Ja))&&(a3 dl gx gm cd dg ai8 10 Jb)))=true:=by decide +kernel
lemma m9:(((((a3 er np mo cd 2080 2145 10 Sg)&&((a3 er np mo cd 2080 2145 10 Sh)&&(a3 er np mo cd 32 32 10 Si)))&&((a3 er np mo cd 2080 2080 10 Sj)&&((a3 er np mo cd ct 0x239249249248618a0 10 Sk)&&(a3 nz aj9 af1 js cy 0x9a49658628a38e0 11 Hv))))&&((a3 nz aj9 af1 js cz 0x249658628a38e0 11 Hw)&&((a3 es oh mq cw ct 0x238649249218628a2 8 Ip)&&(a3 es oh mq cw cp 0x8638e49249218628a2 8 Ka))))&&((((a3 es oh mq cw cy 0x7e49249218628a2 8 Kv)&&(a3 es oh mq cw ct 0x208e49249218628a2 8 Lj))&&(a3 es oh mq cw cz 0x249249218628a2 8 Lk))&&(a3 b2 ef fh cb ej th 14 Sl)))=true:=by decide +kernel
lemma q7i:a5 2665 2152 513 255 0 0 4 [] Zr aj=true:=by decide +kernel
lemma s0:V 2665 aj 4:=c2 (G (G j6)) a4 q7i
lemma s1:V fo aj 4:=O (G (G (G b7))) s0
lemma f0:V fe ai 4:=O (H (G (G b7))) s1
lemma B3:V fe ah 4:=O (I (G (G b7))) f0
lemma B4:V ij af 4:=O (F (G (G b7))) B3
lemma B5:V dv ai 4:=O (G (H (G b7))) B4
lemma q7j:a5 zm 41096 514 255 0 0 4 [] Zs aj=true:=by decide +kernel
lemma Q7:V zm aj 4:=c2 (H (G j6)) a4 q7j
lemma u5:V eg ah 4:=O (H (H (G b7))) Q7
lemma x4:V zl af 4:=O (I (H (G b7))) u5
lemma n6:V gw af 4:=O (F (H (G b7))) x4
lemma Z3:V eg ai 4:=O (G (I (G b7))) n6
lemma Zi:V jp ai 4:=O (H (I (G b7))) Z3
lemma J1:V gu ai 4:=O (I (I (G b7))) f0
lemma q6B:a5 eh sf ah8 sh ju aj3 7 [] Yu au=true:=by decide +kernel
lemma t6:V eh au 7:=c2 (I (G j6)) (E (a1 (F (I (G b7))) B5) (E (a1 (F (I (G b7))) Zi) (E (a1 (F (I (G b7))) J1) a4))) q6B
lemma q6C:a5 el 2150105128 42958061570 kp 0 0 6 [] Yv ag=true:=by decide +kernel
lemma Ex:V el ag 6:=c2 (F (G j6)) a4 q6C
lemma E2:V ec ag 6:=O (G (F (G b7))) Ex
lemma x1:V dw ah 6:=O (H (F (G b7))) E2
lemma Z4:V ol af 6:=O (I (F (G b7))) x1
lemma t7:V gl af 6:=O (F (F (G b7))) Z4
lemma Zj:V gl al 6:=O (G (G (H b7))) t7
lemma t8:V ed aj 4:=O (H (G (H b7))) Z3
lemma q6P:V dv al 4:=O (I (G (H b7))) t8
lemma Ey:V gw al 4:=O (F (G (H b7))) s0
lemma q6D:a5 kr 285212704 536870929 511 0 0 3 [] Yw U=true:=by decide +kernel
lemma q4:a7 kr 3:=g8 (G (H j6)) a4 q6D
lemma q6Q:a7 uj 3:=a8 (O (G (H (H b7))) (Z q4))
lemma p4:V gi ag 4:=O (H (H (H b7))) B3
lemma Ez:V jd al 4:=O (I (H (H b7))) p4
lemma q6R:V iq al 4:=O (F (H (H b7))) Ez
set_option maxHeartbeats 0 in
lemma q6E:a5 et ak7 ad5 dh dm 0x9259249248a1 9 [] Yx au=true:=by decide +kernel
lemma Z5:V et au 9:=c2 (H (H j6)) (E t6 (E (a1 (G (I (H b7))) Zj) (E (a1 (F (I (G b7))) Zi) (E (a1 (F (I (G b7))) J1) (E (a1 (G (I (H b7))) q6P) (E (a1 (G (I (H b7))) Ey) (E (X 3067 q6Q) (E (a1 (G (I (H b7))) q6R) a4)))))))) q6E
lemma Zk:V nl bR 9:=O (H (I (H b7))) Z5
lemma q6S:V wi bs 9:=O (I (I (H b7))) Zk
lemma q6T:a2 b2 bs 14 bs:=e8 e6 e9 (F (I (H b7))) q6S
lemma q6U:a2 b2 bR 14 bR:=e8 e6 e9 (G (F (H b7))) Zk
lemma q6F:a5 fs 4295065600 25769820160 511 0 0 4 [] Yy ah=true:=by decide +kernel
lemma q5:V fs ah 4:=c2 (I (H j6)) a4 q6F
lemma Zl:V tu al 4:=O (H (F (H b7))) s0
lemma q6G:a5 dw 4295066880 25769820672 kp 2080 2210 7 [] Yz ay=true:=by decide +kernel
lemma Q2:V dw ay 7:=c2 (F (H j6)) (E (a1 (I (F (H b7))) q5) (E (a1 (F (F (H b7))) Zl) a4)) q6G
lemma Z6:V ec bc 7:=O (G (G (I b7))) Q2
lemma Z7:V jj bq 7:=O (H (G (I b7))) Z6
lemma Fa:V jm bk 7:=O (I (G (I b7))) Z7
lemma q6V:V ot aF 7:=O (F (G (I b7))) Fa
lemma q6W:V gv aF 7:=O (G (H (I b7))) Z7
lemma q6X:V s6 aF 7:=O (H (H (I b7))) Z7
lemma q6H:a5 ah9 7669809160 8691908615 cq ju aj3 10 [] Za aF=true:=by decide +kernel
lemma q6Y:V ah9 aF 10:=c2 (G (I j6)) (E q6V (E q6W (E q6X a4))) q6H
lemma q6Z:V 1022365500 (B 3581) 10:=O (I (H (I b7))) q6Y
lemma q70:a2 b2 (B 3581) 14 (B 3581):=e8 e6 e9 (F (H (I b7))) q6Z
lemma q71:V 688036416 bo 7:=O (G (I (I b7))) t6
lemma q72:V ma bo 7:=O (H (I (I b7))) t6
lemma q73:V rt bo 7:=O (I (I (I b7))) t6
lemma t9:V mb af 4:=O (F (I (I b7))) B4
lemma Fb:V ab2 af 4:=O (G (F (I b7))) t9
lemma x2:V nf af 4:=O (H (F (I b7))) B3
lemma n5:V dv af 4:=O (I (F (I b7))) B4
lemma q6I:a5 lk 1493271616 25769808384 ox fx 0x8a28a0 7 [] Zb af=true:=by decide +kernel
lemma Q3:V lk af 7:=c2 (H (I j6)) (E Z4 (E Fb (E x2 (E n5 a4)))) q6I
lemma q74:V 237177 ao 7:=O (F (F (I b7))) Q3
lemma q75:V 170560 ao 4:=O (G (G (F b7))) s0
lemma q76:V 553785408 ap 4:=O (H (G (F b7))) f0
lemma q77:V rv ap 4:=O (I (G (F b7))) f0
lemma q78:V 2665 ao 4:=O (F (G (F b7))) s0
lemma Dl:V oj ag 7:=O (G (H (F b7))) Q3
lemma jQ:V jo ar 7:=O (H (H (F b7))) Dl
lemma jR:V ru ap 7:=O (I (H (F b7))) jQ
lemma q6J:a5 kq 419662952 536875537 fp cz 0x229659658a28a2 10 [] Zc bo=true:=by decide +kernel
lemma Fc:V kq bo 10:=c2 (I (I j6)) (E q71 (E q72 (E q73 (E (a1 (F (H (F b7))) q74) (E (a1 (F (H (F b7))) q75) (E (a1 (G (I (F b7))) q76) (E (a1 (G (I (F b7))) q77) (E (a1 (F (H (F b7))) q78) (E (a1 (G (I (F b7))) jR) a4))))))))) q6J
lemma q79:a2 b2 bo 14 bo:=e8 e6 e9 (H (I (F b7))) Fc
lemma Zm:V af5 ah 4:=O (I (I (F b7))) p4
lemma p5:V ng ag 4:=O (F (I (F b7))) Zm
lemma Q4:V vv ai 4:=O (G (F (F b7))) p5
lemma Q5:V ia ai 4:=O (H (F (F b7))) p4
lemma q6K:a5 vu ao3 yw ep 2080 2275 8 [] Zd au=true:=by decide +kernel
lemma Z8:V vu au 8:=c2 (F (I j6)) (E (a1 (F (I (G b7))) Q4) (E (a1 (F (I (G b7))) Q5) a4)) q6K
lemma q7a:V 54526156850 bu 8:=O (I (F (F b7))) Z8
lemma Z9:V mt af 6:=O (F (F (F b7))) x1
lemma p6:V gc af 6:=O (G (G (G d1))) t7
lemma Aa:V yx af 4:=O (H (G (G d1))) s0
lemma Ab:V vc af 4:=O (I (G (G d1))) B4
lemma q6L:a5 zf 150995264 67109376 255 0 0 4 [] Ze ak=true:=by decide +kernel
lemma Fd:V zf ak 4:=c2 (G (F j6)) a4 q6L
lemma Ac:V 2665 af 4:=O (F (G (G d1))) Fd
lemma m4:V fo af 4:=O (G (H (G d1))) u5
lemma Q6:V ir ak 4:=O (H (H (G d1))) p4
lemma Ad:V zh af 4:=O (I (H (G d1))) Q6
lemma k8:V gj af 4:=O (F (H (G d1))) B3
lemma qQ:a5 gk 3238526976 33816576 255 0 0 3 [] Lx U=true:=by decide +kernel
lemma Sp:a7 gk 3:=g8 (H (F j6)) a4 qQ
lemma xQ:a7 687868480 3:=a8 (O (G (I (G d1))) (Z Sp))
lemma qR:a5 ld 1224738880 43486544384 kp 32 33 5 [] Ly af=true:=by decide +kernel
lemma y6:V ld af 5:=c2 (I (F j6)) (E (X 4031 xQ) a4) qR
lemma q6M:a5 jl 1224738920 43486544385 dh cz 0x228e38e38e3861 8 [] Zf af=true:=by decide +kernel
lemma Fe:V jl af 8:=c2 (F (F j6)) (E Z9 (E p6 (E Aa (E Ab (E Ac (E m4 (E Ad (E k8 (E y6 a4))))))))) q6M
lemma Ff:V kc ag 8:=O (H (I (G d1))) Fe
lemma Fg:V py ag 8:=O (I (I (G d1))) Ff
lemma Fh:V xv ag 8:=O (F (I (G d1))) Fg
lemma Ae:V et al 8:=O (G (F (G d1))) Fh
lemma q7b:V tj ap 6:=O (H (F (G d1))) t7
lemma Fi:V gf ap 6:=O (I (F (G d1))) Ex
lemma q7c:V su ap 6:=O (F (F (G d1))) Fi
lemma q7d:V sv al 4:=O (G (G (H d1))) Ez
lemma Fj:a7 715 3:=a8 (O (H (G (H d1))) (Z q4))
lemma B1:a7 so 3:=a8 (O (I (G (H d1))) (Z Fj))
lemma q6:a7 eo 3:=a8 (O (F (G (H d1))) (Z B1))
lemma q6N:a5 od 6442975264 34369175558 kp 32 33 5 [] Zg U=true:=by decide +kernel
lemma J2:a7 od 5:=g8 (G (G j7)) (E q6 a4) q6N
lemma x3:a7 fj 5:=a8 (O (G (H (H d1))) (Z J2))
lemma u0:a7 fk 5:=a8 (O (H (H (H d1))) (Z x3))
lemma u3:a7 jt 5:=a8 (O (I (H (H d1))) (Z u0))
lemma q7e:a7 35433615393 3:=a8 (O (F (H (H d1))) (Z B1))
lemma T2:V uu ag 4:=O (G (I (H d1))) q5
lemma C6:V eo aj 4:=O (H (I (H d1))) T2
lemma jN:V 13089374208 aq 4:=O (I (I (H d1))) C6
lemma Ll:V ae2 ah 4:=O (F (I (H d1))) jN
lemma Lm:V tr aj 4:=O (G (F (H d1))) Ll
lemma jO:V 35987263488 al 4:=O (H (F (H d1))) Lm
lemma Yt:a7 ka 5:=a8 (O (I (F (H d1))) (Z x3))
lemma q6O:a5 ds se pj cq cy vp 10 [] Zh bu=true:=by decide +kernel
lemma Zn:V ds bu 10:=c2 (H (G j7)) (E q7a (E (a1 (F (F (H d1))) Ae) (E (a1 (G (G (I d1))) q7b) (E (a1 (G (G (I d1))) q7c) (E (a1 (F (F (H d1))) Ey) (E (a1 (F (F (H d1))) q7d) (E (X 2043 u3) (E (X 2043 q7e) (E (a1 (F (F (H d1))) jO) (E (X 2043 Yt) a4)))))))))) q6O
lemma Zo:V ey bz 10:=O (H (G (I d1))) Zn
lemma q7f:a2 b2 bz 14 bz:=e8 e6 e9 (I (G (I d1))) Zo
lemma Zp:V ex bx 10:=O (F (G (I d1))) Fc
lemma q7g:a2 b2 bx 14 bx:=e8 e6 e9 (G (H (I d1))) Zp
lemma q7h:V vb af 6:=O (H (H (I d1))) t7
lemma J3:V iq af 4:=O (I (H (I d1))) n6
lemma C4:V jp af 4:=O (F (H (I d1))) u5
lemma Ux:V sv af 4:=O (G (I (I d1))) n6
lemma D7:V im af 4:=O (H (I (I d1))) t9
lemma qP:a5 et ak7 ad5 dh dm 0x8e38e38e3861 8 [] Lw af=true:=by decide +kernel
lemma K7:V et af 8:=c2 (I (G j7)) (E t7 (E q7h (E J3 (E C4 (E n6 (E Ux (E n5 (E D7 a4)))))))) qP
lemma K8:V gz af 8:=O (I (I (I d1))) K7
lemma Sm:V ae9 al 8:=O (F (I (I d1))) K8
lemma K9:V jl aj 8:=O (G (F (I d1))) Sm
lemma xO:V yj ao 8:=O (H (F (I d1))) K9
lemma F8:V pb ao 8:=O (I (F (I d1))) Ff
lemma Sn:V wk ao 8:=O (F (F (I d1))) F8
lemma xP:V pd ao 8:=O (G (G (F d1))) F8
lemma So:V nl ao 8:=O (H (G (F d1))) F8
lemma F9:V tq ak 5:=O (I (G (F d1))) y6
lemma Sq:V am5 ak 5:=O (F (G (F d1))) F9
lemma xR:V 698613801 ak 5:=O (G (H (F d1))) F9
lemma qS:a5 aa6 153616424 579076099 ep ju 0x21861 7 [] Lz ak=true:=by decide +kernel
lemma Sr:V aa6 ak 7:=c2 (F (G j7)) (E Sq (E xR (E F9 a4))) qS
lemma Br:V xd ao 7:=O (H (H (F d1))) Sr
lemma xS:V 56706993460 ao 7:=O (I (H (F d1))) Br
lemma xT:V 851971250 ao 7:=O (F (H (F d1))) Br
lemma qT:a5 rb 5368776000 17179889664 sh 0 0 4 [] Ma U=true:=by decide +kernel
lemma L1:a7 rb 4:=g8 (G (H j7)) a4 qT
lemma Ss:a7 ai1 4:=a8 (O (G (I (F d1))) (Z L1))
lemma qU:a5 xe 5519706432 43553653248 dh 2080 2209 7 [] Mb af=true:=by decide +kernel
lemma Su:V xe af 7:=c2 (H (H j7)) (E y6 (E (X 4031 Ss) a4)) qU
lemma T1:V vd ag 7:=O (H (I (F d1))) Su
lemma Sv:V af3 ao 7:=O (I (I (F d1))) T1
lemma xU:V 23997187456 ao 7:=O (F (I (F d1))) Sv
lemma C5:V nx ao 5:=O (G (F (F d1))) y6
lemma xV:V 872418612 ao 5:=O (H (F (F d1))) C5
lemma xW:V 56706993408 ao 5:=O (I (F (F d1))) F9
lemma xX:V 851971200 ao 5:=O (F (F (F d1))) C5
lemma xY:V 13110450 ao 5:=O (G (G (G c0))) C5
lemma xZ:V 9963942 ao 5:=O (H (G (G c0))) C5
lemma yA:V 374867328 ao 5:=O (I (G (G c0))) C5
lemma qV:a5 ac7 6711414176 uk cd cp 0x9249249249228a28a2 10 [] Mc ao=true:=by decide +kernel
lemma yB:V ac7 ao 10:=c2 (I (H j7)) (E Br (E xS (E xT (E Sv (E xU (E xV (E xW (E xX (E C5 (E xY (E xZ (E yA a4)))))))))))) qV
abbrev Lo:=g1 b2 ef Md ao
abbrev qE:=o7 b2 ef fh cb fw
abbrev xH:List e7:=[⟨0,Nat.sub 0x23965965 (d6 Lo),Lo⟩]
lemma qW:xH.all (qE 14)=true:=by decide +kernel
lemma yC:a2 b2 ao 14 ao:=x5 (F (H j7)) (E xO (E Sn (E xP (E So (E yB a4))))) qW
lemma qX:a5 pw 1073741856 34368389121 255 0 0 4 [] Me aj=true:=by decide +kernel
lemma L2:V pw aj 4:=c2 (G (I j7)) a4 qX
lemma qY:a5 ea ak8 34368389123 kp 2080 2145 6 [] Mf aj=true:=by decide +kernel
lemma T3:V ea aj 6:=c2 (H (I j7)) (E C6 (E L2 a4)) qY
lemma Bs:V lf al 6:=O (F (G (G c0))) T3
lemma i1:V dr ah 6:=O (G (H (G c0))) Bs
lemma L3:V fk ah 6:=O (H (H (G c0))) i1
lemma T4:V ur ah 6:=O (I (H (G c0))) i1
lemma G0:V fj ah 6:=O (F (H (G c0))) T4
lemma qZ:a5 gy 4294967328 51539607572 255 0 0 4 [] Mg ap=true:=by decide +kernel
lemma L4:V gy ap 4:=c2 (I (I j7)) a4 qZ
lemma q0:V du ai 4:=O (G (I (G c0))) L4
lemma n0:V du ah 4:=O (H (I (G c0))) q0
lemma T5:V me ag 4:=O (I (I (G c0))) n0
lemma L5:V me ai 4:=O (F (I (G c0))) T5
lemma v8:V lh ah 4:=O (G (F (G c0))) L5
lemma L7:V gy ah 4:=O (H (F (G c0))) v8
lemma n1:a7 ii 3:=a8 (O (I (F (G c0))) (Z B1))
lemma rA:a5 uz 4295098400 34963734532 32767 0 0 4 [] Mh ah=true:=by decide +kernel
lemma Bt:V uz ah 4:=c2 (F (I j7)) a4 rA
lemma rG:a5 ug ak3 52143587348 sh 32 34 7 [] Mn bk=true:=by decide +kernel
lemma Bx:V ug bk 7:=c2 (G (F j7)) (E (a1 (F (F (G c0))) n0) a4) rG
lemma fW:a5 en wu ul dh dp 0x208e48e3861 8 [] Iq bk=true:=by decide +kernel
lemma lY:a2 en bk 8 []:=a9 (H (F j7)) (E (a1 (F (F (G c0))) G0) (E (a1 (F (F (G c0))) L3) (E (a1 (F (F (G c0))) n0) (E (a1 (F (F (G c0))) L7) (E (X 3823 n1) (E (a1 (F (F (G c0))) Bt) (E Bx a4))))))) fW
lemma Cc:V xu al 4:=O (G (G (H c0))) L4
lemma rB:a5 ed ak9 8589934594 255 0 0 3 [] Mi U=true:=by decide +kernel
lemma yD:a7 ed 3:=g8 (I (F j7)) a4 rB
lemma rC:a5 xo ak9 25773998098 kp 32 33 5 [] Mj be=true:=by decide +kernel
lemma Sw:V xo be 5:=c2 (F (F j7)) (E (X 3063 yD) a4) rC
lemma Bv:V tp ax 5:=O (H (G (H c0))) Sw
lemma Tz:V am2 ay 5:=O (I (G (H c0))) Bv
lemma Vj:V af4 al 4:=O (F (G (H c0))) L2
lemma hQ:a5 en wu ul dh cz 0x238a38e48e3861 8 [ce] Kc ay=true:=by decide +kernel
lemma oL:a2 en ay 8 [ce]:=a9 (G (G j8)) (E (a1 (I (F (H b7))) L3) (E (a1 (I (F (H b7))) G0) (E (a1 (I (F (H b7))) L7) (E (a1 (I (F (H b7))) n0) (E (X 3835 n1) (E (a1 (I (F (H b7))) Bt) (E (a1 (F (F (H b7))) Cc) (E Tz (E (a1 (F (F (H b7))) Vj) a4))))))))) hQ
set_option maxHeartbeats 0 in
lemma hU:a5 en wu ul dh ei 0x8e48e3861 8 [cm,ce] Kd ah=true:=by decide +kernel
lemma oM:a2 en ah 8 [cm,ce]:=a9 (H (G j8)) (E L3 (E G0 (E L7 (E n0 (E (X 3839 n1) (E Bt a4)))))) hU
lemma lZ:a2 en ah 8 [ce]:=b5 cm (G (H (H c0))) oL (b4 (H (H (H c0))) oM)
lemma mA:a2 en ah 8 []:=b5 ce (I (H (H c0))) lY (b4 (F (H (H c0))) lZ)
lemma G1:V en ah 8:=e3 mA
lemma Bu:V fr aq 8:=O (G (I (H c0))) G1
lemma rD:a5 gr sf ah7 ep 32 34 8 [] Mk ax=true:=by decide +kernel
lemma Sx:V gr ax 8:=c2 (I (G j8)) (E Bv a4) rD
lemma yE:V 61069069880 aF 8:=O (H (I (H c0))) Sx
lemma Sy:V ag2 ak 6:=O (I (I (H c0))) i1
lemma yF:V 47982840576 ak 6:=O (F (I (H c0))) i1
lemma G2:V lj ak 4:=O (G (F (H c0))) L4
lemma Sz:V sp ak 4:=O (H (F (H c0))) L4
lemma y7:a7 ku 3:=a8 (O (I (F (H c0))) (Z q4))
lemma rE:a5 gh ak6 17217880064 kp 32 33 5 [] Ml U=true:=by decide +kernel
lemma C7:a7 gh 5:=g8 (F (G j8)) (E y7 a4) rE
lemma y8:a7 s7 5:=a8 (O (F (F (H c0))) (Z C7))
lemma n2:a7 kl 5:=a8 (O (G (G (I c0))) (Z y8))
lemma y9:a7 rc 5:=a8 (O (H (G (I c0))) (Z n2))
lemma v9:a7 gq 5:=a8 (O (I (G (I c0))) (Z y9))
lemma T6:a7 ke 5:=a8 (O (F (G (I c0))) (Z v9))
lemma Ta:a7 jm 5:=a8 (O (G (H (I c0))) (Z T6))
lemma yG:a7 vo 3:=a8 (O (H (H (I c0))) (Z B1))
lemma jL:V rf aq 4:=O (I (H (I c0))) C6
lemma C8:a7 gf 5:=a8 (O (F (H (I c0))) (Z v9))
lemma jM:a7 jj 5:=a8 (O (G (I (I c0))) (Z C8))
lemma rF:a5 ey ak1 ac4 cq cy vp 10 [] Mm aF=true:=by decide +kernel
lemma Tb:V ey aF 10:=c2 (G (H j8)) (E (a1 (H (I (I c0))) Bu) (E yE (E (a1 (I (I (I c0))) Sy) (E (a1 (I (I (I c0))) yF) (E (a1 (I (I (I c0))) G2) (E (a1 (I (I (I c0))) Sz) (E (X 3551 Ta) (E (X 3551 yG) (E (a1 (H (I (I c0))) jL) (E (X 3551 jM) a4)))))))))) rF
lemma Bw:V ds bh 10:=O (F (I (I c0))) Tb
lemma yH:a2 b2 bh 14 bh:=e8 e6 e9 (G (F (I c0))) Bw
lemma T7:V nv ax 7:=O (H (F (I c0))) Bx
lemma Tc:V lg ah 6:=O (I (F (I c0))) i1
lemma Td:V ai0 an 4:=O (F (F (I c0))) Q6
lemma z3:a7 ie 5:=a8 (O (G (G (F c0))) (Z J2))
lemma rH:a5 gp aj7 ah0 ep fx 0x8a38e1 8 [] Mo bg=true:=by decide +kernel
lemma L8:V gp bg 8:=c2 (H (H j8)) (E (a1 (H (G (F c0))) Tc) (E (a1 (H (G (F c0))) v8) (E (a1 (I (G (F c0))) Td) (E (X 3831 z3) a4)))) rH
lemma rI:a5 af8 7938244608 25875972096 ee 32 32 9 [] Mp bg=true:=by decide +kernel
lemma yI:V af8 bg 9:=c2 (I (H j8)) (E L8 a4) rI
lemma yJ:V sx ax 9:=O (F (G (F c0))) yI
lemma yK:V oq ah 4:=O (G (H (F c0))) u5
lemma yL:a7 oo 3:=a8 (O (H (H (F c0))) (Z n1))
lemma W6:a7 kh 5:=a8 (O (I (H (F c0))) (Z v9))
lemma rJ:a5 ln 7801479168 17280552960 dh fw 0x218638a2 7 [] Mq ah=true:=by decide +kernel
lemma yM:V ln ah 7:=c2 (F (H j8)) (E yK (E u5 (E (X 3839 yL) (E (X 3839 v9) (E (X 3839 W6) a4))))) rJ
lemma q1:V ov af 7:=O (F (H (F c0))) yM
lemma o9:V ix af 4:=O (G (I (F c0))) v8
lemma w1:V o6 af 4:=O (H (I (F c0))) o9
lemma r6:V jg af 4:=O (I (I (F c0))) v8
lemma L9:V ir af 4:=O (F (I (F c0))) Q6
lemma z4:V vh af 4:=O (G (F (F c0))) n6
lemma r7:V km af 4:=O (H (F (F c0))) Fd
lemma G3:V rl af 4:=O (I (F (F c0))) t9
lemma Ef:V tm aN 7:=O (F (F (F c0))) T7
lemma fH:a5 dj kx kt ca cp 0x864924924924924921 9 [] Ib aN=true:=by decide +kernel
lemma kP:a2 dj aN 9 []:=a9 (G (I j8)) (E (a1 (G (G (G a6))) q1) (E (a1 (G (G (G a6))) Aa) (E (a1 (G (G (G a6))) Ac) (E (a1 (G (G (G a6))) m4) (E (a1 (G (G (G a6))) w1) (E (a1 (G (G (G a6))) r6) (E (a1 (G (G (G a6))) Ad) (E (a1 (G (G (G a6))) L9) (E (a1 (G (G (G a6))) z4) (E (a1 (G (G (G a6))) r7) (E (a1 (G (G (G a6))) G3) (E Ef a4)))))))))))) fH
lemma O4:V o0 ao 8:=O (H (G (G a6))) Fe
lemma gW:a5 dj kx kt ca cp 0x824924924924924921 9 [cg] Jq bs=true:=by decide +kernel
lemma nT:a2 dj bs 9 [cg]:=a9 (H (I j8)) (E (a1 (I (G (G a6))) q1) (E (a1 (I (G (G a6))) Aa) (E (a1 (I (G (G a6))) Ac) (E (a1 (I (G (G a6))) m4) (E (a1 (I (G (G a6))) w1) (E (a1 (I (G (G a6))) r6) (E (a1 (I (G (G a6))) Ad) (E (a1 (I (G (G a6))) L9) (E (a1 (I (G (G a6))) z4) (E (a1 (I (G (G a6))) r7) (E (a1 (I (G (G a6))) G3) (E (a1 (F (G (G a6))) O4) a4)))))))))))) gW
set_option maxHeartbeats 0 in
lemma gX:a5 dj kx kt ca ct 0x24924924924924921 9 [4032,cg] Jr af=true:=by decide +kernel
lemma nU:a2 dj af 9 [4032,cg]:=a9 (I (I j8)) (E q1 (E Aa (E Ac (E m4 (E w1 (E r6 (E Ad (E L9 (E z4 (E r7 (E G3 a4))))))))))) gX
lemma kQ:a2 dj af 9 [cg]:=b5 4032 (G (H (G a6))) nT (b4 (H (H (G a6))) nU)
lemma kR:a2 dj af 9 []:=b5 cg (I (H (G a6))) kP (b4 (F (H (G a6))) kQ)
lemma M0:V dj af 9:=e3 kR
lemma By:V dj aj 9:=O (G (I (G a6))) M0
lemma M1:V fm aj 9:=O (H (I (G a6))) By
lemma yN:V vz af 6:=O (I (I (G a6))) i1
lemma rK:a5 fa al1 ad6 dh 32 32 7 [] Mr af=true:=by decide +kernel
lemma G4:V fa af 7:=c2 (F (I j8)) (E t7 a4) rK
lemma z5:V gk af 4:=O (F (I (G a6))) t9
lemma q2:a7 jr 5:=a8 (O (G (F (G a6))) (Z C8))
lemma Bz:a7 104025 5:=a8 (O (H (F (G a6))) (Z q2))
lemma Ca:a7 jh 5:=a8 (O (I (F (G a6))) (Z Bz))
lemma rL:a5 ad1 3507167232 52122882048 cq ei 0x8e49218a0 9 [] Ms af=true:=by decide +kernel
lemma yO:V ad1 af 9:=c2 (G (F j8)) (E K7 (E yN (E G4 (E r6 (E z5 (E (X 4031 Ca) a4)))))) rL
lemma Te:V ac0 aj 9:=O (F (F (G a6))) yO
lemma Tf:V al9 aj 4:=O (G (G (H a6))) s1
lemma yP:V rv ai 4:=O (H (G (H a6))) B4
lemma yQ:V 402654744 aj 4:=O (I (G (H a6))) Q7
lemma yR:V 3640 aj 4:=O (F (G (H a6))) s0
lemma r8:a7 kg 5:=a8 (O (G (H (H a6))) (Z z3))
lemma r9:a7 kf 5:=a8 (O (H (H (H a6))) (Z r8))
lemma Cg:V xr aj 4:=O (I (H (H a6))) G2
lemma rM:a5 dn kn iu cu cy 0x9a59a69a6861863 11 [] Mt ax=true:=by decide +kernel
lemma Tg:V dn ax 11:=c2 (H (F j8)) (E T7 (E yJ (E (a1 (F (H (H a6))) M1) (E (a1 (F (H (H a6))) Te) (E (a1 (F (H (H a6))) Tf) (E (a1 (G (I (H a6))) yP) (E (a1 (F (H (H a6))) yQ) (E (a1 (F (H (H a6))) yR) (E (X 3070 r9) (E (a1 (F (H (H a6))) Cg) a4)))))))))) rM
lemma yS:a2 b2 ax 14 ax:=e8 e6 e9 (H (I (H a6))) Tg
lemma yT:V md bf 7:=O (I (I (H a6))) t6
lemma Th:V ag6 ak 4:=O (F (I (H a6))) G2
lemma T8:V vi ag 4:=O (G (F (H a6))) q5
lemma T9:V oo ai 4:=O (H (F (H a6))) T8
lemma yU:V 15032385550 ak 4:=O (I (F (H a6))) T9
lemma yV:V rh ak 4:=O (F (F (H a6))) s1
lemma rN:a5 an9 ao2 67129344 511 0 0 3 [] Mu au=true:=by decide +kernel
lemma yW:V an9 au 3:=c2 (I (F j8)) a4 rN
lemma yX:V 114716 az 3:=O (G (G (I a6))) yW
lemma rO:a5 kd ak0 ah3 ep fw 0x248e38e3 8 [] Mv az=true:=by decide +kernel
lemma Ti:V kd az 8:=c2 (F (F j8)) (E (a1 (H (G (I a6))) G2) (E (a1 (H (G (I a6))) Th) (E (a1 (H (G (I a6))) yU) (E (a1 (H (G (I a6))) yV) (E yX a4))))) rO
lemma yY:V 28360310810 bf 8:=O (I (G (I a6))) Ti
lemma Cb:V el aj 6:=O (F (G (I a6))) Fi
lemma yZ:V ke ar 6:=O (G (H (I a6))) Cb
lemma rP:a5 jh 285810688 38014976 kp 32 33 6 [] Mw au=true:=by decide +kernel
lemma Tj:V jh au 6:=c2 (G (G j9)) (E (a1 (F (I (G b7))) Q5) a4) rP
lemma zA:V 436209306 bf 6:=O (H (H (I a6))) Tj
lemma U0:V rx aj 4:=O (I (H (I a6))) L2
lemma Tk:V ah6 ar 4:=O (F (H (I a6))) U0
lemma rQ:a5 sy 2550137992 25803358738 ep ju 0x23861 8 [] Mx bf=true:=by decide +kernel
lemma zB:V sy bf 8:=c2 (H (G j9)) (E (a1 (G (I (I a6))) yZ) (E zA (E (a1 (G (I (I a6))) Tk) a4))) rQ
lemma M2:V we ai 4:=O (H (I (I a6))) f0
lemma zC:V 19629343872 ai 4:=O (I (I (I a6))) f0
lemma rR:a5 sx 2552759432 25807553042 ee ei 0x965961862 10 [] My bf=true:=by decide +kernel
lemma zD:V sx bf 10:=c2 (I (G j9)) (E yT (E yY (E zB (E (a1 (F (I (I a6))) M2) (E (a1 (F (I (I a6))) zC) (E (a1 (G (I (I a6))) Tk) a4)))))) rR
lemma rS:a5 dn kn iu cu 32 32 11 [] Mz bf=true:=by decide +kernel
lemma Tl:V dn bf 11:=c2 (F (G j9)) (E zD a4) rS
lemma Tm:V dn bL 11:=O (G (F (I a6))) Tl
lemma zE:a2 dn bL 11 []:=r5 [] Tm
lemma zF:a2 dn ax 11 [ci]:=r5 [ci] Tg
lemma zG:V nv bn 7:=O (H (F (I a6))) T7
lemma Tn:V kc aj 8:=O (I (F (I a6))) K9
lemma To:V re ah 4:=O (F (F (I a6))) u5
lemma U3:V li ah 6:=O (G (G (F a6))) i1
lemma rT:a5 kd ak0 ah3 ep fw 0x218e38e3 8 [] Na ay=true:=by decide +kernel
lemma U1:V kd ay 8:=c2 (G (H j9)) (E (a1 (F (F (H b7))) Cc) (E (a1 (I (F (H b7))) u5) (E (a1 (I (F (H b7))) To) (E (a1 (I (F (H b7))) q5) (E (a1 (I (F (H b7))) U3) a4))))) rT
lemma Tp:V ag5 bn 8:=O (H (G (F a6))) U1
lemma rU:a5 dn kn iu cu fx 0x8628a3 11 [cc,ci] Nb bn=true:=by decide +kernel
lemma zH:a2 dn bn 11 [cc,ci]:=a9 (H (H j9)) (E zG (E (a1 (I (G (F a6))) Tn) (E Tp (E (a1 (I (G (F a6))) M1) a4)))) rU
lemma zI:V yj az 9:=O (F (G (F a6))) Z5
lemma rV:a5 dn kn iu cu 32 33 11 [cf,cc,ci] Nc az=true:=by decide +kernel
lemma zJ:a2 dn az 11 [cf,cc,ci]:=a9 (I (H j9)) (E zI a4) rV
lemma w3:V fl af 6:=O (G (H (F a6))) i1
lemma t0:V kk af 4:=O (H (H (F a6))) n6
lemma w4:V jf af 4:=O (I (H (F a6))) Q6
lemma G5:a7 fl 5:=a8 (O (F (H (F a6))) (Z r8))
lemma j5:a7 ea 5:=a8 (O (G (I (F a6))) (Z G5))
lemma gA:a5 cr fu fb cq cp 0x8639249249249248a2 9 [] Iu aN=true:=by decide +kernel
lemma mH:a2 cr aN 9 []:=a9 (F (H j9)) (E (a1 (G (G (G a6))) p6) (E (a1 (G (G (G a6))) w3) (E (a1 (G (G (G a6))) w1) (E (a1 (G (G (G a6))) m4) (E (a1 (G (G (G a6))) r6) (E (a1 (G (G (G a6))) z5) (E (a1 (G (G (G a6))) r7) (E (a1 (G (G (G a6))) t0) (E (a1 (G (G (G a6))) k8) (E (a1 (G (G (G a6))) w4) (E (X 4023 j5) (E Ef a4)))))))))))) gA
lemma hV:a5 cr fu fb cq cp td 9 [cg] Ke bh=true:=by decide +kernel
lemma oN:a2 cr bh 9 [cg]:=a9 (G (I j9)) (E (a1 (H (I (F a6))) p6) (E (a1 (H (I (F a6))) w3) (E (a1 (H (I (F a6))) w1) (E (a1 (H (I (F a6))) m4) (E (a1 (H (I (F a6))) r6) (E (a1 (H (I (F a6))) z5) (E (a1 (H (I (F a6))) r7) (E (a1 (H (I (F a6))) t0) (E (a1 (H (I (F a6))) k8) (E (a1 (H (I (F a6))) w4) (E (X 4030 j5) (E (a1 (I (I (F a6))) T3) a4)))))))))))) hV
lemma Up:V s8 aq 8:=O (F (I (F a6))) K9
lemma iP:a5 cr fu fb cq cp 0x8239249249249248a2 9 [63,cg] Ky bj=true:=by decide +kernel
lemma pN:a2 cr bj 9 [63,cg]:=a9 (H (I j9)) (E (a1 (G (F (F a6))) p6) (E (a1 (G (F (F a6))) w3) (E (a1 (G (F (F a6))) w1) (E (a1 (G (F (F a6))) m4) (E (a1 (G (F (F a6))) r6) (E (a1 (G (F (F a6))) z5) (E (a1 (G (F (F a6))) r7) (E (a1 (G (F (F a6))) t0) (E (a1 (G (F (F a6))) k8) (E (a1 (G (F (F a6))) w4) (E (X 3999 j5) (E (a1 (H (F (F a6))) Up) a4)))))))))))) iP
lemma Cr:V gv aw 6:=O (I (F (F a6))) Tj
lemma iY:a5 cr fu fb cq cp td 9 [63,cg,ch] Lh aw=true:=by decide +kernel
lemma pX:a2 cr aw 9 [63,cg,ch]:=a9 (I (I j9)) (E (a1 (F (F (F a6))) p6) (E (a1 (F (F (F a6))) w3) (E (a1 (F (F (F a6))) w1) (E (a1 (F (F (F a6))) m4) (E (a1 (F (F (F a6))) r6) (E (a1 (F (F (F a6))) z5) (E (a1 (F (F (F a6))) r7) (E (a1 (F (F (F a6))) t0) (E (a1 (F (F (F a6))) k8) (E (a1 (F (F (F a6))) w4) (E (X 4015 j5) (E Cr a4)))))))))))) iY
lemma iZ:a5 cr fu fb cq ct 0x239249249249248a2 9 [63,cg,ce,ch] Li af=true:=by decide +kernel
lemma pY:a2 cr af 9 [63,cg,ce,ch]:=a9 (F (I j9)) (E p6 (E w3 (E w1 (E m4 (E r6 (E z5 (E r7 (E t0 (E k8 (E w4 (E (X 4031 j5) a4))))))))))) iZ
lemma pO:a2 cr af 9 [63,cg,ch]:=b5 ce (G (G (G b8))) pX (b4 (H (G (G b8))) pY)
lemma oO:a2 cr af 9 [63,cg]:=b5 ch (I (G (G b8))) pN (b4 (F (G (G b8))) pO)
lemma mI:a2 cr af 9 [cg]:=b5 63 (G (H (G b8))) oN (b4 (H (H (G b8))) oO)
lemma mJ:a2 cr af 9 []:=b5 cg (I (H (G a6))) mH (b4 (F (H (G a6))) mI)
lemma Cd:V cr af 9:=e3 mJ
lemma zK:V 63250108090 aj 9:=O (I (H (G b8))) Cd
lemma Tq:V jh ag 6:=O (F (H (G b8))) E2
lemma Tr:V wh ag 7:=O (G (I (G b8))) G4
lemma U2:V zn ag 4:=O (H (I (G b8))) n0
lemma C9:V ia ag 4:=O (I (I (G b8))) p4
lemma Ts:V ku ag 4:=O (F (I (G b8))) T8
lemma Ce:V nj ag 4:=O (G (F (G b8))) n0
lemma M3:V iq ag 4:=O (H (F (G b8))) Z3
lemma Tt:V 9175075 ag 4:=O (I (F (G b8))) o9
lemma Cf:V jg ag 4:=O (F (F (G b8))) n0
lemma Tu:a7 vz 5:=a8 (O (G (G (H b8))) (Z u3))
lemma Cj:V xf ah 6:=O (H (G (H b8))) G0
lemma U9:V mv ah 6:=O (I (G (H b8))) i1
lemma ql:V sp ah 4:=O (F (G (H b8))) n0
lemma qm:V lj ah 4:=O (G (H (H b8))) v8
lemma sF:a5 fr ak2 ac5 dh ei 0x8e38e3861 8 [] Nm ah=true:=by decide +kernel
lemma M9:V fr ah 8:=c2 (G (F j9)) (E Cj (E U9 (E ql (E n0 (E L7 (E qm a4)))))) sF
lemma Wl:V am8 ar 8:=O (H (H (H b8))) M9
lemma fN:a5 ff ao1 yu ca cx aq5 9 [] Ih bc=true:=by decide +kernel
lemma lA:a2 ff bc 9 []:=a9 (H (F j9)) (E (a1 (I (H (H b8))) Tq) (E (a1 (I (H (H b8))) Tr) (E (a1 (I (H (H b8))) U2) (E (a1 (I (H (H b8))) C9) (E (a1 (I (H (H b8))) Ts) (E (a1 (I (H (H b8))) Ce) (E (a1 (I (H (H b8))) M3) (E (a1 (I (H (H b8))) Tt) (E (a1 (I (H (H b8))) Cf) (E (a1 (I (H (H b8))) p5) (E (X 3951 Tu) (E (X 3951 u3) (E (a1 (F (H (H b8))) Wl) a4))))))))))))) fN
set_option maxHeartbeats 0 in
lemma fO:a5 ff ao1 yu ca cp 0x8e3924924924924862 9 [ce] Ii ag=true:=by decide +kernel
lemma lB:a2 ff ag 9 [ce]:=a9 (I (F j9)) (E Tq (E Tr (E U2 (E C9 (E Ts (E Ce (E M3 (E Tt (E Cf (E p5 (E (X 3967 Tu) (E (X 3967 u3) a4)))))))))))) fO
lemma lC:a2 ff ag 9 []:=b5 ce (G (I (H b8))) lA (b4 (F (H (H c0))) lB)
lemma Tv:V ff ag 9:=e3 lC
lemma Tw:V kz ai 9:=O (H (I (H b8))) Tv
lemma Tx:V dc aj 9:=O (I (I (H b8))) Tw
lemma zL:V oc aj 6:=O (F (I (H b8))) Cb
lemma zM:V s2 aj 6:=O (G (F (H b8))) T3
lemma zN:V rv aj 4:=O (H (F (H b8))) n6
lemma zO:V 36507224226 aj 4:=O (I (F (H b8))) t8
lemma zP:V aj1 aj 4:=O (F (F (H b8))) t8
lemma zQ:V 2730 aj 4:=O (G (G (I b8))) s0
lemma zR:V 37077647394 aj 4:=O (H (G (I b8))) U0
lemma Ty:V ai3 aj 4:=O (I (G (I b8))) C6
lemma zS:V aj2 aj 4:=O (F (G (I b8))) t8
abbrev qB:=g1 dn kn Nd aj
abbrev qF:=o7 dn kn iu cu de
abbrev Bn:=m1 cu de St 11 [cf,ck,cc,ci] dn qB
abbrev Bk:=Bn.flatMap (fun s=>m2 dn cu de 10 (true,s))
abbrev Bh:=S8 dn kn iu cu de 10
set_option maxHeartbeats 0 in
lemma eA:(Bk.take 8).all (Bh)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eB:(Bk.drop 8).all (Bh)=true:=by decide +kernel
lemma jC:Bk.all (Bh)=true:=Af eA eB
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rW:Bn.all (qF 11)=true:=Q9 dn kn iu cu de 8 Bn (by decide +kernel) jC
lemma zT:a2 dn aj 11 [cf,ck,cc,ci]:=a9 (F (F j9)) (E Tn (E zK (E M1 (E Tx (E zL (E zM (E zN (E zO (E zP (E zQ (E zR (E U0 (E C6 (E Cg (E Ty (E zS (E t8 (E (X 4094 y8) (E (X 4094 r9) a4))))))))))))))))))) rW
lemma zU:a2 dn aj 11 [cf,cc,ci]:=b5 ck (G (H (I b8))) zJ (b4 (H (H (I b8))) zT)
lemma zV:a2 dn aj 11 [cc,ci]:=b5 cf (I (H (I b8))) zH (b4 (F (H (I b8))) zU)
lemma zW:a2 dn aj 11 [ci]:=b5 cc (G (I (I b8))) zF (b4 (H (I (I b8))) zV)
lemma zX:a2 dn aj 11 []:=b5 ci (I (I (I b8))) zE (b4 (F (I (I b8))) zW)
lemma Ch:V dn aj 11:=e3 zX
lemma zY:a2 b2 az 14 az:=e8 e6 e9 (G (F (I b8))) (a1 (H (F (I b8))) Ch)
lemma zZ:a2 b2 bL 14 bL:=e8 e6 e9 (I (F (I b8))) Tm
lemma rX:a5 dy ob mj cd 32 32 11 [] Nf bz=true:=by decide +kernel
lemma qa:a2 dy bz 11 []:=a9 (G (G k0)) (E Zo a4) rX
lemma qb:V kb ay 7:=O (F (F (I b8))) Q2
lemma qc:V 47983017984 ah 6:=O (G (G (F b8))) T4
lemma w5:a7 kv 5:=a8 (O (H (G (F b8))) (Z y9))
lemma rY:a5 eh sf ah8 sh 0 0 5 [] Ng U=true:=by decide +kernel
lemma M4:a7 eh 5:=g8 (H (G k0)) a4 rY
lemma G6:a7 lq 5:=a8 (O (I (G (F b8))) (Z M4))
lemma w6:a7 kw 5:=a8 (O (F (G (F b8))) (Z G6))
lemma z6:a7 ma 5:=a8 (O (G (H (F b8))) (Z w6))
lemma z7:a7 ow 5:=a8 (O (H (H (F b8))) (Z z6))
lemma z8:a7 md 5:=a8 (O (I (H (F b8))) (Z z7))
lemma M5:a7 wc 5:=a8 (O (F (H (F b8))) (Z y9))
lemma U4:a7 ze 5:=a8 (O (G (I (F b8))) (Z v9))
lemma z9:a7 lz 5:=a8 (O (H (I (F b8))) (Z Bz))
lemma U5:a7 yz 4:=a8 (O (I (I (F b8))) (Z L1))
lemma Ci:a7 aa4 4:=a8 (O (F (I (F b8))) (Z U5))
lemma M6:a7 s9 4:=a8 (O (G (F (F b8))) (Z Ci))
lemma rZ:a5 jo 3640657088 25803358720 ox 2080 2144 6 [] Nh U=true:=by decide +kernel
lemma D0:a7 jo 6:=g8 (I (G k0)) (E T6 (E M6 a4)) rZ
lemma M7:a7 s5 6:=a8 (O (H (F (F b8))) (Z D0))
lemma G7:a7 yp 6:=a8 (O (I (F (F b8))) (Z M7))
lemma G8:a7 tn 6:=a8 (O (F (F (F b8))) (Z G7))
lemma U6:a7 yy 6:=a8 (O (G (G (G b9))) (Z G8))
lemma D1:a7 wr 6:=a8 (O (H (G (G b9))) (Z G8))
lemma qd:a7 eg 3:=a8 (O (I (G (G b9))) (Z Sp))
lemma sB:a5 s4 6442524672 17179885590 kp 32 32 4 [] Ni U=true:=by decide +kernel
lemma U7:a7 s4 4:=g8 (F (G k0)) (E qd a4) sB
lemma D2:a7 sc 4:=a8 (O (F (G (G b9))) (Z U7))
lemma O2:V gi ai 4:=O (G (H (G b9))) p4
lemma fU:a5 ew pt ri cw cy vq 8 [] Io ai=true:=by decide +kernel
lemma lS:a2 ew ai 8 []:=a9 (G (H k0)) (E (X 3071 w5) (E (X 3071 z8) (E (X 3071 M5) (E (X 3071 U4) (E (X 3071 z9) (E (X 3071 U6) (E (X 3071 D1) (E (X 3071 D2) (E Q5 (E O2 a4)))))))))) fU
lemma hO:a5 ew pt ri cw cy vq 8 [cc] Kb ag=true:=by decide +kernel
lemma oJ:a2 ew ag 8 [cc]:=a9 (H (H k0)) (E (X 3967 w5) (E (X 3967 z8) (E (X 3967 M5) (E (X 3967 U4) (E (X 3967 z9) (E (X 3967 U6) (E (X 3967 D1) (E (X 3967 D2) (E p4 (E C9 a4)))))))))) hO
lemma W3:V yn ak 8:=O (H (H (G b9))) K7
lemma Vn:V nl ak 8:=O (I (H (G b9))) W3
lemma iQ:a5 ew pt ri cw cz 0x1f8e18628a28a2 8 [cf,cc] Kz ak=true:=by decide +kernel
lemma pP:a2 ew ak 8 [cf,cc]:=a9 (I (H k0)) (E (X 3583 w5) (E (X 3583 z8) (E (X 3583 M5) (E (X 3583 U4) (E (X 3583 z9) (E (X 3583 U6) (E (X 3583 D1) (E (X 3583 D2) (E Vn a4))))))))) iQ
lemma iR:a5 ew pt ri cw dm 0x8e18628a28a2 8 [cf,ck,cc] La U=true:=by decide +kernel
lemma pQ:a2 ew U 8 [cf,ck,cc]:=a9 (F (H k0)) (E (Z w5) (E (Z z8) (E (Z M5) (E (Z U4) (E (Z z9) (E (Z U6) (E (Z D1) (E (Z D2) a4)))))))) iR
lemma oK:a2 ew U 8 [cf,cc]:=b5 ck (F (H (G b9))) pP (b4 (G (I (G b9))) pQ)
lemma lT:a2 ew U 8 [cc]:=b5 cf (H (I (G b9))) oJ (b4 (I (I (G b9))) oK)
lemma lU:a2 ew U 8 []:=b5 cc (F (I (G b9))) lS (b4 (G (F (G b9))) lT)
lemma G9:a7 ew 8:=a8 (e3 lU)
lemma D3:a7 tv 8:=a8 (O (H (F (G b9))) (Z G9))
lemma H0:a7 wj 8:=a8 (O (I (F (G b9))) (Z D3))
lemma M8:a7 tw 8:=a8 (O (F (F (G b9))) (Z H0))
lemma U8:V tu ah 4:=O (G (G (H b9))) x4
lemma sC:a5 dy ob mj cd cy 0x9a59a68a49228e3 11 [] Nj ay=true:=by decide +kernel
lemma qe:V dy ay 11:=c2 (G (I k0)) (E qb (E Q2 (E (a1 (I (F (H b7))) G1) (E (a1 (I (F (H b7))) qc) (E (a1 (I (F (H b7))) U3) (E (X 3835 M8) (E (a1 (I (F (H b7))) q5) (E (a1 (I (F (H b7))) U8) (E Tz (E (a1 (I (F (H b7))) Ll) a4)))))))))) sC
lemma qf:a2 dy ay 11 [4032]:=r5 [4032] qe
lemma qg:a7 738380544 5:=a8 (O (H (G (H b9))) (Z n2))
lemma Ck:a7 aa5 5:=a8 (O (I (G (H b9))) (Z n2))
lemma V4:V pd ah 7:=O (F (G (H b9))) q1
lemma jJ:V vo ar 4:=O (G (H (H b9))) T2
lemma Ud:V an4 ah 4:=O (H (H (H b9))) Q7
lemma sD:a5 dy ob mj cd cz 0x269a39658a48a3 11 [4032,cm] Nk bk=true:=by decide +kernel
lemma qh:a2 dy bk 11 [4032,cm]:=a9 (H (I k0)) (E Fa (E (a1 (F (F (G c0))) G1) (E (a1 (F (F (G c0))) Cj) (E (X 3823 M8) (E (X 3823 qg) (E (X 3823 Ck) (E (a1 (F (F (G c0))) V4) (E (a1 (I (H (H b9))) jJ) (E (a1 (F (F (G c0))) Ud) a4))))))))) sD
lemma qi:V 2860 aj 4:=O (F (H (H b9))) s0
lemma H1:a7 gv 5:=a8 (O (G (I (H b9))) (Z C7))
lemma qj:a7 469763868 5:=a8 (O (H (I (H b9))) (Z H1))
lemma Cl:a7 116508 5:=a8 (O (I (I (H b9))) (Z Bz))
lemma jK:V 12884902668 aj 4:=O (F (I (H b9))) C6
lemma sE:a5 dy ob mj cd cz 0x268e59668a48a3 11 [4032,cm,ce] Nl bq=true:=by decide +kernel
lemma qk:a2 dy bq 11 [4032,cm,ce]:=a9 (I (I k0)) (E Z7 (E (a1 (G (F (H b9))) G1) (E (a1 (G (F (H b9))) U9) (E (X 3838 M8) (E (a1 (H (F (H b9))) qi) (E (X 3838 qj) (E (X 3838 Cl) (E (a1 (G (F (H b9))) V4) (E (a1 (H (F (H b9))) jK) a4))))))))) sE
lemma Cm:V kb ah 6:=O (I (F (H b9))) x1
lemma Ua:V jj ah 6:=O (F (F (H b9))) x1
lemma Cn:V xk ah 4:=O (G (G (I b9))) Zm
lemma sG:a5 uh 4295167264 51539623956 dh ju 0x228a0 7 [] Nn ah=true:=by decide +kernel
lemma Co:V uh ah 7:=c2 (F (I k0)) (E L3 (E Cn (E B3 a4))) sG
lemma Cp:V xg ah 4:=O (H (G (I b9))) q5
lemma Ub:V 2860 ah 4:=O (I (G (I b9))) t8
lemma sH:a5 sj 4295200040 60129559060 ca dm 0x9249218a28a2 9 [] No ah=true:=by decide +kernel
lemma V0:V sj ah 9:=c2 (G (F k0)) (E Cm (E Ua (E x1 (E U3 (E Co (E Cp (E Ub (E U8 a4)))))))) sH
lemma qn:V 65431392000 ah 9:=O (F (G (I b9))) V0
lemma Uc:V jm ah 6:=O (G (H (I b9))) x1
lemma A0:a7 ec 5:=a8 (O (H (H (I b9))) (Z C7))
lemma N0:a7 lg 5:=a8 (O (I (H (I b9))) (Z z3))
lemma qo:a7 15270936576 5:=a8 (O (F (H (I b9))) (Z v9))
lemma sI:a5 gp aj7 ah0 ep fx 0x861861 7 [] Np U=true:=by decide +kernel
lemma N1:a7 gp 7:=g8 (H (F k0)) (E A0 (E N0 (E qo (E z3 a4)))) sI
lemma V1:a7 uf 7:=a8 (O (G (I (I b9))) (Z N1))
lemma V2:a7 uq 7:=a8 (O (H (I (I b9))) (Z V1))
lemma n3:a7 ib 7:=a8 (O (I (I (I b9))) (Z V2))
lemma A3:a7 mx 7:=a8 (O (F (I (I b9))) (Z n3))
lemma V3:a7 vj 7:=a8 (O (G (F (I b9))) (Z A3))
lemma Cq:a7 xm 7:=a8 (O (H (F (I b9))) (Z V3))
lemma qp:V 183040 ah 4:=O (I (F (I b9))) u5
lemma Ue:V ah5 ah 4:=O (F (F (I b9))) B3
set_option maxHeartbeats 0 in
lemma sJ:a5 dy ob mj cd dg ai4 11 [63,4032,cm,ce] Nq ah=true:=by decide +kernel
lemma qq:a2 dy ah 11 [63,4032,cm,ce]:=a9 (I (F k0)) (E G1 (E M9 (E qn (E V0 (E Cm (E Uc (E U9 (E Cj (E (X 3839 Cq) (E V4 (E U8 (E q5 (E qp (E Ud (E Ub (E Ue (E Cn (E Cp a4)))))))))))))))))) sJ
lemma qr:a2 dy ah 11 [4032,cm,ce]:=b5 63 (G (G (F b9))) qk (b4 (H (G (F b9))) qq)
lemma qs:a2 dy ah 11 [4032,cm]:=b5 ce (I (H (H c0))) qh (b4 (I (G (F b9))) qr)
lemma qt:a2 dy ah 11 [4032]:=b5 cm (G (H (H c0))) qf (b4 (F (G (F b9))) qs)
lemma qu:a2 dy ah 11 []:=b5 4032 (G (H (F b9))) qa (b4 (H (H (F b9))) qt)
lemma N2:V dy ah 11:=e3 qu
lemma qv:a2 b2 bq 14 bq:=e8 e6 e9 (I (H (F b9))) (a1 (G (F (H b9))) N2)
lemma qw:a2 b2 bn 14 bn:=e8 e6 e9 (F (H (F b9))) (a1 (I (G (F a6))) Ch)
lemma sK:a5 jw 2552999080 iu zi 32 32 12 [] Nr aj=true:=by decide +kernel
lemma qx:a2 jw aj 12 []:=a9 (F (F k0)) (E Ch a4) sK
lemma Uf:V jw aj 12:=e3 qx
lemma qy:a2 b2 aj 14 aj:=e8 e6 e9 (G (I (F b9))) Uf
lemma qz:V eh aw 7:=O (H (I (F b9))) t6
lemma Ug:V rg aw 7:=O (I (I (F b9))) t6
lemma sL:a5 ll 1493270536 25769807889 dh ju 0x238e3 8 [] Ns aw=true:=by decide +kernel
lemma Uh:V ll aw 8:=c2 (G (G k3)) (E (a1 (F (F (F a6))) x2) (E (a1 (F (F (F a6))) k8) (E (a1 (F (F (F a6))) n5) a4))) sL
lemma Ln:V os ar 4:=O (F (I (F b9))) B3
lemma sM:a5 eb og mz ca dp 0x259658e18a2 10 [] Nt aw=true:=by decide +kernel
lemma V5:V eb aw 10:=c2 (H (G k3)) (E qz (E Ug (E Uh (E Cr (E (a1 (F (F (F a6))) J3) (E (a1 (F (F (F a6))) x2) (E (a1 (G (F (F b9))) Ln) a4))))))) sM
lemma sN:a5 ek oe ml cd 32 32 11 [] Nu aw=true:=by decide +kernel
lemma q10:a2 ek aw 11 []:=a9 (I (G k3)) (E V5 a4) sN
lemma sO:a5 s2 2147484808 25769804306 kp ju aj3 7 [] Nv az=true:=by decide +kernel
lemma q11:V s2 az 7:=c2 (F (G k3)) (E (a1 (H (G (I a6))) Th) (E (a1 (H (F (I b8))) Cg) (E (a1 (H (F (I b8))) Ty) a4))) sO
lemma Ui:V lm bj 7:=O (H (F (F b9))) q11
lemma Uj:V ac2 bj 8:=O (I (F (F b9))) Ti
lemma D4:a7 ny 7:=a8 (O (F (F (F b9))) (Z A3))
lemma H2:a7 pu 7:=a8 (O (G (G (G b3))) (Z D4))
lemma N3:V jz ag 4:=O (H (G (G b3))) n0
lemma H3:V pv ag 4:=O (I (G (G b3))) p5
lemma V6:V ui ag 4:=O (F (G (G b3))) n0
lemma H4:V gu ag 4:=O (G (H (G b3))) p4
lemma Cs:V os ag 4:=O (H (H (G b3))) u5
lemma N4:V im ag 4:=O (I (H (G b3))) t9
lemma p0:a7 ja 5:=a8 (O (F (H (G b3))) (Z J2))
lemma q1g:a7 tp 4:=a8 (O (G (I (G b3))) (Z D2))
lemma H5:a7 rd 4:=a8 (O (H (I (G b3))) (Z U7))
lemma q1h:a7 20401172499 4:=a8 (O (I (I (G b3))) (Z U7))
lemma sT:a5 gr sf ah7 ep fx 0x861860 6 [] Oa U=true:=by decide +kernel
lemma A4:a7 gr 6:=g8 (G (H k3)) (E M4 (E q1g (E H5 (E q1h a4)))) sT
lemma N5:V iw aj 8:=O (F (I (G b3))) Bu
lemma eY:a5 ds se pj cq cp tf 9 [] Hs bn=true:=by decide +kernel
lemma jX:a2 ds bn 9 []:=a9 (H (H k3)) (E (X 3966 H2) (E (a1 (G (F (G b3))) N3) (E (a1 (G (F (G b3))) H3) (E (a1 (G (F (G b3))) V6) (E (a1 (G (F (G b3))) H4) (E (a1 (G (F (G b3))) M3) (E (a1 (G (F (G b3))) Cs) (E (a1 (G (F (G b3))) N4) (E (X 3966 u3) (E (X 3966 p0) (E (X 3966 A4) (E (a1 (I (G (F a6))) N5) a4)))))))))))) eY
lemma gR:a5 ds se pj cq cp tf 9 [63] Jl bp=true:=by decide +kernel
lemma nN:a2 ds bp 9 [63]:=a9 (I (H k3)) (E (X 3963 H2) (E (a1 (H (F (G b3))) N3) (E (a1 (H (F (G b3))) H3) (E (a1 (H (F (G b3))) V6) (E (a1 (H (F (G b3))) H4) (E (a1 (H (F (G b3))) M3) (E (a1 (H (F (G b3))) Cs) (E (a1 (H (F (G b3))) N4) (E (X 3963 u3) (E (X 3963 p0) (E (X 3963 A4) (E (a1 (I (F (G b3))) Ae) a4)))))))))))) gR
set_option maxHeartbeats 0 in
lemma gS:a5 ds se pj cq ct 0x228e3924924924921 9 [63,cm] Jm ag=true:=by decide +kernel
lemma nO:a2 ds ag 9 [63,cm]:=a9 (F (H k3)) (E (X 3967 H2) (E N3 (E H3 (E V6 (E H4 (E M3 (E Cs (E N4 (E (X 3967 u3) (E (X 3967 p0) (E (X 3967 A4) a4))))))))))) gS
lemma jY:a2 ds ag 9 [63]:=b5 cm (F (F (G b3))) nN (b4 (G (G (H b3))) nO)
lemma jZ:a2 ds ag 9 []:=b5 63 (H (G (H b3))) jX (b4 (I (G (H b3))) jY)
lemma q12:V ds ag 9:=e3 jZ
lemma Uk:V cr ar 9:=O (F (G (H b3))) q12
lemma q13:a2 cr ar 9 []:=r5 [] Uk
lemma sP:a5 ey ak1 ac4 cq ei 0x9248628a0 9 [] Nw ah=true:=by decide +kernel
lemma q14:V ey ah 9:=c2 (G (I k3)) (E M9 (E Ua (E Uc (E V4 (E Cn (E Ue a4)))))) sP
lemma q15:V cr aj 9:=O (G (H (H b3))) q14
lemma q16:a2 cr aj 9 [ce]:=r5 [ce] q15
lemma Ul:V cr an 9:=O (H (H (H b3))) Uk
lemma q17:a2 cr an 9 [63,ce]:=r5 [63,ce] Ul
lemma Um:V af6 ap 8:=O (I (H (H b3))) N5
lemma sQ:a5 cr fu fb cq 32 32 9 [] Nx ap=true:=by decide +kernel
lemma q18:V cr ap 9:=c2 (H (I k3)) (E Um a4) sQ
lemma q19:a2 cr ap 9 [63,cg,ce]:=r5 [63,cg,ce] q18
lemma Un:V cr ag 9:=O (F (H (H b3))) Cd
lemma q1a:a2 cr ag 9 [63,cg,ce,ci]:=r5 [63,cg,ce,ci] Un
lemma q1b:a2 cr af 9 [63,cg,ce,cf,ci]:=r5 [63,cg,ce,cf,ci] Cd
lemma Uo:V am6 ak 8:=O (G (I (H b3))) Fh
lemma q1c:V s8 ak 8:=O (H (I (H b3))) Uo
lemma sR:a5 cr fu fb cq 32 32 9 [] Ny ak=true:=by decide +kernel
lemma q1d:V cr ak 9:=c2 (I (I k3)) (E q1c a4) sR
lemma q1e:a2 cr ak 9 [63,cg,ce,cn,cf,ci]:=r5 [63,cg,ce,cn,cf,ci] q1d
lemma sS:a5 cr fu fb cq 32 32 9 [63,cg,ce,cn,cf,ck,ci] Nz aq=true:=by decide +kernel
lemma q1f:a2 cr aq 9 [63,cg,ce,cn,cf,ck,ci]:=a9 (F (I k3)) (E Up a4) sS
lemma Ct:a7 xh 7:=a8 (O (I (I (H b3))) (Z V2))
lemma Uq:a7 lc 7:=a8 (O (F (I (H b3))) (Z Ct))
lemma D5:a7 jk 5:=a8 (O (G (F (H b3))) (Z G5))
lemma N6:a7 ta 5:=a8 (O (H (F (H b3))) (Z q2))
lemma Cu:a7 pl 6:=a8 (O (I (F (H b3))) (Z A4))
lemma Cv:a7 xi 4:=a8 (O (F (F (H b3))) (Z D2))
lemma V7:a7 va 4:=a8 (O (G (G (I b3))) (Z Cv))
lemma q1i:a7 ut 4:=a8 (O (H (G (I b3))) (Z V7))
set_option maxHeartbeats 0 in
lemma sU:a5 cr fu fb cq cp 0x9249228e38e38e3861 9 [63,cg,ce,ch,cn,cf,ck,ci] Ob U=true:=by decide +kernel
lemma q1j:a2 cr U 9 [63,cg,ce,ch,cn,cf,ck,ci]:=a9 (G (F k3)) (E (Z Ct) (E (Z Uq) (E (Z D5) (E (Z p0) (E (Z G5) (E (Z H1) (E (Z G6) (E (Z N6) (E (Z Cu) (E (Z q1i) (E (Z Cv) (E (Z V7) a4)))))))))))) sU
lemma q1k:a2 cr U 9 [63,cg,ce,cn,cf,ck,ci]:=b5 ch (I (G (I b3))) q1f (b4 (F (G (I b3))) q1j)
lemma q1l:a2 cr U 9 [63,cg,ce,cn,cf,ci]:=b5 ck (F (H (G b9))) q1e (b4 (G (H (I b3))) q1k)
lemma q1m:a2 cr U 9 [63,cg,ce,cf,ci]:=b5 cn (H (H (I b3))) q1b (b4 (I (H (I b3))) q1l)
lemma q1n:a2 cr U 9 [63,cg,ce,ci]:=b5 cf (H (I (G b9))) q1a (b4 (F (H (I b3))) q1m)
lemma q1o:a2 cr U 9 [63,cg,ce]:=b5 ci (G (I (I b3))) q19 (b4 (H (I (I b3))) q1n)
lemma q1p:a2 cr U 9 [63,ce]:=b5 cg (I (I (I b3))) q17 (b4 (F (I (I b3))) q1o)
lemma q1q:a2 cr U 9 [ce]:=b5 63 (G (F (I b3))) q16 (b4 (H (F (I b3))) q1p)
lemma q1r:a2 cr U 9 []:=b5 ce (I (F (I b3))) q13 (b4 (F (H (H c0))) q1q)
lemma V8:a7 cr 9:=a8 (e3 q1r)
lemma V9:a7 ds 9:=a8 (O (F (F (I b3))) (Z V8))
lemma sV:a5 ek oe ml cd fx 0x8628a3 11 [ce] Oc bj=true:=by decide +kernel
lemma q1s:a2 ek bj 11 [ce]:=a9 (H (F k3)) (E Ui (E Uj (E (a1 (G (F (F a6))) K8) (E (X 3999 V9) a4)))) sV
lemma sW:a5 ek oe ml cd 32 32 11 [ce,ch] Od bh=true:=by decide +kernel
lemma q1t:a2 ek bh 11 [ce,ch]:=a9 (I (F k3)) (E Bw a4) sW
lemma q1u:V mr bd 7:=O (G (G (F b3))) Q2
lemma Cw:V xn bd 8:=O (H (G (F b3))) U1
lemma q1v:V 54761041971 bd 8:=O (I (G (F b3))) Cw
lemma q1w:V 855846963 bd 8:=O (F (G (F b3))) U1
lemma Ur:a7 su 5:=a8 (O (G (H (F b3))) (Z C8))
lemma sX:a5 ek oe ml cd dp 0x259668a28a3 11 [63,ce,ch] Oe bd=true:=by decide +kernel
lemma q1x:a2 ek bd 11 [63,ce,ch]:=a9 (F (F k3)) (E q1u (E Cw (E q1v (E q1w (E (a1 (H (H (F b3))) n6) (E (X 4027 q2) (E (X 4027 Ur) a4))))))) sX
lemma Cx:a7 rf 3:=a8 (O (I (H (F b3))) (Z n1))
lemma sY:a5 fr ak2 ac5 dh ju 0x238a2 7 [] Of ak=true:=by decide +kernel
lemma Us:V fr ak 7:=c2 (G (G k4)) (E G2 (E Sz (E (X 3583 Cx) a4))) sY
lemma W0:V iv af 7:=O (F (H (F b3))) Us
lemma N7:V iw af 7:=O (G (I (F b3))) W0
lemma H6:V pn af 4:=O (H (I (F b3))) q5
lemma A5:V my af 4:=O (I (I (F b3))) v8
lemma fR:a5 ga sd ph ee cz wo 9 [] Il bj=true:=by decide +kernel
lemma lJ:a2 ga bj 9 []:=a9 (H (G k4)) (E (a1 (G (F (F a6))) p6) (E (a1 (G (F (F a6))) N7) (E (a1 (G (F (F a6))) o9) (E (a1 (G (F (F a6))) H6) (E (a1 (G (F (F a6))) m4) (E (a1 (G (F (F a6))) A5) (E (a1 (G (F (F a6))) k8) (E (X 3999 H5) (E Uj a4))))))))) fR
lemma hE:a5 ga sd ph ee cy 0x922924924924862 9 [ch] Jw aw=true:=by decide +kernel
lemma oB:a2 ga aw 9 [ch]:=a9 (I (G k4)) (E (a1 (F (F (F a6))) p6) (E (a1 (F (F (F a6))) N7) (E (a1 (F (F (F a6))) o9) (E (a1 (F (F (F a6))) H6) (E (a1 (F (F (F a6))) m4) (E (a1 (F (F (F a6))) A5) (E (a1 (F (F (F a6))) k8) (E (X 4015 H5) (E Cr (E (a1 (G (F (F b9))) Ln) a4)))))))))) hE
lemma iK:a5 ga sd ph ee cz wo 9 [ce,ch] Kt bh=true:=by decide +kernel
lemma pH:a2 ga bh 9 [ce,ch]:=a9 (F (G k4)) (E (a1 (H (I (F a6))) p6) (E (a1 (H (I (F a6))) N7) (E (a1 (H (I (F a6))) o9) (E (a1 (H (I (F a6))) H6) (E (a1 (H (I (F a6))) m4) (E (a1 (H (I (F a6))) A5) (E (a1 (H (I (F a6))) k8) (E (X 4030 H5) (E (a1 (I (I (F a6))) N5) a4))))))))) iK
set_option maxHeartbeats 0 in
lemma iL:a5 ga sd ph ee dm 0x924924924862 9 [63,ce,ch] Ku af=true:=by decide +kernel
lemma pI:a2 ga af 9 [63,ce,ch]:=a9 (G (H k4)) (E p6 (E N7 (E o9 (E H6 (E m4 (E A5 (E k8 (E (X 4031 H5) a4)))))))) iL
lemma oC:a2 ga af 9 [ce,ch]:=b5 63 (G (H (G b8))) pH (b4 (F (I (F b3))) pI)
lemma lK:a2 ga af 9 [ch]:=b5 ce (G (G (G b8))) oB (b4 (G (F (F b3))) oC)
lemma lL:a2 ga af 9 []:=b5 ch (I (G (G b8))) lJ (b4 (H (F (F b3))) lK)
lemma q1y:V ga af 9:=e3 lL
lemma q1z:V 62159818809 af 9:=O (I (F (F b3))) V0
lemma N8:V lm af 6:=O (F (F (F b3))) i1
lemma N9:V ic af 7:=O (G (G (G c7))) Co
lemma W1:V ll af 7:=O (H (G (G c7))) N9
lemma H7:V nm af 4:=O (I (G (G c7))) x4
lemma D6:V jd af 4:=O (F (G (G c7))) u5
lemma fG:a5 eb og mz ca cs rk 9 [] Ia bd=true:=by decide +kernel
lemma kM:a2 eb bd 9 []:=a9 (H (H k4)) (E (a1 (H (H (F b3))) N8) (E (a1 (H (H (F b3))) W1) (E (a1 (H (H (F b3))) x2) (E (a1 (H (H (F b3))) H7) (E (a1 (H (H (F b3))) k8) (E (a1 (H (H (F b3))) D6) (E (a1 (H (H (F b3))) A5) (E (a1 (H (H (F b3))) n5) (E (a1 (H (H (F b3))) J3) (E (a1 (H (H (F b3))) C4) (E (a1 (H (H (F b3))) D7) (E (X 4027 q2) (E (X 4027 A4) (E Cw a4)))))))))))))) fG
lemma gV:a5 eb og mz ca cs rk 9 [cm] Jp aw=true:=by decide +kernel
lemma nR:a2 eb aw 9 [cm]:=a9 (I (H k4)) (E (a1 (F (F (F a6))) N8) (E (a1 (F (F (F a6))) W1) (E (a1 (F (F (F a6))) x2) (E (a1 (F (F (F a6))) H7) (E (a1 (F (F (F a6))) k8) (E (a1 (F (F (F a6))) D6) (E (a1 (F (F (F a6))) A5) (E (a1 (F (F (F a6))) n5) (E (a1 (F (F (F a6))) J3) (E (a1 (F (F (F a6))) C4) (E (a1 (F (F (F a6))) D7) (E (X 4015 q2) (E (X 4015 A4) (E Uh a4)))))))))))))) gV
lemma iD:a5 eb og mz ca cs ap4 9 [cm,ce] Km bj=true:=by decide +kernel
lemma oZ:a2 eb bj 9 [cm,ce]:=a9 (F (H k4)) (E (a1 (G (F (F a6))) N8) (E (a1 (G (F (F a6))) W1) (E (a1 (G (F (F a6))) x2) (E (a1 (G (F (F a6))) H7) (E (a1 (G (F (F a6))) k8) (E (a1 (G (F (F a6))) D6) (E (a1 (G (F (F a6))) A5) (E (a1 (G (F (F a6))) n5) (E (a1 (G (F (F a6))) J3) (E (a1 (G (F (F a6))) C4) (E (a1 (G (F (F a6))) D7) (E (X 3999 q2) (E (X 3999 A4) (E Ui a4)))))))))))))) iD
set_option maxHeartbeats 0 in
lemma iE:a5 eb og mz ca cx aq2 9 [cm,ce,ch] Kn af=true:=by decide +kernel
lemma pA:a2 eb af 9 [cm,ce,ch]:=a9 (G (I k4)) (E N8 (E W1 (E x2 (E H7 (E k8 (E D6 (E A5 (E n5 (E J3 (E C4 (E D7 (E (X 4031 q2) (E (X 4031 A4) a4))))))))))))) iE
lemma nS:a2 eb af 9 [cm,ce]:=b5 ch (I (G (G b8))) oZ (b4 (G (H (G c7))) pA)
lemma kN:a2 eb af 9 [cm]:=b5 ce (G (G (G b8))) nR (b4 (H (H (G c7))) nS)
lemma kO:a2 eb af 9 []:=b5 cm (I (H (G c7))) kM (b4 (F (H (G c7))) kN)
lemma Ut:V eb af 9:=e3 kO
lemma H8:V ka af 6:=O (G (I (G c7))) i1
lemma Uu:V jt af 6:=O (H (I (G c7))) H8
lemma Uv:V mr af 6:=O (I (I (G c7))) t7
lemma Uw:V s3 af 4:=O (F (I (G c7))) q5
lemma q1A:V 44023582720 af 4:=O (G (F (G c7))) Uw
set_option maxHeartbeats 0 in
lemma sZ:a5 ek oe ml cd al4 al3 11 [63,cm,ce,ch] Og af=true:=by decide +kernel
lemma q1B:a2 ek af 11 [63,cm,ce,ch]:=a9 (H (I k4)) (E K8 (E K7 (E q1y (E q1z (E Ut (E Uu (E Uv (E H8 (E N8 (E n6 (E m4 (E q1A (E Ux (E H6 (E o9 (E D6 a4)))))))))))))))) sZ
lemma q1C:a2 ek af 11 [63,ce,ch]:=b5 cm (I (H (G c7))) q1x (b4 (H (F (G c7))) q1B)
lemma q1D:a2 ek af 11 [ce,ch]:=b5 63 (G (H (G b8))) q1t (b4 (F (I (F b3))) q1C)
lemma q1E:a2 ek af 11 [ce]:=b5 ch (I (G (G b8))) q1s (b4 (I (F (G c7))) q1D)
lemma q1F:a2 ek af 11 []:=b5 ce (G (G (G b8))) q10 (b4 (F (H (H c0))) q1E)
lemma Cy:V ek af 11:=e3 q1F
lemma q1G:a2 b2 bj 14 bj:=e8 e6 e9 (F (F (G c7))) (a1 (G (F (F a6))) Cy)
lemma q1H:V tm bl 7:=O (G (G (H c7))) Bx
lemma q1I:V pl bl 8:=O (H (G (H c7))) Sx
lemma q1J:V lc bl 8:=O (I (G (H c7))) L8
lemma q1K:V ut bl 5:=O (F (G (H c7))) Sw
lemma t1:a7 el 5:=a8 (O (G (H (H c7))) (Z C7))
lemma jG:V rx an 4:=O (H (H (H c7))) q0
set_option maxHeartbeats 0 in
lemma tA:a5 cr fu fb cq dp 0x25924921862 10 [] Oh bl=true:=by decide +kernel
lemma Cz:V cr bl 10:=c2 (I (I k4)) (E q1H (E q1I (E q1J (E q1K (E (X 2039 t1) (E (X 2039 G5) (E (a1 (I (H (H c7))) jG) a4))))))) tA
lemma q1L:V ey bt 10:=O (F (H (H c7))) Cz
lemma q1M:a2 b2 bt 14 bt:=e8 e6 e9 (G (I (H c7))) q1L
lemma q1N:a2 b2 aF 14 aF:=e8 e6 e9 (H (I (H c7))) Tb
lemma q1O:V cr (B 2015) 10:=O (I (I (H c7))) Bw
lemma q1P:a2 b2 (B 2015) 14 (B 2015):=e8 e6 e9 (F (I (H c7))) q1O
lemma q1Q:a2 b2 (B 3807) 14 (B 3807):=e8 e6 e9 (G (F (H c7))) (a1 (H (F (H c7))) N2)
lemma q1R:V la bv 10:=O (I (F (H c7))) V5
lemma tB:a5 dz lx jx cj 32 33 12 [] Oi bv=true:=by decide +kernel
lemma q1S:a2 dz bv 12 []:=a9 (F (I k4)) (E q1R a4) tB
lemma Da:V dt br 10:=O (F (F (H c7))) V5
lemma tC:a5 dz lx jx cj 32 33 12 [ch] Oj br=true:=by decide +kernel
lemma q1T:a2 dz br 12 [ch]:=a9 (G (F k4)) (E Da a4) tC
lemma q1U:V gh bc 7:=O (G (G (I c7))) Z6
lemma q1V:V jh bc 7:=O (H (G (I c7))) Fa
lemma q1W:V ke bc 7:=O (I (G (I c7))) Q2
lemma W2:V iz af 7:=O (F (G (I c7))) Su
lemma H9:V pm af 4:=O (G (H (I c7))) v8
lemma A6:a7 ms 5:=a8 (O (H (H (I c7))) (Z G5))
lemma Xa:V ae7 aN 8:=O (I (H (I c7))) Tp
lemma eZ:a5 dt sg po ca cx aq4 9 [] Ht aN=true:=by decide +kernel
lemma kA:a2 dt aN 9 []:=a9 (H (F k4)) (E (a1 (G (G (G a6))) W2) (E (a1 (G (G (G a6))) H9) (E (a1 (G (G (G a6))) L9) (E (a1 (G (G (G a6))) z4) (E (a1 (G (G (G a6))) w4) (E (a1 (G (G (G a6))) r7) (E (a1 (G (G (G a6))) t0) (E (a1 (G (G (G a6))) G3) (E (a1 (G (G (G a6))) z5) (E (a1 (G (G (G a6))) y6) (E (X 4023 A6) (E (X 4023 M6) (E Xa a4))))))))))))) eZ
set_option maxHeartbeats 0 in
lemma fA:a5 dt sg po ca cp 0x9238e4924924924921 9 [cg] Hu af=true:=by decide +kernel
lemma kB:a2 dt af 9 [cg]:=a9 (I (F k4)) (E W2 (E H9 (E L9 (E z4 (E w4 (E r7 (E t0 (E G3 (E z5 (E y6 (E (X 4031 A6) (E (X 4031 M6) a4)))))))))))) fA
lemma kC:a2 dt af 9 []:=b5 cg (I (H (G a6))) kA (b4 (F (H (G a6))) kB)
lemma Uy:V dt af 9:=e3 kC
lemma Uz:V dt ag 9:=O (F (H (I c7))) Uy
lemma Va:V la ak 9:=O (G (I (I c7))) Uy
lemma Vb:V la ag 9:=O (H (I (I c7))) Va
lemma q1X:V mb ag 4:=O (I (I (I c7))) t9
lemma tD:a5 dz lx jx cj cz 0x279e78a2924924 12 [cg,ch] Ok bc=true:=by decide +kernel
lemma q1Y:a2 dz bc 12 [cg,ch]:=a9 (F (F k4)) (E Z6 (E q1U (E q1V (E q1W (E (a1 (I (H (H b8))) Uz) (E (a1 (I (H (H b8))) Vb) (E (a1 (I (H (H b8))) N3) (E (a1 (I (H (H b8))) C9) (E (a1 (I (H (H b8))) q1X) a4))))))))) tD
lemma Vc:V dx bp 10:=O (F (I (I c7))) Fc
lemma tE:a5 dz lx jx cj 32 33 12 [cg,ce,ch] Ol bp=true:=by decide +kernel
lemma q1Z:a2 dz bp 12 [cg,ce,ch]:=a9 (G (G k5)) (E Vc a4) tE
lemma tF:a5 dz lx jx cj 32 33 12 [cm,cg,ce,ch] Om bx=true:=by decide +kernel
lemma q20:a2 dz bx 12 [cm,cg,ce,ch]:=a9 (H (G k5)) (E Zp a4) tF
lemma fL:a5 dx ak5 ah2 fp je al8 9 [] If aw=true:=by decide +kernel
lemma kX:a2 dx aw 9 []:=a9 (I (G k5)) (E (a1 (F (F (F a6))) Z4) (E (a1 (F (F (F a6))) Q3) (E (a1 (F (F (F a6))) n5) (E (a1 (F (F (F a6))) B4) (E (a1 (F (F (F a6))) C4) (E (a1 (F (F (F a6))) x2) (E (a1 (F (F (F a6))) D6) (E (a1 (F (F (F a6))) Fb) (E (a1 (F (F (F a6))) H7) (E (a1 (F (F (F a6))) x4) (E (a1 (F (F (F a6))) D7) (E (a1 (F (F (F a6))) t9) (E (X 4015 M6) (E (X 4015 D0) (E Ug a4))))))))))))))) fL
set_option maxHeartbeats 0 in
lemma fM:a5 dx ak5 ah2 fp cs ap2 9 [ce] Ig af=true:=by decide +kernel
lemma kY:a2 dx af 9 [ce]:=a9 (F (G k5)) (E Z4 (E Q3 (E n5 (E B4 (E C4 (E x2 (E D6 (E Fb (E H7 (E x4 (E D7 (E t9 (E (X 4031 M6) (E (X 4031 D0) a4)))))))))))))) fM
lemma kZ:a2 dx af 9 []:=b5 ce (G (G (G b8))) kX (b4 (F (H (H c0))) kY)
lemma Db:V dx af 9:=e3 kZ
lemma Vd:V kq ap 9:=O (G (F (I c7))) Db
lemma Dc:V ex ag 9:=O (H (F (I c7))) Vd
lemma q21:V dx ag 9:=O (I (F (I c7))) Db
lemma Ve:V gh ag 6:=O (F (F (I c7))) E2
lemma q22:V mw ag 7:=O (G (G (F c7))) T1
lemma q23:V 28998108864 ag 7:=O (H (G (F c7))) W2
lemma O0:V tc ag 4:=O (I (G (F c7))) p5
lemma Ed:a7 xj 6:=a8 (O (F (G (F c7))) (Z M7))
lemma Ys:a7 ae6 6:=a8 (O (G (H (F c7))) (Z Ed))
lemma q6y:a7 28991141568 6:=a8 (O (H (H (F c7))) (Z Ys))
lemma q6z:a7 7190208 6:=a8 (O (I (H (F c7))) (Z Ys))
set_option maxHeartbeats 0 in
lemma tG:a5 dz lx jx cj dg ai5 12 [4032,cm,cg,ce,ch] On ag=true:=by decide +kernel
lemma q24:a2 dz ag 12 [4032,cm,cg,ce,ch]:=a9 (G (H k5)) (E Fg (E Fh (E Vb (E Dc (E q21 (E Uz (E E2 (E Ve (E q22 (E q23 (E O0 (E Cf (E H4 (E p4 (E Ce (E N3 (E (X 3967 q6y) (E (X 3967 q6z) a4)))))))))))))))))) tG
lemma q25:a2 dz ag 12 [cm,cg,ce,ch]:=b5 4032 (F (H (F c7))) q20 (b4 (G (I (F c7))) q24)
lemma q26:a2 dz ag 12 [cg,ce,ch]:=b5 cm (F (F (G b3))) q1Z (b4 (H (I (F c7))) q25)
lemma q27:a2 dz ag 12 [cg,ch]:=b5 ce (G (I (H b8))) q1Y (b4 (I (I (F c7))) q26)
lemma q28:a2 dz ag 12 [ch]:=b5 cg (F (I (F c7))) q1T (b4 (G (F (F c7))) q27)
lemma q29:a2 dz ag 12 []:=b5 ch (H (F (F c7))) q1S (b4 (H (F (F b3))) q28)
lemma Vf:V dz ag 12:=e3 q29
lemma q2a:a2 b2 bv 14 bv:=e8 e6 e9 (I (F (F c7))) (a1 (F (F (F c7))) Vf)
lemma Vg:V ln aq 8:=O (G (G (G d4))) Ae
lemma q2b:V 16357847040 aq 8:=O (H (G (G d4))) F8
lemma q2c:V 47256174636 ah 6:=O (I (G (G d4))) i1
lemma tH:a5 mi 4297293864 60143190036 ca ei 0x9228a28a2 9 [] Oo ah=true:=by decide +kernel
lemma Dd:V mi ah 9:=c2 (H (H k5)) (E L3 (E T4 (E q2c (E U3 (E i1 (E Cp a4)))))) tH
lemma Vh:V mi aq 9:=O (F (G (G d4))) Dd
lemma q2d:V 44034330624 af 6:=O (G (H (G d4))) i1
lemma q2e:V uj af 4:=O (H (H (G d4))) q5
lemma tI:a5 wz 1495498752 60679262208 cq cy 0x9249249248618a2 9 [] Op af=true:=by decide +kernel
lemma Vi:V wz af 9:=c2 (I (H k5)) (E Uv (E q2d (E G4 (E N9 (E n6 (E q2e (E H9 (E w4 (E Uw (E n5 a4)))))))))) tI
lemma q2f:V 28998217755 aq 9:=O (I (H (G d4))) Vi
abbrev Lp:=g1 b2 ef Oq aq
abbrev qG:=o7 b2 ef fh cb fw
abbrev xI:List e7:=[⟨0,Nat.sub al5 (d6 Lp),Lp⟩]
lemma tJ:xI.all (qG 14)=true:=by decide +kernel
lemma q2g:a2 b2 aq 14 aq:=x5 (F (H k5)) (E Vg (E Bu (E q2b (E Vh (E q2f a4))))) tJ
lemma q2h:a2 b2 bd 14 bd:=e8 e6 e9 (F (H (G d4))) (a1 (H (H (F b3))) Cy)
lemma q2i:a2 b2 au 14 au:=e8 e6 e9 (G (I (G d4))) Z5
lemma q2j:V gz (B 3579) 9:=O (H (I (G d4))) Z5
lemma q2k:a2 b2 (B 3579) 14 (B 3579):=e8 e6 e9 (I (I (G d4))) q2j
lemma q2l:a2 b2 bu 14 bu:=e8 e6 e9 (F (I (G d4))) Zn
lemma q2m:a2 b2 ay 14 ay:=e8 e6 e9 (G (F (G d4))) (a1 (I (F (H b7))) N2)
lemma q2n:a2 b2 bp 14 bp:=e8 e6 e9 (H (F (G d4))) Vc
lemma De:V gz al 8:=O (I (F (G d4))) Ae
lemma Vk:V re al 4:=O (F (F (G d4))) Ez
lemma D8:a7 ou 5:=a8 (O (G (G (H d4))) (Z y9))
lemma tK:a5 ad7 7667359744 43587227648 ee fw 0x239248a0 9 [] Os al=true:=by decide +kernel
lemma q2o:V ad7 al 9:=c2 (G (I k5)) (E De (E Bs (E Vj (E Vk (E (X 4091 D8) a4))))) tK
lemma Vl:V ac6 al 9:=O (H (G (H d4))) q2o
lemma Vm:V dx al 9:=O (I (G (H d4))) Db
lemma Df:V gq ai 6:=O (F (G (H d4))) Fi
lemma q2p:V kv ak 6:=O (G (H (H d4))) Df
lemma q2q:V lz ak 6:=O (H (H (H d4))) x1
lemma q2r:V zg ak 4:=O (I (H (H d4))) t9
lemma Dg:V yq ao 4:=O (F (H (H d4))) p4
lemma q2s:V jv ak 4:=O (G (I (H d4))) Dg
lemma q2t:V tu ak 4:=O (H (I (H d4))) x4
lemma q2u:V 58240 ak 4:=O (I (I (H d4))) x4
lemma tL:a5 ew pt ri cw dp 0x249249228a0 9 [] Ot ak=true:=by decide +kernel
lemma q2v:V ew ak 9:=c2 (H (I k5)) (E Vn (E q2p (E q2q (E q2r (E q2s (E q2t (E q2u a4))))))) tL
lemma tM:a5 gb ww uw ca dp 0x238e49228a0 9 [] Ou af=true:=by decide +kernel
lemma Vo:V gb af 9:=c2 (I (I k5)) (E K8 (E p6 (E Uu (E k8 (E H6 (E (X 4031 q2) (E (X 4031 Ur) a4))))))) tM
lemma q2w:V jb ak 9:=O (F (I (H d4))) Vo
lemma tN:a5 dd ft fd cl 2080 2080 10 [] Ov ak=true:=by decide +kernel
lemma q2x:a2 dd ak 10 []:=a9 (F (I k5)) (E q2v (E q2w a4)) tN
lemma Vp:V jk ag 6:=O (G (F (H d4))) G0
lemma Dh:V rh ag 4:=O (H (F (H d4))) p5
lemma Vq:V ai2 ag 4:=O (I (F (H d4))) x4
lemma Vr:V nm ag 4:=O (F (F (H d4))) x4
lemma Vs:V ae5 ag 7:=O (G (G (I d4))) N9
lemma fX:a5 gb ww uw ca cs ap6 9 [] Ir bp=true:=by decide +kernel
lemma mB:a2 gb bp 9 []:=a9 (G (F k5)) (E (a1 (H (F (G b3))) Vp) (E (X 3963 H2) (E (a1 (H (F (G b3))) Dh) (E (a1 (H (F (G b3))) T2) (E (a1 (H (F (G b3))) O0) (E (a1 (H (F (G b3))) Vq) (E (a1 (H (F (G b3))) Vr) (E (a1 (H (F (G b3))) N4) (E (a1 (H (F (G b3))) H3) (E (X 3963 p0) (E (X 3963 u3) (E (a1 (H (F (G b3))) Vs) (E (X 3963 H1) (E (a1 (I (F (G b3))) De) a4)))))))))))))) fX
set_option maxHeartbeats 0 in
lemma fY:a5 gb ww uw ca cx aq1 9 [cm] Is ag=true:=by decide +kernel
lemma mC:a2 gb ag 9 [cm]:=a9 (H (F k5)) (E Vp (E (X 3967 H2) (E Dh (E T2 (E O0 (E Vq (E Vr (E N4 (E H3 (E (X 3967 p0) (E (X 3967 u3) (E Vs (E (X 3967 H1) a4))))))))))))) fY
lemma mD:a2 gb ag 9 []:=b5 cm (F (F (G b3))) mB (b4 (F (H (G c7))) mC)
lemma Di:V gb ag 9:=e3 mD
lemma W4:V ji ap 9:=O (H (G (I d4))) Di
lemma Dj:V jb ai 9:=O (I (G (I d4))) W4
lemma D9:V jv ai 4:=O (F (G (I d4))) f0
lemma t4:a7 dr 5:=a8 (O (G (H (I d4))) (Z r8))
lemma Vt:a7 fs 3:=a8 (O (H (H (I d4))) (Z n1))
lemma tO:a5 dd ft fd cl dm 0x9a49658628e0 10 [ck] Ow ai=true:=by decide +kernel
lemma q2y:a2 dd ai 10 [ck]:=a9 (I (F k5)) (E Dj (E Df (E (X 3071 n3) (E (X 3071 G9) (E D9 (E J1 (E (X 3071 t4) (E (X 3071 Vt) a4)))))))) tO
lemma Vu:V tb ag 4:=O (I (H (I d4))) p4
lemma q2z:V ed ag 4:=O (F (H (I d4))) p5
lemma tP:a5 xx 6445113352 8590999558 dh 2080 2145 6 [] Ox ag=true:=by decide +kernel
lemma Vv:V xx ag 6:=c2 (F (F k5)) (E Dh (E q2z a4)) tP
lemma Dk:V xw ag 6:=O (G (I (I d4))) Vv
lemma W7:V vl ag 5:=O (H (I (I d4))) y6
lemma fE:a5 gg aj5 ag8 ca cx aq3 9 [] Hy bc=true:=by decide +kernel
lemma kJ:a2 gg bc 9 []:=a9 (G (G k6)) (E (a1 (I (H (H b8))) E2) (E (a1 (I (H (H b8))) T1) (E (a1 (I (H (H b8))) O0) (E (a1 (I (H (H b8))) Vu) (E (a1 (I (H (H b8))) H4) (E (a1 (I (H (H b8))) C9) (E (a1 (I (H (H b8))) T5) (E (a1 (I (H (H b8))) Dk) (E (a1 (I (H (H b8))) Dl) (E (a1 (I (H (H b8))) T8) (E (a1 (I (H (H b8))) W7) (E (X 3951 z3) (E Z6 a4))))))))))))) fE
set_option maxHeartbeats 0 in
lemma fF:a5 gg aj5 ag8 ca cp 0x8e39218a4924924862 9 [ce] Hz ag=true:=by decide +kernel
lemma kK:a2 gg ag 9 [ce]:=a9 (H (G k6)) (E E2 (E T1 (E O0 (E Vu (E H4 (E C9 (E T5 (E Dk (E Dl (E T8 (E W7 (E (X 3967 z3) a4)))))))))))) fF
lemma kL:a2 gg ag 9 []:=b5 ce (G (I (H b8))) kJ (b4 (F (H (H c0))) kK)
lemma Vw:V gg ag 9:=e3 kL
lemma tQ:a5 dd ft fd cl 2080 2081 10 [ck,cc] Oy ag=true:=by decide +kernel
lemma q2A:a2 dd ag 10 [ck,cc]:=a9 (I (G k6)) (E Fg (E Vw a4)) tQ
lemma Dm:a7 al2 5:=a8 (O (I (I (I d4))) (Z n2))
lemma Wz:V lc aN 8:=O (F (I (I d4))) L8
lemma fP:a5 eu wx ux ca cp 0x8238e38e49249218a2 9 [] Ij aN=true:=by decide +kernel
lemma lD:a2 eu aN 9 []:=a9 (F (G k6)) (E (a1 (G (G (G a6))) w3) (E (a1 (G (G (G a6))) Z9) (E (a1 (G (G (G a6))) q1) (E (a1 (G (G (G a6))) Ab) (E (a1 (G (G (G a6))) H9) (E (a1 (G (G (G a6))) t0) (E (a1 (G (G (G a6))) z4) (E (X 4023 j5) (E (X 4023 Dm) (E (X 4023 A6) (E (X 4023 N6) (E Wz a4)))))))))))) fP
lemma gY:a5 eu wx ux ca cx ap9 9 [cg] Js bh=true:=by decide +kernel
lemma nV:a2 eu bh 9 [cg]:=a9 (G (H k6)) (E (a1 (H (I (F a6))) w3) (E (a1 (H (I (F a6))) Z9) (E (a1 (H (I (F a6))) q1) (E (a1 (H (I (F a6))) Ab) (E (a1 (H (I (F a6))) H9) (E (a1 (H (I (F a6))) t0) (E (a1 (H (I (F a6))) z4) (E (X 4030 j5) (E (X 4030 Dm) (E (X 4030 A6) (E (X 4030 N6) (E (a1 (I (I (F a6))) T3) (E (a1 (I (I (F a6))) Lm) a4))))))))))))) gY
set_option maxHeartbeats 0 in
lemma gZ:a5 eu wx ux ca ct 0x238e38e49249218a2 9 [63,cg] Jt af=true:=by decide +kernel
lemma nW:a2 eu af 9 [63,cg]:=a9 (H (H k6)) (E w3 (E Z9 (E q1 (E Ab (E H9 (E t0 (E z4 (E (X 4031 j5) (E (X 4031 Dm) (E (X 4031 A6) (E (X 4031 N6) a4))))))))))) gZ
lemma lE:a2 eu af 9 [cg]:=b5 63 (G (H (G b8))) nV (b4 (H (H (G b8))) nW)
lemma lF:a2 eu af 9 []:=b5 cg (I (H (G a6))) lD (b4 (F (H (G a6))) lE)
lemma Dn:V eu af 9:=e3 lF
lemma q2B:V jb ah 9:=O (G (F (I d4))) Dn
lemma tR:a5 dd ft fd cl dp 0x259658638e0 10 [cf,ck,cc] Oz ah=true:=by decide +kernel
lemma q2C:a2 dd ah 10 [cf,ck,cc]:=a9 (I (H k6)) (E q2B (E x1 (E i1 (E (X 3839 G9) (E U8 (E To (E B3 a4))))))) tR
lemma Do:V lz ao 6:=O (H (F (I d4))) Ex
lemma q2D:V dw al 6:=O (I (F (I d4))) Do
lemma q2E:V 32212379520 al 7:=O (F (F (I d4))) Q3
lemma W5:a7 ve 7:=a8 (O (G (G (F d4))) (Z V3))
lemma q2F:a7 sy 7:=a8 (O (H (G (F d4))) (Z W5))
lemma Vx:a7 ao5 5:=a8 (O (I (G (F d4))) (Z H1))
lemma I0:a7 pi 5:=a8 (O (F (G (F d4))) (Z J2))
lemma Vy:a7 ag7 5:=a8 (O (G (H (F d4))) (Z I0))
lemma Vz:a7 ag1 3:=a8 (O (H (H (F d4))) (Z n1))
lemma q2G:a7 27263078400 4:=a8 (O (I (H (F d4))) (Z L1))
lemma tS:a5 oi 5788237824 25836933120 dh fw 0x218a2820 6 [] Pa U=true:=by decide +kernel
lemma I1:a7 oi 6:=g8 (F (H k6)) (E D8 (E W6 (E Vz (E Vt (E q2G a4))))) tS
lemma Dp:a7 ya 6:=a8 (O (F (H (F d4))) (Z I1))
lemma tT:a5 xq 1493173320 25769804305 dh 32 32 6 [] Pb U=true:=by decide +kernel
lemma Wa:a7 xq 6:=g8 (G (I k6)) (E Vy a4) tT
lemma q2H:a7 tr 3:=a8 (O (G (I (F d4))) (Z Fj))
lemma tU:a5 ag3 3640657096 25803358739 ca dm 0x9218618a28a0 8 [] Pc U=true:=by decide +kernel
lemma q2I:a7 ag3 8:=g8 (H (I k6)) (E q2F (E Vx (E H1 (E Vy (E D0 (E Dp (E Wa (E q2H a4)))))))) tU
lemma I2:a7 px 8:=a8 (O (H (I (F d4))) (Z q2I))
lemma Wb:a7 gg 8:=a8 (O (I (I (F d4))) (Z I2))
lemma q2J:V eg al 4:=O (F (I (F d4))) Dg
lemma q2K:V 21480161280 al 4:=O (G (F (F d4))) L5
lemma q2L:a7 28353603200 6:=a8 (O (H (F (F d4))) (Z D0))
set_option maxHeartbeats 0 in
lemma tV:a5 dd ft fd cl cy 0x9239659658618a3 10 [cf,da,ck,cc] Pd al=true:=by decide +kernel
lemma q2M:a2 dd al 10 [cf,da,ck,cc]:=a9 (I (I k6)) (E q2D (E q2E (E (X 4091 G9) (E (X 4091 Wb) (E Zl (E q2J (E q2K (E Vk (E (X 4091 q2L) (E (X 4091 t4) a4)))))))))) tV
lemma q2N:V jb an 9:=O (I (F (F d4))) Dj
lemma tW:a5 dd ft fd cl 32 32 10 [cm,cf,da,ck,cc] Pe an=true:=by decide +kernel
lemma q2O:a2 dd an 10 [cm,cf,da,ck,cc]:=a9 (F (I k6)) (E q2N a4) tW
lemma tX:a5 dd ft fd cl 32 33 10 [cm,cg,cf,da,ck,cc] Pf ao=true:=by decide +kernel
lemma q2P:a2 dd ao 10 [cm,cg,cf,da,ck,cc]:=a9 (G (F k6)) (E So a4) tX
lemma q2Q:V gg aq 9:=O (F (F (F d4))) V0
lemma tY:a5 dd ft fd cl 32 32 10 [4032,cm,cg,cf,da,ck,cc] Pg aq=true:=by decide +kernel
lemma q2R:a2 dd aq 10 [4032,cm,cg,cf,da,ck,cc]:=a9 (H (F k6)) (E q2Q a4) tY
lemma q2S:V py ar 8:=O (G (G (G c5))) K9
lemma tZ:a5 dd ft fd cl 32 33 10 [4032,cm,cg,ch,cf,da,ck,cc] Ph ar=true:=by decide +kernel
lemma q2T:a2 dd ar 10 [4032,cm,cg,ch,cf,da,ck,cc]:=a9 (I (F k6)) (E q2S a4) tZ
lemma Dq:a7 dw 5:=a8 (O (H (G (G c5))) (Z T6))
lemma q2U:a7 ol 5:=a8 (O (I (G (G c5))) (Z Dq))
lemma q2V:a7 lk 6:=a8 (O (F (G (G c5))) (Z G8))
lemma q2W:a7 22900987200 6:=a8 (O (G (H (G c5))) (Z G8))
lemma q2X:a7 31625054016 6:=a8 (O (H (H (G c5))) (Z D0))
lemma q2Y:a7 s3 3:=a8 (O (I (H (G c5))) (Z B1))
lemma q2Z:a7 54080 3:=a8 (O (F (H (G c5))) (Z n1))
lemma uA:a5 ag0 5788239168 25836933632 cw je al7 8 [] Pi U=true:=by decide +kernel
lemma q30:a7 ag0 8:=g8 (F (F k6)) (E Ta (E W6 (E Dq (E q2U (E D8 (E y9 (E q2V (E q2W (E q2X (E G8 (E n1 (E Vz (E q2Y (E q2Z (E I1 a4))))))))))))))) uA
lemma Wc:a7 af9 8:=a8 (O (G (I (G c5))) (Z q30))
set_option maxHeartbeats 0 in
lemma uB:a5 dd ft fd cl cz 0x259249218628a2 10 [4032,cm,cg,ce,ch,cf,da,ck,cc] Pj U=true:=by decide +kernel
lemma q31:a2 dd U 10 [4032,cm,cg,ce,ch,cf,da,ck,cc]:=a9 (G (G k7)) (E (Z W5) (E (Z n3) (E (Z N1) (E (Z Wc) (E (Z G9) (E (Z w5) (E (Z T6) (E (Z v9) (E (Z D2) a4))))))))) uB
lemma q32:a2 dd U 10 [4032,cm,cg,ch,cf,da,ck,cc]:=b5 ce (I (F (I b3))) q2T (b4 (H (I (G c5))) q31)
lemma q33:a2 dd U 10 [4032,cm,cg,cf,da,ck,cc]:=b5 ch (I (G (I b3))) q2R (b4 (I (I (G c5))) q32)
lemma q34:a2 dd U 10 [cm,cg,cf,da,ck,cc]:=b5 4032 (F (I (G c5))) q2P (b4 (G (F (G c5))) q33)
lemma q35:a2 dd U 10 [cm,cf,da,ck,cc]:=b5 cg (I (I (I b3))) q2O (b4 (H (F (G c5))) q34)
lemma q36:a2 dd U 10 [cf,da,ck,cc]:=b5 cm (I (F (G c5))) q2M (b4 (F (F (G c5))) q35)
lemma q37:a2 dd U 10 [cf,ck,cc]:=b5 da (G (G (H c5))) q2C (b4 (H (G (H c5))) q36)
lemma q38:a2 dd U 10 [ck,cc]:=b5 cf (H (I (G b9))) q2A (b4 (I (G (H c5))) q37)
lemma q39:a2 dd U 10 [ck]:=b5 cc (F (I (G b9))) q2y (b4 (F (G (H c5))) q38)
lemma q3a:a2 dd U 10 []:=b5 ck (F (H (G b9))) q2x (b4 (G (H (H c5))) q39)
lemma Dr:a7 dd 10:=a8 (e3 q3a)
lemma O1:a7 si 10:=a8 (O (H (H (H c5))) (Z Dr))
lemma uC:a5 ab6 3643514880 60712816640 cd 32 32 10 [] Pk ak=true:=by decide +kernel
lemma q3b:V ab6 ak 10:=c2 (H (G k7)) (E Va a4) uC
lemma q3c:V 29451202587 al 10:=O (I (H (H c5))) q3b
lemma Ds:V aa8 af 4:=O (F (H (H c5))) q0
lemma Dt:V aa9 af 4:=O (G (I (H c5))) o9
lemma Z2:a7 lf 5:=a8 (O (H (I (H c5))) (Z x3))
lemma wN:a5 yr 663552 646987776 sh 0 0 3 [] Rs U=true:=by decide +kernel
lemma Er:a7 yr 3:=g8 (I (G k7)) a4 wN
lemma jS:a7 13045809 3:=a8 (O (I (I (H c5))) (Z Er))
lemma jT:a7 20406075411 3:=a8 (O (F (I (H c5))) (Z jS))
lemma uV:a5 nc ak6 17217880083 dh ju 0x22860 6 [] Qc U=true:=by decide +kernel
lemma E1:a7 nc 6:=g8 (F (G k7)) (E C7 (E H5 (E jT a4))) uV
lemma I6:a7 pp 6:=a8 (O (G (F (H c5))) (Z E1))
lemma q6A:a7 wh 6:=a8 (O (H (F (H c5))) (Z I6))
lemma Ev:a7 lp 6:=a8 (O (I (F (H c5))) (Z q6A))
lemma Ew:a7 tj 5:=a8 (O (F (F (H c5))) (Z C8))
lemma Et:V iv aj 8:=O (G (G (I c5))) N5
lemma fS:a5 dk ik iy ca cp 0x8238a39249249218a2 9 [] Im bh=true:=by decide +kernel
lemma lM:a2 dk bh 9 []:=a9 (G (H k7)) (E (a1 (H (I (F a6))) t7) (E (a1 (H (I (F a6))) H8) (E (a1 (H (I (F a6))) W0) (E (a1 (H (I (F a6))) n6) (E (a1 (H (I (F a6))) Ds) (E (a1 (H (I (F a6))) Dt) (E (a1 (H (I (F a6))) o9) (E (a1 (H (I (F a6))) n5) (E (X 4030 Z2) (E (X 4030 Ev) (E (X 4030 Ew) (E (a1 (I (I (F a6))) Et) a4)))))))))))) fS
lemma hH:a5 dk ik iy ca cp 0x8a38a39249249218a2 9 [63] Jy bd=true:=by decide +kernel
lemma oF:a2 dk bd 9 [63]:=a9 (H (H k7)) (E (a1 (H (H (F b3))) t7) (E (a1 (H (H (F b3))) H8) (E (a1 (H (H (F b3))) W0) (E (a1 (H (H (F b3))) n6) (E (a1 (H (H (F b3))) Ds) (E (a1 (H (H (F b3))) Dt) (E (a1 (H (H (F b3))) o9) (E (a1 (H (H (F b3))) n5) (E (X 4027 Z2) (E (X 4027 Ev) (E (X 4027 Ew) (E (a1 (H (G (I c5))) Bs) a4)))))))))))) hH
set_option maxHeartbeats 0 in
lemma hI:a5 dk ik iy ca ct 0x238a39249249218a2 9 [63,cm] Jz af=true:=by decide +kernel
lemma oG:a2 dk af 9 [63,cm]:=a9 (I (H k7)) (E t7 (E H8 (E W0 (E n6 (E Ds (E Dt (E o9 (E n5 (E (X 4031 Z2) (E (X 4031 Ev) (E (X 4031 Ew) a4))))))))))) hI
lemma lN:a2 dk af 9 [63]:=b5 cm (I (H (G c7))) oF (b4 (G (G (H b3))) oG)
lemma lO:a2 dk af 9 []:=b5 63 (G (H (G b8))) lM (b4 (I (G (H b3))) lN)
lemma q3d:V dk af 9:=e3 lO
lemma q3e:V dk al 9:=O (I (G (I c5))) q3d
lemma uD:a5 ac8 ik 52157501461 di 32 32 10 [] Pl al=true:=by decide +kernel
lemma q3f:V ac8 al 10:=c2 (F (H k7)) (E q3e a4) uD
lemma q3g:V pe bw 8:=O (F (G (I c5))) Z8
lemma uE:a5 dc fv ez ca 32 32 9 [] Pm bw=true:=by decide +kernel
lemma q3h:a2 dc bw 9 []:=a9 (G (I k7)) (E q3g a4) uE
lemma q3i:V pe az 8:=O (G (H (I c5))) Z8
lemma uF:a5 dc fv ez ca 32 32 9 [ce] Pn az=true:=by decide +kernel
lemma q3j:a2 dc az 9 [ce]:=a9 (H (I k7)) (E q3i a4) uF
lemma q3k:V pe bi 8:=O (H (H (I c5))) Z8
lemma uG:a5 dc fv ez ca 32 32 9 [63,ce] Po bi=true:=by decide +kernel
lemma q3l:a2 dc bi 9 [63,ce]:=a9 (I (I k7)) (E q3k a4) uG
lemma q3m:V 45812809770 aF 8:=O (I (H (I c5))) U1
lemma uH:a5 dc fv ez ca 32 32 9 [63,cg,ce] Pp aF=true:=by decide +kernel
lemma q3n:a2 dc aF 9 [63,cg,ce]:=a9 (F (I k7)) (E q3m a4) uH
lemma Wd:V ab8 ak 7:=O (F (H (I c5))) Us
lemma We:V pe ak 7:=O (G (I (I c5))) Sr
lemma q3o:V tb ak 4:=O (H (I (I c5))) t9
lemma q3p:V ed ak 4:=O (I (I (I c5))) Q6
lemma Wf:V af2 ag 5:=O (F (I (I c5))) W7
lemma q3q:V 954204216 ak 5:=O (G (F (I c5))) Wf
lemma Wg:V an6 ak 5:=O (H (F (I c5))) F9
set_option maxHeartbeats 0 in
lemma uI:a5 dc fv ez ca dp 0x238e3924861 9 [63,cg,ce,ch] Pq ak=true:=by decide +kernel
lemma q3r:a2 dc ak 9 [63,cg,ce,ch]:=a9 (G (F k7)) (E Wd (E We (E q3o (E q3p (E q3q (E Sq (E Wg a4))))))) uI
lemma q3s:a2 dc ak 9 [63,cg,ce]:=b5 ch (I (F (I c5))) q3n (b4 (F (F (I c5))) q3r)
lemma q3t:a2 dc ak 9 [63,ce]:=b5 cg (G (G (F c5))) q3l (b4 (F (I (I b3))) q3s)
lemma q3u:a2 dc ak 9 [ce]:=b5 63 (H (G (F c5))) q3j (b4 (H (F (I b3))) q3t)
lemma q3v:a2 dc ak 9 []:=b5 ce (I (G (F c5))) q3h (b4 (F (H (H c0))) q3u)
lemma Wh:V dc ak 9:=e3 q3v
lemma Wi:V ff al 9:=O (F (G (F c5))) Wh
lemma uJ:a5 am3 285945056 yu cd 32 32 10 [] Pr al=true:=by decide +kernel
lemma q3w:V am3 al 10:=c2 (H (F k7)) (E Wi a4) uJ
lemma q3x:V 58888252854 al 10:=O (G (H (F c5))) q3w
lemma I3:a7 pk 10:=a8 (O (H (H (F c5))) (Z Dr))
lemma uK:a5 df fz fy cj 2080 2145 11 [] Ps aj=true:=by decide +kernel
lemma q3y:a2 df aj 11 []:=a9 (I (F k7)) (E M1 (E By a4)) uK
lemma q3z:V fm an 9:=O (I (H (F c5))) M1
lemma Wj:V dj an 9:=O (F (H (F c5))) By
lemma uL:a5 df fz fy cj 2080 2145 11 [63] Pt an=true:=by decide +kernel
lemma q3A:a2 df an 11 [63]:=a9 (F (F k7)) (E q3z (E Wj a4)) uL
lemma uM:a5 ex 422159552 38015488 fp fx 0x8e38e3 8 [] Pu ai=true:=by decide +kernel
lemma E0:V ex ai 8:=c2 (G (G i8)) (E M2 (E D9 (E O2 (E Q5 a4)))) uM
lemma Wk:V kq al 8:=O (G (I (F c5))) E0
lemma q3B:V ex al 8:=O (H (I (F c5))) E0
lemma p3:a7 ks 5:=a8 (O (I (I (F c5))) (Z y9))
lemma n4:a7 pa 5:=a8 (O (F (I (F c5))) (Z q2))
lemma Eg:V tk an 7:=O (G (F (F c5))) q1
lemma Xc:V 51118083 an 4:=O (H (F (F c5))) L2
lemma fZ:a5 dj kx kt ca dm yb 8 [] It an=true:=by decide +kernel
lemma mE:a2 dj an 8 []:=a9 (H (G i8)) (E (X 4087 n2) (E (X 4087 z6) (E (X 4087 p3) (E (X 4087 z7) (E (X 4087 w6) (E (X 4087 n4) (E Eg (E Xc a4)))))))) fZ
lemma hX:a5 dj kx kt ca dm yb 8 [cg] Kg af=true:=by decide +kernel
lemma oR:a2 dj af 8 [cg]:=a9 (I (G i8)) (E (X 4031 n2) (E (X 4031 z6) (E (X 4031 p3) (E (X 4031 z7) (E (X 4031 w6) (E (X 4031 n4) (E q1 (E w1 a4)))))))) hX
lemma iS:a5 dj kx kt ca dm 0x8e38a28a28a2 8 [cg,cn] Lb aj=true:=by decide +kernel
lemma pR:a2 dj aj 8 [cg,cn]:=a9 (F (G i8)) (E (X 4094 n2) (E (X 4094 z6) (E (X 4094 p3) (E (X 4094 z7) (E (X 4094 w6) (E (X 4094 n4) (E s1 (E U0 a4)))))))) iS
lemma iT:a5 dj kx kt ca ei 0x8a28a28a2 8 [63,cg,cn] Lc U=true:=by decide +kernel
lemma pS:a2 dj U 8 [63,cg,cn]:=a9 (G (H i8)) (E (Z n2) (E (Z z6) (E (Z p3) (E (Z z7) (E (Z w6) (E (Z n4) a4)))))) iT
lemma oS:a2 dj U 8 [cg,cn]:=b5 63 (G (F (I b3))) pR (b4 (I (F (F c5))) pS)
lemma mF:a2 dj U 8 [cg]:=b5 cn (H (H (I b3))) oR (b4 (F (F (F c5))) oS)
lemma mG:a2 dj U 8 []:=b5 cg (I (I (I b3))) mE (b4 (F (H (G a6))) mF)
lemma w7:a7 dj 8:=a8 (e3 mG)
lemma w8:a7 fm 8:=a8 (O (G (G (G d0))) (Z w7))
lemma W8:a7 yo 6:=a8 (O (H (G (G d0))) (Z D0))
lemma Du:a7 aa7 6:=a8 (O (I (G (G d0))) (Z W8))
lemma Dv:a7 aa3 6:=a8 (O (F (G (G d0))) (Z G7))
lemma O3:a7 xy 6:=a8 (O (G (H (G d0))) (Z M7))
lemma Dw:a7 ab1 6:=a8 (O (H (H (G d0))) (Z G7))
lemma uN:a5 yk 269167776 yw wn 0 0 6 [] Pv U=true:=by decide +kernel
lemma Dx:a7 yk 6:=g8 (H (H i8)) a4 uN
lemma uO:a5 yi 405512232 yw cw 0 0 6 [] Pw U=true:=by decide +kernel
lemma Dy:a7 yi 6:=g8 (I (H i8)) a4 uO
lemma Wn:V fm ai 9:=O (I (H (G d0))) M0
lemma gK:a5 ip zd yv di cy 0x7e28a28a28a28a0 9 [] Je ai=true:=by decide +kernel
lemma nB:a2 ip ai 9 []:=a9 (F (H i8)) (E (X 3071 w8) (E (X 3071 Du) (E (X 3071 Dv) (E (X 3071 G7) (E (X 3071 O3) (E (X 3071 W8) (E (X 3071 Dw) (E (X 3071 Dx) (E (X 3071 Dy) (E Wn a4)))))))))) gK
lemma hZ:a5 ip zd yv di ct 0x249228a28a28a28a0 9 [cc] Ki ag=true:=by decide +kernel
lemma oV:a2 ip ag 9 [cc]:=a9 (G (I i8)) (E (X 3967 w8) (E (X 3967 Du) (E (X 3967 Dv) (E (X 3967 G7) (E (X 3967 O3) (E (X 3967 W8) (E (X 3967 Dw) (E (X 3967 Dx) (E (X 3967 Dy) (E p5 (E C9 a4))))))))))) hZ
lemma iA:a5 ip zd yv di cz 0x228a28a28a28a0 9 [cf,cc] Kj U=true:=by decide +kernel
lemma oW:a2 ip U 9 [cf,cc]:=a9 (H (I i8)) (E (Z w8) (E (Z Du) (E (Z Dv) (E (Z G7) (E (Z O3) (E (Z W8) (E (Z Dw) (E (Z Dx) (E (Z Dy) a4))))))))) iA
lemma nC:a2 ip U 9 [cc]:=b5 cf (H (I (G b9))) oV (b4 (I (I (G b9))) oW)
lemma nD:a2 ip U 9 []:=b5 cc (F (I (G b9))) nB (b4 (G (F (G b9))) nC)
lemma I4:a7 ip 9:=a8 (e3 nD)
lemma uQ:a5 df fz fy cj fw 0x218a28a1 11 [63,cg] Px al=true:=by decide +kernel
lemma q3C:a2 df al 11 [63,cg]:=a9 (I (I i8)) (E Wi (E Wk (E q3B (E (X 4091 D3) (E (X 4091 I4) a4))))) uQ
lemma Wm:V ex ar 9:=O (F (H (G d0))) Dc
lemma uR:a5 df fz fy cj 2080 2146 11 [63,cm,cg] Py ar=true:=by decide +kernel
lemma q3D:a2 df ar 11 [63,cm,cg]:=a9 (F (I i8)) (E Wl (E Wm a4)) uR
lemma uS:a5 df fz fy cj 2080 2210 11 [63,cm,cg,ce] Pz ao=true:=by decide +kernel
lemma q3E:a2 df ao 11 [63,cm,cg,ce]:=a9 (G (F i8)) (E O4 (E F8 a4)) uS
lemma uT:a5 df fz fy cj 32 33 11 [63,4032,cm,cg,ce] Qa ai=true:=by decide +kernel
lemma q3F:a2 df ai 11 [63,4032,cm,cg,ce]:=a9 (H (F i8)) (E Wn a4) uT
lemma Wo:V ff ap 9:=O (G (I (G d0))) Tv
lemma uU:a5 df fz fy cj 32 33 11 [63,4032,cm,cg,ce,cc] Qb ap=true:=by decide +kernel
lemma q3G:a2 df ap 11 [63,4032,cm,cg,ce,cc]:=a9 (I (F i8)) (E Wo a4) uU
lemma Wp:a7 rg 5:=a8 (O (H (I (G d0))) (Z M4))
lemma Wq:a7 oj 6:=a8 (O (I (I (G d0))) (Z M7))
lemma O5:a7 mw 6:=a8 (O (F (I (G d0))) (Z Wa))
lemma I5:a7 ic 6:=a8 (O (G (F (G d0))) (Z O5))
lemma Dz:a7 ab0 6:=a8 (O (H (F (G d0))) (Z G8))
lemma Wr:a7 ag4 4:=a8 (O (I (F (G d0))) (Z L1))
lemma Ws:a7 ao4 4:=a8 (O (F (F (G d0))) (Z Ss))
lemma gP:a5 jn ak4 ah1 cw cx aq7 8 [] Jj af=true:=by decide +kernel
lemma nK:a2 jn af 8 []:=a9 (F (F i8)) (E (X 4031 Wp) (E (X 4031 A0) (E (X 4031 G6) (E (X 4031 M4) (E (X 4031 Ca) (E (X 4031 C7) (E (X 4031 Wq) (E (X 4031 I5) (E (X 4031 Dz) (E (X 4031 O5) (E (X 4031 Wr) (E (X 4031 Ws) (E N9 a4))))))))))))) gP
lemma gQ:a5 jn ak4 ah1 cw cp 0x8e38618618a28a28a2 8 [cn] Jk U=true:=by decide +kernel
lemma nL:a2 jn U 8 [cn]:=a9 (G (G i9)) (E (Z Wp) (E (Z A0) (E (Z G6) (E (Z M4) (E (Z Ca) (E (Z C7) (E (Z Wq) (E (Z I5) (E (Z Dz) (E (Z O5) (E (Z Wr) (E (Z Ws) a4)))))))))))) gQ
lemma nM:a2 jn U 8 []:=b5 cn (H (H (I b3))) nK (b4 (G (G (H d0))) nL)
lemma O6:a7 jn 8:=a8 (e3 nM)
lemma A7:a7 pf 8:=a8 (O (H (G (H d0))) (Z O6))
lemma t5:a7 ni 8:=a8 (O (I (G (H d0))) (Z D3))
lemma O7:a7 vx 8:=a8 (O (F (G (H d0))) (Z A7))
lemma A8:a7 mm 6:=a8 (O (G (H (H d0))) (Z I6))
lemma O8:a7 sk 6:=a8 (O (H (H (H d0))) (Z A8))
lemma Ea:a7 xt 6:=a8 (O (I (H (H d0))) (Z I6))
lemma w9:a7 ky 6:=a8 (O (F (H (H d0))) (Z Ea))
lemma q3:a7 jq 3:=a8 (O (G (I (H d0))) (Z B1))
lemma O9:a7 sl 4:=a8 (O (H (I (H d0))) (Z Cv))
lemma fQ:a5 dc fv ez ca ct tg 8 [] Ik aj=true:=by decide +kernel
lemma lG:a2 dc aj 8 []:=a9 (H (G i9)) (E (X 4094 D5) (E (X 4094 t1) (E (X 4094 r9) (E (X 4094 A0) (E (X 4094 O8) (E (X 4094 w9) (E (X 4094 q6) (E (X 4094 q3) (E (X 4094 O9) (E Tf (E Cb a4))))))))))) fQ
lemma P5:V nj ai 4:=O (I (I (H d0))) q0
lemma En:V jz ai 4:=O (F (I (H d0))) q0
lemma X3:V yl ai 4:=O (G (F (H d0))) o9
lemma vI:a5 sn 2416443424 52122615826 ox fx 0x8a1861 6 [] Qp ai=true:=by decide +kernel
lemma X4:V sn ai 6:=c2 (I (G i9)) (E En (E P5 (E X3 (E (X 3071 q3) a4)))) vI
lemma hG:a5 dc fv ez ca ct tg 8 [63] Jx ai=true:=by decide +kernel
lemma oD:a2 dc ai 8 [63]:=a9 (F (G i9)) (E (X 3071 D5) (E (X 3071 t1) (E (X 3071 r9) (E (X 3071 A0) (E (X 3071 O8) (E (X 3071 w9) (E (X 3071 q6) (E (X 3071 q3) (E (X 3071 O9) (E P5 (E X4 a4))))))))))) hG
lemma iJ:a5 dc fv ez ca cy 0x8639248618a28a2 8 [63,cc] Ks ag=true:=by decide +kernel
lemma pF:a2 dc ag 8 [63,cc]:=a9 (G (H i9)) (E (X 3967 D5) (E (X 3967 t1) (E (X 3967 r9) (E (X 3967 A0) (E (X 3967 O8) (E (X 3967 w9) (E (X 3967 q6) (E (X 3967 q3) (E (X 3967 O9) (E E2 a4)))))))))) iJ
lemma iW:a5 dc fv ez ca ct 0x208239248618a28a2 8 [63,cf,cc] Lf ak=true:=by decide +kernel
lemma pV:a2 dc ak 8 [63,cf,cc]:=a9 (H (H i9)) (E (X 3583 D5) (E (X 3583 t1) (E (X 3583 r9) (E (X 3583 A0) (E (X 3583 O8) (E (X 3583 w9) (E (X 3583 q6) (E (X 3583 q3) (E (X 3583 O9) (E Wd (E We a4))))))))))) iW
lemma iX:a5 dc fv ez ca cz 0x239248618a28a2 8 [63,cf,ck,cc] Lg U=true:=by decide +kernel
lemma pW:a2 dc U 8 [63,cf,ck,cc]:=a9 (I (H i9)) (E (Z D5) (E (Z t1) (E (Z r9) (E (Z A0) (E (Z O8) (E (Z w9) (E (Z q6) (E (Z q3) (E (Z O9) a4))))))))) iX
lemma pG:a2 dc U 8 [63,cf,cc]:=b5 ck (F (H (G b9))) pV (b4 (H (F (H d0))) pW)
lemma oE:a2 dc U 8 [63,cc]:=b5 cf (H (I (G b9))) pF (b4 (I (F (H d0))) pG)
lemma lH:a2 dc U 8 [63]:=b5 cc (F (I (G b9))) oD (b4 (F (F (H d0))) oE)
lemma lI:a2 dc U 8 []:=b5 63 (G (F (I b3))) lG (b4 (I (G (H b3))) lH)
lemma Wt:a7 dc 8:=a8 (e3 lI)
lemma Wu:a7 kz 8:=a8 (O (G (G (I d0))) (Z Wt))
lemma P0:a7 ff 8:=a8 (O (H (G (I d0))) (Z Wu))
lemma P1:a7 wd 8:=a8 (O (I (G (I d0))) (Z t5))
lemma A9:a7 ud 5:=a8 (O (F (G (I d0))) (Z q2))
lemma Eb:a7 ap7 3:=a8 (O (G (H (I d0))) (Z Fj))
lemma Ec:a7 1625 3:=a8 (O (H (H (I d0))) (Z q4))
lemma uW:a5 al0 2624744 12845587 ee fw 0x238e1861 7 [] Qd U=true:=by decide +kernel
lemma Wv:a7 al0 7:=g8 (F (H i9)) (E z7 (E A9 (E n4 (E Eb (E Ec a4))))) uW
lemma Ww:a7 an7 4:=a8 (O (I (H (I d0))) (Z L1))
lemma Wx:a7 ao0 4:=a8 (O (F (H (I d0))) (Z U5))
lemma fI:a5 ly an8 am9 cd cp 0x7e4924925965961820 9 [] Ic af=true:=by decide +kernel
lemma kS:a2 ly af 9 []:=a9 (G (I i9)) (E (X 4031 w8) (E (X 4031 w7) (E (X 4031 Wv) (E (X 4031 q4) (E (X 4031 Ec) (E (X 4031 Eb) (E (X 4031 y7) (E (X 4031 Ci) (E (X 4031 U5) (E (X 4031 Ww) (E (X 4031 Wx) (E M0 a4)))))))))))) fI
lemma fJ:a5 ly an8 am9 cd ct 0x24924925965961820 9 [cn] Id U=true:=by decide +kernel
lemma kT:a2 ly U 9 [cn]:=a9 (H (I i9)) (E (Z w8) (E (Z w7) (E (Z Wv) (E (Z q4) (E (Z Ec) (E (Z Eb) (E (Z y7) (E (Z Ci) (E (Z U5) (E (Z Ww) (E (Z Wx) a4))))))))))) fJ
lemma kU:a2 ly U 9 []:=b5 cn (H (H (I b3))) kS (b4 (G (G (H d0))) kT)
lemma W9:a7 ly 9:=a8 (e3 kU)
lemma X0:a7 rt 5:=a8 (O (G (I (I d0))) (Z z6))
lemma X1:a7 ru 6:=a8 (O (H (I (I d0))) (Z Ed))
lemma P2:a7 wg 6:=a8 (O (I (I (I d0))) (Z M7))
lemma fK:a5 df fz fy cj dg nd 11 [63,4032,cm,cg,ce,cc,ci] Ie ag=true:=by decide +kernel
lemma kV:a2 df ag 11 [63,4032,cm,cg,ce,cc,ci]:=a9 (I (I i9)) (E (X 3967 A7) (E (X 3967 t5) (E (X 3967 O7) (E (X 3967 D3) (E (X 3967 P0) (E (X 3967 P1) (E (X 3967 I4) (E (X 3967 W9) (E (X 3967 X0) (E (X 3967 y8) (E (X 3967 z8) (E (X 3967 A9) (E (X 3967 n4) (E (X 3967 X1) (E (X 3967 P2) (E (X 3967 w7) (E (X 3967 w8) (E Dc a4)))))))))))))))))) fK
lemma hB:a5 df fz fy cj dg nd 11 [63,4032,cm,cg,ce,cf,cc,ci] Ju af=true:=by decide +kernel
lemma nX:a2 df af 11 [63,4032,cm,cg,ce,cf,cc,ci]:=a9 (F (I i9)) (E (X 4031 A7) (E (X 4031 t5) (E (X 4031 O7) (E (X 4031 D3) (E (X 4031 P0) (E (X 4031 P1) (E (X 4031 I4) (E (X 4031 W9) (E (X 4031 X0) (E (X 4031 y8) (E (X 4031 z8) (E (X 4031 A9) (E (X 4031 n4) (E (X 4031 X1) (E (X 4031 P2) (E (X 4031 w7) (E (X 4031 w8) (E M0 a4)))))))))))))))))) hB
lemma Yi:V o0 ak 8:=O (F (I (I d0))) K7
lemma iH:a5 df fz fy cj dg ai7 11 [63,4032,cm,cg,ce,cn,cf,cc,ci] Kq ak=true:=by decide +kernel
lemma pD:a2 df ak 11 [63,4032,cm,cg,ce,cn,cf,cc,ci]:=a9 (G (F i9)) (E (X 3583 A7) (E (X 3583 t5) (E (X 3583 O7) (E (X 3583 D3) (E (X 3583 P0) (E (X 3583 P1) (E (X 3583 I4) (E (X 3583 W9) (E (X 3583 X0) (E (X 3583 y8) (E (X 3583 z8) (E (X 3583 A9) (E (X 3583 n4) (E (X 3583 X1) (E (X 3583 P2) (E (X 3583 w7) (E (X 3583 w8) (E Yi a4)))))))))))))))))) iH
lemma iI:a5 df fz fy cj nh aj0 11 [63,4032,cm,cg,ce,cn,cf,ck,cc,ci] Kr U=true:=by decide +kernel
lemma pE:a2 df U 11 [63,4032,cm,cg,ce,cn,cf,ck,cc,ci]:=a9 (H (F i9)) (E (Z A7) (E (Z t5) (E (Z O7) (E (Z D3) (E (Z P0) (E (Z P1) (E (Z I4) (E (Z W9) (E (Z X0) (E (Z y8) (E (Z z8) (E (Z A9) (E (Z n4) (E (Z X1) (E (Z P2) (E (Z w7) (E (Z w8) a4))))))))))))))))) iI
lemma nY:a2 df U 11 [63,4032,cm,cg,ce,cn,cf,cc,ci]:=b5 ck (F (H (G b9))) pD (b4 (G (F (I d0))) pE)
lemma kW:a2 df U 11 [63,4032,cm,cg,ce,cf,cc,ci]:=b5 cn (H (H (I b3))) nX (b4 (H (F (I d0))) nY)
lemma q3H:a2 df U 11 [63,4032,cm,cg,ce,cc,ci]:=b5 cf (H (I (G b9))) kV (b4 (I (F (I d0))) kW)
lemma q3I:a2 df U 11 [63,4032,cm,cg,ce,cc]:=b5 ci (G (I (I b3))) q3G (b4 (F (F (I d0))) q3H)
lemma q3J:a2 df U 11 [63,4032,cm,cg,ce]:=b5 cc (F (I (G b9))) q3F (b4 (G (G (F d0))) q3I)
lemma q3K:a2 df U 11 [63,cm,cg,ce]:=b5 4032 (F (I (G c5))) q3E (b4 (H (G (F d0))) q3J)
lemma q3L:a2 df U 11 [63,cm,cg]:=b5 ce (I (F (I b3))) q3D (b4 (I (G (F d0))) q3K)
lemma q3M:a2 df U 11 [63,cg]:=b5 cm (I (F (G c5))) q3C (b4 (F (G (F d0))) q3L)
lemma q3N:a2 df U 11 [63]:=b5 cg (I (I (I b3))) q3A (b4 (G (H (F d0))) q3M)
lemma q3O:a2 df U 11 []:=b5 63 (G (F (I b3))) q3y (b4 (I (G (H b3))) q3N)
lemma Ee:a7 df 11:=a8 (e3 q3O)
lemma Wy:V kb al 6:=O (H (H (F d0))) Cm
lemma q4p:V 32212379550 al 9:=O (I (H (F d0))) Vw
lemma vO:a5 jy 6443180064 51553255446 ca ei 0x8a28e38e3 8 [] Qv ag=true:=by decide +kernel
lemma q4q:V jy ag 8:=c2 (I (F i9)) (E H3 (E p5 (E V6 (E U2 (E Wf (E W7 a4)))))) vO
lemma Xp:V jy al 8:=O (F (H (F d0))) q4q
set_option maxHeartbeats 0 in
lemma vQ:a5 ac1 1493175360 60666413568 dh 32 33 7 [] Qw af=true:=by decide +kernel
lemma q4r:V ac1 af 7:=c2 (F (F i9)) (E y6 a4) vQ
lemma q4s:V 453095451 ak 7:=O (G (I (F d0))) q4r
lemma vR:a5 an5 422158344 38014995 ca fx 0x8628a0 8 [] Qx ak=true:=by decide +kernel
lemma q4t:V an5 ak 8:=c2 (G (G j0)) (E q4s (E Wg (E F9 (E (X 3583 Dz) a4)))) vR
lemma Xq:V ab9 al 8:=O (H (I (F d0))) q4t
lemma q4u:V zm ag 4:=O (I (I (F d0))) p5
lemma q4v:V aj2 ag 4:=O (F (I (F d0))) p5
lemma q4w:V 3728270 ag 6:=O (G (F (F d0))) Vv
lemma vS:a5 7989150 2729352 5259798 ca fx 0x8618e3 8 [] Qy ag=true:=by decide +kernel
lemma q4x:V 7989150 ag 8:=c2 (H (G j0)) (E q4u (E q4v (E q4w (E (X 3967 D1) a4)))) vS
lemma q4y:V 15978300 al 8:=O (H (F (F d0))) q4x
lemma q4z:V 38664290304 al 4:=O (I (F (F d0))) v8
lemma q4A:V 53687296050 al 5:=O (F (F (F d0))) C5
lemma vT:a5 db fg em co cz 0x209659a28a2921 11 [] Qz al=true:=by decide +kernel
lemma q4B:a2 db al 11 []:=a9 (I (G j0)) (E q4p (E Wy (E Xp (E Xq (E q4y (E q4z (E q4A (E (X 4091 u0) (E (X 4091 I3) a4))))))))) vT
lemma q4C:V ji aj 9:=O (G (G (G c8))) Vo
lemma vU:a5 db fg em co 2080 2145 11 [cm] Ra aj=true:=by decide +kernel
lemma q4D:a2 db aj 11 [cm]:=a9 (F (G j0)) (E Te (E q4C a4)) vU
lemma Xe:V ji an 9:=O (H (G (G c8))) W4
lemma Em:V ie ai 6:=O (I (G (G c8))) i1
lemma q4E:V vf an 6:=O (F (G (G c8))) Em
lemma P6:a7 fa 6:=a8 (O (G (H (G c8))) (Z Ea))
lemma jP:a7 835129393 6:=a8 (O (H (H (G c8))) (Z I6))
lemma vV:a5 ad4 1359151136 52089327633 wn ju 0x21860 8 [] Rb ai=true:=by decide +kernel
lemma q4F:V ad4 ai 8:=c2 (G (H j0)) (E (X 3071 D4) (E (X 3071 P6) (E (X 3071 jP) a4))) vV
lemma Xr:V ab5 an 8:=O (I (H (G c8))) q4F
lemma vW:a5 ah4 6443048960 17185128470 dh 32 32 5 [] Rc U=true:=by decide +kernel
lemma q4G:a7 ah4 5:=g8 (H (H j0)) (E U7 a4) vW
lemma P7:a7 xz 5:=a8 (O (F (H (G c8))) (Z q4G))
lemma Xs:V pb ai 7:=O (G (I (G c8))) q1
lemma gE:a5 ts 2862504 13648406 cl cz 0x219238a28e38e0 9 [] Iy ai=true:=by decide +kernel
lemma mT:a2 ts ai 9 []:=a9 (I (H j0)) (E (X 3071 H0) (E (X 3071 y8) (E (X 3071 A9) (E (X 3071 Cl) (E (X 3071 O3) (E (X 3071 D1) (E (X 3071 P7) (E D9 (E Xs a4))))))))) gE
lemma gF:a5 ts 2862504 13648406 cl dp zj 9 [cc] Iz U=true:=by decide +kernel
lemma mU:a2 ts U 9 [cc]:=a9 (F (H j0)) (E (Z H0) (E (Z y8) (E (Z A9) (E (Z Cl) (E (Z O3) (E (Z D1) (E (Z P7) a4))))))) gF
lemma mV:a2 ts U 9 []:=b5 cc (F (I (G b9))) mT (b4 (G (F (G b9))) mU)
lemma q4H:a7 ts 9:=a8 (e3 mV)
lemma X5:V jv ao 4:=O (H (I (G c8))) t8
lemma q4I:V jv an 4:=O (I (I (G c8))) X5
lemma q4J:V 25776096768 an 4:=O (F (I (G c8))) T5
set_option maxHeartbeats 0 in
lemma vX:a5 db fg em co dp 0x259a6862921 11 [63,cm] Rd an=true:=by decide +kernel
lemma q4K:a2 db an 11 [63,cm]:=a9 (G (I j0)) (E Xe (E q4E (E Xr (E (X 4087 q4H) (E q4I (E q4J (E (X 4087 t4) a4))))))) vX
lemma q4L:V gf aq 6:=O (G (F (G c8))) Do
lemma q4M:V 15032442894 aq 6:=O (H (F (G c8))) Do
lemma q4N:V kc aq 7:=O (I (F (G c8))) q1
lemma q4O:V 49404370944 aq 7:=O (F (F (G c8))) Co
lemma q4P:V ed aq 4:=O (G (G (H c8))) X5
lemma vY:a5 db fg em co ei 0x9a38e4921 11 [63,cm,cg] Re aq=true:=by decide +kernel
lemma q4Q:a2 db aq 11 [63,cm,cg]:=a9 (H (I j0)) (E Vh (E q4L (E q4M (E q4N (E q4O (E q4P a4)))))) vY
lemma vZ:a5 db fg em co 2080 2210 11 [63,cm,cg,ch] Rf ao=true:=by decide +kernel
lemma q4R:a2 db ao 11 [63,cm,cg,ch]:=a9 (I (I j0)) (E F8 (E Sn a4)) vZ
lemma Xt:a7 mv 5:=a8 (O (H (G (H c8))) (Z r9))
lemma Xu:a7 s6 5:=a8 (O (I (G (H c8))) (Z C8))
lemma P8:a7 sw 6:=a8 (O (F (G (H c8))) (Z E1))
lemma gN:a5 mu aj6 ag9 ca dp 0x219218a28a0 8 [] Jh ah=true:=by decide +kernel
lemma nH:a2 mu ah 8 []:=a9 (F (I j0)) (E (X 3839 N1) (E (X 3839 r9) (E (X 3839 Xt) (E (X 3839 Xu) (E (X 3839 P8) (E (X 3839 Cx) (E U9 a4))))))) gN
lemma gO:a5 mu aj6 ag9 ca ei 0x9218a28a0 8 [da] Ji U=true:=by decide +kernel
lemma nI:a2 mu U 8 [da]:=a9 (G (F j0)) (E (Z N1) (E (Z r9) (E (Z Xt) (E (Z Xu) (E (Z P8) (E (Z Cx) a4)))))) gO
lemma nJ:a2 mu U 8 []:=b5 da (G (G (H c5))) nH (b4 (G (H (H c8))) nI)
lemma Xv:a7 mu 8:=a8 (e3 nJ)
lemma Xw:a7 nr 8:=a8 (O (H (H (H c8))) (Z Xv))
lemma X6:a7 um 8:=a8 (O (I (H (H c8))) (Z Wb))
lemma Ep:a7 li 5:=a8 (O (F (H (H c8))) (Z z3))
lemma gC:a5 it wt ue cu dm yc 9 [] Iw an=true:=by decide +kernel
lemma mN:a2 it an 9 []:=a9 (H (F j0)) (E (X 4087 X6) (E (X 4087 u0) (E (X 4087 Ep) (E (X 4087 t4) (E (X 4087 w9) (E (X 4087 P8) (E (X 4087 P7) (E Xr a4)))))))) gC
lemma iB:a5 it wt ue cu dm yc 9 [cg] Kk al=true:=by decide +kernel
lemma oX:a2 it al 9 [cg]:=a9 (I (F j0)) (E (X 4091 X6) (E (X 4091 u0) (E (X 4091 Ep) (E (X 4091 t4) (E (X 4091 w9) (E (X 4091 P8) (E (X 4091 P7) (E Xq a4)))))))) iB
lemma iC:a5 it wt ue cu dp zj 9 [cm,cg] Kl U=true:=by decide +kernel
lemma oY:a2 it U 9 [cm,cg]:=a9 (F (F j0)) (E (Z X6) (E (Z u0) (E (Z Ep) (E (Z t4) (E (Z w9) (E (Z P8) (E (Z P7) a4))))))) iC
lemma mO:a2 it U 9 [cg]:=b5 cm (I (F (G c5))) oX (b4 (G (I (H c8))) oY)
lemma mP:a2 it U 9 []:=b5 cg (I (I (I b3))) mN (b4 (F (H (G a6))) mO)
lemma Xx:a7 it 9:=a8 (e3 mP)
set_option maxHeartbeats 0 in
lemma wB:a5 db fg em co dp 0x249a18a38e3 11 [63,4032,cm,cg,ch] Rg ai=true:=by decide +kernel
lemma q4S:a2 db ai 11 [63,4032,cm,cg,ch]:=a9 (G (G j1)) (E Xs (E (X 3071 n3) (E (X 3071 Cq) (E (X 3071 Xw) (E (X 3071 Xx) (E D9 (E (X 3071 w9) a4))))))) wB
lemma wC:a5 db fg em co 32 33 11 [63,4032,cm,cg,ch,cc] Rh ap=true:=by decide +kernel
lemma q4T:a2 db ap 11 [63,4032,cm,cg,ch,cc]:=a9 (H (G j1)) (E W4 a4) wC
lemma wD:a5 db fg em co 32 34 11 [63,4032,cm,cg,ch,cc,ci] Ri ag=true:=by decide +kernel
lemma q4U:a2 db ag 11 [63,4032,cm,cg,ch,cc,ci]:=a9 (I (G j1)) (E Ff a4) wD
lemma wE:a5 db fg em co 32 33 11 [63,4032,cm,cg,ch,cf,cc,ci] Rj ah=true:=by decide +kernel
lemma q4V:a2 db ah 11 [63,4032,cm,cg,ch,cf,cc,ci]:=a9 (F (G j1)) (E Dd a4) wE
lemma Xy:V wi ak 8:=O (H (I (H c8))) W3
lemma Xz:V wk ak 8:=O (I (I (H c8))) Xy
lemma wF:a5 db fg em co 32 34 11 [63,4032,cm,cg,ch,cf,da,cc,ci] Rk ak=true:=by decide +kernel
lemma q4W:a2 db ak 11 [63,4032,cm,cg,ch,cf,da,cc,ci]:=a9 (G (H j1)) (E Xz a4) wF
lemma q4X:a7 47256357632 7:=a8 (O (F (I (H c8))) (Z n3))
lemma Ya:a7 ae1 7:=a8 (O (G (F (H c8))) (Z n3))
lemma X7:a7 oc 5:=a8 (O (H (F (H c8))) (Z t1))
lemma q4Y:a7 58254 5:=a8 (O (I (F (H c8))) (Z C8))
lemma wG:a5 db fg em co ct 0x209659658a28e38e3 11 [63,4032,cm,cg,ch,cf,da,ck,cc,ci] Rl U=true:=by decide +kernel
lemma q4Z:a2 db U 11 [63,4032,cm,cg,ch,cf,da,ck,cc,ci]:=a9 (H (H j1)) (E (Z q4X) (E (Z Ya) (E (Z Cq) (E (Z n3) (E (Z H0) (E (Z X6) (E (Z X7) (E (Z C8) (E (Z q4Y) (E (Z A9) (E (Z I3) a4))))))))))) wG
lemma q50:a2 db U 11 [63,4032,cm,cg,ch,cf,da,cc,ci]:=b5 ck (F (H (G b9))) q4W (b4 (F (F (H c8))) q4Z)
lemma q51:a2 db U 11 [63,4032,cm,cg,ch,cf,cc,ci]:=b5 da (G (G (H c5))) q4V (b4 (G (G (I c8))) q50)
lemma q52:a2 db U 11 [63,4032,cm,cg,ch,cc,ci]:=b5 cf (H (I (G b9))) q4U (b4 (H (G (I c8))) q51)
lemma q53:a2 db U 11 [63,4032,cm,cg,ch,cc]:=b5 ci (G (I (I b3))) q4T (b4 (I (G (I c8))) q52)
lemma q54:a2 db U 11 [63,4032,cm,cg,ch]:=b5 cc (F (I (G b9))) q4S (b4 (F (G (I c8))) q53)
lemma q55:a2 db U 11 [63,cm,cg,ch]:=b5 4032 (F (I (G c5))) q4R (b4 (G (H (I c8))) q54)
lemma q56:a2 db U 11 [63,cm,cg]:=b5 ch (I (G (I b3))) q4Q (b4 (H (H (I c8))) q55)
lemma q57:a2 db U 11 [63,cm]:=b5 cg (I (I (I b3))) q4K (b4 (I (H (I c8))) q56)
lemma q58:a2 db U 11 [cm]:=b5 63 (G (F (I b3))) q4D (b4 (F (H (I c8))) q57)
lemma q59:a2 db U 11 []:=b5 cm (I (F (G c5))) q4B (b4 (F (H (G c7))) q58)
lemma X8:a7 db 11:=a8 (e3 q59)
lemma Yh:a7 ab4 11:=a8 (O (G (I (I c8))) (Z X8))
lemma Yr:a7 ab7 11:=a8 (O (H (I (I c8))) (Z X8))
abbrev Lq:=g1 b2 ef Qe al
abbrev qH:=o7 b2 ef fh cb nh
abbrev xJ:List e7:=[⟨0,Nat.sub ai9 (d6 Lq),Lq⟩]
set_option maxHeartbeats 0 in
lemma uX:xJ.all (qH 14)=true:=by decide +kernel
lemma q3P:a2 b2 al 14 al:=x5 (I (H j1)) (E De (E Vl (E Vm (E (X 4091 O1) (E q3c (E q3f (E q3x (E (X 4091 I3) (E (X 4091 Ee) (E Wy (E (X 4091 V3) (E (X 4091 A3) (E Wk (E (X 4091 Yh) (E Xp (E (X 4091 M8) (E (X 4091 Yr) a4))))))))))))))))) uX
lemma q3Q:V ow bi 7:=O (I (I (I c8))) t6
lemma q3R:V kw bi 7:=O (F (I (I c8))) t6
lemma q3S:V lq bi 7:=O (G (F (I c8))) t6
lemma q3T:V tk ak 8:=O (H (F (I c8))) O4
lemma uY:a5 dl gx gm cd fx 0x8a38e3 11 [] Qf bi=true:=by decide +kernel
lemma q3U:a2 dl bi 11 []:=a9 (F (H j1)) (E q3Q (E q3R (E q3S (E (a1 (I (F (I c8))) q3T) a4)))) uY
lemma uZ:a5 dl gx gm cd 32 32 11 [ck] Qg br=true:=by decide +kernel
lemma q3V:a2 dl br 11 [ck]:=a9 (G (I j1)) (E Da a4) uZ
lemma vA:a5 dl gx gm cd 32 32 11 [cf,ck] Qh bl=true:=by decide +kernel
lemma q3W:a2 dl bl 11 [cf,ck]:=a9 (H (I j1)) (E Cz a4) vA
lemma vB:a5 ae8 1226833960 43495194625 ep 2080 2080 7 [] Qi af=true:=by decide +kernel
lemma q3X:V ae8 af 7:=c2 (I (I j1)) (E p6 (E w3 a4)) vB
lemma Xb:V jf an 4:=O (F (F (I c8))) t8
lemma Xd:V ir an 4:=O (G (G (F c8))) Q7
lemma I7:a7 iz 6:=a8 (O (H (G (F c8))) (Z O5))
lemma P3:a7 sq 6:=a8 (O (I (G (F c8))) (Z I7))
lemma Eh:a7 xl 6:=a8 (O (F (G (F c8))) (Z P3))
lemma Xf:V aj4 an 4:=O (G (H (F c8))) C6
set_option maxHeartbeats 0 in
lemma vC:a5 dl gx gm cd ct 0x269259a69a38e28a3 11 [cf,ck,ci] Qj aN=true:=by decide +kernel
lemma q3Y:a2 dl aN 11 [cf,ck,ci]:=a9 (F (I j1)) (E Ef (E Wz (E Xa (E (a1 (G (G (G a6))) q3X) (E (a1 (H (H (F c8))) Eg) (E (a1 (H (H (F c8))) Xb) (E (a1 (H (H (F c8))) Xc) (E (a1 (H (H (F c8))) Xd) (E (X 4023 n4) (E (X 4023 Eh) (E (a1 (H (H (F c8))) Xf) a4))))))))))) vC
lemma q3Z:V dt an 9:=O (I (H (F c8))) Ut
lemma q40:V eu an 9:=O (F (H (F c8))) Xe
lemma q41:V km an 4:=O (G (I (F c8))) s1
lemma q42:V rl an 4:=O (H (I (F c8))) Fd
lemma q43:V gk an 4:=O (I (I (F c8))) Q7
lemma q44:V aj1 an 4:=O (F (I (F c8))) t8
lemma q45:V 10488360 an 4:=O (G (F (F c8))) t8
lemma q46:V 42960161280 an 4:=O (H (F (F c8))) L2
lemma P4:a7 vy 5:=a8 (O (I (F (F c8))) (Z t1))
abbrev qC:=g1 dl gx Qk an
abbrev qI:=o7 dl gx gm cd de
abbrev Bo:=m1 cd de aa0 11 [cn,cf,ck,ci] dl qC
abbrev F7:=Bo.flatMap (fun s=>m2 dl cd de 10 (true,s))
abbrev F6:=S8 dl gx gm cd de 10
set_option maxHeartbeats 0 in
lemma eC:(F7.take 2).all (F6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eD:((F7.drop 2).take 2).all (F6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eE:((F7.drop 4).take 2).all (F6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eF:((F7.drop 6).take 9).all (F6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eG:(F7.drop 15).all (F6)=true:=by decide +kernel
lemma jD:F7.all (F6)=true:=Af eC (u4 eD (u4 eE (u4 eF eG)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vD:Bo.all (qI 11)=true:=Q9 dl gx gm cd de 8 Bo (by decide +kernel) jD
lemma q47:a2 dl an 11 [cn,cf,ck,ci]:=a9 (G (F j1)) (E Wj (E q3Z (E Ul (E q40 (E Eg (E q41 (E q42 (E q43 (E Xd (E Xb (E q44 (E q45 (E q46 (E Xf (E (X 4087 P4) (E (X 4087 n4) (E (X 4087 j5) (E (X 4087 N6) (E (X 4087 G5) a4))))))))))))))))))) vD
lemma q48:a2 dl an 11 [cf,ck,ci]:=b5 cn (F (F (F c8))) q3Y (b4 (G (G (G c3))) q47)
lemma q49:a2 dl an 11 [cf,ck]:=b5 ci (H (G (G c3))) q3W (b4 (I (G (G c3))) q48)
lemma q4a:a2 dl an 11 [ck]:=b5 cf (F (G (G c3))) q3V (b4 (G (H (G c3))) q49)
lemma q4b:a2 dl an 11 []:=b5 ck (H (H (G c3))) q3U (b4 (G (H (H c5))) q4a)
lemma Ei:V dl an 11:=e3 q4b
lemma q4c:a2 b2 aN 14 aN:=e8 e6 e9 (I (H (G c3))) (a1 (H (H (F c8))) Ei)
lemma Xg:V ad9 bg 8:=O (F (H (G c3))) L8
lemma vE:a5 oa 6579290152 43596644358 ca 32 32 9 [] Ql bg=true:=by decide +kernel
lemma q4d:V oa bg 9:=c2 (H (F j1)) (E Xg a4) vE
lemma q4e:V mh be 9:=O (G (I (G c3))) q4d
lemma Xh:V am4 be 5:=O (H (I (G c3))) Bv
lemma vF:a5 fa al1 ad6 dh 32 33 7 [] Qm be=true:=by decide +kernel
lemma q4f:V fa be 7:=c2 (I (F j1)) (E Xh a4) vF
lemma Ej:V ig ai 7:=O (I (I (G c3))) G4
lemma vG:a5 ad0 4563599360 52157235200 ox 32 32 6 [] Qn ai=true:=by decide +kernel
lemma q4g:V ad0 ai 6:=c2 (F (F j1)) (E (X 3071 x3) a4) vG
lemma vH:a5 ac9 5654118400 52157501440 cw fx 0x8a3861 9 [] Qo be=true:=by decide +kernel
lemma q4h:V ac9 be 9:=c2 (G (G j2)) (E q4f (E (a1 (F (I (G c3))) Ej) (E Xh (E (a1 (F (I (G c3))) q4g) a4)))) vH
lemma X2:a7 vg 8:=a8 (O (G (F (G c3))) (Z O6))
lemma Ek:V dx ai 8:=O (H (F (G c3))) E0
lemma El:V ij ai 4:=O (I (F (G c3))) B4
lemma Eu:a7 xp 6:=a8 (O (F (F (G c3))) (Z O5))
lemma fD:a5 jc wv vk di cs rj 10 [] Hx au=true:=by decide +kernel
lemma kG:a2 jc au 10 []:=a9 (H (G j2)) (E (X 3067 A3) (E (X 3067 X2) (E (a1 (F (I (G b7))) Ek) (E (a1 (F (I (G b7))) E0) (E (X 3067 O6) (E (a1 (F (I (G b7))) O2) (E (a1 (F (I (G b7))) J1) (E (a1 (F (I (G b7))) M2) (E (a1 (F (I (G b7))) B5) (E (a1 (F (I (G b7))) D9) (E (a1 (F (I (G b7))) El) (E (X 3067 r8) (E (X 3067 Eu) (E (a1 (G (I (H b7))) Vm) a4)))))))))))))) fD
lemma gT:a5 jc wv vk di cs rj 10 [cm] Jn bf=true:=by decide +kernel
lemma nP:a2 jc bf 10 [cm]:=a9 (I (G j2)) (E (X 3055 A3) (E (X 3055 X2) (E (a1 (F (I (I a6))) Ek) (E (a1 (F (I (I a6))) E0) (E (X 3055 O6) (E (a1 (F (I (I a6))) O2) (E (a1 (F (I (I a6))) J1) (E (a1 (F (I (I a6))) M2) (E (a1 (F (I (I a6))) B5) (E (a1 (F (I (I a6))) D9) (E (a1 (F (I (I a6))) El) (E (X 3055 r8) (E (X 3055 Eu) (E (a1 (G (I (I a6))) Wm) a4)))))))))))))) gT
set_option maxHeartbeats 0 in
lemma gU:a5 jc wv vk di cx aq0 10 [cm,ce] Jo ai=true:=by decide +kernel
lemma nQ:a2 jc ai 10 [cm,ce]:=a9 (F (G j2)) (E (X 3071 A3) (E (X 3071 X2) (E Ek (E E0 (E (X 3071 O6) (E O2 (E J1 (E M2 (E B5 (E D9 (E El (E (X 3071 r8) (E (X 3071 Eu) a4))))))))))))) gU
lemma kH:a2 jc ai 10 [cm]:=b5 ce (G (G (H c3))) nP (b4 (H (H (G c7))) nQ)
lemma kI:a2 jc ai 10 []:=b5 cm (H (G (H c3))) kG (b4 (F (H (G c7))) kH)
lemma Xi:V jc ai 10:=e3 kI
lemma I8:V ti ai 4:=O (I (G (H c3))) L4
lemma vJ:a5 nt ak3 52157218836 0x7ffffff 2080 2145 6 [] Qq ah=true:=by decide +kernel
lemma Xj:V nt ah 6:=c2 (G (H j2)) (E n0 (E L7 a4)) vJ
lemma Xk:V nt ai 6:=O (F (G (H c3))) Xj
lemma eW:a5 ns aj8 uk fp ct 0x218a2924924924922 9 [] Hq ax=true:=by decide +kernel
lemma jU:a2 ns ax 9 []:=a9 (H (H j2)) (E (a1 (G (I (H a6))) Em) (E (a1 (G (I (H a6))) X3) (E (a1 (G (I (H a6))) I8) (E (a1 (G (I (H a6))) En) (E (a1 (G (I (H a6))) q0) (E (a1 (G (I (H a6))) P5) (E (a1 (G (I (H a6))) T9) (E (a1 (G (I (H a6))) L5) (E (a1 (G (I (H a6))) X4) (E (a1 (G (I (H a6))) Xk) (E T7 a4))))))))))) eW
set_option maxHeartbeats 0 in
lemma eX:a5 ns aj8 uk fp cy 0x8a2924924924922 9 [63] Hr ai=true:=by decide +kernel
lemma jV:a2 ns ai 9 [63]:=a9 (I (H j2)) (E Em (E X3 (E I8 (E En (E q0 (E P5 (E T9 (E L5 (E X4 (E Xk a4)))))))))) eX
lemma jW:a2 ns ai 9 []:=b5 63 (G (H (H c3))) jU (b4 (I (G (H b3))) jV)
lemma q4i:V ns ai 9:=e3 jW
lemma vK:a5 xc 7801929760 52191035415 di 32 32 10 [] Qr ai=true:=by decide +kernel
lemma Xl:V xc ai 10:=c2 (F (H j2)) (E q4i a4) vK
lemma q4j:V zg ag 4:=O (H (H (H c3))) p5
lemma Xm:V ao6 ag 4:=O (I (H (H c3))) p4
lemma q4k:V 238609280 ag 6:=O (F (H (H c3))) Dk
lemma q4l:a7 12249984 6:=a8 (O (G (I (H c3))) (Z Ed))
lemma vL:a5 ym 137013632 646988288 ca fx 0x8618e3 8 [] Qs ag=true:=by decide +kernel
lemma Eo:V ym ag 8:=c2 (G (I j2)) (E q4j (E Xm (E q4k (E (X 3967 q4l) a4)))) vL
lemma Xn:V an3 ai 8:=O (H (I (H c3))) Eo
lemma Xo:V an1 ai 8:=O (I (I (H c3))) Xn
lemma q4m:V yq an 4:=O (F (I (H c3))) Dg
lemma vM:a5 an2 421625856 72634368 ep 0 0 5 [] Qt be=true:=by decide +kernel
lemma q4n:V an2 be 5:=c2 (H (I j2)) a4 vM
set_option maxHeartbeats 0 in
lemma vN:a5 an0 422159808 106189312 cl dm 0x924965961861 10 [] Qu be=true:=by decide +kernel
lemma q4o:V an0 be 10:=c2 (I (I j2)) (E (a1 (F (I (G c3))) E0) (E (X 3063 G9) (E (a1 (F (I (G c3))) Xo) (E (a1 (G (F (H c3))) q4m) (E (a1 (F (I (G c3))) Q5) (E (a1 (F (I (G c3))) L5) (E (X 3063 M5) (E q4n a4)))))))) vN
abbrev Lr:=g1 b2 ef Rm be
abbrev qJ:=o7 b2 ef fh cb ei
abbrev xK:List e7:=[⟨0,Nat.sub 0x8a38e3924 (d6 Lr),Lr⟩]
lemma wH:xK.all (qJ 14)=true:=by decide +kernel
lemma q5a:a2 b2 be 14 be:=x5 (F (I j2)) (E q4e (E q4h (E (a1 (F (I (G c3))) Xi) (E (a1 (F (I (G c3))) Xl) (E q4o (E (X 3063 X8) a4)))))) wH
lemma q5b:a2 b2 bi 14 bi:=e8 e6 e9 (H (F (H c3))) (a1 (I (F (H c3))) Ei)
lemma q5c:a2 b2 bl 14 bl:=e8 e6 e9 (F (F (H c3))) Cz
lemma q5d:V ng an 4:=O (G (G (I c3))) X5
lemma q5e:V ia an 4:=O (H (G (I c3))) X5
lemma Yb:V am1 an 6:=O (I (G (I c3))) Xj
lemma wI:a5 am0 ao3 651182102 cw ju 0x218e3 8 [] Rn an=true:=by decide +kernel
lemma q5f:V am0 an 8:=c2 (G (F j2)) (E q5d (E q5e (E Yb a4))) wI
lemma wJ:a5 ad2 3221954592 51552456723 ca 2080 2209 8 [] Ro af=true:=by decide +kernel
lemma q5g:V ad2 af 8:=c2 (H (F j2)) (E H8 (E (X 4031 j5) a4)) wJ
lemma Yc:V jy ah 8:=O (F (G (I c3))) q5g
lemma q5h:V 58902405120 ah 8:=O (G (H (I c3))) Yc
lemma wK:a5 ad3 ak8 51552452627 ox 32 32 6 [] Rp af=true:=by decide +kernel
lemma q5i:V ad3 af 6:=c2 (I (F j2)) (E (X 4031 j5) a4) wK
lemma q5j:V 41449685030 an 6:=O (H (H (I c3))) q5i
abbrev qD:=g1 nq zk Rq bg
abbrev qK:=o7 nq zk ac3 cv cs
abbrev Bp:=m1 cv cs ao9 12 [] nq qD
abbrev Bl:=Bp.flatMap (fun s=>m2 nq cv cs 11 (true,s))
abbrev Bi:=S8 nq zk ac3 cv cs 11
set_option maxHeartbeats 0 in
lemma eH:(Bl.take 4).all (Bi)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eI:(Bl.drop 4).all (Bi)=true:=by decide +kernel
lemma jE:Bl.all (Bi)=true:=Af eH eI
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wL:Bp.all (qK 12)=true:=Q9 nq zk ac3 cv cs 9 Bp (by decide +kernel) jE
lemma q5k:V nq bg 12:=c2 (F (F j2)) (E Xg (E L8 (E (a1 (H (G (F c0))) Dd) (E (a1 (H (G (F c0))) T4) (E (a1 (H (G (F c0))) i1) (E (a1 (H (G (F c0))) G1) (E (a1 (I (G (F c0))) q5f) (E (a1 (H (G (F c0))) Yc) (E (a1 (H (G (F c0))) q5h) (E (X 3831 z3) (E (a1 (I (G (F c0))) q5j) (E (a1 (I (G (F c0))) Td) (E (a1 (I (G (F c0))) Yb) (E (X 3831 J2) a4)))))))))))))) wL
lemma q5l:a2 b2 bg 14 bg:=e8 e6 e9 (I (H (I c3))) q5k
lemma q5m:a2 b2 br 14 br:=e8 e6 e9 (F (H (I c3))) Da
lemma q5n:a2 b2 an 14 an:=e8 e6 e9 (G (I (I c3))) Ei
lemma q5o:a2 b2 aw 14 aw:=e8 e6 e9 (H (I (I c3))) V5
lemma q5p:a2 b2 bf 14 bf:=e8 e6 e9 (I (I (I c3))) Tl
lemma X9:V jw ar 12:=O (F (I (I c3))) Uf
lemma q5q:a2 b2 bw 14 bw:=e8 e6 e9 (G (F (I c3))) (a1 (H (F (I c3))) X9)
lemma q5r:a2 b2 (B 2031) 14 (B 2031):=e8 e6 e9 (I (F (I c3))) (a1 (F (F (I c3))) X9)
lemma q5s:a2 b2 bk 14 bk:=e8 e6 e9 (G (G (F c3))) (a1 (F (F (G c0))) N2)
lemma q5t:a2 b2 bc 14 bc:=e8 e6 e9 (H (G (F c3))) (a1 (F (H (H b8))) X9)
lemma q5u:a2 b2 ar 14 ar:=e8 e6 e9 (I (G (F c3))) X9
lemma q5v:a2 b2 af 14 af:=e8 e6 e9 (F (G (F c3))) Cy
lemma q5w:V ln ai 8:=O (G (H (F c3))) W3
lemma Y0:V kh ai 6:=O (H (H (F c3))) Df
lemma Y1:V lp ai 7:=O (I (H (F c3))) G4
lemma Y2:V oq ai 4:=O (F (H (F c3))) Z3
lemma Y3:V vm ai 4:=O (G (I (F c3))) T9
lemma gB:a5 dk ik iy ca cp te 9 [] Iv ax=true:=by decide +kernel
lemma mK:a2 dk ax 9 []:=a9 (G (G j3)) (E (a1 (G (I (H a6))) Y0) (E (X 3070 D4) (E (a1 (G (I (H a6))) Y1) (E (a1 (G (I (H a6))) B5) (E (a1 (G (I (H a6))) Y2) (E (a1 (G (I (H a6))) Y3) (E (a1 (G (I (H a6))) Q4) (E (a1 (G (I (H a6))) I8) (E (a1 (G (I (H a6))) q0) (E (X 3070 u0) (E (X 3070 x3) (E (a1 (F (H (H a6))) Et) a4)))))))))))) gB
lemma Yo:V en aq 8:=O (H (I (F c3))) M9
lemma hW:a5 dk ik iy ca cp te 9 [63] Kf bt=true:=by decide +kernel
lemma oP:a2 dk bt 9 [63]:=a9 (H (G j3)) (E (a1 (I (I (F c3))) Y0) (E (X 3039 D4) (E (a1 (I (I (F c3))) Y1) (E (a1 (I (I (F c3))) B5) (E (a1 (I (I (F c3))) Y2) (E (a1 (I (I (F c3))) Y3) (E (a1 (I (I (F c3))) Q4) (E (a1 (I (I (F c3))) I8) (E (a1 (I (I (F c3))) q0) (E (X 3039 u0) (E (X 3039 x3) (E (a1 (F (I (F c3))) Yo) a4)))))))))))) hW
lemma iN:a5 dk ik iy ca cs ap1 9 [63,ch] Kw au=true:=by decide +kernel
lemma pL:a2 dk au 9 [63,ch]:=a9 (I (G j3)) (E (a1 (F (I (G b7))) Y0) (E (X 3067 D4) (E (a1 (F (I (G b7))) Y1) (E (a1 (F (I (G b7))) B5) (E (a1 (F (I (G b7))) Y2) (E (a1 (F (I (G b7))) Y3) (E (a1 (F (I (G b7))) Q4) (E (a1 (F (I (G b7))) I8) (E (a1 (F (I (G b7))) q0) (E (X 3067 u0) (E (X 3067 x3) (E (a1 (G (I (H b7))) Zj) (E (a1 (G (I (H b7))) Ey) (E (a1 (G (I (H b7))) Cc) a4)))))))))))))) iN
lemma iO:a5 dk ik iy ca ct 0x238e4924924921862 9 [63,cm,ch] Kx ai=true:=by decide +kernel
lemma pM:a2 dk ai 9 [63,cm,ch]:=a9 (F (G j3)) (E Y0 (E (X 3071 D4) (E Y1 (E B5 (E Y2 (E Y3 (E Q4 (E I8 (E q0 (E (X 3071 u0) (E (X 3071 x3) a4))))))))))) iO
lemma oQ:a2 dk ai 9 [63,ch]:=b5 cm (H (G (H c3))) pL (b4 (G (F (F c3))) pM)
lemma mL:a2 dk ai 9 [63]:=b5 ch (H (F (F c3))) oP (b4 (I (F (F c3))) oQ)
lemma mM:a2 dk ai 9 []:=b5 63 (G (H (H c3))) mK (b4 (I (G (H b3))) mL)
lemma Yd:V dk ai 9:=e3 mM
lemma Ye:a7 ey 9:=a8 (O (F (F (F c3))) (Z V9))
lemma Y4:a7 uv 7:=a8 (O (h8 (G (G d3))) (Z A3))
lemma P9:a7 mh 8:=a8 (O (h8 (g6 (G (G d3)))) (Z Xw))
lemma Eq:a7 oa 8:=a8 (O (g6 (g6 (G (G d3)))) (Z Xv))
lemma Y5:a7 uo 8:=a8 (O (G (H (G d3))) (Z Eq))
lemma Y6:a7 ot 5:=a8 (O (H (H (G d3))) (Z y9))
lemma B0:a7 ig 6:=a8 (O (I (H (G d3))) (Z Ea))
lemma Y7:a7 vn 3:=a8 (O (F (H (G d3))) (Z B1))
lemma Y8:a7 wq 3:=a8 (O (G (I (G d3))) (Z B1))
lemma wM:a5 wf ao2 72634368 sh 0 0 3 [] Rr U=true:=by decide +kernel
lemma Y9:a7 wf 3:=g8 (G (H j3)) a4 wM
lemma gD:a5 fc rz ra cq cx rq 8 [] Ix af=true:=by decide +kernel
lemma mQ:a2 fc af 8 []:=a9 (H (H j3)) (E (X 4031 D8) (E (X 4031 N0) (E (X 4031 Y6) (E (X 4031 r8) (E (X 4031 t4) (E (X 4031 I5) (E (X 4031 I1) (E (X 4031 B0) (E (X 4031 Y7) (E (X 4031 Y8) (E (X 4031 n1) (E (X 4031 Y9) (E N9 a4))))))))))))) gD
lemma hY:a5 fc rz ra cq cx rq 8 [cn] Kh ai=true:=by decide +kernel
lemma oT:a2 fc ai 8 [cn]:=a9 (I (H j3)) (E (X 3071 D8) (E (X 3071 N0) (E (X 3071 Y6) (E (X 3071 r8) (E (X 3071 t4) (E (X 3071 I5) (E (X 3071 I1) (E (X 3071 B0) (E (X 3071 Y7) (E (X 3071 Y8) (E (X 3071 n1) (E (X 3071 Y9) (E Ej a4))))))))))))) hY
lemma iU:a5 fc rz ra cq cs ap5 8 [cn,cc] Ld ah=true:=by decide +kernel
lemma pT:a2 fc ah 8 [cn,cc]:=a9 (F (H j3)) (E (X 3839 D8) (E (X 3839 N0) (E (X 3839 Y6) (E (X 3839 r8) (E (X 3839 t4) (E (X 3839 I5) (E (X 3839 I1) (E (X 3839 B0) (E (X 3839 Y7) (E (X 3839 Y8) (E (X 3839 n1) (E (X 3839 Y9) (E i1 (E Tc a4)))))))))))))) iU
lemma iV:a5 fc rz ra cq cp 0x9249248618628a28a2 8 [cn,da,cc] Le U=true:=by decide +kernel
lemma pU:a2 fc U 8 [cn,da,cc]:=a9 (G (I j3)) (E (Z D8) (E (Z N0) (E (Z Y6) (E (Z r8) (E (Z t4) (E (Z I5) (E (Z I1) (E (Z B0) (E (Z Y7) (E (Z Y8) (E (Z n1) (E (Z Y9) a4)))))))))))) iV
lemma oU:a2 fc U 8 [cn,cc]:=b5 da (G (G (H c5))) pT (b4 (H (I (G d3))) pU)
lemma mR:a2 fc U 8 [cn]:=b5 cc (F (I (G b9))) oT (b4 (I (I (G d3))) oU)
lemma mS:a2 fc U 8 []:=b5 cn (H (H (I b3))) mQ (b4 (G (G (H d0))) mR)
lemma Z0:a7 fc 8:=a8 (e3 mS)
lemma gL:a5 oz ao7 am7 cd dp 0x209638e38e0 9 [] Jf ag=true:=by decide +kernel
lemma nE:a2 oz ag 9 []:=a9 (H (I j3)) (E (X 3967 H0) (E (X 3967 n2) (E (X 3967 Ck) (E (X 3967 P4) (E (X 3967 w5) (E (X 3967 Er) (E Eo a4))))))) gL
lemma gM:a5 oz ao7 am7 cd ei 0x9638e38e0 9 [cf] Jg U=true:=by decide +kernel
lemma nF:a2 oz U 9 [cf]:=a9 (I (I j3)) (E (Z H0) (E (Z n2) (E (Z Ck) (E (Z P4) (E (Z w5) (E (Z Er) a4)))))) gM
lemma nG:a2 oz U 9 []:=b5 cf (H (I (G b9))) nE (b4 (F (I (G d3))) nF)
lemma Es:a7 oz 9:=a8 (e3 nG)
lemma Z1:a7 wy 9:=a8 (O (G (F (G d3))) (Z Es))
lemma fT:a5 fq ry pg cv cs ap3 11 [] In af=true:=by decide +kernel
lemma lP:a2 fq af 11 []:=a9 (F (I j3)) (E (X 4031 O1) (E (X 4031 Y4) (E (X 4031 n3) (E (X 4031 P9) (E (X 4031 t5) (E (X 4031 Y5) (E (X 4031 I2) (E (X 4031 Z0) (E (X 4031 Z1) (E (X 4031 p3) (E (X 4031 z9) (E (X 4031 P6) (E (X 4031 B0) (E Vi a4)))))))))))))) fT
lemma hC:a5 fq ry pg cv je al6 11 [cn] Jv ai=true:=by decide +kernel
lemma nZ:a2 fq ai 11 [cn]:=a9 (G (F j3)) (E (X 3071 O1) (E (X 3071 Y4) (E (X 3071 n3) (E (X 3071 P9) (E (X 3071 t5) (E (X 3071 Y5) (E (X 3071 I2) (E (X 3071 Z0) (E (X 3071 Z1) (E (X 3071 p3) (E (X 3071 z9) (E (X 3071 P6) (E (X 3071 B0) (E Ej (E Xo a4))))))))))))))) hC
lemma iF:a5 fq ry pg cv cs ap0 11 [cn,cc] Ko ah=true:=by decide +kernel
lemma pB:a2 fq ah 11 [cn,cc]:=a9 (H (F j3)) (E (X 3839 O1) (E (X 3839 Y4) (E (X 3839 n3) (E (X 3839 P9) (E (X 3839 t5) (E (X 3839 Y5) (E (X 3839 I2) (E (X 3839 Z0) (E (X 3839 Z1) (E (X 3839 p3) (E (X 3839 z9) (E (X 3839 P6) (E (X 3839 B0) (E G0 a4)))))))))))))) iF
set_option maxHeartbeats 0 in
lemma iG:a5 fq ry pg cv cx ap8 11 [cn,da,cc] Kp U=true:=by decide +kernel
lemma pC:a2 fq U 11 [cn,da,cc]:=a9 (I (F j3)) (E (Z O1) (E (Z Y4) (E (Z n3) (E (Z P9) (E (Z t5) (E (Z Y5) (E (Z I2) (E (Z Z0) (E (Z Z1) (E (Z p3) (E (Z z9) (E (Z P6) (E (Z B0) a4))))))))))))) iG
lemma oA:a2 fq U 11 [cn,cc]:=b5 da (G (G (H c5))) pB (b4 (H (I (G d3))) pC)
lemma lQ:a2 fq U 11 [cn]:=b5 cc (F (I (G b9))) nZ (b4 (I (I (G d3))) oA)
lemma lR:a2 fq U 11 []:=b5 cn (H (H (I b3))) lP (b4 (G (G (H d0))) lQ)
lemma Yf:a7 fq 11:=a8 (e3 lR)
abbrev Ls:=g1 b2 ef Rt ai
abbrev qL:=o7 b2 ef fh cb cs
abbrev xL:List e7:=[⟨0,Nat.sub ao8 (d6 Ls),Ls⟩]
set_option maxHeartbeats 0 in
lemma wO:xL.all (qL 14)=true:=by decide +kernel
lemma q5x:a2 b2 ai 14 ai:=x5 (F (F j3)) (E q5w (E Yd (E (X 3071 V9) (E (X 3071 Ye) (E Dj (E Tw (E Xi (E Xl (E (X 3071 Ee) (E (X 3071 Yf) (E (X 3071 X8) (E Xn (E f0 (E (X 3071 Yt) a4)))))))))))))) wO
lemma q5y:V 11537196 ak 6:=O (H (F (G d3))) x1
lemma q5z:V vf ak 6:=O (I (F (G d3))) i1
lemma q5A:V 60144225848 ak 7:=O (F (F (G d3))) G4
lemma q5B:V 47256174592 ak 4:=O (h8 (G (H d3))) v8
lemma q5C:V 7341824 ak 4:=O (h8 (g6 (G (H d3)))) q5
lemma wP:a5 nr 4297067816 60143174164 ca dm 0x9249218628a2 9 [] Ru ak=true:=by decide +kernel
lemma Yg:V nr ak 9:=c2 (G (G j4)) (E q5y (E Sy (E q5z (E q5A (E (X 3583 Ya) (E q5B (E q5C (E G2 a4)))))))) wP
abbrev Lt:=g1 b2 ef Rv ak
abbrev qM:=o7 b2 ef fh cb fw
abbrev xM:List e7:=[⟨0,Nat.sub al5 (d6 Lt),Lt⟩]
lemma wQ:xM.all (qM 14)=true:=by decide +kernel
lemma q5D:a2 b2 ak 14 ak:=x5 (H (G j4)) (E W3 (E Xz (E Xy (E Yg (E Wh a4))))) wQ
lemma q5E:V iv ap 8:=O (g6 (g6 (G (H d3)))) M9
lemma q5F:V eu ap 9:=O (G (H (H d3))) W4
lemma q5G:V kz ap 9:=O (H (H (H d3))) Tx
lemma q5H:V uy ap 9:=O (I (H (H d3))) Yg
lemma wR:a5 vw 153618920 647234055 cu 32 32 10 [] Rw af=true:=by decide +kernel
lemma q5I:V vw af 10:=c2 (I (G j4)) (E M0 a4) wR
lemma q5J:V vw ap 10:=O (F (H (H d3))) q5I
lemma jH:V 1022611200 ai 8:=O (G (I (H d3))) Eo
lemma jI:V 15179385 ap 8:=O (H (I (H d3))) jH
abbrev Lu:=g1 b2 ef Rx ap
abbrev qN:=o7 b2 ef fh cb ct
abbrev xN:List e7:=[⟨0,Nat.sub 0x279668a3924924925 (d6 Lu),Lu⟩]
lemma wS:xN.all (qN 14)=true:=by decide +kernel
lemma q5K:a2 b2 ap 14 ap:=x5 (F (G j4)) (E q5E (E Vd (E q5F (E Wo (E q5G (E q5H (E q5J (E (X 2047 Yh) (E (X 2047 V1) (E jI (E (X 2047 A8) a4))))))))))) wS
lemma q5L:a2 b2 ah 14 ah:=e8 e6 e9 (I (I (H d3))) N2
lemma q5M:a2 b2 ag 14 ag:=e8 e6 e9 (F (I (H d3))) Vf
lemma q5N:V gb ap 9:=O (G (F (H d3))) Dn
lemma q5O:V ae4 ap 9:=O (H (F (H d3))) Di
lemma wT:a5 dq il gn cl 2080 2080 10 [] Ry ap=true:=by decide +kernel
lemma q5P:a2 dq ap 10 []:=a9 (G (H j4)) (E q5N (E q5O a4)) wT
lemma q5Q:V 11995754507 ak 8:=O (I (F (H d3))) Uo
lemma wU:a5 dq il gn cl 2080 2145 10 [ci] Rz ak=true:=by decide +kernel
lemma q5R:a2 dq ak 10 [ci]:=a9 (H (H j4)) (E Yi (E q5Q a4)) wU
lemma wV:a5 dq il gn cl 2080 2145 10 [ck,ci] Sa af=true:=by decide +kernel
lemma q5S:a2 dq af 10 [ck,ci]:=a9 (I (H j4)) (E Fe (E K8 a4)) wV
lemma q5T:V ae4 ag 9:=O (F (F (H d3))) Dn
lemma wW:a5 dq il gn cl 2080 2080 10 [cn,ck,ci] Sb ag=true:=by decide +kernel
lemma q5U:a2 dq ag 10 [cn,ck,ci]:=a9 (F (H j4)) (E Di (E q5T a4)) wW
lemma wX:a5 dq il gn cl 32 33 10 [cn,cf,ck,ci] Sc ao=true:=by decide +kernel
lemma q5V:a2 dq ao 10 [cn,cf,ck,ci]:=a9 (G (I j4)) (E O4 a4) wX
lemma wY:a5 dq il gn cl 32 33 10 [4032,cn,cf,ck,ci] Sd al=true:=by decide +kernel
lemma q5W:a2 dq al 10 [4032,cn,cf,ck,ci]:=a9 (H (I j4)) (E Sm a4) wY
lemma wZ:a5 dq il gn cl 32 33 10 [4032,cm,cn,cf,ck,ci] Se aj=true:=by decide +kernel
lemma q5X:a2 dq aj 10 [4032,cm,cn,cf,ck,ci]:=a9 (I (I j4)) (E K9 a4) wZ
lemma Q0:a7 sr 7:=a8 (O (h8 (G (I d3))) (Z W5))
lemma q5Y:a7 46171077355 8:=a8 (O (h8 (g6 (G (I d3)))) (Z Wc))
lemma Yj:a7 ae3 8:=a8 (O (g6 (g6 (G (I d3)))) (Z A7))
lemma q5Z:a7 gc 5:=a8 (O (G (H (I d3))) (Z t1))
lemma q60:a7 44023585344 5:=a8 (O (H (H (I d3))) (Z Dq))
lemma q61:a7 mr 5:=a8 (O (I (H (I d3))) (Z y9))
lemma q62:a7 vb 5:=a8 (O (F (H (I d3))) (Z v9))
lemma Q1:a7 ss 5:=a8 (O (G (I (I d3))) (Z A6))
set_option maxHeartbeats 0 in
lemma xA:a5 dq il gn cl dg ai6 10 [63,4032,cm,cn,cf,ck,ci] Sf U=true:=by decide +kernel
lemma q63:a2 dq U 10 [63,4032,cm,cn,cf,ck,ci]:=a9 (F (I j4)) (E (Z Ct) (E (Z Q0) (E (Z H2) (E (Z A7) (E (Z q5Y) (E (Z Yj) (E (Z q5Z) (E (Z n2) (E (Z X7) (E (Z D5) (E (Z u3) (E (Z p0) (E (Z q2) (E (Z Vx) (E (Z q60) (E (Z q61) (E (Z q62) (E (Z Q1) a4)))))))))))))))))) xA
lemma q64:a2 dq U 10 [4032,cm,cn,cf,ck,ci]:=b5 63 (G (F (I b3))) q5X (b4 (H (I (I d3))) q63)
lemma q65:a2 dq U 10 [4032,cn,cf,ck,ci]:=b5 cm (I (F (G c5))) q5W (b4 (I (I (I d3))) q64)
lemma q66:a2 dq U 10 [cn,cf,ck,ci]:=b5 4032 (F (I (G c5))) q5V (b4 (F (I (I d3))) q65)
lemma q67:a2 dq U 10 [cn,ck,ci]:=b5 cf (H (I (G b9))) q5U (b4 (G (F (I d3))) q66)
lemma q68:a2 dq U 10 [ck,ci]:=b5 cn (H (H (I b3))) q5S (b4 (H (F (I d3))) q67)
lemma q69:a2 dq U 10 [ci]:=b5 ck (F (H (G b9))) q5R (b4 (I (F (I d3))) q68)
lemma q6a:a2 dq U 10 []:=b5 ci (G (I (I b3))) q5P (b4 (F (I (I b8))) q69)
lemma q6b:a7 dq 10:=a8 (e3 q6a)
lemma Yk:a7 af0 7:=a8 (O (F (F (I d3))) (Z n3))
lemma gI:a5 dt sg po ca cx aq6 8 [] Jc af=true:=by decide +kernel
lemma mY:a2 dt af 8 []:=a9 (G (F j4)) (E (X 4031 G6) (E (X 4031 w6) (E (X 4031 p3) (E (X 4031 P4) (E (X 4031 Q1) (E (X 4031 A6) (E (X 4031 Cu) (E (X 4031 I7) (E (X 4031 P3) (E (X 4031 V7) (E G3 (E w4 (E W2 a4))))))))))))) gI
lemma gJ:a5 dt sg po ca cy 0x8e18618a28a28a2 8 [cn] Jd U=true:=by decide +kernel
lemma mZ:a2 dt U 8 [cn]:=a9 (H (F j4)) (E (Z G6) (E (Z w6) (E (Z p3) (E (Z P4) (E (Z Q1) (E (Z A6) (E (Z Cu) (E (Z I7) (E (Z P3) (E (Z V7) a4)))))))))) gJ
lemma nA:a2 dt U 8 []:=b5 cn (H (H (I b3))) mY (b4 (G (G (H d0))) mZ)
lemma Yl:a7 dt 8:=a8 (e3 nA)
lemma Ym:a7 mt 5:=a8 (O (h8 (G (F d3))) (Z t1))
lemma Yn:a7 af7 6:=a8 (O (h8 (g6 (G (F d3)))) (Z I7))
lemma gG:a5 dl gx gm cd de aa1 10 [] Ja ao=true:=by decide +kernel
lemma mW:a2 dl ao 10 []:=a9 (I (F j4)) (E (X 4093 V8) (E (X 4093 Q0) (E (X 4093 Yk) (E (X 4093 Yl) (E (X 4093 n2) (E (X 4093 z6) (E (X 4093 p3) (E (X 4093 X7) (E (X 4093 Ym) (E (X 4093 z7) (E (X 4093 w6) (E (X 4093 n4) (E (X 4093 Yn) (E (X 4093 I7) (E (X 4093 Eh) (E (X 4093 P3) (E (X 4093 Dp) (E (X 4093 w7) (E O4 a4))))))))))))))))))) gG
lemma gH:a5 dl gx gm cd dg ai8 10 [4032] Jb U=true:=by decide +kernel
lemma mX:a2 dl U 10 [4032]:=a9 (F (F j4)) (E (Z V8) (E (Z Q0) (E (Z Yk) (E (Z Yl) (E (Z n2) (E (Z z6) (E (Z p3) (E (Z X7) (E (Z Ym) (E (Z z7) (E (Z w6) (E (Z n4) (E (Z Yn) (E (Z I7) (E (Z Eh) (E (Z P3) (E (Z Dp) (E (Z w7) a4)))))))))))))))))) gH
lemma q6c:a2 dl U 10 []:=b5 4032 (F (I (G c5))) mW (b4 (H (H (F b9))) mX)
lemma q6d:a7 dl 10:=a8 (e3 q6c)
lemma xB:a5 er np mo cd 2080 2145 10 [] Sg aj=true:=by decide +kernel
lemma q6e:a2 er aj 10 []:=a9 (h8 (G m9)) (E Et (E N5 a4)) xB
lemma xC:a5 er np mo cd 2080 2145 10 [63] Sh aq=true:=by decide +kernel
lemma q6f:a2 er aq 10 [63]:=a9 (h8 (g6 (G m9))) (E Vg (E Yo a4)) xC
lemma xD:a5 er np mo cd 32 32 10 [63,ch] Si al=true:=by decide +kernel
lemma q6g:a2 er al 10 [63,ch]:=a9 (g6 (g6 (G m9))) (E Vl a4) xD
lemma q6h:V dk ar 9:=O (g6 (g6 (G (F d3)))) Yd
lemma q6i:V ds ar 9:=O (G (H (F d3))) Un
lemma xE:a5 er np mo cd 2080 2080 10 [63,cm,ch] Sj ar=true:=by decide +kernel
lemma q6j:a2 er ar 10 [63,cm,ch]:=a9 (h8 (H m9)) (E q6h (E q6i a4)) xE
lemma q6k:a7 uy 8:=a8 (O (H (H (F d3))) (Z P9))
lemma q6l:a7 40349204517 5:=a8 (O (I (H (F d3))) (Z J2))
lemma q6m:a7 889409589 6:=a8 (O (F (H (F d3))) (Z A8))
set_option maxHeartbeats 0 in
lemma xF:a5 er np mo cd ct 0x239249249248618a0 10 [63,cm,ce,ch] Sk U=true:=by decide +kernel
lemma q6n:a2 er U 10 [63,cm,ce,ch]:=a9 (h8 (g6 (H m9))) (E (Z V9) (E (Z V1) (E (Z Wu) (E (Z q6k) (E (Z x3) (E (Z Z2) (E (Z q6l) (E (Z u0) (E (Z v9) (E (Z W6) (E (Z q6m) a4))))))))))) xF
lemma q6o:a2 er U 10 [63,cm,ch]:=b5 ce (I (F (I b3))) q6j (b4 (G (I (F d3))) q6n)
lemma q6p:a2 er U 10 [63,ch]:=b5 cm (I (F (G c5))) q6g (b4 (G (F (F c3))) q6o)
lemma q6q:a2 er U 10 [63]:=b5 ch (I (G (I b3))) q6f (b4 (I (F (F c3))) q6p)
lemma q6r:a2 er U 10 []:=b5 63 (G (F (I b3))) q6e (b4 (I (G (H b3))) q6q)
lemma q6s:a7 er 10:=a8 (e3 q6r)
lemma Yp:a7 ae0 7:=a8 (O (H (I (F d3))) (Z W5))
lemma Yq:a7 ad8 8:=a8 (O (I (I (F d3))) (Z I2))
lemma fB:a5 nz aj9 af1 js cy 0x9a49658628a38e0 11 [] Hv ag=true:=by decide +kernel
lemma kD:a2 nz ag 11 []:=a9 (g6 (g6 (H m9))) (E (X 3967 I3) (E (X 3967 Yp) (E (X 3967 Q0) (E (X 3967 Yq) (E (X 3967 Eq) (E (X 3967 Es) (E (X 3967 w5) (E (X 3967 Q1) (E (X 3967 I6) (E Xm a4)))))))))) fB
set_option maxHeartbeats 0 in
lemma fC:a5 nz aj9 af1 js cz 0x249658628a38e0 11 [cf] Hw U=true:=by decide +kernel
lemma kE:a2 nz U 11 [cf]:=a9 (h8 (I m9)) (E (Z I3) (E (Z Yp) (E (Z Q0) (E (Z Yq) (E (Z Eq) (E (Z Es) (E (Z w5) (E (Z Q1) (E (Z I6) a4))))))))) fC
lemma kF:a2 nz U 11 []:=b5 cf (H (I (G b9))) kD (b4 (F (I (G d3))) kE)
lemma q6t:a7 nz 11:=a8 (e3 kF)
lemma q6u:a7 32723560350 11:=a8 (O (F (I (F d3))) (Z q6t))
lemma q6v:a7 49073356845 7:=a8 (O (G (F (F d3))) (Z V2))
lemma fV:a5 es oh mq cw ct 0x238649249218628a2 8 [] Ip ag=true:=by decide +kernel
lemma lV:a2 es ag 8 []:=a9 (h8 (g6 (I m9))) (E (X 3967 j5) (E (X 3967 I0) (E (X 3967 p0) (E (X 3967 E1) (E (X 3967 A8) (E (X 3967 q4) (E (X 3967 y7) (E (X 3967 q3) (E (X 3967 q6) (E Ve (E U2 a4))))))))))) fV
lemma hJ:a5 es oh mq cw cp 0x8638e49249218628a2 8 [cf] Ka ai=true:=by decide +kernel
lemma oH:a2 es ai 8 [cf]:=a9 (g6 (g6 (I m9))) (E (X 3071 j5) (E (X 3071 I0) (E (X 3071 p0) (E (X 3071 E1) (E (X 3071 A8) (E (X 3071 q4) (E (X 3071 y7) (E (X 3071 q3) (E (X 3071 q6) (E X3 (E P5 (E X4 a4)))))))))))) hJ
lemma iM:a5 es oh mq cw cy 0x7e49249218628a2 8 [cf,cc] Kv ap=true:=by decide +kernel
lemma pJ:a2 es ap 8 [cf,cc]:=a9 (G (F m9)) (E (X 2047 j5) (E (X 2047 I0) (E (X 2047 p0) (E (X 2047 E1) (E (X 2047 A8) (E (X 2047 q4) (E (X 2047 y7) (E (X 2047 q3) (E (X 2047 q6) (E Um a4)))))))))) iM
lemma jA:a5 es oh mq cw ct 0x208e49249218628a2 8 [cf,cc,ci] Lj af=true:=by decide +kernel
lemma pZ:a2 es af 8 [cf,cc,ci]:=a9 (H (F m9)) (E (X 4031 j5) (E (X 4031 I0) (E (X 4031 p0) (E (X 4031 E1) (E (X 4031 A8) (E (X 4031 q4) (E (X 4031 y7) (E (X 4031 q3) (E (X 4031 q6) (E r6 (E N7 a4))))))))))) jA
lemma jB:a5 es oh mq cw cz 0x249249218628a2 8 [cn,cf,cc,ci] Lk U=true:=by decide +kernel
lemma qA:a2 es U 8 [cn,cf,cc,ci]:=a9 (I (F m9)) (E (Z j5) (E (Z I0) (E (Z p0) (E (Z E1) (E (Z A8) (E (Z q4) (E (Z y7) (E (Z q3) (E (Z q6) a4))))))))) jB
lemma pK:a2 es U 8 [cf,cc,ci]:=b5 cn (H (H (I b3))) pZ (b4 (H (F (F d3))) qA)
lemma oI:a2 es U 8 [cf,cc]:=b5 ci (G (I (I b3))) pJ (b4 (I (F (F d3))) pK)
lemma lW:a2 es U 8 [cf]:=b5 cc (F (I (G b9))) oH (b4 (F (F (F d3))) oI)
lemma lX:a2 es U 8 []:=b5 cf (H (I (G b9))) lV (b4 (F (I (G d3))) lW)
lemma q6w:a7 es 8:=a8 (e3 lX)
abbrev Lv:=g1 b2 ef Sl (B 4095)
abbrev qO:=o7 b2 ef fh cb ej
abbrev Bq:List e7:=[⟨0,Nat.sub th (d6 Lv),Lv⟩]
abbrev r4:=Bq.flatMap (fun s=>m2 b2 cb ej 13 (true,s))
abbrev r3:=S8 b2 ef fh cb ej 13
set_option maxHeartbeats 0 in
lemma eJ:(r4.take 3).all (r3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eK:((r4.drop 3).take 3).all (r3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eL:((r4.drop 6).take 1).all (r3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eM:((r4.drop 7).take 1).all (r3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eN:((r4.drop 8).take 5).all (r3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eO:((r4.drop 13).take 5).all (r3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eP:((r4.drop 18).take 6).all (r3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eQ:((r4.drop 24).take 3).all (r3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eR:(r4.drop 27).all (r3)=true:=by decide +kernel
lemma jF:r4.all (r3)=true:=Af eJ (u4 eK (u4 eL (u4 eM (u4 eN (u4 eO (u4 eP (u4 eQ eR)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xG:Bq.all (qO 14)=true:=Q9 b2 ef fh cb ej 11 Bq (by decide +kernel) jF
lemma q6x:a2 b2 (B 4095) 14 (B 4095):=x5 (F (F m9)) (E (X 4095 q6b) (E (X 4095 q6d) (E (X 4095 q6s) (E (X 4095 I3) (E (X 4095 q6u) (E (X 4095 Ee) (E (X 4095 Yf) (E (X 4095 V3) (E (X 4095 A3) (E (X 4095 D4) (E (X 4095 Uq) (E (X 4095 q6v) (E (X 4095 V1) (E (X 4095 n3) (E (X 4095 N1) (E (X 4095 P1) (E (X 4095 O7) (E (X 4095 q6w) (E (X 4095 P0) (E (X 4095 M8) (E (X 4095 Ye) (E (X 4095 Dr) (E (X 4095 V8) (E (X 4095 Yr) (E (X 4095 P2) (E (X 4095 X2) (E (X 4095 I4) (E (X 4095 t5) (E (X 4095 Wt) (E (X 4095 V2) (E (X 4095 A7) (E (X 4095 Xx) (E (X 4095 Yj) a4))))))))))))))))))))))))))))))))) xG
abbrev dF:List ℕ:=[4029,3069,3581,2045,3837,3965,4093,4030,3070,3582,2046,3838,3966,4094,3999,3039,3551,2015,3807,3935,4063,4027,3067,3579,2043,3835,3963,4091,4023,3063,3575,2039,3831,3959,4087,4015,3055,3567,2031,3823,3951,4079,4031,3071,3583,2047,3839,3967,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dJ:a3 b2 f1 fh cb 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cG:(m1 cb 0 0 14 [] b2 (g1 b2 f1 [] U)).all (fun s=>dF.any (fun m=>s.ws.map Y.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cJ:a7 b2 14:=cI dJ e6 cG (E q6T (E q6U (E q70 (E q79 (E q7f (E q7g (E yC (E yH (E yS (E zY (E zZ (E qv (E qw (E qy (E q1G (E q1M (E q1N (E q1P (E q1Q (E q2a (E q2g (E q2h (E q2i (E q2k (E q2l (E q2m (E q2n (E q3P (E q4c (E q5a (E q5b (E q5c (E q5l (E q5m (E q5n (E q5o (E q5p (E q5q (E q5r (E q5s (E q5t (E q5u (E q5v (E q5x (E q5D (E q5K (E q5L (E q5M (E q6x a4)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev S7:List (Nat×Nat):=[]
abbrev x8:Nat:=ef
lemma Gm:x8≠0/\x8≠b2:=by decide +kernel
lemma bU:x0 (Hg.map (fun p=>(x8:ℕ).testBit (6*p.1.val+p.2.val)))=x8:=by decide +kernel
lemma cS:g4 S7 b2=b2:=by decide +kernel
lemma cF:g4 S7 x8=f1&&&b2:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cE:(I9 b2).image (g4 S7)=I9 b2:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Be g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(7938485736:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,f7 b2 (I9 b2) (e2 v6 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp dK i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:e2 v6 i=0
      . exact Or.inl hx0
      . by_cases hx1:e2 v6 i=b2
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (cN Hl (Nat.le_of_not_lt h))
 have hfin:e2 (K5 C.gates v6) C.output=x8:=by
  rw [← bU,e2,cU,List.map_map]
  congr 1;unfold v6;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=R8 (nu2:=1) (cV x8 C.gates hF Gm.1 Gm.2 12 v6 (I9 b2) Hl dZ hinv C.output hfin) hs (by rw [Zx];exact hN)
 have moved:=Fr S7 b2 x8 14 1 (I9 b2) hb
 rw [cS,cF,cE] at moved
 exact cJ moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem eV (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (7938485736:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124848__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Bf:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[0,10]⟩,⟨.or,[4,11]⟩,⟨.or,[5,7]⟩,⟨.or,[1,14]⟩,⟨.or,[2,14]⟩,⟨.or,[6,16]⟩,⟨.and,[13,17]⟩,⟨.or,[9,18]⟩,⟨.or,[16,13]⟩,⟨.and,[12,20]⟩,⟨.or,[19,21]⟩,⟨.and,[15,22]⟩,⟨.or,[15,22]⟩,⟨.not,[23]⟩,⟨.and,[25,24]⟩],26⟩
theorem eU:PEqualNP.MetaComplexity.FanInTwo Bf:=by
 intro g hg
 simp only [Bf,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124848__k15_aux
open PEqualNP.Outside.V_meta_124848__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124848__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7938485736 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7938485736 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Bf, eU, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => eV C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
