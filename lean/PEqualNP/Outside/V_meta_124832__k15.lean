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
namespace PEqualNP.Outside.V_meta_124832__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def f9:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>f9 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,f9 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,f9 k (nu - 1) (insert z av))
def g9:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>g9 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,g9 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,g9 u (un - 1) (insert z av0) av)
def Hb (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def k8 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Hb bop uop isU A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def f2:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (k8 bop uop false s z s'/\f2 nu zs s') \/
   (0 < nu/\k8 bop uop true s z s'/\f2 (nu - 1) zs s')
variable {bop uop goal}
theorem y0 {k nu1 nu2:ℕ} {av:Finset α} (h:f9 bop uop goal k nu1 av) (hle:nu1 ≤ nu2) :
  f9 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hle)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail hle⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem Q5 {k n nu1 nu2:ℕ} {av:Finset α} (h:f9 bop uop goal k nu1 av)
  (hle:k ≤ n) (hnu:nu1 ≤ nu2):f9 bop uop goal n nu2 av:=by
 have h1:f9 bop uop goal k nu2 av:=y0 h hnu
 induction hle with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem D2 {k nu:ℕ} {av1 av2:Finset α} (h:f9 bop uop goal k nu av1) (hsub:av1 ⊆ av2) :
  f9 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem Z3 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:g9 bop uop u un av0 av1) (hsub:av2 ⊆ av1):g9 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,ha,z,hz,ih tail⟩)
theorem Fy {u un m mn:ℕ} {av0 av:Finset α}
  (hr:g9 bop uop u un av0 av) (hb:f9 bop uop goal m mn av) :
  f9 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using y0 (D2 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
  . have hsub:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,hsub ▸ ih tail⟩)
theorem Fk {u un:ℕ} {av0 av:Finset α} (h:g9 bop uop u un av0 av) :
 g9 bop uop (u+1) un av0 av:=Or.inl h
theorem Fn {u un:ℕ} {av0 av:Finset α} (h:g9 bop uop u un av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  g9 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,x,hx,w,hw,ih tail⟩)
theorem Fo {u un:ℕ} {av0 av:Finset α} (h:g9 bop uop u un av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  g9 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . have heq:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [heq] using ih tail⟩)
theorem Fh {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:g9 bop uop u un av0 s) (hs:k8 bop uop isU s z s') :
  g9 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases hok with ⟨a,b,hab,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using Z3 (Fn hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 | true =>
  rcases hok with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using Z3 (Fo hr ha hz) (Finset.insert_subset_insert z hsub)
theorem Fi {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:f2 bop uop goal nu1 zs s) (hle:nu1 ≤ nu2) :
  f2 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
  . exact ⟨s',Or.inl ⟨hst,ih htl hle⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,hst,ih htl (by omega)⟩⟩
theorem Fw {k nu:ℕ} {av:Finset α} (h:f9 bop uop goal k nu av) :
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
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,Fi htr (by omega)⟩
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
theorem Fa {nu:ℕ} {zs:List α} {s:Finset α} (h:f2 bop uop goal nu zs s) :
  f9 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hseq,rfl⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hseq,rfl⟩,htl⟩⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,D2 hb hsub⟩)
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,rfl,hz⟩
    exact Or.inr (Or.inr ⟨hpos,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,D2 hb hsub⟩)
theorem l4 {nu:ℕ} {zs:List α} {s:Finset α} (h:f2 bop uop goal nu zs s) :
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
theorem Ye (D:α->Prop) (hd:D goal)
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
theorem Yf (D:α->Prop) (hd:D goal)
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
theorem Z5 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:f2 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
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
def I1 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,Hb bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def h7:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (I1 bop uop false ls s z s'/\h7 nu z zs s') \/
   (0 < nu/\I1 bop uop true ls s z s'/\h7 (nu - 1) z zs s')
variable {bop uop goal}
theorem i5 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:h7 bop uop goal nu ls zs s) :
  f2 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
  . exact ⟨s',Or.inr ⟨hpos,⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
theorem Ym {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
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
lemma Zi {isU1 isU2:Bool} {s0 s1 e3:Finset ℕ} {z1 z2:ℕ}
  (h1:k8 bop uop isU1 s0 z1 s1) (h2:k8 bop uop isU2 s1 z2 e3)
  (hnot:¬ I1 bop uop isU2 z1 s1 z2 e3) :
  (∃ s' ⊆ s0,k8 bop uop isU1 s' z1 e3) \/
  (z2 < z1/\∃ sm,k8 bop uop isU2 s0 z2 sm/\k8 bop uop isU1 sm z1 e3):=by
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
def D7:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\D7 xs ys)
 | _,_=>False
lemma Yl (pfx:List ℕ) {xs ys:List ℕ} (h:D7 xs ys) :
  D7 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Zr:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ D7 ys xs:=by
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
   (k8 bop uop false s0 z sm/\m0 bop uop un zs sm s) \/
   (0 < un/\k8 bop uop true s0 z sm/\m0 bop uop (un - 1) zs sm s)
lemma Yv {u1 u2:ℕ} {p q:List ℕ} {s0 s1 e3:Finset ℕ}
  (h1:m0 bop uop u1 p s0 s1) (h2:m0 bop uop u2 q s1 e3) :
  m0 bop uop (u1+u2) (p++q) s0 e3:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Zj {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 e3:Finset ℕ} {z:ℕ}
  (h1:m0 bop uop un p s0 s1) (h2:k8 bop uop isU s1 z e3) :
  m0 bop uop (un+isU.toNat) (p++[z]) s0 e3:=by
 apply Yv h1
 cases isU with
 | false=>exact ⟨e3,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨e3,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Xy {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:m0 bop uop u1 p s0 s1) (h2:f2 bop uop goal u2 q s1) :
  f2 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Yg {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:m0 bop uop un p s0 s) :
  g9 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 e3:Finset ℕ),
   g9 bop uop u un0 av0 s1->m0 bop uop un1 p s1 e3 ->
   g9 bop uop (u+p.length) (un0+un1) av0 e3:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 e3 hr htr
   rcases htr with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 e3 hr htr
   rcases htr with ⟨sm,⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
   . have hr':=Fh hr hst
     have res:=ih (u+1) un0 un1 sm e3 (by simpa using hr') htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Fh hr hst
     have res:=ih (u+1) (un0+1) (un1 - 1) sm e3 (by simpa using hr') htl
     have heq:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [heq] at res
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s hsub h
lemma Ya:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  m0 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\m0 bop uop u_prev L s_cur s_prev/\k8 bop uop isU1 s_prev z1 s:=by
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
lemma Yt {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ f2 bop uop goal nu_tot zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,f2 bop uop goal nu_tot ys s')->¬ D7 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx ≤ nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   m0 bop uop un_pfx pfx s0 s ->
   f2 bop uop goal nu_sfx sfx s ->
   h7 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum heq_full hlen hreach htr
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl ≤ nu_sfx ->
    k8 bop uop isU2 s z2 s_next ->
    f2 bop uop goal nu_tl sfx s_next ->
    I1 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    h7 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 hst2 htr_tl
   have hpor2:I1 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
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
      Ya prev_rev.reverse un_pfx z1 s0 s (hp ▸ hreach)
     rcases Zi hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:g9 bop uop prev_rev.reverse.length u_prev av0 s' :=
        Z3 (Yg hs0 hr_prev) hs'sub
       have htr_short:f2 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨hst_short,by simpa using htr_tl⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_short,by simpa using htr_tl⟩⟩
       have hb_tl:f9 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using Fa htr_short
       have hb_all:f9 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        y0 (Fy hr_av hb_tl) (by omega)
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=Fw hb_all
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
        Fi (Xy hr_prev htr_tail) (by omega)
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:D7 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Yl prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':m0 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Zj hreach hst2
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
theorem Zm {k nu:ℕ} {av0:Finset ℕ} (h:f9 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length ≤ k/\∃ s ⊆ av0,h7 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=Fw h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,f2 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t ≤ k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,f2 bop uop goal nu zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ f2 bop uop goal nu zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Zr t (fun xs=>∃ s ⊆ av0,f2 bop uop goal nu xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Yt hs hmin_len hlex_min zs [] 0 nu s (by omega) rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end Por
section Lists
theorem bB {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem bK {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem H4 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 bB L f c h1 h2
theorem C9 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 bK L f s c h1 h2
theorem a5 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem bD {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem P7 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Gt {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma f4 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma f1 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma o2 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem e0 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def c0 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma Q9 (x l:ℕ):c0 x l=(x/64^l) % 64:=by
 unfold c0
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma l6 (x:ℕ):c0 x 0=x % 64:=by rw [Q9];simp
lemma l5 (x l:ℕ):c0 x (l+1)=c0 (x/64) l:=by
 rw [Q9,Q9,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma v5 (x y l:ℕ):c0 (x&&&y) l=c0 x l&&&c0 y l:=by
 unfold c0
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma I3 (x y l:ℕ):c0 (x|||y) l=c0 x l|||c0 y l:=by
 unfold c0
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Fg:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c0 x l+c0 y l < 64) ->
  x+y < 64^L/\∀ l < L,c0 (x+y) l=c0 x l+c0 y l:=by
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
  have htail:∀ l < L,c0 (x/64) l+c0 (y/64) l < 64:=fun l hl=>by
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
lemma i2:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c0 y l ≤ c0 x l) ->
  x - y < 64^L/\∀ l < L,c0 (x - y) l=c0 x l - c0 y l:=by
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
  have htail:∀ l < L,c0 (y/64) l ≤ c0 (x/64) l:=fun l hl=>by
   simpa [l5] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64 ≤ x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c0 b l ≤ c0 a l)->b ≤ a:=by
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
def g1:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g1 L
def g3 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*g3 K rest
lemma v2:∀ (L x:ℕ),x < 64^L ->
  (x&&&g1 L=g1 L<->∀ l < L,32 ≤ c0 x l):=by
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
    | zero=>rw [l6];exact h0
    | succ l=>rw [l5];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [l6] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [l5] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma P8 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K ≤ 30) (hLb:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 19+K) :
  g3 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,c0 (g3 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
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
lemma H6 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma An {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u|||v) ≤ 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Ai {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u&&&v) ≤ 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Zx {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Zc {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Zl {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Zy {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u|||x)|||(v&&&y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Zz {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u&&&x)|||(v|||y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma y1 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def d1 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d7 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f8 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Gr (M a b:ℕ):d1 M a b=d1 M b a:=by
 simp [d1,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma l7 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma m4 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma I2 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma v6 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Fp {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:f8 M' av (a&&&M')) (hb:f8 M' av (b&&&M'))
  (hz:z ∈ d1 M a b) :
  f8 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ d1 M' a' b'):=by
 simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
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
     . rw [m4] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,v6 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,v6 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Fq {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:f8 M' av (a&&&M')) (hz:z ∈ d7 M a) :
  f8 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d7 M' a'):=by
 simp only [d7,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [I2 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def d6 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma n3 (M' w:ℕ):d6 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold d6;simp
theorem Ez {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   f2 (d1 M) (d7 M) target nu zs s ->
   (∀ w ∈ s,f8 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>d6 M' w=true)).card ≤ zs.length /\
    f9 (d1 M') (d7 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av htr hinv
  change s={target} at htr;subst htr
  have hnf:d6 M' target=false:=by
   cases h:d6 M' target
   . rfl
   . rcases (n3 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>d6 M' w=true)=∅:=by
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
    have hinv_rest:∀ w ∈ rest,f8 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>d6 M' w=true)).card ≤
      (rest.filter (fun w=>d6 M' w=true)).card +
      (if d6 M' a=true then 1 else 0)+(if d6 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>d6 M' w=true))
      (rest.filter (fun w=>d6 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>d6 M' w=true)).card ≤
       (if d6 M' a=true then 1 else 0)+(if d6 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>d6 M' w=true)).card =
      (rest.filter (fun w=>d6 M' w=true)).card+(if d6 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:d6 M' a=true->d6 M' b=true->d6 M' z=true:=by
     intro hfa hfb
     rw [n3] at hfa hfb ⊢
     simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [l7]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [m4]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:d6 M' a=true\/d6 M' b=true\/d6 M' z=true
    . have hz_in:f8 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (n3 M' a).mp hfa with h0 | h1
         . simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [l7,h0];left;simp
           . rw [m4,h0,Nat.zero_or];exact hb_inv
         . simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [l7,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [m4,h1,Nat.or_comm,v6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (n3 M' b).mp hfb with h0 | h1
         . simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [l7,h0];left;simp
           . rw [m4,h0,Nat.or_zero];exact ha_inv
         . simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [l7,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [m4,h1,v6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (n3 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,f8 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:d6 M' a <;> cases hfb:d6 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':d6 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':d6 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':d6 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases Fp av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,f8 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,f8 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have hinv_rest:∀ w ∈ rest,f8 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:d6 M' z=d6 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,n3,n3,I2 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>d6 M' w=true)).card ≤
      (rest.filter (fun w=>d6 M' w=true)).card+(if d6 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if d6 M' a=true then {a} else ∅)
      (rest.filter (fun w=>d6 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>d6 M' w=true)).card =
      (rest.filter (fun w=>d6 M' w=true)).card+(if d6 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:d6 M' a=true
    . have hz_in:f8 M' av (z&&&M'):=by
       rcases (n3 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,f8 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,y0 hb' (by omega)⟩
    . rcases Fq hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,f8 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,y0 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z rest,f8 M' (insert (z&&&M') av) (w&&&M'):=by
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
def u8:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*u8 l
theorem Ad (l:List Bool) (i:ℕ):(u8 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [u8]
 | cons b l ih =>
  cases i with
  | zero=>simp only [u8,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [u8];cases b
   . simp
   . simp;omega
def m8 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=u8 (pairs.map fun pq=>w.testBit pq.1)
def m7 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=u8 (pairs.map fun pq=>w.testBit pq.2)
lemma Gd {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma l9 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (m8 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [m8,Ad,Gd]
lemma l8 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (m7 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [m7,Ad,Gd]
lemma bT (pairs:List (ℕ×ℕ)) (a b:ℕ):m8 pairs (a&&&b)=m8 pairs a&&&m8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,l9,l9,l9]
 split_ifs <;> simp
lemma cG (pairs:List (ℕ×ℕ)) (a b:ℕ):m8 pairs (a|||b)=m8 pairs a|||m8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,l9,l9,l9]
 split_ifs <;> simp
lemma bQ (pairs:List (ℕ×ℕ)) (a b:ℕ):m7 pairs (a&&&b)=m7 pairs a&&&m7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,l8,l8,l8]
 split_ifs <;> simp
lemma cA (pairs:List (ℕ×ℕ)) (a b:ℕ):m7 pairs (a|||b)=m7 pairs a|||m7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,l8,l8,l8]
 split_ifs <;> simp
lemma bU {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  m8 pairs (M^^^a)=(2^pairs.length - 1)^^^m8 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,l9,l9]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma bS {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  m7 pairs (M^^^a)=(2^pairs.length - 1)^^^m7 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,l8,l8]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def I4 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def Aj (pq:ℕ×ℕ):Bool :=
 Nat.beq (pq.1/6) (pq.2/6)||Nat.beq (pq.1 % 6) (pq.2 % 6)
def n9 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Aj (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Aj (p,q)).map fun q=>(p,q))
lemma Z8 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ n9 M target cells<->pq ∈ I4 M target cells:=by
 simp only [n9,I4,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter]
 constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Aj (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Ac (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ n9 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 rw [Z8] at hpq
 simp only [I4,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end Encoding
def c7:ℕ:=9223372036854775807
def y3:ℕ:=1267650600228229401496703205375
def Xp {α:Type} (b:Bool) (f:Bool->α):α :=
 Bool.rec (motive:=fun _=>α) (f false) (f true) b
lemma E2 {α:Type} (b:Bool) (f:Bool->α):Xp b f=f b:=by
 cases b <;> rfl
structure X where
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
def i0 (w:X):Prop :=
 w.lo0=w.lo&&&c7/\w.hi0=w.hi&&&c7/\w.s00=w.s0&&&c7
lemma p4 (x y:ℕ):(x&&&c7)&&&(y&&&c7)=(x&&&y)&&&c7:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases x.testBit r <;> cases y.testBit r <;> cases c7.testBit r <;> rfl
lemma n8 (x y:ℕ):(x&&&c7)|||(y&&&c7)=(x|||y)&&&c7:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases x.testBit r <;> cases y.testBit r <;> cases c7.testBit r <;> rfl
lemma t4 (x y:ℕ):(x&&&c7)^^^(y&&&c7)=(x^^^y)&&&c7:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor]
 cases x.testBit r <;> cases y.testBit r <;> cases c7.testBit r <;> rfl
structure d8 where
 ls:ℕ
 pz:ℕ
 ws:List X
 deriving DecidableEq
section FastEval
def c3 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def x9 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem i7 (n:ℕ) (f:ℕ->Bool):c3 n f=f n:=by cases n <;> rfl
theorem w3 {α:Type} (n:ℕ) (f:ℕ->α):x9 n f=f n:=by cases n <;> rfl
def f3 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem h9 (x y:Bool):f3 x y=(x||y):=by cases x <;> rfl
def i4 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def y7 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem bV (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i4 ls a b s=true:=by
 unfold i4;simp only [e0]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem bI (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):y7 ls a s=true:=by
 unfold y7;simp only [e0]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def d5 (d:Bool) (w:X):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b4 (d:Bool) (ws:List X):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (d5 d w) ih) ws
theorem y5 (d:Bool):b4 d []=0:=rfl
theorem m5 (d:Bool) (w:X) (ws:List X):b4 d (w::ws)=(d5 d w)|||b4 d ws:=rfl
theorem Q4 (d:Bool) (l1 l2:List X):b4 d (l1++l2)=b4 d l1|||b4 d l2:=by
 induction l1 with
 | nil=>simp [y5]
 | cons x xs ih=>simp [m5,ih,Nat.or_assoc]
theorem r5 (d:Bool) (ws:List X) (r:ℕ) :
  (b4 d ws).testBit r=ws.any (fun w=>(d5 d w).testBit r):=by
 induction ws with
 | nil=>simp [y5]
 | cons w ws ih=>simp [m5,ih]
def D3 (m60:ℕ) (ws:List X):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun r0 sA=>Nat.beq (Nat.lor r0 sA) m60)
  (fun w tl ih =>
   x9 (Nat.land w.hi w.s1) (fun wA =>
   x9 (b4 true tl) (fun suf =>
   fun r0 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (c3 (Nat.lor r0 w.s0) (fun r1 =>
      c3 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (f3
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
        (Nat.beq r1 r0))))
     true (Nat.beq (Nat.lor r0 sA) m60))))
  ws
def r9 (m60:ℕ) (ws:List X):Bool :=
 Bool.rec (motive:=fun _=>Bool) (D3 m60 ws 0 0) true (Nat.beq (b4 false ws) m60)
def Bb (z:ℕ) (ws:List X):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem cH (z:ℕ) (ws:List X):Bb z ws=(ws.map X.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (Bb z xs) true (Nat.beq z x.tt)=_
  rw [e0,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def g8 (cell z:ℕ) (ws:List X):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Bb z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem Ge {cell z:ℕ} {ws:List X} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map X.tt) :
  g8 cell z ws=true:=by
 unfold g8;simp only [e0,cH]
 have b0:Nat.beq z 0=false:=by
  cases h:Nat.beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:Nat.beq z cell=false:=by
  cases h:Nat.beq z cell
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map X.tt).contains z=false:=by
  cases h:(ws.map X.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,Bool.false_eq_true,↓reduceIte]
def m2 (xs acc:List X) (k:List X->Bool):Bool :=
 List.rec (motive:=fun _=>List X->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem D8 (xs:List X):∀ acc k,m2 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change m2 xs (x::acc) k=_;rw [ih];simp
def n6 (target:ℕ) (ws:List X):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem Gm (target:ℕ) (ws:List X):n6 target ws=(ws.map X.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [n6];rfl
  | cons _ _=>simp [n6]
def o1 (nb:Bool) (target ngoal:ℕ) (ws:List X):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (f3 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (f3 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def t1 (nb:Bool) (cell target ngoal:ℕ) (ws:List X):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (f3 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c3 (Nat.land a.tt b.tt) fun ab =>
     c3 (Nat.lor a.tt b.tt) fun aob =>
      f3 (Nat.beq a.tt target)
      (f3 (Nat.beq b.tt target)
      (f3 (Nat.beq ab target)
      (f3 (Nat.beq aob target)
       (Bool.rec (motive:=fun _=>Bool) false
        (f3 (Nat.beq ab ngoal)
        (f3 (Nat.beq aob ngoal)
         (c3 (Nat.xor cell a.tt) fun na =>
         c3 (Nat.xor cell b.tt) fun nbw =>
          f3 (Nat.beq (Nat.land na b.tt) target)
          (f3 (Nat.beq (Nat.lor na b.tt) target)
          (f3 (Nat.beq (Nat.land a.tt nbw) target)
             (Nat.beq (Nat.lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (c3 (Nat.land a.tt b.tt) fun ab =>
      c3 (Nat.lor a.tt b.tt) fun aob =>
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
def t6 (ws:List X):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem cF (ws:List X):t6 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change t6 _+1=_+1;rw [ih]
def y6 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List X->Bool) (ls z:ℕ) (c:List X):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (r9 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (b4 false c) m60))
  chkT
def E1 (d:Bool):List X->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=E1 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,e3::_=>Nat.lor (d5 d w2) e3::rest
  | _,[]=>[0]
def d4 (ws:List X):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def Au (ws:List X):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
def d9 (ws:List X):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s00 ih) ws
theorem n4 (ws:List X):d4 ws=b4 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (d4 ws)=Nat.lor w.s0 (b4 false ws);rw [ih]
theorem bH (ws:List X):Au ws=b4 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (Au ws)=Nat.lor w.s1 (b4 true ws);rw [ih]
theorem Ah {ws:List X} (h:∀ w ∈ ws,i0 w) :
  d9 ws=d4 ws&&&c7:=by
 induction ws with
 | nil=>simp [d9,d4]
 | cons w ws ih =>
  have hw:=h w (by simp)
  have htl:=ih (fun x hx=>h x (by simp [hx]))
  change (w.s00|||d9 ws)=(w.s0|||d4 ws)&&&c7
  rw [hw.2.2,htl,n8]
def Ae (m60 m63:ℕ) (next:ℕ->ℕ->List X->Bool)
  (a b:X) (pmCut0:ℕ) (pre mid post:List X) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
 c3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
  Bool.rec (motive:=fun _=>Bool) false
   (c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
    c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
    c3 (Nat.xor zlo zhi) fun zs1 =>
    c3 (Nat.land zlo zs1) fun zs0 =>
     Bool.rec (motive:=fun _=>Bool) false
      (m2 mid post fun m=>m2 pre m fun r =>
       next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩::r))
      (Nat.beq (Nat.lor (Nat.lor (Nat.lor (d4 pre) (d4 mid)) (d4 post)) zs0) m60))
   (Nat.beq (Nat.lor (Nat.lor pmCut0 (d9 post)) zs00) m63)
def Af (cell m60 m63 guard pz:ℕ) (next:ℕ->ℕ->List X->Bool) (ws:List X)
  (a b:X) (pmCut0:ℕ) (pre mid post:List X) (isOr:Bool) (tt:ℕ):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 c3 (Nat.lor x y) fun zc =>
 c3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Ae m60 m63 next a b pmCut0 pre mid post isOr tt x y zc pz0)
    (g8 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def q3 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List X->Bool) (ws:List X)
  (a b:X) (pmCut0:ℕ) (pre mid post:List X) (isOr:Bool):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Af cell m60 m63 guard pz next ws a b pmCut0 pre mid post isOr tt)
   (i4 ls a.tt b.tt tt)
def v9 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List X->Bool) (ws:List X)
  (a:X) (pre:List X) (rem mid:List X) (pmCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List X->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut0 =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut0 b.s00)) true
     (q3 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post true))
    true
    (q3 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post false))
  rem mid pmCut0
def y2 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List X->Bool) (ws:List X)
  (rem pre:List X) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List X->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s00)) true
    (v9 cell m60 m63 guard ls pz next ws a pre rest [] preCut0))
  rem pre preCut0
def Ft (m60:ℕ) (next:ℕ->ℕ->List X->Bool)
  (a b:X) (pmCut:ℕ) (pre mid post:List X) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 c3 (Nat.xor zlo zhi) fun zs1 =>
 c3 (Nat.land zlo zs1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
    c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
    c3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
     m2 mid post fun m=>m2 pre m fun r =>
      next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩::r))
   (Nat.beq (Nat.lor (Nat.lor pmCut (d4 post)) zs0) m60)
def Fu (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List X->Bool) (ws:List X)
  (a b:X) (pmCut:ℕ) (pre mid post:List X) (isOr:Bool) (tt:ℕ):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 c3 (Nat.lor x y) fun zc =>
 c3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Ft m60 next a b pmCut pre mid post isOr tt x y zc pz0)
    (g8 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def D1 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List X->Bool) (ws:List X)
  (a b:X) (pmCut:ℕ) (pre mid post:List X) (isOr:Bool):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Fu cell m60 guard pz next ws a b pmCut pre mid post isOr tt)
   (i4 ls a.tt b.tt tt)
def P9 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List X->Bool) (ws:List X)
  (a:X) (pre:List X) (rem mid:List X) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List X->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (D1 cell m60 guard ls pz next ws a b pmCut pre mid post true))
    true
    (D1 cell m60 guard ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def Q0 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List X->Bool) (ws:List X)
  (rem pre:List X) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List X->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (P9 cell m60 guard ls pz next ws a pre rest [] preCut))
  rem pre preCut
def Gx (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List X->Bool)
  (a b:X) (pmCut:ℕ) (pre mid post:List X) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 c3 (Nat.xor zlo zhi) fun zs1 =>
 c3 (Nat.lor (Nat.lor pmCut (Au post)) zs1) fun baseZ =>
  let mk:=fun (k:X->List X->Bool) =>
   c3 (Nat.land zlo zs1) fun zs0 =>
   c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
   c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
   c3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    m2 mid post fun m=>m2 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩ r
  f3
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>y6 m60 false (Nat.beq sz maxNext) next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble (Nat.sub sz 1) maxNext))
  (f3
   (Bool.rec (motive:=fun _=>Bool) false
    (c3 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>y6 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ a.s1) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble sz maxNext))
  (f3
   (Bool.rec (motive:=fun _=>Bool) false
    (c3 (Nat.sub pz0 b.c) fun pzb =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>y6 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pzb (nw::b::r))
       (Nat.beq (Nat.lor baseZ b.s1) m60))
      (Nat.beq (Nat.land pzb guard) guard))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (c3 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>y6 m60 (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next tt pzab (nw::a::b::r))
      (Nat.beq (Nat.land pzab guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))))
def Gy (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List X->Bool) (ws:List X)
  (a b:X) (pmCut:ℕ) (pre mid post:List X) (isOr:Bool) (tt:ℕ):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 c3 (Nat.lor x y) fun zc =>
 c3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Gx m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (g8 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def D9 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List X->Bool) (ws:List X)
  (a b:X) (pmCut:ℕ) (pre mid post:List X) (isOr:Bool):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Gy cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (i4 ls a.tt b.tt tt)
def R3 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List X->Bool) (ws:List X)
  (a:X) (pre:List X) (rem mid:List X) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List X->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (D9 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (D9 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def Am (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List X->Bool) (ws:List X)
  (rem pre:List X) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List X->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
    (R3 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def Go (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List X->Bool)
  (a b:X) (pmCut:ℕ) (pre mid post:List X) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 c3 (Nat.xor zlo zhi) fun zs1 =>
 c3 (Nat.land zlo zs1) fun zs0 =>
 c3 (Nat.lor (Nat.lor pmCut (d4 post)) zs0) fun baseZ =>
  let mk:=fun (k:X->List X->Bool) =>
   c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
   c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
   c3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    m2 mid post fun m=>m2 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩ r
  f3
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble (Nat.sub sz 1) maxNext))
  (f3
   (Bool.rec (motive:=fun _=>Bool) false
    (c3 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>next tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ a.s0) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble sz maxNext))
  (f3
   (Bool.rec (motive:=fun _=>Bool) false
    (c3 (Nat.sub pz0 b.c) fun pzb =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>next tt pzb (nw::b::r))
       (Nat.beq (Nat.lor baseZ b.s0) m60))
      (Nat.beq (Nat.land pzb guard) guard))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (c3 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>next tt pzab (nw::a::b::r))
      (Nat.beq (Nat.land pzab guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))))
def Gp (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List X->Bool) (ws:List X)
  (a b:X) (pmCut:ℕ) (pre mid post:List X) (isOr:Bool) (tt:ℕ):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 c3 (Nat.lor x y) fun zc =>
 c3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Go m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (g8 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def D5 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List X->Bool) (ws:List X)
  (a b:X) (pmCut:ℕ) (pre mid post:List X) (isOr:Bool):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Gp cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (i4 ls a.tt b.tt tt)
def Q7 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List X->Bool) (ws:List X)
  (a:X) (pre:List X) (rem mid:List X) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List X->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (D5 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (D5 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def Ag (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List X->Bool) (ws:List X)
  (rem pre:List X) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List X->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (Q7 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def g6 (pre mid post:List X):List X:=pre.reverse++(mid.reverse++post)
def n7 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List X):List d8 :=
 if chkT then (if Nat.beq (b4 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if r9 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem aP (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List X->Bool) (ls pz:ℕ) (c:List X) :
  y6 m60 chkT chkS next ls pz c=(n7 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold y6 n7;simp only [e0]
 cases chkT <;> cases chkS <;> cases Nat.beq (b4 false c) m60 <;> cases r9 m60 c <;> simp
def g5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List X)
  (a b:X) (sa sb pmCut:ℕ) (r post:List X) (isOr:Bool):List d8 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !i4 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !g8 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let zlo0:=if isOr then Nat.lor a.lo0 b.lo0 else Nat.land a.lo0 b.lo0
 let zhi0:=if isOr then Nat.lor a.hi0 b.hi0 else Nat.land a.hi0 b.hi0
 let zs00:=Nat.land zlo0 (Nat.xor zlo0 zhi0)
 let nw:X:=⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (b4 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then n7 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then n7 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then n7 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then n7 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def h8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List X) (a:X) (sa:ℕ) (pre:List X) :
  List X->List X->ℕ->List d8
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=d5 d b
  let r:=g6 pre mid post
  g5 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  g5 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  h8 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def g7 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List X):List X->List X->ℕ->List d8
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=d5 d a
  h8 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  g7 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma Q6 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem Gq (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List X->Bool)
  (ws:List X) (a b:X) (pmCut:ℕ) (pre mid post:List X) (isOr:Bool) :
  D9 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (g5 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g6 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold D9 Gy Gx g5 g6
 simp only [i7,e0,D8,h9,aP,bH,Bool.true_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases i4 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g8 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          Q6,hd,Bool.and_assoc]
 . cases i4 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g8 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          Q6,hd,Bool.and_assoc]
theorem aH (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List X->Bool)
  (ws:List X) (a:X) (pre:List X) :
  ∀ rem mid pmCut,
   R3 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (h8 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (R3 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (D9 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
   true
   (D9 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  rw [e0,e0,ih,Gq,Gq]
  simp only [h8,d5,e0,List.any_append]
  cases (g5 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g6 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (g5 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g6 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Gj (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List X->Bool)
  (ws:List X) :
  ∀ rem pre preCut,
   Am cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (g7 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (Am cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s1)) true
   (R3 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  rw [e0,ih,aH]
  simp only [g7,d5,e0,List.any_append]
  cases (h8 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Gi (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List X->Bool)
  (ws:List X) (a b:X) (pmCut:ℕ) (pre mid post:List X) (isOr:Bool) :
  D5 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (g5 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (g6 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold D5 Gp Go g5 g6
 simp only [i7,e0,D8,h9,n7,n4,Bool.false_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases i4 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g8 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          Q6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
 . cases i4 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g8 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          Q6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem Zw (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List X->Bool)
  (ws:List X) (a:X) (pre:List X) :
  ∀ rem mid pmCut,
   Q7 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (h8 cell m60 guard false maxNext sz ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (Q7 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (D5 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
   true
   (D5 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  rw [e0,e0,ih,Gi,Gi]
  simp only [h8,d5,e0,List.any_append]
  cases (g5 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (g6 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (g5 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (g6 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Gc (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List X->Bool)
  (ws:List X) :
  ∀ rem pre preCut,
   Ag cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (g7 cell m60 guard false maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (Ag cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (Q7 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  rw [e0,ih,Zw]
  simp only [g7,d5,e0,List.any_append]
  cases (h8 cell m60 guard false maxNext sz ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Gb (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List X->Bool)
  (ws:List X) (a b:X) (pmCut0:ℕ) (pre mid post:List X) (isOr:Bool) :
  q3 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post isOr=true ->
   (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0
    (Nat.lor (d4 pre) (d4 mid)) (g6 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws)=true:=by
 unfold q3 Af Ae g5 g6
 simp only [i7,e0,D8,n4,n7,Bool.false_and]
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
theorem Zk (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List X->Bool)
  (ws:List X) (a:X) (pre:List X) :
  ∀ rem mid pmCut0,
   v9 cell m60 m63 guard ls pz next ws a pre rem mid pmCut0=true ->
    (h8 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid
     (Nat.lor (d4 pre) (d4 mid))).any (fun s=>next s.ls s.pz s.ws)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ h;simp [v9] at h
 | cons b post ih =>
  intro mid pmCut0 h
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (v9 cell m60 m63 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut0 b.s00)) true
    (q3 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post true))
   true
   (q3 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post false)=true at h
  rw [e0,e0] at h
  simp only [h8,d5,e0,List.any_append,Bool.or_eq_true]
  split_ifs at h with hf ht
  . left;left;exact Gb cell m60 m63 guard maxNext ls pz next ws a b pmCut0 pre mid post false hf
  . left;right;exact Gb cell m60 m63 guard maxNext ls pz next ws a b pmCut0 pre mid post true ht
  . right
    have hcut:Nat.lor (Nat.lor (d4 pre) (d4 mid)) b.s0=Nat.lor (d4 pre) (d4 (b::mid)):=by
     change ((d4 pre|||d4 mid)|||b.s0)=(d4 pre|||(b.s0|||d4 mid))
     rw [Nat.or_assoc,Nat.or_comm (d4 mid) b.s0]
    rw [hcut]
    exact ih (b::mid) (Nat.lor pmCut0 b.s00) h
theorem Fv (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List X->Bool)
  (ws:List X) :
  ∀ rem pre preCut0,
   y2 cell m60 m63 guard ls pz next ws rem pre preCut0=true ->
    (g7 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre (d4 pre)).any
     (fun s=>next s.ls s.pz s.ws)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ h;simp [y2] at h
 | cons a rest ih =>
  intro pre preCut0 h
  change Bool.rec (motive:=fun _=>Bool)
   (y2 cell m60 m63 guard ls pz next ws rest (a::pre) (Nat.lor preCut0 a.s00)) true
   (v9 cell m60 m63 guard ls pz next ws a pre rest [] preCut0)=true at h
  rw [e0] at h
  simp only [g7,d5,e0,List.any_append,Bool.or_eq_true]
  split_ifs at h with hi
  . left
    have h0:Nat.lor (d4 pre) (d4 [])=d4 pre:=by
     change d4 pre|||0=d4 pre;simp
    rw [← h0]
    exact Zk cell m60 m63 guard maxNext ls pz next ws a pre rest [] preCut0 hi
  . right
    have hcut:Nat.lor (d4 pre) a.s0=d4 (a::pre):=by
     change d4 pre|||a.s0=a.s0|||d4 pre;rw [Nat.or_comm]
    rw [hcut]
    exact ih (a::pre) (Nat.lor preCut0 a.s00) h
theorem Fm (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List X->Bool)
  (ws:List X) (a b:X) (pre mid post:List X) (isOr:Bool)
  (ha:i0 a) (hb:i0 b) (hpre:∀ w ∈ pre,i0 w) (hmid:∀ w ∈ mid,i0 w)
  (hpost:∀ w ∈ post,i0 w) :
  (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0
   (Nat.lor (d4 pre) (d4 mid)) (g6 pre mid post) post isOr).any
   (fun s=>next s.ls s.pz s.ws)=true ->
  q3 cell m60 (Nat.land m60 c7) guard ls pz next ws a b
   (Nat.lor (d9 pre) (d9 mid)) pre mid post isOr=true:=by
 unfold q3 Af Ae g5 g6
 simp only [i7,e0,D8,n4,n7,Bool.false_and]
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
 have hpm0:Nat.lor (d9 pre) (d9 mid)=(Nat.lor (b4 false pre) (b4 false mid))&&&c7:=by
  change d9 pre|||d9 mid=(b4 false pre|||b4 false mid)&&&c7
  rw [Ah hpre,Ah hmid,n4,n4,n8]
 have hpost0:d9 post=b4 false post&&&c7:=by
  rw [Ah hpost,n4]
 intro h
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,hble0,hble1,hble2,
  Bool.true_and,Bool.false_and,List.append_nil] at h ⊢
 . split_ifs at h with hp hg hf hm60
   . simp at h
   . simp at h
   . simp at h
   . have hm60':=Nat.beq_eq.mp hm60
     have hzs00:Nat.land (Nat.land a.lo0 b.lo0) (Nat.xor (Nat.land a.lo0 b.lo0) (Nat.land a.hi0 b.hi0)) =
       (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))&&&c7:=by
      change (a.lo0&&&b.lo0)&&&((a.lo0&&&b.lo0)^^^(a.hi0&&&b.hi0)) =
       ((a.lo&&&b.lo)&&&((a.lo&&&b.lo)^^^(a.hi&&&b.hi)))&&&c7
      rw [ha.1,hb.1,ha.2.1,hb.2.1,p4,p4,t4,p4]
     have hm63:Nat.beq (Nat.lor (Nat.lor (Nat.lor (d9 pre) (d9 mid)) (d9 post))
       (Nat.land (Nat.land a.lo0 b.lo0) (Nat.xor (Nat.land a.lo0 b.lo0) (Nat.land a.hi0 b.hi0))))
       (Nat.land m60 c7)=true:=by
      rw [Nat.beq_eq,hpm0,hpost0,hzs00]
      change (((b4 false pre|||b4 false mid)&&&c7)|||(b4 false post&&&c7)) |||
       (((a.lo&&&b.lo)&&&((a.lo&&&b.lo)^^^(a.hi&&&b.hi)))&&&c7)=m60&&&c7
      rw [n8,n8];exact congrArg (·&&&c7) hm60'
     have hp':i4 ls a.tt b.tt (Nat.land a.tt b.tt)=true:=by simpa using hp
     have hg':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard=true:=by simpa using hg
     have hf':g8 cell (Nat.land a.tt b.tt) ws=true:=by simpa using hf
     simp only [hp',hg',hf',hm63,hm60,↓reduceIte];simpa using h
   . simp at h
 . split_ifs at h with hp hg hf hm60
   . simp at h
   . simp at h
   . simp at h
   . have hm60':=Nat.beq_eq.mp hm60
     have hzs00:Nat.land (Nat.lor a.lo0 b.lo0) (Nat.xor (Nat.lor a.lo0 b.lo0) (Nat.lor a.hi0 b.hi0)) =
       (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))&&&c7:=by
      change (a.lo0|||b.lo0)&&&((a.lo0|||b.lo0)^^^(a.hi0|||b.hi0)) =
       ((a.lo|||b.lo)&&&((a.lo|||b.lo)^^^(a.hi|||b.hi)))&&&c7
      rw [ha.1,hb.1,ha.2.1,hb.2.1,n8,n8,t4,p4]
     have hm63:Nat.beq (Nat.lor (Nat.lor (Nat.lor (d9 pre) (d9 mid)) (d9 post))
       (Nat.land (Nat.lor a.lo0 b.lo0) (Nat.xor (Nat.lor a.lo0 b.lo0) (Nat.lor a.hi0 b.hi0))))
       (Nat.land m60 c7)=true:=by
      rw [Nat.beq_eq,hpm0,hpost0,hzs00]
      change (((b4 false pre|||b4 false mid)&&&c7)|||(b4 false post&&&c7)) |||
       (((a.lo|||b.lo)&&&((a.lo|||b.lo)^^^(a.hi|||b.hi)))&&&c7)=m60&&&c7
      rw [n8,n8];exact congrArg (·&&&c7) hm60'
     have hp':i4 ls a.tt b.tt (Nat.lor a.tt b.tt)=true:=by simpa using hp
     have hg':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard=true:=by simpa using hg
     have hf':g8 cell (Nat.lor a.tt b.tt) ws=true:=by simpa using hf
     simp only [hp',hg',hf',hm63,hm60,↓reduceIte];simpa using h
   . simp at h
theorem Yi (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List X->Bool)
  (ws:List X) (a:X) (pre:List X) (ha:i0 a) (hpre:∀ w ∈ pre,i0 w) :
  ∀ rem mid,(∀ w ∈ rem,i0 w)->(∀ w ∈ mid,i0 w) ->
   (h8 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid
    (Nat.lor (d4 pre) (d4 mid))).any (fun s=>next s.ls s.pz s.ws)=true ->
   v9 cell m60 (Nat.land m60 c7) guard ls pz next ws a pre rem mid
    (Nat.lor (d9 pre) (d9 mid))=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ _ h;simp [h8] at h
 | cons b post ih =>
  intro mid hrem hmid h
  have hb:i0 b:=hrem b (by simp)
  have hpost:∀ w ∈ post,i0 w:=fun w hw=>hrem w (by simp [hw])
  simp only [h8,d5,e0,List.any_append,Bool.or_eq_true] at h
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (v9 cell m60 (Nat.land m60 c7) guard ls pz next ws a pre post (b::mid)
     (Nat.lor (Nat.lor (d9 pre) (d9 mid)) b.s00)) true
    (q3 cell m60 (Nat.land m60 c7) guard ls pz next ws a b (Nat.lor (d9 pre) (d9 mid)) pre mid post true))
   true
   (q3 cell m60 (Nat.land m60 c7) guard ls pz next ws a b (Nat.lor (d9 pre) (d9 mid)) pre mid post false)=true
  rw [e0,e0]
  rcases h with (hf | ht) | hr
  . rw [Fm cell m60 guard maxNext ls pz next ws a b pre mid post false ha hb hpre hmid hpost hf];simp
  . rw [Fm cell m60 guard maxNext ls pz next ws a b pre mid post true ha hb hpre hmid hpost ht];simp
  . have hcut:Nat.lor (Nat.lor (d4 pre) (d4 mid)) b.s0=Nat.lor (d4 pre) (d4 (b::mid)):=by
     change ((d4 pre|||d4 mid)|||b.s0)=(d4 pre|||(b.s0|||d4 mid))
     rw [Nat.or_assoc,Nat.or_comm (d4 mid) b.s0]
    have hcut0:Nat.lor (Nat.lor (d9 pre) (d9 mid)) b.s00=Nat.lor (d9 pre) (d9 (b::mid)):=by
     change ((d9 pre|||d9 mid)|||b.s00)=(d9 pre|||(b.s00|||d9 mid))
     rw [Nat.or_assoc,Nat.or_comm (d9 mid) b.s00]
    rw [hcut] at hr;rw [hcut0]
    have hih:=ih (b::mid) hpost (fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw' <;> [exact hb;exact hmid w hw']) hr
    rw [hih];split_ifs <;> rfl
theorem Fb (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List X->Bool)
  (ws:List X) :
  ∀ rem pre,(∀ w ∈ rem,i0 w)->(∀ w ∈ pre,i0 w) ->
   (g7 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre (d4 pre)).any
    (fun s=>next s.ls s.pz s.ws)=true ->
   y2 cell m60 (Nat.land m60 c7) guard ls pz next ws rem pre (d9 pre)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ _ h;simp [g7] at h
 | cons a rest ih =>
  intro pre hrem hpre h
  have ha:i0 a:=hrem a (by simp)
  have hrest:∀ w ∈ rest,i0 w:=fun w hw=>hrem w (by simp [hw])
  simp only [g7,d5,e0,List.any_append,Bool.or_eq_true] at h
  change Bool.rec (motive:=fun _=>Bool)
   (y2 cell m60 (Nat.land m60 c7) guard ls pz next ws rest (a::pre) (Nat.lor (d9 pre) a.s00)) true
   (v9 cell m60 (Nat.land m60 c7) guard ls pz next ws a pre rest [] (d9 pre))=true
  rw [e0]
  rcases h with hi | hr
  . have h0:Nat.lor (d4 pre) (d4 [])=d4 pre:=by change d4 pre|||0=d4 pre;simp
    have h00:Nat.lor (d9 pre) (d9 [])=d9 pre:=by change d9 pre|||0=d9 pre;simp
    rw [← h0] at hi;rw [← h00]
    rw [Yi cell m60 guard maxNext ls pz next ws a pre ha hpre rest [] hrest (fun _ h=>nomatch h) hi];simp
  . have hcut:Nat.lor (d4 pre) a.s0=d4 (a::pre):=by
     change d4 pre|||a.s0=a.s0|||d4 pre;rw [Nat.or_comm]
    have hcut0:Nat.lor (d9 pre) a.s00=d9 (a::pre):=by
     change d9 pre|||a.s00=a.s00|||d9 pre;rw [Nat.or_comm]
    rw [hcut] at hr;rw [hcut0]
    have hih:=ih (a::pre) hrest (fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw' <;> [exact ha;exact hpre w hw']) hr
    rw [hih];split_ifs <;> rfl
theorem Fl (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List X->Bool)
  (ws:List X) (a b:X) (pmCut:ℕ) (pre mid post:List X) (isOr:Bool) :
  D1 cell m60 guard ls pz next ws a b pmCut pre mid post isOr =
   (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g6 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold D1 Fu Ft g5 g6
 simp only [i7,e0,D8,n4,n7,Bool.false_and]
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
       cases g8 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (b4 false post)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) m60 <;> simp
 . cases i4 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g8 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (b4 false post)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) m60 <;> simp
theorem Yh (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List X->Bool)
  (ws:List X) (a:X) (pre:List X) :
  ∀ rem mid pmCut,
   P9 cell m60 guard ls pz next ws a pre rem mid pmCut =
    (h8 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (P9 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (D1 cell m60 guard ls pz next ws a b pmCut pre mid post true))
   true
   (D1 cell m60 guard ls pz next ws a b pmCut pre mid post false)=_
  rw [e0,e0,ih,Fl cell m60 guard maxNext,Fl cell m60 guard maxNext]
  simp only [h8,d5,List.any_append]
  cases (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g6 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g6 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem P6 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List X->Bool)
  (ws:List X) :
  ∀ rem pre preCut,
   Q0 cell m60 guard ls pz next ws rem pre preCut =
    (g7 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (Q0 cell m60 guard ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (P9 cell m60 guard ls pz next ws a pre rest [] preCut)=_
  rw [e0,ih,Yh cell m60 guard maxNext]
  simp only [g7,d5,List.any_append]
  cases (h8 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem aK (d:Bool):∀ ws:List X,
  E1 d ws=match ws with | []=>[] | _::tl=>b4 d tl::E1 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold E1
   simp only [ih];rfl
def Hc (m60 m63 guard:ℕ) (maxNext sz:ℕ) (next0:ℕ->ℕ->List X->Bool)
  (a:X) (preCut0:ℕ) (pre post:List X) (tt pz0:ℕ):Bool :=
 (c3 (Nat.xor m60 a.lo) fun zlo =>
  c3 (Nat.xor m60 a.hi) fun zhi =>
  c3 (Nat.land a.hi a.s1) fun zs0 =>
  c3 (Nat.lor (Nat.lor preCut0 (d4 post)) zs0) fun baseZ0 =>
  let mk:=fun (k:X->List X->Bool) =>
   c3 (Nat.xor m63 a.lo0) fun zlo0 =>
   c3 (Nat.xor m63 a.hi0) fun zhi0 =>
   c3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    m2 pre post fun r=>k ⟨tt,zlo,zhi,zs0,a.s1,zlo0,zhi0,zs00,a.b,a.a,a.c⟩ r
  f3
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>next0 tt pz0 (nw::r))
     (Nat.beq baseZ0 m60))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (c3 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>next0 tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ0 a.s0) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble (Nat.succ sz) maxNext)))
def Hd (cell m60 m63 guard:ℕ) (maxNext sz pz:ℕ) (next0:ℕ->ℕ->List X->Bool) (ws:List X)
  (a:X) (preCut0:ℕ) (pre post:List X) (tt:ℕ):Bool :=
 c3 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Hc m60 m63 guard maxNext sz next0 a preCut0 pre post tt pz0)
    (g8 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def R6 (cell m60 m63 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List X->Bool) (ws:List X)
  (a:X) (preCut0:ℕ) (pre post:List X):Bool :=
 c3 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Hd cell m60 m63 guard maxNext sz pz next0 ws a preCut0 pre post tt)
   (y7 ls a.tt tt)
def Az (cell m60 m63 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List X->Bool) (ws:List X)
  (rem pre:List X) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List X->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (R6 cell m60 m63 guard maxNext sz ls pz next0 ws a preCut0 pre post))
  rem pre preCut0
def y4 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List X) (a:X) (preCut0:ℕ) (r post:List X):List d8 :=
 let tt:=Nat.xor cell a.tt
 if !y7 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !g8 cell tt ws then [] else
 let m63:=Nat.land m60 c7
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let zlo0:=Nat.xor m63 a.lo0
 let zhi0:=Nat.xor m63 a.hi0
 let zs00:=Nat.land zlo0 (Nat.xor zlo0 zhi0)
 let nw:X:=⟨tt,zlo,zhi,zs0,a.s1,zlo0,zhi0,zs00,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (b4 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def q4 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List X):List X->List X->ℕ->List d8
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  y4 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  q4 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
theorem bW (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List X->Bool)
  (ws:List X) (a:X) (preCut0:ℕ) (pre post:List X) :
  R6 cell m60 (Nat.land m60 c7) guard maxNext sz ls pz next0 ws a preCut0 pre post =
   (y4 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any
    (fun s=>next0 s.ls s.pz s.ws):=by
 unfold R6 Hd Hc y4
 simp only [i7,e0,D8,h9,n4]
 cases y7 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
     cases g8 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append]
       congr 1
       . cases Nat.ble sz maxNext <;>
         cases Nat.beq (Nat.lor (Nat.lor preCut0 (b4 false post)) (Nat.land a.hi a.s1)) m60 <;> simp
       . cases Nat.ble (Nat.succ sz) maxNext <;>
         cases Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) guard) guard <;>
         cases Nat.beq (Nat.lor (Nat.lor (Nat.lor preCut0 (b4 false post)) (Nat.land a.hi a.s1)) a.s0) m60 <;> simp
theorem Gw (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List X->Bool)
  (ws:List X) :
  ∀ rem pre preCut0,
   Az cell m60 (Nat.land m60 c7) guard maxNext sz ls pz next0 ws rem pre preCut0 =
    (q4 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool)
   (Az cell m60 (Nat.land m60 c7) guard maxNext sz ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (R6 cell m60 (Nat.land m60 c7) guard maxNext sz ls pz next0 ws a preCut0 pre post)=_
  rw [e0,ih,bW]
  simp only [q4,List.any_append]
  cases (y4 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
def R0 (cell target m60 m63:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ)
  (next0:ℕ->ℕ->List X->Bool) (ls pz:ℕ) (ws:List X):Bool :=
 c3 (t6 ws) fun sz =>
  c3 (Nat.succ nk) fun maxNext =>
   f3 (n6 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (Ag cell m60 guard maxNext sz ls pz next0 ws ws [] 0)
      (Bool.rec (motive:=fun _=>Bool)
       (y2 cell m60 m63 guard ls pz next0 ws ws [] 0)
       (Q0 cell m60 guard ls pz next0 ws ws [] 0)
       isSmall)
      (Nat.beq sz (Nat.succ maxNext)))
     (Nat.beq (d4 ws) m60))
def R2 (cell target m60 m63:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ)
  (next0 next1:ℕ->ℕ->List X->Bool) (ls pz:ℕ) (ws:List X):Bool :=
 c3 (t6 ws) fun sz =>
  c3 (Nat.succ nk) fun maxNext =>
   f3 (n6 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (f3 (Am cell m60 guard maxNext sz ls pz next1 ws ws [] 0)
        (Az cell m60 m63 guard maxNext sz ls pz next0 ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool)
       (y2 cell m60 m63 guard ls pz next0 ws ws [] 0)
       (Q0 cell m60 guard ls pz next0 ws ws [] 0)
       isSmall)
      (Nat.beq (d4 ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def i6 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List X->Bool)×(ℕ->ℕ->List X->Bool) :=
 x9 (Nat.land m60 c7) fun m63 =>
  Xp (Nat.ble m60 y3) fun isSmall =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List X->Bool)×(ℕ->ℕ->List X->Bool))
    (fun _ _ ws=>n6 target ws,fun _ _ ws=>n6 target ws)
    (fun k ih =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List X->Bool)×(ℕ->ℕ->List X->Bool))
      (fun _ _ ws=>o1 false target ngoal ws,fun _ _ ws=>o1 true target ngoal ws)
      (fun k1 _ =>
       Nat.rec (motive:=fun _=>(ℕ->ℕ->List X->Bool)×(ℕ->ℕ->List X->Bool))
        (fun _ _ ws=>t1 false cell target ngoal ws,fun _ _ ws=>t1 true cell target ngoal ws)
        (fun k2 _ =>
         Prod.rec (motive:=fun _=>(ℕ->ℕ->List X->Bool)×(ℕ->ℕ->List X->Bool))
          (fun ih0 ih1 =>
           (R0 cell target m60 m63 isSmall guard (Nat.succ (Nat.succ k2)) ih0,
            R2 cell target m60 m63 isSmall guard (Nat.succ (Nat.succ k2)) ih0 ih1))
          ih)
        k1)
      k)
def g0 (cell target ngoal m60 guard:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List X):Bool :=
 if nb then (i6 cell target ngoal m60 guard k).2 ls pz ws
 else (i6 cell target ngoal m60 guard k).1 ls pz ws
theorem Q1 (cell target ngoal m60 guard k:ℕ) :
  i6 cell target ngoal m60 guard (k+3) =
   (R0 cell target m60 (Nat.land m60 c7) (Nat.ble m60 y3) guard (k+2)
    (i6 cell target ngoal m60 guard (k+2)).1,
    R2 cell target m60 (Nat.land m60 c7) (Nat.ble m60 y3) guard (k+2)
    (i6 cell target ngoal m60 guard (k+2)).1
    (i6 cell target ngoal m60 guard (k+2)).2):=by
 unfold i6;rw [w3,E2]
def m6 (cell m60 guard nk:ℕ) (p:Bool×d8):List (Bool×d8) :=
 let sz:=t6 p.2.ws
 let maxNext:=Nat.succ nk
 if !p.1||Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (b4 false p.2.ws) m60 then
   (g7 cell m60 guard false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (g7 cell m60 guard true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (q4 cell m60 guard maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
theorem aW (cell target ngoal m60 guard k2:ℕ) (p:Bool×d8) :
  g0 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (n6 target p.2.ws||(m6 cell m60 guard (Nat.succ (Nat.succ k2)) p).any
    (fun q=>g0 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases hnb:p.1
 . unfold g0 m6
   simp only [hnb,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,Q1]
   unfold R0
   simp only [i7,h9,e0,n4,Gc,Bool.or_eq_true]
   intro h
   rcases h with hg | hrest
   . exact Or.inl hg
   . right
     cases hc:Nat.beq (b4 false p.2.ws) m60
     . simp [hc] at hrest
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at hrest ⊢
       cases hsz:Nat.beq (t6 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
       . simp only [hsz,↓reduceIte,Bool.false_eq_true] at hrest;exact hrest
       . simp only [hsz,↓reduceIte] at hrest
         rw [Nat.beq_eq.mp hsz]
         cases hm:Nat.ble m60 y3
         . simp only [hm,↓reduceIte,Bool.false_eq_true] at hrest
           exact Fv cell m60 (Nat.land m60 c7) guard (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz
            (i6 cell target ngoal m60 guard (Nat.succ (Nat.succ k2))).1 p.2.ws p.2.ws [] 0 hrest
         . simp only [hm,↓reduceIte] at hrest
           rw [P6 cell m60 guard (Nat.succ (Nat.succ (Nat.succ k2)))] at hrest
           exact hrest
 . unfold g0 m6
   simp only [hnb,↓reduceIte,Bool.not_true,Bool.false_or,Q1]
   unfold R2
   simp only [i7,h9,e0,n4,Gj,Gw,Bool.or_eq_true]
   intro h
   rcases h with hg | hrest
   . exact Or.inl hg
   . right
     cases hsz:Nat.beq (t6 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . simp only [hsz,↓reduceIte,Bool.false_eq_true,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true] at hrest ⊢
       exact hrest
     . simp only [hsz,↓reduceIte] at hrest ⊢
       cases hc:Nat.beq (b4 false p.2.ws) m60
       . simp [hc] at hrest
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at hrest ⊢
         rw [Nat.beq_eq.mp hsz]
         cases hm:Nat.ble m60 y3
         . simp only [hm,↓reduceIte,Bool.false_eq_true] at hrest
           exact Fv cell m60 (Nat.land m60 c7) guard (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz
            (i6 cell target ngoal m60 guard (Nat.succ (Nat.succ k2))).1 p.2.ws p.2.ws [] 0 hrest
         . simp only [hm,↓reduceIte] at hrest
           rw [P6 cell m60 guard (Nat.succ (Nat.succ (Nat.succ k2)))] at hrest
           exact hrest
theorem Zv (cell target ngoal m60 guard k:ℕ) (nb:Bool) (st0:d8)
  (hlow:∀ w ∈ st0.ws,i0 w) :
  (n6 target st0.ws||(m6 cell m60 guard (k+2) (nb,st0)).any
   (fun q=>g0 cell target ngoal m60 guard (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   g0 cell target ngoal m60 guard (k+3) nb st0.ls st0.pz st0.ws=true:=by
 cases nb
 . unfold g0 m6
   simp only [Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,Q1]
   unfold R0
   simp only [i7,h9,e0,n4,Gc,Bool.or_eq_true]
   intro h
   rcases h with hg | hrest
   . exact Or.inl hg
   . right
     cases hc:Nat.beq (b4 false st0.ws) m60
     . simp [hc] at hrest
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at hrest ⊢
       cases hsz:Nat.beq (t6 st0.ws) (Nat.succ (Nat.succ (k+2)))
       . simp only [hsz,↓reduceIte,Bool.false_eq_true];exact hrest
       . simp only [hsz,↓reduceIte]
         rw [Nat.beq_eq.mp hsz] at hrest
         cases Nat.ble m60 y3
         . exact Fb cell m60 guard (Nat.succ (k+2)) st0.ls st0.pz
            (i6 cell target ngoal m60 guard (k+2)).1 st0.ws st0.ws [] hlow (fun _ h=>nomatch h) hrest
         . rw [P6 cell m60 guard (Nat.succ (k+2))];exact hrest
 . unfold g0 m6
   simp only [↓reduceIte,Bool.not_true,Bool.false_or,Q1]
   unfold R2
   simp only [i7,h9,e0,n4,Gj,Gw,Bool.or_eq_true]
   intro h
   rcases h with hg | hrest
   . exact Or.inl hg
   . right
     cases hsz:Nat.beq (t6 st0.ws) (Nat.succ (Nat.succ (k+2)))
     . simp only [hsz,↓reduceIte,Bool.false_eq_true,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true] at hrest ⊢
       exact hrest
     . simp only [hsz,↓reduceIte] at hrest ⊢
       cases hc:Nat.beq (b4 false st0.ws) m60
       . simp [hc] at hrest
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at hrest ⊢
         rw [Nat.beq_eq.mp hsz] at hrest
         cases Nat.ble m60 y3
         . exact Fb cell m60 guard (Nat.succ (k+2)) st0.ls st0.pz
            (i6 cell target ngoal m60 guard (k+2)).1 st0.ws st0.ws [] hlow (fun _ h=>nomatch h) hrest
         . rw [P6 cell m60 guard (Nat.succ (k+2))];exact hrest
theorem Fd (cell target ngoal m60 guard k2:ℕ) (ps:List (Bool×d8))
  (hgoal:ps.all (fun p=>!n6 target p.2.ws)=true)
  (hkids:(ps.flatMap (m6 cell m60 guard (Nat.succ (Nat.succ k2)))).all
   (fun q=>!g0 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!g0 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at hgoal hkids ⊢
 intro p hp
 have hg:n6 target p.2.ws=false:=by simpa using hgoal p hp
 rw [Bool.not_eq_true']
 cases h:g0 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso
   have himp:=aW cell target ngoal m60 guard k2 p h
   rw [hg,Bool.false_or,List.any_eq_true] at himp
   obtain ⟨q,hq,hnq⟩:=himp
   have hm:q ∈ ps.flatMap (m6 cell m60 guard (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩
   have:=hkids q hm
   simp [hnq] at this
theorem Fj (cell target ngoal m60 guard k2:ℕ) (rs:List d8)
  (hgoal:rs.all (fun s=>!n6 target s.ws)=true)
  (hkids:(rs.flatMap (fun s=>m6 cell m60 guard (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!g0 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!g0 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Fd cell target ngoal m60 guard k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using hgoal)
  (by simpa [List.flatMap_map,Function.comp] using hkids)
 simpa [List.all_map,Function.comp] using h1
def d3 (ws:List X):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def q5 (m60 guard binit k:ℕ) (l:List X):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (d3 l)) guard) guard &&
 Nat.beq (b4 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then r9 m60 l else true)
end FastEval
section Soundness
def I6 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,c0 x l ≤ 1/\(c0 x l=1->P l)
structure c8 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:X):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=m8 pairs w.tt
 hhi:w.hi=m7 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 hlo0:w.lo0=w.lo&&&c7
 hhi0:w.hi0=w.hi&&&c7
 hs00:w.s00=w.s0&&&c7
 ha:I6 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:I6 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma aZ {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:X}
 (hw:c8 M pairs lanes w):i0 w:=⟨hw.hlo0,hw.hhi0,hw.hs00⟩
lemma r4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:X}
  (hw:c8 M pairs lanes w) :
  I6 w.c lanes.length (fun l=>d6 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ y1 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,I3]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=An ha1 hb1
 refine ⟨h1,fun he=>(n3 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma v3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:X}
  (hw:c8 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,l9,l8]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Q2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:X}
  (hw:c8 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,l9,l8]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma H9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:X}
  (hw:c8 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,l9,l8]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma bY {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:X}
  (ha:c8 M pairs lanes a) (hb:c8 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  c8 M pairs lanes ⟨tt,lo,hi,s0,s1,a.lo0&&&b.lo0,a.hi0&&&b.hi0,(a.lo0&&&b.lo0)&&&((a.lo0&&&b.lo0)^^^(a.hi0&&&b.hi0)),xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_,rfl⟩
 . rw [l7,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,bT]
 . rw [ha.hhi,hb.hhi,bQ]
 . dsimp only;rw [ha.hlo0,hb.hlo0,p4]
 . dsimp only;rw [ha.hhi0,hb.hhi0,p4]
 . dsimp only;rw [ha.hlo0,hb.hlo0,ha.hhi0,hb.hhi0,p4,p4,t4,p4]
 . refine ⟨y1 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [I3]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=An u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [l7]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨H6 ha.hb.1,fun l hl=>?_⟩
   rw [v5]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=Ai u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [l7,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma cI {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:X}
  (ha:c8 M pairs lanes a) (hb:c8 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  c8 M pairs lanes ⟨tt,lo,hi,s0,s1,a.lo0|||b.lo0,a.hi0|||b.hi0,(a.lo0|||b.lo0)&&&((a.lo0|||b.lo0)^^^(a.hi0|||b.hi0)),xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_,rfl⟩
 . rw [m4,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,cG]
 . rw [ha.hhi,hb.hhi,cA]
 . dsimp only;rw [ha.hlo0,hb.hlo0,n8]
 . dsimp only;rw [ha.hhi0,hb.hhi0,n8]
 . dsimp only;rw [ha.hlo0,hb.hlo0,ha.hhi0,hb.hhi0,n8,n8,t4,p4]
 . refine ⟨H6 ha.ha.1,fun l hl=>?_⟩
   rw [v5]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=Ai u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [m4,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨y1 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [I3]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=An u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [m4]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,v6 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,v6 (by rw [Nat.and_assoc,Nat.and_self])]
lemma bZ {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:X}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:c8 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let m63:=m60&&&c7
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  let lo0:=m63^^^a.lo0
  let hi0:=m63^^^a.hi0
  c8 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,lo0,hi0,lo0&&&(lo0^^^hi0),a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,bU (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,bS (fun pq h=>(hM_p pq h).2)]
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
 . dsimp only;rw [ha.hlo0,t4]
 . dsimp only;rw [ha.hhi0,t4]
 . dsimp only;rw [ha.hlo0,ha.hhi0,t4,t4,t4,p4]
   rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,l9,l8]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> cases c7.testBit r <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [I2 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [I2 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Yo {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:X}
  (ha:c8 M pairs lanes a) (hb:c8 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c0 (a.c&&&b.c) l ≤ c0 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,v5,I3]
 . exact Zc h1 h2 h3 h4
 . exact Zl h1 h2 h3 h4
lemma bN (M p q a b z:ℕ) (hz:z ∈ d1 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bX (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d7 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d7,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma D6 (M p q a b z:ℕ) (hz:z ∈ d1 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bE (M p q a b z:ℕ) (hz:z ∈ d1 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma D0 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List X} (hwf:∀ w ∈ ws,c8 M pairs lanes w)
  (h:f2 (d1 M) (d7 M) target nu zs (ws.map X.tt).toFinset) :
  b4 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [r5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Ye (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (bN M pairs[r].1 pairs[r].2) (bX M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [H9 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d5 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [H9 (hwf w hw)] at hwr;simp [hr] at hwr
lemma Z6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List X} (hwf:∀ w ∈ ws,c8 M pairs lanes w)
  (h:f2 (d1 M) (d7 M) target 0 zs (ws.map X.tt).toFinset) :
  b4 false ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [r5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Yf (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (D6 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [v3 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d5 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [v3 (hwf w hw)] at hwr;simp [hr] at hwr
lemma H8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List X} (hnd:(ws.map X.tt).Nodup)
  (hwf:∀ w ∈ ws,c8 M pairs lanes w)
  (h:f2 (d1 M) (d7 M) target nu zs (ws.map X.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k+1) :
  b4 false ws=2^pairs.length - 1:=by
 have hcard_le:=l4 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [r5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Z5 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (D6 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [v3 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d5 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [v3 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Xz {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),f2 (d1 M) (d7 M) target nu zs s->s.card=zs.length ->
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
      obtain ⟨w,hw,hd⟩:=Z5 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (D6 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases D6 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases D6 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases bE M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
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
    obtain ⟨w,hw,hd⟩:=Z5 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (D6 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma R1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List X) (hwf:∀ w ∈ rest,c8 M pairs lanes w)
  (R S:Finset ℕ) (r0 sA:ℕ)
  (hR:R ⊆ (rest.map X.tt).toFinset) (hS:S ⊆ (rest.map X.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor r0 sA) (b4 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,f1,f1]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,r5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [H9 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [H9 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(d5 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(d5 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [H9 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Yj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List X),(ws.map X.tt).Nodup->(∀ w ∈ ws,c8 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (r0 sA:ℕ),
   R ⊆ (ws.map X.tt).toFinset->S ⊆ (ws.map X.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) ->
   D3 (2^pairs.length - 1) ws r0 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S r0 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1)=true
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
  intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
  have hnd':w.tt ∉ rest.map X.tt/\(rest.map X.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c8 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (x9 (Nat.land w.hi w.s1) (fun wA=>x9 (b4 true rest) (fun suf =>
   fun r0 sA=>Bool.rec (c3 (Nat.lor r0 w.s0) (fun r1=>c3 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (f3
     (Bool.rec false (D3 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (D3 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (D3 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (D3 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 r0))))
    true (Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1))))) r0 sA=true
  simp only [w3,i7,e0]
  by_cases hdone:Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map X.tt).toFinset->A.erase w.tt ⊆ (rest.map X.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length ≤ r->(Nat.lor r0 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [f1,Nat.testBit_lor,v3 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length ≤ r->r0.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [f1,Nat.testBit_lor,f4,Q2 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor r0 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [f1,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [f1,Nat.testBit_lor,v3 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),r0.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [f1,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [f1,Nat.testBit_lor,f4,Q2 hwf_w];simp [hr,hu1,hu2]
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
       . right;left;rw [f1,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,f1,Nat.testBit_lor,v3 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [f1,Nat.testBit_lor,f4,Q2 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=R1 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
         . left;rw [f1,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [f1,Nat.testBit_lor,v3 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,f1,Nat.testBit_lor,f4,Q2 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=R1 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,h9,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map X.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=R1 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map X.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=R1 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma Z4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List X} (hnd:(ws.map X.tt).Nodup)
  (hwf:∀ w ∈ ws,c8 M pairs lanes w)
  (h:f2 (d1 M) (d7 M) target nu zs (ws.map X.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k) :
  r9 (2^pairs.length - 1) ws=true:=by
 unfold r9;rw [e0]
 by_cases h0:Nat.beq (b4 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=l4 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=H8 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Xz hp zs nu (ws.map X.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Yj ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma Z7 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List X}
  (hnd:(ws.map X.tt).Nodup)
  (h:f2 (d1 M) (d7 M) target nb.toNat zs (ws.map X.tt).toFinset) (hle:zs.length ≤ 1) :
  o1 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=P7 hnd h
  simp [o1,h9,ha]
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
    have hs':(ws.map X.tt).toFinset={a,b}:=by simpa using hs
    have hlen:ws.length=2:=by
     rw [← List.length_map X.tt,← List.toFinset_card_of_nodup hnd,hs',Finset.card_pair hab]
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
     simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [o1,h9,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [o1,h9,Bool.or_eq_true,Nat.beq_eq,f4];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [o1,h9,Bool.or_eq_true,Nat.beq_eq,f1];right;rw [h1,h2,Nat.or_comm,← he]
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
     have hs':(ws.map X.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=P7 hnd hs'
     simp only [d7,Finset.mem_filter,Finset.mem_singleton] at hz
     have hae:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
     simp [o1,h9,hx,hae]
lemma Fr {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List X}
  (hnd:(ws.map X.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:f2 (d1 M) (d7 M) target nb.toNat zs (ws.map X.tt).toFinset) (hle:zs.length ≤ 2) :
  t1 nb M target (M^^^target) ws=true:=by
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
 . have hr1:=Z7 hnd h h1
   cases ws with
   | nil=>simp [o1] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [t1,o1] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [o1,h9,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [t1,i7,h9,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [o1] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=l4 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    have hex2:∃ isU1 isU2 s1 e3,
      isU1.toNat+isU2.toNat ≤ nb.toNat /\
      k8 (d1 M) (d7 M) isU1 (ws.map X.tt).toFinset z1 s1 /\
      k8 (d1 M) (d7 M) isU2 s1 z2 e3/\e3={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨e3,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩ | ⟨hp1,hs1,⟨e3,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩⟩
     . exact ⟨false,false,s1,e3,by simp,hs1,hs2,htl⟩
     . exact ⟨false,true,s1,e3,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,false,s1,e3,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,true,s1,e3,by cases nb <;> simp at hp1 hp2,hs1,hs2,htl⟩
    obtain ⟨isU1,isU2,s1,e3,hnu12,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩:=hex2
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
       simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
       simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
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
       simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
       have htz:target=z1&&&w\/target=z1|||w:=by
        rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact hz2.1
        . rcases hz2.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have habsorb:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [t1,i7,h9,Bool.or_eq_true,Nat.beq_eq,f4,f1]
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
        simp only [t1,i7,h9,Bool.or_eq_true,Nat.beq_eq,f4,f1,o2]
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
        simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
        have htz:target=z1&&&w\/target=z1|||w:=by
         rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact hz2.1
         . rcases hz2.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [t1,i7,h9,Bool.or_eq_true,Nat.beq_eq,f4,f1,o2]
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
       simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
       have htz:target=z1&&&c\/target=z1|||c:=by
        rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact hz2.1
        . rcases hz2.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [t1,i7,h9,Bool.or_eq_true,Nat.beq_eq,f4,f1]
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
def e2 (ws:List X) (l:ℕ):ℕ:=(ws.map fun w=>c0 w.c l).sum
lemma Yu {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List X} (hnd:(ws.map X.tt).Nodup) (hwf:∀ w ∈ ws,c8 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  e2 ws l ≤ ((ws.map X.tt).toFinset.filter (fun t=>d6 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [e2]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c8 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(r4 hwf_w).2 l hl
  simp only [e2,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map X.tt).toFinset.filter (fun t=>d6 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:d6 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold e2 at iht;omega
  . have hc0:c0 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
def k9 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List X):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  c0 pz l ≤ 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu ≤ 1 /\
   g9 (d1 M_l) (d7 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,f8 M_l av (w.tt&&&M_l)) /\
   c0 pz l+lb_l+e2 ws l=32+u+k
lemma Zd {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List X}
  (h:k9 avM_fn lanes k nu2 pz ws) (hle:nu1 ≤ nu2) :
  k9 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩
 obtain ⟨h62,u,un,av,hun,hr,hav,heq⟩:=h.2 l hl
 exact ⟨h62,u,un,av,by omega,hr,hav,heq⟩
lemma I0 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f9 (d1 p.1) (d7 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List X}
  (hnd:(ws.map X.tt).Nodup) (hwf:∀ w ∈ ws,c8 M pairs lanes w)
  (hinv:k9 avM_fn lanes k nu pz ws)
  (htr:f2 (d1 M) (d7 M) target nu zs (ws.map X.tt).toFinset) (hle:zs.length ≤ k) :
  pz&&&g1 lanes.length=g1 lanes.length:=by
 rw [v2 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map X.tt).toFinset,f8 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Ez hsub_l ht0_l ht1_l zs nu (ws.map X.tt).toFinset av htr hav_fs
 have hb_all:=Fy hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2 ≤ u+m:=by
  by_contra hlt
  exact hno (Q5 hb_all (by omega) hun)
 have hfc:=Yu hnd hwf hl
 omega
lemma Yq {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List X} {a b:X} :
  ∀ (l1 acc:List X) (accCut:ℕ) (post:List X) (c:d8),
   (c ∈ g5 cell m60 guard d maxNext sz ls pz ws a b (d5 d a) (d5 d b)
      (Nat.lor accCut (b4 d l1)) (g6 pre (l1.reverse++acc) post) post false \/
    c ∈ g5 cell m60 guard d maxNext sz ls pz ws a b (d5 d a) (d5 d b)
      (Nat.lor accCut (b4 d l1)) (g6 pre (l1.reverse++acc) post) post true) ->
   c ∈ h8 cell m60 guard d maxNext sz ls pz ws a (d5 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,h8,List.mem_append,List.reverse_nil,y5,f1,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,h8,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d5 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,m5,f1,Nat.or_assoc] using hc
lemma Yr {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List X} {a b:X} :
  ∀ (l0 acc:List X) (accCut:ℕ) (l1 post:List X) (c:d8),
   (c ∈ g5 cell m60 guard d maxNext sz ls pz ws a b (d5 d a) (d5 d b)
      (Nat.lor (Nat.lor accCut (b4 d l0)) (b4 d l1)) (g6 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ g5 cell m60 guard d maxNext sz ls pz ws a b (d5 d a) (d5 d b)
      (Nat.lor (Nat.lor accCut (b4 d l0)) (b4 d l1)) (g6 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ g7 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,g7,List.mem_append,List.reverse_nil,y5,f1,Nat.or_zero] at hc ⊢
  left;exact Yq l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,g7,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d5 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,m5,f1,Nat.or_assoc] using hc
lemma Zs {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List X} {a:X} :
  ∀ (l0 acc:List X) (accCut:ℕ) (post:List X) (c:d8),
   c ∈ y4 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut (b4 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ q4 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,q4,List.mem_append,List.reverse_nil,y5,f1,Nat.or_zero] at hc ⊢
  left;exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,q4,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut y.s0) post c
  simpa [List.reverse_cons,List.append_assoc,m5,d5,f1,Nat.or_assoc] using hc
lemma Gf {l1 l2:List X} (hp:l1.Perm l2) (l:ℕ):e2 l1 l=e2 l2 l :=
 (hp.map _).sum_eq
lemma Yd {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List X} {a b nw:X} (isOr:Bool)
  (hwf_a:c8 M pairs lanes a) (hwf_b:c8 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ d1 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:k9 avM_fn lanes (k+1) nu pz ws)
  (hge32:∀ l < lanes.length,32 ≤ c0 pz l)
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
  k9 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,c0 pz0 l ≤ 62 /\
   c0 pz0 l+c0 nw.c l=c0 pz l+c0 (a.c&&&b.c) l):=by
 have hac_bl:=r4 hwf_a
 have hbc_bl:=r4 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=H6 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact y1 (y1 hwf_a.ha.1 hwf_b.ha.1) (H6 hwf_a.hb.1)
  . exact y1 (H6 hwf_a.ha.1) (y1 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,c0 nw.c l ≤ 1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,v5,I3]
  . exact Zy h1 h2 h3 h4
  . exact Zz h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,c0 (a.c&&&b.c) l ≤ 1:=by
  intro l hl;rw [v5]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (Ai h1 h2).1
 have hadd:=Fg lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=i2 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Yo hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,c0 ((pz+(a.c&&&b.c)) - nw.c) l ≤ 62 /\
   31 ≤ c0 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c0 ((pz+(a.c&&&b.c)) - nw.c) l+c0 nw.c l=c0 pz l+c0 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1
  have h32:=hge32 l hl
  have hcz:=hzc_le1 l hl
  have hle_cz:c0 (a.c&&&b.c) l ≤ c0 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu ≤ 1 /\
    g9 (d1 M_l) (d7 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),f8 M_l av' (w.tt&&&M_l)) /\
    c0 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+e2 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:e2 ws l=c0 a.c l+c0 b.c l+e2 r l:=by
   rw [Gf hperm l];simp only [e2,List.map_cons,List.sum_cons];omega
  have hsum_nwr:e2 (nw::r) l=c0 nw.c l+e2 r l:=by
   simp only [e2,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:c0 a.c l=0/\c0 b.c l=0
  . rcases Fp av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,hun,Fk hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:c0 (a.c&&&b.c) l=0:=by rw [v5,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,hun,Fn hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:c0 (a.c&&&b.c) l=0:=by rw [v5,hboth0.1,hboth0.2];rfl
        omega
  . have hone:c0 a.c l=1\/c0 b.c l=1:=by omega
    have hz_in:f8 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (n3 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [l7,h0];left;simp
         . rw [m4,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [l7,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [m4,h1,Nat.or_comm,v6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (n3 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [l7,h0];left;simp
         . rw [m4,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [l7,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [m4,h1,v6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,hun,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Zx hca1 hcb1).2 hone
      rw [v5] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=i2 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:e2 (nw::b::r) l=c0 b.c l+e2 (nw::r) l:=by
    simp only [e2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=i2 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:e2 (nw::a::r) l=c0 a.c l+e2 (nw::r) l:=by
    simp only [e2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=i2 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=i2 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:e2 (nw::a::b::r) l=c0 a.c l+c0 b.c l+e2 (nw::r) l:=by
    simp only [e2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Yk {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List X} {a nw:X}
  (hwf_a:c8 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d7 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:k9 avM_fn lanes (k+1) 1 pz ws)
  (hge32:∀ l < lanes.length,32 ≤ c0 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  k9 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,c0 pz0 l ≤ 62/\c0 pz0 l=c0 pz l - c0 a.c l):=by
 have hac_bl:=r4 hwf_a
 have hsub0:=i2 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 ≤ 1 /\
    g9 (d1 M_l) (d7 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),f8 M_l av' (w.tt&&&M_l)) /\
    c0 (pz - a.c) l+lb_l+e2 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:e2 ws l=c0 a.c l+e2 r l:=by
   rw [Gf hperm l];simp only [e2,List.map_cons,List.sum_cons]
  have hsum_nwr:e2 (nw::r) l=c0 a.c l+e2 r l:=by
   simp only [e2,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:c0 a.c l=0
  . rcases Fq (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Fk hr_av,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Fo hr_av ha' hz',?_,by omega⟩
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
  . have hca1':c0 a.c l=1:=by omega
    have hz_in:f8 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,I2 (hL_sub _ hmem)]
     rcases (n3 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
 . have hsa:=i2 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:e2 (nw::a::r) l=c0 a.c l+e2 (nw::r) l:=by
    simp only [e2,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma aL {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f9 (d1 p.1) (d7 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List X}
  (hnd:(ws.map X.tt).Nodup) (hwf:∀ w ∈ ws,c8 M pairs lanes w)
  (hinv:k9 avM_fn lanes (k+3) nb.toNat pz ws)
  (hpor:h7 (d1 M) (d7 M) target nb.toNat ls zs (ws.map X.tt).toFinset)
  (hle:zs.length ≤ k+3) (hng:ws.map X.tt≠[target]) :
  ∃ (c:d8) (nb':Bool),
   (if !nb||Nat.beq ws.length (k+4) then
     b4 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ g7 M (2^pairs.length - 1) (g1 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ g7 M (2^pairs.length - 1) (g1 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ q4 M (2^pairs.length - 1) (g1 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length ≤ k+2 /\
    (c.ws.map X.tt).Nodup/\(∀ w ∈ c.ws,c8 M pairs lanes w) /\
    k9 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    h7 (d1 M) (d7 M) target nb'.toNat c.ls zs' (c.ws.map X.tt).toFinset:=by
 have htr:=i5 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=P7 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=g1 lanes.length
  have hge32:∀ l < lanes.length,32 ≤ c0 pz l :=
   (v2 lanes.length pz hinv.1).mp (I0 hL_ok hnd hwf hinv htr hle)
  have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at hle;omega
  have hmem_chk:∀ (nu_c:ℕ) (rest:Finset ℕ) (htl_tr:f2 (d1 M) (d7 M) target nu_c zs' (insert z rest))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List X),
    (cws.map X.tt).Nodup->(∀ w ∈ cws,c8 M pairs lanes w) ->
    (cws.map X.tt).toFinset=insert z rest ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ n7 m60 chkT chkS cls cpz cws:=by
   intro nu_c rest htl_tr chkT chkS cls cpz cws hnc hwfc hfc hT hS
   unfold n7;cases chkT
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=Z4 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=H8 hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases hpor with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
            ⟨hpos,⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩⟩
  . have htl_tr:=i5 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htr_card:=l4 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have ha_mem:a_tt ∈ ws.map X.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have hb_mem:b_tt ∈ ws.map X.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
    obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
    have hwab:wa≠wb:=fun he=>hab_tt (congrArg X.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:X} {l0 l1 post:List X},
      nu_out ≤ nb.toNat ->
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map X.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ d1 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      h7 (d1 M) (d7 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List X,(cws.map X.tt).Nodup->(∀ w ∈ cws,c8 M pairs lanes w) ->
       (cws.map X.tt).toFinset=insert z rest->b4 d cws=m60) ->
      ∃ c ∈ g7 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length ≤ k+2 /\
        (c.ws.map X.tt).Nodup/\(∀ w ∈ c.ws,c8 M pairs lanes w) /\
        k9 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        h7 (d1 M) (d7 M) target nu_out c.ls zs' (c.ws.map X.tt).toFinset:=by
     intro d nu_out a b l0 l1 post hnu_le hws hset hz' hpor_ab htl_por_out hcut_c
     have htl_tr_out:=i5 htl_por_out
     let r:=l0++l1++post
     have hperm:ws.Perm (a::b::r):=by
      rw [hws]
      have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle
      have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have hnd_abr:((a::b::r).map X.tt).Nodup:=(hperm.map X.tt).nodup_iff.mp hnd
     have ha_nr:a.tt ∉ r.map X.tt:=fun hm=>(List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
     have hb_nr:b.tt ∉ r.map X.tt:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
     have hr_nd:(r.map X.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
     have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp hnd_abr).1 (by simp [he])
     have hr_len:ws.length=r.length+2:=by simpa using hperm.length_eq
     have hwf_a:c8 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:c8 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,c8 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:g8 M z ws=true :=
      Ge hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:i4 ls a.tt b.tt z=true:=bV ls a.tt b.tt z hpor_ab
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
     let nw:X:=⟨z,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,za,zb,zc⟩
     have hwf_nw:c8 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact bY hwf_a hwf_b
      . subst hz_eq;exact cI hwf_a hwf_b
     have henne:∀ v,v ∈ r.map X.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v
      have hbase:(ws.map X.tt).toFinset=insert a.tt (insert b.tt (r.map X.tt).toFinset):=by
       ext x;simp [(hperm.map X.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map X.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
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
     have hli:=Yd (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm (Zd hinv hnu_le) hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map X.tt).Nodup/\(∀ w ∈ cws,c8 M pairs lanes w) /\
       (cws.map X.tt).toFinset=insert z rest/\cws.length ≤ k+3:=by
      have hz_nr:z ∉ r.map X.tt:=fun hm=>hzr (henne z |>.mp hm).1
      have hz_na:z≠a.tt:=fun he=>hout (hset ▸ by simp [he])
      have hz_nb:z≠b.tt:=fun he=>hout (hset ▸ by simp [he])
      cases hka:keepA <;> cases hkb:keepB
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::r).map X.tt).Nodup:=List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
        have hfs_c:((nw::r).map X.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have hlen_c:(nw::r).length ≤ k+3:=by
         rw [← List.length_map X.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::r,pz0,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::b::r).map X.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_nb,hz_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩
        have hfs_c:((nw::b::r).map X.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have hlen_c:(nw::b::r).length ≤ k+3:=by
         rw [← List.length_map X.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::r).map X.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
        have hfs_c:((nw::a::r).map X.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have hlen_c:(nw::a::r).length ≤ k+3:=by
         rw [← List.length_map X.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::b::r).map X.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nb,hz_nr],List.nodup_cons.mpr ⟨by simp [hab',ha_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩⟩
        have hfs_c:((nw::a::b::r).map X.tt).toFinset=insert z rest:=by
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
         rw [← List.length_map X.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
     obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:=h_cws_def
     have hstep_inv':k9 avM_fn lanes (k+2) nu_out cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=I0 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr_out) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [v2 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(v2 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hsub_le:c0 cpz l ≤ c0 pz0 l:=by
       rw [hcpz_eq]
       have hac_bl:=r4 hwf_a;have hbc_bl:=r4 hwf_b
       have h31:∀ j < lanes.length,31 ≤ c0 pz0 j:=by
        intro j hj
        have hq:c0 pz0 j+c0 nw.c j=c0 pz j+c0 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=hge32 j hj
        have:=(r4 hwf_nw).2 j hj |>.1
        omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(i2 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(i2 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=i2 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=i2 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=h31 j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have hcut:b4 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (b4 d l0)) (b4 d l1)) (b4 d post)=b4 d r:=by
      simp [r,Q4,Nat.or_assoc]
     have hbin:⟨z,cpz,cws⟩ ∈ g5 M m60 gd d (k+3) ws.length ls pz ws a b (d5 d a) (d5 d b)
       (Nat.lor (Nat.lor 0 (b4 d l0)) (b4 d l1)) r post isOr:=by
      unfold g5
      have hpor':i4 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [f4,f1,← hz_eq] using hpor_b
      have hfr':g8 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [f4,f1,← hz_eq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
      have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b4 d l0)) (b4 d l1)) (b4 d post)) (if d then zs1 else zs0) =
        d5 d nw|||b4 d r:=by
       rw [hbase_cut,f1,Nat.or_comm];cases d <;> rfl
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
        Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩:X)=nw:=by
       cases isOr <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,zlo0,zhi0,zs00,za,zb,zc,f4,f1,o2]
      have hz_if:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       cases isOr <;> simp [hz_eq]
      have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))=pz0:=by
       cases isOr <;> rfl
      simp only [hpz0_if,hcond_pz0,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b4 d l0)) (b4 d l1)) (b4 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        d5 d nw|||b4 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,f4,f1,o2] using hbase_eq
      rw [hnw_eq,hz_if,hbase_if]
      simp only [List.mem_append]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
      . subst hcws_eq;subst hcpz_eq
        left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (d5 d nw|||b4 d r) m60=true:=by simpa [Nat.beq_eq,m5] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d5 d nw|||b4 d r) (d5 d b)) m60=true:=by
         rw [Nat.beq_eq,f1,← hcut,m5,m5]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d5 d nw).testBit i <;> cases (b4 d r).testBit i <;> cases (d5 d b).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d5 d nw|||b4 d r) (d5 d a)) m60=true:=by
         rw [Nat.beq_eq,f1,← hcut,m5,m5]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d5 d nw).testBit i <;> cases (b4 d r).testBit i <;> cases (d5 d a).testBit i <;> rfl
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
     have hmem_out:⟨z,cpz,cws⟩ ∈ g7 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ g7 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Yr l0 [] 0 l1 post ⟨z,cpz,cws⟩
       have hrEq:g6 (l0.reverse++[]) l1.reverse post=r:=by simp [g6,r]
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
    . have hcut_ws:b4 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
       . cases nb with
         | false=>exact Z6 hp hwf htr
         | true=>simp at hnb0
       . exact H8 hp hnd hwf htr hle (Nat.beq_eq.mp htight)
      have htl_por0:h7 (d1 M) (d7 M) target 0 z zs' (insert z rest):=by
       rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
       . cases nb with
         | false=>simpa using htl_por
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
         have hwr:ws.length ≤ rest.card+2:=by
          rw [← List.length_map X.tt,← List.toFinset_card_of_nodup hnd,hs]
          have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
          have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have hclen:(insert z rest).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem hzr];omega
         exact Ym htl_por hclen
      have hcut_child:∀ (cws:List X),(cws.map X.tt).Nodup->(∀ w ∈ cws,c8 M pairs lanes w) ->
        (cws.map X.tt).toFinset=insert z rest->b4 false cws=m60:=fun cws _ hwfc hfc =>
       Z6 hp hwfc (hfc ▸ i5 htl_por0)
      obtain ⟨l0,l1,post,hws | hws⟩:=Gt hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws hs hz hpor_pair htl_por0 hcut_child
        exact ⟨c,false,by simp [hmono,hcut_ws,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws (by rw [hs,Finset.pair_comm]) (Gr M wa.tt wb.tt ▸ hz) (by tauto) htl_por0 hcut_child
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
      obtain ⟨l0,l1,post,hws | hws⟩:=Gt hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws hs hz hpor_pair htl_por (fun _ _ hwfc hfc=>D0 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws (by rw [hs,Finset.pair_comm]) (Gr M wa.tt wb.tt ▸ hz) (by tauto) htl_por (fun _ _ hwfc hfc=>D0 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at hpos
    | true =>
     have htl_por0:h7 (d1 M) (d7 M) target 0 z zs' (insert z rest):=by simpa using htl_por
     have htl_tr0:=i5 htl_por0
     have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
     have htr_card:=l4 htl_tr0
     rw [Finset.card_insert_of_notMem hzr] at htr_card
     have ha_mem:a_tt ∈ ws.map X.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
     have hz_props:=Finset.mem_filter.mp hz
     have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
     have hws_le:ws.length ≤ k+3:=by
      rw [← List.length_map X.tt,← List.toFinset_card_of_nodup hnd,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have hfr:g8 M z ws=true :=
      Ge hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_u:y7 ls a.tt z=true:=bI ls a.tt z (by
      rcases hpor_c with h0 | hm | hlt
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr hlt))
     obtain ⟨l0,post,hws⟩:=List.append_of_mem ha_in
     let r:=l0++post
     have hperm:ws.Perm (a::r):=by rw [hws];exact List.perm_middle
     have hnd_ar:((a::r).map X.tt).Nodup:=(hperm.map X.tt).nodup_iff.mp hnd
     have ha_nr:a.tt ∉ r.map X.tt:=(List.nodup_cons.mp hnd_ar).1
     have hr_nd:(r.map X.tt).Nodup:=(List.nodup_cons.mp hnd_ar).2
     have hr_len:ws.length=r.length+1:=by simpa using hperm.length_eq
     have hwf_a:c8 M pairs lanes a:=hwf a ha_in
     have hwf_r:∀ w ∈ r,c8 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     let m63:=m60&&&c7
     let zlo0:=m63^^^a.lo0
     let zhi0:=m63^^^a.hi0
     let nw:X:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,zlo0,zhi0,zlo0&&&(zlo0^^^zhi0),a.b,a.a,a.c⟩
     have hwf_nw:c8 M pairs lanes nw:=by
      subst hzeq
      exact bZ (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
     have henne:∀ v,v ∈ r.map X.tt<->v ∈ rest/\v≠a.tt:=by
      intro v
      have hbase:(ws.map X.tt).toFinset=insert a.tt (r.map X.tt).toFinset:=by
       ext x;simp [(hperm.map X.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map X.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← hbase,← hs]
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
     have hli:=Yk (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have hz_nr:z ∉ r.map X.tt:=fun hm=>hzr (henne z |>.mp hm).1
     have hz_na:z≠a.tt:=fun he=>hout (hs ▸ by simp [he])
     let cws:=if keepA then nw::a::r else nw::r
     let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
     have hnd_c:(cws.map X.tt).Nodup:=by
      cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . exact List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
     have hwfc:∀ w ∈ cws,c8 M pairs lanes w:=by
      cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw
     have hfc:(cws.map X.tt).toFinset=insert z rest:=by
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
      rw [← List.length_map X.tt,← List.toFinset_card_of_nodup hnd_c,hfc,Finset.card_insert_of_notMem hzr];omega
     have hcpz_gd:cpz&&&gd=gd:=I0 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr0) hle'
     have hpz0_gd:(pz - a.c)&&&gd=gd:=by
      rw [v2 lanes.length (pz - a.c) hpz0_lt]
      intro l hl
      have h32c:=(v2 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
      cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=r4 hwf_a
        have hsa:=i2 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have hcut0:b4 false cws=m60:=Z6 hp hwfc (hfc ▸ htl_tr0)
     have hbase_cut:Nat.lor (Nat.lor 0 (b4 false l0)) (b4 false post)=b4 false r:=by
      simp [r,Q4]
     have hun:⟨z,cpz,cws⟩ ∈ y4 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (b4 false l0)) r post:=by
      unfold y4
      have hpor':y7 ls a.tt (Nat.xor M a.tt)=true:=by simpa [o2,← hzeq] using hpor_u
      have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hfr':g8 M (Nat.xor M a.tt) ws=true:=by simpa [o2,← hzeq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
      have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,
        Nat.xor (Nat.land m60 c7) a.lo0,Nat.xor (Nat.land m60 c7) a.hi0,
        Nat.land (Nat.xor (Nat.land m60 c7) a.lo0) (Nat.xor (Nat.xor (Nat.land m60 c7) a.lo0) (Nat.xor (Nat.land m60 c7) a.hi0)),
        a.b,a.a,a.c⟩:X)=nw:=by
       simp [nw,hzeq,m63,zlo0,zhi0,f4,o2]
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (b4 false l0)) (b4 false post)) (Nat.land a.hi a.s1) =
        d5 false nw|||b4 false r:=by
       rw [hbase_cut,f1,Nat.or_comm];rfl
      rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
      cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
      . left
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
        have hcut_b:Nat.beq (d5 false nw|||b4 false r) m60=true:=by simpa [Nat.beq_eq,m5] using hcut0
        simp [hle_b,hcut_b]
      . right
        have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d5 false nw|||b4 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,f1,← hcut0,m5,m5]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         change ((d5 false nw).testBit i||(b4 false r).testBit i||(d5 false a).testBit i) =
             ((d5 false nw).testBit i||((d5 false a).testBit i||(b4 false r).testBit i))
         cases (d5 false nw).testBit i <;> cases (b4 false r).testBit i <;> cases (d5 false a).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have hmem_un:⟨z,cpz,cws⟩ ∈ q4 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ q4 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply Zs l0 [] 0 post ⟨z,cpz,cws⟩
       simpa [r] using hun
      rwa [← hws] at htmp
     have hne_cap:Nat.beq ws.length (k+4)=false:=by
      cases hb:Nat.beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [hne_cap,hmem_un,m60,gd],zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por0⟩
theorem Fx {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f9 (d1 p.1) (d7 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List X),
   (ws.map X.tt).Nodup->(∀ w ∈ ws,c8 M pairs lanes w) ->
   k9 avM_fn lanes k nb.toNat pz ws ->
   h7 (d1 M) (d7 M) target nb.toNat ls zs (ws.map X.tt).toFinset ->
   zs.length ≤ k ->
   g0 M target (M^^^target) (2^pairs.length - 1) (g1 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=P7 hnd hpor
  cases nb <;> simp [g0,i6,w3,E2,Gm,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . unfold g0 i6;simp only [w3,E2,Bool.false_eq_true,↓reduceIte];exact Z7 hnd (i5 hpor) hle
   . unfold g0 i6;simp only [w3,E2,↓reduceIte];exact Z7 hnd (i5 hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . unfold g0 i6;simp only [w3,E2,Bool.false_eq_true,↓reduceIte];exact Fr hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (i5 hpor) hle
    . unfold g0 i6;simp only [w3,E2,↓reduceIte];exact Fr hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (i5 hpor) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    apply Zv M target (M^^^target) (2^pairs.length - 1) (g1 lanes.length) k nb ⟨ls,pz,ws⟩
     (fun w hw=>aZ (hwf w hw))
    rw [Bool.or_eq_true]
    by_cases hg:ws.map X.tt=[target]
    . left;simp [Gm,hg]
    . right
      obtain ⟨c,nb',hmem,zs',hle',hnc,hwfc,hinvc,hporc⟩:=aL hp hL_ok hnd hwf hinv hpor hle hg
      unfold m6
      simp only [cF]
      by_cases hmono:(!nb||Nat.beq ws.length (k+4))=true
      . simp only [hmono,↓reduceIte] at hmem ⊢
        obtain ⟨hcut_ws,rfl,hcb⟩:=hmem
        have hcb_eq:Nat.beq (b4 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr hcut_ws
        simp only [hcb_eq,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true]
        exact ⟨c,hcb,ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
      . simp only [hmono,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true,List.any_eq_true] at hmem ⊢
        rcases hmem with ⟨rfl,hcb⟩ | ⟨rfl,hcu⟩
        . left;exact ⟨c,hcb,ih true c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
        . right;exact ⟨c,hcu,ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def r7 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*r7 tt rest
def r8 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*r8 tt rest
lemma Yx (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  I6 (r7 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [r7],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold r7
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [l6];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*r7 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,f4] using he
    | succ l =>
     rw [l5]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*r7 tt rest)/64 =
       r7 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Yy (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  I6 (r8 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [r8],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold r8
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [l6];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*r8 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,f4] using he
    | succ l =>
     rw [l5]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*r8 tt rest)/64 =
       r8 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma I5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List X} (hwf:∀ w ∈ ws,c8 M pairs lanes w) (hlen:ws.length ≤ 63) :
  d3 ws < 64^lanes.length /\
  ∀ l < lanes.length,c0 (d3 ws) l=e2 ws l/\e2 ws l ≤ ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [d3,e2,Q9],by simp [e2]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c8 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=r4 hwf_w
  have hadd:=Fg lanes.length w.c (d3 rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change c0 (w.c+d3 rest) l=c0 w.c l+e2 rest l /\
   c0 w.c l+e2 rest l ≤ rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def e8:ℕ:=36
def a9:ℕ:=68719476735
def e5:ℕ:=9903132335
lemma bF:a9=2^e8 - 1:=by decide +kernel
lemma v8 (r:ℕ):a9.testBit r=decide (r < e8):=by
 rw [bF,Nat.testBit_two_pow_sub_one]
def Gu:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def cY (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def t5:List (List Bool):=Gu.map cY
def N:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def G4 (M:ℕ):Finset ℕ:=(N.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def a4 (M k:ℕ):Prop:=¬ f9 (d1 M) (d7 M) (e5&&&M) k 1 (G4 M)
def E0 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:X):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (m8 pairs w.tt)&&Nat.beq w.hi (m7 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.lo0 (Nat.land w.lo c7)&&Nat.beq w.hi0 (Nat.land w.hi c7) &&
 Nat.beq w.s00 (Nat.land w.s0 c7) &&
 Nat.beq w.a (r7 w.tt lanes)&&Nat.beq w.b (r8 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def G5 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):X :=
 let lo:=m8 pairs w
 let hi:=m7 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let lo0:=Nat.land lo c7
 let hi0:=Nat.land hi c7
 let s00:=Nat.land s0 c7
 let a:=r7 w lanes
 let b:=r8 w lanes
 ⟨w,lo,hi,s0,s1,lo0,hi0,s00,a,b,Nat.lor a b⟩
def n5:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then n5 xs acc else n5 xs (x::acc)
lemma Q8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:X}
  (h:E0 M pairs lanes w=true):c8 M pairs lanes w:=by
 unfold E0 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,f4,f1,o2] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,hlo0⟩,hhi0⟩,hs00⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,hlo0,hhi0,hs00,?_,?_,hc⟩
 . rw [ha];exact Yx w.tt lanes
 . rw [hb];exact Yy w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def e1 (X:List (List Bool)) (i:ℕ):ℕ:=u8 (X.map fun w=>w.getD i false)
theorem aA (X:List (List Bool)) (i r:ℕ) :
  (X.map fun w=>w.getD i false).getD r false=(X.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases X[r]? <;> simp
theorem p0 (X:List (List Bool)) (i r:ℕ) :
  (e1 X i).testBit r=(X.getD r []).getD i false:=by
 rw [e1,Ad,aA]
theorem Al {X:List (List Bool)} {r:ℕ} (h:r < X.length):X.getD r [] ∈ X:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem Ak {X:List (List Bool)} {r:ℕ} (h:X.length ≤ r):X.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem aC {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem aB {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Gk (X:List (List Bool)) (g:Gate) (r:ℕ) :
  (X.map (fun w=>step w g)).getD r []=if r < X.length then step (X.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < X.length
 . simp [h]
 . simp [h]
theorem Ap {X:List (List Bool)} {L:ℕ} (hl:∀ w ∈ X,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):e1 (X.map (fun w=>step w g)) i=e1 X i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [p0,p0,Gk]
 by_cases h:r < X.length
 . simp only [h,↓reduceIte];rw [aC (by rw [hl _ (Al h)];exact hi)]
 . simp only [h,↓reduceIte];rw [Ak (Nat.le_of_not_lt h)]
theorem aO {X:List (List Bool)} {L:ℕ} (hl:∀ w ∈ X,w.length=L) {i:ℕ}
  (hi:L ≤ i):e1 X i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [p0,Nat.zero_testBit]
 by_cases h:r < X.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (Al h)];exact hi)
 . rw [Ak (Nat.le_of_not_lt h)];rfl
theorem bM {X:List (List Bool)} (hN:X.length=e8) (i r:ℕ) (hr:e8 ≤ r) :
  (e1 X i).testBit r=false:=by
 rw [p0,Ak (by omega)];rfl
lemma Gs {x:ℕ} (hx:∀ r,e8 ≤ r->x.testBit r=false):x&&&a9=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,v8]
 by_cases h:r < e8 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Gv {x:ℕ} (hx:∀ r,e8 ≤ r->x.testBit r=false):x|||a9=a9:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,v8]
 by_cases h:r < e8 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def As (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2
theorem t0 {X:List (List Bool)} {L:ℕ} (hl:∀ w ∈ X,w.length=L)
  (hN:X.length=e8) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < e8->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(X.getD r []).getD i false)) /\
   (e8 ≤ r->z.testBit r=false)) :
  e1 (X.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [p0,Gk]
 by_cases h:r < X.length
 . simp only [h,↓reduceIte]
   have:=aB (w:=X.getD r []) (g:=g)
   rw [hl _ (Al h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Ha:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def p3 (gs:List Gate):ℕ :=
 (gs.filter fun g=>Ha g.op).length
lemma Yb (C:Circuit):p3 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold p3 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 cases g.op <;> rfl
theorem aR {X:List (List Bool)} {L:ℕ} (hl:∀ w ∈ X,w.length=L)
  (hN:X.length=e8) (av:Finset ℕ) (hinv:∀ i,f8 a9 av (e1 X i))
  (g:Gate) (hg:As g) :
  ∃ z,(f8 a9 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ d1 a9 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ d7 a9 a)) /\
   e1 (X.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=bM hN
 have hmk:∀ r,e8 ≤ r->a9.testBit r=false:=fun r hr=>by rw [v8];simp;omega
 have hmk':∀ r,r < e8->a9.testBit r=true:=fun r hr=>by rw [v8];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨a9,Or.inl (Or.inr (Or.inl rfl)),t0 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),t0 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨a9,Or.inl (Or.inr (Or.inl rfl)),t0 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨e1 X i,Or.inl (hinv i),t0 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [p0,GateOp.eval],hi i r⟩
  . refine ⟨e1 X i,Or.inl (hinv i),t0 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [p0,GateOp.eval],hi i r⟩
  . refine ⟨a9^^^e1 X i,?_,t0 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:a9^^^e1 X i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:a9^^^e1 X i=a9
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,e1 X i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,p0,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨e1 X i&&&e1 X j,?_,t0 hl hN _ _ ?_⟩
    . by_cases hz0:e1 X i&&&e1 X j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:e1 X i&&&e1 X j=a9
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,Gs (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,Gs (hi i)];exact hinv i
            . by_cases he:e1 X i=e1 X j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [p0,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨e1 X i|||e1 X j,?_,t0 hl hN _ _ ?_⟩
    . by_cases hz0:e1 X i|||e1 X j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:e1 X i|||e1 X j=a9
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,Gv (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,Gv (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:e1 X i=e1 X j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [p0,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨a9^^^e1 X i,?_,t0 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:a9^^^e1 X i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:a9^^^e1 X i=a9
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,e1 X i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,p0,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def I7 (gs:List Gate) (X:List (List Bool)):List (List Bool) :=
 gs.foldl (fun X g=>X.map (fun w=>step w g)) X
theorem aX (gs:List Gate) :
  ∀ X,I7 gs X=X.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro X;simp [I7]
 | cons g gs ih=>intro X;show I7 gs (X.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem aY (tgt:ℕ) (gs:List Gate) (hg:∀ g ∈ gs,As g)
  (ht0:tgt≠0) (ht1:tgt≠a9) :
  ∀ (L:ℕ) (X:List (List Bool)) (av:Finset ℕ),(∀ w ∈ X,w.length=L)->X.length=e8 ->
   (∀ i,f8 a9 av (e1 X i))->∀ o,e1 (I7 gs X) o=tgt ->
   f9 (d1 a9) (d7 a9) tgt gs.length (p3 gs) av:=by
 induction gs with
 | nil =>
  intro L X av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro L X av hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=aR hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ X.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 hw0]
  have hN':(X.map (fun w=>step w g)).length=e8:=by simp [hN]
  have hnc_le:p3 gs ≤ p3 (g::gs):=by
   unfold p3;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hnot,a,ha,hz⟩
  . have hinv':∀ i,f8 a9 av (e1 (X.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [Ap hl g hi];exact hinv i
    exact Or.inl (y0 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) hnc_le)
  . have hinv':∀ i,f8 a9 (insert z av) (e1 (X.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [Ap hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     y0 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) hnc_le⟩)
  . have hinv':∀ i,f8 a9 (insert z av) (e1 (X.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [Ap hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:p3 (g::gs)=p3 gs+1:=by
     unfold p3;rw [List.filter_cons,if_pos (by simp [Ha,hnot])];simp
    have hsub:p3 (g::gs) - 1=p3 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     hsub.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma cJ:t5.length=e8:=by decide +kernel
lemma Gz:∀ w ∈ t5,w.length=12:=by decide +kernel
lemma Fz:e5≠0/\e5≠a9/\e5&&&a9=e5:=by decide +kernel
lemma bP:(List.range 12).all (fun i =>
 let x:=e1 t5 i
 Nat.beq x 0||Nat.beq x a9||(N.map (fun u=>Nat.land u a9)).contains x)=true:=by decide +kernel
def v7 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Zh (i j w k:Nat) :
  (v7 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [v7]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [v7,if_pos h] using h
   . simp only [v7,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [v7,if_pos h] using h.symm
   . simp only [v7,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold v7
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def g4:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>v7 i j (g4 xs w)
def Ab:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Ab xs)
theorem H7 (xs:List (Nat×Nat)) (w k:Nat) :
  (g4 xs w).testBit k=w.testBit (Ab xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Zh i j _ k).trans (ih _)
theorem Zf (xs:List (Nat×Nat)):Function.Injective (g4 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(Ab xs).surjective k
 simpa only [H7] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Ze (xs:List (Nat×Nat)) (a b:Nat) :
  g4 xs (a&&&b)=g4 xs a&&&g4 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [H7,Nat.testBit_land]
theorem Zn (xs:List (Nat×Nat)) (a b:Nat) :
  g4 xs (a|||b)=g4 xs a|||g4 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [H7,Nat.testBit_lor]
theorem Zg (xs:List (Nat×Nat)) (a b:Nat) :
  g4 xs (a^^^b)=g4 xs a^^^g4 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [H7,Nat.testBit_xor]
theorem Yz (xs:List (Nat×Nat)):g4 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [H7]
theorem Fe (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  f9 (d1 m) (d7 m) g k nu s ->
  f9 (d1 (g4 xs m)) (d7 (g4 xs m))
   (g4 xs g) k nu (s.image (g4 xs)):=by
 let f:=g4 xs
 have fi:Function.Injective f:=Zf xs
 have z0:f 0=0:=Yz xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Ze xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Zn xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hpos,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Zg xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def g2 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def Y (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ f9 (d1 M) (d7 M) (e5&&&M) k 1 (g2 M A)
def w1:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::w1 xs (am/2) else w1 xs (am/2)
def B (am:ℕ):List ℕ:=w1 N am
theorem Zb {M k:ℕ} (h:a4 M k):Y M N k:=h
theorem Fs {M k:ℕ} (h:Y M N k):a4 M k:=h
theorem bC {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):g2 M A ⊆ g2 M A':=by
 intro x hx
 simp only [g2,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem Ff {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':Y M A' k):Y M A k :=
 fun hb=>h' (D2 hb (bC h))
theorem Ys {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':Y M A' k):Y M A k :=
 Ff (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem Q3 (L:List ℕ):∀ (am a:ℕ),a ∈ w1 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [w1] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [w1] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Yc (am:ℕ) {M k:ℕ} (h:a4 M k):Y M (B am) k :=
 Ff (fun a ha=>Q3 N am a ha) h
def a1 (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K->S ⊆ g2 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ h7 (d1 M) (d7 M) (e5&&&M) 1 0 zs S
theorem Z1 {M K:ℕ} {A:List ℕ} (h:a1 M A K []) :
  Y M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Zm hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem Zu (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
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
   simp only [g2,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def I9 (M:ℕ) (req:List ℕ) (l:List X):Bool :=
 req.all (fun r=>(l.map X.tt).contains (Nat.land r M))
def f5 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List X :=
 let pairs:=n9 M target (List.range e8)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (n5 raw []).map (G5 pairs lanes)
def r6 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List X)
  (A:List ℕ):Bool :=
 let pairs:=n9 M target (List.range e8)
 Nat.beq (Nat.land M a9) M &&
 Nat.beq target (Nat.land e5 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g1 lanes.length) &&
 Nat.beq binit (g3 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e5 p.1) 0&&!Nat.beq (Nat.land e5 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K)) &&
 decide (inpw.map X.tt).Nodup &&
 inpw.all (E0 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map X.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def a3 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=n9 M target (List.range e8)
 Nat.beq (Nat.land M a9) M &&
 Nat.beq target (Nat.land e5 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g1 lanes.length) &&
 Nat.beq binit (g3 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e5 p.1) 0&&!Nat.beq (Nat.land e5 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K))
theorem Zp (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List X)
  (A:List ℕ) :
  r6 M target ngoal m60 guard binit K lanes inpw A =
   (a3 M target ngoal m60 guard binit K lanes &&
   decide (inpw.map X.tt).Nodup &&
   inpw.all (E0 M (n9 M target (List.range e8)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map X.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem Gh:∀ (xs acc:List ℕ) (y:ℕ),y ∈ n5 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [n5]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [n5,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [n5,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Zq:∀ (xs acc:List ℕ),acc.Nodup->(n5 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [n5];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [n5,if_pos hc];exact ih acc h
  . rw [n5,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem cX (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(G5 pairs lanes w).tt=w:=rfl
theorem aU (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (G5 pairs lanes)).map X.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,cX]
theorem Gn (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (f5 M target lanes A).map X.tt =
   n5 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 aU _ _ _
theorem aQ {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  E0 M pairs lanes (G5 pairs lanes y)=true:=by
 unfold E0 G5
 simp only [hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem Gl {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:X}
  (hw:w ∈ f5 M target lanes A) :
  ∃ x ∈ A,w=G5 (n9 M target (List.range e8)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [f5,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(Gh _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem Aa {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a3 M target ngoal m60 guard binit K lanes=true) :
  r6 M target ngoal m60 guard binit K lanes (f5 M target lanes A) A=true:=by
 rw [Zp,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Gn];exact Zq _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=Gl hw
   exact aQ (by rw [f4,f4,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((f5 M target lanes A).map X.tt).contains (Nat.land x M))=true
   rw [Gn]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (Gh _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=Gl hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=bD ha hl
theorem Za {M K:ℕ} {A req req':List ℕ}
  (hsub:req'.all (fun r=>req.contains r)=true) (h:a1 M A K req'):a1 M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp hsub r hr))) hpor
theorem Xx {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:Y M A K) :
  a1 M A K req:=by
 intro zs S hle hS _ hpor
 exact h (D2 (Q5 (Fa (i5 hpor)) hle (le_refl 1)) hS)
theorem Gg {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List X}
  {A req:List ℕ}
  (hchk:r6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,Y p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>I9 M req l&&q5 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length ≤ K->¬ h7 (d1 M) (d7 M) target 1 0 zs (l.map X.tt).toFinset) :
  a1 M A K req:=by
 unfold r6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f4,o2,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=n9 M target (List.range e8)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Ac M target (List.range e8)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f9 (d1 p.1) (d7 p.1) (target&&&p.1) (p.2 - 1) 1 (g2 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e5&&&p.1:=by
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
 have hl_nd:(l.map X.tt).Nodup:=by
  have hsubl:(l.map X.tt).Sublist (inpw.map X.tt):=List.Sublist.map X.tt List.filter_sublist
  exact hnd_inpw.sublist hsubl
 have hwf_l:∀ w ∈ l,c8 M pairs lanes w:=fun w hw =>
  Q8 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map X.tt).toFinset=S:=by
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
 have hpor':h7 (d1 M) (d7 M) target 1 0 zs (l.map X.tt).toFinset:=hl_fs ▸ hpor
 have htr':=i5 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=l4 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=P8 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=I5 hwf_l (by omega)
 have hsub_bi:=i2 lanes.length (g3 K lanes) (d3 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:k9 (fun M'=>g2 M' A) lanes K 1 (binit - d3 l) l:=by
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
 have hgd_l:(binit - d3 l)&&&guard=guard:=by
  rw [hguard]
  exact I0 (avM_fn:=fun M'=>g2 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=D0 hpairs hwf_l htr'
    rw [hl,y5] at h1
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
         rw [Nat.testBit_land,v8] at this;simp [hb'] at this;exact this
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
         rw [Nat.testBit_land,v8] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,Z8,I4,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:q5 m60 guard binit K l=true:=by
  unfold q5
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,f4]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact D0 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact H8 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact Z4 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:I9 M req l=true:=by
  simp only [I9,List.all_eq_true,f4,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>I9 M req l&&q5 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
theorem Yn {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List X}
  {A:List ℕ}
  (hchk:r6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,Y p.1 A (p.2 - 1))
  (hSingle:q5 m60 guard binit K inpw=true ->
   !g0 M target ngoal m60 guard K true 0 (Nat.sub binit (d3 inpw)) inpw=true) :
  a1 M A K A:=by
 unfold r6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f4,o2,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=n9 M target (List.range e8)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Ac M target (List.range e8)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f9 (d1 p.1) (d7 p.1) (target&&&p.1) (p.2 - 1) 1 (g2 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e5&&&p.1:=by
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
 have hwf_l:∀ w ∈ inpw,c8 M pairs lanes w:=fun w hw=>Q8 (hwf_inpw w hw)
 have hl_fs:(inpw.map X.tt).toFinset=S:=by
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
 have hpor':h7 (d1 M) (d7 M) target 1 0 zs (inpw.map X.tt).toFinset:=hl_fs ▸ hpor
 have htr':=i5 hpor'
 have hcard_l:inpw.length ≤ K+1:=by
  have:=l4 htr'
  rw [List.toFinset_card_of_nodup hnd_inpw,List.length_map] at this;omega
 have hbi:=P8 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=I5 hwf_l (by omega)
 have hsub_bi:=i2 lanes.length (g3 K lanes) (d3 inpw) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:k9 (fun M'=>g2 M' A) lanes K 1 (binit - d3 inpw) inpw:=by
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
 have hgd_l:(binit - d3 inpw)&&&guard=guard:=by
  rw [hguard]
  exact I0 (avM_fn:=fun M'=>g2 M' A) hL_props hnd_inpw hwf_l hinv_l htr' hzs_le
 have hne:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=D0 hpairs hwf_l htr'
    rw [hl,y5] at h1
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
         rw [Nat.testBit_land,v8] at this;simp [hb'] at this;exact this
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
         rw [Nat.testBit_land,v8] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,Z8,I4,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:q5 m60 guard binit K inpw=true:=by
  unfold q5
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,f4]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq inpw.length (K+1)
    . simp only [Bool.not_false];exact D0 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact H8 hpairs hnd_inpw hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact Z4 hpairs hnd_inpw hwf_l htr' hzs_le h
    . rfl
 have h1:=Fx (avM_fn:=fun M'=>g2 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - d3 inpw) zs inpw hnd_inpw hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=hSingle hok
 change !g0 M target ngoal m60 guard K true 0 (binit - d3 inpw) inpw=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem m3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,Y p.1 A (p.2 - 1))
  (hRoot:([⟨0,Nat.sub binit (d3 (f5 M target lanes A)),f5 M target lanes A⟩]:List d8).all
   (fun s=>!g0 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a1 M A K A :=
 Yn (Aa hchk) hL (fun _=>by simpa using hRoot)
theorem Yp {K m:ℕ}
  (hprop:N.all (fun x=>(Nat.land x a9==x)&&(x != 0)&&(x != a9))=true)
  (h:a1 a9 (B m) K (B m)) (zs:List ℕ) (hk:zs.length ≤ K) :
  ¬ h7 (d1 a9) (d7 a9) e5 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a9=x/\x≠0/\x≠a9:=by
  have hp:=List.all_eq_true.mp hprop x (Q3 N m x hx)
  simpa [Bool.and_eq_true,f4,and_assoc] using hp
 have ht:e5&&&a9=e5:=Fz.2.2
 rw [← ht]
 apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
theorem a2 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':Y M A' k):Y M A k:=Ys h h'
theorem J (am:ℕ) {M k:ℕ} (h:a4 M k):Y M (B am) k:=Yc am h
theorem Z {M k:ℕ} (h:a4 M k):Y M N k:=h
theorem a7 {M k:ℕ} (h:Y M N k):a4 M k:=h
theorem b6 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:a1 M A' K req) (h2:a1 M A K (w::req)):a1 M A K req:=Zu w hA h1 h2
theorem b5 {M K:ℕ} {A req req':List ℕ} (hsub:req'.all (fun r=>req.contains r)=true) (h:a1 M A K req'):a1 M A K req:=Za hsub h
theorem p5 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:Y M A K):a1 M A K req:=Xx req h
theorem e6 {M K:ℕ} {A:List ℕ} (h:a1 M A K []):Y M A K:=Z1 h
theorem h6 {a b:Bool} (h:(a&&b)=true):a=true:=(Bool.and_eq_true a b ▸ h).1
theorem i1 {a b:Bool} (h:(a&&b)=true):b=true:=(Bool.and_eq_true a b ▸ h).2
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=h6 (h6 (h6 h))
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=i1 (h6 (h6 h))
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=i1 (h6 h)
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=i1 h
def R5 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>Nat.land a M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
lemma Ey {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ R5 M A<->x ∈ g2 M A:=by
 simp only [R5,g2,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,f4]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def U (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::U (n/4096)
def O (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (g4 xs M) M' &&
 Nat.beq (g4 xs (Nat.land e5 M)) (Nat.land e5 M') &&
 (R5 M A).all (fun x=>(R5 M' A').contains (g4 xs x))
theorem V {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (hchk:O xs M M' A A'=true)
  (h:Y M' A' k):Y M A k:=by
 unfold O at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,f4,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12⟩:=hchk
 intro hb
 have hb':=Fe xs M (e5&&&M) k 1 (g2 M A) hb
 rw [hM,hT] at hb'
 apply h
 apply D2 hb'
 intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
 exact Ey.mp (h12 x (Ey.mpr hx))
lemma Z9:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(w1 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,hnd=>by
  rw [List.nodup_cons] at hnd
  unfold w1
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun hmem=>hnd.1 (Q3 xs (m/2) x hmem),Z9 xs (m/2) hnd.2⟩
  . exact Z9 xs (m/2) hnd.2
def e4 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 Nat.beq (Nat.land M_sub a9) M_sub &&
 !Nat.beq (Nat.land e5 M_sub) 0 &&
 !Nat.beq (Nat.land e5 M_sub) M_sub &&
 Nat.ble K ((A.filter (fun u=>d6 M_sub u)).length+K_sub)
theorem e9 {M_sub K_sub K m:ℕ}
  (hprop:N.all (fun x=>(Nat.land x a9==x)&&(x != 0)&&(x != a9))=true)
  (hnd:N.Nodup)
  (hKill:e4 M_sub K_sub K (B m)=true)
  (hL:Y M_sub (B m) K_sub) :
  a1 a9 (B m) K (B m):=by
 unfold e4 at hKill
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f4] at hKill
 obtain ⟨⟨⟨hM_sub,ht0_b⟩,ht1_b⟩,hlen_ge⟩:=hKill
 have ht0:e5&&&M_sub≠0:=fun h=>by simp [h] at ht0_b
 have ht1:e5&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:e5&&&a9=e5:=Fz.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a9=x/\x≠0/\x≠a9:=by
  have hp:=List.all_eq_true.mp hprop x (Q3 N m x hx)
  simpa [Bool.and_eq_true,f4,and_assoc] using hp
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
 have hav_fs:∀ t ∈ (B m).toFinset,f8 M_sub (g2 M_sub (B m)) (t&&&M_sub):=by
  intro t ht_in
  have hu:=List.mem_toFinset.mp ht_in
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,hbm⟩:=Ez hM_sub ht0 ht1 zs 1 (B m).toFinset (g2 M_sub (B m)) htr hav_fs
 have hnd_m:(B m).Nodup:=Z9 N m hnd
 have hflt_eq:((B m).toFinset.filter (fun w=>d6 M_sub w=true)) =
   ((B m).filter (fun w=>d6 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>d6 M_sub w=true)).card =
   ((B m).filter (fun w=>d6 M_sub w)).length:=by
  rw [hflt_eq,List.toFinset_card_of_nodup (hnd_m.filter _)]
 have hmc_le_k:mc ≤ K_sub:=by omega
 exact hL (Q5 hbm hmc_le_k (le_refl 1))
def D4 (m60 guard K:ℕ) (req:List ℕ) (M:ℕ) :
  List X->List ℕ->ℕ->ℕ->ℕ->List X->List d8
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List d8) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List d8) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (r9 m60 l) (Nat.beq len K))
       (Nat.beq (b4 false l) m60)
       (Nat.beq len (K+1))))
    (!acc.isEmpty&&Nat.beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List d8) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List d8)
       (Bool.rec (motive:=fun _=>List d8) []
        (D4 m60 guard K req M ws sufsTl len pz cut1 acc)
        (Nat.beq (Nat.lor cut1 suf) m60))
       []
       (req.any (fun r=>Nat.beq (Nat.land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List d8) []
       (x9 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List d8) []
         (x9 (Nat.lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List d8) []
           (D4 m60 guard K req M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (Nat.beq (Nat.lor cut1' suf) m60))
         (Nat.beq (Nat.land pz' guard) guard))
       (Nat.ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def m1 (m60 guard binit K:ℕ) (req:List ℕ) (M:ℕ) (inpw:List X):List d8 :=
 D4 m60 guard K req M inpw (E1 true inpw) 0 binit 0 []
lemma aM (l1 l2:List X):d3 (l1++l2)=d3 l1+d3 l2:=by
 induction l1 with
 | nil=>simp [d3]
 | cons w ws ih=>change w.c+d3 (ws++l2)=(w.c+d3 ws)+d3 l2;omega
lemma bA {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:X}
  (hw:c8 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,l9,l8]
 have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma Z2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List X} (hwf:∀ w ∈ ws,c8 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r) :
  (b4 d ws).testBit r=false:=by
 rw [r5]
 simp only [List.any_eq_false]
 intro w hw
 have h1:=bA (hwf w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(hwf w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma Fc {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List X} (hwf:∀ w ∈ ws,c8 M pairs lanes w) (h:b4 false ws=2^pairs.length - 1) :
  b4 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) h
   rw [hm,r5,List.any_eq_true] at hf
   obtain ⟨w,hw,hws0⟩:=hf
   rw [r5,List.any_eq_true]
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true at hws0
   rw [(hwf w hw).hs0,Nat.testBit_land,Bool.and_eq_true] at hws0
   exact hws0.2
 . have hge:pairs.length ≤ r:=by omega
   rw [Z2 hwf r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma Ew {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List X} (hsub:l2.Sublist ws)
  (hwf1:∀ w ∈ l1,c8 M pairs lanes w) (hwfw:∀ w ∈ ws,c8 M pairs lanes w)
  (hfull:b4 true (l1++l2)=2^pairs.length - 1) :
  Nat.lor (b4 true l1) (b4 true ws)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 change ((b4 true l1)|||(b4 true ws)).testBit r=_
 rw [Nat.testBit_lor]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) hfull
   rw [hm,Q4,Nat.testBit_lor,Bool.or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [r5,List.any_eq_true] at h2
     obtain ⟨w,hw,hwr⟩:=h2
     have hws:(b4 true ws).testBit r=true:=by
      rw [r5,List.any_eq_true]
      exact ⟨w,hsub.subset hw,hwr⟩
     rw [hws,Bool.or_true]
 . have hge:pairs.length ≤ r:=by omega
   rw [Z2 hwf1 r hge,Z2 hwfw r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma Yw {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K)
  {p q:List X} (hwf_p:∀ w ∈ p,c8 M pairs lanes w) (hwf_q:∀ w ∈ q,c8 M pairs lanes w)
  (hlen:(p++q).length ≤ K+1)
  (hg:(g3 K lanes - d3 (p++q))&&&g1 lanes.length=g1 lanes.length) :
  (g3 K lanes - d3 p)&&&g1 lanes.length=g1 lanes.length:=by
 have hbi:=P8 K lanes (by omega)
  (fun r hr=>⟨(hL_bnd r hr).1,by have:=(hL_bnd r hr).2;omega⟩)
 have hwf_pq:∀ w ∈ p++q,c8 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact hwf_p w hp
  . exact hwf_q w hq
 have hsc_pq:=I5 hwf_pq (by omega)
 have hsc_p:=I5 hwf_p (by simp at hlen;omega)
 have hsub_pq:=i2 lanes.length (g3 K lanes) (d3 (p++q)) hbi.1 hsc_pq.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_pq.2 idx hidx).1];have:=(hsc_pq.2 idx hidx).2;omega)
 have hsub_p:=i2 lanes.length (g3 K lanes) (d3 p) hbi.1 hsc_p.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_p.2 idx hidx).1];have:=(hsc_p.2 idx hidx).2;simp at hlen;omega)
 rw [v2 lanes.length _ hsub_pq.1] at hg
 rw [v2 lanes.length _ hsub_p.1]
 intro idx hidx
 have h1:=hg idx hidx
 rw [hsub_pq.2 idx hidx,(hsc_pq.2 idx hidx).1] at h1
 rw [hsub_p.2 idx hidx,(hsc_p.2 idx hidx).1]
 have hle_sl:e2 p idx ≤ e2 (p++q) idx:=by
  clear h1 hsub_pq hsub_p hsc_pq hsc_p hbi hg hwf_pq hwf_p hwf_q hlen
  induction p with
  | nil=>simp [e2]
  | cons w ws ih=>simp only [List.cons_append,e2];exact Nat.add_le_add_left ih _
 omega
lemma Ex {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K) :
  ∀ (ws acc l2:List X),
   l2.Sublist ws ->
   ((acc.reverse++ws).map X.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,c8 M pairs lanes w) ->
   I9 M req (acc.reverse++l2)=true ->
   q5 (2^pairs.length - 1) (g1 lanes.length) (g3 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,g3 K lanes - d3 (acc.reverse++l2),acc.reverse++l2⟩:d8) ∈
    D4 (2^pairs.length - 1) (g1 lanes.length) K req M ws (E1 true ws)
     acc.length (g3 K lanes - d3 acc.reverse) (b4 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 hsub _ hwf _ hok
  cases hsub
  simp only [List.append_nil] at hwf hok ⊢
  unfold q5 at hok
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,f4] at hok
  obtain ⟨⟨⟨⟨hne,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=hok
  have hacc_ne:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at hne
   | cons _ _=>rfl
  have hcut1:b4 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Fc hwf hnc
  unfold D4
  have hcond1:(!acc.isEmpty&&Nat.beq (b4 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [hacc_ne,hcut1]
  have hcond2:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (r9 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
    (Nat.beq (b4 false acc.reverse) (2^pairs.length - 1))
    (Nat.beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [e0,Bool.false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [e0,↓reduceIte]
       have hKeq:acc.length=K:=Nat.beq_eq.mp h2
       simp [hKeq] at hdj;exact hdj
   . simp only [e0,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [hcond1]
  change (⟨0,g3 K lanes - d3 acc.reverse,acc.reverse⟩:d8) ∈
   Bool.rec (motive:=fun _=>List d8) [] [⟨0,g3 K lanes - d3 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (r9 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
     (Nat.beq (b4 false acc.reverse) (2^pairs.length - 1))
     (Nat.beq acc.length (K+1)))
  rw [hcond2]
  exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 hsub hnd hwf hreq hok
  have hwf_acc:∀ x ∈ acc.reverse,c8 M pairs lanes x:=fun x hx=>hwf x (List.mem_append_left _ hx)
  have hwf_w:c8 M pairs lanes w:=hwf w (List.mem_append_right _ (List.mem_cons_self))
  have hwf_ws:∀ x ∈ ws,c8 M pairs lanes x:=fun x hx=>hwf x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hwf_l:∀ x ∈ acc.reverse++l2,c8 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact hwf_acc x ha
   . exact hwf x (List.mem_append_right _ (hsub.subset hl))
  have hok_u:=hok
  unfold q5 at hok_u
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,f4] at hok_u
  have hcut_full:b4 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Fc hwf_l hnc
  rw [aK true (w::ws)]
  unfold D4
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
      . exact hnd2.1 ((List.Sublist.map X.tt hsub').subset h_in_l2)
   have hsuf_ok:Nat.lor (b4 true acc.reverse) (b4 true ws)=2^pairs.length - 1 :=
    Ew hsub' hwf_acc hwf_ws hcut_full
   simp only [hnot_req,hsuf_ok,Nat.beq_refl,e0,Bool.false_eq_true,↓reduceIte]
   have hnd':((acc.reverse++ws).map X.tt).Nodup:=by
    have hsub_all:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact hnd.sublist (hsub_all.map X.tt)
   have hwf':∀ x ∈ acc.reverse++ws,c8 M pairs lanes x:=fun x hx=>by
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
    rw [List.reverse_cons,aM];change d3 acc.reverse+(w.c+0)=_;omega
   have hpz_eq:Nat.sub (g3 K lanes - d3 acc.reverse) w.c =
     g3 K lanes - d3 (w::acc).reverse:=by
    rw [hsum_w];exact Nat.sub_sub _ _ _
   have hwf_wacc:∀ x ∈ (w::acc).reverse,c8 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact hwf_acc x ha
    . exact hwf_w
   have hwf_l2':∀ x ∈ l2',c8 M pairs lanes x:=fun x hx=>hwf_ws x (hsub'.subset hx)
   have hgd_pref:(g3 K lanes - d3 (w::acc).reverse)&&&g1 lanes.length =
     g1 lanes.length:=by
    apply Yw hK15 hL_bnd hwf_wacc hwf_l2'
    . rw [happ];exact hok_u.1.1.1.2
    . rw [happ];exact hok_u.1.1.2
   have hcut1_eq:Nat.lor (b4 true acc.reverse) w.s1=b4 true (w::acc).reverse:=by
    rw [List.reverse_cons,Q4]
    change (b4 true acc.reverse)|||w.s1=(b4 true acc.reverse)|||(w.s1|||0)
    simp
   have hsuf_ok:Nat.lor (b4 true (w::acc).reverse) (b4 true ws)=2^pairs.length - 1:=by
    apply Ew hsub' hwf_wacc hwf_ws
    rw [happ];exact hcut_full
   simp only [hlen_succ,e0,↓reduceIte,w3,hpz_eq,f4,hgd_pref,Nat.beq_refl,hcut1_eq,hsuf_ok]
   have hnd':(((w::acc).reverse++ws).map X.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using hnd
   have hwf':∀ x ∈ (w::acc).reverse++ws,c8 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using hwf
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [happ];exact hreq) (by rw [happ];exact hok)
   simpa [happ] using hres
theorem Zo {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List X}
  {A req:List ℕ}
  (hchk:r6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,Y p.1 A (p.2 - 1))
  (hRoots:(m1 m60 guard binit K req M inpw).all
   (fun s=>!g0 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a1 M A K req:=by
 have hchk0:=hchk
 unfold r6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f4,o2,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=n9 M target (List.range e8)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Ac M target (List.range e8)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f9 (d1 p.1) (d7 p.1) (target&&&p.1) (p.2 - 1) 1 (g2 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e5&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=fun p hp=>⟨(hL_chk p hp).1.2,(hL_chk p hp).2⟩
 have hwf_all:∀ w ∈ inpw,c8 M pairs lanes w:=fun w hw=>Q8 (hwf_inpw w hw)
 apply Gg hchk0 hL
 intro l hl zs hzs_le hpor'
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist inpw:=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,binit - d3 l,l⟩:d8) ∈ m1 m60 guard binit K req M inpw:=by
  unfold m1
  rw [hm60,hguard,hbinit]
  have h1:=Ex hK15 hL_bnd inpw [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,hguard,hbinit] using hok_l)
  simpa [d3,b4] using h1
 have hwf_l:∀ w ∈ l,c8 M pairs lanes w:=fun w hw=>hwf_all w (hl_sub.subset hw)
 have hl_nd:(l.map X.tt).Nodup:=hnd_inpw.sublist (hl_sub.map X.tt)
 have htr':=i5 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=l4 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=P8 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=I5 hwf_l (by omega)
 have hsub_bi:=i2 lanes.length (g3 K lanes) (d3 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:k9 (fun M'=>g2 M' A) lanes K 1 (binit - d3 l) l:=by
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
 have h1:=Fx (avM_fn:=fun M'=>g2 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - d3 l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨0,binit - d3 l,l⟩ hmem_gen
 change !g0 M target ngoal m60 guard K true 0 (binit - d3 l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem b3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,Y p.1 A (p.2 - 1))
  (hRoots:(m1 m60 guard binit K req M (f5 M target lanes A)).all
   (fun s=>!g0 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a1 M A K req :=
 Zo (Aa hchk) hL hRoots
theorem b9 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,Y p.1 A (p.2 - 1))
  (hRoots:(m1 m60 guard binit K [] M (f5 M target lanes A)).all
   (fun s=>!g0 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K :=
 Z1 (b3 hchk hL hRoots)
theorem f7 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,a4 p.1 (p.2 - 1))
  (hRoots:(m1 m60 guard binit K [] M (f5 M target lanes N)).all
   (fun s=>!g0 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a4 M K :=
 Fs (b9 hchk (fun p hp=>Zb (hL p hp)) hRoots)
abbrev i3 (cell target ngoal m60 guard k:ℕ) (s:d8):Bool :=
 !g0 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev Ar (cell target ngoal m60 guard k:ℕ) (q:Bool×d8):Bool :=
 !g0 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a6 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (m1 M60 GD BI K req M (f5 M T L A)).all (i3 M T NG M60 GD K)
theorem aI {K m60 ngoal:ℕ} {masks:List ℕ}
  (hchk:a3 a9 e5 ngoal m60 0 0 K []=true)
  (hprop:N.all (fun x=>(Nat.land x a9==x)&&(x != 0)&&(x != a9))=true)
  (hcov:(m1 m60 0 0 K [] a9 (f5 a9 e5 [] N)).all
   (fun s=>masks.any (fun m=>s.ws.map X.tt==B m))=true)
  (every:∀ m ∈ masks,a1 a9 (B m) K (B m)) :
  a4 a9 K:=by
 have hchkA:=Aa (A:=N) hchk
 have hchk0:=hchkA
 unfold r6 at hchkA
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f4,o2,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=n9 a9 e5 (List.range e8)
 have hwf_all:∀ w ∈ f5 a9 e5 [] N,c8 a9 pairs [] w :=
  fun w hw=>Q8 (hwf_inpw w hw)
 apply Fs
 apply Z1
 apply Gg hchk0 a5
 intro l hl zs hz hp
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist (f5 a9 e5 [] N):=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,0 - d3 l,l⟩:d8) ∈
   m1 m60 0 0 K [] a9 (f5 a9 e5 [] N):=by
  unfold m1
  have h1:=Ex (lanes:=[]) hK15 (fun _ h=>by cases h)
   (f5 a9 e5 [] N) [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,g1,g3] using hok_l)
  rw [hm60]
  simpa [d3,b4,g1,g3] using h1
 have h:=List.all_eq_true.mp hcov ⟨0,0 - d3 l,l⟩ hmem_gen
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Yp hprop (every m hm) zs hz hp
abbrev ac:=[(7633661952,6),(7633633728,6),(38168168640,6),(41439881600,7),(654473664,7),(37580966080,4),(5452615680,4),(158080,4),(604129536,4),(42530245056,9)]
abbrev ad:=[(738200320,5),(637536640,5),(15270993920,6),(637692288,7)]
abbrev ae:=[(374957440,9)]
abbrev af:=[(369190272,8)]
abbrev ag:=B 4093
abbrev ah:=B 4079
abbrev ai:=B 3583
abbrev aj:=B 3967
abbrev ak:=B 4087
abbrev al:=B 2047
abbrev an:=B 4063
abbrev ao:=B 3839
abbrev ap:=B 3071
abbrev aq:=B 4094
abbrev ar:=B 2031
abbrev au:=B 4091
abbrev aw:=B 4031
abbrev ax:=B 3823
abbrev ay:=B 3581
abbrev az:=B 3965
abbrev aF:=B 3575
abbrev aN:=B 3567
abbrev bc:=B 2043
abbrev bd:=B 3959
abbrev be:=B 3951
abbrev bf:=B 2046
abbrev bg:=B 2039
abbrev bh:=B 3838
abbrev bi:=B 3837
abbrev bj:=B 3069
abbrev bk:=B 3963
abbrev bl:=B 3551
abbrev bn:=B 4027
abbrev bo:=B 3935
abbrev bp:=B 3966
abbrev bq:=B 3070
abbrev br:=B 3055
abbrev bs:=B 2045
abbrev bt:=B 2015
abbrev bu:=B 3579
abbrev bv:=B 3582
abbrev bw:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev bx:=0x3fffffffffffffffffffffffffffffffffffff
abbrev bz:=0x7ffffffffffffffffffffffff
abbrev bL:=2181570690
abbrev bR:=0x7fffffffffffffff
abbrev ca:=8726282760
abbrev cb:=4363141380
abbrev cc:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev cd:=67645734912
abbrev ce:=16515072
abbrev cf:=1056964608
abbrev cg:=1056698302
abbrev ch:=0xffffffffffffffff
abbrev ci:=17452565520
abbrev cj:=34905131040
abbrev ck:=1090785345
abbrev cl:=0x820820820820820
abbrev cm:=258048
abbrev cn:=0xfffffffffffffff
abbrev co:=0x820820820820820820
abbrev cp:=0x7ffffffff
abbrev cq:=0xfffffffffffffffffffffffff
abbrev cr:=392000960
abbrev cs:=51266911168
abbrev ct:=0x20820820820820
abbrev cu:=0x820820820820
abbrev cv:=61218463296
abbrev cw:=0x20820820820820820
abbrev cx:=9903132335
abbrev cy:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev cz:=0x28745d39a41935c3db31889f593101
abbrev da:=817504528
abbrev db:=239193774
abbrev dc:=42530404800
abbrev dd:=0x20820820820
abbrev de:=0xffffffffffffffffffffffff
abbrev df:=58816344400
abbrev dg:=0x20820820820820820820820820820820
abbrev dh:=0xfffffffffffffffffffffffffffffffffffffff
abbrev di:=0x20820820820820820820
abbrev dj:=56908537205
abbrev dk:=31632774976
abbrev dl:=0x20820820820820820820820820820820820820820820820820820820820820
abbrev dm:=32220243870
abbrev dn:=25082033623
abbrev dp:=903306560
abbrev dq:=637692288
abbrev dr:=46892321472
abbrev ds:=511305600
abbrev dt:=637536640
abbrev du:=59978776000
abbrev dv:=49085156160
abbrev dw:=41368039744
abbrev dx:=385971671
abbrev dy:=100688256
abbrev dz:=0xfffffffff
abbrev ea:=0x820820820
abbrev eb:=886050048
abbrev ec:=38168168640
abbrev ed:=31632656192
abbrev ee:=16110121920
abbrev ef:=41355981120
abbrev eg:=357827904
abbrev eh:=0x820820820820820820820820
abbrev ei:=0x20820820
abbrev ej:=28998108864
abbrev ek:=13962104832
abbrev el:=0x820820
abbrev em:=906194304
abbrev en:=771943296
abbrev eo:=352322901
abbrev ep:=46903593664
abbrev er:=33814345664
abbrev es:=369190272
abbrev et:=0x820820820820820820820
abbrev eu:=50176125824
abbrev ev:=32220243840
abbrev ew:=29451202560
abbrev ex:=22906404864
abbrev ey:=14176747520
abbrev ez:=903089525
abbrev fa:=385877463
abbrev fb:=51266911215
abbrev fc:=42530245056
abbrev fd:=31146235712
abbrev fe:=25776096768
abbrev ff:=604129536
abbrev fg:=0x20820820820820820820820820
abbrev fh:=9898871424
abbrev fj:=65514495869
abbrev fk:=28360312448
abbrev fl:=0xffffffffffffff
abbrev fm:=0x820820820820820820820820820820
abbrev fo:=903089472
abbrev fp:=469763840
abbrev fq:=409042944
abbrev fr:=51550228544
abbrev fs:=40349206848
abbrev ft:=30541873152
abbrev fu:=0x20820820820820820820820
abbrev fv:=9817030656
abbrev fw:=906194358
abbrev fx:=443129856
abbrev fy:=369100160
abbrev fz:=67612438400
abbrev ga:=61218229824
abbrev gb:=51254590400
abbrev gc:=50164067200
abbrev gf:=49085156205
abbrev gg:=44034165312
abbrev gh:=27269632000
abbrev gi:=26850100800
abbrev gj:=14180155392
abbrev gk:=920346678
abbrev gl:=869010675
abbrev gm:=408946176
abbrev gn:=385971648
abbrev gp:=0x20820
abbrev gq:=9668234752
abbrev gr:=5452595520
abbrev gu:=1174423680
abbrev gv:=4981952
abbrev gw:=64440487680
abbrev gx:=61218459705
abbrev gy:=61218459648
abbrev gz:=61203521145
abbrev ia:=52613352561
abbrev ib:=39728601408
abbrev ic:=35433482337
abbrev ie:=31632773120
abbrev ig:=23625998608
abbrev ii:=22900985856
abbrev ij:=21763199296
abbrev ik:=11814044352
abbrev il:=988524160
abbrev im:=886050100
abbrev io:=872631552
abbrev ip:=486541149
abbrev iq:=335627520
abbrev ir:=302064768
abbrev it:=7633633728
abbrev iu:=0x82351768b21d39108581f51320769938d0816066c968870a
abbrev iv:=0xfffff
abbrev iw:=851971250
abbrev ix:=477103872
abbrev iy:=357912576
abbrev iz:=323749075
abbrev ja:=187478016
abbrev jb:=3728256
abbrev jc:=27269531200
abbrev jd:=24696157655
abbrev je:=2359881
abbrev jf:=14909496
abbrev jg:=0x71829e1a22e32612201df10059240c
abbrev jh:=0x68b74864770a6c9606391823517085
abbrev ji:=0x21851c81d09b3992de5e216145f48a0093075443c1413
abbrev jj:=0x20651285b89c8188dd79a7d908038c
abbrev jk:=9869575680
abbrev jl:=8594245262
abbrev jm:=3222012096
abbrev jn:=1022365500
abbrev jo:=1006636860
abbrev jp:=0x28b70840758a10988671d39951c09b81859150e58d5d014f8cc5e352059f4e206159e4d7496015105101004
abbrev jq:=0x20820820820820820820820820820
abbrev jr:=872418612
abbrev js:=839065650
abbrev jt:=698616384
abbrev ju:=494143325
abbrev jv:=374867328
abbrev jw:=119304199
abbrev jx:=105202816
abbrev jy:=0x68b74864770a6c96063915235e04df5a256149e085
abbrev jz:=0x59072218848e00262031479a5d176354f6e14cd65f
abbrev ka:=0x28b28711d09a15905c0db01805108e10d1500cf00c1630a005f1220e101e1170941530560d5012045101
abbrev kb:=65446874940
abbrev kc:=64424759040
abbrev kd:=61203517497
abbrev ke:=60144451584
abbrev kf:=58804285760
abbrev kg:=52613553265
abbrev kh:=48330365760
abbrev kk:=46903590912
abbrev kl:=25088062912
abbrev km:=25087968704
abbrev kn:=25082032128
abbrev ko:=23907545424
abbrev kp:=22906490880
abbrev kq:=20724921536
abbrev kr:=16361718720
abbrev ks:=0x820820820820820820820820820
abbrev kt:=7633661952
abbrev ku:=0x2150895033a181b68f19300748131f79960d29210658041e89870c0940886a039a2d714b46345d
abbrev kv:=973316154
abbrev kw:=831656256
abbrev kx:=664697280
abbrev ky:=654473664
abbrev kz:=613419264
abbrev la:=286798144
abbrev lc:=0x8455446c12403c25e275f2de46024f2d149060d18c18e71329229425b2dd29c69921819a187
abbrev ld:=0x3ffff
abbrev lf:=60144222264
abbrev lg:=52626398321
abbrev lh:=50163878784
abbrev li:=48330365805
abbrev lj:=44034165353
abbrev lk:=39258687744
abbrev ll:=31625172800
abbrev lm:=29444015808
abbrev ln:=25081939392
abbrev lp:=23991510400
abbrev lq:=22548665685
abbrev lr:=22548665664
abbrev lu:=20724843712
abbrev lv:=20401173696
abbrev lw:=14180155405
abbrev lx:=1174490240
abbrev ly:=1174488199
abbrev lz:=0x5e35204df5a256149e
abbrev ma:=0x51551369b69938f38d20920782181f083081
abbrev mb:=906190902
abbrev md:=889412928
abbrev me:=889195840
abbrev mf:=839068850
abbrev mg:=630458688
abbrev mh:=603982116
abbrev mi:=443131520
abbrev mj:=426086400
abbrev ml:=425985600
abbrev mm:=374957440
abbrev mo:=0x7fffffffffffff
abbrev mq:=0x20820820820820820820820820820820820
abbrev mr:=85217280
abbrev ms:=85197120
abbrev mt:=71650304
abbrev mu:=0x76345761f31318779948d00169e39220681850c0806a139520981b50f083722416
abbrev mv:=0x4805814c25435045c53064073483c938a44b60c70d64e6cf69075151359489f8a0
abbrev mw:=7989150
abbrev mx:=988524218
abbrev my:=872631604
abbrev mz:=56922430784
abbrev nc:=52613553216
abbrev nd:=50164067246
abbrev nf:=49085153325
abbrev ng:=48330181440
abbrev nh:=46892321515
abbrev ni:=41351258368
abbrev nj:=391906752
abbrev nl:=37580966080
abbrev nm:=28998219456
abbrev nn:=272113920
abbrev np:=239191680
abbrev nq:=22554169344
abbrev nr:=20724920320
abbrev ns:=16357847040
abbrev nt:=153391104
abbrev nv:=0x38b68780a08950635d7dc05b4d88d014f5cc5e35204df7a202149e496115004
abbrev nx:=0x38b68780a08950635d7dc05b4d88d014f5cc12159e1570940531160d50d2003
abbrev ny:=0x279e29229249259659659659659659659669a69a69a69a69a68628a28e38e3
abbrev nz:=15978300
abbrev oa:=0x71841e3224633e13a035f10600a14b0c90880473124164573d539435340c
abbrev ob:=988520506
abbrev oc:=973319866
abbrev od:=971476992
abbrev oe:=8824867456
abbrev og:=839068800
abbrev oh:=822086769
abbrev oi:=637692326
abbrev oj:=620759360
abbrev ol:=596379840
abbrev oo:=562300992
abbrev oq:=494262080
abbrev os:=425985625
abbrev ot:=392000983
abbrev ou:=391906775
abbrev ov:=285213777
abbrev ow:=221512512
abbrev ox:=187432960
abbrev oy:=119275975
abbrev oz:=5858710
abbrev o0:=65431146300
abbrev o4:=61218229881
abbrev o7:=61203521088
abbrev o9:=52626197568
abbrev pa:=51254590447
abbrev pb:=49073359725
abbrev pc:=48330362925
abbrev pd:=38168168675
abbrev pe:=31146116957
abbrev pf:=30072111132
abbrev pg:=28360310784
abbrev ph:=25776193536
abbrev pi:=22900901205
abbrev pj:=20719939603
abbrev pk:=20719862976
abbrev pl:=20719861760
abbrev pm:=18258068544
abbrev pn:=16361779200
abbrev po:=0x1cb4d77e304535165d
abbrev pp:=0x800815064874c854958a5cb4cc50d48e54f5905d169869981e81f
abbrev pt:=0x238e28e18628a28a2
abbrev pu:=7188507
abbrev pv:=971480640
abbrev pw:=834931776
abbrev px:=738200320
abbrev py:=715827840
abbrev ra:=647653760
abbrev rb:=374956032
abbrev rc:=323825683
abbrev rd:=117469632
abbrev re:=9898871471
abbrev rf:=91520
abbrev rg:=7633662400
abbrev rh:=5452615680
abbrev ri:=3272343552
abbrev rj:=216320
abbrev rk:=11717376
abbrev rl:=1022611200
abbrev rm:=0x75875c2de1a22a32612201df2862ca1401445d25d644c450
abbrev rn:=0x54958a5084c748b5c661d0055615a25204df5e349e497311
abbrev ro:=0x35f34741e88628c5921007182a240a3e13c946344b3a0388
abbrev rp:=0x8181f24f2d129020d18c1ce2552d72961d3192214699207
abbrev rq:=64440241980
abbrev rr:=60144222208
abbrev rt:=58787504384
abbrev ru:=55846244688
abbrev rv:=55834710352
abbrev rx:=49085153280
abbrev ry:=48330181485
abbrev rz:=47256354816
abbrev sc:=46903593707
abbrev sd:=41439881600
abbrev se:=39219888448
abbrev sf:=39208354112
abbrev sg:=37071880256
abbrev sh:=3461952
abbrev si:=32723560320
abbrev sj:=32715573120
abbrev sk:=32220241950
abbrev sl:=31146233885
abbrev sn:=31138514781
abbrev so:=30072225820
abbrev sp:=29444126400
abbrev sq:=28353601536
abbrev sr:=27262976000
abbrev ss:=26850201600
abbrev su:=25082033600
abbrev sv:=24696157632
abbrev sw:=23911215424
abbrev sx:=23622411670
abbrev sy:=22906492224
abbrev s2:=22548579669
abbrev s3:=21474837780
abbrev s4:=20719940800
abbrev s5:=16361718735
abbrev s6:=16357848000
abbrev s7:=16110060480
abbrev s8:=15036056448
abbrev s9:=14180208640
abbrev ta:=0x7e49249218628a2
abbrev tb:=0x38b68780a50908635d7dc4db0588d05cf14c5a111e0d2
abbrev tc:=0x948a78b60830711589771441309b81d3998453c145f
abbrev td:=954207800
abbrev te:=886046772
abbrev tf:=834931825
abbrev tg:=801045440
abbrev th:=738380544
abbrev ti:=664697319
abbrev tj:=477218560
abbrev tk:=385970199
abbrev tm:=374867350
abbrev tn:=357826581
abbrev tp:=335545620
abbrev tq:=119304192
abbrev tr:=119275968
abbrev ts:=10918464
abbrev tu:=0x74b70864768a6c960640e8a01571140530960d5012
abbrev tv:=0x71865b29e1a22e31e122025f1000435924d540c34f
abbrev tw:=0x5e345d55f8532473d96cd0c149e31852039a5a241c
abbrev tx:=0x14b08804700a0c910661c8d180e7cd79084f88c496
abbrev ty:=0xc900a10614b08804749685b79c8988dd81a7d9310
abbrev tz:=9903130240
abbrev ua:=9865267757
abbrev ub:=9831713408
abbrev uc:=9668251181
abbrev ud:=8824934016
abbrev ue:=7722816
abbrev uf:=6125015
abbrev ug:=5857302
abbrev uh:=4457553
abbrev ui:=1864128
abbrev uj:=1073826853
abbrev uk:=83220
abbrev ul:=0x8a38e79a69a69249259659658618a28a28a28a2
abbrev um:=0x820820820820820820820820820820820820820
abbrev uo:=65431392000
abbrev uq:=64424755260
abbrev ur:=61203287673
abbrev ut:=53448281152
abbrev uu:=48330362880
abbrev uv:=44722028544
abbrev uw:=35433617472
abbrev ux:=32715694080
abbrev uy:=32220120990
abbrev uz:=31625170944
abbrev va:=31138633565
abbrev vb:=29451202587
abbrev vc:=22548664341
abbrev vd:=16361779215
abbrev ve:=16110121935
abbrev vf:=14110773
abbrev vg:=11998593728
abbrev vh:=11998593024
abbrev vi:=11814044363
abbrev vj:=0x9279a69a69249259659658618a28a28a28a2
abbrev vk:=0x820820820820820820820820820820820820
abbrev vl:=0x7e34d71cb65d351045
abbrev vm:=0x51569b38f209821083
abbrev vn:=0x45d39a35941c3db318
abbrev vo:=0x28b28771d71941140d8a389f597593105101
abbrev vp:=988520448
abbrev vq:=954437120
abbrev vr:=954204216
abbrev vs:=903303168
abbrev vt:=872418560
abbrev vu:=835132480
abbrev vv:=831521088
abbrev vw:=822287473
abbrev vx:=822287424
abbrev vy:=805445888
abbrev vz:=805445648
abbrev wc:=801045487
abbrev wd:=698616425
abbrev we:=6922266
abbrev wf:=5592405
abbrev wg:=469763868
abbrev wh:=436314112
abbrev wi:=425984000
abbrev wj:=357912597
abbrev wk:=357827925
abbrev wl:=323825664
abbrev wm:=318844947
abbrev wn:=288358736
abbrev wo:=285225296
abbrev wp:=285213008
abbrev wq:=234932864
abbrev wr:=205784589
abbrev wt:=100746375
abbrev wu:=100746368
abbrev wv:=0x279a69a69249259659658618a28a28a28a2
abbrev ww:=0x8e79278e49259659659618628a28a28a0
abbrev wx:=0x820820820820820820820820820820820
abbrev wy:=0x249249228a0
abbrev wz:=0x24924921860
abbrev xc:=0x208e38e3861
abbrev xd:=3221237952
abbrev xe:=3221225667
abbrev xf:=183040
abbrev xg:=0x29a68a259659659669a69a28e38e4924
abbrev xh:=0x218649249659618a28a28a28a28a28a1
abbrev xi:=8652897
abbrev xj:=85196805
abbrev xk:=71568384
abbrev xl:=6555200
abbrev xm:=5506389
abbrev xn:=2929355
abbrev xo:=15179385
abbrev xp:=14913080
abbrev xq:=12848192
abbrev xr:=0x9278e49259659659618628a28a28a0
abbrev xt:=0x8e49249659618a28a28a28a28a28a1
abbrev xu:=0x8952891035a171b40f7d37928148d7
abbrev xv:=0x81f38720d51308169930640a3c944b
abbrev xw:=0x65a7e030640a44b3c93483870424d4
abbrev xx:=0x5e355f8532476d93cd0c149e5205a2
abbrev xy:=0x44b34838740a3c930665a7e04d4042
abbrev xz:=0x40a4482ce1428e05d475a3063c9347
abbrev ya:=0x38b44834740a3c930669d823517085
abbrev yb:=0x404c648750854958a5cb34c6587de
abbrev yc:=0x278e49259659659618628a28a28a0
abbrev yd:=0x249249659618a28a28a28a28a28a1
abbrev ye:=971247168
abbrev yf:=937168320
abbrev yg:=920128950
abbrev yh:=903086080
abbrev yi:=851971200
abbrev yj:=786627
abbrev yk:=749734656
abbrev yl:=647498112
abbrev ym:=494143296
abbrev yn:=357913920
abbrev yo:=318846144
abbrev yp:=221512525
abbrev yq:=153354249
abbrev yr:=66537656189
abbrev yu:=62174531136
abbrev yv:=57811406197
abbrev yw:=56706993460
abbrev yx:=56651415824
abbrev yy:=55848422656
abbrev yz:=55848209716
abbrev zd:=55846240512
abbrev ze:=55616683200
abbrev zf:=51539742800
abbrev zg:=50164064256
abbrev zh:=47982840576
abbrev zi:=42530245095
abbrev zj:=41355837760
abbrev zk:=32723558400
abbrev zl:=32220119040
abbrev zm:=31632654365
abbrev zn:=31625054045
abbrev zo:=29444124672
abbrev zp:=28998108891
abbrev zq:=27924104832
abbrev zr:=26843547200
abbrev zt:=25088061440
abbrev zu:=24702186944
abbrev zv:=23909118272
abbrev zw:=23909105984
abbrev zx:=22906406208
abbrev zy:=21760049488
abbrev zz:=20724842496
abbrev L0:=20406076608
abbrev L4:=20401173715
abbrev L7:=19613102144
abbrev L9:=19598409728
abbrev St:=18538824768
abbrev aa0:=16357847055
abbrev aa1:=16357786560
abbrev aa2:=15270993920
abbrev aa3:=15267324814
abbrev aa4:=15036113792
abbrev aa5:=11995709440
abbrev aa6:=0x9659a69a69a6924924861861862
abbrev aa7:=0x8e38e3861
abbrev aa8:=0x8638e38e39249249249248628a0
abbrev aa9:=0x269259669e38e28a28a28a38e3
abbrev ab0:=0x238e38e39249249249248628a0
abbrev ab1:=0x229a49249659658a28a28a28a2
abbrev ab2:=7989120
abbrev ab3:=7722845
abbrev ab4:=6656000
abbrev ab5:=6389784
abbrev ab6:=3994560
abbrev ab7:=2884288
abbrev ab8:=9898609280
abbrev ab9:=9798156288
abbrev ac0:=9666036288
abbrev ac1:=9663778345
abbrev ac2:=91542
abbrev ac3:=8795459116
abbrev ac4:=8761902720
abbrev ac5:=8594247168
abbrev ac6:=798912
abbrev ac7:=6543139200
abbrev ac8:=6442459392
abbrev ac9:=5453905920
abbrev ad0:=5452595525
abbrev ad1:=5452595205
abbrev ad2:=4311744832
abbrev ad3:=229432
abbrev ad4:=216372
abbrev ad5:=158118
abbrev ad6:=1178944640
abbrev ad7:=1178862720
abbrev ad8:=1140852736
abbrev ad9:=1111819392
abbrev ae0:=1056698240
abbrev ae1:=1040445312
abbrev ae2:=1039404925
abbrev ae3:=1006882620
abbrev ae4:=1006882560
abbrev ae5:=0xffffffff
abbrev ae6:=0x9a69669259659669a28e4965
abbrev ae7:=0x9a49249659658a28a28a28a2
abbrev ae8:=0x8669a39249249218618628a0
abbrev ae9:=0x8659669e38e28a28a28a38e3
abbrev af0:=0x7ffffffffffffffffffffff
abbrev af1:=0x269a69a69a69a28a28e4965
abbrev af2:=0x269a39249249218618628a0
abbrev af3:=0x259669e38e28a28a28a38e3
abbrev af4:=971247225
abbrev af5:=956538489
abbrev af6:=954207744
abbrev af7:=920350134
abbrev af8:=905973174
abbrev af9:=886046720
abbrev ag0:=87381
abbrev ag1:=832704576
abbrev ag2:=831521104
abbrev ag3:=830996560
abbrev ag4:=822218832
abbrev ag5:=822083904
abbrev ag6:=816455696
abbrev ag7:=805445904
abbrev ag8:=788724719
abbrev ag9:=788724672
abbrev ah0:=784001920
abbrev ah1:=766774080
abbrev ah2:=647653798
abbrev ah3:=604129572
abbrev ah4:=565850432
abbrev ah5:=537010432
abbrev ah6:=537002240
abbrev ah7:=503441280
abbrev ah8:=391999488
abbrev ah9:=369100182
abbrev ai0:=352322880
abbrev ai1:=340869120
abbrev ai2:=323747859
abbrev ai3:=318846163
abbrev ai4:=288362816
abbrev ai5:=286798160
abbrev ai6:=286785872
abbrev ai7:=285225280
abbrev ai8:=268443904
abbrev ai9:=205899264
abbrev aj0:=172068522
abbrev aj1:=138776064
abbrev aj2:=119304640
abbrev aj3:=105202823
abbrev aj4:=105120903
abbrev aj5:=100748454
abbrev aj6:=100748416
abbrev aj7:=100679808
abbrev aj8:=0x9e89e7a269e28e4924965
abbrev aj9:=0x8a19238e39249249218a2
abbrev ak0:=0x8638a4924924924924862
abbrev ak1:=0x8238a4924924924924862
abbrev ak2:=9586944
abbrev ak3:=5591061
abbrev ak4:=2928640
abbrev ak5:=158080
abbrev ak6:=1331205
abbrev ak7:=0x29a289a79e28e4924925
abbrev ak8:=0x269a59659669a68a28e3
abbrev ak9:=0x259269a49659658e3861
abbrev al0:=0x238a4924924924924862
abbrev al1:=0x218e38e4924924924862
abbrev al2:=0x208e48a3924924921862
abbrev al3:=0x208e38618618a28a28a2
lemma e7:N.all (fun x=>(Nat.land x a9==x)&&(x != 0)&&(x != a9))=true:=by decide +kernel
lemma f0:N.Nodup:=by decide +kernel
abbrev Xq:List (ℕ×ℕ):=[]
abbrev Xr:=[(oj,5)]
abbrev Xs:List (ℕ×ℕ):=[]
abbrev Xt:=[(mj,7)]
abbrev Wd:List (ℕ×ℕ):=[]
abbrev We:List (ℕ×ℕ):=[]
abbrev Wf:=[(9853248,8),(ib,8),(56922213696,8),(rj,5),(ak2,5),(lr,6)]
abbrev Wg:List (ℕ×ℕ):=[]
abbrev Wh:List (ℕ×ℕ):=[]
abbrev Qv:=[(eb,7),(eg,7),(kz,5),(ms,5),(yh,5),(me,5),(mg,8)]
abbrev Mh:=[(af9,5),(kz,5)]
abbrev Ij:=[(eb,7),(eg,7),(kz,5),(ms,5),(yh,5),(me,5),(eg,8)]
abbrev Ik:=[(eb,7),(eg,7),(kz,5),(ms,5),(yh,5),(me,5)]
abbrev Wi:List (ℕ×ℕ):=[]
abbrev Wj:List (ℕ×ℕ):=[]
abbrev Le:=[(ir,4)]
abbrev Ww:List (ℕ×ℕ):=[]
abbrev Wo:List (ℕ×ℕ):=[]
abbrev Wx:=[(ac0,5),(xl,5),(fe,5)]
abbrev Hh:=[(io,7),(dq,7),(rf,5),(rj,5),(iq,5),(dy,5),(fy,5),(dt,5),(og,6),(es,8)]
abbrev Hi:=[(io,7),(dq,7),(rf,5),(rj,5),(iq,5),(dy,5),(fy,5),(dt,5),(og,6)]
abbrev Wk:=[(3185,4)]
abbrev Wl:=[(oh,6)]
abbrev Wm:=[(sx,9)]
abbrev Wn:=[(jb,6)]
abbrev Wp:=[(27924103168,5)]
abbrev Wq:=[(aa4,8),(ph,5),(fe,5),(zl,6),(jb,6)]
abbrev Wr:=[(ev,10)]
abbrev Ws:List (ℕ×ℕ):=[]
abbrev Wt:=[(we,7),(5058579,7),(6553625,5),(102425,5),(4980755,5),(ab5,5),(4526097,5)]
abbrev Wu:=[(mm,9),(fx,7),(ix,7),(fq,5),(gm,5),(wh,5),(fp,5)]
abbrev Wv:=[(mw,10)]
abbrev Wy:=af
abbrev Wz:=[(sx,9)]
abbrev Xa:List (ℕ×ℕ):=[]
abbrev Js:List (ℕ×ℕ):=[]
abbrev Jt:=[(fv,4)]
abbrev Ju:List (ℕ×ℕ):=[]
abbrev Jv:=[(pw,5),(vx,4),(835129344,4)]
abbrev Jw:List (ℕ×ℕ):=[]
abbrev Jx:=[(pg,7),(fx,6),(rb,6),(32220241920,7),(15036112896,4),(19634061312,5)]
abbrev Jy:=[(sk,10)]
abbrev Jz:List (ℕ×ℕ):=[]
abbrev Mm:=[(af6,6)]
abbrev Qh:=[(fe,5),(ke,5),(ph,5),(yy,7),(kc,8),(rr,5),(rk,5),(rz,4)]
abbrev Qi:=[(ph,5),(fe,5),(yy,7),(kc,6)]
abbrev Ka:=[(ik,6),(13962052416,5),(s8,4)]
abbrev Kb:=[(gm,5),(mj,6),(jt,6),(od,7),(vu,7),(pw,5),(vx,4),(ml,6)]
abbrev Kc:=[(ab4,5),(ts,6),(od,7),(954433536,5)]
abbrev Kd:List (ℕ×ℕ):=[]
abbrev Ke:List (ℕ×ℕ):=[]
abbrev Kf:=[(tp,4)]
abbrev Kg:=[(jr,6),(wg,5)]
abbrev Qs:=[(fx,6),(ix,6),(rb,6),(jv,6),(es,6),(mi,7),(tj,7),(jb,5),(ab2,6),(rf,5),(58240,5)]
abbrev Ih:=[(fx,6),(ix,6),(rb,6),(jv,6),(es,6),(mi,7),(tj,7),(jb,5),(ab2,6),(mm,9)]
abbrev Iy:=[(fx,6),(ix,6),(rb,6),(jv,6),(es,6),(mi,7),(tj,7),(jb,5),(ab2,6),(dy,5),(rf,5)]
abbrev Iz:=[(fx,6),(ix,6),(rb,6),(jv,6),(es,6),(mi,7),(tj,7),(jb,5),(ab2,6)]
abbrev Kh:=[(ev,9),(sk,9),(uy,9),(mw,9),(we,6),(ug,6)]
abbrev Ki:=[(nr,9),(iz,9),(ab6,9),(si,11),(tq,7)]
abbrev Kj:=[(gi,8),(ik,7),(fe,5),(xl,5),(ac0,5),(11811160768,5),(ab7,4),(zr,5)]
abbrev Kk:List (ℕ×ℕ):=[]
abbrev Kl:=[(vc,7),(ag0,7),(s3,5)]
abbrev Km:List (ℕ×ℕ):=[]
abbrev Kn:List (ℕ×ℕ):=[]
abbrev Ko:=[(954204160,5),(698613760,5),(wi,5),(gm,5),(687868480,4),(ml,7)]
abbrev Kp:=[(12848241,8),(kg,9),(52626395185,9),(199728,5),(xi,5),(51552190512,5)]
abbrev Kq:=[(s2,7),(eo,7),(ov,5),(s3,5),(St,5),(21810382080,5)]
abbrev Kr:=[(eo,7),(1235,5),(fy,5)]
abbrev Ks:=[(pi,9),(sn,8),(ip,8),(1625,5),(1820,5),(zr,5),(fp,5)]
abbrev Kt:=[(nq,6),(ex,6),(iy,6),(ii,6)]
abbrev Ku:List (ℕ×ℕ):=[]
abbrev Kv:=[(wm,6),(79059,6)]
abbrev Kw:=[(es,6)]
abbrev Py:=[(nj,8),(fy,5),(iq,5),(dy,5),(gv,5),(ac6,5),(rf,5),(ui,6),(yn,7),(tr,6),(gn,7),(es,8)]
abbrev Hx:=[(nj,8),(fy,5),(iq,5),(dy,5),(gv,5),(ac6,5),(rf,5),(ui,6),(yn,7),(tr,6),(gn,7),(mm,10)]
abbrev Hy:=[(nj,8),(fy,5),(iq,5),(dy,5),(gv,5),(ac6,5),(rf,5),(ui,6),(yn,7),(tr,6),(gn,7)]
abbrev Qb:=[(eo,7),(fa,8),(1235,5),(ov,5),(1430,5),(uk,5),(24966,5),(rf,5),(iq,5),(dy,5),(fy,5),(gn,7),(ag0,6),(es,8)]
abbrev Hz:=[(eo,7),(fa,8),(1235,5),(ov,5),(1430,5),(uk,5),(24966,5),(rf,5),(iq,5),(dy,5),(fy,5),(gn,7),(ag0,6),(95703,9)]
abbrev Ia:=[(eo,7),(fa,8),(1235,5),(ov,5),(1430,5),(uk,5),(24966,5),(rf,5),(iq,5),(dy,5),(fy,5),(gn,7),(ag0,6)]
abbrev Ql:=[(iy,6),(eg,6),(eb,6),(io,6),(md,7),(mr,4),(ff,4),(pw,5),(vs,7),(md,8)]
abbrev Id:=[(iy,6),(eg,6),(eb,6),(io,6),(md,7),(mr,4),(ff,4),(pw,5),(vs,7),(iy,7)]
abbrev Iw:=[(iy,6),(eg,6),(eb,6),(io,6),(md,7),(mr,4),(ff,4),(pw,5),(vs,7),(fo,9)]
abbrev Ix:=[(iy,6),(eg,6),(eb,6),(io,6),(md,7),(mr,4),(ff,4),(pw,5),(vs,7)]
abbrev Kx:=[(pg,6)]
abbrev Pv:=[(sv,9),(kn,9),(ln,9),(s6,10),(ew,10),(sp,10),(fd,10),(ll,10),(ed,10),(ev,9),(ee,9),(fe,5),(ft,6),(lp,7),(fk,7),(si,11)]
abbrev Hv:=[(sv,9),(kn,9),(ln,9),(s6,10),(ew,10),(sp,10),(fd,10),(ll,10),(ed,10),(ev,9),(ee,9),(fe,5),(ft,6),(lp,7),(fk,7),(sj,8),(sq,6)]
abbrev Hw:=[(sv,9),(kn,9),(ln,9),(s6,10),(ew,10),(sp,10),(fd,10),(ll,10),(ed,10),(ev,9),(ee,9),(fe,5),(ft,6),(lp,7),(fk,7)]
abbrev Ky:=[(xd,5),(St,5),(lv,6),(pk,6)]
abbrev Kz:=[(dq,7),(rg,8),(38168166400,5),(dy,5),(dt,5),(kt,6),(it,6),(fc,8),(3271569408,5)]
abbrev La:=[(vt,4)]
abbrev Lb:=[(fo,9),(jv,7),(306709632,5),(fy,5),(dt,5),(ol,6),(664535040,5),(119275520,4),(tr,6)]
abbrev Lc:=[(22900987221,10)]
abbrev Ld:=[(95703,9),(pj,9)]
abbrev Lf:=[(zq,6),(443025024,5)]
abbrev Pz:=[(iw,8),(1235,5),(3185,5),(uh,5),(yj,5),(xi,5),(gv,5),(xq,5),(oo,5),(ol,6),(yi,6),(iz,9)]
abbrev Qa:=[(iw,8),(1235,5),(3185,5),(uh,5),(yj,5),(xi,5),(gv,5),(xq,5),(oo,5),(ol,6),(yi,6)]
abbrev Lg:=[(jd,10),(tk,8),(kn,8),(ad1,5),(ai0,5),(fy,5),(iq,5),(dy,5),(ii,6),(dx,10)]
abbrev Lh:=[(dx,10),(jd,10)]
abbrev Li:=[(fo,9)]
abbrev Lj:=ae
abbrev Lk:List (ℕ×ℕ):=[]
abbrev Qy:=[(s2,7),(ia,7),(3185,5),(ic,5),(3380,5),(uk,5),(149796,5),(rj,5),(ib,6),(uw,5),(lr,6),(ib,8)]
abbrev Il:=[(s2,7),(ia,7),(3185,5),(ic,5),(3380,5),(uk,5),(149796,5),(rj,5),(ib,6),(uw,5),(lr,6),(220533,9)]
abbrev Im:=[(s2,7),(ia,7),(3185,5),(ic,5),(3380,5),(uk,5),(149796,5),(rj,5),(ib,6),(uw,5),(lr,6)]
abbrev Ll:=[(zx,9),(gj,7),(ix,7),(fv,5),(gm,5),(ey,5),(fp,5)]
abbrev Lm:=[(mm,9),(wl,7),(eg,7),(51130368,5),(ms,5)]
abbrev Ln:=[(ah8,8),(nj,8),(wl,6),(eg,6),(tq,6),(rb,6),(jv,6),(es,6),(gn,7),(yo,5),(352408896,5),(rd,5)]
abbrev Mb:=[(uh,5),(uk,5),(xm,6)]
abbrev Hg:=[(ss,6),(gi,6),(gg,6),(ts,6),(o9,6),(nc,6),(gy,7),(o7,7),(ke,5),(ga,8)]
abbrev It:=[(ss,6),(gi,6),(gg,6),(ts,6),(o9,6),(nc,6),(gy,7),(o7,7),(ke,5),(ga,9)]
abbrev Iu:=[(ss,6),(gi,6),(gg,6),(ts,6),(o9,6),(nc,6),(gy,7),(o7,7),(ke,5)]
abbrev Lo:=[(lv,6),(pk,6),(ii,6),(lr,6),(kt,6),(it,6),(lp,7),(gn,7)]
abbrev Lp:=[(jd,10),(dx,9),(su,9),(wm,6),(eo,6),(pk,6),(ii,6),(kt,6),(it,6),(es,6)]
abbrev Lq:=[(nr,9),(iz,9),(kx,10),(dn,11),(si,11)]
abbrev Lr:=[(ab6,9),(ah1,9)]
abbrev Ls:=[(fc,9),(s6,10)]
abbrev Lt:List (ℕ×ℕ):=[]
abbrev Qf:=[(io,7),(md,8),(kz,5),(ff,5),(iq,5),(xq,5),(ak2,5),(8788032,5),(rj,5),(eb,6),(mg,6),(eg,6),(9853248,8)]
abbrev Qg:=[(io,7),(md,8),(kz,5),(ff,5),(iq,5),(xq,5),(ak2,5),(8788032,5),(rj,5),(eb,6),(mg,6),(eg,6)]
abbrev Lu:=[(ee,10),(kh,10)]
abbrev Lv:List (ℕ×ℕ):=[]
abbrev Qq:=[(px,5),(dt,5),(aa2,6),(lh,8)]
abbrev Ii:=ad
abbrev Ja:=ad
abbrev Jb:=[(px,5),(dt,5),(aa2,6)]
abbrev Lw:=[(dv,10),(vh,7),(aj2,8),(rg,8),(eu,10),(ri,5),(dt,5),(tq,6)]
abbrev Lx:=[(ee,10),(dv,10)]
abbrev Ly:=[(ek,6),(gj,6),(nt,4),(mr,4),(rh,4)]
abbrev Rc:=[(ik,6),(gg,6),(jt,6),(ol,6),(ec,6),(kk,7),(vg,7),(dr,7),(ox,4),(jm,4),(dr,8)]
abbrev In:=[(ik,6),(gg,6),(jt,6),(ol,6),(ec,6),(kk,7),(vg,7),(dr,7),(ox,4),(jm,4),(vh,7)]
abbrev Io:=[(ik,6),(gg,6),(jt,6),(ol,6),(ec,6),(kk,7),(vg,7),(dr,7),(ox,4),(jm,4)]
abbrev Qr:=[(kt,6),(it,6),(ec,6),(sd,7),(ky,7),(nl,4),(rh,4),(ak5,4),(ff,4),(ky,8)]
abbrev Ig:=ac
abbrev Iv:=[(kt,6),(it,6),(ec,6),(sd,7),(ky,7),(nl,4),(rh,4),(ak5,4),(ff,4),(dq,7)]
abbrev Jc:=[(kt,6),(it,6),(ec,6),(sd,7),(ky,7),(nl,4),(rh,4),(ak5,4),(ff,4),(oj,5),(153920,5),(dt,5)]
abbrev Jd:=ac
abbrev Je:=[(kt,6),(it,6),(ec,6),(sd,7),(ky,7),(nl,4),(rh,4),(ak5,4),(ff,4)]
abbrev Lz:=[(kx,9),(ja,6),(sh,6),(ts,6),(jt,6),(en,7),(th,5)]
abbrev Ma:=[(yw,7),(jo,7)]
abbrev Mn:=[(vq,8),(yi,6),(og,6),(mi,7),(py,6)]
abbrev Hp:=[(dc,9),(en,7),(ns,7),(aa1,7),(dr,7),(gc,8),(th,5),(gc,9)]
abbrev Hq:=[(dc,9),(en,7),(ns,7),(aa1,7),(dr,7),(gc,8),(th,5)]
abbrev Pt:=[(pn,9),(ep,9),(kr,9),(kx,9),(dc,9),(ee,9),(dv,9),(kh,9),(tg,10),(gb,10),(ja,6),(it,6),(ik,6),(jt,6),(sh,6),(dr,7),(en,7),(rx,7),(yl,5),(rd,5),(jb,5),(rk,5),(rz,4),(dr,8),(ns,8),(gc,9)]
abbrev Hr:=[(pn,9),(ep,9),(kr,9),(kx,9),(dc,9),(ee,9),(dv,9),(kh,9),(tg,10),(gb,10),(ja,6),(it,6),(ik,6),(jt,6),(sh,6),(dr,7),(en,7),(rx,7),(yl,5),(rd,5),(jb,5),(rk,5),(rz,4),(dq,7)]
abbrev Hs:=[(pn,9),(ep,9),(kr,9),(kx,9),(dc,9),(ee,9),(dv,9),(kh,9),(tg,10),(gb,10),(ja,6),(it,6),(ik,6),(jt,6),(sh,6),(dr,7),(en,7),(rx,7),(yl,5),(rd,5),(jb,5),(rk,5),(rz,4)]
abbrev Mc:=[(pl,5),(318844928,5),(ir,5),(lv,6),(ec,6)]
abbrev Oi:=[(gy,9)]
abbrev Oj:=[(ga,9)]
abbrev Ok:=[(gy,9)]
abbrev Ol:=[(ga,8),(gg,6),(ts,6),(o9,6),(nc,6),(gy,7),(ke,5)]
abbrev No:=[(kv,7),(mf,7)]
abbrev Md:=[(nr,9),(iz,9),(jd,10),(si,11),(cs,12),(L4,8),(ej,8),(pn,9),(kx,9),(55616679987,9),(uy,9),(nm,10),(855641331,8),(32723437440,9),(46903590955,8),(aa0,8)]
abbrev Qm:=[(L0,7),(s4,8),(gv,5),(pm,5),(jm,5),(ac6,5),(xd,5),(yo,5),(ir,5)]
abbrev Qn:=[(L0,7),(s4,8),(gv,5),(pm,5),(jm,5),(ac6,5),(xd,5),(yo,5)]
abbrev Me:=[(gh,9),(iy,7),(ft,7),(5591040,5),(mr,5),(ek,6),(gj,6)]
abbrev Mf:=[(mj,7),(ow,7),(iy,7),(ue,8),(ym,8),(mr,5),(fq,5),(ai1,5)]
abbrev Mg:=[(gh,9),(sy,10),(ie,10),(fd,10),(ed,10),(oq,10),(mj,7),(sh,7),(ow,7),(ft,7),(fv,5),(nt,5),(mr,5),(ms,5),(gm,5),(ai1,5),(ek,6),(gj,6)]
abbrev Mi:=[(ex,8),(eg,8),(eb,8),(889195893,9),(xj,5),(af9,5),(kz,5),(gr,5),(ai0,5),(oj,5)]
abbrev Mj:=[(em,9),(wj,9),(dj,10),(ed,10),(ez,10),(dn,11),(cs,12),(dq,7),(mb,8),(tr,6),(rx,7),(so,7),(ft,6),(7633633735,7)]
abbrev Mk:=[(wh,5),(aa5,5),(sr,4),(27263078400,6)]
abbrev Ml:=[(zo,9),(gh,9),(vh,7),(fx,7),(aa5,5),(fv,5),(wh,5),(fq,5),(ja,6),(443023360,4),(ox,4),(pg,6),(wi,5)]
abbrev Qe:=[(ux,8),(sj,8),(kc,8),(lh,8),(uo,9),(gc,9),(sq,6),(en,7),(wh,5),(fp,5)]
abbrev Nk:=[(dq,7),(58240,5),(xf,5),(px,5)]
abbrev Ib:=[(ux,8),(sj,8),(kc,8),(lh,8),(uo,9),(gc,9),(sq,6),(en,7),(ae4,8)]
abbrev Ic:=[(ux,8),(sj,8),(kc,8),(lh,8),(uo,9),(gc,9),(sq,6),(en,7)]
abbrev Mo:=[(ii,7),(ey,5),(26843648000,5)]
abbrev Mp:=[(gr,5)]
abbrev Mq:=[(ad3,5)]
abbrev Mr:=[(mb,8),(kv,8),(mw,9),(ds,9),(369188864,5),(dy,5),(ir,5),(1597830,6),(ug,6),(ac2,6),(108186,6),(rf,5),(74898,5)]
abbrev Ms:=[(js,7)]
abbrev Mt:=[(oh,6)]
abbrev Mu:=[(iw,8),(ra,8),(oz,8),(gk,9),(tm,7)]
abbrev Mv:=[(af7,11)]
abbrev Mw:=af
abbrev Mx:=[(124830,9)]
abbrev My:=af
abbrev Mz:=ae
abbrev Hl:=[(ac2,6),(ad4,6),(es,6),(io,6),(jr,6),(dq,6),(mf,7),(mb,7),(af8,7),(oi,7),(ah9,5),(ad5,5),(mb,8)]
abbrev Hm:=[(ac2,6),(ad4,6),(es,6),(io,6),(jr,6),(dq,6),(mf,7),(mb,7),(af8,7),(oi,7),(ah9,5),(ad5,5)]
abbrev Na:=[(ym,8),(mj,6),(sh,6),(iy,6),(tj,7),(ue,7),(nt,4),(494260224,7)]
abbrev Nb:=[(mw,9),(ds,9),(gk,9),(fw,9),(ob,9),(yg,9),(dy,5),(74898,5),(ir,5),(4719762,5)]
abbrev Nc:=[(1625,5),(1820,5),(fp,5),(218104640,4)]
abbrev Nd:=[(dr,9)]
abbrev Nf:=[(oc,10)]
abbrev Ng:List (ℕ×ℕ):=[]
abbrev Nh:=[(yk,6),(jb,6),(py,6)]
abbrev Ni:=[(vr,7),(ah0,9),(mw,9),(yk,6)]
abbrev Nj:=[(mw,10)]
abbrev Nl:=[(my,9),(jo,8),(ae4,8),(1820,5),(xf,5),(fp,5),(px,5)]
abbrev Nm:=[(ae3,10)]
abbrev Nn:=[(ds,10)]
abbrev Hj:=[(ob,9),(6923930,7),(xp,7),(td,7),(iw,7),(mi,7),(oc,8),(il,8),(il,9)]
abbrev Hk:=[(ob,9),(6923930,7),(xp,7),(td,7),(iw,7),(mi,7),(oc,8),(il,8)]
abbrev Np:=[(kv,8),(ds,9),(nz,9),(jn,9),(mx,10),(fq,5),(gm,5),(en,7)]
abbrev Nq:=[(em,8)]
abbrev Nr:=[(fq,5),(rk,6),(yk,6)]
abbrev Ns:=[(vw,8)]
abbrev Nt:=[(920346624,8),(ae1,9),(rl,9),(il,9),(xf,5),(io,6),(dq,6),(ff,4)]
abbrev Nu:=[(ae0,11)]
abbrev Nv:=[(eb,7),(kz,5),(mh,5),(te,6)]
abbrev Nw:=[(im,9)]
abbrev Nx:=[(jn,10)]
abbrev Ny:=[(my,9)]
abbrev Nz:=[(im,9)]
abbrev Qo:=[(em,8),(im,8),(gk,9),(fw,9),(ob,9),(nz,9),(xf,5),(mh,5),(jf,6),(te,6),(il,8),(jf,7)]
abbrev Qp:=[(em,8),(im,8),(gk,9),(fw,9),(ob,9),(nz,9),(xf,5),(mh,5),(jf,6),(te,6),(il,8)]
abbrev Oa:=[(ky,8),(en,8)]
abbrev Ob:=[(my,9),(eb,7),(ah2,9),(mw,9),(gk,9)]
abbrev Oc:=[(my,9)]
abbrev Od:=ae
abbrev Oe:=[(oz,9)]
abbrev Pw:=[(yg,9),(fw,9),(ds,9),(mw,9),(jn,9),(nz,9),(ob,9),(gk,9),(es,6),(ad4,6),(js,6),(we,6),(en,7),(tm,7),(vp,7),(jb,5),(oz,9)]
abbrev Px:=[(yg,9),(fw,9),(ds,9),(mw,9),(jn,9),(nz,9),(ob,9),(gk,9),(es,6),(ad4,6),(js,6),(we,6),(en,7),(tm,7),(vp,7),(jb,5)]
abbrev Hn:=[(3185,4),(ia,6),(nc,6),(o7,7),(kg,8),(kd,8),(ur,7),(237177,7)]
abbrev Ho:=[(kg,8),(kd,7),(ur,7),(237177,7),(o7,7)]
abbrev Of:List (ℕ×ℕ):=[]
abbrev Qz:=[(dv,9),(lw,7),(yp,7),(lj,7),(wd,7),(nf,8),(ry,8),(pb,7),(zh,6)]
abbrev Ir:=[(dv,9),(lw,7),(yp,7),(lj,7),(wd,7),(nf,8),(ry,8),(pb,7),(mh,5)]
abbrev Is:=[(dv,9),(lw,7),(yp,7),(lj,7),(wd,7),(nf,8),(ry,8),(pb,7)]
abbrev Qj:=[(dj,10),(nz,9),(pe,9),(fd,9),(sl,9),(ab3,9),(o4,9),(cv,9),(gx,9),(xo,9),(va,9),(gz,9),(li,10),(pf,6),(ek,6),(lf,6),(ng,7),(uu,7),(lj,7),(cv,10),(fd,10)]
abbrev Ip:=[(dj,10),(nz,9),(pe,9),(fd,9),(sl,9),(ab3,9),(o4,9),(cv,9),(gx,9),(xo,9),(va,9),(gz,9),(li,10),(pf,6),(ek,6),(lf,6),(ng,7),(uu,7),(lj,7),(kc,8)]
abbrev Iq:=[(dj,10),(nz,9),(pe,9),(fd,9),(sl,9),(ab3,9),(o4,9),(cv,9),(gx,9),(xo,9),(va,9),(gz,9),(li,10),(pf,6),(ek,6),(lf,6),(ng,7),(uu,7),(lj,7)]
abbrev Og:=[(jc,9),(gh,9),(28998217755,10),(fz,11),(cg,12),(cs,12),(fj,12),(ns,8),(dr,8),(lm,8),(28991139867,8),(sn,8),(kd,8),(ip,8),(kv,8)]
abbrev Oh:=[(mg,8),(im,9),(tf,9),(mh,5),(oj,5),(te,6),(oh,6)]
abbrev Om:=[(fc,9)]
abbrev On:=[(dy,5)]
abbrev Oo:=[(ll,10),(ek,7),(ue,8),(ab4,5),(fv,5),(pm,5),(7604032,6)]
abbrev Op:=[(gh,9),(jc,9)]
abbrev Qw:=[(eo,7),(fa,8),(nj,8),(1235,5),(uh,5),(yj,5),(1430,5),(gv,5),(eg,6),(oy,7),(tp,5),(xm,6),(iz,9)]
abbrev Qx:=[(eo,7),(fa,8),(nj,8),(1235,5),(uh,5),(yj,5),(1430,5),(gv,5),(eg,6),(oy,7),(tp,5),(xm,6)]
abbrev Oq:=[(ie,10),(ed,10)]
abbrev Os:=[(sy,10)]
abbrev Ot:=[(ed,10),(kp,8),(fd,9),(oq,9),(ss,6),(ek,6),(nq,6),(iy,6),(ii,6),(lr,6),(30541987840,7)]
abbrev Ou:=[(sv,9),(fc,9)]
abbrev Ov:=[(em,9)]
abbrev Ow:=[(fs,8)]
abbrev Ox:=[(fc,9)]
abbrev Oy:=[(ib,8)]
abbrev Oz:=[(em,8),(57797729600,9),(dc,9),(153920,5),(rj,5),(oj,5),(dt,5),(nc,6),(ec,6)]
abbrev Pa:=[(jc,8),(jt,6),(ut,7),(62174527488,7)]
abbrev Pb:=[(dj,10),(gx,10),(cv,10),(ae2,11),(64440487740,11),(du,11),(cs,12),(15175737,8),(vf,8),(kg,8),(em,8),(855850227,9),(903303221,9),(rq,9),(kh,9),(kx,9),(gw,9),(te,6),(vr,6),(ic,5),(dt,5)]
abbrev Pc:=[(xl,5),(gm,5)]
abbrev Pd:=[(ff,5)]
abbrev Pe:=[(ug,8),(13844532,8),(851968050,7),(js,7),(221238,6),(805503024,5)]
abbrev Pf:=[(jv,8),(22900901184,8),(lu,9),(ex,7)]
abbrev Pg:=[(pj,9),(220533,9),(oz,9),(gl,10),(ie,10),(fw,9)]
abbrev Ph:=[(11983680,9),(fc,9),(ej,9),(ez,10),(vb,11)]
abbrev Qc:=[(wf,8),(gv,5),(uh,5),(yj,5),(rf,5),(uk,5),(24966,5),(1430,5),(1235,5),(ui,6),(oz,9)]
abbrev Qd:=[(wf,8),(gv,5),(uh,5),(yj,5),(rf,5),(uk,5),(24966,5),(1430,5),(1235,5),(ui,6)]
abbrev Pj:List (ℕ×ℕ):=[]
abbrev Pk:=[(oi,7),(gc,8),(aa3,6)]
abbrev Pl:=[(42530404839,10),(gb,10),(oi,7),(aa0,8),(nh,8),(ag8,9),(nd,9),(48318569325,7)]
abbrev Pi:=[(pj,9),(ee,10),(cr,10),(ew,10),(14114165,10),(dj,10),(gx,10),(cg,12),(ek,7),(kv,8),(so,8),(pa,11)]
abbrev Pm:=[(ti,10),(tg,10),(187478027,7),(10918505,7),(wd,7),(en,7),(ag8,9)]
abbrev Ht:=[(cs,12),(li,10),(sc,10),(vd,10),(s5,10),(ve,10),(ti,10),(pa,11),(wc,11),(pd,7),(lw,7),(vi,7),(oi,7),(jw,7),(oy,7),(nf,8),(pc,8),(nd,9),(ad5,5),(xn,8),(ad1,5),(ah2,9)]
abbrev Hu:=[(cs,12),(li,10),(sc,10),(vd,10),(s5,10),(ve,10),(ti,10),(pa,11),(wc,11),(pd,7),(lw,7),(vi,7),(oi,7),(jw,7),(oy,7),(nf,8),(pc,8),(nd,9),(ad5,5),(xn,8)]
abbrev Pu:=[(cs,12),(li,10),(sc,10),(vd,10),(s5,10),(ve,10),(ti,10),(pa,11),(wc,11),(pd,7),(lw,7),(vi,7),(oi,7),(jw,7),(oy,7),(nf,8),(pc,8),(nd,9),(ad5,5)]
abbrev Pn:=[(pu,9),(vf,9),(gl,10),(dn,11),(cg,12),(fb,13),(xn,8),(3461965,8),(fw,9)]
abbrev Po:=[(nj,8),(lu,8),(it,6),(ex,6),(23997187456,7),(24702092736,7)]
abbrev He:=[(cr,10),(kp,8),(lu,8),(su,9),(zt,9),(km,9),(zu,9),(ii,6),(kt,6),(ex,6),(lv,6),(zz,6),(lp,7),(ac9,4),(ri,4),(ln,9)]
abbrev Hf:=[(cr,10),(kp,8),(lu,8),(su,9),(zt,9),(km,9),(zu,9),(ii,6),(kt,6),(ex,6),(lv,6),(zz,6),(lp,7),(ac9,4),(ri,4)]
abbrev Pp:=[(20719940819,10),(dj,10),(ez,10),(af4,10),(dv,10),(kl,11),(cg,12),(dq,7),(jo,8),(27924104858,8)]
abbrev Qk:=[(ix,7),(eg,7),(os,8),(ms,5),(xj,5),(gm,5),(yq,5),(fp,5),(tn,6),(eo,6),(ow,6),(eg,8)]
abbrev Ie:=[(ix,7),(eg,7),(os,8),(ms,5),(xj,5),(gm,5),(yq,5),(fp,5),(tn,6),(eo,6),(ow,6),(wi,5),(ip,8),(ml,7)]
abbrev If:=[(ix,7),(eg,7),(os,8),(ms,5),(xj,5),(gm,5),(yq,5),(fp,5),(tn,6),(eo,6),(ow,6)]
abbrev Pq:=[(nr,9),(ez,10),(ds,10),(ie,10),(29451093696,10),(dn,11),(cs,12),(ix,7),(fx,7),(aj2,8),(mg,6),(ol,6),(dt,5)]
abbrev Qt:=[(cr,10),(rc,8),(wk,8),(dx,9),(ai2,6),(4981971,6),(79059,6),(ak3,6),(tn,6),(xm,6),(ug,6),(ac2,6),(tk,7),(fa,7),(jw,7),(oy,7),(tm,7),(oz,9)]
abbrev Qu:=[(cr,10),(rc,8),(wk,8),(dx,9),(ai2,6),(4981971,6),(79059,6),(ak3,6),(tn,6),(xm,6),(ug,6),(ac2,6),(tk,7),(fa,7),(jw,7),(oy,7),(tm,7)]
abbrev Ra:=[(jn,9),(lf,6),(pf,6),(ft,6),(yz,7),(o0,8),(rq,9)]
abbrev Rb:=[(jn,9),(lf,6),(pf,6),(ft,6),(yz,7),(o0,8)]
abbrev Pr:=[(ed,10),(ae2,11),(o4,9),(57797512565,9),(dv,9),(66537652285,10),(kb,10),(ia,6),(gg,6),(o9,6)]
abbrev Ps:=[(dn,11),(kl,11),(ot,11),(vb,11),(cg,12),(yr,12),(fj,12),(fb,13),(nj,8),(lu,8),(L4,8),(kg,8),(im,8),(ym,8),(lq,8),(31632654336,8),(kp,8),(ah8,8),(rc,8),(ep,9),(dc,9),(kx,9),(fw,9),(zp,9),(kr,9),(ee,9),(ds,9),(mw,9),(cv,9),(xo,9),(pn,9),(zm,9),(gk,9),(dj,10),(ed,10),(ez,10),(33294251999,12),(ew,10),(cs,12),(xp,7),(iw,7)]
lemma a8:((((((((((O (U 0x19829c25d21b2da1d949e5a25635215e04df20b2094805845055c35424c13d138f) oo gr ag ah)&&(O (U 0x2066d571669275761465385b89c8188dd79a7d98438848008c57827c138c) lk oo ag ag))&&(O (U 0x7484478ca5c914639981c51b0987d04cf04c1630a005f7a24a101e157094053016015112003) oj lk al ag))&&(ar.all (fun a=>al.contains a)))&&((((O (U 0x19829c21d25b2da1d949e5a25235615e04df30640a38b3c94483473004043853c3442341) 9853248 fs bi ar)&&(O (U 0x19829c21d25b2da1d982330640a38b3c94483473004043853c34423413124164573d5394353391) ib fs bi ar))&&(O (U 0x48b5485875ca5094c631d3da41945c39b3583513104e35205df4a256159e5975544934960050c2101004) mj dq ak ag))&&(O (U 0x1951d32942172d22562db1d925a29d21819c78f7cd88e8118cc85020918818b2868e18e08a389e003102105100) ng od ag ak)))&&((((O (U 0x2898958567928d78147d371b10340f) 56922213696 ng ag ag)&&(O (U 0x1c32c52042412801822612e31a21df21e2a064f7516906cd70c60e1d52d729625319221461c69820a206) dt ad3 ag aq))&&(O (U cz) rj dt ag ag))&&(O (U 0x45d39a35941c3db3185e35204df5a256149e) ak2 lk ag ag)))&&((((O (U 0x34705f04d44b16315130a02261c79018449678600c3c90e10cf3880a008e) ec js N N)&&(O (U 0x38b44840734a3c930645d39a35941c3db31839140d82389f517593085101) lr ec N N))&&(bi.all (fun a=>ag.contains a)))&&(O (U 0x6dc69d65a49e5625235a14e05df3063ca38b4093484470c40850424d74d435134e) ee mz bk bi)))&&(((((((e4 ee 10 14 bk)&&(O (U 0x74b60864768a6c97068dd79a7d981c85b8988d180e7cd89084f78c7a07a21570140530960d5112102004) ex eo ah ag))&&(O (U 0x51c81d09939b21889711341529215f4612de3431c024c) eb ex ao ah))&&(O (U 0x8d588981b7c378f58b51d4c549170864260e10700d190) eb eb ah ao))&&((((O (U jg) eg ex ah ah)&&(O (U jy) kz lk ah ag))&&(O (U 0x6c970a60668b748647517085823391) ms oo ah ag))&&(O (U 0x75875c8de8e25c648a58b5495084c75805c44855435024c144c450) yh me ah ah)))&&((((O (U lz) mg fs ar ar)&&(ar.all (fun a=>ah.contains a)))&&(O (U 0x7d81dc05d4db65a3591a20234a17e031f10b5891c84075c30424414d43d334e) pl gr aj ah))&&(O (U 0x55f84724d0d36c13d949e48648c0126000e254a8506d63c425c6e10c954f5e35cb5d115774552050850e094682) ak4 pl ai aj)))&&((((O (U 0x6e13db5d32c714175f4598cd59228610071e41888c5d62ca1444628dc7505d42c814276045a8ce46345d) rr ak4 ai ai)&&(O (U 0x5152096a181b08338f76365f72261e) af9 rr ao ai))&&(ax.all (fun a=>ao.contains a)))&&(ax.all (fun a=>ah.contains a)))))&&(((((((O (U 0x4c74df58b2a371d41110589748a1a261c310004796549561508520) ex eb ax ax)&&(O (U jg) eg ex ax ax))&&(ah.all (fun a=>a==cb||ax.contains a)))&&([cb,cj].all (fun r=>(cb::[cj]).contains r)))&&((((ah.all (fun a=>a==cj||ar.contains a))&&([cj].all (fun r=>(cj::[]).contains r)))&&(O (U 0x38b3084473ca40934651d49a5d955c59b4d84914ce50d59054f5cc8237a079f8620850020010c4) ab6 fo ak ah))&&(O (U 0x1021036066477086896ca74b40e40f7927d38948158568d76da71b8608a1) kn ab6 an ak)))&&((((O (U 0x2453c48416c05421e336265e4e029170c58e2552d72961d37522d419d19a20b) nr kn aj an)&&(O (U cz) io dq ag ag))&&(O (U 0x1cb28735d39a41945c3db31841140d7e389f4d7593045101) rf dt ag ag))&&(O (U cz) iq dy ag ag)))&&((((O (U 0x28b71d4118a3597105) fy dt ag ag)&&(O (U 0x8437c17808848028c5) ac0 je ai ai))&&(O (U 0x58e51054c48f5d14cd7146966d26157576537026846c06037456418a085e288246) fq ak6 ak au))&&(O (U 0x1951d32142d729225629b1d921a2dd25819c00f04d08e15110c0d012105f0a01630de022) je fq ag ak))))&&(((((((O (U 0x2c92ca2067556d669271761465371b75c1431440808e18e281e44f45038c) mh je ag ag)&&(O (U 0x6c90ca5488476cb3c661b01c49a7993dd3180035828810054004a15a252051f56339e3954d449735234e311) xl mh ai ag))&&(O (U 0x8498437c77c159288628011e71840c10a8848088028cb8c5) fe je ai ai))&&(ay.all (fun a=>ai.contains a)))&&((((O (U 0x81889c79d7db8da8598de82320620b1c90800850433924163173554543d344c391) es gi az ay)&&(az.all (fun a=>ag.contains a)))&&(ag.all (fun a=>a==bL||az.contains a)))&&([bL].all (fun r=>(bL::[]).contains r))))&&((((O (U 0x6cb54824784a3c90c671d59a85989c41b11811148e0cd79030f00c8a35e079f12115e597553495092105001) jc em ai ag)&&(O (U 0x4d51c906165b7c334f4d71cb7e365d0453514d41c806065a7c234e12201e) iz jc aj ai))&&(O (U 0x2c72df29918d2412138cb89d79184581784a26211c0100c409624685e0d80cc6c06928490cf39580809a08e) 3185 ir N N))&&(O (U 0x800810c21432062072482c950c48d54e5cf5904d15525135d45d581879985a8db89c7dd85e81f8e08e1) sx tf bo ar)))&&((((O (U 0x1c01812822c320424534630740844938a3cb34c40e44f6526137147556966d77de8a08e1) jb oh aF ar)&&(O (U 0x85b7d981a8dd79889c8497c78088cb78688a) ph fq ak ak))&&(O (U 0x5894c34a151b5cf10701f09914d8868188cc21c2d074e) fe xl ak ai))&&(O (U 0x6e13db65f35959228610071e41888c42241c6a039a76345d) 27924103168 ak4 ai ai))))=true:=by decide +kernel
lemma b7:((((((((((aF.all (fun a=>ak.contains a))&&(aF.all (fun a=>ai.contains a)))&&(O (U 0x7814823031846053068475483c93ca6cb88d58e40f7117927d37d48958566578d98da71b81f) ev ev bk aF))&&(O (U 0x1150530940171520d60db05909a15d01811c40f31110904708800b1460ca0e105f0a016301e122103005) jf mj aq ak))&&((((O (U 0x4035858817002824615e35a25df75e2e055154d6cc24e4d76521d465d19a1cb) we jf ap aq)&&(O (U 0x5834058817002825613e35a255f6de26048f3117106cd60c18e4d56d76521d461d2da1c918b) 5058579 jf ap aq))&&(O (U 0x5905a218848e00232079461a24654c0c03de8526d824b3d10c58635576dd54f5614cd4df) 6553625 86037 ap ap))&&(O (U 0x4d51c90437e165b34f) gv xl aj ai)))&&((((O (U 0x40729f89970d58111370b42329d8911055973ca26285c6d05440d630631e3184803883a039a502) 102425 gv ap aj)&&(O (U 0x5f0c700d11314109911e54648c5925c05185e23ca59044439c16114944f5d58c381b14b5d121d0a008850e) ab5 gv aq aj))&&(O (U 0x5838854017002825615635a23df6de26048f6d171030d60c18e4d54977166136521d465b61d2da1c91cb187) 4980755 ab5 ap aq))&&(O (U 0x68b6086c774a64970681d79a8598dc7db8988918ce84d7907cf80c5174945534960850020c1004) ey dt ah ag)))&&((((O (U 0x11889d41b59a2990de4228633e156025f00610a0cb3094880071404043c54435c24415d255739539344c34f) ab5 ey ap ah)&&(O (U 0x11889d41b29a59909e2a28233a122051f00610a08b3090084871404435c14524163973d53143d338c39134f) uk ey ap ah))&&(O (U 0x40a5905a230848e0021a079461a48678c44b5d15e33c954f5613474cd4df) 4526097 uk ap ap))&&(O (U 0x74745f1598cd2c15d314b15d60a32201c7901844960060186c93e10db6883a009a) ga pu aw ap)))&&(((((((O (U mu) em ga ao aw)&&(O (U 0x8558898e17db78380f8d758b4dd4855117d47084e065a60264e89328759f29918170d89640a304792306318) mm em ah ao))&&(O (U 0x6c36457047416006826e176372265f61e6a03514d765d1cb) fx jf ah aq))&&(O (U 0x68b6086c774a64970681d79a8598dc7db89851148e54d5d04cf58c8a38a085f7a24975940850020c1004) gj dq ah ag))&&((((O (U jg) ix gj ah ah)&&(O (U 0x7156536947576126d640f2898a1103) fq fq ah ak))&&(O (U 0x7156536947576126d628f1cd20e2d118c2508a1103) gm fq ah ak))&&(O (U 0x6c36457047416006826e176372265f61e6a03516d56577167536126941cb) wh ad3 ah aq)))&&((((O (U jg) fp ey ah ah)&&(O (U 0xdb11c09a05915d018) mw ds aq ah))&&(bp.all (fun a=>aq.contains a)))&&(O (U 0x8987dc79d81b8da85941e3623233a14603df3c638a34b3094084471000440450830423924563d741535431344c45039134f34e) es gi ax ay)))&&((((O (U 0x5094835e14db58f49308700115f01910d5d28067808de15888c38a88446245c8022e02da763) sx gn az ax)&&(O (U 0x5cb54850748a5894c645d3da39931c41b3585d158e54d4d048f50c86085f7a27a11570d4093016115052) ja eo ak ag))&&(O (U 0x59271884f7cd80e8d188c7908497c78088cb78688a89e100) pg ja ak ak))&&(O (U 0x7046c31cb4d77e364535105d682600) fx jf N N))))&&(((((((O (U vm) rb fx N N)&&(O (U 0x46345745d35f3533593de8522465586cc0c042189528959b70f1035a071428841a88e102) ke uv N N))&&(O (U 0x1d62222c425019c3553a144331b1cb4d75234c535149d2077d381f50138d7990a001a79201e) jb ke N N))&&(O (U 0x401421031444c64875c858950a54b48c4cd54e50f5d05916526137547156966d77de8e08a18e2) pw jb N N))&&((((O (U 0x44c7581405c654958a48b5084c749e5615a25e35204df5d2) 835129344 vx N N)&&(O (U 0x58b28870740a1098864dd71a35c05b7d851140e08f80c5e35a04df5221615de5571140530960d5152102003) 32220241920 vu aj ah))&&(O (U 0x3c93c33db51338720181f09968d30630031840a40441c68838244b44545d) 15036112896 s8 N N))&&(O (U 0x4d849c5dd55b59a51951e4e25e35614a059f58650a5cb5494c84874805845c55435024c14d24d64d434c35034e) 19634061312 gr ak ah)))&&((((bd.all (fun a=>ak.contains a))&&(bd.all (fun a=>aj.contains a)))&&(O (U 0x1cb05d09a15911c0db0183517e34d7) 64440483900 zk bg bd))&&(O (U 0x49318700179f61930d5d22c61408de75844c) sk 64440483900 bd bg)))&&((((O (U 0x84978a8868cb8087c749685b89c7988dd81a7d93c33044004453823417a2) ph je an ag)&&(O (U 0x8cb88884780a7c97868dd81a7d989c85b7985d158e54d5104cf48c8a085f1020c1) fe dy an ag))&&(O (U 0x1c82471898dd7da85989c79b8185d14ce54d59048f50c86079f5544930420c1003) yy vu an ah))&&(O (U 0x2432c52041c11802828223902552d72961d319221425b2dd21c1d919829a) kc uq N N))))&&(((((((O (U 0x1cb1c828724a4dd5da59955c51b4987d18ce88d85080f78c5a34e055f5225e149e5175545535560450421010c4) zq og ag ag)&&(O (U 0x2c70db11c09a15905d0188438848028c17c57808df5d344d) af6 zq ag ag))&&(O (U 0x84b3c85476ca0c68dd45a5d98dc85b1587d134e4cd5d054f04c8a35e059f11e4d4092105042) lh vq ai ag))&&(O (U 0x3db3c345d44539a38259328789f41970110d11c404318300) kc lh ai ai))&&((((O (U 0x811421443063874483c934a40b44d40e5135d45d669975a75c81f8e08e2) rk jb N N)&&(O (U 0x3c93c33db51338720181f09968d51268638081e21808c51608a68482239c2105d44482c28e015a74e44b44545d) rz s8 N N))&&(bl.all (fun a=>ai.contains a)))&&(bl.all (fun a=>an.contains a))))&&((((an.all (fun a=>a==ca||bl.contains a))&&([ca].all (fun r=>(ca::[]).contains r)))&&(O (U 0x38b34844740a3c930669d65a35134e8237e05174d4085042) ev gw an an))&&(O (U 0x3ca5488476cb0c645c5da8d91583044827813624e0396) ev ev aj an)))&&((((O (U 0x7156136546977526d675961a40f30d30e31128918718818b8a179f7a07a3103001002005) mj fx N N)&&(O (U xx) jt ec N N))&&(O (U 0x50a39682220469009c4c93557e11c364f05b5cb45744575138769381f50108d21908809468268e48631230060c) dq jf N N))&&(O (U 0xdb3c359728b8a311d40571109a38259328789f41970110d018300) jr dq N N))))=true:=by decide +kernel
lemma b8:((((((((((O (U 0x18818785b89c79a8198dd7d80020017e079f49449330e30d) ia jr N N)&&(O (U 0x75c6dd49e5e25635a15204df2ca24b4805445855c35024c14503d1) gg ia N N))&&(O (U vl) ik gg N N))&&(O (U iu) 13962052416 uv N N))&&((((O (U 0x7556896c366161b70f45338770135f31940d2d220668039e21828c15608a20472269c2105d45c87424602da14e8d744b745) ra s7 N N)&&(O (U 0x6d50e13c375716344561418802049a30278e71328711f59940188d49618a32261c78401001e300) ut ra N N))&&(O (U 0x18978a60648b0083076158566d26170d43d38dc75815a4597838848c08458824013217e245e3e342035f34e) kk ut N N))&&(O (U ro) vp kk N N)))&&((((O (U 0x7156136547576926d669961a40f30d30e2891871888a179f7a0103001002) od vp N N)&&(O (U 0x85879c89d8db81a7d98de86254648a58b5c95084c75c05444855835024c15925d65573cc3d03d1) ml ia N N))&&(O (U 0x4801816024833047855462476c84893ca84b50c6cd68e60f69081159261371471569689769971b7dd89e85f8608a1) sk pv aj ah))&&(O (U 0x3153c940336139b44f19344728145f2192cd30658031e5185cc40a42209c1505d42c814246045a8ce8cb45d) ab4 je au ai)))&&((((O (U tw) ts ec N N)&&(O (U 0x7227046e16c376374565f6416a068261e600) 954433536 ke N N))&&(O (U 0x84b6c83c724a0c954681d3996dc09b5187d13d004f4cc8621615de1570940530d61150d2003) uy pv aj au))&&(O (U 0x51369924f20d1ce2d118c29081f081) ix fx N N)))&&(((((((O (U 0x4d551365b6991cf20d24e2d118c2902092077e181f043081) jv fx N N)&&(O (U 0x71528958312189b40f7532c75c115f8d944d69220650009e81838c8967048d42c87425e015a44e) vt ab7 N N))&&(O (U 0x68b80738a5090868d945c5db1588d180e7cd7d04cf04c89f5a111e5930d2101) ff vt N N))&&(O (U 0x3c359728b8a371d40511138259328789f71910140d404300) tp ff N N))&&((((O (U 0x2ca2c61cb5d65d24d73db45c41835d39a3193c33444403053824013e132235e4233a045f) en jo N N)&&(O (U 0x2d528922129b1831cf58b52359d4854d15947086a029a60264e40765f41930188a78478661e) mi en N N))&&(O (U 0x44b40a51381f38769908120d3c9306) tj mi N N))&&(O (U 0x78e49060c00f61118d8148166920957972138428446c06c524189a81c81885b89d2997e022229e2611a31df1881cb) 11814088715 uq N N)))&&((((O (U 0x2151892831a12db1cf51348758121f5d950d39230640039e45850c09640a42215c0908143888da8d744b463) ab2 11814088715 N N)&&(O (U 0x1cb24724a35d39a3d945c41b3183d140d7e385f8624d75535560450c10c4) 58240 dt ag ag))&&(O (U 0x7d51c90434e165b34f7928968148d7) xe je aj ai))&&(O (U 0x35f64764141e70688c59228011810a7043e16c96c346374b7453a0688682) ir xe aj aj)))&&((((O (U 0x64774b68a82221c39008451620681e69838c08051268982121b38f083515) dy ir aj aj)&&(O (U 0x4cd81e20650c39208069859082120938f51508369b82320b51139708569d) rf gv aj aj))&&(N.all (fun a=>a==bL||aj.contains a)))&&([4032,cf,bL].all (fun r=>(bL::[4032,cf]).contains r)))))&&(((((((N.all (fun a=>a==cf||ah.contains a))&&([4032,cf].all (fun r=>(cf::[4032]).contains r)))&&(N.all (fun a=>a==4032||ag.contains a)))&&([4032].all (fun r=>(4032::[]).contains r)))&&((((O (U 0x7e34d71cb05d3516450180db09a11c) nz ds N N)&&(O (U 0x457e33514d765d1cb) mw nz N N))&&(O (U po) we jf N N))&&(O (U 0x15d11c05951582120909b68338f018) ug fx N N)))&&((((aj.all (fun a=>a==ce||bd.contains a))&&([63,4032,cm,ce,cd].all (fun r=>(ce::[63,4032,cm,cd]).contains r)))&&(aj.all (fun a=>a==4032||az.contains a)))&&([63,4032,cm,cd].all (fun r=>(4032::[63,cm,cd]).contains r))))&&((((aj.all (fun a=>a==63||bp.contains a))&&([63,cm,cd].all (fun r=>(63::[cm,cd]).contains r)))&&(aj.all (fun a=>a==cm||bk.contains a)))&&([cm,cd].all (fun r=>(cm::[cd]).contains r)))))&&(((((((aj.all (fun a=>a==cd||bo.contains a))&&([cd].all (fun r=>(cd::[]).contains r)))&&(O (U 0x6416007046c3745682) si dm aj aj))&&(O (U vm) tq ja ak ak))&&((((O (U 0x29c2dd1da21925b1984d47e02842c52021c12431802902d11ce20d24f18c) ik gj ag ah)&&(O (U 0x19f28d2d324121988c8d28408184563c439c8e12c944f5d55c351b15709d094) 11811160768 xe ag aj))&&(O (U 0x1982dc21d25b29a1d98e282320a20b1440855d6517450391) zr ey ag ah))&&(ay.all (fun a=>ag.contains a))))&&((((O (U 0x1951c32a121b2cf61320764171f69974d60059e5185cc51620a6846a209c1506a08ce745763) os ej ay ay)&&(O (U 0x4900a0c808714b10665b61c65a0830427e17a27e04d54964d434f31034e) iz os bp ay))&&(e4 iz 9 14 bp))&&(O (U 0x7186dd29e1a22632e12201df10600a0cb1490880471000c559255740c3d1) 12848241 gi bf ay)))&&((((O (U 0xb10808714a0490c631d41a39945c35b3d80d114e10d01008f04c0a30e001f06216111e1170540d3096015152) ag0 dq aq ag)&&(O (U 0x11801c15d0db09a05929e1a22e32612201df59240c) s3 gr aq ah))&&(bh.all (fun a=>aq.contains a)))&&(O (U 0x6dd69b86382130640a3cb3894483470c508355751539138f) kg lq bf bh))))=true:=by decide +kernel
lemma b2:((((((((((O (U 0x6e17636a065f72261e) 954204160 rr ai ai)&&(O (U 0x6e17636a065f49618a62279c004310) 698613760 rr ai ai))&&(O (U rm) 687868480 sr aN aN))&&(O (U ka) jr dq ag ag))&&((((O (U 0xc96ca8460cb5483c71557568d20d70d445301b61c79885d8da3191037848808858424018e281e39f40f31038c391) ml jr ai ag)&&(aN.all (fun a=>ai.contains a)))&&(aN.all (fun a=>ah.contains a)))&&(O (U 0x4585dc8dd15b8da2d93de5628630e116025f30648a3cb00944830738050408344141255751541334c39138f) 52626395185 ye bf aN)))&&((((O (U 0x4552c91615db8c374f75745d3940a039a35305f35941612241c31201e318) 199728 fe al ai)&&(O (U 0x8d52c91435e175b44f5d32c71418df75944d7928d62ca1445e275c4505d42c81428e075a44e8d7) ic je al ai))&&(O (U 0x5e34df49e5615205a2) xi ic al al))&&(O (U ty) 51552190512 oo aq ag)))&&((((bf.all (fun a=>al.contains a))&&(bf.all (fun a=>aq.contains a)))&&(O (U 0x3634d704b65d7d11c541e59210671888c2803e10c93a0088) 20406154451 lg az bf))&&(e4 20406154451 10 14 az)))&&(((((((O (U 0x10328940f7927d38148958568d77987d981a85b89c8dd8a1) sv ab6 an ak)&&(O (U rp) ln kn an an))&&(O (U jj) s2 eo ag ag))&&(O (U 0x1982dc25d21b29a1d901e1620e30a112005f24a20b0c40855d65575154503d138f) ov gr ag ah))&&((((O (U 0x1c82c718b85b89c7da8d979d8180421410058e079f4d45d349734e44d311) s3 ov ag ag)&&(O (U 0x8438848027c18c5780) St ov ag ag))&&(O (U vo) 21810382080 lk ag ag))&&(O (U 0x28b24771d6d94113cd8a385f5975531050c1) fp dt ag ag)))&&((((O (U 0x1c918818b05b11c01a0d909d1581420057e17a07a34d549449734f30e311) 1235 fp ag ag)&&(O (U 0x2476d93cd85f5530c1) ip fa ag ag))&&(O (U jj) sn ip ag ag))&&(O (U 0x1982dc21d25b29a1d901e1620a30e112005f20a20b0840855d6517450391) 1625 ey ag ah)))&&((((O (U 0xdb11c09a05915d018) 1820 fp ag ag)&&(O (U 0x84978a8868cb8087c749661c3c3304400445382341) ll zn an ag))&&(O (U xw) sp ll an an))&&(O (U 0x440817e281f24f2d11d020d18c28e4d651325b2dd21c2991981da) s6 sp an an))))&&(((((((O (U 0x18a79602230449061c18901532148378f61b20b8170a338551169d18731349f78100d6190943a0) nq jf N N)&&(O (U ty) lf jt N N))&&(O (U 0x7047106c36cf20b51782368509139d20751381f38168d09960060c) ft lf N N))&&(O (U 0x51c5dd59a4d949b5588227a108400339030f20a189) ex ft N N))&&((((O (U 0xc90db49700b7a319d6053115941088a029a70240e04705949660a7a201c184310006018) 79059 dq N N)&&(O (U mv) iy 79059 N N))&&(O (U 0x40b44838734a3c930671d71a71935140e8a38a089f597594593105102101) ii ec N N))&&(O (U tu) lq kp N N)))&&((((O (U jz) wk lq N N)&&(O (U xw) rc wk N N))&&(O (U 0x1c06416423434c47c52466c73483c954a84b3cc60d6ce49079155271371489769981d85e81f) nj rc N N))&&(O (U 0x1951c92831e121b2cf01304710129f09914d00658059e5185cc88481c8d008880274e14b8c5) gv je ag ai)))&&((((O (U 0x1ca1c83db35c41a39945d3185434c45825015c54803e13a236041f46331e5164d4) ac6 ov ag ag)&&(O (U 0x18b7a361d311005497) wm js N N))&&(O (U mv) yn ai3 N N))&&(O (U jy) tr ec N N))))&&(((((((O (U 0x6c771f74d68161324b2a36dd25120519784a85080479654654c5003c9383388) gh ej bu ay)&&(O (U 0x7156d375461769265665b71961a61d28f24d2ce19120c1d08898478c878b8067ca103101142005) mm gh bj bu))&&(bj.all (fun a=>ag.contains a)))&&(ag.all (fun a=>a==ci||bj.contains a)))&&(((([bL,ci].all (fun r=>(ci::[bL]).contains r))&&(O (U 0x44b3084073ca3893465dd49a59955c51b4d88d178e88d85080f7cc8a089f7a27a14d45535564950021010c4003) ew cr au ag))&&(O (U 0x80e79088c84f8d17cd49600461c18a) ew ew an au))&&(O (U 0x1c905b11c09a0d915d0187e14d534f) 1430 fp ag ag)))&&((((O (U 0x28745d39a41935c3db31815108e10d0500cf00c1630a011f0620e101e1570940531160d5012101) uk dy ag ag)&&(O (U 0x15d09a05911c0db0181630a005f1220e101e1570940531160d5012) 24966 dy ag ag))&&(O (U 0x58a50921582108338f69b48b1977a300531161d20751381f08138d6991884947a000230e61a486) ag0 jf N N))&&(O (U vl) ej ga aw aw)))&&((((O (U ku) 95703 ej ap aw)&&(bj.all (fun a=>ap.contains a)))&&(O (U 0x3803c14023433044458068478887c978a8cb50c54d58e4cf4905d15538987d979a85b81c8dd85f) fd dx an ag))&&(O (U 0x65a4d47e00422902d11ce20d24f18c) ed ew an an))))=true:=by decide +kernel
lemma c1:((((((((((O (U 0x2892067156d66927576146531030808a181e40f38c) eb jt N N)&&(O (U 0x25519748b7a361d00531121449318779f61900130d296192) eg eb N N))&&(O (U cz) io dq N N))&&(O (U 0xc06c12425438443c524668750980a38b3cc74d5cf8d05526137966d87dc85e) ky ra N N))&&((((O (U cz) md ky N N)&&(O (U 0x4d54894c35a151b5cf7d378758189f8198cd79278029e2182cc88409c15081480274e8d78c5) jm ab7 N N))&&(O (U 0x78788d8d384181928c2d22402184563c439c8e12c944f5d55c351b15709d094) nl jm N N))&&(O (U 0x4e37d764b1dd35104555f8536c72593cd0c149e6065616c95206885a270a) ox nl N N)))&&((((O (U 0x61531319479701669b39921a81d19809c20f20d24e85118c0d02077cb04a82181f162083081) mr ox N N)&&(O (U 0x71558928342111b88f61348718131f01978d69250620039e09880c11670a7545c82c246015a8ce) vs s7 N N))&&(O (U 0x2152532941972d21d639b3d941a31d45835c40f38d28920782181f8a07a3083081102005) ky od ag ak))&&(O (U cz) md ky ag ag)))&&((((O (U ma) iy mj ak ak)&&([4032,ce,cf].all (fun r=>(cf::[4032,ce]).contains r)))&&(N.all (fun a=>a==ce||ak.contains a)))&&([4032,ce].all (fun r=>(ce::[4032]).contains r))))&&(((((((O (U 0x18824a5dd49a4d955c59b5188d178e7cd85088f80c0020c4) dv dp N N)&&(O (U 0x7e34d71cb35d6510453183db39a41c) ee dv N N))&&(O (U 0x50b68738a0898064dd35c05b7d859110f88c5e35204df5a21615de5570940531160d5152003) lp gn N N))&&(O (U 0x65a4d47e004234e1c8) pg ft N N))&&((((bo.all (fun a=>an.contains a))&&(bo.all (fun a=>aj.contains a)))&&(O (U 0x59728b8a371d105411) sj lh ai ai))&&(O (U 0x84b2486c73ca5490c67dd6da35c4db0588913ce58f10c8605e115e5540920c2) sq og ai ag)))&&(((([bL,ca].all (fun r=>(ca::[bL]).contains r))&&(an.all (fun a=>a==bL||bo.contains a)))&&(e4 er 12 14 bo))&&(O (U tu) zx pi ah ag)))&&((((O (U 0x65a7e030640a44b3c93483873004044453c33823414d434e) nr zx ah ah)&&(O (U 0x88b7c88478ca78980659d4da5595dc49b5188d184e78d89080f7cc8a37a079f7a11170540d3156015092105002001003) dq vc be bh))&&(O (U 0x1cb18818a1897dd79a8d981c89b8588d184e7cd79080f88c7e38a08627a14d7494496495045002004003) xd lk ag ag))&&(O (U 0x1cb1c828735d45a41939c3db31841134e7e37e089f4d74d4593045042101) lv ec N N))))&&(((((((O (U 0x28b28871d71a41140e8a38a0597594105102) pk ec N N)&&(O (U 0x6c968a70864774b606084822516390) rg s4 ah ag))&&(O (U 0x64b7c834a4c904661d79a05931c49b01879180e7cd81050f08c02302005f7a25e115e097154053016015112105003) 38168166400 lk aj ag))&&(O (U jh) dt dt ah ag))&&((((O (U 0x4df64764149e6066005626ca3d08562440dc0c96c35e374b745520688682) ja lv N N)&&(O (U 0x8157d38548d779289669b38f8497c78088cb78688a821083) kt ja N N))&&(O (U jh) it ec N N))&&(O (U 0x7d805c4dd35b65a1d90224a33217e019f00610a58b4090481074801445c54434c25813124565573d535441335138f) ln rg aj ah)))&&((((O (U 0x8e22ca4505d614475c8e12c944f5d514375b) fc ln aj aj)&&(O (U 0x65a7e030640a44b3c93483873004044453c33823413124164573d5354393) 3271569408 gr ah ah))&&(be.all (fun a=>ah.contains a)))&&(be.all (fun a=>aj.contains a))))&&((((O (U lz) kx dc be be)&&(O (U tv) jv gj ah ah))&&(O (U 0x74b70864768a6c96065d158e4cd51054f48c5e35204df5a256149e594102) 306709632 dy ah ag))&&(O (U tv) fy ey ah ah))))&&(((((((O (U lz) ol ec N N)&&(O (U 0x68b60870764a6c974651d49a5994dc55b5d85d150e58d4d054f48c5234a04df5a25615de497494593085002101) 664535040 me ah ag))&&(O (U 0x38b3084473ca34940651d49a5d955c4db59831140e40d30f4a35a051f4e25e155e5975544930850020010c4003) 3461120 vt N N))&&(O (U 0x68e61070c64f6d174d4964d54d76827046007436456c161c7a27e17e318a1c91cb) 374865920 3461120 N N))&&((((O (U 0x61c61d61b4964974957a27a37a100400500331031130f18a18b189) 119275520 374865920 N N)&&(O (U 0x68b80808738a50980661d79a01931c49b8188118ce14d8105cf78c0237e005f1624e109e0971541130560550120051020c1) 22900987221 yf aw ah))&&(O (U 0x71811c89d29b41a59989e1622e14605df10600a14b1093084870c43c254159255635440c3d0) pj fo ap ah))&&(O (U 0x64b34804a4c97c671d41a05911c59b89841109050f80c1230a005f1625e111e1570940530164951120050c4) jd cr aj ag)))&&((((O (U xv) jd jd ao aj)&&(O (U 0x28958a70810788b40659b55c59a0d985d3d81034c44c27c53405615225a04df5a339e5155d645240f45044e) 443025024 wg N N))&&(O (U 0x14b08804700a0c910615d09a05911c0db01815108e04d0100cf10c1630a005f1220e101e496004) xn fk aq ag))&&(O (U 0x1c06413426434c47c520668738834950a80b38c60d68f4907915127137158976d985d81e85f) fa xn aj aq)))&&((((O (U xv) tk fa ao aj)&&(O (U 0x81821c09d51b3991a20234a131f10b5894075c34413d3) kn rg ao ah))&&(O (U 0x82351768b21d39108581f51320769938d08160682151568921b38f08370a) ad1 ic ao al))&&(O (U 0x21881c09d51b39929e1235a141f00b4893075c34413d3) ai0 gr ao ah))))=true:=by decide +kernel
lemma c2:((((((((((O (U 0x38b68780a50908635d7dc4db05841180e7cd89058f10c8a35e115e5970d2105) fy dy ao ag)&&(O (U 0x21881c09d39b51929e12342159f00b3094874435c13124164573d53943d334f) iq ey ao ah))&&(O (U tb) dy dt ao ag))&&(O (U 0x20b24824709d0da15911c05b0183913ce3cd0e306009f12216101e5175545530450420c1) iw fk ag ag))&&((((O (U 0x19825c21d2db29a1d901e0e20a316112005f2ca2091440835565175153d039138f) 3185 ey ag ah)&&(O (U 0x2891150d601215709405371b8a140f) uh je ag ag))&&(O (U 0x18818718b55b59c49a5194dd5d80020010055615a25e049f5234de4d45d349730e30d311) yj mh ag ag))&&(O (U 0x2c92ca5d55d675b75c1431448e18e244f450) xi je ag ag)))&&((((O (U 0x19825c21d29b2da1d949e5625235a15e04df4805845c55435024c15565173d0391) xq ey ag ah)&&(O (U 0x5d150e4cd59054f48c5e35204df5a256149e) yi og ag ag))&&(az.all (fun a=>aj.contains a)))&&(O (U 0x14b08804700a0c910661c3107a2496) gl gl aq ag)))&&((((O (U 0x2802411c22031842c520724840c3cd3ce5925535547186d96da89e85f860) af4 gl ag aq)&&(O (U 0x1956130143177961db05a35d7dc20f04d08e09100c8100c80cb84a0e105f1600a301e0a2102) nm af4 ai ag))&&(O (U ku) dx nm ao ai))&&(O (U 0x3550494c31e17db64f31300748119f79960d41210658029e89870c39608a50422281c6900948088026a039a45714b44546345d) dx nm aj ai)))&&(((((((O (U 0x38b50880768a08950631d49a79961c01b5185ce8cd31014f5cc16356085f0220e109e1574d40d30960550520010c4) cr ez aw ah)&&(O (U 0x58b70840788910651d39981b0984d17cf04c5e35204df5a25e115e5570d20c5) mm em ap ag))&&(O (U jj) ia jr ag ag))&&(O (U 0x2c92ca8d58567928978147d389b8dc79885d81a7d914314444f450) ic je ag ag))&&((((O (U 0x2c92c715b11c09a0d905d0180431418e18df5d55d344f44d) 3380 fp ag ag)&&(O (U 0x1cb05d09a15911c0db0183511630a005f1220e101e0570941531160d5012) 149796 dy ag ag))&&(O (U vn) ib fs ag ag))&&(O (U 0x19f28d2532012d988c8528008d83d638445c5035db82320b39151708509d682) uw pl ag aj)))&&((((O (U 0x5094e15db48358f68b6636057111e018228e49318705f61900110d12230401e) my em ag ao)&&(O (U 0x40b10870788958631d01a61959c79b49814e30d8cf5cc5e306049f5a24a14de0d4495001003) 220533 my ap ag))&&([cb,ci].all (fun r=>(ci::[cb]).contains r)))&&(ag.all (fun a=>a==cb||bi.contains a))))&&(((([cb].all (fun r=>(cb::[]).contains r))&&(O (U 0x1cb3487c764a0494c67dd45a8d97dc15b5d835180d81008f50c4e352079f5e202149e0570940131560d50d20050c4) cr dj aj ag))&&(O (U 0x38b80768a08950645d39a8d945c15b5d835180e7cd8d004f4cc4e352079f5e202149e0570940131560d50d20050c4) cr dj ao ag))&&(O (U 0x6c970a60674b6886478438847808c58027c1) fv je ah ag))))&&(((((((O (U 0x44b3083c738a4093465dd49a55951c59b4d88d178e84d81088f7cc86085f8627a14d45934964950020c1004003) cr ed ak ah)&&(O (U 0x61c65a4964d432246336039f3e141e4044453823413c330031034e18a1c8) wl ex ah ah))&&(O (U 0x65a49e5a25e35614e051f30640a44b3c93483874805845c55435024c13124164573d539435334e) 51130368 gr ah ah))&&(O (U 0x3806812035048053c66c754a84b60d4907917138977dd) ah8 rc N N))&&((((O (U 0x60c6cf65075168e70d4805434c45c550258148654958a5cb5084c749e5614e25e352059f) wl wm N N)&&(O (U vm) tq ja N N))&&(O (U 0x4ca1d63627c465005c5092153a180368f09b48b19732378561101d65f3416a038261e300) rd ke N N))&&(O (U 0x44b34840738a3c930645d41a39935c3db3187e089f4d4593042101) yo rd N N)))&&((((O (U cz) 352408896 rd N N)&&([4032,ce,cf,ck,bL,cb,ci].all (fun r=>(4032::[ce,cf,ck,bL,cb,ci]).contains r)))&&([ce,cf,ck,bL,cb,ci].all (fun r=>(cf::[ce,ck,bL,cb,ci]).contains r)))&&([ce,ck,bL,cb,ci].all (fun r=>(ce::[ck,bL,cb,ci]).contains r))))&&((((N.all (fun a=>a==cb||ao.contains a))&&([ck,bL,cb,ci].all (fun r=>(cb::[ck,bL,ci]).contains r)))&&([ck,bL,ci].all (fun r=>(bL::[ck,ci]).contains r)))&&(N.all (fun a=>a==ci||ap.contains a)))))&&((((((([ck,ci].all (fun r=>(ci::[ck]).contains r))&&(N.all (fun a=>a==ck||aw.contains a)))&&([ck].all (fun r=>(ck::[]).contains r)))&&(O (U 0x74b44874714a5c98c671d41a15911c59b89841140d09050f80c1630a011f0624e111e0570941530164951120050c4) dj cr N N))&&((((O (U po) jd dj N N)&&(O (U 0xdb4d71cb7e305d64535109a11c018) ad4 es N N))&&(O (U po) ac2 ad4 N N))&&(O (U yb) ak3 ac2 N N)))&&((((O (U 0x40a8843c824e8420e05546da30678024b3d10c58635576dd3c98433477c1) gi ak3 N N)&&(O (U 0x44b45d3473593063183c93db38839a40a41c) ss gi N N))&&(O (U 0x75c8e22ca4805c45855435024c1450) o9 ia N N))&&(O (U cz) nc ec N N)))&&((((O (U 0x2152e119b1c328f69718b76361d6457116a049a4c258e49318761f79960188d72231c304018) gy lp N N)&&(O (U 0x4d51c966105b7c334f4d71cb0637dd6453516a009a72211c61e018) iw fk N N))&&(O (U 0x55385f2476d90c13cd) td iw N N))&&(O (U 0x84a5466cb0c83c77966170143138dc15a4593c37c43004450423417e041f34e) dr td N N))))=true:=by decide +kernel
lemma c4:((((((((((O (U cz) o7 dr N N)&&(O (U pp) xm 79059 N N))&&(O (U 0x74b7086876ca64960645d41a3993dc35b31834e3cd3d016312009f0e206101e1570d41130560950120420c10c4) jc wf ah ag))&&(O (U 0x4d87dc65d1db05a35959e7e32a112041f5461cb0c83c75c04043453c33424414d74d431334e) ej jc aj ah))&&((((O (U 0x5d32c71418df75944d5d42c81428e075a44e) ga ej al aj)&&(O (U 0x24725f2d920d2811936cb6e369170561784a2626dc81024479654655e50c5403c922169b38f80351580808e) ga iz ag aj))&&([4032,cj].all (fun r=>(4032::[cj]).contains r)))&&(N.all (fun a=>a==cj||al.contains a))))&&((((O (U ya) fd cv N N)&&(O (U 0x78a0103041a249661c80808e8cb1518490cf7c704d) pe fd N N))&&(O (U 0x4167221c93556610434cf7db1cb4d77e304535165d35365f18831462000248e79a) dx pe N N))&&(O (U 0x18c24f2902d11ce20d65a0427e04d4) eo wm N N)))&&(((([ck,bL,cb,ci].all (fun r=>(bL::[ck,cb,ci]).contains r))&&([ck,cb,ci].all (fun r=>(cb::[ck,ci]).contains r)))&&(O (U 0x18824a5dd49a4d955c59b51830e3d07a08620020c4) ah1 fo ak ah))&&(O (U 0x1c91ca7d58567928d781489365b65c8837c47808c580284134f350) fc ah1 an ak)))&&(((((((O (U lz) kz lk ag ag)&&(O (U 0x3db41c31845d39a3593c34043004453823413e142231e4633a035f) 8788032 oo ag ag))&&(O (U 0x1411431442c72c92ca60c74d68e64f6d07115d35d55d671975b8df8e18e2) mg ui ag ag))&&(O (U 0x68b6086476ca70974651d49a4d955c59b5d881178e7cd85088f8cc7a37a05560850020c4) dv dp ah ag))&&((((O (U 0x31841c45d3db39a3593004044453c3382341) kh dv au ah)&&(O (U 0x35165d0451cb7e34d7) ee kh au au))&&(O (U 0x65a7e01c80424d434e) vh gj ah ah))&&(O (U 0x49e5a25e35615204df4805845c55435024c1) aj2 rg ah ah)))&&((((O (U rm) px ey ah ah)&&(O (U 0x64b74868770a6c960635d45a39941c3db3187d18ce80d89084f78c7e37e04d74d4045042) aa2 py ah ag))&&(O (U tb) dq dq ao ag))&&([bL,cb,ca].all (fun r=>(cb::[bL,ca]).contains r))))&&((((ah.all (fun a=>a==bL||be.contains a))&&([bL,ca].all (fun r=>(bL::[ca]).contains r)))&&(ah.all (fun a=>a==ca||aN.contains a)))&&(O (U 0x48b5485c750a4c958661d6da6196dc61b3113ce30d3d030f5a34e049f5625e151e5175934950050c20010c4003) nt ff ak ag))))&&(((((((O (U 0x6156d369475765271665b61978f84d80e8d17cc8907c97878088cb84688a003001) ri nt ah ak)&&(O (U 0x19829c21d25b2da1d9823085517391) dv dv ag ah))&&(O (U 0x1cb4d73db41c31835d39a4593c34043004453823417e3351) ee dv ag ag))&&(O (U 0x82351738b21d69108581f51368739920d0813063183c93db40a41c) ek gg N N))&&((((O (U iu) gj gg N N)&&(O (U 0x6153131947970163d925a85d0dc1ce7d105080b08a162) nt ox N N))&&(O (U 0x62375768b65d6d170531f6d33873593cd40161280631884c8803d550958369439a28271641c) rh nl N N))&&(O (U 0x44b34838740a3c930645d39a35941c3db31834e7e04d4042) vg s9 N N)))&&((((O (U 0x3cb5486c784a0c635d4da7dc0585ce8d014c5a011e1574940531160d5012002) lm fk ai ag)&&(O (U 0x5d62ca1448e275c4505d42c81428e075a44e) dr lm ai ai))&&([cf,ca].all (fun r=>(cf::[ca]).contains r)))&&(N.all (fun a=>a==ca||ai.contains a))))&&((((O (U jh) kr ep N N)&&(O (U 0x3c940a34838744b30665a3c34043823414453007e04d434e) pn kr N N))&&(O (U 0x8558d78147d3896792) sd ra N N))&&(O (U cz) ak5 vt N N))))&&(((((((O (U 0x4555c91438e175b2cf31348700179f61918d39250608081e69820c2d644a1448e275c5d0) 153920 ak4 al ai)&&(O (U 0x8df2c744d7535c115981e20638c6925000988e22ca4501567445dc82120938f09568351b) dt gv al aj))&&(O (U 0x1c06423437c44c560830978a48b6ce8505517927d371485589689781c81d8e2) fc pi aw ag))&&([4032,cd,ck,cb,cj].all (fun r=>(ck::[4032,cd,cb,cj]).contains r)))&&(((([4032,cd,cb,cj].all (fun r=>(cj::[4032,cd,cb]).contains r))&&([4032,cd,cb].all (fun r=>(cb::[4032,cd]).contains r)))&&(N.all (fun a=>a==cd||an.contains a)))&&([4032,cd].all (fun r=>(cd::[4032]).contains r))))&&((((O (U lz) kx dc N N)&&(O (U 0x45d3593183db39a41c) kh dv N N))&&(O (U 0x24a3d00c45628566dc52049e24b3d10c58635576dd5614df) sh lr N N))&&(O (U 0x2ca2c775c7593c34443824013453003e13623a045f42331e3d541639435345731245044d) th wg N N)))&&((((O (U 0x64b74868770a6c960635d45a39941c3db3187e37e04d74d4045042) ns dr N N)&&(O (U jh) aa1 dr N N))&&(O (U 0x2ca2060d515609211701405385b8dc81889d79a7d945038c) yw ut N N))&&(O (U 0x2ca2c73db45c39a41935d3183c33443824414053008e28df3d541639435345731245044d) gc o0 N N))))=true:=by decide +kernel
lemma c5:((((((((((O (U 0x84b5483c724a6c90c681d51a39955c51b0987d14ce3d04cf04c8a35a04df52256111e5175561521051020c4) gc il ai ag)&&(O (U 0x81f51320769938d081) rx kk N N))&&(O (U 0x811421431446066877486496ca70b60c74d70e68f6506d15135d45d55d67196da75b75c81f8e08e18e2) yl jb N N))&&(O (U 0x6c96c33db51368720181f39908d60660031851638a68482209c21008838239a74b74545d) ns lm ai ai))&&(((([4032,cm,ce,cf,cd,cb,ca].all (fun r=>(cb::[4032,cm,ce,cf,cd,ca]).contains r))&&([4032,cm,ce,cf,cd,ca].all (fun r=>(ca::[4032,cm,ce,cf,cd]).contains r)))&&([4032,cm,ce,cf,cd].all (fun r=>(4032::[cm,ce,cf,cd]).contains r)))&&([cm,ce,cf,cd].all (fun r=>(cf::[cm,ce,cd]).contains r))))&&((((N.all (fun a=>a==cm||au.contains a))&&([cm,ce,cd].all (fun r=>(cm::[ce,cd]).contains r)))&&([ce,cd].all (fun r=>(cd::[ce]).contains r)))&&([ce].all (fun r=>(ce::[]).contains r))))&&((((O (U xz) kg lq N N)&&(O (U 0x35134e65d65a0450421cb1c87e37e04d74d4) L4 kg N N))&&(O (U ro) 318844928 pl aj aj))&&(O (U 0x14b08804700a0c910661c8d180e7cd79084f88c1570940531160d5012004) 55616679987 ze aj aj)))&&(((((((O (U 0x50b54858748a4c95c639d3da41931c35b45881184e88d7907cf8cc7e38a07a10970d4113016055152045102003) cv dx ak ag)&&(bg.all (fun a=>ak.contains a)))&&(O (U 0x1952831e12db20f01328710111f15908d58059e5d850c8848dc8105d42c88c216075a74e45d) gy tf bc ar))&&(bs.all (fun a=>ag.contains a)))&&((((O (U 0x7e389784b7dd8117851df29324785920d18129e59254689850c5807156c968f88372011488829a08e582416) gy tf bt ar)&&(al.all (fun a=>a==cd||bt.contains a)))&&([4032,cm,ce,cd].all (fun r=>(cd::[4032,cm,ce]).contains r)))&&(al.all (fun a=>a==4032||bs.contains a))))&&(((([4032,cm,ce].all (fun r=>(4032::[cm,ce]).contains r))&&(al.all (fun a=>a==cm||bc.contains a)))&&([cm,ce].all (fun r=>(cm::[ce]).contains r)))&&(al.all (fun a=>a==ce||bg.contains a))))&&((((O (U 0x71841e3224633e13a035f10600a14b0c9088047592) gx cv al al)&&(O (U 0x2431c51842c12802023e136332245f41e3a04d749625b2dd29c1d919821a1cb18a) nm gx aj al))&&(O (U 0x491ca4c664b7c834711535635271789441301b41c35835d79a3190440400458423c17e27de7e339f310351) 855641331 vq aj ag))&&(O (U 0x8df2c744d5d31417598de2c644c5d2140758) rq uy al aj))))&&(((((((O (U 0x7e34d71cb35d05164505904d31800c3db0cf39a08e41c110) 32723437440 rq aj al)&&(O (U 0x948a30818778b60609b51c39a31981d3985443c20018453c05e246079f45e41449341234e) pc o0 N N))&&(O (U 0x2ce29018c24f2111cd5d414221a29c19825b2dd1d98e02c8) ry pc N N))&&(O (U 0x68a0902043a251681c74814e2c24605d48da44674c8c02de5d215864b0511c53634d77dd6c90cf6c36e1) il ry N N))&&((((O (U 0x1df04704d29e10688c59240071812240a2610c90cf2e314b15122008808e) 46903590955 il N N)&&(O (U 0x45746341642235335f3d53e13943a031231e) mf iw N N))&&(O (U 0x4735f14b46300a32261c7901844960c93e10883a0) pd mf N N))&&(O (U 0x8a37d778b89d81184511f05300785908d0c141e09230681838c3c05a10d508911b50f2a038841a722) kd pd N N)))&&((((O (U 0x16e176372261f65e6a030d6d5757716653612694619187) kv kd N N)&&(O (U tx) nh oc N N))&&(O (U 0x81f68720d51308139960660c70a7106c96cf82338b69151708521d) aa0 nh N N))&&(O (U 0x38940a3063cb44834751551769b69d08308546142231e3a33e035f) wj os (B 3835) ay)))&&((((e4 wj 9 14 (B 3835))&&(O (U 0x58b5485c748a5094c671d6da71961c89184e8cd79080f7cc4a352059f4e25615de1170d41530160950521050c2101004) gh my ak ag))&&(O (U 0x1ca18818718b85b7dc79a81989d8d85434c44825015855c08228e079f7a35165d449349735030e30d311) L0 jr ag ag))&&(O (U 0x2898958567928d78147d371b8438847808c58027c18a140f) pm je ag ag))))&&(((((((O (U 0x1952532142d71d22961db19921a2dd25829c78f84d80e8d17cc8907e179f003001) jm nt ag ak)&&(O (U 0x5cb4c848758a5495068dd7da79989c85b8185d148e50d59054f4cc7a079f042001) sy kq ak ag))&&(O (U 0x2152e129b1c318f81789d7c579159a4c248e11900d610) ft eb ak ao))&&(O (U 0x48b5085875ca4c954631d39a41945c35b3d855150e5cd49058f4cc5a352055f4e24a15de005101004003) 5591040 dt ak ag))&&((((O (U ma) mr nt ak ak)&&(O (U 0x5cb54858748a4c95065dd4da49951c59b5588d184e88d7907cf80c5e35a051f5624a14de1570d41130160550920c2101004003) fd dx ak ag))&&(O (U jz) ez dj N N))&&(O (U ji) ed ez N N)))&&((((O (U 0x5cb5484c748a5895065dd59a4d951c49b5583ce31030f8607a27a11570d4053016115092) ow eo ak ag)&&(O (U 0x5cb54858748a4c95065dd4da49951c59b5585d158e50d55048f4cc86089f7a27a11570d4113016055092) ue fa ak ag))&&(O (U lc) ym rc N N))&&(O (U ma) ai1 fq ak ak)))&&((((O (U 0x5133db39935a45d31841c24f20d1ce2d118c29020781f081) sh ja ak ak)&&(O (U 0x59c5dd51a4d949b5587a100330f189) fv fv ak ah))&&(O (U 0x54958a50648b5c84c76d571669261775465308008581e82338c391) ms oo ak ag))&&(O (U 0x24f1cd20e2d118c290) gm fq ak ak))))=true:=by decide +kernel
lemma c6:((((((((((e4 dk 11 14 (B 3831))&&((B 3831).all (fun a=>ak.contains a)))&&(O (U 0x5150892033a181b68f04735f35959210628041e89870c72241c6a039a14b46345d) 6123543 ej bh ay))&&(e4 6123543 9 14 bh))&&((((e4 mz 10 14 bi)&&(e4 er 12 14 (B 3807)))&&((B 3807).all (fun a=>an.contains a)))&&(O (U 0x71875c69b89e8e282110614a00b0890c80475805c44855035424c151540c45038f) 889195893 ye ax aN)))&&((((O (U 0x68e71060c6cf75164d) xj ak6 ah au)&&(O (U 0x8d875c15d5db2da4598e20234a11a031f2ca08b5093871445834015d63d3450) 39728449856 gr al ah))&&(O (U 0x22381768b51d3910851df1d364769e21250681838c0802612556c95206946882a229670a) oj 39728449856 ao al))&&(e4 yv 11 14 ax)))&&((((O (U 0x1150090a115b04f29718b22319d0051d189478879a7ce71360779f19900118d48a49c490306) vf jc aq ai)&&(O (U 0x5dc15a8d92db4581148932954120601e135e20338018f) wj vf ao aq))&&(O (U 0x51821c81d09b39949e1a24a302152031f5c62ca48b1495084475401445453c159241340c450) ez ed ao ah))&&(O (U 0x7a349730b61d19100581f51338769920d0813c940a) mb fa ao aj)))&&(((((((O (U 0x3c38455446c13c02423a182352269f25e22040f51159070d54c28e5152172167532922d471b69d69c6981da2c9206) so kd N N)&&(O (U 0xc90ca5466cb8483c71150d60d271789441301b11c0d80dd79a3190838448807858023817a182345f38f39038c391) ip td N N))&&(O (U 0x978a60848730b09b81c51939d0437c45024c13454804e14e252055f3e349e4d641734f350) 7633633735 ip N N))&&(e4 gh 9 14 bu))&&((((e4 dk 11 14 aF)&&(O (U 0x35f04741e10688c5922807183e10c946314b3a0088) pu ej bv ay))&&(e4 pu 9 14 bv))&&(e4 ej 9 14 ay)))&&((((e4 er 12 14 bl)&&(O (U 0x6c775f60d70169324b2636dd19128521784a2626dc7902448163c63de3c03920c90950880a0) aa5 ir ah aj))&&(O (U 0x15875c8dd2db5da45901e1620231a14a031f0c62ca0cb5483c71005824015925d639340c450) zh af6 ai ag))&&(O (U 0x8955892a141b70310f79748b1a331d60501181480839a38229388759f11940170d19678a4a201c304610192786018300) 5592384 zh ap ai)))&&((((O (U 0x6ca3d02440e285655c5483ce6c22600d485a60660061e61284b3d15456e32570dd0c98435616d564764165f653) 27263078400 5592384 ai ap)&&(O (U 0x25f8470cd5533c16d929e88610c5924007182e315122008e) gh iz ai aj))&&(O (U 0x59271840c28689e100) 443023360 ox N N))&&(e4 ew 10 14 aN))))&&(((((((O (U 0xc93e104735f59210628041e71888c0883a014b463) 28998217755 nm ai ai)&&(O (U 0x6c93db3c34d764b7e335d1c50515947088a041a28210e59340789f11970128d606318300) ux lh ai ai))&&(O (U 0x3db45d39a59328789f41910170d318) uo gc ai ai))&&(O (U 0x24724a45d39a3d935c41b31840d3d085f8625535560c10c4) xf dt ag ag))&&((((O (U 0x24724a6d96dc3cd3d085f8625535560c10c4) px dt ag ag)&&(O (U cz) ae4 en ag ag))&&(ai.all (fun a=>a==4032||ay.contains a)))&&([4032,cf].all (fun r=>(4032::[cf]).contains r))))&&((((ai.all (fun a=>a==cf||aN.contains a))&&([cf].all (fun r=>(cf::[]).contains r)))&&(O (U 0x89c8dd79a7d985b8184164573143533d53924044453823413c330030e188) ii ex an ah))&&(O (U 0x81889c8dd85b79a7d920608051238c) ey ey an ah)))&&((((O (U 0x8437858848c17c08027e379f31130d49749361d61918b187) 26843648000 ad3 an aq)&&(O (U rp) lm uz an an))&&(O (U 0x71875c69b41e4623233a13e035f10614a00b0890c80474403044053c33823414124563173d539435344c45038f) mb lm au an))&&(O (U 0x8437858c48018807c23e132346239f41e36038d49749651361d61c69918b18a207) kv uz au an))))&&(((((((O (U 0x3551d47d705265641b29a89d11838f1cd20e81108c29020984b0c682115e083) 369188864 fq aj ak)&&(O (U 0x35831c41d45b39a3d91de1a22a32e122025f4c648a58b5c95085470400440450433d2356317415394453) 1597830 ad0 au ah))&&(O (U 0x1c30453447c14c06422e17e34625de76028f35158c70e1954d761421b65d1cb) 108186 233016 aj aq))&&(O (U 0x5915d11c0180db09a) 74898 ir aj aj))&&((((bk.all (fun a=>au.contains a))&&(bk.all (fun a=>aj.contains a)))&&(O (U 0x3c940a44630b3483873d541631245739435375865a1400423e142245e32336039f) js eo au ag))&&(O (U 0x50e59048c54f5d14cd) iw mf ak au)))&&((((O (U 0x64b7086c768a6097464dd59a55951c49b5d835140e3cd30f7e38a085f7a10571140d3096015152) ra vw bd ar)&&(O (U yb) oz wf ak ag))&&(O (U 0x35f04741e10688c5922807183a108980f51520369b46314b) gk ep N N))&&(O (U 0x44b3883c730a3494066d961c15108e0cd01004f10c1630a00df02206111e553496) tm s9 N N)))&&((((O (U 0x3c940a30644b3483874d40db11c01815d05a0997e0) 124830 ah7 bp ax)&&(O (U nv) jw dr N N))&&(O (U 0x14e5d044c8cf2d174d1145d28952977131408032056817587db1dd2202a22de2e11a31df2c9) mb jw N N))&&(O (U 0x1c965b0437e14d534f) af8 jo N N))))=true:=by decide +kernel
lemma c9:((((((((((O (U nx) oi en N N)&&(O (U 0x28b28724a71d7196dc11108e14d0d004f00c0e30a011f06216101e0570940d3156115012) ah9 th N N))&&(O (U 0x38b68780a08950645d39a4598dc15b5d83517d004f4cc7e312159e0570941531160d50d2003) ad5 th N N))&&([cm].all (fun r=>(cm::[]).contains r)))&&((((O (U 0xc22483ce5546da860) ob gk N N)&&(O (U 0x38b4483c734a40930645d39a4193dc35b3183915235e055f4e25a149e5935560850c10c4) ue dr N N))&&(O (U 0x54c0d02516ce84d51809c21d8195c02431442c52028c14c68498ca1cb8087c759e7e25d64d7) 494260224 s9 N N))&&(O (U 0x78a01018432249661c80808e8023067808cb1518c58490cf8437c704d7c1) zm oq N N)))&&((((O (U ji) jn zm N N)&&(O (U 0x1c94d57e104334f65b) yg jn N N))&&(O (U 0x594cd15d5d111c59001848c0db54f09a50e) 4719762 ir aj aj))&&(aj.all (fun a=>a==cf||be.contains a))))&&(((([63,4032,cm,ce,cf].all (fun r=>(cf::[63,4032,cm,ce]).contains r))&&([63,4032,cm,ce].all (fun r=>(4032::[63,cm,ce]).contains r)))&&([63,cm,ce].all (fun r=>(63::[cm,ce]).contains r)))&&([cm,ce].all (fun r=>(ce::[cm]).contains r))))&&(((((((O (U 0x21819c29d25b2da1d92de2221a32612a01df2862ca20b08008408551251651738c390391) 218104640 sr ay aN)&&(O (U 0x75875c65a15e0221230e106009f10614a00b0c90880470425d25d64d444c45034e) dr ip bl ay))&&(O (U oa) oc nh bu bl))&&(O (U 0x48958a5c650b5484c75d551261b75869d0031400857a18de82330f44c391) vr eo ak ag))&&((((O (U 0x4d94c124b86355d3d16c50d724a8620dc3d05446d620681e51838c68009209a502) yk oh aF ar)&&(O (U 0x50b68838780a68908655d6da3d985c0d84d13ce7d004c5e35604df5e252115e5971121050c2) py zg aF ar))&&(bv.all (fun a=>aq.contains a)))&&(O (U ka) jo en ag ag)))&&((((O (U 0x7a349730b61d19100585f5533c76d924d0c182151538969b20f08338840a) kv fa ai aj)&&(O (U 0x4d77e31cb05d64535111c0db09a018) xp mi N N))&&(O (U po) 6923930 xp N N))&&(O (U 0x3c96ca5483c70cb84641b59a41911d8983835845025415058003614224e03df5633de4555d439345230f44e) fq fp ai ag)))&&((((O (U 0x6e17636a065f72261e) gm fe ai ai)&&([63,4032,cm,ce,cf,bL].all (fun r=>(cf::[63,4032,cm,ce,bL]).contains r)))&&([63,4032,cm,ce,bL].all (fun r=>(4032::[63,cm,ce,bL]).contains r)))&&(ai.all (fun a=>a==63||bv.contains a)))))&&((((((([63,cm,ce,bL].all (fun r=>(63::[cm,ce,bL]).contains r))&&(ai.all (fun a=>a==ce||aF.contains a)))&&([cm,ce,bL].all (fun r=>(ce::[cm,bL]).contains r)))&&(ai.all (fun a=>a==cm||bu.contains a)))&&(((([cm,bL].all (fun r=>(cm::[bL]).contains r))&&(O (U 0x58010128288370440550628780968a38b4cc70d68e7cf6507115937956166178db75c89f8e2) 920346624 vw bc ar))&&(O (U mu) em ga al al))&&(O (U 0x10e09014c00f0d104d7146967526156d76532822042c01832451c16d875b8a08de8e1288) rk oh aF ar)))&&((((O (U 0x81821c51d39b0991a24a332101f58b4091074c5343455) rl rl bc aF)&&(O (U 0x6ca6507046a261675c0c804e74276001415a5464cc60061e5d83cb3516450634d735d1cf6c36e11db7cd641) il af5 bc ar))&&(O (U 0x14a2d04448e25d675c0c824e3c28605546da3c60cc24085e5526d844b15104704d) xf 86037 al ap))&&(bc.all (fun a=>al.contains a))))&&((((O (U 0x76375765f65369e81220651838c08052169520981b38f083722716) mh ic al al)&&(O (U rn) te eo N N))&&(O (U 0x49851c5dd55b59a4d982200608a14b0c9108047390) im im bg ar))&&(O (U 0x7588de5c658a48b5495084c714044c) im wk N N))))&&(((((((al.all (fun a=>a==63||bf.contains a))&&([63,4032,cm,ce,cf,bL,ca].all (fun r=>(63::[4032,cm,ce,cf,bL,ca]).contains r)))&&(al.all (fun a=>a==cf||ar.contains a)))&&([4032,cm,ce,cf,bL,ca].all (fun r=>(cf::[4032,cm,ce,bL,ca]).contains r)))&&(((([4032,cm,ce,bL,ca].all (fun r=>(4032::[cm,ce,bL,ca]).contains r))&&([cm,ce,bL,ca].all (fun r=>(ce::[cm,bL,ca]).contains r)))&&([cm,bL,ca].all (fun r=>(cm::[bL,ca]).contains r)))&&(O (U 0x81f38750d2130816998de4465cc2d214075840a59082150920f39508369b5cb5d1) my iz ao aj)))&&((((O (U nx) ah2 ag9 ao ag)&&(O (U 0x5c749f55950d5818cb7a385d81188549788a0220dc09078625820c8092213db38f08351539a) oz pu aq ap))&&(O (U 0x15715d15189f11328759970d40181e09220651868c38082139520909b50f68369439a08e41611c) oz iz ap aj))&&([63,4032,cf,bL,cb,ca,ci,cj].all (fun r=>(ci::[63,4032,cf,bL,cb,ca,cj]).contains r))))&&((((N.all (fun a=>a==63||aq.contains a))&&([63,4032,cf,bL,cb,ca,cj].all (fun r=>(63::[4032,cf,bL,cb,ca,cj]).contains r)))&&([4032,cf,bL,cb,ca,cj].all (fun r=>(cf::[4032,bL,cb,ca,cj]).contains r)))&&([4032,bL,cb,ca,cj].all (fun r=>(4032::[bL,cb,ca,cj]).contains r)))))=true:=by decide +kernel
lemma d2:(((((((((([bL,cb,ca,cj].all (fun r=>(cb::[bL,ca,cj]).contains r))&&([bL,ca,cj].all (fun r=>(cj::[bL,ca]).contains r)))&&(O (U 0x6956d361465775271681b85979a7dd8d889c8cf78d7ce81184c89020920718818b7e18df8e07a3083081002005) zp fw N N))&&(O (U 0x8df2c744d5d3141759) o4 zp N N))&&((((O (U 0x69d82330640a38b3c9448347085517) sl o4 N N)&&(O (U 0x8e01010c0cf15104d49661c2201a229e2612e31df) ab3 sl N N))&&(O (U 0x3c93db51738b82321d08569168839a34735940a41c306318) gx pe N N))&&(O (U xz) xo ab3 N N)))&&((((O (U jj) ur jo N N)&&(O (U oa) 237177 ur N N))&&(O (U 0x6e17636a049318761f79900130d722) kd kv ai ai))&&(O (U ya) va gz N N)))&&((((O (U tc) lw jo N N)&&(O (U 0xc900a10608b1480474965170db11c01815d09a0590040857a2823310391) yp td N N))&&(O (U 0x29c21d2da1d925b1985178230852902d120e1cd24f18c20b) lj lw N N))&&(O (U xx) wd pd N N)))&&(((((((O (U 0x68e71060c6cf75164d) nf pc N N)&&([ca,cj].all (fun r=>(cj::[ca]).contains r)))&&(O (U vn) li gf N N))&&(O (U 0x20b51782308539169d20751381f08138d699) pf lf N N))&&((((O (U iu) ng kk N N)&&(O (U 0x45d81f51320739968d0813183db41c) uu kk N N))&&([ce,ca].all (fun r=>(ca::[ce]).contains r)))&&(O (U 0x3c725f8596cd0c155344b46345d40a42241c6c63de25884c0c055238922181b68f083515) 28991139867 fa ai aj)))&&((((O (U 0x2408413c25446c578730848a60b80d5106918937177987d981a85b89c7dd8df) sn xn ai aq)&&(O (U 0x85f2473cd5530c16d9) ip fa ai aj))&&(O (U 0x1cb18824a7dd79a8d985c89b8184d148e5cd55058f50c5e35204df5a256149e0450020c4) dp ee bg bk))&&(O (U 0x48e59050c54f5d14cd00279a89c81885b8dd7d9188) mz dp bc bg)))&&((((e4 mz 10 14 bc)&&(e4 dp 10 14 bg))&&(e4 lg 10 14 bf))&&(O (U 0x46314b35f04741e59210671888c2803e10c93a0088) lg lg bs bf))))&&(((((((e4 lg 10 14 bs)&&(O (U jz) dj ez bt ar))&&(e4 dj 10 14 bt))&&(e4 ez 10 14 ar))&&((((O (U 0x68b38750a08980671d51a41959c11b89859150e58d5d014f8cc8a389f4a2021593055105101) ll zi aw an)&&(O (U 0x48b30878718a60900655d3da85961c0d851180d31008c5e35205df4a256115e4d7156052004) ek dq aw ag))&&(O (U 0x28b70840758a88910671d39951c81b09811108e30d49078f00c5a352011f5e25a115e497094013016115052045003) ue mf aw au))&&(O (U 0x79f48718d31300161985e54624c3d20c06d858a5905cb5d150850e) ab4 gv aw aj)))&&((((O (U 0x62319748b31d01178531f49318701978d6016de2525463d80cc8406a021439a08e72229641c110) fv ic aw al)&&(O (U 0x19f78730d01348161929e88640c1125807182a21162610d52e3157220094) pm xe aw aj))&&(O (U 0x60b18848730a78900671d31a59941c89b11889178e54d3d084f0cc0e302051f7a202109e0171140130960d51520850010c4) 7604032 ac7 aw ag))&&(O (U 0x1ce29018c24f2d120d4d404265a2202a219e2612e31df1c8) oy jw N N)))&&((((O (U 0x28b28771d71911108e14d0500cf00c0630a011f1620e101e1570940531160d5012105101) tp ff ag ag)&&(O (U jp) ie ou ap ag))&&(O (U 0x46375741f71328759988d10139e69220651880c0808a159528971b40f103422716) ed cr ap aj))&&(O (U jp) sy yf ao ah))))&&(((((((O (U 0x3c33853044414003422612231a22df29e1e024f1d129020d18c2ce2552172962d31921d425b1dd19c2192982da) 31138633536 kd N N)&&(O (U 0x68a6d060472275665c80884e7826608d47da8c654c48075e5d24d864b2518c57e36571dd8495436e16d535b6414df) 30541987840 31138633536 N N))&&([ck,cb,ca,ci].all (fun r=>(cb::[ck,ca,ci]).contains r)))&&([ck,ca,ci].all (fun r=>(ci::[ck,ca]).contains r)))&&(((([ck,ca].all (fun r=>(ca::[ck]).contains r))&&(O (U 0x8cb7c880778a84988665a61c15104e08d0100cf10c1630a005f1220e101e4d4496) vb dk N N))&&(O (U lc) ae2 vb N N))&&(O (U 0x1412c744d5d37598df) 64440487740 dm al aj)))&&((((bt.all (fun a=>an.contains a))&&(O (U 0x60c6cf71075168e64d) ib fs bc ar))&&(O (U cz) 57797729600 dc N N))&&(O (U 0x2c78df75914d5c14535d15c511058420681e69808c50039220982169b50f383095) rj gv al aj)))&&(((([4032,cm,cf,cd].all (fun r=>(cm::[4032,cf,cd]).contains r))&&([4032,cf,cd].all (fun r=>(cf::[4032,cd]).contains r)))&&([4032,cd].all (fun r=>(4032::[cd]).contains r)))&&(O (U 0x45f1478cd5d32c175941e10688c5922807183e10c93a0088) 15175737 ej al aj))))=true:=by decide +kernel
lemma d0:((((((((((O (U 0x44874714a8c95c635a05c7db4d809080f50c0e255e016) vf wf al ag)&&(O (U 0x45776345d41672241c3d36df2475590c184d8553db31462018849a00278e792318) 855850227 rq al al))&&(O (U 0x75789f71328759940d10185e6d22465583cc0c08a059428871a40e102716) 62174527488 kk N N))&&(O (U 0x68b80738a0895068d945c15b5d88d180e7cd7d004f4cc5e352079f4e202149e496115001004) 903303221 yu al ah))&&((((O (U 0x2c78df75944d1415d3) gw ev al aj)&&(O (U 0x71875c69b65a59e5e24a35214e055f10614a00b0890480c75c04845854c35425015925d65154d440c45038f34e) vr pk N N))&&(O (U 0x51f38720d81308169949e3065623ca2508560c46dc82320b39151708569d520388) 31146233856 ej (B 3067) ay))&&(e4 31146233856 9 14 (B 3067))))&&((((e4 dk 11 14 (B 3063))&&((B 3063).all (fun a=>ak.contains a)))&&(O (U 0x78984a8887c78cb80649b55c59a4d95dd5188037848427c18c58805214a25604df5e359e3153d641435345739238f310) ek ml bn aF))&&(O (U 0x8958538147d77928d671b71971d40f40d41128928728b8e189f103101105) nq ek bn bn)))&&((((O (U 0x1c824724a18965a6d96dc61b15104e0cd09000f10c5e34e055f5224a159e1570d4013056115092102101004003) ug nq bq bn)&&(O (U 0x1cb1c824724a18965d65a6d96dc61b05114e0cd09000f10c4e35e055f5224a159e0d70540131561150921050020010c4) 13844532 nq bq bn))&&(O (U 0x6d50c90e175714b1637141082a059a88240e59388711f71928140d71661200601e) 851968050 eb ap ao))&&(O (U 0x6d50c96e13db75714b76345d7141085a041a28288e41328771f89910158d89610a42241c61200661e318) js eb ap ao)))&&(((((((O (U 0x40b10828770a88958645d15a41945c8db5d835104e7cf4cc7e30e089f55e4d7014593045101) 221238 ah3 ap ag)&&(O (U 0x11f04700d0d308115941e0063d238045872214a4506d668475c76168944f7558038db16308b39169720509d220094) 805503024 pl aq aj))&&(bq.all (fun a=>ap.contains a)))&&(bq.all (fun a=>aq.contains a)))&&((((e4 gk 10 14 bq)&&(e4 mm 9 14 bj))&&(e4 er 12 14 (B 3039)))&&((B 3039).all (fun a=>an.contains a))))&&((((O (U 0x4d559235b3d939a45d41831c7c98478088cb88678a043100) jv ek br bn)&&(O (U vo) 22900901184 fs br ar))&&(O (U 0x58b4c85c748a50954671d65a71961c61b41134e40d31030f12306015f0220a10de0171541130d60550920850020c10c4) lu im br ar))&&(br.all (fun a=>ah.contains a))))&&((((e4 km 10 14 br)&&(O (U 0x40b10828758a88970645d15a4195dc8db45831100e5cd49078f0230a011f5220a115e1570d40d35560950120420c4) gl dx ap ag))&&(O (U 0x68a6566e270475061c8097d56c38cf79b38b35774531d08705379f60130d0195086147a000230e49a606012) cr ez bn ar))&&(e4 cr 10 14 bn))))&&(((((((e4 dk 11 14 (B 4023))&&((B 4023).all (fun a=>ak.contains a)))&&(O (U 0x11500906109b14f8937878198cd2922182cc51c5d074e) 20406076627 ej (B 4030) ay))&&(e4 20406076627 9 14 (B 4030)))&&((((O (U 0x4964a4c87c77cb34601b61c49a79935d31810330458288178540032142256031f4233de595496493497392350311) cr ez (B 4029) ar)&&(e4 cr 10 14 (B 4029)))&&(e4 er 12 14 (B 3999)))&&((B 3999).all (fun a=>an.contains a))))&&((((O (U 0x38b3c834730a4494063dd45a35941c39b31881184e7cd7908cf88c0a30e005f02216111e5175544960c50c2004) kr gk (B 4015) bq)&&(e4 kr 10 14 (B 4015)))&&(O (U tw) 11983680 fc aw aw))&&(O (U 0x3c940a34838744b30665a0427e03d541639435345731234e) pj pi au ag)))&&(((([ci].all (fun r=>(ci::[]).contains r))&&(O (U 0x3c940a44838734b30675a7591421418e08df5d45d334e44d) 14114165 uf au ag))&&(O (U 0x1400c11424463c730834940a38b5cc54d48e4cf5905115538d885979a7db89c81d81e8e0) gx dx au ag))&&(O (U 0x31841c45d3db39a35930640a44b3c93883473004044453c3382341) ek gj au ah))))&&(((((((O (U 0x3c940a34838744b3060db11c05a09915d0183c34043823414453007e04d4) so fk au ag)&&(O (U nv) ti gb N N))&&(O (U 0x7927d38148558968d7) 42530404839 ti N N))&&(O (U 0x7d84dc35d05b1da4a23230211a050a38b0895443c5417) ag8 nd N N))&&((((O (U vn) 48318569325 pb N N)&&(e4 dk 11 14 ak))&&(O (U 0x4b1080c700a14908635d41a3d931c45b3984d158e54d4905cf50c0e302015f0a206111e) pu em aq ag))&&(O (U tx) sc mx N N)))&&((((O (U 0x64760670a6c982368b39151708521d) s5 sc N N)&&(O (U 0x3c940a34838744b30665a0427e04d4) vd s5 N N))&&(O (U 0x1cb3510457e34d765d) ve li N N))&&(O (U 0x3ce3d05545560c20c46da6dc86086224824a) 187478027 jw N N)))&&((((O (U 0x3ce3d03515545564d70c20c404525a21c19829b1dd2d92a026219e2212e31df1cb) 10918505 jw N N)&&(O (U vl) vi lj N N))&&(bh.all (fun a=>ao.contains a)))&&(aq.all (fun a=>a==cb||bh.contains a)))))=true:=by decide +kernel
lemma f6:((((((([63].all (fun r=>(63::[]).contains r))&&((O (U 0x14b04808700a0c910645d35a39931c3db4181630a005f1220e101e4d4496042004) 3461965 fk aq ag)&&(O (U 0x28745d39a41935c3db31889f1570941130560d5012) 20719940819 kq ag ag)))&&((O (U xy) lu kp N N)&&(O (U 0x21551339481709269629b69941a89d1181cf38d7d104c20784b0c681f15e081) 23997187456 vp N N)))&&((O (U xu) 24702092736 s7 N N)&&(O (U 0x3c93c351338720181f69908d30630040a40408838244b445) zt km N N)))&&(((((O (U xu) zu ee N N)&&(O (U 0x7d889c8dd85b81a7994c658a5cb5495084874805845c55435024c14d234c) zz pk N N))&&((O (U 0x81f68720d51338109960660c60082208a69051620439c82138908f51568321b82320b39151708569d68868e682) ac9 jm N N)&&(O (U 0x64764d64160660c60070a7107046c96cf6c374b75174568868e682) ri jm N N)))&&((O (U 0x1952032a11db2cf01320708111f09914d50059e5185cc80481c8d068274e745) 27924104858 lm ag ai)&&(e4 er 12 14 an)))&&((O (U 0x1e1221630e10a005f) os jc ah ah)&&(O (U 0x6c970a60674b688647) yq je ah ag))))&&(((((O (U rn) tn jr N N)&&(O (U 0x51f68720d81338109949e60660c6005626ca2508563c40dc82108968f51520339b82320b39151708569d52068868e682) ow lv N N))&&(([cb,ca].all (fun r=>(ca::[cb]).contains r))&&(O (U 0x71829e1a22e32612201df4003044453c3382341592) ie ju ah ah)))&&((O (U xy) 29451093696 ie ah ah)&&(O (U jy) mg fs ah ag)))&&((O (U 0x54958a4c850748b5c665a61d0420055615a25204df5e349e4d449734e311) ai2 jr N N)&&(O (U pp) 4981971 ac2 N N))))&&(((((O (U 0xe49078f19160d1148952977138032056817db1dd263) tk jw N N)&&(O (U 0xe31018c48f79160d1141962921958977130426041c07037c564165a1dc21821b81d1e02a225e1a11a321f24a2c6) fa jw N N))&&((O (U tc) 57797512565 dv N N)&&(O (U 0xc908a10804714b00655b51c59a4d95dd498822390) yz yw N N)))&&((O (U ji) 66537652285 kb N N)&&(O (U 0x7484478ca1495c639981c09b51815108e3cd8500cf54c85f12159e5530150c1) 31632654336 kp N N)))&&((O (U 0x457e33514d765d1cb) 33294251999 fj N N)&&(O (U 0x44b81f51338769920d0813063c940a) ew ed N N))))=true:=by decide +kernel
lemma j5:(((((((a3 gr 1140850688 ad2 255 0 0 4 Xq)&&(a3 fs ad8 sf ld 32 34 7 Xr))&&(a3 dq 100681856 ah5 iv 0 0 6 Xs))&&(a3 od 138772480 832704512 cp 32 32 7 Xt))&&((((a3 ad3 98344 131088 255 0 0 4 Wd)&&(a3 js 33620002 vz iv 0 0 5 We))&&(a3 mz 1078283264 55844147520 bR ea 0x9259628a2 10 Wf))&&(a3 eo 67109893 wp iv 0 0 6 Wg)))&&((((a3 me 67111936 ag5 32767 0 0 4 Wh)&&(a3 fo xk vv cp dd xc 8 Qv))&&(a3 eb 71306240 814743808 iv 2080 2210 7 Mh))&&(a3 fo xk vv cp dd xc 8 Ij)))&&((((a3 fo xk vv cp ea aa7 8 Ik)&&(a3 dy aj7 8448 255 0 0 4 Wi))&&(a3 ir 33621120 268443648 255 0 0 3 Wj))&&(a3 og 33623168 805445632 iv 32 33 5 Le)))=true:=by decide +kernel
lemma j6:(((((((a3 je 262665 2097216 255 0 0 4 Ww)&&(a3 ak6 278533 1052672 255 0 0 4 Wo))&&(a3 gi 9668134400 17181966400 ld gp 0x228a2 7 Wx))&&(a3 em aj6 vy cp cl 0x8228e38e38e3861 8 Hh))&&((((a3 em aj6 vy cp ct 0x228e38e38e3861 8 Hi)&&(a3 oh 3105 822083664 iv 32 33 5 Wk))&&(a3 tf 4459553 830472272 dz 32 34 8 Wl))&&(a3 dm jl ig bz 32 33 10 Wm)))&&((((a3 aa4 8589984384 6446129408 cp 32 33 7 Wn)&&(a3 zl 8594128896 23625990144 4095 32 32 5 Wp))&&(a3 ev 8594245248 23625998592 ch ei 0x238e4921 9 Wq))&&(a3 dm jl ig bz 32 32 10 Wr)))&&((((a3 86037 81925 4112 255 0 0 4 Ws)&&(a3 pu 4554763 2633744 cp dd 0x238e38e3861 8 Wt))&&(a3 ds np nn cn dd wy 9 Wu))&&(a3 dm jl ig bz 32 32 10 Wv)))=true:=by decide +kernel
lemma j7:(((((((a3 gn wu ai7 dz 32 32 8 Wy)&&(a3 dm jl ig bz 32 33 10 Wz))&&(a3 jf 4292648 10616848 iv 0 0 5 Xa))&&(a3 fv ab9 18874368 255 0 0 3 Js))&&((((a3 uv ab9 34923872256 iv 32 32 4 Jt)&&(a3 vx 68608 822218816 ld 0 0 3 Ju))&&(a3 vu 4525056 830607424 cp gp 0x228a1 6 Jv))&&(a3 s8 8589935232 6446121216 ld 0 0 3 Jw)))&&((((a3 zk 8829124608 23894433792 ch ea 0x9258a38e2 9 Jx)&&(a3 dm jl ig bz 32 32 10 Jy))&&(a3 uq 8590049324 55834705936 cp 0 0 5 Jz))&&(a3 vq 138513920 815923200 cp 32 33 7 Mm)))&&((((a3 gw ac5 zd ch cu 0x9238e08638e3 8 Qh)&&(a3 gw ac5 zd ch el 0x8a18e3 8 Qi))&&(a3 s7 9663939200 6446121280 cp gp 0x22860 6 Ka))&&(a3 pv aj1 ag1 ch cu 0x8a48e18628a3 8 Kb)))=true:=by decide +kernel
lemma j8:(((((((a3 pv aj1 ag1 ch el 0x8e18a3 8 Kc)&&(a3 es wu ai8 ld 0 0 5 Kd))&&(a3 ab7 262784 2621504 511 0 0 3 Ke))&&(a3 wg 201328140 268435728 ld 32 32 4 Kf))&&((((a3 jo 201330220 805306640 ae5 2080 2144 6 Kg)&&(a3 ds np nn cn cw pt 8 Qs))&&(a3 ds np nn cn cl 0x7e28e18628a28a2 8 Ih))&&(a3 ds np nn cn cw pt 8 Iy)))&&((((a3 ds np nn cn ct 0x228e18628a28a2 8 Iz)&&(a3 dm jl ig bz ea 0x924861861 10 Kh))&&(a3 a9 cx df bw ei 0x278e5965 14 Ki))&&(a3 ej 9668134528 19329974336 cp cu 0x9259249248a1 9 Kj)))&&((((a3 vc 1073823749 21474840592 iv 0 0 6 Kk)&&(a3 lq 1073824773 21474840912 dz gp 0x23861 8 Kl))&&(a3 wi 138674176 287309824 511 0 0 4 Km))&&(a3 sr 9797894144 17465081856 511 0 0 3 Kn)))=true:=by decide +kernel
lemma j9:(((((((a3 ye 138677760 832569408 dz ea 0x8648e38e3 8 Ko)&&(a3 lg 1078266913 51548131408 fl ea 0x965961862 10 Kp))&&(a3 pi 1140851717 zy cp ea aa7 8 Kq))&&(a3 fa 100664455 wp cp gp 0x228a0 7 Kr))&&((((a3 zn 9865004557 zy bR dd wz 9 Ks)&&(a3 kp 1145389056 21761101824 dz el 0x861861 7 Kt))&&(a3 ui 278656 1585472 ld 0 0 5 Ku))&&(a3 ai3 33621123 285225040 dz 2080 2080 6 Kv)))&&((((a3 gn wu ai7 dz 32 32 6 Kw)&&(a3 cr jx la ch co 0x8628e28e4924924921 9 Py))&&(a3 cr jx la ch co 0x7e28e28e4924924921 9 Hx))&&(a3 cr jx la ch cw 0x228e28e4924924921 9 Hy)))&&((((a3 dx wt wo bR et ak0 9 Qb)&&(a3 dx wt wo bR et ak1 9 Hz))&&(a3 dx wt wo bR di al0 9 Ia))&&(a3 dp mt kw bR cl 0x8218e49218a28a2 8 Ql)))=true:=by decide +kernel
lemma k0:(((((((a3 dp mt kw bR cl 0x8618e49218a28a2 8 Id)&&(a3 dp mt kw bR cl 0x7e18e49218a28a2 8 Iw))&&(a3 dp mt kw bR ct 0x218e49218a28a2 8 Ix))&&(a3 fk ac4 L9 cp 32 32 6 Kx))&&((((a3 er tz sw dh eh ae9 12 Pv)&&(a3 er tz sw dh fg aa9 12 Hv))&&(a3 er tz sw dh fu af3 12 Hw))&&(a3 s4 1107362944 19612577856 cp el 0x8618a2 7 Ky)))&&((((a3 dc gu ef cn ct 0x248638e4924862 9 Kz)&&(a3 me 67111936 ag5 32767 32 32 4 La))&&(a3 yf 105122944 832045376 fl ct 0x239648e49248a0 9 Lb))&&(a3 dn ly ko cq 32 32 10 Lc)))&&((((a3 dn ly ko cq 2080 2145 10 Ld)&&(a3 fk ac4 L9 cp 2080 2209 7 Lf))&&(a3 gl 38014115 ag3 bR co 0x8238e4924924924921 9 Pz))&&(a3 gl 38014115 ag3 bR cw 0x238e4924924924921 9 Qa)))=true:=by decide +kernel
lemma k3:(((((((a3 dn ly ko cq cl 0x8249659659628a0 10 Lg)&&(a3 dn ly ko cq 2080 2080 10 Lh))&&(a3 ez 71568421 ag2 ch 32 32 9 Li))&&(a3 cr jx la ch 32 32 9 Lj))&&((((a3 fs ad8 sf ld 0 0 5 Lk)&&(a3 dj uj rv ch co 0x8639239249249248a2 9 Qy))&&(a3 dj uj rv ch co 0x8239239249249248a2 9 Il))&&(a3 dj uj rv ch cw 0x239239249249248a2 9 Im)))&&((((a3 ed 9869460992 21763195200 ch dd wy 9 Ll)&&(a3 cr jx la ch ei 0x249228a0 9 Lm))&&(a3 cr jx la ch co 0x9249228e38e38e3861 9 Ln))&&(a3 wf 4539397 1053008 cp gp 0x218a2 7 Mb)))&&((((a3 cv gq fr bR cl 0x8238618a28a28a2 8 Hg)&&(a3 cv gq fr bR cl 0x7e38618a28a28a2 8 It))&&(a3 cv gq fr bR ct 0x238618a28a28a2 8 Iu))&&(a3 su 1174488192 23907545408 bR cu 0x8618a28a28a2 8 Lo)))=true:=by decide +kernel
lemma k4:(((((((a3 dn ly ko cq cl 0x924924924921860 10 Lp)&&(a3 a9 cx df bw ei 0x238e4965 14 Lq))&&(a3 cs fh dw cc 2080 2210 11 Lr))&&(a3 cs fh dw cc 2080 2146 11 Ls))&&((((a3 ff 67127296 ah6 511 0 0 4 Lt)&&(a3 dp mt kw bR di al1 9 Qf))&&(a3 dp mt kw bR co 0x8e38e4924924924862 9 Qg))&&(a3 cs fh dw cc 2080 2145 11 Lu)))&&((((a3 py 167807616 548020224 dz 0 0 5 Lv)&&(a3 eu oe ni bz el 0x863924 9 Qq))&&(a3 eu oe ni bz el 0x8a3924 9 Ii))&&(a3 eu oe ni bz el 0x8a3924 9 Ja)))&&((((a3 eu oe ni bz gp 0x23924 9 Jb)&&(a3 cs fh dw cc cu 0x9669a18e3921 11 Lw))&&(a3 cs fh dw cc 2080 2145 11 Lx))&&(a3 s9 9865314304 4314894336 cp ei 0x228a2820 6 Ly)))=true:=by decide +kernel
lemma k5:(((((((a3 ep ub sg ch cw 0x209248618628a28a2 8 Rc)&&(a3 ep ub sg ch cw 0x219248618628a28a2 8 In))&&(a3 ep ub sg ch cl 0x9248618628a28a2 8 Io))&&(a3 dc gu ef cn cl 0x8249249218628a2 8 Qr))&&((((a3 dc gu ef cn cl ta 8 Ig)&&(a3 dc gu ef cn cl 0x8649249218628a2 8 Iv))&&(a3 dc gu ef cn co 0x8e38e49249218628a2 8 Jc))&&(a3 dc gu ef cn cl ta 8 Jd)))&&((((a3 dc gu ef cn ct 0x249249218628a2 8 Je)&&(a3 tg 235195008 ah4 bz dd 0x248a38e38e0 9 Lz))&&(a3 o0 8791264812 56639881488 bR 2080 2080 7 Ma))&&(a3 il 172068480 816455680 bR ei 0x228628a0 8 Mn)))&&((((a3 gb ab8 ef cq cu 0x8248628a28a0 9 Hp)&&(a3 gb ab8 ef cq dd 0x248628a28a0 9 Hq))&&(a3 cs fh dw cc um ul 11 Pt))&&(a3 cs fh dw cc vk vj 11 Hr)))=true:=by decide +kernel
lemma k6:(((((((a3 cs fh dw cc mq wv 11 Hs)&&(a3 ze 1107364992 54509318208 cn ei 0x228a38e3 8 Mc))&&(a3 cv gq fr bR 32 32 9 Oi))&&(a3 cv gq fr bR 32 32 9 Oj))&&((((a3 cv gq fr bR 32 32 9 Ok)&&(a3 cv gq fr bR dd 0x248a38e38e1 9 Ol))&&(a3 oc 167874218 vz mo 2080 2080 7 No))&&(a3 a9 cx df bw eh ae6 14 Md)))&&((((a3 kq ad9 L7 fl ct 0x24924924924862 9 Qm)&&(a3 kq ad9 L7 fl cu 0x924924924862 9 Qn))&&(a3 ie 9869574144 21763198976 bR dd 0x238e49228a0 9 Me))&&(a3 oq ai9 ai4 bR cu 0x9249218628a2 9 Mf)))&&((((a3 dk jk ij bz ks aa6 11 Mg)&&(a3 yv 1145310245 56666095952 bz cl 0x9a69a69a68a38e3 11 Mi))&&(a3 a9 cx df bw et aj8 14 Mj))&&(a3 zo 9831546880 19612577792 dz el 0x8a48e3 8 Mk)))=true:=by decide +kernel
lemma i8:(((((((a3 ew 9836003328 19615199232 ch di ak9 10 Ml)&&(a3 fz ud rt bz cl 0x9658e48618a28a2 10 Qe))&&(a3 en wq ah5 ae5 el 0x8a28a0 7 Nk))&&(a3 fz ud rt bz ct 0x228e48618a28a2 10 Ib))&&((((a3 fz ud rt bz cu 0x8e48618a28a2 10 Ic)&&(a3 uz 9865117696 21760053248 cp gp 0x228a0 7 Mo))&&(a3 ad0 1140850693 ad2 65535 32 32 5 Mp))&&(a3 233016 101928 131088 16383 32 32 5 Mq)))&&((((a3 cg db da bx di ak8 11 Mr)&&(a3 mf 33623202 vz cp 32 32 7 Ms))&&(a3 vw 68641 ag4 cp 32 33 7 Mt))&&(a3 af7 104942758 815407376 bz ei 0x238628a2 10 Mu)))&&((((a3 cg db da bx 32 32 11 Mv)&&(a3 ah7 234997376 ai8 0x7ffffff 32 32 8 Mw))&&(a3 cg db da bx 32 34 11 Mx))&&(a3 cg db da bx 32 35 11 My)))=true:=by decide +kernel
lemma i9:(((((((a3 cg db da bx 32 34 11 Mz)&&(a3 fw aj5 ag7 cn di al3 8 Hl))&&(a3 fw aj5 ag7 cn co 0x8e38618618a28a28a2 8 Hm))&&(a3 oq ai9 ai4 bR cu 0x8648618a28a0 8 Na))&&((((a3 cg db da bx cl 0x9a69a68a28a28a2 11 Nb)&&(a3 ip 201328141 wp cp el 0x9238e3 8 Nc))&&(a3 nh 9831451307 37060870208 mo 32 32 9 Nd))&&(a3 cg db da bx 32 33 11 Nf)))&&((((a3 zg 8824864768 41339199488 dz 0 0 5 Ng)&&(a3 ah0 wq 549069056 ch gp 0x228a2 8 Nh))&&(a3 cg db da bx el 0x9628a4 11 Ni))&&(a3 cg db da bx 32 33 11 Nj)))&&((((a3 ae3 201444908 805437712 mo dd wz 9 Nl)&&(a3 cg db da bx 32 33 11 Nm))&&(a3 cg db da bx 32 33 11 Nn))&&(a3 mx aj0 ag6 de ct 0x208618a28a28a0 9 Hj)))=true:=by decide +kernel
lemma j0:(((((((a3 mx aj0 ag6 de cu 0x8618a28a28a0 9 Hk)&&(a3 cg db da bx cu 0x9269a18a28a3 11 Np))&&(a3 ae1 234999424 vy 0x3ffffffffffff 32 32 8 Nq))&&(a3 rl 205639168 816972032 bR gp 0x228a3 8 Nr))&&((((a3 af5 134319657 ag4 bR 32 32 8 Ns)&&(a3 ae0 239193728 817504512 bz cu 0x9a4925861862 10 Nt))&&(a3 cg db da bx 32 32 11 Nu))&&(a3 im 71306276 814743824 dz el 0x8a38e1 8 Nv)))&&((((a3 jn 205524524 816840976 bR 32 32 9 Nw)&&(a3 cg db da bx 32 33 11 Nx))&&(a3 cg db da bx 32 34 11 Ny))&&(a3 cg db da bx 32 34 11 Nz)))&&((((a3 cg db da bx co 0x9239659a68a28a28e3 11 Qo)&&(a3 cg db da bx cw 0x239659a68a28a28e3 11 Qp))&&(a3 ag9 wq 553791808 fl 2080 2080 8 Oa))&&(a3 cg db da bx ei 0x228a2922 11 Ob)))=true:=by decide +kernel
lemma j1:(((((((a3 cg db da bx 32 34 11 Oc)&&(a3 cg db da bx 32 34 11 Od))&&(a3 cg db da bx 32 34 11 Oe))&&(a3 cg db da bx fg ab1 11 Pw))&&((((a3 cg db da bx eh ae7 11 Px)&&(a3 gz ac1 zf cn cu 0x8618208628a4 8 Hn))&&(a3 gz ac1 zf cn ei 0x21861860 8 Ho))&&(a3 pb 9865005613 sf cn 0 0 6 Of)))&&((((a3 gf ua se bz ct 0x238a18628a28a0 9 Qz)&&(a3 gf ua se bz ct 0x248a18628a28a0 9 Ir))&&(a3 gf ua se bz cu 0x8a18628a28a0 9 Is))&&(a3 fj uc ru cc dg xh 11 Qj)))&&((((a3 fj uc ru cc fm xt 11 Ip)&&(a3 fj uc ru cc jq yd 11 Iq))&&(a3 a9 cx df bw fu af1 14 Og))&&(a3 ez 71568421 ag2 ch dd 0x24925961862 10 Oh)))=true:=by decide +kernel
lemma j2:(((((((a3 zi 1174407335 zj bR 32 32 9 Om)&&(a3 ac7 aj7 ac8 65535 32 32 5 On))&&(a3 dk jk ij bz dd 0x249659628e0 10 Oo))&&(a3 dk jk ij bz 2080 2145 10 Op))&&((((a3 ou aj4 ai6 bR di al2 9 Qw)&&(a3 ou aj4 ai6 bR co 0x8e48a3924924921862 9 Qx))&&(a3 dk jk ij bz 2080 2080 10 Oq))&&(a3 dk jk ij bz 32 32 10 Os)))&&((((a3 dk jk ij bz cw 0x239249249248618a0 10 Ot)&&(a3 du lx kf de 2080 2145 10 Ou))&&(a3 du lx kf de 32 33 10 Ov))&&(a3 fc 1174407296 zj cp 32 32 8 Ow)))&&((((a3 du lx kf de 32 33 10 Ox)&&(a3 du lx kf de 32 34 10 Oy))&&(a3 du lx kf de ct 0x24925965961862 10 Oz))&&(a3 yu 9802354176 52372176960 ch el 0x8618a0 8 Pa)))=true:=by decide +kernel
lemma j3:(((((((a3 a9 cx df bw dg xg 14 Pb)&&(a3 ml 138675712 287309888 iv 2080 2210 7 Pc))&&(a3 ah3 67127332 ah6 32767 32 32 5 Pd))&&(a3 gk 104939558 815407120 ch ea 0x9648e38a2 10 Pe))&&((((a3 km ad7 zw bR el 0x8e18a2 10 Pf)&&(a3 a9 cx df bw ea 0x964925965 14 Pg))&&(a3 a9 cx df bw ei 0x23925965 14 Ph))&&(a3 uf 4539527 1585488 bR cw 0x208e4924924924921 9 Qc)))&&((((a3 uf 4539527 1585488 bR cl 0x8e4924924924921 9 Qd)&&(a3 aa3 8824865422 ac8 0xfffffffffff 0 0 5 Pj))&&(a3 nd 8824867502 41339199744 af0 gp 0x22821 8 Pk))&&(a3 pa 9898609327 ef bx cu 0x8e18628a3820 10 Pl)))&&((((a3 a9 cx df bw co 0x8e69a78a4924924925 14 Pi)&&(a3 wc 235195055 ah4 cc dd 0x218e38e3820 10 Pm))&&(a3 fb re dw cy wx ww 12 Ht))&&(a3 fb re dw cy fm xr 12 Hu)))=true:=by decide +kernel
lemma j4:(((((((a3 fb re dw cy jq yc 12 Pu)&&(a3 a9 cx df bw ct 0x259a68628e4965 14 Pn))&&(a3 km ad7 zw bR ea 0x8618a2820 8 Po))&&(a3 kl ad6 zv bz eh ae8 10 He))&&((((a3 kl ad6 zv bz fu af2 10 Hf)&&(a3 a9 cx df bw cl 0x9a69e28e4924924 14 Pp))&&(a3 ju wr wn bR co 0x8638e39249249218a2 9 Qk))&&(a3 ju wr wn bR et aj9 9 Ie)))&&((((a3 ju wr wn bR cw 0x238e39249249218a2 9 If)&&(a3 a9 cx df bw di ak7 14 Pq))&&(a3 ot aj3 ai5 bz ks aa8 10 Qt))&&(a3 ot aj3 ai5 bz fg ab0 10 Qu)))&&((((a3 kb ac3 yx cq dd 0x208628e38e0 9 Ra)&&(a3 kb ac3 yx cq ea 0x8628e38e0 9 Rb))&&(a3 yr 9869463085 56668193104 dh cl 0x9659618628a2821 11 Pr))&&(a3 a9 cx df bw dl ny 14 Ps)))=true:=by decide +kernel
lemma q5h:a6 gr 1140850688 ad2 255 0 0 4 [] Xq ah=true:=by decide +kernel
lemma s0:Y gr ah 4:=b9 (I (I j5)) a5 q5h
lemma s1:Y oo ag 4:=V (I (I (I a8))) s0
lemma e3:Y lk ag 4:=V (G (I (I a8))) s1
lemma Z0:Y oj al 4:=V (H (I (I a8))) e3
lemma q5i:a6 fs ad8 sf ld 32 34 7 [] Xr ar=true:=by decide +kernel
lemma H5:Y fs ar 7:=b9 (G (I j5)) (E (a2 (F (I (I a8))) Z0) a5) q5i
lemma Xu:Y 9853248 bi 7:=V (I (G (I a8))) H5
lemma Xv:Y ib bi 7:=V (G (G (I a8))) H5
lemma q5j:a6 dq 100681856 ah5 iv 0 0 6 [] Xs ag=true:=by decide +kernel
lemma q2:Y dq ag 6:=b9 (H (I j5)) a5 q5j
lemma P5:Y mj ak 6:=V (H (G (I a8))) q2
lemma q5k:a6 od 138772480 832704512 cp 32 32 7 [] Xt ak=true:=by decide +kernel
lemma Xw:Y od ak 7:=b9 (F (I j5)) (E P5 a5) q5k
lemma q4U:Y ng ag 7:=V (F (G (I a8))) Xw
lemma q4V:Y 56922213696 ag 7:=V (I (H (I a8))) q4U
lemma q4w:a6 ad3 98344 131088 255 0 0 4 [] Wd aq=true:=by decide +kernel
lemma X8:Y ad3 aq 4:=b9 (I (G j5)) a5 q4w
lemma n1:Y dt ag 4:=V (G (H (I a8))) X8
lemma x6:Y rj ag 4:=V (H (H (I a8))) n1
lemma Eo:Y ak2 ag 4:=V (F (H (I a8))) e3
lemma q4x:a6 js 33620002 vz iv 0 0 5 [] We N=true:=by decide +kernel
lemma X9:a4 js 5:=f7 (G (G j5)) a5 q4x
lemma h5:a4 ec 5:=a7 (V (I (F (I a8))) (Z X9))
lemma C4:a4 lr 5:=a7 (V (G (F (I a8))) (Z h5))
set_option maxHeartbeats 0 in
lemma q4y:a6 mz 1078283264 55844147520 bR ea 0x9259628a2 10 [] Wf bi=true:=by decide +kernel
lemma Xb:Y mz bi 10:=b9 (H (G j5)) (E Xu (E Xv (E (a2 (H (F (I a8))) q4V) (E (a2 (H (F (I a8))) x6) (E (a2 (H (F (I a8))) Eo) (E (J 3837 C4) a5)))))) q4y
lemma Xc:Y ee bk 10:=V (F (F (I a8))) Xb
lemma q4W:a1 a9 bk 14 bk:=e9 e7 f0 (I (I (G a8))) Xc
lemma q4z:a6 eo 67109893 wp iv 0 0 6 [] Wg ag=true:=by decide +kernel
lemma n2:Y eo ag 6:=b9 (F (G j5)) a5 q4z
lemma O8:Y ex ah 6:=V (G (I (G a8))) n2
lemma O9:Y eb ao 6:=V (H (I (G a8))) O8
lemma Y0:Y eb ah 6:=V (F (I (G a8))) O9
lemma C5:Y eg ah 6:=V (I (G (G a8))) O8
lemma G6:Y kz ah 4:=V (G (G (G a8))) e3
lemma C6:Y ms ah 4:=V (H (G (G a8))) s1
lemma q4A:a6 me 67111936 ag5 32767 0 0 4 [] Wh ah=true:=by decide +kernel
lemma Y1:Y me ah 4:=b9 (I (H j5)) a5 q4A
lemma Ep:Y yh ah 4:=V (F (G (G a8))) Y1
lemma Uu:Y mg ar 7:=V (I (H (G a8))) H5
lemma pW:a6 fo xk vv cp dd xc 8 [] Qv ar=true:=by decide +kernel
lemma q4f:a1 fo ar 8 []:=b3 (G (H j5)) (E (a2 (G (H (G a8))) Y0) (E (a2 (G (H (G a8))) C5) (E (a2 (G (H (G a8))) G6) (E (a2 (G (H (G a8))) C6) (E (a2 (G (H (G a8))) Ep) (E (a2 (G (H (G a8))) Y1) (E Uu a5))))))) pW
lemma P2:Y pl aj 4:=V (H (H (G a8))) s0
lemma Er:Y ak4 ai 4:=V (F (H (G a8))) P2
lemma S4:Y rr ai 4:=V (I (F (G a8))) Er
lemma Tm:Y af9 ao 4:=V (G (F (G a8))) S4
lemma lK:a6 eb 71306240 814743808 iv 2080 2210 7 [] Mh ax=true:=by decide +kernel
lemma Tn:Y eb ax 7:=b9 (H (H j5)) (E (a2 (H (F (G a8))) Tm) (E (a2 (F (F (G a8))) G6) a5)) lK
lemma To:Y ex ax 7:=V (I (I (H a8))) Tn
lemma Df:Y eg ax 7:=V (G (I (H a8))) To
lemma eI:a6 fo xk vv cp dd xc 8 [cj] Ij ax=true:=by decide +kernel
lemma gY:a1 fo ax 8 [cj]:=b3 (F (H j5)) (E (a2 (F (F (G a8))) Y0) (E (a2 (F (F (G a8))) C5) (E (a2 (F (F (G a8))) G6) (E (a2 (F (F (G a8))) C6) (E (a2 (F (F (G a8))) Ep) (E (a2 (F (F (G a8))) Y1) (E Df a5))))))) eI
set_option maxHeartbeats 0 in
lemma eJ:a6 fo xk vv cp ea aa7 8 [cb,cj] Ik ah=true:=by decide +kernel
lemma gZ:a1 fo ah 8 [cb,cj]:=b3 (I (F j5)) (E Y0 (E C5 (E G6 (E C6 (E Ep (E Y1 a5)))))) eJ
lemma q4g:a1 fo ah 8 [cj]:=b6 cb (H (I (H a8))) gY (b5 (F (I (H a8))) gZ)
lemma q4h:a1 fo ah 8 []:=b6 cj (I (G (H a8))) q4f (b5 (G (G (H a8))) q4g)
lemma G7:Y fo ah 8:=e6 q4h
lemma Y2:Y ab6 ak 8:=V (H (G (H a8))) G7
lemma P0:Y kn an 8:=V (F (G (H a8))) Y2
lemma Xd:Y nr aj 8:=V (I (H (H a8))) P0
lemma Y3:Y io ag 6:=V (G (H (H a8))) q2
lemma q1:Y rf ag 4:=V (H (H (H a8))) n1
lemma q4B:a6 dy aj7 8448 255 0 0 4 [] Wi ag=true:=by decide +kernel
lemma k7:Y dy ag 4:=b9 (G (F j5)) a5 q4B
lemma q9:Y iq ag 4:=V (F (H (H a8))) k7
lemma u9:Y fy ag 4:=V (I (F (H a8))) n1
lemma q4C:a6 ir 33621120 268443648 255 0 0 3 [] Wj N=true:=by decide +kernel
lemma Xe:a4 ir 3:=f7 (H (F j5)) a5 q4C
lemma kH:a6 og 33623168 805445632 iv 32 33 5 [] Le ag=true:=by decide +kernel
lemma F2:Y og ag 5:=b9 (F (F j5)) (E (J 4093 Xe) a5) kH
lemma q4P:a6 je 262665 2097216 255 0 0 4 [] Ww ai=true:=by decide +kernel
lemma H3:Y je ai 4:=b9 (I (I j6)) a5 q4P
lemma Xn:Y ac0 ai 4:=V (G (F (H a8))) H3
lemma q4H:a6 ak6 278533 1052672 255 0 0 4 [] Wo au=true:=by decide +kernel
lemma Xg:Y ak6 au 4:=b9 (G (I j6)) a5 q4H
lemma x7:Y fq ak 4:=V (H (F (H a8))) Xg
lemma x8:Y je ag 4:=V (F (F (H a8))) x7
lemma Xh:Y mh ag 4:=V (I (I (F a8))) x8
lemma P1:Y xl ai 4:=V (G (I (F a8))) Xh
lemma P4:Y fe ai 4:=V (H (I (F a8))) H3
lemma q4Q:a6 gi 9668134400 17181966400 ld gp 0x228a2 7 [] Wx ay=true:=by decide +kernel
lemma Y9:Y gi ay 7:=b9 (H (I j6)) (E (a2 (F (I (F a8))) Xn) (E (a2 (F (I (F a8))) P1) (E (a2 (F (I (F a8))) P4) a5))) q4Q
lemma V6:Y es az 7:=V (I (G (F a8))) Y9
lemma dG:a6 em aj6 vy cp cl 0x8228e38e38e3861 8 [] Hh az=true:=by decide +kernel
lemma fN:a1 em az 8 []:=b3 (F (I j6)) (E (a2 (G (G (F a8))) Y3) (E (a2 (G (G (F a8))) q2) (E (a2 (G (G (F a8))) q1) (E (a2 (G (G (F a8))) x6) (E (a2 (G (G (F a8))) q9) (E (a2 (G (G (F a8))) k7) (E (a2 (G (G (F a8))) u9) (E (a2 (G (G (F a8))) n1) (E (a2 (G (G (F a8))) F2) (E V6 a5)))))))))) dG
lemma dH:a6 em aj6 vy cp ct 0x228e38e38e3861 8 [bL] Hi ag=true:=by decide +kernel
lemma fO:a1 em ag 8 [bL]:=b3 (I (G j6)) (E Y3 (E q2 (E q1 (E x6 (E q9 (E k7 (E u9 (E n1 (E F2 a5))))))))) dH
lemma fP:a1 em ag 8 []:=b6 bL (H (G (F a8))) fN (b5 (F (G (F a8))) fO)
lemma Y4:Y em ag 8:=e6 fP
lemma Y5:Y jc ai 8:=V (I (H (F a8))) Y4
lemma v0:Y iz aj 8:=V (G (H (F a8))) Y5
lemma Xf:a4 3185 3:=a7 (V (H (H (F a8))) (Z Xe))
lemma q4D:a6 oh 3105 822083664 iv 32 33 5 [] Wk ar=true:=by decide +kernel
lemma G8:Y oh ar 5:=b9 (G (G j6)) (E (J 2031 Xf) a5) q4D
lemma q4E:a6 tf 4459553 830472272 dz 32 34 8 [] Wl ar=true:=by decide +kernel
lemma Y6:Y tf ar 8:=b9 (H (G j6)) (E G8 a5) q4E
lemma q4X:Y sx bo 8:=V (F (H (F a8))) Y6
lemma q4F:a6 dm jl ig bz 32 33 10 [] Wm bo=true:=by decide +kernel
lemma q4Y:a1 dm bo 10 []:=b3 (F (G j6)) (E q4X a5) q4F
lemma Eq:Y jb aF 5:=V (I (F (F a8))) G8
lemma q4G:a6 aa4 8589984384 6446129408 cp 32 33 7 [] Wn aF=true:=by decide +kernel
lemma q4Z:Y aa4 aF 7:=b9 (I (H j6)) (E Eq a5) q4G
lemma q50:Y ph ak 4:=V (G (F (F a8))) x7
lemma q51:Y fe ak 4:=V (H (F (F a8))) P1
lemma q52:Y 27924103168 ai 4:=V (F (F (F a8))) Er
lemma q4I:a6 zl 8594128896 23625990144 4095 32 32 5 [] Wp ai=true:=by decide +kernel
lemma q53:Y zl ai 5:=b9 (G (H j6)) (E q52 a5) q4I
set_option maxHeartbeats 0 in
lemma q4J:a6 ev 8594245248 23625998592 ch ei 0x238e4921 9 [] Wq aF=true:=by decide +kernel
lemma q54:Y ev aF 9:=b9 (H (H j6)) (E q4Z (E (a2 (I (I (I b7))) q50) (E (a2 (I (I (I b7))) q51) (E (a2 (G (I (I b7))) q53) (E Eq a5))))) q4J
lemma q55:Y ev bk 9:=V (H (I (I b7))) q54
lemma q4K:a6 dm jl ig bz 32 32 10 [cd] Wr bk=true:=by decide +kernel
lemma q56:a1 dm bk 10 [cd]:=b3 (F (H j6)) (E q55 a5) q4K
lemma Y7:Y jf aq 6:=V (F (I (I b7))) P5
lemma q57:Y we ap 6:=V (I (G (I b7))) Y7
lemma q58:Y 5058579 ap 6:=V (G (G (I b7))) Y7
lemma q4L:a6 86037 81925 4112 255 0 0 4 [] Ws ap=true:=by decide +kernel
lemma Xi:Y 86037 ap 4:=b9 (I (F j6)) a5 q4L
lemma q59:Y 6553625 ap 4:=V (H (G (I b7))) Xi
lemma G9:Y gv aj 4:=V (F (G (I b7))) P1
lemma q5a:Y 102425 ap 4:=V (I (H (I b7))) G9
lemma q35:Y ab5 aq 4:=V (G (H (I b7))) G9
lemma q36:Y 4980755 ap 4:=V (H (H (I b7))) q35
lemma o8:Y ey ah 4:=V (F (H (I b7))) n1
lemma q37:Y ab5 ap 4:=V (I (F (I b7))) o8
lemma q38:Y uk ap 4:=V (G (F (I b7))) o8
lemma q39:Y 4526097 ap 4:=V (H (F (I b7))) q38
lemma q4M:a6 pu 4554763 2633744 cp dd 0x238e38e3861 8 [] Wt ap=true:=by decide +kernel
lemma Xj:Y pu ap 8:=b9 (G (F j6)) (E q57 (E q58 (E q59 (E q5a (E q36 (E q37 (E q39 a5))))))) q4M
lemma Xk:Y ga aw 8:=V (F (F (I b7))) Xj
lemma Es:Y em ao 8:=V (I (I (G b7))) Xk
lemma P3:Y mm ah 8:=V (G (I (G b7))) Es
lemma Et:Y fx ah 6:=V (H (I (G b7))) Y7
lemma H0:Y gj ah 6:=V (F (I (G b7))) q2
lemma H1:Y ix ah 6:=V (I (G (G b7))) H0
lemma Xl:Y fq ah 4:=V (G (G (G b7))) x7
lemma C7:Y gm ah 4:=V (H (G (G b7))) x7
lemma Y8:Y wh ah 4:=V (F (G (G b7))) X8
lemma H2:Y fp ah 4:=V (I (H (G b7))) o8
lemma q4N:a6 ds np nn cn dd wy 9 [] Wu ah=true:=by decide +kernel
lemma Eu:Y ds ah 9:=b9 (H (F j6)) (E P3 (E Et (E H1 (E Xl (E C7 (E Y8 (E H2 a5))))))) q4N
lemma Xm:Y mw aq 9:=V (G (H (G b7))) Eu
lemma q4O:a6 dm jl ig bz 32 32 10 [] Wv aq=true:=by decide +kernel
lemma q5b:Y dm aq 10:=b9 (F (F j6)) (E Xm a5) q4O
lemma q5c:a1 dm bp 10 [cm,cd]:=p5 [cm,cd] (a2 (H (H (G b7))) q5b)
lemma Xo:Y es ax 7:=V (F (H (G b7))) Y9
lemma q4R:a6 gn wu ai7 dz 32 32 8 [] Wy ax=true:=by decide +kernel
lemma q5d:Y gn ax 8:=b9 (I (I j7)) (E Xo a5) q4R
lemma q5e:Y sx az 8:=V (I (F (G b7))) q5d
lemma q4S:a6 dm jl ig bz 32 33 10 [63,cm,cd] Wz az=true:=by decide +kernel
lemma q5f:a1 dm az 10 [63,cm,cd]:=b3 (G (I j7)) (E q5e a5) q4S
lemma Ev:Y ja ak 6:=V (G (F (G b7))) n2
lemma q5g:Y pg ak 6:=V (H (F (G b7))) Ev
lemma q4T:a6 jf 4292648 10616848 iv 0 0 5 [] Xa N=true:=by decide +kernel
lemma C8:a4 jf 5:=f7 (H (I j7)) a5 q4T
lemma r3:a4 fx 5:=a7 (V (F (F (G b7))) (Z C8))
lemma E3:a4 rb 5:=a7 (V (I (I (H b7))) (Z r3))
lemma iV:a6 fv ab9 18874368 255 0 0 3 [] Js N=true:=by decide +kernel
lemma qP:a4 fv 3:=f7 (F (I j7)) a5 iV
lemma iW:a6 uv ab9 34923872256 iv 32 32 4 [] Jt N=true:=by decide +kernel
lemma Rd:a4 uv 4:=f7 (I (G j7)) (E qP a5) iW
lemma w6:a4 ke 4:=a7 (V (G (I (H b7))) (Z Rd))
lemma o3:a4 jb 4:=a7 (V (H (I (H b7))) (Z w6))
lemma E4:a4 pw 4:=a7 (V (F (I (H b7))) (Z o3))
lemma iX:a6 vx 68608 822218816 ld 0 0 3 [] Ju N=true:=by decide +kernel
lemma Bf:a4 vx 3:=f7 (G (G j7)) a5 iX
lemma q3g:a4 835129344 3:=a7 (V (I (G (H b7))) (Z Bf))
lemma iY:a6 vu 4525056 830607424 cp gp 0x228a1 6 [] Jv ah=true:=by decide +kernel
lemma Bg:Y vu ah 6:=b9 (H (G j7)) (E (J 4079 E4) (E (J 4079 Bf) (E (J 4079 q3g) a5))) iY
lemma qQ:Y 32220241920 aj 6:=V (G (G (H b7))) Bg
lemma iZ:a6 s8 8589935232 6446121216 ld 0 0 3 [] Jw N=true:=by decide +kernel
lemma Bh:a4 s8 3:=f7 (F (G j7)) a5 iZ
lemma qR:a4 15036112896 3:=a7 (V (H (G (H b7))) (Z Bh))
lemma q2X:Y 19634061312 ak 4:=V (F (G (H b7))) s0
set_option maxHeartbeats 0 in
lemma jA:a6 zk 8829124608 23894433792 ch ea 0x9258a38e2 9 [] Jx bd=true:=by decide +kernel
lemma qS:Y zk bd 9:=b9 (I (H j7)) (E (a2 (I (H (H b7))) q5g) (E (J 3959 r3) (E (J 3959 E3) (E (a2 (G (H (H b7))) qQ) (E (J 3959 qR) (E (a2 (I (H (H b7))) q2X) a5)))))) jA
lemma qT:Y 64440483900 bg 9:=V (H (H (H b7))) qS
lemma qU:Y sk bd 9:=V (F (H (H b7))) qT
lemma jB:a6 dm jl ig bz 32 32 10 [63,4032,cm,cd] Jy bd=true:=by decide +kernel
lemma qV:a1 dm bd 10 [63,4032,cm,cd]:=b3 (G (H j7)) (E qU a5) jB
lemma Re:Y ph an 4:=V (I (F (H b7))) x8
lemma R7:Y fe an 4:=V (G (F (H b7))) k7
lemma Rf:Y yy an 6:=V (H (F (H b7))) Bg
lemma jC:a6 uq 8590049324 55834705936 cp 0 0 5 [] Jz N=true:=by decide +kernel
lemma Rg:a4 uq 5:=f7 (H (H j7)) a5 jC
lemma qW:a4 kc 5:=a7 (V (F (F (H b7))) (Z Rg))
lemma Sc:Y zq ag 5:=V (I (I (F b7))) F2
lemma Ts:Y af6 ag 5:=V (G (I (F b7))) Sc
set_option maxHeartbeats 0 in
lemma lP:a6 vq 138513920 815923200 cp 32 33 7 [] Mm ag=true:=by decide +kernel
lemma Dh:Y vq ag 7:=b9 (F (H j7)) (E Ts a5) lP
lemma B7:Y lh ai 7:=V (H (I (F b7))) Dh
lemma N3:Y kc ai 7:=V (F (I (F b7))) B7
lemma V1:a4 rk 4:=a7 (V (I (G (F b7))) (Z o3))
lemma X5:a4 rz 3:=a7 (V (G (G (F b7))) (Z Bh))
lemma pI:a6 gw ac5 zd ch cu 0x9238e08638e3 8 [] Qh bl=true:=by decide +kernel
lemma q3M:a1 gw bl 8 []:=b3 (I (F j7)) (E (a2 (H (G (F b7))) P4) (E (J 3551 w6) (E (a2 (F (G (F b7))) Re) (E (a2 (F (G (F b7))) Rf) (E (a2 (H (G (F b7))) N3) (E (a2 (H (G (F b7))) S4) (E (J 3551 V1) (E (J 3551 X5) a5)))))))) pI
set_option maxHeartbeats 0 in
lemma pJ:a6 gw ac5 zd ch el 0x8a18e3 8 [ca] Qi an=true:=by decide +kernel
lemma q3N:a1 gw an 8 [ca]:=b3 (G (F j7)) (E Re (E R7 (E Rf (E (J 4063 qW) a5)))) pJ
lemma q3O:a1 gw an 8 []:=b6 ca (I (H (F b7))) q3M (b5 (G (H (F b7))) q3N)
lemma qX:Y gw an 8:=e6 q3O
lemma R8:Y ev an 8:=V (H (H (F b7))) qX
lemma Rh:Y ev aj 8:=V (F (H (F b7))) R8
lemma Ri:a4 mj 5:=a7 (V (I (F (F b7))) (Z r3))
lemma p6:a4 jt 5:=a7 (V (G (F (F b7))) (Z h5))
lemma E5:a4 dq 5:=a7 (V (H (F (F b7))) (Z C8))
lemma E6:a4 jr 5:=a7 (V (F (F (F b7))) (Z E5))
lemma J0:a4 ia 5:=a7 (V (I (I (I b8))) (Z E6))
lemma p7:a4 gg 5:=a7 (V (G (I (I b8))) (Z J0))
lemma y9:a4 ik 5:=a7 (V (H (I (I b8))) (Z p7))
lemma qY:a4 13962052416 4:=a7 (V (F (I (I b8))) (Z Rd))
lemma jD:a6 s7 9663939200 6446121280 cp gp 0x22860 6 [] Ka N=true:=by decide +kernel
lemma Bi:a4 s7 6:=f7 (H (F j7)) (E y9 (E qY (E Bh a5))) jD
lemma Bj:a4 ra 6:=a7 (V (I (G (I b8))) (Z Bi))
lemma Bk:a4 ut 6:=a7 (V (G (G (I b8))) (Z Bj))
lemma w7:a4 kk 6:=a7 (V (H (G (I b8))) (Z Bk))
lemma R9:a4 vp 6:=a7 (V (F (G (I b8))) (Z w7))
lemma Rj:a4 od 6:=a7 (V (I (H (I b8))) (Z R9))
lemma q3c:a4 ml 5:=a7 (V (G (H (I b8))) (Z J0))
lemma jE:a6 pv aj1 ag1 ch cu 0x8a48e18628a3 8 [] Kb ah=true:=by decide +kernel
lemma qZ:Y pv ah 8:=b9 (F (F j7)) (E C7 (E (J 4079 Ri) (E (J 4079 p6) (E (J 4079 Rj) (E Bg (E (J 4079 E4) (E (J 4079 Bf) (E (J 4079 q3c) a5)))))))) jE
lemma rA:Y sk aj 8:=V (H (H (I b8))) qZ
lemma rB:Y ab4 au 4:=V (F (H (I b8))) H3
lemma E7:a4 ts 5:=a7 (V (I (F (I b8))) (Z h5))
lemma rC:a4 954433536 4:=a7 (V (G (F (I b8))) (Z w6))
set_option maxHeartbeats 0 in
lemma jF:a6 pv aj1 ag1 ch el 0x8e18a3 8 [] Kc au=true:=by decide +kernel
lemma rD:Y pv au 8:=b9 (I (I j8)) (E rB (E (J 4091 E7) (E (J 4091 Rj) (E (J 4091 rC) a5)))) jF
lemma Bl:Y uy aj 8:=V (H (F (I b8))) rD
lemma S0:a4 ix 5:=a7 (V (F (F (I b8))) (Z r3))
lemma J1:a4 jv 5:=a7 (V (I (I (G b8))) (Z r3))
lemma jG:a6 es wu ai8 ld 0 0 5 [] Kd N=true:=by decide +kernel
lemma o5:a4 es 5:=f7 (G (I j8)) a5 jG
lemma jH:a6 ab7 262784 2621504 511 0 0 3 [] Ke N=true:=by decide +kernel
lemma Bm:a4 ab7 3:=f7 (H (I j8)) a5 jH
lemma S1:a4 vt 3:=a7 (V (G (I (G b8))) (Z Bm))
lemma o6:a4 ff 3:=a7 (V (H (I (G b8))) (Z S1))
lemma rE:a4 tp 3:=a7 (V (F (I (G b8))) (Z o6))
lemma jI:a6 wg 201328140 268435728 ld 32 32 4 [] Kf N=true:=by decide +kernel
lemma Bn:a4 wg 4:=f7 (F (I j8)) (E rE a5) jI
lemma jJ:a6 jo 201330220 805306640 ae5 2080 2144 6 [] Kg N=true:=by decide +kernel
lemma J2:a4 jo 6:=f7 (I (G j8)) (E E6 (E Bn a5)) jJ
lemma l3:a4 en 6:=a7 (V (I (G (G b8))) (Z J2))
lemma t7:a4 mi 6:=a7 (V (G (G (G b8))) (Z l3))
lemma J3:a4 tj 6:=a7 (V (H (G (G b8))) (Z t7))
lemma q2T:a4 11814088715 5:=a7 (V (F (G (G b8))) (Z Rg))
lemma X7:a4 ab2 5:=a7 (V (I (H (G b8))) (Z q2T))
lemma Ud:Y 58240 ag 4:=V (G (H (G b8))) n1
lemma pT:a6 ds np nn cn cw pt 8 [] Qs ag=true:=by decide +kernel
lemma q49:a1 ds ag 8 []:=b3 (G (G j8)) (E (J 4093 r3) (E (J 4093 S0) (E (J 4093 E3) (E (J 4093 J1) (E (J 4093 o5) (E (J 4093 t7) (E (J 4093 J3) (E (J 4093 o3) (E (J 4093 X7) (E q1 (E Ud a5))))))))))) pT
lemma eG:a6 ds np nn cn cl 0x7e28e18628a28a2 8 [4032] Ih ah=true:=by decide +kernel
lemma gU:a1 ds ah 8 [4032]:=b3 (H (G j8)) (E (J 4079 r3) (E (J 4079 S0) (E (J 4079 E3) (E (J 4079 J1) (E (J 4079 o5) (E (J 4079 t7) (E (J 4079 J3) (E (J 4079 o3) (E (J 4079 X7) (E P3 a5)))))))))) eG
lemma Bp:Y xe aj 4:=V (H (H (G b8))) H3
lemma x4:Y ir aj 4:=V (F (H (G b8))) Bp
lemma T8:Y dy aj 4:=V (I (F (G b8))) x4
lemma Vw:Y rf aj 4:=V (G (F (G b8))) G9
lemma eX:a6 ds np nn cn cw pt 8 [4032,cf] Iy aj=true:=by decide +kernel
lemma hZ:a1 ds aj 8 [4032,cf]:=b3 (F (G j8)) (E (J 3967 r3) (E (J 3967 S0) (E (J 3967 E3) (E (J 3967 J1) (E (J 3967 o5) (E (J 3967 t7) (E (J 3967 J3) (E (J 3967 o3) (E (J 3967 X7) (E T8 (E Vw a5))))))))))) eX
lemma eY:a6 ds np nn cn ct 0x228e18628a28a2 8 [4032,cf,bL] Iz N=true:=by decide +kernel
lemma iA:a1 ds N 8 [4032,cf,bL]:=b3 (I (H j8)) (E (Z r3) (E (Z S0) (E (Z E3) (E (Z J1) (E (Z o5) (E (Z t7) (E (Z J3) (E (Z o3) (E (Z X7) a5))))))))) eY
lemma gV:a1 ds N 8 [4032,cf]:=b6 bL (H (F (G b8))) hZ (b5 (F (F (G b8))) iA)
lemma q4a:a1 ds N 8 [4032]:=b6 cf (I (I (H b8))) gU (b5 (G (I (H b8))) gV)
lemma q4b:a1 ds N 8 []:=b6 4032 (H (I (H b8))) q49 (b5 (F (I (H b8))) q4a)
lemma z3:a4 ds 8:=a7 (e6 q4b)
lemma t8:a4 nz 8:=a7 (V (I (G (H b8))) (Z z3))
lemma w8:a4 mw 8:=a7 (V (G (G (H b8))) (Z t8))
lemma Bo:a4 we 5:=a7 (V (H (G (H b8))) (Z C8))
lemma S2:a4 ug 5:=a7 (V (F (G (H b8))) (Z r3))
set_option maxHeartbeats 0 in
lemma jK:a6 dm jl ig bz ea 0x924861861 10 [63,4032,cm,ce,cd] Kh aj=true:=by decide +kernel
lemma rF:a1 dm aj 10 [63,4032,cm,ce,cd]:=b3 (G (H j8)) (E Rh (E rA (E Bl (E (J 3967 w8) (E (J 3967 Bo) (E (J 3967 S2) a5)))))) jK
lemma rG:a1 dm aj 10 [63,4032,cm,cd]:=b6 ce (I (H (H b8))) qV (b5 (G (H (H b8))) rF)
lemma rH:a1 dm aj 10 [63,cm,cd]:=b6 4032 (H (H (H b8))) q5f (b5 (F (H (H b8))) rG)
lemma rI:a1 dm aj 10 [cm,cd]:=b6 63 (I (F (H b8))) q5c (b5 (G (F (H b8))) rH)
lemma rJ:a1 dm aj 10 [cd]:=b6 cm (H (F (H b8))) q56 (b5 (F (F (H b8))) rI)
lemma rK:a1 dm aj 10 []:=b6 cd (I (I (F b8))) q4Y (b5 (G (I (F b8))) rJ)
lemma Rk:Y dm aj 10:=e6 rK
lemma S3:Y si aj 10:=V (H (I (F b8))) Rk
lemma rL:Y tq ak 6:=V (F (I (F b8))) Ev
abbrev Jf:=f5 a9 cx Ki bd
abbrev iI:=i3 a9 cx df bw ei
abbrev qE:List d8:=[⟨0,Nat.sub 0x278e5965 (d3 Jf),Jf⟩]
lemma jL:qE.all (iI 14)=true:=by decide +kernel
lemma rM:a1 a9 bd 14 bd:=m3 (H (H j8)) (E (a2 (G (H (H b7))) Xd) (E (a2 (G (H (H b7))) v0) (E (a2 (I (H (H b7))) Y2) (E (a2 (G (H (H b7))) S3) (E (a2 (I (H (H b7))) rL) a5))))) jL
lemma rN:Y ik ag 6:=V (I (G (F b8))) H0
lemma rO:Y 11811160768 ag 4:=V (G (G (F b8))) Bp
lemma Rr:Y zr ag 4:=V (H (G (F b8))) o8
set_option maxHeartbeats 0 in
lemma jM:a6 ej 9668134528 19329974336 cp cu 0x9259249248a1 9 [] Kj ay=true:=by decide +kernel
lemma z4:Y ej ay 9:=b9 (F (H j8)) (E Y9 (E (a2 (F (G (F b8))) rN) (E (a2 (F (I (F a8))) P4) (E (a2 (F (I (F a8))) P1) (E (a2 (F (I (F a8))) Xn) (E (a2 (F (G (F b8))) rO) (E (J 3581 Bm) (E (a2 (F (G (F b8))) Rr) a5)))))))) jM
lemma Rl:Y os ay 9:=V (I (H (F b8))) z4
lemma rP:Y iz bp 9:=V (G (H (F b8))) Rl
lemma rQ:a1 a9 bp 14 bp:=e9 e7 f0 (H (H (F b8))) rP
lemma rR:Y 12848241 bf 7:=V (F (H (F b8))) Y9
lemma jN:a6 vc 1073823749 21474840592 iv 0 0 6 [] Kk bh=true:=by decide +kernel
lemma Rm:Y vc bh 6:=b9 (I (F j8)) a5 jN
lemma rS:Y ag0 aq 6:=V (I (F (F b8))) q2
lemma rT:Y s3 aq 4:=V (G (F (F b8))) s0
lemma jO:a6 lq 1073824773 21474840912 dz gp 0x23861 8 [] Kl bh=true:=by decide +kernel
lemma rU:Y lq bh 8:=b9 (G (F j8)) (E Rm (E (a2 (H (F (F b8))) rS) (E (a2 (H (F (F b8))) rT) a5))) jO
lemma rV:Y kg bf 8:=V (F (F (F b8))) rU
lemma rW:Y 954204160 ai 4:=V (I (I (I b2))) S4
lemma rX:Y 698613760 ai 4:=V (G (I (I b2))) S4
lemma jP:a6 wi 138674176 287309824 511 0 0 4 [] Km ai=true:=by decide +kernel
lemma Bq:Y wi ai 4:=b9 (H (F j8)) a5 jP
lemma jQ:a6 sr 9797894144 17465081856 511 0 0 3 [] Kn aN=true:=by decide +kernel
lemma Br:Y sr aN 3:=b9 (F (F j8)) a5 jQ
lemma rY:Y 687868480 aN 3:=V (H (I (I b2))) Br
lemma Ce:Y jr ag 6:=V (F (I (I b2))) q2
lemma Wb:Y ml ai 6:=V (I (G (I b2))) Ce
lemma jR:a6 ye 138677760 832569408 dz ea 0x8648e38e3 8 [] Ko aN=true:=by decide +kernel
lemma Rn:Y ye aN 8:=b9 (I (I j9)) (E (a2 (G (G (I b2))) rW) (E (a2 (G (G (I b2))) rX) (E (a2 (G (G (I b2))) Bq) (E (a2 (H (G (I b2))) C7) (E rY (E (a2 (G (G (I b2))) Wb) a5)))))) jR
lemma rZ:Y 52626395185 bf 8:=V (F (G (I b2))) Rn
lemma sB:Y 199728 al 4:=V (I (H (I b2))) P4
lemma J4:Y ic al 4:=V (G (H (I b2))) H3
lemma sC:Y xi al 4:=V (H (H (I b2))) J4
lemma q3h:Y 51552190512 aq 4:=V (F (H (I b2))) s1
lemma jS:a6 lg 1078266913 51548131408 fl ea 0x965961862 10 [] Kp bf=true:=by decide +kernel
lemma Bs:Y lg bf 10:=b9 (G (I j9)) (E rR (E rV (E rZ (E (a2 (I (F (I b2))) sB) (E (a2 (I (F (I b2))) sC) (E (a2 (G (F (I b2))) q3h) a5)))))) jS
lemma sD:Y 20406154451 az 10:=V (H (F (I b2))) Bs
lemma sE:a1 a9 az 14 az:=e9 e7 f0 (F (F (I b2))) sD
lemma S5:Y sv an 8:=V (I (I (G b2))) Y2
lemma S6:Y ln an 8:=V (G (I (G b2))) P0
lemma S7:Y s2 ag 6:=V (H (I (G b2))) n2
lemma z5:Y ov ag 4:=V (F (I (G b2))) s0
lemma sF:Y s3 ag 4:=V (I (G (G b2))) z5
lemma Ro:Y St ag 4:=V (G (G (G b2))) z5
lemma sG:Y 21810382080 ag 4:=V (H (G (G b2))) e3
lemma jT:a6 pi 1140851717 zy cp ea aa7 8 [] Kq ag=true:=by decide +kernel
lemma S8:Y pi ag 8:=b9 (H (I j9)) (E S7 (E n2 (E z5 (E sF (E Ro (E sG a5)))))) jT
lemma w9:Y fp ag 4:=V (F (G (G b2))) n1
lemma q6:Y 1235 ag 4:=V (I (H (G b2))) w9
lemma jU:a6 fa 100664455 wp cp gp 0x228a0 7 [] Kr ag=true:=by decide +kernel
lemma z6:Y fa ag 7:=b9 (F (I j9)) (E n2 (E q6 (E u9 a5))) jU
lemma Rp:Y ip ag 7:=V (G (H (G b2))) z6
lemma sH:Y sn ag 7:=V (H (H (G b2))) Rp
lemma Rq:Y 1625 ag 4:=V (F (H (G b2))) o8
lemma Bt:Y 1820 ag 4:=V (I (F (G b2))) w9
lemma jV:a6 zn 9865004557 zy bR dd wz 9 [] Ks ag=true:=by decide +kernel
lemma sI:Y zn ag 9:=b9 (I (G j9)) (E S8 (E sH (E Rp (E Rq (E Bt (E Rr (E w9 a5))))))) jV
lemma S9:Y ll an 9:=V (G (F (G b2))) sI
lemma T0:Y sp an 9:=V (H (F (G b2))) S9
lemma T1:Y s6 an 9:=V (F (F (G b2))) T0
lemma Rs:a4 nq 5:=a7 (V (I (I (H b2))) (Z C8))
lemma z7:a4 lf 5:=a7 (V (G (I (H b2))) (Z p6))
lemma x0:a4 ft 5:=a7 (V (H (I (H b2))) (Z z7))
lemma T2:a4 ex 5:=a7 (V (F (I (H b2))) (Z x0))
lemma J5:a4 79059 5:=a7 (V (I (G (H b2))) (Z E5))
lemma z8:a4 iy 5:=a7 (V (G (G (H b2))) (Z J5))
lemma z9:a4 ii 5:=a7 (V (H (G (H b2))) (Z h5))
lemma jW:a6 kp 1145389056 21761101824 dz el 0x861861 7 [] Kt N=true:=by decide +kernel
lemma A0:a4 kp 7:=f7 (G (G j9)) (E Rs (E T2 (E z8 (E z9 a5)))) jW
lemma Bu:a4 lq 7:=a7 (V (F (G (H b2))) (Z A0))
lemma T3:a4 wk 7:=a7 (V (I (H (H b2))) (Z Bu))
lemma E8:a4 rc 7:=a7 (V (G (H (H b2))) (Z T3))
lemma x1:a4 nj 7:=a7 (V (H (H (H b2))) (Z E8))
lemma p8:Y gv ag 4:=V (F (H (H b2))) H3
lemma J6:Y ac6 ag 4:=V (I (F (H b2))) z5
lemma jX:a6 ui 278656 1585472 ld 0 0 5 [] Ku ag=true:=by decide +kernel
lemma E9:Y ui ag 5:=b9 (H (G j9)) a5 jX
lemma T4:a4 wm 5:=a7 (V (G (F (H b2))) (Z X9))
lemma jY:a6 ai3 33621123 285225040 dz 2080 2080 6 [] Kv N=true:=by decide +kernel
lemma sJ:a4 ai3 6:=f7 (F (G j9)) (E T4 (E J5 a5)) jY
lemma Bv:a4 yn 6:=a7 (V (H (F (H b2))) (Z sJ))
lemma J7:a4 tr 5:=a7 (V (F (F (H b2))) (Z h5))
lemma jZ:a6 gn wu ai7 dz 32 32 6 [] Kw N=true:=by decide +kernel
lemma u0:a4 gn 6:=f7 (I (H j9)) (E o5 a5) jZ
lemma oZ:a6 cr jx la ch co 0x8628e28e4924924921 9 [] Py az=true:=by decide +kernel
lemma q3u:a1 cr az 9 []:=b3 (G (H j9)) (E (J 3965 x1) (E (a2 (G (G (F a8))) u9) (E (a2 (G (G (F a8))) q9) (E (a2 (G (G (F a8))) k7) (E (a2 (G (G (F a8))) p8) (E (a2 (G (G (F a8))) J6) (E (a2 (G (G (F a8))) q1) (E (a2 (G (G (F a8))) E9) (E (J 3965 Bv) (E (J 3965 J7) (E (J 3965 u0) (E V6 a5)))))))))))) oZ
lemma Tq:Y gh bu 9:=V (I (I (F b2))) z4
lemma Vf:Y mm bj 9:=V (G (I (F b2))) Tq
lemma dW:a6 cr jx la ch co 0x7e28e28e4924924921 9 [bL] Hx bj=true:=by decide +kernel
lemma gI:a1 cr bj 9 [bL]:=b3 (H (H j9)) (E (J 3069 x1) (E (a2 (H (I (F b2))) u9) (E (a2 (H (I (F b2))) q9) (E (a2 (H (I (F b2))) k7) (E (a2 (H (I (F b2))) p8) (E (a2 (H (I (F b2))) J6) (E (a2 (H (I (F b2))) q1) (E (a2 (H (I (F b2))) E9) (E (J 3069 Bv) (E (J 3069 J7) (E (J 3069 u0) (E Vf a5)))))))))))) dW
set_option maxHeartbeats 0 in
lemma dX:a6 cr jx la ch cw 0x228e28e4924924921 9 [bL,ci] Hy ag=true:=by decide +kernel
lemma gJ:a1 cr ag 9 [bL,ci]:=b3 (F (H j9)) (E (J 4093 x1) (E u9 (E q9 (E k7 (E p8 (E J6 (E q1 (E E9 (E (J 4093 Bv) (E (J 4093 J7) (E (J 4093 u0) a5))))))))))) dX
lemma q3v:a1 cr ag 9 [bL]:=b6 ci (F (I (F b2))) gI (b5 (I (G (F b2))) gJ)
lemma q3w:a1 cr ag 9 []:=b6 bL (H (G (F a8))) q3u (b5 (F (G (F a8))) q3v)
lemma Bw:Y cr ag 9:=e6 q3w
lemma Rt:Y ew au 9:=V (G (G (F b2))) Bw
lemma T5:Y ew an 9:=V (H (G (F b2))) Rt
lemma A3:Y 1430 ag 4:=V (F (G (F b2))) w9
lemma t9:Y uk ag 4:=V (I (H (F b2))) k7
lemma J8:Y 24966 ag 4:=V (G (H (F b2))) k7
lemma Em:a4 ag0 5:=a7 (V (H (H (F b2))) (Z C8))
lemma pC:a6 dx wt wo bR et ak0 9 [] Qb az=true:=by decide +kernel
lemma q3A:a1 dx az 9 []:=b3 (I (F j9)) (E (a2 (G (G (F a8))) n2) (E (a2 (G (G (F a8))) z6) (E (a2 (G (G (F a8))) q6) (E (a2 (G (G (F a8))) z5) (E (a2 (G (G (F a8))) A3) (E (a2 (G (G (F a8))) t9) (E (a2 (G (G (F a8))) J8) (E (a2 (G (G (F a8))) q1) (E (a2 (G (G (F a8))) q9) (E (a2 (G (G (F a8))) k7) (E (a2 (G (G (F a8))) u9) (E (J 3965 u0) (E (J 3965 Em) (E V6 a5)))))))))))))) pC
lemma Rz:Y ej aw 8:=V (F (H (F b2))) Xk
lemma Sa:Y 95703 ap 8:=V (I (F (F b2))) Rz
lemma dY:a6 dx wt wo bR et ak1 9 [bL] Hz bj=true:=by decide +kernel
lemma gK:a1 dx bj 9 [bL]:=b3 (G (F j9)) (E (a2 (H (I (F b2))) n2) (E (a2 (H (I (F b2))) z6) (E (a2 (H (I (F b2))) q6) (E (a2 (H (I (F b2))) z5) (E (a2 (H (I (F b2))) A3) (E (a2 (H (I (F b2))) t9) (E (a2 (H (I (F b2))) J8) (E (a2 (H (I (F b2))) q1) (E (a2 (H (I (F b2))) q9) (E (a2 (H (I (F b2))) k7) (E (a2 (H (I (F b2))) u9) (E (J 3069 u0) (E (J 3069 Em) (E (a2 (G (F (F b2))) Sa) a5)))))))))))))) dY
set_option maxHeartbeats 0 in
lemma dZ:a6 dx wt wo bR di al0 9 [bL,ci] Ia ag=true:=by decide +kernel
lemma gL:a1 dx ag 9 [bL,ci]:=b3 (H (F j9)) (E n2 (E z6 (E q6 (E z5 (E A3 (E t9 (E J8 (E q1 (E q9 (E k7 (E u9 (E (J 4093 u0) (E (J 4093 Em) a5))))))))))))) dZ
lemma q3B:a1 dx ag 9 [bL]:=b6 ci (F (I (F b2))) gK (b5 (I (G (F b2))) gL)
lemma q3C:a1 dx ag 9 []:=b6 bL (H (G (F a8))) q3A (b5 (F (G (F a8))) q3B)
lemma J9:Y dx ag 9:=e6 q3C
lemma Bx:Y fd an 9:=V (H (F (F b2))) J9
lemma By:Y ed an 9:=V (F (F (F b2))) T5
lemma A4:a4 eb 5:=a7 (V (I (I (I c1))) (Z p6))
lemma u3:a4 eg 5:=a7 (V (G (I (I c1))) (Z A4))
lemma A5:a4 io 5:=a7 (V (H (I (I c1))) (Z E5))
lemma A6:a4 ky 6:=a7 (V (F (I (I c1))) (Z Bj))
lemma T6:a4 md 6:=a7 (V (I (G (I c1))) (Z A6))
lemma F0:a4 jm 3:=a7 (V (G (G (I c1))) (Z Bm))
lemma x2:a4 nl 3:=a7 (V (H (G (I c1))) (Z F0))
lemma A7:a4 ox 3:=a7 (V (F (G (I c1))) (Z x2))
lemma K0:a4 mr 3:=a7 (V (I (H (I c1))) (Z A7))
lemma X6:a4 vs 6:=a7 (V (G (H (I c1))) (Z Bi))
lemma Cq:Y ky ag 7:=V (H (H (I c1))) Xw
lemma Cr:Y md ag 7:=V (F (H (I c1))) Cq
lemma pM:a6 dp mt kw bR cl 0x8218e49218a28a2 8 [] Ql ag=true:=by decide +kernel
lemma q3V:a1 dp ag 8 []:=b3 (F (F j9)) (E (J 4093 z8) (E (J 4093 u3) (E (J 4093 A4) (E (J 4093 A5) (E (J 4093 T6) (E (J 4093 K0) (E (J 4093 o6) (E (J 4093 E4) (E (J 4093 X6) (E Cr a5)))))))))) pM
lemma Dc:Y iy ak 6:=V (I (F (I c1))) P5
lemma eC:a6 dp mt kw bR cl 0x8618e49218a28a2 8 [4032] Id ak=true:=by decide +kernel
lemma gO:a1 dp ak 8 [4032]:=b3 (I (I k0)) (E (J 4087 z8) (E (J 4087 u3) (E (J 4087 A4) (E (J 4087 A5) (E (J 4087 T6) (E (J 4087 K0) (E (J 4087 o6) (E (J 4087 E4) (E (J 4087 X6) (E Dc a5)))))))))) eC
lemma eV:a6 dp mt kw bR cl 0x7e18e49218a28a2 8 [4032,ce] Iw ah=true:=by decide +kernel
lemma hX:a1 dp ah 8 [4032,ce]:=b3 (G (I k0)) (E (J 4079 z8) (E (J 4079 u3) (E (J 4079 A4) (E (J 4079 A5) (E (J 4079 T6) (E (J 4079 K0) (E (J 4079 o6) (E (J 4079 E4) (E (J 4079 X6) (E G7 a5)))))))))) eV
set_option maxHeartbeats 0 in
lemma eW:a6 dp mt kw bR ct 0x218e49218a28a2 8 [4032,ce,cf] Ix N=true:=by decide +kernel
lemma hY:a1 dp N 8 [4032,ce,cf]:=b3 (H (I k0)) (E (Z z8) (E (Z u3) (E (Z A4) (E (Z A5) (E (Z T6) (E (Z K0) (E (Z o6) (E (Z E4) (E (Z X6) a5))))))))) eW
lemma gP:a1 dp N 8 [4032,ce]:=b6 cf (I (I (H b8))) hX (b5 (G (F (I c1))) hY)
lemma q3W:a1 dp N 8 [4032]:=b6 ce (H (F (I c1))) gO (b5 (F (F (I c1))) gP)
lemma q3X:a1 dp N 8 []:=b6 4032 (H (I (H b8))) q3V (b5 (F (I (H b8))) q3W)
lemma sK:a4 dp 8:=a7 (e6 q3X)
lemma q7:a4 dv 8:=a7 (V (I (I (G c1))) (Z sK))
lemma x3:a4 ee 8:=a7 (V (G (I (G c1))) (Z q7))
lemma A8:a4 lp 6:=a7 (V (H (I (G c1))) (Z u0))
lemma Ru:a4 pg 5:=a7 (V (F (I (G c1))) (Z x0))
lemma kA:a6 fk ac4 L9 cp 32 32 6 [] Kx N=true:=by decide +kernel
lemma T7:a4 fk 6:=f7 (F (I k0)) (E Ru a5) kA
lemma oW:a6 er tz sw dh eh ae9 12 [] Pv bo=true:=by decide +kernel
lemma q3p:a1 er bo 12 []:=b3 (I (G k0)) (E (a2 (I (G (G c1))) S5) (E (a2 (I (G (G c1))) P0) (E (a2 (I (G (G c1))) S6) (E (a2 (I (G (G c1))) T1) (E (a2 (I (G (G c1))) T5) (E (a2 (I (G (G c1))) T0) (E (a2 (I (G (G c1))) Bx) (E (a2 (I (G (G c1))) S9) (E (a2 (I (G (G c1))) By) (E (a2 (I (G (G c1))) R8) (E (J 3935 x3) (E (a2 (I (G (G c1))) R7) (E (J 3935 x0) (E (J 3935 A8) (E (J 3935 T7) (E (a2 (G (G (G c1))) S3) a5)))))))))))))))) oW
lemma V4:Y sj ai 7:=V (H (G (G c1))) B7
lemma V5:Y sq ai 5:=V (F (G (G c1))) F2
lemma dU:a6 er tz sw dh fg aa9 12 [bL] Hv bl=true:=by decide +kernel
lemma gG:a1 er bl 12 [bL]:=b3 (G (G k0)) (E (a2 (F (G (F b7))) S5) (E (a2 (F (G (F b7))) P0) (E (a2 (F (G (F b7))) S6) (E (a2 (F (G (F b7))) T1) (E (a2 (F (G (F b7))) T5) (E (a2 (F (G (F b7))) T0) (E (a2 (F (G (F b7))) Bx) (E (a2 (F (G (F b7))) S9) (E (a2 (F (G (F b7))) By) (E (a2 (F (G (F b7))) R8) (E (J 3551 x3) (E (a2 (F (G (F b7))) R7) (E (J 3551 x0) (E (J 3551 A8) (E (J 3551 T7) (E (a2 (H (G (F b7))) V4) (E (a2 (H (G (F b7))) V5) a5))))))))))))))))) dU
set_option maxHeartbeats 0 in
lemma dV:a6 er tz sw dh fu af3 12 [bL,ca] Hw an=true:=by decide +kernel
lemma gH:a1 er an 12 [bL,ca]:=b3 (H (G k0)) (E S5 (E P0 (E S6 (E T1 (E T5 (E T0 (E Bx (E S9 (E By (E R8 (E (J 4063 x3) (E R7 (E (J 4063 x0) (E (J 4063 A8) (E (J 4063 T7) a5))))))))))))))) dV
lemma q3q:a1 er an 12 [bL]:=b6 ca (I (H (F b7))) gG (b5 (I (H (G c1))) gH)
lemma q3r:a1 er an 12 []:=b6 bL (G (H (G c1))) q3p (b5 (F (G (F a8))) q3q)
lemma F1:Y er an 12:=e6 q3r
lemma sL:a1 a9 bo 14 bo:=e9 e7 f0 (H (H (G c1))) (a2 (I (G (G c1))) F1)
lemma Rv:Y zx ah 8:=V (F (H (G c1))) S8
lemma Rw:Y nr ah 8:=V (I (F (G c1))) Rv
lemma Rx:Y dq be 6:=V (G (F (G c1))) Rm
lemma Bz:Y xd ag 4:=V (H (F (G c1))) e3
lemma A9:a4 lv 5:=a7 (V (F (F (G c1))) (Z h5))
lemma K1:a4 pk 5:=a7 (V (I (I (H c1))) (Z h5))
lemma kB:a6 s4 1107362944 19612577856 cp el 0x8618a2 7 [] Ky ag=true:=by decide +kernel
lemma Ca:Y s4 ag 7:=b9 (F (G k0)) (E Bz (E Ro (E (J 4093 A9) (E (J 4093 K1) a5)))) kB
lemma K2:Y rg ah 7:=V (G (I (H c1))) Ca
lemma sM:Y 38168166400 aj 4:=V (H (I (H c1))) e3
lemma x5:Y dt ah 4:=V (F (I (H c1))) n1
lemma B0:a4 ja 5:=a7 (V (I (G (H c1))) (Z A9))
lemma p9:a4 kt 5:=a7 (V (G (G (H c1))) (Z B0))
lemma m9:a4 it 5:=a7 (V (H (G (H c1))) (Z h5))
lemma q3d:Y ln aj 7:=V (F (G (H c1))) K2
lemma q3e:Y fc aj 7:=V (I (H (H c1))) q3d
lemma q3f:Y 3271569408 ah 4:=V (G (H (H c1))) s0
lemma kC:a6 dc gu ef cn ct 0x248638e4924862 9 [] Kz be=true:=by decide +kernel
lemma sN:Y dc be 9:=b9 (I (H k0)) (E Rx (E (a2 (H (H (H c1))) K2) (E (a2 (F (H (H c1))) sM) (E (a2 (F (H (H c1))) T8) (E (a2 (H (H (H c1))) x5) (E (J 3951 p9) (E (J 3951 m9) (E (a2 (F (H (H c1))) q3e) (E (a2 (H (H (H c1))) q3f) a5))))))))) kC
lemma sO:Y kx be 9:=V (I (F (H c1))) sN
lemma sP:Y jv ah 6:=V (G (F (H c1))) H0
lemma sQ:Y 306709632 ah 4:=V (H (F (H c1))) k7
lemma sR:Y fy ah 4:=V (F (F (H c1))) o8
lemma B1:a4 ol 5:=a7 (V (I (I (F c1))) (Z h5))
lemma kD:a6 me 67111936 ag5 32767 32 32 4 [] La ag=true:=by decide +kernel
lemma sS:Y me ag 4:=b9 (G (H k0)) (E (J 4093 S1) a5) kD
lemma sT:Y 664535040 ah 4:=V (G (I (F c1))) sS
lemma q31:a4 3461120 3:=a7 (V (H (I (F c1))) (Z S1))
lemma q32:a4 374865920 3:=a7 (V (F (I (F c1))) (Z q31))
lemma q33:a4 119275520 3:=a7 (V (I (G (F c1))) (Z q32))
lemma kE:a6 yf 105122944 832045376 fl ct 0x239648e49248a0 9 [] Lb ah=true:=by decide +kernel
lemma Ry:Y yf ah 9:=b9 (H (H k0)) (E G7 (E sP (E sQ (E sR (E x5 (E (J 4079 B1) (E sT (E (J 4079 q33) (E (J 4079 J7) a5))))))))) kE
lemma sU:Y 22900987221 aw 9:=V (G (G (F c1))) Ry
lemma kF:a6 dn ly ko cq 32 32 10 [] Lc aw=true:=by decide +kernel
lemma sV:a1 dn aw 10 []:=b3 (F (H k0)) (E sU a5) kF
lemma Sb:Y pj ap 8:=V (H (G (F c1))) G7
lemma kG:a6 dn ly ko cq 2080 2145 10 [ck] Ld ap=true:=by decide +kernel
lemma sW:a1 dn ap 10 [ck]:=b3 (I (F k0)) (E Sa (E Sb a5)) kG
lemma Cb:Y jd aj 9:=V (F (G (F c1))) Bw
lemma sX:Y jd ao 9:=V (I (H (F c1))) Cb
lemma sY:a4 443025024 4:=a7 (V (G (H (F c1))) (Z Bn))
lemma kI:a6 fk ac4 L9 cp 2080 2209 7 [] Lf ag=true:=by decide +kernel
lemma K3:Y fk ag 7:=b9 (G (F k0)) (E Sc (E (J 4093 sY) a5)) kI
lemma K4:Y xn aq 7:=V (H (H (F c1))) K3
lemma K5:Y fa aj 7:=V (F (H (F c1))) K4
lemma sZ:Y tk ao 7:=V (I (F (F c1))) K5
lemma tA:Y kn ao 7:=V (G (F (F c1))) K2
lemma Sd:Y ad1 ao 4:=V (H (F (F c1))) J4
lemma Se:Y ai0 ao 4:=V (F (F (F c1))) s0
lemma tB:Y fy ao 4:=V (I (I (I c2))) k7
lemma tC:Y iq ao 4:=V (G (I (I c2))) o8
lemma tD:Y dy ao 4:=V (H (I (I c2))) n1
lemma Sf:Y iw ag 7:=V (F (I (I c2))) K3
lemma K6:Y 3185 ag 4:=V (I (G (I c2))) o8
lemma B2:Y uh ag 4:=V (G (G (I c2))) x8
lemma F3:Y yj ag 4:=V (H (G (I c2))) Xh
lemma Sg:Y xi ag 4:=V (F (G (I c2))) x8
lemma T9:Y xq ag 4:=V (I (H (I c2))) o8
lemma Cc:Y yi ag 5:=V (G (H (I c2))) F2
lemma pA:a6 gl 38014115 ag3 bR co 0x8238e4924924924921 9 [] Pz az=true:=by decide +kernel
lemma q3x:a1 gl az 9 []:=b3 (H (F k0)) (E (a2 (G (G (F a8))) Sf) (E (a2 (G (G (F a8))) q6) (E (a2 (G (G (F a8))) K6) (E (a2 (G (G (F a8))) B2) (E (a2 (G (G (F a8))) F3) (E (a2 (G (G (F a8))) Sg) (E (a2 (G (G (F a8))) p8) (E (a2 (G (G (F a8))) T9) (E (a2 (G (G (F a8))) s1) (E (J 3965 B1) (E (a2 (G (G (F a8))) Cc) (E (a2 (H (H (I c2))) v0) a5)))))))))))) pA
set_option maxHeartbeats 0 in
lemma pB:a6 gl 38014115 ag3 bR cw 0x238e4924924924921 9 [bL] Qa ag=true:=by decide +kernel
lemma q3y:a1 gl ag 9 [bL]:=b3 (F (F k0)) (E Sf (E q6 (E K6 (E B2 (E F3 (E Sg (E p8 (E T9 (E s1 (E (J 4093 B1) (E Cc a5))))))))))) pB
lemma q3z:a1 gl ag 9 []:=b6 bL (H (G (F a8))) q3x (b5 (F (G (F a8))) q3y)
lemma tF:Y gl ag 9:=e6 q3z
lemma Sh:Y gl aq 9:=V (F (H (I c2))) tF
lemma Si:Y af4 ag 9:=V (I (F (I c2))) Sh
lemma Cd:Y nm ai 9:=V (G (F (I c2))) Si
lemma q30:Y dx ao 9:=V (H (F (I c2))) Cd
lemma kJ:a6 dn ly ko cq cl 0x8249659659628a0 10 [ck,ci] Lg ao=true:=by decide +kernel
lemma tE:a1 dn ao 10 [ck,ci]:=b3 (I (I k3)) (E sX (E sZ (E tA (E Sd (E Se (E tB (E tC (E tD (E (J 3839 z9) (E q30 a5)))))))))) kJ
lemma tG:Y dx aj 9:=V (F (F (I c2))) Cd
lemma kK:a6 dn ly ko cq 2080 2080 10 [ck,cb,ci] Lh aj=true:=by decide +kernel
lemma tH:a1 dn aj 10 [ck,cb,ci]:=b3 (G (I k3)) (E tG (E Cb a5)) kK
lemma kL:a6 ez 71568421 ag2 ch 32 32 9 [] Li ah=true:=by decide +kernel
lemma tI:Y ez ah 9:=b9 (H (I k3)) (E G7 a5) kL
lemma tJ:Y cr aw 9:=V (I (I (G c2))) tI
lemma tK:a1 cr aw 9 []:=p5 [] tJ
lemma tL:Y mm ap 8:=V (G (I (G c2))) Y4
lemma kM:a6 cr jx la ch 32 32 9 [] Lj ap=true:=by decide +kernel
lemma tM:Y cr ap 9:=b9 (F (I k3)) (E tL a5) kM
lemma tN:a1 cr ap 9 [ck]:=p5 [ck] tM
lemma Cf:Y ia ag 6:=V (H (I (G c2))) Ce
lemma Cg:Y ic ag 4:=V (F (I (G c2))) x8
lemma Ch:Y 3380 ag 4:=V (I (G (G c2))) w9
lemma Ci:Y 149796 ag 4:=V (G (G (G c2))) k7
lemma kN:a6 fs ad8 sf ld 0 0 5 [] Lk ag=true:=by decide +kernel
lemma Sj:Y fs ag 5:=b9 (I (G k3)) a5 kN
lemma Cj:Y ib ag 5:=V (H (G (G c2))) Sj
lemma Ck:Y uw ag 4:=V (F (G (G c2))) P2
lemma pZ:a6 dj uj rv ch co 0x8639239249249248a2 9 [] Qy bi=true:=by decide +kernel
lemma q4l:a1 dj bi 9 []:=b3 (G (G k3)) (E (a2 (H (F (I a8))) S7) (E (a2 (H (F (I a8))) Cf) (E (a2 (H (F (I a8))) K6) (E (a2 (H (F (I a8))) Cg) (E (a2 (H (F (I a8))) Ch) (E (a2 (H (F (I a8))) t9) (E (a2 (H (F (I a8))) Ci) (E (a2 (H (F (I a8))) x6) (E (a2 (H (F (I a8))) Cj) (E (a2 (H (F (I a8))) Ck) (E (J 3837 C4) (E Xv a5)))))))))))) pZ
lemma N0:Y my ag 8:=V (I (H (G c2))) Es
lemma Vg:Y 220533 ap 8:=V (G (H (G c2))) N0
lemma eK:a6 dj uj rv ch co 0x8239239249249248a2 9 [cb] Il bj=true:=by decide +kernel
lemma hB:a1 dj bj 9 [cb]:=b3 (H (G k3)) (E (a2 (H (I (F b2))) S7) (E (a2 (H (I (F b2))) Cf) (E (a2 (H (I (F b2))) K6) (E (a2 (H (I (F b2))) Cg) (E (a2 (H (I (F b2))) Ch) (E (a2 (H (I (F b2))) t9) (E (a2 (H (I (F b2))) Ci) (E (a2 (H (I (F b2))) x6) (E (a2 (H (I (F b2))) Cj) (E (a2 (H (I (F b2))) Ck) (E (J 3069 C4) (E (a2 (G (F (F b2))) Vg) a5)))))))))))) eK
set_option maxHeartbeats 0 in
lemma eL:a6 dj uj rv ch cw 0x239239249249248a2 9 [cb,ci] Im ag=true:=by decide +kernel
lemma hC:a1 dj ag 9 [cb,ci]:=b3 (F (G k3)) (E S7 (E Cf (E K6 (E Cg (E Ch (E t9 (E Ci (E x6 (E Cj (E Ck (E (J 4093 C4) a5))))))))))) eL
lemma q4m:a1 dj ag 9 [cb]:=b6 ci (F (I (F b2))) hB (b5 (H (H (G c2))) hC)
lemma q4n:a1 dj ag 9 []:=b6 cb (F (H (G c2))) q4l (b5 (I (F (G c2))) q4m)
lemma Sk:Y dj ag 9:=e6 q4n
lemma Sl:Y cr aj 9:=V (G (F (G c2))) Sk
lemma tO:a1 cr aj 9 [ck,ci]:=p5 [ck,ci] Sl
lemma tP:Y cr ao 9:=V (H (F (G c2))) Sk
lemma tQ:a1 cr ao 9 [ck,bL,ci]:=p5 [ck,bL,ci] tP
lemma Cl:Y fv ah 4:=V (F (F (G c2))) x8
lemma kO:a6 ed 9869460992 21763195200 ch dd wy 9 [] Ll ah=true:=by decide +kernel
lemma Sm:Y ed ah 9:=b9 (I (H k3)) (E Rv (E H0 (E H1 (E Cl (E C7 (E o8 (E H2 a5))))))) kO
lemma tR:Y cr ak 9:=V (I (I (H c2))) Sm
lemma tS:a1 cr ak 9 [ck,bL,cb,ci]:=p5 [ck,bL,cb,ci] tR
lemma tT:Y wl ah 6:=V (G (I (H c2))) O8
lemma tU:Y 51130368 ah 4:=V (H (I (H c2))) s0
lemma kP:a6 cr jx la ch ei 0x249228a0 9 [] Lm ah=true:=by decide +kernel
lemma tV:Y cr ah 9:=b9 (G (H k3)) (E P3 (E tT (E C5 (E tU (E C6 a5))))) kP
lemma tW:a1 cr ah 9 [ce,ck,bL,cb,ci]:=p5 [ce,ck,bL,cb,ci] tV
lemma tX:a1 cr ag 9 [ce,cf,ck,bL,cb,ci]:=p5 [ce,cf,ck,bL,cb,ci] Bw
lemma Sn:a4 ah8 7:=a7 (V (F (I (H c2))) (Z E8))
lemma tY:a4 wl 5:=a7 (V (I (G (H c2))) (Z T4))
lemma So:a4 tq 5:=a7 (V (G (G (H c2))) (Z B0))
lemma F4:a4 rd 4:=a7 (V (H (G (H c2))) (Z w6))
lemma Cm:a4 yo 4:=a7 (V (F (G (H c2))) (Z F4))
lemma tZ:a4 352408896 4:=a7 (V (I (H (H c2))) (Z F4))
abbrev iH:=f5 cr jx Ln N
abbrev Ba:=i3 cr jx la ch co
abbrev Bc:=m1 ch co 0x9249228e38e38e3861 9 [4032,ce,cf,ck,bL,cb,ci] cr iH
set_option maxHeartbeats 0 in
lemma cK:(Bc.take 1).all (Ba 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cL:(Bc.drop 1).all (Ba 9)=true:=by decide +kernel
lemma kQ:Bc.all (Ba 9)=true:=H4 cK cL
lemma uA:a1 cr N 9 [4032,ce,cf,ck,bL,cb,ci]:=b3 (H (H k3)) (E (Z Sn) (E (Z x1) (E (Z tY) (E (Z u3) (E (Z So) (E (Z E3) (E (Z J1) (E (Z o5) (E (Z u0) (E (Z Cm) (E (Z tZ) (E (Z F4) a5)))))))))))) kQ
lemma uB:a1 cr N 9 [ce,cf,ck,bL,cb,ci]:=b6 4032 (H (I (H b8))) tX (b5 (G (H (H c2))) uA)
lemma uC:a1 cr N 9 [ce,ck,bL,cb,ci]:=b6 cf (I (I (H b8))) tW (b5 (H (H (H c2))) uB)
lemma uD:a1 cr N 9 [ck,bL,cb,ci]:=b6 ce (H (F (I c1))) tS (b5 (F (H (H c2))) uC)
lemma uE:a1 cr N 9 [ck,bL,ci]:=b6 cb (I (F (H c2))) tQ (b5 (G (F (H c2))) uD)
lemma uF:a1 cr N 9 [ck,ci]:=b6 bL (H (F (G b8))) tO (b5 (H (F (H c2))) uE)
lemma uG:a1 cr N 9 [ck]:=b6 ci (F (F (H c2))) tN (b5 (I (I (F c2))) uF)
lemma uH:a1 cr N 9 []:=b6 ck (G (I (F c2))) tK (b5 (H (I (F c2))) uG)
lemma F5:a4 cr 9:=a7 (e6 uH)
lemma q8:a4 dj 9:=a7 (V (F (I (F c2))) (Z F5))
lemma uI:a4 jd 9:=a7 (V (I (G (F c2))) (Z q8))
lemma K7:a4 ad4 5:=a7 (V (G (G (F c2))) (Z o5))
lemma B3:a4 ac2 5:=a7 (V (H (G (F c2))) (Z K7))
lemma Cn:a4 ak3 5:=a7 (V (F (G (F c2))) (Z B3))
lemma U0:a4 gi 5:=a7 (V (I (H (F c2))) (Z Cn))
lemma U1:a4 ss 5:=a7 (V (G (H (F c2))) (Z U0))
lemma K8:a4 o9 5:=a7 (V (H (H (F c2))) (Z J0))
lemma F6:a4 nc 5:=a7 (V (F (H (F c2))) (Z h5))
lemma U2:a4 gy 6:=a7 (V (I (F (F c2))) (Z A8))
lemma K9:a4 iw 6:=a7 (V (G (F (F c2))) (Z T7))
lemma L1:a4 td 6:=a7 (V (H (F (F c2))) (Z K9))
lemma n0:a4 dr 6:=a7 (V (F (F (F c2))) (Z L1))
lemma L2:a4 o7 6:=a7 (V (I (I (I c4))) (Z n0))
lemma M8:a4 xm 5:=a7 (V (G (I (I c4))) (Z J5))
lemma lE:a6 wf 4539397 1053008 cp gp 0x218a2 7 [] Mb ag=true:=by decide +kernel
lemma M9:Y wf ag 7:=b9 (F (H k3)) (E B2 (E t9 (E (J 4093 M8) a5))) lE
lemma Da:Y jc ah 7:=V (H (I (I c4))) M9
lemma Db:Y ej aj 7:=V (F (I (I c4))) Da
lemma Dq:Y ga al 7:=V (I (G (I c4))) Db
lemma dF:a6 cv gq fr bR cl 0x8238618a28a28a2 8 [] Hg al=true:=by decide +kernel
lemma fK:a1 cv al 8 []:=b3 (I (F k3)) (E (J 2047 U1) (E (J 2047 U0) (E (J 2047 p7) (E (J 2047 E7) (E (J 2047 K8) (E (J 2047 F6) (E (J 2047 U2) (E (J 2047 L2) (E (J 2047 w6) (E Dq a5)))))))))) dF
lemma Uw:Y ga ag 8:=V (G (G (I c4))) v0
lemma eS:a6 cv gq fr bR cl 0x7e38618a28a28a2 8 [cj] It ag=true:=by decide +kernel
lemma hQ:a1 cv ag 8 [cj]:=b3 (G (F k3)) (E (J 4093 U1) (E (J 4093 U0) (E (J 4093 p7) (E (J 4093 E7) (E (J 4093 K8) (E (J 4093 F6) (E (J 4093 U2) (E (J 4093 L2) (E (J 4093 w6) (E Uw a5)))))))))) eS
lemma eT:a6 cv gq fr bR ct 0x238618a28a28a2 8 [4032,cj] Iu N=true:=by decide +kernel
lemma hU:a1 cv N 8 [4032,cj]:=b3 (H (F k3)) (E (Z U1) (E (Z U0) (E (Z p7) (E (Z E7) (E (Z K8) (E (Z F6) (E (Z U2) (E (Z L2) (E (Z w6) a5))))))))) eT
lemma fL:a1 cv N 8 [cj]:=b6 4032 (H (I (H b8))) hQ (b5 (H (G (I c4))) hU)
lemma fM:a1 cv N 8 []:=b6 cj (F (G (I c4))) fK (b5 (G (G (H a8))) fL)
lemma L3:a4 cv 8:=a7 (e6 fM)
lemma L5:a4 fd 8:=a7 (V (I (H (I c4))) (Z L3))
lemma L6:a4 pe 8:=a7 (V (G (H (I c4))) (Z L5))
lemma Co:a4 dx 8:=a7 (V (H (H (I c4))) (Z L6))
lemma kR:a6 su 1174488192 23907545408 bR cu 0x8618a28a28a2 8 [] Lo N=true:=by decide +kernel
lemma Cp:a4 su 8:=f7 (F (F k3)) (E A9 (E K1 (E z9 (E C4 (E p9 (E m9 (E A8 (E u0 a5)))))))) kR
lemma L8:a4 eo 5:=a7 (V (F (H (I c4))) (Z T4))
set_option maxHeartbeats 0 in
lemma kS:a6 dn ly ko cq cl 0x924924924921860 10 [ck,bL,cb,ci] Lp N=true:=by decide +kernel
lemma uJ:a1 dn N 10 [ck,bL,cb,ci]:=b3 (I (I k4)) (E (Z uI) (E (Z Co) (E (Z Cp) (E (Z T4) (E (Z L8) (E (Z K1) (E (Z z9) (E (Z p9) (E (Z m9) (E (Z o5) a5)))))))))) kS
lemma uK:a1 dn N 10 [ck,cb,ci]:=b6 bL (H (F (G b8))) tH (b5 (I (F (I c4))) uJ)
lemma uL:a1 dn N 10 [ck,ci]:=b6 cb (I (F (H c2))) tE (b5 (G (F (I c4))) uK)
lemma uM:a1 dn N 10 [ck]:=b6 ci (F (F (H c2))) sW (b5 (I (I (F c2))) uL)
lemma uN:a1 dn N 10 []:=b6 ck (G (I (F c2))) sV (b5 (H (I (F c2))) uM)
lemma M0:a4 dn 10:=a7 (e6 uN)
abbrev Jg:=f5 a9 cx Lq be
abbrev iJ:=i3 a9 cx df bw ei
abbrev qF:List d8:=[⟨0,Nat.sub 0x238e4965 (d3 Jg),Jg⟩]
lemma kT:qF.all (iJ 14)=true:=by decide +kernel
lemma uO:a1 a9 be 14 be:=m3 (G (I k4)) (E (a2 (H (H (H c1))) Rw) (E (a2 (F (H (H c1))) v0) (E sO (E (J 3951 M0) (E (a2 (F (H (H c1))) S3) a5))))) kT
lemma Sp:Y ah1 ak 8:=V (H (F (I c4))) G7
lemma kU:a6 cs fh dw cc 2080 2210 11 [] Lr ak=true:=by decide +kernel
lemma uQ:a1 cs ak 11 []:=b3 (H (I k4)) (E Y2 (E Sp a5)) kU
lemma U3:Y fc an 8:=V (F (F (I c4))) Sp
lemma kV:a6 cs fh dw cc 2080 2146 11 [ce] Ls an=true:=by decide +kernel
lemma uR:a1 cs an 11 [ce]:=b3 (F (I k4)) (E U3 (E T1 a5)) kV
lemma Sq:Y kz ag 4:=V (I (I (G c4))) e3
lemma kW:a6 ff 67127296 ah6 511 0 0 4 [] Lt ag=true:=by decide +kernel
lemma M1:Y ff ag 4:=b9 (I (G k4)) a5 kW
lemma Sr:Y 8788032 ag 4:=V (G (I (G c4))) s1
lemma Ss:Y mg ag 5:=V (H (I (G c4))) E9
lemma pG:a6 dp mt kw bR di al1 9 [] Qf bi=true:=by decide +kernel
lemma q3J:a1 dp bi 9 []:=b3 (G (G k4)) (E (a2 (H (F (I a8))) Y3) (E (a2 (H (F (I a8))) Cr) (E (a2 (H (F (I a8))) Sq) (E (a2 (H (F (I a8))) M1) (E (a2 (H (F (I a8))) q9) (E (a2 (H (F (I a8))) T9) (E (a2 (H (F (I a8))) Eo) (E (a2 (H (F (I a8))) Sr) (E (a2 (H (F (I a8))) x6) (E (J 3837 A4) (E (a2 (H (F (I a8))) Ss) (E (J 3837 u3) (E Xu a5))))))))))))) pG
set_option maxHeartbeats 0 in
lemma pH:a6 dp mt kw bR co 0x8e38e4924924924862 9 [cb] Qg ag=true:=by decide +kernel
lemma q3K:a1 dp ag 9 [cb]:=b3 (H (G k4)) (E Y3 (E Cr (E Sq (E M1 (E q9 (E T9 (E Eo (E Sr (E x6 (E (J 4093 A4) (E Ss (E (J 4093 u3) a5)))))))))))) pH
lemma q3L:a1 dp ag 9 []:=b6 cb (F (H (G c2))) q3J (b5 (I (F (G c2))) q3K)
lemma uS:Y dp ag 9:=e6 q3L
lemma Cs:Y dv ah 9:=V (F (I (G c4))) uS
lemma Su:Y kh au 9:=V (I (G (G c4))) Cs
lemma Sv:Y ee au 9:=V (G (G (G c4))) Su
lemma kX:a6 cs fh dw cc 2080 2145 11 [ce,cd] Lu au=true:=by decide +kernel
lemma uT:a1 cs au 11 [ce,cd]:=b3 (F (G k4)) (E Sv (E Su a5)) kX
lemma Ct:Y vh ah 6:=V (H (G (G c4))) H0
lemma Sw:Y aj2 ah 7:=V (F (G (G c4))) K2
lemma U4:Y px ah 4:=V (I (H (G c4))) o8
lemma kY:a6 py 167807616 548020224 dz 0 0 5 [] Lv ag=true:=by decide +kernel
lemma Sx:Y py ag 5:=b9 (I (H k4)) a5 kY
lemma U5:Y aa2 ah 5:=V (G (H (G c4))) Sx
lemma pR:a6 eu oe ni bz el 0x863924 9 [] Qq aN=true:=by decide +kernel
lemma q43:a1 eu aN 9 []:=b3 (G (H k4)) (E (a2 (H (G (I b2))) U4) (E (a2 (H (G (I b2))) x5) (E (a2 (H (G (I b2))) U5) (E (a2 (G (G (I b2))) B7) a5)))) pR
lemma eH:a6 eu oe ni bz el 0x8a3924 9 [ca] Ii be=true:=by decide +kernel
lemma gW:a1 eu be 9 [ca]:=b3 (H (H k4)) (E (a2 (H (H (H c1))) U4) (E (a2 (H (H (H c1))) x5) (E (a2 (H (H (H c1))) U5) (E Rx a5)))) eH
lemma V3:Y dq ao 6:=V (H (H (G c4))) q2
lemma eZ:a6 eu oe ni bz el 0x8a3924 9 [bL,ca] Ja ax=true:=by decide +kernel
lemma iB:a1 eu ax 9 [bL,ca]:=b3 (F (H k4)) (E (a2 (F (F (G a8))) U4) (E (a2 (F (F (G a8))) x5) (E (a2 (F (F (G a8))) U5) (E (a2 (H (F (G a8))) V3) a5)))) eZ
lemma fA:a6 eu oe ni bz gp 0x23924 9 [bL,cb,ca] Jb ah=true:=by decide +kernel
lemma iC:a1 eu ah 9 [bL,cb,ca]:=b3 (I (F k4)) (E U4 (E x5 (E U5 a5))) fA
lemma gX:a1 eu ah 9 [bL,ca]:=b6 cb (H (I (H a8))) iB (b5 (F (H (G c4))) iC)
lemma q44:a1 eu ah 9 [ca]:=b6 bL (I (F (G c4))) gW (b5 (G (F (G c4))) gX)
lemma q45:a1 eu ah 9 []:=b6 ca (H (F (G c4))) q43 (b5 (G (H (F b7))) q44)
lemma uU:Y eu ah 9:=e6 q45
lemma U6:Y nt ak 4:=V (F (F (G c4))) M1
lemma uV:Y ri ah 4:=V (I (I (H c4))) U6
lemma kZ:a6 cs fh dw cc cu 0x9669a18e3921 11 [cm,ce,cd] Lw ah=true:=by decide +kernel
lemma uW:a1 cs ah 11 [cm,ce,cd]:=b3 (G (F k4)) (E Cs (E Ct (E Sw (E K2 (E uU (E uV (E x5 (E (J 4079 So) a5)))))))) kZ
lemma Cu:Y dv ag 9:=V (G (I (H c4))) Cs
lemma uX:Y ee ag 9:=V (H (I (H c4))) Cu
lemma lA:a6 cs fh dw cc 2080 2145 11 [cm,ce,cf,cd] Lx ag=true:=by decide +kernel
lemma uY:a1 cs ag 11 [cm,ce,cf,cd]:=b3 (H (F k4)) (E uX (E Cu a5)) lA
lemma B4:a4 ek 5:=a7 (V (F (I (H c4))) (Z p7))
lemma Cv:a4 gj 5:=a7 (V (I (G (H c4))) (Z p7))
lemma Sy:a4 nt 3:=a7 (V (G (G (H c4))) (Z A7))
lemma B5:a4 rh 3:=a7 (V (H (G (H c4))) (Z x2))
lemma lB:a6 s9 9865314304 4314894336 cp ei 0x228a2820 6 [] Ly N=true:=by decide +kernel
lemma Cw:a4 s9 6:=f7 (F (F k4)) (E B4 (E Cv (E Sy (E K0 (E B5 a5))))) lB
lemma Cx:a4 vg 6:=a7 (V (F (G (H c4))) (Z Cw))
lemma W8:Y lm ai 7:=V (I (H (H c4))) K3
lemma Ea:Y dr ai 7:=V (G (H (H c4))) W8
lemma qD:a6 ep ub sg ch cw 0x209248618628a28a2 8 [] Rc ai=true:=by decide +kernel
lemma q4u:a1 ep ai 8 []:=b3 (I (I k5)) (E (J 3583 y9) (E (J 3583 p7) (E (J 3583 p6) (E (J 3583 B1) (E (J 3583 h5) (E (J 3583 w7) (E (J 3583 Cx) (E (J 3583 n0) (E (J 3583 A7) (E (J 3583 F0) (E Ea a5))))))))))) qD
lemma eM:a6 ep ub sg ch cw 0x219248618628a28a2 8 [ca] In ah=true:=by decide +kernel
lemma hE:a1 ep ah 8 [ca]:=b3 (G (I k5)) (E (J 4079 y9) (E (J 4079 p7) (E (J 4079 p6) (E (J 4079 B1) (E (J 4079 h5) (E (J 4079 w7) (E (J 4079 Cx) (E (J 4079 n0) (E (J 4079 A7) (E (J 4079 F0) (E Ct a5))))))))))) eM
lemma eN:a6 ep ub sg ch cl 0x9248618628a28a2 8 [cf,ca] Io N=true:=by decide +kernel
lemma hG:a1 ep N 8 [cf,ca]:=b3 (H (I k5)) (E (Z y9) (E (Z p7) (E (Z p6) (E (Z B1) (E (Z h5) (E (Z w7) (E (Z Cx) (E (Z n0) (E (Z A7) (E (Z F0) a5)))))))))) eN
lemma q4v:a1 ep N 8 [ca]:=b6 cf (I (I (H b8))) hE (b5 (H (H (H c4))) hG)
lemma fG:a1 ep N 8 []:=b6 ca (F (H (H c4))) q4u (b5 (G (H (F b7))) q4v)
lemma F7:a4 ep 8:=a7 (e6 fG)
lemma M2:a4 kr 8:=a7 (V (I (F (H c4))) (Z F7))
lemma M3:a4 pn 8:=a7 (V (G (F (H c4))) (Z M2))
lemma F8:a4 sd 6:=a7 (V (H (F (H c4))) (Z Bj))
lemma F9:a4 ak5 3:=a7 (V (F (F (H c4))) (Z S1))
lemma pS:a6 dc gu ef cn cl 0x8249249218628a2 8 [] Qr ag=true:=by decide +kernel
lemma q46:a1 dc ag 8 []:=b3 (F (I k5)) (E (J 4093 p9) (E (J 4093 m9) (E (J 4093 h5) (E (J 4093 F8) (E (J 4093 A6) (E (J 4093 x2) (E (J 4093 B5) (E (J 4093 F9) (E (J 4093 o6) (E Cq a5)))))))))) pS
lemma eF:a6 dc gu ef cn cl ta 8 [4032] Ig an=true:=by decide +kernel
lemma gS:a1 dc an 8 [4032]:=b3 (I (G k5)) (E (J 4063 p9) (E (J 4063 m9) (E (J 4063 h5) (E (J 4063 F8) (E (J 4063 A6) (E (J 4063 x2) (E (J 4063 B5) (E (J 4063 F9) (E (J 4063 o6) (E U3 a5)))))))))) eF
lemma eU:a6 dc gu ef cn cl 0x8649249218628a2 8 [4032,cd] Iv ao=true:=by decide +kernel
lemma hV:a1 dc ao 8 [4032,cd]:=b3 (G (G k5)) (E (J 3839 p9) (E (J 3839 m9) (E (J 3839 h5) (E (J 3839 F8) (E (J 3839 A6) (E (J 3839 x2) (E (J 3839 B5) (E (J 3839 F9) (E (J 3839 o6) (E V3 a5)))))))))) eU
lemma Vb:Y 153920 al 4:=V (I (I (F c4))) Er
lemma Ec:Y dt al 4:=V (G (I (F c4))) G9
lemma fB:a6 dc gu ef cn co 0x8e38e49249218628a2 8 [4032,cd,cb] Jc al=true:=by decide +kernel
lemma iD:a1 dc al 8 [4032,cd,cb]:=b3 (H (G k5)) (E (J 2047 p9) (E (J 2047 m9) (E (J 2047 h5) (E (J 2047 F8) (E (J 2047 A6) (E (J 2047 x2) (E (J 2047 B5) (E (J 2047 F9) (E (J 2047 o6) (E Z0 (E Vb (E Ec a5)))))))))))) fB
lemma Ee:Y fc aw 8:=V (H (I (F c4))) S8
lemma fC:a6 dc gu ef cn cl ta 8 [4032,cd,cb,cj] Jd aw=true:=by decide +kernel
lemma iF:a1 dc aw 8 [4032,cd,cb,cj]:=b3 (F (G k5)) (E (J 4031 p9) (E (J 4031 m9) (E (J 4031 h5) (E (J 4031 F8) (E (J 4031 A6) (E (J 4031 x2) (E (J 4031 B5) (E (J 4031 F9) (E (J 4031 o6) (E Ee a5)))))))))) fC
lemma fD:a6 dc gu ef cn ct 0x249249218628a2 8 [4032,cd,ck,cb,cj] Je N=true:=by decide +kernel
lemma iG:a1 dc N 8 [4032,cd,ck,cb,cj]:=b3 (I (H k5)) (E (Z p9) (E (Z m9) (E (Z h5) (E (Z F8) (E (Z A6) (E (Z x2) (E (Z B5) (E (Z F9) (E (Z o6) a5))))))))) fD
lemma iE:a1 dc N 8 [4032,cd,cb,cj]:=b6 ck (G (I (F c2))) iF (b5 (F (I (F c4))) iG)
lemma hW:a1 dc N 8 [4032,cd,cb]:=b6 cj (F (G (I c4))) iD (b5 (I (G (F c4))) iE)
lemma gT:a1 dc N 8 [4032,cd]:=b6 cb (I (F (H c2))) hV (b5 (G (G (F c4))) hW)
lemma q47:a1 dc N 8 [4032]:=b6 cd (H (G (F c4))) gS (b5 (F (G (F c4))) gT)
lemma q48:a1 dc N 8 []:=b6 4032 (H (I (H b8))) q46 (b5 (F (I (H b8))) q47)
lemma u4:a4 dc 8:=a7 (e6 q48)
lemma B6:a4 kx 8:=a7 (V (I (H (F c4))) (Z u4))
lemma U7:a4 kh 8:=a7 (V (G (H (F c4))) (Z q7))
lemma M4:a4 sh 5:=a7 (V (H (H (F c4))) (Z C4))
lemma M5:a4 th 4:=a7 (V (F (H (F c4))) (Z Bn))
lemma lC:a6 tg 235195008 ah4 bz dd 0x248a38e38e0 9 [] Lz N=true:=by decide +kernel
lemma U8:a4 tg 9:=f7 (G (H k5)) (E B6 (E B0 (E M4 (E E7 (E p6 (E l3 (E M5 a5))))))) lC
lemma Sz:a4 ns 6:=a7 (V (I (F (F c4))) (Z n0))
lemma Ta:a4 aa1 6:=a7 (V (G (F (F c4))) (Z n0))
lemma Tb:a4 yw 6:=a7 (V (H (F (F c4))) (Z Bk))
lemma lD:a6 o0 8791264812 56639881488 bR 2080 2080 7 [] Ma N=true:=by decide +kernel
lemma U9:a4 o0 7:=f7 (H (H k5)) (E Tb (E J2 a5)) lD
lemma Cy:a4 gc 7:=a7 (V (F (F (F c4))) (Z U9))
lemma lQ:a6 il 172068480 816455680 bR ei 0x228628a0 8 [] Mn ag=true:=by decide +kernel
lemma Tt:Y il ag 8:=b9 (F (H k5)) (E Dh (E Cc (E F2 (E (J 4093 t7) (E Sx a5))))) lQ
lemma G1:Y gc ai 8:=V (I (I (I c5))) Tt
lemma dO:a6 gb ab8 ef cq cu 0x8248628a28a0 9 [] Hp ai=true:=by decide +kernel
lemma fZ:a1 gb ai 9 []:=b3 (I (F k5)) (E (J 3583 u4) (E (J 3583 l3) (E (J 3583 Sz) (E (J 3583 Ta) (E (J 3583 n0) (E (J 3583 Cy) (E (J 3583 M5) (E G1 a5)))))))) dO
lemma dP:a6 gb ab8 ef cq dd 0x248628a28a0 9 [ca] Hq N=true:=by decide +kernel
lemma gA:a1 gb N 9 [ca]:=b3 (G (F k5)) (E (Z u4) (E (Z l3) (E (Z Sz) (E (Z Ta) (E (Z n0) (E (Z Cy) (E (Z M5) a5))))))) dP
lemma gB:a1 gb N 9 []:=b6 ca (F (H (H c4))) fZ (b5 (G (H (F b7))) gA)
lemma M6:a4 gb 9:=a7 (e6 gB)
lemma V0:a4 rx 6:=a7 (V (G (I (I c5))) (Z w7))
lemma Cz:a4 yl 4:=a7 (V (H (I (I c5))) (Z o3))
lemma Uq:Y ns ai 7:=V (F (I (I c5))) W8
lemma oU:a6 cs fh dw cc um ul 11 [4032,cm,ce,cf,cd] Pt ai=true:=by decide +kernel
lemma q3l:a1 cs ai 11 [4032,cm,ce,cf,cd]:=b3 (H (F k5)) (E (J 3583 M3) (E (J 3583 F7) (E (J 3583 M2) (E (J 3583 B6) (E (J 3583 u4) (E (J 3583 x3) (E (J 3583 q7) (E (J 3583 U7) (E (J 3583 U8) (E (J 3583 M6) (E (J 3583 B0) (E (J 3583 m9) (E (J 3583 y9) (E (J 3583 p6) (E (J 3583 M4) (E (J 3583 n0) (E (J 3583 l3) (E (J 3583 V0) (E (J 3583 Cz) (E (J 3583 F4) (E (J 3583 o3) (E (J 3583 V1) (E (J 3583 X5) (E Ea (E Uq (E G1 a5)))))))))))))))))))))))))) oU
lemma dQ:a6 cs fh dw cc vk vj 11 [4032,cm,ce,cf,cd,ca] Hr ao=true:=by decide +kernel
lemma gC:a1 cs ao 11 [4032,cm,ce,cf,cd,ca]:=b3 (F (F k5)) (E (J 3839 M3) (E (J 3839 F7) (E (J 3839 M2) (E (J 3839 B6) (E (J 3839 u4) (E (J 3839 x3) (E (J 3839 q7) (E (J 3839 U7) (E (J 3839 U8) (E (J 3839 M6) (E (J 3839 B0) (E (J 3839 m9) (E (J 3839 y9) (E (J 3839 p6) (E (J 3839 M4) (E (J 3839 n0) (E (J 3839 l3) (E (J 3839 V0) (E (J 3839 Cz) (E (J 3839 F4) (E (J 3839 o3) (E (J 3839 V1) (E (J 3839 X5) (E V3 a5)))))))))))))))))))))))) dQ
abbrev cZ:=f5 cs fh Hs N
abbrev Av:=i3 cs fh dw cc mq
abbrev Ax:=m1 cc mq wv 11 [4032,cm,ce,cf,cd,cb,ca] cs cZ
set_option maxHeartbeats 0 in
lemma cB:(Ax.take 3).all (Av 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cC:(Ax.drop 3).all (Av 11)=true:=by decide +kernel
lemma dR:Ax.all (Av 11)=true:=H4 cB cC
lemma gD:a1 cs N 11 [4032,cm,ce,cf,cd,cb,ca]:=b3 (I (I k6)) (E (Z M3) (E (Z F7) (E (Z M2) (E (Z B6) (E (Z u4) (E (Z x3) (E (Z q7) (E (Z U7) (E (Z U8) (E (Z M6) (E (Z B0) (E (Z m9) (E (Z y9) (E (Z p6) (E (Z M4) (E (Z n0) (E (Z l3) (E (Z V0) (E (Z Cz) (E (Z F4) (E (Z o3) (E (Z V1) (E (Z X5) a5))))))))))))))))))))))) dR
lemma q3m:a1 cs N 11 [4032,cm,ce,cf,cd,ca]:=b6 cb (I (F (H c2))) gC (b5 (I (G (I c5))) gD)
lemma uZ:a1 cs N 11 [4032,cm,ce,cf,cd]:=b6 ca (F (H (H c4))) q3l (b5 (G (G (I c5))) q3m)
lemma vA:a1 cs N 11 [cm,ce,cf,cd]:=b6 4032 (H (I (H b8))) uY (b5 (H (G (I c5))) uZ)
lemma vB:a1 cs N 11 [cm,ce,cd]:=b6 cf (I (I (H b8))) uW (b5 (F (G (I c5))) vA)
lemma vC:a1 cs N 11 [ce,cd]:=b6 cm (I (H (I c5))) uT (b5 (G (H (I c5))) vB)
lemma vD:a1 cs N 11 [ce]:=b6 cd (H (G (F c4))) uR (b5 (H (H (I c5))) vC)
lemma vE:a1 cs N 11 []:=b6 ce (H (F (I c1))) uQ (b5 (F (H (I c5))) vD)
lemma u5:a4 cs 11:=a7 (e6 vE)
lemma M7:a4 kg 7:=a7 (V (I (F (I c5))) (Z Bu))
lemma Tc:a4 L4 7:=a7 (V (G (F (I c5))) (Z M7))
lemma vF:Y 318844928 aj 4:=V (H (F (I c5))) P2
lemma lF:a6 ze 1107364992 54509318208 cn ei 0x228a38e3 8 [] Mc aj=true:=by decide +kernel
lemma vG:Y ze aj 8:=b9 (G (I k6)) (E P2 (E vF (E x4 (E (J 3967 A9) (E (J 3967 h5) a5))))) lF
lemma vH:Y 55616679987 aj 8:=V (F (F (I c5))) vG
lemma Uv:Y cv ak 9:=V (I (I (G c5))) J9
lemma qm:a1 cv bg 9 []:=p5 [] (a2 (G (I (G c5))) Uv)
lemma qn:Y gy bc 8:=V (H (I (G c5))) Y6
lemma nK:a6 cv gq fr bR 32 32 9 [ce] Oi bc=true:=by decide +kernel
lemma qo:a1 cv bc 9 [ce]:=b3 (H (I k6)) (E qn a5) nK
lemma nL:a6 cv gq fr bR 32 32 9 [] Oj ag=true:=by decide +kernel
lemma qp:Y cv ag 9:=b9 (F (I k6)) (E Uw a5) nL
lemma qq:a1 cv bs 9 [cm,ce]:=p5 [cm,ce] (a2 (F (I (G c5))) qp)
lemma qr:Y gy bt 8:=V (I (G (G c5))) Y6
lemma nM:a6 cv gq fr bR 32 32 9 [4032,cm,ce] Ok bt=true:=by decide +kernel
lemma qs:a1 cv bt 9 [4032,cm,ce]:=b3 (I (G k6)) (E qr a5) nM
set_option maxHeartbeats 0 in
lemma nN:a6 cv gq fr bR dd 0x248a38e38e1 9 [4032,cm,ce,cd] Ol al=true:=by decide +kernel
lemma qt:a1 cv al 9 [4032,cm,ce,cd]:=b3 (G (G k6)) (E Dq (E (J 2047 p7) (E (J 2047 E7) (E (J 2047 K8) (E (J 2047 F6) (E (J 2047 U2) (E (J 2047 w6) a5))))))) nN
lemma qu:a1 cv al 9 [4032,cm,ce]:=b6 cd (G (G (G c5))) qs (b5 (H (G (G c5))) qt)
lemma qv:a1 cv al 9 [cm,ce]:=b6 4032 (F (G (G c5))) qq (b5 (I (H (G c5))) qu)
lemma qw:a1 cv al 9 [ce]:=b6 cm (G (H (G c5))) qo (b5 (H (H (G c5))) qv)
lemma qx:a1 cv al 9 []:=b6 ce (F (H (G c5))) qm (b5 (F (H (I c5))) qw)
lemma Ux:Y cv al 9:=e6 qx
lemma Uy:Y gx al 9:=V (I (F (G c5))) Ux
lemma q2M:Y nm aj 9:=V (G (F (G c5))) Uy
lemma q2N:Y 855641331 aj 7:=V (H (F (G c5))) Dh
lemma X0:Y rq al 8:=V (F (F (G c5))) Bl
lemma q2O:Y 32723437440 aj 8:=V (I (I (H c5))) X0
lemma N6:a4 pc 7:=a7 (V (G (I (H c5))) (Z U9))
lemma W0:a4 ry 7:=a7 (V (H (I (H c5))) (Z N6))
lemma N7:a4 il 7:=a7 (V (F (I (H c5))) (Z W0))
lemma q2P:a4 46903590955 7:=a7 (V (I (G (H c5))) (Z N7))
lemma V7:a4 mf 6:=a7 (V (G (G (H c5))) (Z K9))
lemma N5:a4 pd 6:=a7 (V (H (G (H c5))) (Z V7))
lemma V9:a4 kd 6:=a7 (V (F (G (H c5))) (Z N5))
lemma yL:a4 kv 6:=a7 (V (I (H (H c5))) (Z V9))
lemma mQ:a6 oc 167874218 vz mo 2080 2080 7 [] No N=true:=by decide +kernel
lemma Dp:a4 oc 7:=f7 (H (G k6)) (E yL (E V7 a5)) mQ
lemma Vh:a4 nh 7:=a7 (V (G (H (H c5))) (Z Dp))
lemma Vi:a4 aa0 7:=a7 (V (H (H (H c5))) (Z Vh))
abbrev Jh:=f5 a9 cx Md aj
abbrev iK:=i3 a9 cx df bw eh
abbrev qG:List d8:=[⟨0,Nat.sub ae6 (d3 Jh),Jh⟩]
set_option maxHeartbeats 0 in
lemma lG:qG.all (iK 14)=true:=by decide +kernel
lemma vI:a1 a9 aj 14 aj:=m3 (F (G k6)) (E Xd (E v0 (E Cb (E S3 (E (J 3967 u5) (E (J 3967 Tc) (E Db (E (J 3967 M3) (E (J 3967 B6) (E vH (E Bl (E q2M (E q2N (E q2O (E (J 3967 q2P) (E (J 3967 Vi) a5)))))))))))))))) lG
lemma vJ:Y wj (B 3835) 9:=V (F (H (H c5))) Rl
lemma vK:a1 a9 (B 3835) 14 (B 3835):=e9 e7 f0 (I (F (H c5))) vJ
lemma Td:Y gh ak 8:=V (G (F (H c5))) N0
lemma Te:Y L0 ag 6:=V (H (F (H c5))) Ce
lemma Tf:Y pm ag 4:=V (F (F (H c5))) x8
lemma Tg:Y jm ag 4:=V (I (I (F c5))) U6
lemma pN:a6 kq ad9 L7 fl ct 0x24924924924862 9 [] Qm az=true:=by decide +kernel
lemma q3Y:a1 kq az 9 []:=b3 (I (H k6)) (E (a2 (G (G (F a8))) Te) (E (a2 (G (G (F a8))) Ca) (E (a2 (G (G (F a8))) p8) (E (a2 (G (G (F a8))) Tf) (E (a2 (G (G (F a8))) Tg) (E (a2 (G (G (F a8))) J6) (E (a2 (G (G (F a8))) Bz) (E (J 3965 Cm) (E (a2 (H (H (I c2))) x4) a5))))))))) pN
set_option maxHeartbeats 0 in
lemma pO:a6 kq ad9 L7 fl cu 0x924924924862 9 [bL] Qn ag=true:=by decide +kernel
lemma q3Z:a1 kq ag 9 [bL]:=b3 (G (H k6)) (E Te (E Ca (E p8 (E Tf (E Tg (E J6 (E Bz (E (J 4093 Cm) a5)))))))) pO
lemma q40:a1 kq ag 9 []:=b6 bL (H (G (F a8))) q3Y (b5 (F (G (F a8))) q3Z)
lemma Th:Y kq ag 9:=e6 q40
lemma vL:Y sy ak 9:=V (G (I (F c5))) Th
lemma Ti:Y ft ak 6:=V (H (I (F c5))) O9
lemma vM:Y 5591040 ak 4:=V (F (I (F c5))) n1
lemma Dd:Y mr ak 4:=V (I (G (F c5))) U6
lemma lH:a6 ie 9869574144 21763198976 bR dd 0x238e49228a0 9 [] Me ak=true:=by decide +kernel
lemma vN:Y ie ak 9:=b9 (H (H k6)) (E Td (E Dc (E Ti (E vM (E Dd (E (J 4087 B4) (E (J 4087 Cv) a5))))))) lH
lemma Tj:Y fd ak 9:=V (G (G (F c5))) J9
lemma N1:a4 ez 9:=a7 (V (H (G (F c5))) (Z q8))
lemma G0:a4 ed 9:=a7 (V (F (G (F c5))) (Z N1))
lemma Tk:Y ow ak 6:=V (I (H (F c5))) n2
lemma vO:Y ue ak 7:=V (G (H (F c5))) z6
lemma De:a4 ym 7:=a7 (V (H (H (F c5))) (Z E8))
lemma Tl:Y ai1 ak 4:=V (F (H (F c5))) x7
lemma lI:a6 oq ai9 ai4 bR cu 0x9249218628a2 9 [] Mf ak=true:=by decide +kernel
lemma vQ:Y oq ak 9:=b9 (F (H k6)) (E P5 (E Tk (E Dc (E vO (E (J 4087 De) (E Dd (E x7 (E Tl a5)))))))) lI
lemma vR:Y sh ak 6:=V (I (F (F c5))) Ev
lemma vS:Y fv ak 4:=V (G (F (F c5))) Cl
lemma vT:Y ms ak 4:=V (H (F (F c5))) s1
lemma vU:Y gm ak 4:=V (F (F (F c5))) x7
set_option maxHeartbeats 0 in
lemma lJ:a6 dk jk ij bz ks aa6 11 [] Mg ak=true:=by decide +kernel
lemma N2:Y dk ak 11:=b9 (I (F k6)) (E Td (E vL (E vN (E Tj (E (J 4087 G0) (E vQ (E P5 (E vR (E Tk (E Ti (E vS (E U6 (E Dd (E vT (E vU (E Tl (E (J 4087 B4) (E (J 4087 Cv) a5)))))))))))))))))) lJ
lemma vV:a1 a9 (B 3831) 14 (B 3831):=e9 e7 f0 (I (I (I c6))) (a2 (G (I (I c6))) N2)
lemma vW:Y 6123543 bh 9:=V (H (I (I c6))) z4
lemma vX:a1 a9 bh 14 bh:=e9 e7 f0 (F (I (I c6))) vW
lemma vY:a1 a9 bi 14 bi:=e9 e7 f0 (I (G (I c6))) Xb
lemma vZ:a1 a9 (B 3807) 14 (B 3807):=e9 e7 f0 (G (G (I c6))) (a2 (H (G (I c6))) F1)
lemma wB:Y 889195893 ax 8:=V (F (G (I c6))) Rn
lemma V2:Y xj ah 4:=V (I (H (I c6))) Xg
lemma q2Y:Y 39728449856 al 4:=V (G (H (I c6))) s0
lemma q2Z:Y oj ao 4:=V (H (H (I c6))) q2Y
set_option maxHeartbeats 0 in
lemma lL:a6 yv 1145310245 56666095952 bz cl 0x9a69a69a68a38e3 11 [] Mi ax=true:=by decide +kernel
lemma wC:Y yv ax 11:=b9 (G (F k6)) (E To (E Df (E Tn (E wB (E (a2 (F (F (G a8))) V2) (E (a2 (H (F (G a8))) Tm) (E (a2 (F (F (G a8))) G6) (E (a2 (F (F (G a8))) s0) (E (a2 (H (F (G a8))) Se) (E (a2 (H (F (G a8))) q2Z) a5)))))))))) lL
lemma wD:a1 a9 ax 14 ax:=e9 e7 f0 (F (H (I c6))) wC
lemma Tp:Y vf aq 8:=V (I (F (I c6))) Y5
lemma wE:Y wj ao 8:=V (G (F (I c6))) Tp
lemma wF:Y ez ao 9:=V (H (F (I c6))) Sm
lemma wG:Y mb ao 7:=V (F (F (I c6))) K5
lemma q2Q:a4 so 6:=a7 (V (I (I (G c6))) (Z V9))
lemma q2R:a4 ip 6:=a7 (V (G (I (G c6))) (Z L1))
lemma q2S:a4 7633633735 6:=a7 (V (H (I (G c6))) (Z q2R))
abbrev Ji:=f5 a9 cx Mj ao
abbrev iL:=i3 a9 cx df bw et
abbrev qH:List d8:=[⟨0,Nat.sub aj8 (d3 Ji),Ji⟩]
set_option maxHeartbeats 0 in
lemma lM:qH.all (iL 14)=true:=by decide +kernel
lemma wH:a1 a9 ao 14 ao:=m3 (H (F k6)) (E Es (E wE (E (J 3839 q8) (E (J 3839 G0) (E wF (E (J 3839 M0) (E (J 3839 u5) (E V3 (E wG (E (J 3839 J7) (E (J 3839 V0) (E (J 3839 q2Q) (E (J 3839 x0) (E (J 3839 q2S) a5)))))))))))))) lM
lemma wI:a1 a9 bu 14 bu:=e9 e7 f0 (F (I (G c6))) Tq
lemma wJ:a1 a9 aF 14 aF:=e9 e7 f0 (I (G (G c6))) (a2 (I (I (I b7))) N2)
lemma wK:Y pu bv 9:=V (G (G (G c6))) z4
lemma wL:a1 a9 bv 14 bv:=e9 e7 f0 (H (G (G c6))) wK
lemma wM:a1 a9 ay 14 ay:=e9 e7 f0 (F (G (G c6))) z4
lemma wN:a1 a9 bl 14 bl:=e9 e7 f0 (I (H (G c6))) (a2 (F (G (F b7))) F1)
lemma Tr:Y aa5 ah 4:=V (G (H (G c6))) x4
lemma Wc:Y zh ai 5:=V (H (H (G c6))) Ts
lemma q3a:Y 5592384 ap 5:=V (F (H (G c6))) Wc
lemma q3b:Y 27263078400 ai 5:=V (I (F (G c6))) q3a
lemma lN:a6 zo 9831546880 19612577792 dz el 0x8a48e3 8 [] Mk aN=true:=by decide +kernel
lemma wO:Y zo aN 8:=b9 (F (F k6)) (E (a2 (H (G (I b2))) Y8) (E (a2 (H (G (I b2))) Tr) (E Br (E (a2 (G (G (I b2))) q3b) a5)))) lN
lemma Dg:Y gh ai 8:=V (G (F (G c6))) v0
lemma wP:a4 443023360 3:=a7 (V (H (F (G c6))) (Z A7))
lemma lO:a6 ew 9836003328 19615199232 ch di ak9 10 [] Ml aN=true:=by decide +kernel
lemma wQ:Y ew aN 10:=b9 (I (I i8)) (E wO (E (a2 (G (G (I b2))) Dg) (E (a2 (H (G (I b2))) Ct) (E (a2 (H (G (I b2))) Et) (E (a2 (H (G (I b2))) Tr) (E (a2 (H (G (I b2))) Cl) (E (a2 (H (G (I b2))) Y8) (E (a2 (H (G (I b2))) Xl) (E (J 3567 B0) (E (J 3567 wP) (E (J 3567 A7) (E (J 3567 Ru) (E (a2 (G (G (I b2))) Bq) a5))))))))))))) lO
lemma wR:a1 a9 aN 14 aN:=e9 e7 f0 (F (F (G c6))) wQ
lemma wS:Y 28998217755 ai 9:=V (I (I (H c6))) Cd
lemma Di:Y ux ai 7:=V (G (I (H c6))) B7
lemma Dj:Y uo ai 8:=V (H (I (H c6))) G1
lemma pF:a6 fz ud rt bz cl 0x9658e48618a28a2 10 [] Qe aN=true:=by decide +kernel
lemma q3G:a1 fz aN 10 []:=b3 (G (I i8)) (E (a2 (G (G (I b2))) Di) (E (a2 (G (G (I b2))) V4) (E (a2 (G (G (I b2))) N3) (E (a2 (G (G (I b2))) B7) (E (a2 (G (G (I b2))) Dj) (E (a2 (G (G (I b2))) G1) (E (a2 (G (G (I b2))) V5) (E (J 3567 l3) (E (a2 (H (G (I b2))) Y8) (E (a2 (H (G (I b2))) H2) a5)))))))))) pF
lemma Ue:Y xf ag 4:=V (F (I (H c6))) n1
lemma Uf:Y px ag 4:=V (I (G (H c6))) n1
lemma mM:a6 en wq ah5 ae5 el 0x8a28a0 7 [] Nk ag=true:=by decide +kernel
lemma Dn:Y en ag 7:=b9 (H (I i8)) (E q2 (E Ud (E Ue (E Uf a5)))) mM
lemma Uh:Y ae4 ag 7:=V (G (G (H c6))) Dn
lemma eA:a6 fz ud rt bz ct 0x228e48618a28a2 10 [cf] Ib ay=true:=by decide +kernel
lemma gM:a1 fz ay 10 [cf]:=b3 (F (I i8)) (E (a2 (F (I (F a8))) Di) (E (a2 (F (I (F a8))) V4) (E (a2 (F (I (F a8))) N3) (E (a2 (F (I (F a8))) B7) (E (a2 (F (I (F a8))) Dj) (E (a2 (F (I (F a8))) G1) (E (a2 (F (I (F a8))) V5) (E (J 3581 l3) (E (a2 (F (G (F b8))) Uh) a5))))))))) eA
set_option maxHeartbeats 0 in
lemma eB:a6 fz ud rt bz cu 0x8e48618a28a2 10 [4032,cf] Ic ai=true:=by decide +kernel
lemma gN:a1 fz ai 10 [4032,cf]:=b3 (I (G i8)) (E Di (E V4 (E N3 (E B7 (E Dj (E G1 (E V5 (E (J 3583 l3) a5)))))))) eB
lemma q3H:a1 fz ai 10 [cf]:=b6 4032 (H (G (H c6))) gM (b5 (F (G (H c6))) gN)
lemma q3I:a1 fz ai 10 []:=b6 cf (I (H (H c6))) q3G (b5 (G (H (H c6))) q3H)
lemma wT:Y fz ai 10:=e6 q3I
lemma wU:Y ii an 6:=V (H (H (H c6))) O8
lemma wV:Y ey an 4:=V (F (H (H c6))) o8
lemma wW:Y 26843648000 an 4:=V (I (F (H c6))) X8
lemma lR:a6 uz 9865117696 21760053248 cp gp 0x228a0 7 [] Mo an=true:=by decide +kernel
lemma Tu:Y uz an 7:=b9 (G (G i8)) (E wU (E wV (E wW a5))) lR
lemma wX:Y lm an 7:=V (G (F (H c6))) Tu
lemma Tv:Y mb au 7:=V (H (F (H c6))) wX
lemma Tw:Y kv au 7:=V (F (F (H c6))) Tu
lemma wY:Y 369188864 aj 4:=V (I (I (F c6))) x7
lemma lS:a6 ad0 1140850693 ad2 65535 32 32 5 [] Mp ah=true:=by decide +kernel
lemma wZ:Y ad0 ah 5:=b9 (H (G i8)) (E s0 a5) lS
lemma xA:Y 1597830 au 5:=V (G (I (F c6))) wZ
lemma lT:a6 233016 101928 131088 16383 32 32 5 [] Mq aq=true:=by decide +kernel
lemma xB:Y 233016 aq 5:=b9 (F (G i8)) (E X8 a5) lT
lemma xC:Y 108186 aj 5:=V (H (I (F c6))) xB
lemma Uc:Y 74898 aj 4:=V (F (I (F c6))) x4
set_option maxHeartbeats 0 in
lemma lU:a6 cg db da bx di ak8 11 [] Mr bk=true:=by decide +kernel
lemma xD:a1 cg bk 11 []:=b3 (I (H i8)) (E (a2 (I (G (F c6))) Tv) (E (a2 (I (G (F c6))) Tw) (E (J 3963 w8) (E (J 3963 z3) (E (a2 (G (G (F c6))) wY) (E (a2 (G (G (F c6))) T8) (E (a2 (G (G (F c6))) x4) (E (a2 (I (G (F c6))) xA) (E (J 3963 S2) (E (J 3963 B3) (E (a2 (G (G (F c6))) xC) (E (a2 (G (G (F c6))) Vw) (E (a2 (G (G (F c6))) Uc) a5))))))))))))) lU
lemma xE:Y js au 6:=V (H (G (F c6))) n2
lemma lV:a6 mf 33623202 vz cp 32 32 7 [] Ms au=true:=by decide +kernel
lemma Tx:Y mf au 7:=b9 (G (H i8)) (E xE a5) lV
lemma xF:Y iw ak 7:=V (F (G (F c6))) Tx
lemma lW:a6 vw 68641 ag4 cp 32 33 7 [] Mt ar=true:=by decide +kernel
lemma Dk:Y vw ar 7:=b9 (H (H i8)) (E G8 a5) lW
lemma xG:Y ra bd 7:=V (I (H (F c6))) Dk
lemma xH:Y oz ak 7:=V (G (H (F c6))) M9
lemma u6:a4 gk 8:=a7 (V (H (H (F c6))) (Z F7))
lemma N4:a4 tm 6:=a7 (V (F (H (F c6))) (Z Cw))
lemma lX:a6 af7 104942758 815407376 bz ei 0x238628a2 10 [] Mu bd=true:=by decide +kernel
lemma xI:Y af7 bd 10:=b9 (F (H i8)) (E (a2 (I (H (H b7))) xF) (E xG (E (a2 (I (H (H b7))) xH) (E (J 3959 u6) (E (J 3959 N4) a5))))) lX
lemma lY:a6 cg db da bx 32 32 11 [cm] Mv bd=true:=by decide +kernel
lemma xJ:a1 cg bd 11 [cm]:=b3 (I (F i8)) (E xI a5) lY
lemma lZ:a6 ah7 234997376 ai8 0x7ffffff 32 32 8 [] Mw ax=true:=by decide +kernel
lemma xK:Y ah7 ax 8:=b9 (G (F i8)) (E Xo a5) lZ
lemma xL:Y 124830 bp 8:=V (I (F (F c6))) xK
lemma mA:a6 cg db da bx 32 34 11 [cm,ce] Mx bp=true:=by decide +kernel
lemma xM:a1 cg bp 11 [cm,ce]:=b3 (H (F i8)) (E xL a5) mA
lemma mB:a6 cg db da bx 32 35 11 [63,cm,ce] My az=true:=by decide +kernel
lemma xN:a1 cg az 11 [63,cm,ce]:=b3 (F (F i8)) (E V6 a5) mB
lemma mC:a6 cg db da bx 32 34 11 [63,4032,cm,ce] Mz be=true:=by decide +kernel
lemma xO:a1 cg be 11 [63,4032,cm,ce]:=b3 (I (I i9)) (E (a2 (H (H (H c1))) P3) a5) mC
lemma q0:a4 jw 6:=a7 (V (G (F (F c6))) (Z n0))
lemma Ty:a4 mb 6:=a7 (V (H (F (F c6))) (Z q0))
lemma Tz:a4 af8 6:=a7 (V (F (F (F c6))) (Z J2))
lemma B8:a4 oi 6:=a7 (V (I (I (I c9))) (Z l3))
lemma Wa:a4 ah9 4:=a7 (V (G (I (I c9))) (Z M5))
lemma O7:a4 ad5 4:=a7 (V (H (I (I c9))) (Z M5))
lemma dK:a6 fw aj5 ag7 cn di al3 8 [] Hl au=true:=by decide +kernel
lemma fT:a1 fw au 8 []:=b3 (G (I i9)) (E (J 4091 B3) (E (J 4091 K7) (E (J 4091 o5) (E (J 4091 A5) (E (J 4091 E6) (E (J 4091 E5) (E (J 4091 V7) (E (J 4091 Ty) (E (J 4091 Tz) (E (J 4091 B8) (E (J 4091 Wa) (E (J 4091 O7) (E Tv a5))))))))))))) dK
lemma dL:a6 fw aj5 ag7 cn co 0x8e38618618a28a28a2 8 [cm] Hm N=true:=by decide +kernel
lemma fU:a1 fw N 8 [cm]:=b3 (H (I i9)) (E (Z B3) (E (Z K7) (E (Z o5) (E (Z A5) (E (Z E6) (E (Z E5) (E (Z V7) (E (Z Ty) (E (Z Tz) (E (Z B8) (E (Z Wa) (E (Z O7) a5)))))))))))) dL
lemma fV:a1 fw N 8 []:=b6 cm (I (H (I c5))) fT (b5 (F (I (I c9))) fU)
lemma u7:a4 fw 8:=a7 (e6 fV)
lemma B9:a4 ob 8:=a7 (V (I (G (I c9))) (Z u6))
lemma xP:a4 ue 6:=a7 (V (G (G (I c9))) (Z n0))
lemma q3i:a4 494260224 6:=a7 (V (H (G (I c9))) (Z Cw))
lemma mD:a6 oq ai9 ai4 bR cu 0x8648618a28a0 8 [] Na N=true:=by decide +kernel
lemma Ua:a4 oq 8:=f7 (F (I i9)) (E De (E Ri (E M4 (E z8 (E J3 (E xP (E Sy (E q3i a5)))))))) mD
lemma Ub:a4 zm 8:=a7 (V (F (G (I c9))) (Z Ua))
lemma G2:a4 jn 8:=a7 (V (I (H (I c9))) (Z Ub))
lemma Dl:a4 yg 8:=a7 (V (G (H (I c9))) (Z G2))
lemma xQ:Y 4719762 aj 4:=V (H (H (I c9))) x4
set_option maxHeartbeats 0 in
lemma mE:a6 cg db da bx cl 0x9a69a68a28a28a2 11 [63,4032,cm,ce,cf] Nb aj=true:=by decide +kernel
lemma xR:a1 cg aj 11 [63,4032,cm,ce,cf]:=b3 (I (G i9)) (E (J 3967 w8) (E (J 3967 z3) (E (J 3967 u6) (E (J 3967 u7) (E (J 3967 B9) (E (J 3967 Dl) (E T8 (E Uc (E x4 (E xQ a5)))))))))) mE
lemma xS:a1 cg aj 11 [63,4032,cm,ce]:=b6 cf (F (H (I c9))) xO (b5 (I (F (I c9))) xR)
lemma xT:a1 cg aj 11 [63,cm,ce]:=b6 4032 (H (H (H b8))) xN (b5 (G (F (I c9))) xS)
lemma xU:a1 cg aj 11 [cm,ce]:=b6 63 (I (F (H b8))) xM (b5 (H (F (I c9))) xT)
lemma xV:a1 cg aj 11 [cm]:=b6 ce (I (H (H b8))) xJ (b5 (F (F (I c9))) xU)
lemma xW:a1 cg aj 11 []:=b6 cm (H (F (H b8))) xD (b5 (F (I (I c9))) xV)
lemma q34:Y 218104640 ay 3:=V (I (I (G c9))) Br
lemma mF:a6 ip 201328141 wp cp el 0x9238e3 8 [] Nc ay=true:=by decide +kernel
lemma xX:Y ip ay 8:=b9 (G (G i9)) (E (a2 (F (G (F b8))) Rq) (E (a2 (F (G (F b8))) Bt) (E (a2 (F (G (F b8))) w9) (E q34 a5)))) mF
lemma xY:Y dr bl 8:=V (G (I (G c9))) xX
lemma mG:a6 nh 9831451307 37060870208 mo 32 32 9 [] Nd bl=true:=by decide +kernel
lemma xZ:Y nh bl 9:=b9 (H (G i9)) (E xY a5) mG
lemma yA:Y oc bu 9:=V (H (I (G c9))) xZ
lemma mH:a6 cg db da bx 32 33 11 [bL] Nf bu=true:=by decide +kernel
lemma yB:a1 cg bu 11 [bL]:=b3 (F (G i9)) (E yA a5) mH
lemma yC:Y vr ak 6:=V (F (I (G c9))) n2
lemma Dm:Y yk aF 5:=V (I (G (G c9))) G8
lemma mI:a6 zg 8824864768 41339199488 dz 0 0 5 [] Ng ar=true:=by decide +kernel
lemma yD:Y zg ar 5:=b9 (I (H i9)) a5 mI
lemma yE:Y py aF 5:=V (G (G (G c9))) yD
lemma mJ:a6 ah0 wq 549069056 ch gp 0x228a2 8 [] Nh aF=true:=by decide +kernel
lemma yF:Y ah0 aF 8:=b9 (G (H i9)) (E Dm (E Eq (E yE a5))) mJ
lemma mK:a6 cg db da bx el 0x9628a4 11 [cm,bL] Ni aF=true:=by decide +kernel
lemma yG:a1 cg aF 11 [cm,bL]:=b3 (H (H i9)) (E (a2 (I (I (I b7))) yC) (E yF (E (J 3575 w8) (E Dm a5)))) mK
lemma mL:a6 cg db da bx 32 33 11 [cm,ce,bL] Nj bv=true:=by decide +kernel
lemma yH:a1 cg bv 11 [cm,ce,bL]:=b3 (F (H i9)) (E (a2 (H (G (G c9))) Xm) a5) mL
lemma Ug:Y jo ag 7:=V (F (G (G c9))) Dn
lemma mN:a6 ae3 201444908 805437712 mo dd wz 9 [] Nl ag=true:=by decide +kernel
lemma yI:Y ae3 ag 9:=b9 (I (F i9)) (E N0 (E Ug (E Uh (E Bt (E Ue (E w9 (E Uf a5))))))) mN
lemma mO:a6 cg db da bx 32 33 11 [63,cm,ce,bL] Nm ay=true:=by decide +kernel
lemma yJ:a1 cg ay 11 [63,cm,ce,bL]:=b3 (G (F i9)) (E (a2 (F (G (F b8))) yI) a5) mO
lemma mP:a6 cg db da bx 32 33 11 [63,4032,cm,ce,bL] Nn aN=true:=by decide +kernel
lemma yK:a1 cg aN 11 [63,4032,cm,ce,bL]:=b3 (H (F i9)) (E (a2 (H (G (I b2))) Eu) a5) mP
lemma Do:Y kv ai 7:=V (I (H (G c9))) K5
lemma V8:a4 xp 6:=a7 (V (G (H (G c9))) (Z t7))
lemma Ui:a4 6923930 6:=a7 (V (H (H (G c9))) (Z V8))
lemma dI:a6 mx aj0 ag6 de ct 0x208618a28a28a0 9 [] Hj ag=true:=by decide +kernel
lemma fQ:a1 mx ag 9 []:=b3 (F (F i9)) (E (J 4093 B9) (E (J 4093 Ui) (E (J 4093 V8) (E (J 4093 L1) (E (J 4093 K9) (E (J 4093 t7) (E (J 4093 Dp) (E (J 4093 N7) (E Tt a5))))))))) dI
lemma dJ:a6 mx aj0 ag6 de cu 0x8618a28a28a0 9 [4032] Hk N=true:=by decide +kernel
lemma fR:a1 mx N 9 [4032]:=b3 (I (I j0)) (E (Z B9) (E (Z Ui) (E (Z V8) (E (Z L1) (E (Z K9) (E (Z t7) (E (Z Dp) (E (Z N7) a5)))))))) dJ
lemma fS:a1 mx N 9 []:=b6 4032 (H (I (H b8))) fQ (b5 (F (I (H b8))) fR)
lemma Uj:a4 mx 9:=a7 (e6 fS)
lemma Uk:Y fq ai 4:=V (F (H (G c9))) w9
lemma Ul:Y gm ai 4:=V (I (F (G c9))) P4
set_option maxHeartbeats 0 in
lemma mR:a6 cg db da bx cu 0x9269a18a28a3 11 [63,4032,cm,ce,cf,bL] Np ai=true:=by decide +kernel
lemma yM:a1 cg ai 11 [63,4032,cm,ce,cf,bL]:=b3 (G (I j0)) (E Do (E (J 3583 z3) (E (J 3583 t8) (E (J 3583 G2) (E (J 3583 Uj) (E Uk (E Ul (E (J 3583 l3) a5)))))))) mR
lemma yN:a1 cg ai 11 [63,4032,cm,ce,bL]:=b6 cf (I (H (H c6))) yK (b5 (G (F (G c9))) yM)
lemma yO:a1 cg ai 11 [63,cm,ce,bL]:=b6 4032 (H (G (H c6))) yJ (b5 (H (F (G c9))) yN)
lemma yP:a1 cg ai 11 [cm,ce,bL]:=b6 63 (F (F (G c9))) yH (b5 (I (I (H c9))) yO)
lemma yQ:a1 cg ai 11 [cm,bL]:=b6 ce (G (I (H c9))) yG (b5 (H (I (H c9))) yP)
lemma yR:a1 cg ai 11 [bL]:=b6 cm (F (I (H c9))) yB (b5 (I (G (H c9))) yQ)
lemma yS:Y 920346624 bc 7:=V (G (G (H c9))) Dk
lemma N8:Y em al 7:=V (H (G (H c9))) Dq
lemma mS:a6 ae1 234999424 vy 0x3ffffffffffff 32 32 8 [] Nq al=true:=by decide +kernel
lemma yT:Y ae1 al 8:=b9 (H (I j0)) (E N8 a5) mS
lemma yU:Y rk aF 5:=V (F (G (H c9))) G8
lemma mT:a6 rl 205639168 816972032 bR gp 0x228a3 8 [] Nr aF=true:=by decide +kernel
lemma yV:Y rl aF 8:=b9 (F (I j0)) (E (a2 (G (I (I b7))) Uk) (E yU (E Dm a5))) mT
lemma yW:Y rl bc 8:=V (I (H (H c9))) yV
lemma mU:a6 af5 134319657 ag4 bR 32 32 8 [] Ns ar=true:=by decide +kernel
lemma yX:Y af5 ar 8:=b9 (I (G j0)) (E Dk a5) mU
lemma yY:Y il bc 8:=V (G (H (H c9))) yX
lemma Dr:Y xf al 4:=V (H (H (H c9))) Xi
lemma mV:a6 ae0 239193728 817504512 bz cu 0x9a4925861862 10 [] Nt bc=true:=by decide +kernel
lemma yZ:Y ae0 bc 10:=b9 (G (G j0)) (E yS (E (a2 (F (H (H c9))) yT) (E yW (E yY (E (a2 (F (H (H c9))) Dr) (E (J 2043 A5) (E (J 2043 E5) (E (J 2043 o6) a5)))))))) mV
lemma mW:a6 cg db da bx 32 32 11 [bL,ca] Nu bc=true:=by decide +kernel
lemma zA:a1 cg bc 11 [bL,ca]:=b3 (H (G j0)) (E yZ a5) mW
lemma N9:Y mh al 4:=V (I (F (H c9))) J4
lemma O0:a4 te 5:=a7 (V (G (F (H c9))) (Z L8))
lemma mX:a6 im 71306276 814743824 dz el 0x8a38e1 8 [] Nv ar=true:=by decide +kernel
lemma W1:Y im ar 8:=b9 (F (G j0)) (E (a2 (G (H (G a8))) Y0) (E (a2 (G (H (G a8))) G6) (E (a2 (F (I (I a8))) N9) (E (J 2031 O0) a5)))) mX
lemma zB:Y im bg 8:=V (H (F (H c9))) W1
lemma mY:a6 jn 205524524 816840976 bR 32 32 9 [] Nw bg=true:=by decide +kernel
lemma zC:Y jn bg 9:=b9 (I (H j0)) (E zB a5) mY
lemma mZ:a6 cg db da bx 32 33 11 [cm,bL,ca] Nx bg=true:=by decide +kernel
lemma zD:a1 cg bg 11 [cm,bL,ca]:=b3 (G (H j0)) (E zC a5) mZ
lemma nA:a6 cg db da bx 32 34 11 [cm,ce,bL,ca] Ny bs=true:=by decide +kernel
lemma zE:a1 cg bs 11 [cm,ce,bL,ca]:=b3 (H (H j0)) (E (a2 (F (I (G c5))) N0) a5) nA
lemma nB:a6 cg db da bx 32 34 11 [4032,cm,ce,bL,ca] Nz ar=true:=by decide +kernel
lemma zF:a1 cg ar 11 [4032,cm,ce,bL,ca]:=b3 (F (H j0)) (E W1 a5) nB
lemma Ds:a4 im 7:=a7 (V (F (F (H c9))) (Z T3))
lemma pP:a6 cg db da bx co 0x9239659a68a28a28e3 11 [4032,cm,ce,cf,bL,ca] Qo bf=true:=by decide +kernel
lemma q41:a1 cg bf 11 [4032,cm,ce,cf,bL,ca]:=b3 (I (F j0)) (E (a2 (I (F (I b2))) N8) (E (J 2046 Ds) (E (J 2046 u6) (E (J 2046 u7) (E (J 2046 B9) (E (J 2046 t8) (E (a2 (I (F (I b2))) Dr) (E (a2 (I (F (I b2))) N9) (E (J 2046 C8) (E (J 2046 O0) (E (J 2046 N7) (E (a2 (G (F (I b2))) Y7) a5)))))))))))) pP
set_option maxHeartbeats 0 in
lemma pQ:a6 cg db da bx cw 0x239659a68a28a28e3 11 [63,4032,cm,ce,cf,bL,ca] Qp al=true:=by decide +kernel
lemma q42:a1 cg al 11 [63,4032,cm,ce,cf,bL,ca]:=b3 (G (F j0)) (E N8 (E (J 2047 Ds) (E (J 2047 u6) (E (J 2047 u7) (E (J 2047 B9) (E (J 2047 t8) (E Dr (E N9 (E (J 2047 C8) (E (J 2047 O0) (E (J 2047 N7) a5))))))))))) pQ
lemma zG:a1 cg al 11 [4032,cm,ce,cf,bL,ca]:=b6 63 (I (I (F c9))) q41 (b5 (G (I (F c9))) q42)
lemma zH:a1 cg al 11 [4032,cm,ce,bL,ca]:=b6 cf (H (I (F c9))) zF (b5 (F (I (F c9))) zG)
lemma zI:a1 cg al 11 [cm,ce,bL,ca]:=b6 4032 (F (G (G c5))) zE (b5 (I (G (F c9))) zH)
lemma zJ:a1 cg al 11 [cm,bL,ca]:=b6 ce (F (H (G c5))) zD (b5 (G (G (F c9))) zI)
lemma zK:a1 cg al 11 [bL,ca]:=b6 cm (G (H (G c5))) zA (b5 (H (G (F c9))) zJ)
lemma zL:Y my ao 8:=V (F (G (F c9))) v0
lemma nC:a6 ag9 wq 553791808 fl 2080 2080 8 [] Oa ag=true:=by decide +kernel
lemma zM:Y ag9 ag 8:=b9 (H (F j0)) (E Cq (E Dn a5)) nC
lemma Um:Y ah2 ao 8:=V (I (H (F c9))) zM
lemma nD:a6 cg db da bx ei 0x228a2922 11 [bL,ca,cj] Ob ao=true:=by decide +kernel
lemma zN:a1 cg ao 11 [bL,ca,cj]:=b3 (F (F j0)) (E zL (E O9 (E Um (E (J 3839 w8) (E (J 3839 u6) a5))))) nD
lemma nE:a6 cg db da bx 32 34 11 [bL,cb,ca,cj] Oc ag=true:=by decide +kernel
lemma zO:a1 cg ag 11 [bL,cb,ca,cj]:=b3 (I (I j1)) (E N0 a5) nE
lemma nF:a6 cg db da bx 32 34 11 [4032,bL,cb,ca,cj] Od ah=true:=by decide +kernel
lemma zP:a1 cg ah 11 [4032,bL,cb,ca,cj]:=b3 (G (I j1)) (E P3 a5) nF
lemma Un:Y oz aq 8:=V (G (H (F c9))) Xj
lemma nG:a6 cg db da bx 32 34 11 [4032,cf,bL,cb,ca,cj] Oe aq=true:=by decide +kernel
lemma zQ:a1 cg aq 11 [4032,cf,bL,cb,ca,cj]:=b3 (H (I j1)) (E Un a5) nG
lemma Ed:Y oz ap 8:=V (H (H (F c9))) v0
lemma oX:a6 cg db da bx fg ab1 11 [63,4032,cf,bL,cb,ca,cj] Pw ap=true:=by decide +kernel
lemma q3s:a1 cg ap 11 [63,4032,cf,bL,cb,ca,cj]:=b3 (F (I j1)) (E (J 3071 Dl) (E (J 3071 u7) (E (J 3071 z3) (E (J 3071 w8) (E (J 3071 G2) (E (J 3071 t8) (E (J 3071 B9) (E (J 3071 u6) (E (J 3071 o5) (E (J 3071 K7) (E (J 3071 X9) (E (J 3071 Bo) (E (J 3071 l3) (E (J 3071 N4) (E (J 3071 R9) (E (J 3071 o3) (E Ed a5))))))))))))))))) oX
set_option maxHeartbeats 0 in
lemma oY:a6 cg db da bx eh ae7 11 [63,4032,cf,bL,cb,ca,ci,cj] Px N=true:=by decide +kernel
lemma q3t:a1 cg N 11 [63,4032,cf,bL,cb,ca,ci,cj]:=b3 (I (G j1)) (E (Z Dl) (E (Z u7) (E (Z z3) (E (Z w8) (E (Z G2) (E (Z t8) (E (Z B9) (E (Z u6) (E (Z o5) (E (Z K7) (E (Z X9) (E (Z Bo) (E (Z l3) (E (Z N4) (E (Z R9) (E (Z o3) a5)))))))))))))))) oY
lemma zR:a1 cg N 11 [63,4032,cf,bL,cb,ca,cj]:=b6 ci (F (F (H c2))) q3s (b5 (F (H (F c9))) q3t)
lemma zS:a1 cg N 11 [4032,cf,bL,cb,ca,cj]:=b6 63 (I (F (F c9))) zQ (b5 (G (F (F c9))) zR)
lemma zT:a1 cg N 11 [4032,bL,cb,ca,cj]:=b6 cf (I (I (H b8))) zP (b5 (H (F (F c9))) zS)
lemma zU:a1 cg N 11 [bL,cb,ca,cj]:=b6 4032 (H (I (H b8))) zO (b5 (F (F (F c9))) zT)
lemma zV:a1 cg N 11 [bL,ca,cj]:=b6 cb (I (F (H c2))) zN (b5 (I (I (I d2))) zU)
lemma zW:a1 cg N 11 [bL,ca]:=b6 cj (F (G (I c4))) zK (b5 (G (I (I d2))) zV)
lemma zX:a1 cg N 11 [bL]:=b6 ca (F (H (H c4))) yR (b5 (I (H (G c1))) zW)
lemma zY:a1 cg N 11 []:=b6 bL (H (F (G b8))) xW (b5 (F (G (F a8))) zX)
lemma O1:a4 cg 11:=a7 (e6 zY)
lemma Uo:a4 zp 8:=a7 (V (H (I (I d2))) (Z u7))
lemma O2:a4 o4 8:=a7 (V (F (I (I d2))) (Z Uo))
lemma W2:a4 sl 8:=a7 (V (I (G (I d2))) (Z O2))
lemma W3:a4 ab3 8:=a7 (V (G (G (I d2))) (Z W2))
lemma Dt:a4 gx 8:=a7 (V (H (G (I d2))) (Z L6))
lemma W4:a4 xo 8:=a7 (V (F (G (I d2))) (Z W3))
lemma Du:a4 ur 6:=a7 (V (I (H (I d2))) (Z J2))
lemma Up:a4 237177 6:=a7 (V (G (H (I d2))) (Z Du))
lemma Ur:Y kd ai 7:=V (H (H (I d2))) Do
lemma dM:a6 gz ac1 zf cn cu 0x8618208628a4 8 [] Hn ai=true:=by decide +kernel
lemma fW:a1 gz ai 8 []:=b3 (G (G j1)) (E (J 3583 Xf) (E (J 3583 J0) (E (J 3583 F6) (E (J 3583 L2) (E (J 3583 M7) (E Ur (E (J 3583 Du) (E (J 3583 Up) a5)))))))) dM
lemma dN:a6 gz ac1 zf cn ei 0x21861860 8 [ca] Ho N=true:=by decide +kernel
lemma fX:a1 gz N 8 [ca]:=b3 (H (G j1)) (E (Z M7) (E (Z V9) (E (Z Du) (E (Z Up) (E (Z L2) a5))))) dN
lemma fY:a1 gz N 8 []:=b6 ca (F (H (H c4))) fW (b5 (G (H (F b7))) fX)
lemma W5:a4 gz 8:=a7 (e6 fY)
lemma Dv:a4 va 8:=a7 (V (F (H (I d2))) (Z W5))
lemma C0:a4 lw 6:=a7 (V (I (F (I d2))) (Z J2))
lemma Dw:a4 yp 6:=a7 (V (G (F (I d2))) (Z L1))
lemma C1:a4 lj 6:=a7 (V (H (F (I d2))) (Z C0))
lemma W6:a4 wd 6:=a7 (V (F (F (I d2))) (Z N5))
lemma G3:a4 nf 7:=a7 (V (I (I (G d2))) (Z N6))
lemma nH:a6 pb 9865005613 sf cn 0 0 6 [] Of N=true:=by decide +kernel
lemma W7:a4 pb 6:=f7 (F (G j1)) a5 nH
lemma qA:a6 gf ua se bz ct 0x238a18628a28a0 9 [] Qz ai=true:=by decide +kernel
lemma q4o:a1 gf ai 9 []:=b3 (I (H j1)) (E (J 3583 q7) (E (J 3583 C0) (E (J 3583 Dw) (E (J 3583 C1) (E (J 3583 W6) (E (J 3583 G3) (E (J 3583 W0) (E (J 3583 W7) (E Wc a5))))))))) qA
lemma eQ:a6 gf ua se bz ct 0x248a18628a28a0 9 [ca] Ir al=true:=by decide +kernel
lemma hJ:a1 gf al 9 [ca]:=b3 (G (H j1)) (E (J 2047 q7) (E (J 2047 C0) (E (J 2047 Dw) (E (J 2047 C1) (E (J 2047 W6) (E (J 2047 G3) (E (J 2047 W0) (E (J 2047 W7) (E N9 a5))))))))) eQ
lemma eR:a6 gf ua se bz cu 0x8a18628a28a0 9 [ca,cj] Is N=true:=by decide +kernel
lemma hO:a1 gf N 9 [ca,cj]:=b3 (H (H j1)) (E (Z q7) (E (Z C0) (E (Z Dw) (E (Z C1) (E (Z W6) (E (Z G3) (E (Z W0) (E (Z W7) a5)))))))) eR
lemma q4p:a1 gf N 9 [ca]:=b6 cj (F (G (I c4))) hJ (b5 (G (I (G d2))) hO)
lemma q4q:a1 gf N 9 []:=b6 ca (F (H (H c4))) q4o (b5 (G (H (F b7))) q4p)
lemma zZ:a4 gf 9:=a7 (e6 q4q)
lemma C2:a4 li 9:=a7 (V (H (I (G d2))) (Z zZ))
lemma O3:a4 pf 5:=a7 (V (F (I (G d2))) (Z z7))
lemma Dx:a4 ng 6:=a7 (V (I (G (G d2))) (Z w7))
lemma Dy:a4 uu 6:=a7 (V (G (G (G d2))) (Z w7))
lemma pK:a6 fj uc ru cc dg xh 11 [] Qj ak=true:=by decide +kernel
lemma q3P:a1 fj ak 11 []:=b3 (F (H j1)) (E (J 4087 q8) (E (J 4087 t8) (E (J 4087 L6) (E (J 4087 L5) (E (J 4087 W2) (E (J 4087 W3) (E (J 4087 O2) (E (J 4087 L3) (E (J 4087 Dt) (E (J 4087 W4) (E (J 4087 Dv) (E (J 4087 W5) (E (J 4087 C2) (E (J 4087 O3) (E (J 4087 B4) (E (J 4087 z7) (E (J 4087 Dx) (E (J 4087 Dy) (E (J 4087 C1) (E Uv (E Tj a5))))))))))))))))))))) pK
lemma eO:a6 fj uc ru cc fm xt 11 [ce] Ip ai=true:=by decide +kernel
lemma hH:a1 fj ai 11 [ce]:=b3 (I (F j1)) (E (J 3583 q8) (E (J 3583 t8) (E (J 3583 L6) (E (J 3583 L5) (E (J 3583 W2) (E (J 3583 W3) (E (J 3583 O2) (E (J 3583 L3) (E (J 3583 Dt) (E (J 3583 W4) (E (J 3583 Dv) (E (J 3583 W5) (E (J 3583 C2) (E (J 3583 O3) (E (J 3583 B4) (E (J 3583 z7) (E (J 3583 Dx) (E (J 3583 Dy) (E (J 3583 C1) (E N3 a5)))))))))))))))))))) eO
lemma eP:a6 fj uc ru cc jq yd 11 [ce,ca] Iq N=true:=by decide +kernel
lemma hI:a1 fj N 11 [ce,ca]:=b3 (G (F j1)) (E (Z q8) (E (Z t8) (E (Z L6) (E (Z L5) (E (Z W2) (E (Z W3) (E (Z O2) (E (Z L3) (E (Z Dt) (E (Z W4) (E (Z Dv) (E (Z W5) (E (Z C2) (E (Z O3) (E (Z B4) (E (Z z7) (E (Z Dx) (E (Z Dy) (E (Z C1) a5))))))))))))))))))) eP
lemma q3Q:a1 fj N 11 [ce]:=b6 ca (F (H (H c4))) hH (b5 (H (G (G d2))) hI)
lemma q3R:a1 fj N 11 []:=b6 ce (H (F (I c1))) q3P (b5 (F (H (I c5))) q3Q)
lemma Dz:a4 fj 11:=a7 (e6 q3R)
lemma qa:Y 28991139867 ai 7:=V (F (G (G d2))) K5
lemma qb:Y sn ai 7:=V (I (H (G d2))) K4
lemma Us:Y ip ai 7:=V (G (H (G d2))) K5
abbrev Jj:=f5 a9 cx Og ai
abbrev iM:=i3 a9 cx df bw fu
abbrev qI:List d8:=[⟨0,Nat.sub af1 (d3 Jj),Jj⟩]
set_option maxHeartbeats 0 in
lemma nI:qI.all (iM 14)=true:=by decide +kernel
lemma qc:a1 a9 ai 14 ai:=m3 (H (F j1)) (E Y5 (E Dg (E wS (E wT (E (J 3583 O1) (E (J 3583 u5) (E (J 3583 Dz) (E Uq (E Ea (E W8 (E qa (E qb (E Ur (E Us (E Do a5))))))))))))))) nI
lemma Ut:Y dp bg 10:=V (H (H (G d2))) Xc
lemma qd:Y mz bc 10:=V (F (H (G d2))) Ut
lemma qe:a1 a9 bc 14 bc:=e9 e7 f0 (I (F (G d2))) qd
lemma qf:a1 a9 bg 14 bg:=e9 e7 f0 (G (F (G d2))) Ut
lemma qg:a1 a9 bf 14 bf:=e9 e7 f0 (H (F (G d2))) Bs
lemma qh:Y lg bs 10:=V (F (F (G d2))) Bs
lemma qi:a1 a9 bs 14 bs:=e9 e7 f0 (I (I (H d2))) qh
set_option maxHeartbeats 0 in
lemma nJ:a6 ez 71568421 ag2 ch dd 0x24925961862 10 [] Oh ar=true:=by decide +kernel
lemma W9:Y ez ar 10:=b9 (F (F j1)) (E Uu (E W1 (E Y6 (E (a2 (F (I (I a8))) N9) (E (a2 (F (I (I a8))) Z0) (E (J 2031 O0) (E G8 a5))))))) nJ
lemma qj:Y dj bt 10:=V (G (I (H d2))) W9
lemma qk:a1 a9 bt 14 bt:=e9 e7 f0 (H (I (H d2))) qj
lemma ql:a1 a9 ar 14 ar:=e9 e7 f0 (F (I (H d2))) W9
lemma nO:a6 zi 1174407335 zj bR 32 32 9 [] Om an=true:=by decide +kernel
lemma qy:Y zi an 9:=b9 (I (I j2)) (E U3 a5) nO
lemma qz:Y ll aw 9:=V (I (G (H d2))) qy
lemma q10:Y ek aw 6:=V (G (G (H d2))) q2
lemma q11:Y ue aw 7:=V (H (G (H d2))) Tx
lemma q12:Y ab4 aw 4:=V (F (G (H d2))) G9
lemma q13:Y fv aw 4:=V (I (H (H d2))) J4
lemma q14:Y pm aw 4:=V (G (H (H d2))) Bp
lemma nP:a6 ac7 aj7 ac8 65535 32 32 5 [] On ag=true:=by decide +kernel
lemma q15:Y ac7 ag 5:=b9 (G (I j2)) (E k7 a5) nP
lemma q16:Y 7604032 aw 5:=V (H (H (H d2))) q15
lemma nQ:a6 dk jk ij bz dd 0x249659628e0 10 [] Oo aw=true:=by decide +kernel
lemma q17:a1 dk aw 10 []:=b3 (H (I j2)) (E qz (E q10 (E q11 (E q12 (E q13 (E q14 (E q16 a5))))))) nQ
lemma nR:a6 dk jk ij bz 2080 2145 10 [ck] Op ai=true:=by decide +kernel
lemma q18:a1 dk ai 10 [ck]:=b3 (F (I j2)) (E Dg (E Y5 a5)) nR
lemma C3:a4 oy 6:=a7 (V (F (H (H d2))) (Z q0))
lemma Vx:Y tp ag 4:=V (I (F (H d2))) M1
lemma pX:a6 ou aj4 ai6 bR di al2 9 [] Qw az=true:=by decide +kernel
lemma q4i:a1 ou az 9 []:=b3 (I (G j2)) (E (a2 (G (G (F a8))) n2) (E (a2 (G (G (F a8))) z6) (E (J 3965 x1) (E (a2 (G (G (F a8))) q6) (E (a2 (G (G (F a8))) B2) (E (a2 (G (G (F a8))) F3) (E (a2 (G (G (F a8))) A3) (E (a2 (G (G (F a8))) p8) (E (J 3965 u3) (E (J 3965 C3) (E (a2 (G (G (F a8))) Vx) (E (J 3965 M8) (E (a2 (H (H (I c2))) v0) a5))))))))))))) pX
set_option maxHeartbeats 0 in
lemma pY:a6 ou aj4 ai6 bR co 0x8e48a3924924921862 9 [bL] Qx ag=true:=by decide +kernel
lemma q4j:a1 ou ag 9 [bL]:=b3 (G (G j2)) (E n2 (E z6 (E (J 4093 x1) (E q6 (E B2 (E F3 (E A3 (E p8 (E (J 4093 u3) (E (J 4093 C3) (E Vx (E (J 4093 M8) a5)))))))))))) pY
lemma q4k:a1 ou ag 9 []:=b6 bL (H (G (F a8))) q4i (b5 (F (G (F a8))) q4j)
lemma q19:Y ou ag 9:=e6 q4k
lemma Uz:Y ie ap 9:=V (G (F (H d2))) q19
lemma q1a:Y ed ap 9:=V (H (F (H d2))) Sl
lemma nS:a6 dk jk ij bz 2080 2080 10 [ck,ca] Oq ap=true:=by decide +kernel
lemma q1b:a1 dk ap 10 [ck,ca]:=b3 (H (G j2)) (E Uz (E q1a a5)) nS
lemma q1c:Y sy ao 9:=V (F (F (H d2))) Ry
lemma nT:a6 dk jk ij bz 32 32 10 [ck,ca,ci] Os ao=true:=by decide +kernel
lemma q1d:a1 dk ao 10 [ck,ca,ci]:=b3 (F (G j2)) (E q1c a5) nT
lemma q2V:a4 31138633536 6:=a7 (V (I (I (F d2))) (Z V9))
lemma q2W:a4 30541987840 6:=a7 (V (G (I (F d2))) (Z q2V))
set_option maxHeartbeats 0 in
lemma nU:a6 dk jk ij bz cw 0x239249249248618a0 10 [ck,cb,ca,ci] Ot N=true:=by decide +kernel
lemma q1e:a1 dk N 10 [ck,cb,ca,ci]:=b3 (I (H j2)) (E (Z G0) (E (Z A0) (E (Z L5) (E (Z Ua) (E (Z U1) (E (Z B4) (E (Z Rs) (E (Z z8) (E (Z z9) (E (Z C4) (E (Z q2W) a5))))))))))) nU
lemma q1f:a1 dk N 10 [ck,ca,ci]:=b6 cb (I (F (H c2))) q1d (b5 (H (I (F d2))) q1e)
lemma q1g:a1 dk N 10 [ck,ca]:=b6 ci (F (F (H c2))) q1b (b5 (F (I (F d2))) q1f)
lemma q1h:a1 dk N 10 [ck]:=b6 ca (F (H (H c4))) q18 (b5 (I (G (F d2))) q1g)
lemma q1i:a1 dk N 10 []:=b6 ck (G (I (F c2))) q17 (b5 (H (I (F c2))) q1h)
lemma q1j:a4 dk 10:=a7 (e6 q1i)
lemma Eb:a4 vb 10:=a7 (V (G (G (F d2))) (Z q1j))
lemma Va:a4 ae2 10:=a7 (V (H (G (F d2))) (Z Eb))
lemma q1k:Y 64440487740 al 10:=V (F (G (F d2))) Rk
lemma nV:a6 du lx kf de 2080 2145 10 [] Ou an=true:=by decide +kernel
lemma q1l:Y du an 10:=b9 (G (H j2)) (E S5 (E U3 a5)) nV
lemma q1m:a1 du bt 10 []:=p5 [] (a2 (I (H (F d2))) q1l)
lemma nW:a6 du lx kf de 32 33 10 [cd] Ov bs=true:=by decide +kernel
lemma q1n:a1 du bs 10 [cd]:=b3 (H (H j2)) (E (a2 (F (I (G c5))) Y4) a5) nW
lemma nX:a6 fc 1174407296 zj cp 32 32 8 [] Ow ar=true:=by decide +kernel
lemma q1o:Y fc ar 8:=b9 (F (H j2)) (E H5 a5) nX
lemma nY:a6 du lx kf de 32 33 10 [4032,cd] Ox ar=true:=by decide +kernel
lemma q1p:a1 du ar 10 [4032,cd]:=b3 (I (F j2)) (E q1o a5) nY
lemma q1q:Y ib bc 7:=V (G (H (F d2))) H5
lemma nZ:a6 du lx kf de 32 34 10 [4032,cf,cd] Oy bc=true:=by decide +kernel
lemma q1r:a1 du bc 10 [4032,cf,cd]:=b3 (G (F j2)) (E q1q a5) nZ
lemma q1s:a4 57797729600 8:=a7 (V (H (H (F d2))) (Z u4))
lemma q1t:Y rj al 4:=V (F (H (F d2))) G9
set_option maxHeartbeats 0 in
lemma oA:a6 du lx kf de ct 0x24925965961862 10 [4032,cm,cf,cd] Oz al=true:=by decide +kernel
lemma q1u:a1 du al 10 [4032,cm,cf,cd]:=b3 (H (F j2)) (E N8 (E (J 2047 q1s) (E (J 2047 u4) (E Vb (E q1t (E Z0 (E Ec (E (J 2047 F6) (E (J 2047 h5) a5))))))))) oA
lemma q1v:a1 du al 10 [4032,cf,cd]:=b6 cm (G (H (G c5))) q1r (b5 (I (F (F d2))) q1u)
lemma q1w:a1 du al 10 [4032,cd]:=b6 cf (H (I (F c9))) q1p (b5 (G (F (F d2))) q1v)
lemma q1x:a1 du al 10 [cd]:=b6 4032 (F (G (G c5))) q1n (b5 (H (F (F d2))) q1w)
lemma q1y:a1 du al 10 []:=b6 cd (G (G (G c5))) q1m (b5 (G (I (F b8))) q1x)
lemma q1z:Y du al 10:=e6 q1y
lemma q1A:Y 15175737 al 7:=V (F (F (F d2))) Db
lemma q1B:Y vf al 7:=V (I (I (I d0))) M9
lemma q1C:Y 855850227 al 8:=V (G (I (I d0))) X0
lemma q3j:a4 62174527488 6:=a7 (V (H (I (I d0))) (Z w7))
lemma oB:a6 yu 9802354176 52372176960 ch el 0x8618a0 8 [] Pa ah=true:=by decide +kernel
lemma q1D:Y yu ah 8:=b9 (F (F j2)) (E Da (E (J 4079 p6) (E (J 4079 Bk) (E (J 4079 q3j) a5)))) oB
lemma q1E:Y 903303221 al 8:=V (F (I (I d0))) q1D
lemma q1F:Y gw al 8:=V (I (G (I d0))) Rh
lemma q2L:a4 vr 5:=a7 (V (G (G (I d0))) (Z K1))
abbrev Jk:=f5 a9 cx Pb al
abbrev iN:=i3 a9 cx df bw dg
abbrev Bd:List d8:=[⟨0,Nat.sub xg (d3 Jk),Jk⟩]
abbrev y8:=Bd.flatMap (fun s=>m6 a9 bw dg 13 (true,s))
abbrev I8:=Ar a9 cx df bw dg 13
abbrev Aq:=Ar a9 cx df bw dg 12
abbrev Ao:=(y8.take 1).flatMap (m6 a9 bw dg 12)
set_option maxHeartbeats 0 in
lemma aS:(Ao.take 10).all (Aq)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aT:(Ao.drop 10).all (Aq)=true:=by decide +kernel
lemma bG:Ao.all (Aq)=true:=H4 aS aT
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM:(y8.take 1).all (I8)=true:=Fd a9 cx df bw dg 10 (y8.take 1) (by decide +kernel) bG
set_option maxHeartbeats 0 in
lemma cN:((y8.drop 1).take 6).all (I8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cO:((y8.drop 7).take 3).all (I8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cP:(y8.drop 10).all (I8)=true:=by decide +kernel
lemma fE:y8.all (I8)=true:=H4 cM (C9 cN (C9 cO cP))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oC:Bd.all (iN 14)=true:=Fj a9 cx df bw dg 11 Bd (by decide +kernel) fE
lemma q1G:a1 a9 al 14 al:=m3 (I (I j3)) (E (J 2047 q8) (E Uy (E Ux (E (J 2047 Va) (E q1k (E q1z (E (J 2047 u5) (E q1A (E q1B (E (J 2047 M7) (E N8 (E q1C (E q1E (E X0 (E (J 2047 U7) (E (J 2047 B6) (E q1F (E (J 2047 O0) (E (J 2047 q2L) (E J4 (E Ec a5))))))))))))))))))))) oC
lemma q1H:Y 31146233856 (B 3067) 9:=V (H (G (I d0))) z4
lemma q1I:a1 a9 (B 3067) 14 (B 3067):=e9 e7 f0 (F (G (I d0))) q1H
lemma q1J:a1 a9 (B 3063) 14 (B 3063):=e9 e7 f0 (I (H (I d0))) (a2 (G (H (I d0))) N2)
lemma oD:a6 ml 138675712 287309888 iv 2080 2210 7 [] Pc aF=true:=by decide +kernel
lemma q1K:Y ml aF 7:=b9 (G (I j3)) (E (a2 (G (I (I b7))) P1) (E (a2 (G (I (I b7))) Ul) a5)) oD
lemma Vc:Y ek bn 7:=V (H (H (I d0))) q1K
lemma Vd:Y nq bn 7:=V (F (H (I d0))) Vc
lemma q1L:Y ug bq 7:=V (I (F (I d0))) Vd
lemma q1M:Y 13844532 bq 7:=V (G (F (I d0))) Vd
lemma q1N:Y 851968050 ap 6:=V (H (F (I d0))) O9
lemma q1O:Y js ap 6:=V (F (F (I d0))) O9
lemma oE:a6 ah3 67127332 ah6 32767 32 32 5 [] Pd ag=true:=by decide +kernel
lemma q1P:Y ah3 ag 5:=b9 (H (I j3)) (E M1 a5) oE
lemma q1Q:Y 221238 ap 5:=V (I (I (G d0))) q1P
lemma q3k:Y 805503024 aq 4:=V (G (I (G d0))) P2
lemma oF:a6 gk 104939558 815407120 ch ea 0x9648e38a2 10 [] Pe bq=true:=by decide +kernel
lemma Ve:Y gk bq 10:=b9 (F (I j3)) (E q1L (E q1M (E (a2 (H (I (G d0))) q1N) (E (a2 (H (I (G d0))) q1O) (E (a2 (H (I (G d0))) q1Q) (E (a2 (F (I (G d0))) q3k) a5)))))) oF
lemma q1R:a1 a9 bq 14 bq:=e9 e7 f0 (I (G (G d0))) Ve
lemma q1S:a1 a9 bj 14 bj:=e9 e7 f0 (G (G (G d0))) Vf
lemma q1T:a1 a9 (B 3039) 14 (B 3039):=e9 e7 f0 (H (G (G d0))) (a2 (F (G (G d0))) F1)
lemma q1U:Y jv br 7:=V (I (H (G d0))) Vc
lemma q1V:Y 22900901184 br 7:=V (G (H (G d0))) H5
lemma q1W:Y lu br 8:=V (H (H (G d0))) W1
lemma oG:a6 km ad7 zw bR el 0x8e18a2 10 [] Pf br=true:=by decide +kernel
lemma q1X:Y km br 10:=b9 (I (G j3)) (E q1U (E q1V (E q1W (E (a2 (F (H (G d0))) O8) a5)))) oG
lemma q1Y:a1 a9 br 14 br:=e9 e7 f0 (I (F (G d0))) q1X
lemma q1Z:Y gl ap 9:=V (G (F (G d0))) J9
abbrev Jl:=f5 a9 cx Pg ap
abbrev iO:=i3 a9 cx df bw ea
abbrev qJ:List d8:=[⟨0,Nat.sub 0x964925965 (d3 Jl),Jl⟩]
lemma oH:qJ.all (iO 14)=true:=by decide +kernel
lemma q20:a1 a9 ap 14 ap:=m3 (G (G j3)) (E Sb (E Vg (E Ed (E q1Z (E Uz (E (J 3071 u7) a5)))))) oH
lemma q21:Y cr bn 10:=V (H (F (G d0))) W9
lemma q22:a1 a9 bn 14 bn:=e9 e7 f0 (F (F (G d0))) q21
lemma q23:a1 a9 (B 4023) 14 (B 4023):=e9 e7 f0 (I (I (H d0))) (a2 (G (I (H d0))) N2)
lemma q24:Y 20406076627 (B 4030) 9:=V (H (I (H d0))) z4
lemma q25:a1 a9 (B 4030) 14 (B 4030):=e9 e7 f0 (F (I (H d0))) q24
lemma q26:Y cr (B 4029) 10:=V (I (G (H d0))) W9
lemma q27:a1 a9 (B 4029) 14 (B 4029):=e9 e7 f0 (G (G (H d0))) q26
lemma q28:a1 a9 (B 3999) 14 (B 3999):=e9 e7 f0 (H (G (H d0))) (a2 (F (G (H d0))) F1)
lemma q29:Y kr (B 4015) 10:=V (I (H (H d0))) Ve
lemma q2a:a1 a9 (B 4015) 14 (B 4015):=e9 e7 f0 (G (H (H d0))) q29
lemma q2b:Y 11983680 aw 8:=V (H (H (H d0))) Ee
abbrev Jm:=f5 a9 cx Ph aw
abbrev iP:=i3 a9 cx df bw ei
abbrev qK:List d8:=[⟨0,Nat.sub 0x23925965 (d3 Jm),Jm⟩]
lemma oI:qK.all (iP 14)=true:=by decide +kernel
lemma q2c:a1 a9 aw 14 aw:=m3 (H (G j3)) (E q2b (E Ee (E Rz (E (J 4031 N1) (E (J 4031 Eb) a5))))) oI
lemma q2d:Y pj au 8:=V (F (H (H d0))) S8
lemma pD:a6 uf 4539527 1585488 bR cw 0x208e4924924924921 9 [] Qc bj=true:=by decide +kernel
lemma q3D:a1 uf bj 9 []:=b3 (F (G j3)) (E (a2 (H (I (F b2))) M9) (E (a2 (H (I (F b2))) p8) (E (a2 (H (I (F b2))) B2) (E (a2 (H (I (F b2))) F3) (E (a2 (H (I (F b2))) q1) (E (a2 (H (I (F b2))) t9) (E (a2 (H (I (F b2))) J8) (E (a2 (H (I (F b2))) A3) (E (a2 (H (I (F b2))) q6) (E (a2 (H (I (F b2))) E9) (E (a2 (G (F (F b2))) Ed) a5))))))))))) pD
set_option maxHeartbeats 0 in
lemma pE:a6 uf 4539527 1585488 bR cl 0x8e4924924924921 9 [ci] Qd ag=true:=by decide +kernel
lemma q3E:a1 uf ag 9 [ci]:=b3 (I (H j3)) (E M9 (E p8 (E B2 (E F3 (E q1 (E t9 (E J8 (E A3 (E q6 (E E9 a5)))))))))) pE
lemma q3F:a1 uf ag 9 []:=b6 ci (F (I (F b2))) q3D (b5 (I (F (H d0))) q3E)
lemma q2e:Y uf ag 9:=e6 q3F
lemma q2f:Y 14114165 au 9:=V (G (F (H d0))) q2e
lemma q2g:Y gx au 9:=V (H (F (H d0))) J9
lemma q2h:Y ek au 6:=V (F (F (H d0))) H0
lemma q2i:Y so au 7:=V (I (I (F d0))) K3
lemma O4:a4 ti 9:=a7 (V (G (I (F d0))) (Z M6))
lemma q2m:a4 42530404839 9:=a7 (V (H (I (F d0))) (Z O4))
lemma oK:a6 aa3 8824865422 ac8 0xfffffffffff 0 0 5 [] Pj N=true:=by decide +kernel
lemma q2n:a4 aa3 5:=f7 (G (H j3)) a5 oK
lemma oL:a6 nd 8824867502 41339199744 af0 gp 0x22821 8 [] Pk N=true:=by decide +kernel
lemma O5:a4 nd 8:=f7 (H (H j3)) (E B8 (E Cy (E q2n a5))) oL
lemma Vj:a4 ag8 8:=a7 (V (F (I (F d0))) (Z O5))
lemma q2o:a4 48318569325 6:=a7 (V (I (G (F d0))) (Z W7))
lemma oM:a6 pa 9898609327 ef bx cu 0x8e18628a3820 10 [] Pl N=true:=by decide +kernel
lemma X3:a4 pa 10:=f7 (F (H j3)) (E q2m (E M6 (E B8 (E Vi (E Vh (E Vj (E O5 (E q2o a5)))))))) oM
abbrev Jn:=f5 a9 cx Pi au
abbrev iQ:=i3 a9 cx df bw co
abbrev qL:List d8:=[⟨0,Nat.sub 0x8e69a78a4924924925 (d3 Jn),Jn⟩]
set_option maxHeartbeats 0 in
lemma oJ:qL.all (iQ 14)=true:=by decide +kernel
lemma q2j:a1 a9 au 14 au:=m3 (I (F j3)) (E q2d (E Sv (E (J 4091 F5) (E Rt (E q2f (E (J 4091 q8) (E q2g (E (J 4091 O1) (E q2h (E Tw (E q2i (E (J 4091 X3) a5)))))))))))) oJ
lemma q2k:a1 a9 ak 14 ak:=e9 e7 f0 (G (G (F d0))) N2
lemma q2l:Y pu aq 8:=V (H (G (F d0))) Y4
lemma X1:a4 sc 9:=a7 (V (F (G (F d0))) (Z Uj))
lemma X2:a4 s5 9:=a7 (V (I (H (F d0))) (Z X1))
lemma Ef:a4 vd 9:=a7 (V (G (H (F d0))) (Z X2))
lemma Eg:a4 ve 9:=a7 (V (H (H (F d0))) (Z C2))
lemma q2p:a4 187478027 6:=a7 (V (F (H (F d0))) (Z q0))
lemma q2q:a4 10918505 6:=a7 (V (I (F (F d0))) (Z q0))
lemma oN:a6 wc 235195055 ah4 cc dd 0x218e38e3820 10 [] Pm N=true:=by decide +kernel
lemma Eh:a4 wc 10:=f7 (G (F j3)) (E O4 (E U8 (E q2p (E q2q (E W6 (E l3 (E Vj a5))))))) oN
lemma Ei:a4 vi 6:=a7 (V (G (F (F d0))) (Z C1))
lemma dS:a6 fb re dw cy wx ww 12 [] Ht bh=true:=by decide +kernel
lemma gE:a1 fb bh 12 []:=b3 (H (F j3)) (E (J 3838 u5) (E (J 3838 C2) (E (J 3838 X1) (E (J 3838 Ef) (E (J 3838 X2) (E (J 3838 Eg) (E (J 3838 O4) (E (J 3838 X3) (E (J 3838 Eh) (E (J 3838 N5) (E (J 3838 C0) (E (J 3838 Ei) (E (J 3838 B8) (E (J 3838 q0) (E (J 3838 C3) (E (J 3838 G3) (E (J 3838 N6) (E (J 3838 O5) (E (J 3838 O7) (E (a2 (H (F (F b8))) K4) (E (a2 (H (F (F d0))) Sd) (E (a2 (H (F (F d0))) Um) a5)))))))))))))))))))))) dS
abbrev dA:=f5 fb re Hu aq
abbrev Aw:=i3 fb re dw cy fm
abbrev Ay:=m1 cy fm xr 12 [cb] fb dA
set_option maxHeartbeats 0 in
lemma cD:(Ay.take 4).all (Aw 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cE:(Ay.drop 4).all (Aw 12)=true:=by decide +kernel
lemma dT:Ay.all (Aw 12)=true:=H4 cD cE
lemma gF:a1 fb aq 12 [cb]:=b3 (F (F j3)) (E (J 4094 u5) (E (J 4094 C2) (E (J 4094 X1) (E (J 4094 Ef) (E (J 4094 X2) (E (J 4094 Eg) (E (J 4094 O4) (E (J 4094 X3) (E (J 4094 Eh) (E (J 4094 N5) (E (J 4094 C0) (E (J 4094 Ei) (E (J 4094 B8) (E (J 4094 q0) (E (J 4094 C3) (E (J 4094 G3) (E (J 4094 N6) (E (J 4094 O5) (E (J 4094 O7) (E K4 a5)))))))))))))))))))) dT
lemma q3n:a1 fb aq 12 []:=b6 cb (F (F (F d0))) gE (b5 (I (F (G c2))) gF)
lemma oV:a6 fb re dw cy jq yc 12 [63] Pu N=true:=by decide +kernel
lemma q3o:a1 fb N 12 [63]:=b3 (I (I j4)) (E (Z u5) (E (Z C2) (E (Z X1) (E (Z Ef) (E (Z X2) (E (Z Eg) (E (Z O4) (E (Z X3) (E (Z Eh) (E (Z N5) (E (Z C0) (E (Z Ei) (E (Z B8) (E (Z q0) (E (Z C3) (E (Z G3) (E (Z N6) (E (Z O5) (E (Z O7) a5))))))))))))))))))) oV
lemma q2r:a1 fb N 12 []:=b6 63 (I (F (F c9))) q3n (b5 (I (I f6)) q3o)
lemma Vk:a4 fb 12:=a7 (e6 q2r)
lemma q2s:Y 3461965 aq 7:=V (h6 (G (I f6))) K3
abbrev Jo:=f5 a9 cx Pn aq
abbrev iR:=i3 a9 cx df bw ct
abbrev qM:List d8:=[⟨0,Nat.sub 0x259a68628e4965 (d3 Jo),Jo⟩]
lemma oO:qM.all (iR 14)=true:=by decide +kernel
lemma q2t:a1 a9 aq 14 aq:=m3 (G (I j4)) (E q2l (E Tp (E Sh (E (J 4094 M0) (E (J 4094 O1) (E (J 4094 Vk) (E K4 (E q2s (E (J 4094 u7) a5))))))))) oO
lemma q2u:Y 20719940819 ag 9:=V (i1 (G (I f6))) Th
lemma X4:a4 lu 7:=a7 (V (h6 (H (I f6))) (Z A0))
lemma q2v:a4 23997187456 6:=a7 (V (i1 (H (I f6))) (Z R9))
lemma q2w:a4 24702092736 6:=a7 (V (h6 (F (I f6))) (Z Bi))
lemma oP:a6 km ad7 zw bR ea 0x8618a2820 8 [] Po N=true:=by decide +kernel
lemma Ej:a4 km 8:=f7 (H (I j4)) (E x1 (E X4 (E m9 (E T2 (E q2v (E q2w a5)))))) oP
lemma Vl:a4 zt 8:=a7 (V (i1 (F (I f6))) (Z Ej))
lemma Vm:a4 zu 8:=a7 (V (h6 (I (G f6))) (Z x3))
lemma Vn:a4 zz 5:=a7 (V (i1 (I (G f6))) (Z K1))
lemma Vy:a4 ac9 3:=a7 (V (h6 (G (G f6))) (Z F0))
lemma Vz:a4 ri 3:=a7 (V (i1 (G (G f6))) (Z F0))
lemma dD:a6 kl ad6 zv bz eh ae8 10 [] He an=true:=by decide +kernel
lemma fH:a1 kl an 10 []:=b3 (F (I j4)) (E (J 4063 F5) (E (J 4063 A0) (E (J 4063 X4) (E (J 4063 Cp) (E (J 4063 Vl) (E (J 4063 Ej) (E (J 4063 Vm) (E (J 4063 z9) (E (J 4063 p9) (E (J 4063 T2) (E (J 4063 A9) (E (J 4063 Vn) (E (J 4063 A8) (E (J 4063 Vy) (E (J 4063 Vz) (E S6 a5)))))))))))))))) dD
lemma dE:a6 kl ad6 zv bz fu af2 10 [cd] Hf N=true:=by decide +kernel
lemma fI:a1 kl N 10 [cd]:=b3 (I (G j4)) (E (Z F5) (E (Z A0) (E (Z X4) (E (Z Cp) (E (Z Vl) (E (Z Ej) (E (Z Vm) (E (Z z9) (E (Z p9) (E (Z T2) (E (Z A9) (E (Z Vn) (E (Z A8) (E (Z Vy) (E (Z Vz) a5))))))))))))))) dE
lemma fJ:a1 kl N 10 []:=b6 cd (H (G (F c4))) fH (b5 (G (I (F b8))) fI)
lemma Vo:a4 kl 10:=a7 (e6 fJ)
lemma q2x:Y 27924104858 ag 7:=V (h6 (H (G f6))) W8
abbrev Jp:=f5 a9 cx Pp ag
abbrev iS:=i3 a9 cx df bw cl
abbrev qN:List d8:=[⟨0,Nat.sub 0x9a69e28e4924924 (d3 Jp),Jp⟩]
lemma oQ:qN.all (iS 14)=true:=by decide +kernel
lemma q2y:a1 a9 ag 14 ag:=m3 (G (G j4)) (E q2u (E (J 4093 q8) (E (J 4093 N1) (E Si (E Cu (E (J 4093 Vo) (E (J 4093 O1) (E q2 (E Ug (E q2x a5)))))))))) oQ
lemma q2z:a1 a9 an 14 an:=e9 e7 f0 (i1 (H (G f6))) F1
lemma Ek:Y os ah 7:=V (h6 (F (G f6))) Da
lemma El:Y yq ah 4:=V (i1 (F (G f6))) x8
lemma O6:a4 tn 5:=a7 (V (h6 (I (H f6))) (Z E6))
lemma En:a4 ow 5:=a7 (V (i1 (I (H f6))) (Z A9))
lemma pL:a6 ju wr wn bR co 0x8638e39249249218a2 9 [] Qk ax=true:=by decide +kernel
lemma q3S:a1 ju ax 9 []:=b3 (H (G j4)) (E (a2 (F (F (G a8))) H1) (E (a2 (F (F (G a8))) C5) (E (a2 (F (F (G a8))) Ek) (E (a2 (F (F (G a8))) C6) (E (a2 (F (F (G a8))) V2) (E (a2 (F (F (G a8))) C7) (E (a2 (F (F (G a8))) El) (E (a2 (F (F (G a8))) H2) (E (J 3823 O6) (E (J 3823 L8) (E (J 3823 En) (E Df a5)))))))))))) pL
lemma eD:a6 ju wr wn bR et aj9 9 [cb] Ie aN=true:=by decide +kernel
lemma gQ:a1 ju aN 9 [cb]:=b3 (F (G j4)) (E (a2 (H (G (I b2))) H1) (E (a2 (H (G (I b2))) C5) (E (a2 (H (G (I b2))) Ek) (E (a2 (H (G (I b2))) C6) (E (a2 (H (G (I b2))) V2) (E (a2 (H (G (I b2))) C7) (E (a2 (H (G (I b2))) El) (E (a2 (H (G (I b2))) H2) (E (J 3567 O6) (E (J 3567 L8) (E (J 3567 En) (E (a2 (G (G (I b2))) Bq) (E (a2 (G (G (I b2))) Us) (E (a2 (G (G (I b2))) Wb) a5)))))))))))))) eD
set_option maxHeartbeats 0 in
lemma eE:a6 ju wr wn bR cw 0x238e39249249218a2 9 [cb,ca] If ah=true:=by decide +kernel
lemma gR:a1 ju ah 9 [cb,ca]:=b3 (I (H j4)) (E H1 (E C5 (E Ek (E C6 (E V2 (E C7 (E El (E H2 (E (J 4079 O6) (E (J 4079 L8) (E (J 4079 En) a5))))))))))) eE
lemma q3T:a1 ju ah 9 [cb]:=b6 ca (H (F (G c4))) gQ (b5 (h6 (G (H f6))) gR)
lemma q3U:a1 ju ah 9 []:=b6 cb (H (I (H a8))) q3S (b5 (I (F (G c2))) q3T)
lemma q2A:Y ju ah 9:=e6 q3U
lemma Vp:Y ie ah 9:=V (i1 (G (H f6))) q2A
lemma q2B:Y 29451093696 ah 9:=V (h6 (H (H f6))) Vp
lemma q2U:Y mg ah 5:=V (i1 (H (H f6))) Sj
abbrev Jq:=f5 a9 cx Pq ah
abbrev iT:=i3 a9 cx df bw di
abbrev qO:List d8:=[⟨0,Nat.sub ak7 (d3 Jq),Jq⟩]
set_option maxHeartbeats 0 in
lemma oR:qO.all (iT 14)=true:=by decide +kernel
lemma q2C:a1 a9 ah 14 ah:=m3 (G (H j4)) (E Rw (E (J 4079 N1) (E Eu (E Vp (E q2B (E (J 4079 M0) (E (J 4079 u5) (E H1 (E Et (E Sw (E q2U (E (J 4079 B1) (E x5 a5))))))))))))) oR
lemma Vq:a4 ai2 5:=a7 (V (h6 (F (H f6))) (Z E6))
lemma Vr:a4 4981971 5:=a7 (V (i1 (F (H f6))) (Z B3))
lemma Vs:a4 tk 6:=a7 (V (h6 (I (F f6))) (Z q0))
lemma Vt:a4 fa 6:=a7 (V (i1 (I (F f6))) (Z q0))
lemma pU:a6 ot aj3 ai5 bz ks aa8 10 [] Qt aq=true:=by decide +kernel
lemma q4c:a1 ot aq 10 []:=b3 (H (H j4)) (E (J 4094 F5) (E (J 4094 E8) (E (J 4094 T3) (E (J 4094 Co) (E (J 4094 Vq) (E (J 4094 Vr) (E (J 4094 J5) (E (J 4094 Cn) (E (J 4094 O6) (E (J 4094 M8) (E (J 4094 S2) (E (J 4094 B3) (E (J 4094 Vs) (E (J 4094 Vt) (E (J 4094 q0) (E (J 4094 C3) (E (J 4094 N4) (E Un a5)))))))))))))))))) pU
lemma pV:a6 ot aj3 ai5 bz fg ab0 10 [63] Qu N=true:=by decide +kernel
lemma q4d:a1 ot N 10 [63]:=b3 (F (H j4)) (E (Z F5) (E (Z E8) (E (Z T3) (E (Z Co) (E (Z Vq) (E (Z Vr) (E (Z J5) (E (Z Cn) (E (Z O6) (E (Z M8) (E (Z S2) (E (Z B3) (E (Z Vs) (E (Z Vt) (E (Z q0) (E (Z C3) (E (Z N4) a5))))))))))))))))) pV
lemma q4e:a1 ot N 10 []:=b6 63 (I (F (F c9))) q4c (b5 (I (I f6)) q4d)
lemma q2D:a4 ot 10:=a7 (e6 q4e)
lemma q2E:a4 57797512565 8:=a7 (V (h6 (G (F f6))) (Z q7))
lemma Vu:a4 yz 6:=a7 (V (i1 (G (F f6))) (Z Tb))
lemma qB:a6 kb ac3 yx cq dd 0x208628e38e0 9 [] Ra al=true:=by decide +kernel
lemma q4r:a1 kb al 9 []:=b3 (I (F j4)) (E (J 2047 G2) (E (J 2047 z7) (E (J 2047 O3) (E (J 2047 x0) (E (J 2047 Vu) (E (J 2047 U9) (E X0 a5))))))) qB
lemma qC:a6 kb ac3 yx cq ea 0x8628e38e0 9 [cj] Rb N=true:=by decide +kernel
lemma q4s:a1 kb N 9 [cj]:=b3 (G (F j4)) (E (Z G2) (E (Z z7) (E (Z O3) (E (Z x0) (E (Z Vu) (E (Z U9) a5)))))) qC
lemma q4t:a1 kb N 9 []:=b6 cj (F (G (I c4))) q4r (b5 (G (G (H a8))) q4s)
lemma Vv:a4 kb 9:=a7 (e6 q4t)
lemma q2F:a4 66537652285 9:=a7 (V (h6 (H (F f6))) (Z Vv))
lemma oS:a6 yr 9869463085 56668193104 dh cl 0x9659618628a2821 11 [] Pr N=true:=by decide +kernel
lemma q2G:a4 yr 11:=f7 (H (F j4)) (E G0 (E Va (E O2 (E q2E (E q7 (E q2F (E Vv (E J0 (E p7 (E K8 a5)))))))))) oS
lemma q2H:a4 31632654336 7:=a7 (V (i1 (H (F f6))) (Z A0))
lemma q2J:a4 33294251999 11:=a7 (V (h6 (F (F f6))) (Z Dz))
lemma q2K:a4 ew 9:=a7 (V (i1 (F (F f6))) (Z G0))
abbrev Jr:=f5 a9 cx Ps (B 4095)
abbrev iU:=i3 a9 cx df bw dl
abbrev Be:List d8:=[⟨0,Nat.sub ny (d3 Jr),Jr⟩]
abbrev w5:=Be.flatMap (fun s=>m6 a9 bw dl 13 (true,s))
abbrev w4:=Ar a9 cx df bw dl 13
set_option maxHeartbeats 0 in
lemma cQ:(w5.take 6).all (w4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cR:((w5.drop 6).take 4).all (w4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cS:((w5.drop 10).take 3).all (w4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cT:((w5.drop 13).take 4).all (w4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cU:((w5.drop 17).take 4).all (w4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cV:((w5.drop 21).take 6).all (w4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cW:(w5.drop 27).all (w4)=true:=by decide +kernel
lemma fF:w5.all (w4)=true:=H4 cQ (C9 cR (C9 cS (C9 cT (C9 cU (C9 cV cW)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oT:Be.all (iU 14)=true:=Fj a9 cx df bw dl 11 Be (by decide +kernel) fF
lemma q2I:a1 a9 (B 4095) 14 (B 4095):=m3 (F (F j4)) (E (J 4095 M0) (E (J 4095 Vo) (E (J 4095 q2D) (E (J 4095 Eb) (E (J 4095 O1) (E (J 4095 q2G) (E (J 4095 Dz) (E (J 4095 Vk) (E (J 4095 x1) (E (J 4095 X4) (E (J 4095 Tc) (E (J 4095 M7) (E (J 4095 Ds) (E (J 4095 De) (E (J 4095 Bu) (E (J 4095 q2H) (E (J 4095 A0) (E (J 4095 Sn) (E (J 4095 E8) (E (J 4095 F7) (E (J 4095 u4) (E (J 4095 B6) (E (J 4095 u7) (E (J 4095 Uo) (E (J 4095 M2) (E (J 4095 x3) (E (J 4095 z3) (E (J 4095 w8) (E (J 4095 L3) (E (J 4095 W4) (E (J 4095 M3) (E (J 4095 Ub) (E (J 4095 u6) (E (J 4095 q8) (E (J 4095 G0) (E (J 4095 N1) (E (J 4095 q2J) (E (J 4095 q2K) (E (J 4095 u5) (E (J 4095 V8) (E (J 4095 K9) a5))))))))))))))))))))))))))))))))))))))))) oT
abbrev bJ:List ℕ:=[3963,3959,3966,3965,3935,3951,3967,3835,3831,3838,3837,3807,3823,3839,3579,3575,3582,3581,3551,3567,3583,2043,2039,2046,2045,2015,2031,2047,3067,3063,3070,3069,3039,3055,3071,4027,4023,4030,4029,3999,4015,4031,4091,4087,4094,4093,4063,4079,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bO:a3 a9 e5 df bw 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aG:(m1 bw 0 0 14 [] a9 (f5 a9 e5 [] N)).all (fun s=>bJ.any (fun m=>s.ws.map X.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aJ:a4 a9 14:=aI bO e7 aG (E q4W (E rM (E rQ (E sE (E sL (E uO (E vI (E vK (E vV (E vX (E vY (E vZ (E wD (E wH (E wI (E wJ (E wL (E wM (E wN (E wR (E qc (E qe (E qf (E qg (E qi (E qk (E ql (E q1G (E q1I (E q1J (E q1R (E q1S (E q1T (E q1Y (E q20 (E q22 (E q23 (E q25 (E q27 (E q28 (E q2a (E q2c (E q2j (E q2k (E q2t (E q2y (E q2z (E q2C (E q2I a5)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev R4:List (Nat×Nat):=[(17,35),(5,23),(29,14),(17,26),(23,32),(26,2),(11,8),(23,20),(23,16),(17,28),(14,34),(20,4),(11,10),(17,22),(17,12),(16,24),(5,30),(14,0),(11,6),(12,18),(11,13),(10,25),(8,31),(8,1),(6,19),(5,15),(4,27),(2,33),(2,3),(1,9),(0,21)]
abbrev v4:Nat:=7324095934
lemma Ga:v4≠0/\v4≠a9:=by decide +kernel
lemma Zt:u8 (Gu.map (fun p=>(v4:ℕ).testBit (6*p.1.val+p.2.val)))=v4:=by decide +kernel
lemma aV:g4 R4 a9=a9:=by decide +kernel
lemma aE:g4 R4 v4=e5&&&a9:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aD:(G4 a9).image (g4 R4)=G4 a9:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,As g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(7324095934:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,f8 a9 (G4 a9) (e1 t5 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp bP i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:e1 t5 i=0
      . exact Or.inl hx0
      . by_cases hx1:e1 t5 i=a9
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (aO Gz (Nat.le_of_not_lt h))
 have hfin:e1 (I7 C.gates t5) C.output=v4:=by
  rw [← Zt,e1,aX,List.map_map]
  congr 1;unfold t5;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=Q5 (nu2:=1) (aY v4 C.gates hF Ga.1 Ga.2 12 t5 (G4 a9) Gz cJ hinv C.output hfin) hs (by rw [Yb];exact hN)
 have moved:=Fe R4 a9 v4 14 1 (G4 a9) hb
 rw [aV,aE,aD] at moved
 exact aJ moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem dC (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (7324095934:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124832__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def At:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[2,11]⟩,⟨.and,[5,10]⟩,⟨.or,[7,12]⟩,⟨.or,[3,9]⟩,⟨.or,[4,8]⟩,⟨.or,[15,16]⟩,⟨.and,[14,17]⟩,⟨.or,[12,15]⟩,⟨.or,[6,18]⟩,⟨.or,[13,20]⟩,⟨.or,[19,21]⟩,⟨.or,[0,20]⟩,⟨.not,[22]⟩,⟨.and,[19,23]⟩,⟨.or,[24,25]⟩],26⟩
theorem dB:PEqualNP.MetaComplexity.FanInTwo At:=by
 intro g hg
 simp only [At,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124832__k15_aux
open PEqualNP.Outside.V_meta_124832__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124832__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7324095934 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7324095934 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨At, dB, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => dC C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
