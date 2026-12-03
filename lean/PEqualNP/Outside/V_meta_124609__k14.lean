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
namespace PEqualNP.Outside.V_meta_124609__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def f0:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>f0 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,f0 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,f0 k (nu - 1) (insert z av))
def g2:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>g2 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,g2 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,g2 u (un - 1) (insert z av0) av)
def P2 (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def j3 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,P2 bop uop isU A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def e4:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (j3 bop uop false s z s'/\e4 nu zs s') \/
   (0 < nu/\j3 bop uop true s z s'/\e4 (nu - 1) zs s')
variable {bop uop goal}
theorem q9 {k nu1 nu2:ℕ} {av:Finset α} (h:f0 bop uop goal k nu1 av) (hle:nu1 ≤ nu2) :
  f0 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hle)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail hle⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem x0 {k n nu1 nu2:ℕ} {av:Finset α} (h:f0 bop uop goal k nu1 av)
  (hle:k ≤ n) (hnu:nu1 ≤ nu2):f0 bop uop goal n nu2 av:=by
 have h1:f0 bop uop goal k nu2 av:=q9 h hnu
 induction hle with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem t6 {k nu:ℕ} {av1 av2:Finset α} (h:f0 bop uop goal k nu av1) (hsub:av1 ⊆ av2) :
  f0 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem C6 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:g2 bop uop u un av0 av1) (hsub:av2 ⊆ av1):g2 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,ha,z,hz,ih tail⟩)
theorem M3 {u un m mn:ℕ} {av0 av:Finset α}
  (hr:g2 bop uop u un av0 av) (hb:f0 bop uop goal m mn av) :
  f0 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using q9 (t6 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
  . have hsub:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,hsub ▸ ih tail⟩)
theorem K5 {u un:ℕ} {av0 av:Finset α} (h:g2 bop uop u un av0 av) :
 g2 bop uop (u+1) un av0 av:=Or.inl h
theorem K8 {u un:ℕ} {av0 av:Finset α} (h:g2 bop uop u un av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  g2 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,x,hx,w,hw,ih tail⟩)
theorem K9 {u un:ℕ} {av0 av:Finset α} (h:g2 bop uop u un av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  g2 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . have heq:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [heq] using ih tail⟩)
theorem K3 {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:g2 bop uop u un av0 s) (hs:j3 bop uop isU s z s') :
  g2 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases hok with ⟨a,b,hab,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using C6 (K8 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 | true =>
  rcases hok with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using C6 (K9 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem K4 {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:e4 bop uop goal nu1 zs s) (hle:nu1 ≤ nu2) :
  e4 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
  . exact ⟨s',Or.inl ⟨hst,ih htl hle⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,hst,ih htl (by omega)⟩⟩
theorem M1 {k nu:ℕ} {av:Finset α} (h:f0 bop uop goal k nu av) :
  ∃ zs:List α,zs.length ≤ k/\∃ s ⊆ av,e4 bop uop goal nu zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,K4 htr (by omega)⟩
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
theorem J6 {nu:ℕ} {zs:List α} {s:Finset α} (h:e4 bop uop goal nu zs s) :
  f0 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hseq,rfl⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hseq,rfl⟩,htl⟩⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,t6 hb hsub⟩)
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,rfl,hz⟩
    exact Or.inr (Or.inr ⟨hpos,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,t6 hb hsub⟩)
theorem j7 {nu:ℕ} {zs:List α} {s:Finset α} (h:e4 bop uop goal nu zs s) :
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
theorem Fn (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:e4 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
theorem Fo (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:e4 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
theorem C8 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:e4 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,hout,rfl,rfl⟩,htl⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,hout,rfl,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
    have ht:=j7 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
    have ht:=j7 htl;rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le ({a}:Finset α) rest
    simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def w8 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,P2 bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def g3:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (w8 bop uop false ls s z s'/\g3 nu z zs s') \/
   (0 < nu/\w8 bop uop true ls s z s'/\g3 (nu - 1) z zs s')
variable {bop uop goal}
theorem h8 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:g3 bop uop goal nu ls zs s) :
  e4 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
  . exact ⟨s',Or.inr ⟨hpos,⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
theorem Fx {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:g3 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  g3 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,hpc,hout,hs,rfl⟩,htl⟩ | ⟨_,⟨A,rest,hok,_,hout,hs,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=j7 (h8 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest
    have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];rw [hs] at hc;simp only [List.length_cons] at hc;omega
    exact ⟨insert z rest,Or.inl ⟨⟨{a,b},rest,⟨a,b,hab,rfl,hz⟩,hpc,hout,hs,rfl⟩,ih htl hcard'⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=j7 (h8 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,rfl,_⟩
    have hu:=Finset.card_union_le ({a}:Finset ℕ) rest
    rw [hs] at hc;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
lemma Gt {isU1 isU2:Bool} {s0 s1 e0:Finset ℕ} {z1 z2:ℕ}
  (h1:j3 bop uop isU1 s0 z1 s1) (h2:j3 bop uop isU2 s1 z2 e0)
  (hnot:¬ w8 bop uop isU2 z1 s1 z2 e0) :
  (∃ s' ⊆ s0,j3 bop uop isU1 s' z1 e0) \/
  (z2 < z1/\∃ sm,j3 bop uop isU2 s0 z2 sm/\j3 bop uop isU1 sm z1 e0):=by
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
def u4:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\u4 xs ys)
 | _,_=>False
lemma Fw (pfx:List ℕ) {xs ys:List ℕ} (h:u4 xs ys) :
  u4 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Hc:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ u4 ys xs:=by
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
def k5 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (j3 bop uop false s0 z sm/\k5 bop uop un zs sm s) \/
   (0 < un/\j3 bop uop true s0 z sm/\k5 bop uop (un - 1) zs sm s)
lemma Gg {u1 u2:ℕ} {p q:List ℕ} {s0 s1 e0:Finset ℕ}
  (h1:k5 bop uop u1 p s0 s1) (h2:k5 bop uop u2 q s1 e0) :
  k5 bop uop (u1+u2) (p++q) s0 e0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Gu {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 e0:Finset ℕ} {z:ℕ}
  (h1:k5 bop uop un p s0 s1) (h2:j3 bop uop isU s1 z e0) :
  k5 bop uop (un+isU.toNat) (p++[z]) s0 e0:=by
 apply Gg h1
 cases isU with
 | false=>exact ⟨e0,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨e0,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Fh {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:k5 bop uop u1 p s0 s1) (h2:e4 bop uop goal u2 q s1) :
  e4 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Fr {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:k5 bop uop un p s0 s) :
  g2 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 e0:Finset ℕ),
   g2 bop uop u un0 av0 s1->k5 bop uop un1 p s1 e0 ->
   g2 bop uop (u+p.length) (un0+un1) av0 e0:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 e0 hr htr
   rcases htr with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 e0 hr htr
   rcases htr with ⟨sm,⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
   . have hr':=K3 hr hst
     have res:=ih (u+1) un0 un1 sm e0 (by simpa using hr') htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=K3 hr hst
     have res:=ih (u+1) (un0+1) (un1 - 1) sm e0 (by simpa using hr') htl
     have heq:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [heq] at res
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s hsub h
lemma Fj:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  k5 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\k5 bop uop u_prev L s_cur s_prev/\j3 bop uop isU1 s_prev z1 s:=by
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
lemma Ge {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e4 bop uop goal nu_tot zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,e4 bop uop goal nu_tot ys s')->¬ u4 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx ≤ nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   k5 bop uop un_pfx pfx s0 s ->
   e4 bop uop goal nu_sfx sfx s ->
   g3 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum heq_full hlen hreach htr
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl ≤ nu_sfx ->
    j3 bop uop isU2 s z2 s_next ->
    e4 bop uop goal nu_tl sfx s_next ->
    w8 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    g3 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 hst2 htr_tl
   have hpor2:w8 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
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
      Fj prev_rev.reverse un_pfx z1 s0 s (hp ▸ hreach)
     rcases Gt hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:g2 bop uop prev_rev.reverse.length u_prev av0 s' :=
        C6 (Fr hs0 hr_prev) hs'sub
       have htr_short:e4 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨hst_short,by simpa using htr_tl⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_short,by simpa using htr_tl⟩⟩
       have hb_tl:f0 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using J6 htr_short
       have hb_all:f0 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        q9 (M3 hr_av hb_tl) (by omega)
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=M1 hb_all
       have hlt_t:zs'.length < t:=by
        rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
       exact hmin_len zs' hlt_t s_w hs_w htr_w
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have htr_tail:e4 bop uop goal (isU2.toNat+(isU1.toNat+nu_tl)) (z2::z1::sfx) s_prev:=by
        have h1:e4 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨hst_b,by simpa using htr_tl⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_b,by simpa using htr_tl⟩⟩
        cases isU2 with
        | false=>exact ⟨sm,Or.inl ⟨hst_a,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_a,by simpa using h1⟩⟩
       have htr_ys:e4 bop uop goal nu_tot ys s0 :=
        K4 (Fh hr_prev htr_tail) (by omega)
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:u4 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Fw prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':k5 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Gu hreach hst2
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
theorem Gx {k nu:ℕ} {av0:Finset ℕ} (h:f0 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length ≤ k/\∃ s ⊆ av0,g3 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=M1 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e4 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t ≤ k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e4 bop uop goal nu zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e4 bop uop goal nu zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Hc t (fun xs=>∃ s ⊆ av0,e4 bop uop goal nu xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Ge hs hmin_len hlex_min zs [] 0 nu s (by omega) rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end Por
section Lists
theorem Im {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem Iv {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem v9 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Im L f c h1 h2
theorem j6 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Iv L f s c h1 h2
theorem a1 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Io {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem y9 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma O4 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma e7 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma e3 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma m5 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem d7 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b2 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma A5 (x l:ℕ):b2 x l=(x/64^l) % 64:=by
 unfold b2
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma j9 (x:ℕ):b2 x 0=x % 64:=by rw [A5];simp
lemma j8 (x l:ℕ):b2 x (l+1)=b2 (x/64) l:=by
 rw [A5,A5,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma q0 (x y l:ℕ):b2 (x&&&y) l=b2 x l&&&b2 y l:=by
 unfold b2
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma x1 (x y l:ℕ):b2 (x|||y) l=b2 x l|||b2 y l:=by
 unfold b2
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma K2:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b2 x l+b2 y l < 64) ->
  x+y < 64^L/\∀ l < L,b2 (x+y) l=b2 x l+b2 y l:=by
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
  have h0:x % 64+y % 64 < 64:=by simpa [j9] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,b2 (x/64) l+b2 (y/64) l < 64:=fun l hl=>by
   simpa [j8] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [j9,j9,j9,hmod]
    | succ l=>rw [j8,j8,j8,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma h5:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b2 y l ≤ b2 x l) ->
  x - y < 64^L/\∀ l < L,b2 (x - y) l=b2 x l - b2 y l:=by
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
  have h0:y % 64 ≤ x % 64:=by simpa [j9] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,b2 (y/64) l ≤ b2 (x/64) l:=fun l hl=>by
   simpa [j8] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64 ≤ x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b2 b l ≤ b2 a l)->b ≤ a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64 ≤ a % 64:=by simpa [j9] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [j8] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [j9,j9,j9,hmod]
  | succ l=>rw [j8,j8,j8,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def f2:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f2 L
def f4 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*f4 K rest
lemma p7:∀ (L x:ℕ),x < 64^L ->
  (x&&&f2 L=f2 L<->∀ l < L,32 ≤ b2 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [f2]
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
  unfold f2
  have hm:(32+64*f2 L) % 64=32:=by omega
  have hd:(32+64*f2 L)/64=f2 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32 ≤ v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [j9];exact h0
    | succ l=>rw [j8];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [j9] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [j8] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma z3 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K ≤ 30) (hLb:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 19+K) :
  f4 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b2 (f4 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [f4],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold f4
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [j9];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [j8]
     have hdiv:((32+K - p.2)+64*f4 K rest)/64=f4 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma w1 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma E6 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u|||v) ≤ 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma E1 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u&&&v) ≤ 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Hi {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Gn {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Gw {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Hj {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u|||x)|||(v&&&y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Hk {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u&&&x)|||(v|||y)) ≤ 1:=by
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
def c1 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d5 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def e9 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma O2 (M a b:ℕ):c1 M a b=c1 M b a:=by
 simp [c1,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma k0 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma k8 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma w9 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma q1 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma L1 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:e9 M' av (a&&&M')) (hb:e9 M' av (b&&&M'))
  (hz:z ∈ c1 M a b) :
  e9 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ c1 M' a' b'):=by
 simp only [c1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [k0] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,k0];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [k8] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,q1 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,q1 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma L3 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:e9 M' av (a&&&M')) (hz:z ∈ d5 M a) :
  e9 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d5 M' a'):=by
 simp only [d5,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [w9 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def d3 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma l7 (M' w:ℕ):d3 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold d3;simp
theorem J5 {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   e4 (c1 M) (d5 M) target nu zs s ->
   (∀ w ∈ s,e9 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>d3 M' w=true)).card ≤ zs.length /\
    f0 (c1 M') (d5 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av htr hinv
  change s={target} at htr;subst htr
  have hnf:d3 M' target=false:=by
   cases h:d3 M' target
   . rfl
   . rcases (l7 M' target).mp h with h0 | h1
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
    have hinv_rest:∀ w ∈ rest,e9 M' av (w&&&M'):=fun w hw =>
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
     rw [l7] at hfa hfb ⊢
     simp only [c1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [k0]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [k8]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:d3 M' a=true\/d3 M' b=true\/d3 M' z=true
    . have hz_in:e9 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (l7 M' a).mp hfa with h0 | h1
         . simp only [c1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [k0,h0];left;simp
           . rw [k8,h0,Nat.zero_or];exact hb_inv
         . simp only [c1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [k0,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [k8,h1,Nat.or_comm,q1 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (l7 M' b).mp hfb with h0 | h1
         . simp only [c1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [k0,h0];left;simp
           . rw [k8,h0,Nat.or_zero];exact ha_inv
         . simp only [c1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [k0,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [k8,h1,q1 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (l7 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,e9 M' av (w&&&M'):=fun w hw =>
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
      rcases L1 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,e9 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,e9 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have hinv_rest:∀ w ∈ rest,e9 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:d3 M' z=d3 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,l7,l7,w9 hsub]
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
    . have hz_in:e9 M' av (z&&&M'):=by
       rcases (l7 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,e9 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,q9 hb' (by omega)⟩
    . rcases L3 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,e9 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,q9 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z rest,e9 M' (insert (z&&&M') av) (w&&&M'):=by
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
def p6:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*p6 l
theorem D6 (l:List Bool) (i:ℕ):(p6 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [p6]
 | cons b l ih =>
  cases i with
  | zero=>simp only [p6,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [p6];cases b
   . simp
   . simp;omega
def l4 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=p6 (pairs.map fun pq=>w.testBit pq.1)
def l3 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=p6 (pairs.map fun pq=>w.testBit pq.2)
lemma M8 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma k4 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (l4 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [l4,D6,M8]
lemma k3 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (l3 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [l3,D6,M8]
lemma Jc (pairs:List (ℕ×ℕ)) (a b:ℕ):l4 pairs (a&&&b)=l4 pairs a&&&l4 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,k4,k4,k4]
 split_ifs <;> simp
lemma Jo (pairs:List (ℕ×ℕ)) (a b:ℕ):l4 pairs (a|||b)=l4 pairs a|||l4 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,k4,k4,k4]
 split_ifs <;> simp
lemma Ja (pairs:List (ℕ×ℕ)) (a b:ℕ):l3 pairs (a&&&b)=l3 pairs a&&&l3 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,k3,k3,k3]
 split_ifs <;> simp
lemma Jj (pairs:List (ℕ×ℕ)) (a b:ℕ):l3 pairs (a|||b)=l3 pairs a|||l3 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,k3,k3,k3]
 split_ifs <;> simp
lemma Jd {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  l4 pairs (M^^^a)=(2^pairs.length - 1)^^^l4 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,k4,k4]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Jb {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  l3 pairs (M^^^a)=(2^pairs.length - 1)^^^l3 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,k3,k3]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def x2 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def E2 (pq:ℕ×ℕ):Bool :=
 Nat.beq (pq.1/6) (pq.2/6)||Nat.beq (pq.1 % 6) (pq.2 % 6)
def m3 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>E2 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!E2 (p,q)).map fun q=>(p,q))
lemma D1 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ m3 M target cells<->pq ∈ x2 M target cells:=by
 simp only [m3,x2,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter]
 constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:E2 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma D5 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ m3 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 rw [D1] at hpq
 simp only [x2,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end Encoding
def b7:ℕ:=9223372036854775807
def r5:ℕ:=1267650600228229401496703205375
def Ew {α:Type} (b:Bool) (f:Bool->α):α :=
 Bool.rec (motive:=fun _=>α) (f false) (f true) b
lemma v0 {α:Type} (b:Bool) (f:Bool->α):Ew b f=f b:=by
 cases b <;> rfl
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
def g8 (w:E):Prop :=
 w.lo0=w.lo&&&b7/\w.hi0=w.hi&&&b7/\w.s00=w.s0&&&b7
lemma n0 (x y:ℕ):(x&&&b7)&&&(y&&&b7)=(x&&&y)&&&b7:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases x.testBit r <;> cases y.testBit r <;> cases b7.testBit r <;> rfl
lemma m2 (x y:ℕ):(x&&&b7)|||(y&&&b7)=(x|||y)&&&b7:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases x.testBit r <;> cases y.testBit r <;> cases b7.testBit r <;> rfl
lemma p3 (x y:ℕ):(x&&&b7)^^^(y&&&b7)=(x^^^y)&&&b7:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor]
 cases x.testBit r <;> cases y.testBit r <;> cases b7.testBit r <;> rfl
structure e6 where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
section FastEval
def b3 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def q8 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem i2 (n:ℕ) (f:ℕ->Bool):b3 n f=f n:=by cases n <;> rfl
theorem q6 {α:Type} (n:ℕ) (f:ℕ->α):q8 n f=f n:=by cases n <;> rfl
def e5 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem g7 (x y:Bool):e5 x y=(x||y):=by cases x <;> rfl
def h6 (ls a b s:ℕ):Bool :=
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
theorem Je (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):h6 ls a b s=true:=by
 unfold h6;simp only [d7]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem It (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):r9 ls a s=true:=by
 unfold r9;simp only [d7]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def d0 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a4 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (d0 d w) ih) ws
theorem r7 (d:Bool):a4 d []=0:=rfl
theorem k9 (d:Bool) (w:E) (ws:List E):a4 d (w::ws)=(d0 d w)|||a4 d ws:=rfl
theorem z9 (d:Bool) (l1 l2:List E):a4 d (l1++l2)=a4 d l1|||a4 d l2:=by
 induction l1 with
 | nil=>simp [r7]
 | cons x xs ih=>simp [k9,ih,Nat.or_assoc]
theorem o1 (d:Bool) (ws:List E) (r:ℕ) :
  (a4 d ws).testBit r=ws.any (fun w=>(d0 d w).testBit r):=by
 induction ws with
 | nil=>simp [r7]
 | cons w ws ih=>simp [k9,ih]
def t7 (m60:ℕ) (ws:List E):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun r0 sA=>Nat.beq (Nat.lor r0 sA) m60)
  (fun w tl ih =>
   q8 (Nat.land w.hi w.s1) (fun wA =>
   q8 (a4 true tl) (fun suf =>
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
def o8 (m60:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool) (t7 m60 ws 0 0) true (Nat.beq (a4 false ws) m60)
def F6 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Jp (z:ℕ) (ws:List E):F6 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (F6 z xs) true (Nat.beq z x.tt)=_
  rw [d7,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def g1 (cell z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (F6 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem M9 {cell z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map E.tt) :
  g1 cell z ws=true:=by
 unfold g1;simp only [d7,Jp]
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
def n1 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem u6 (xs:List E):∀ acc k,n1 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change n1 xs (x::acc) k=_;rw [ih];simp
def m0 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem N7 (target:ℕ) (ws:List E):m0 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [m0];rfl
  | cons _ _=>simp [m0]
def m4 (nb:Bool) (target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e5 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (e5 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def p0 (nb:Bool) (cell target ngoal:ℕ) (ws:List E):Bool :=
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
def p5 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem Jn (ws:List E):p5 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change p5 _+1=_+1;rw [ih]
def u3 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls z:ℕ) (c:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (o8 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (a4 false c) m60))
  chkT
def u9 (d:Bool):List E->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=u9 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,e0::_=>Nat.lor (d0 d w2) e0::rest
  | _,[]=>[0]
def c5 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def F0 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
def d6 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s00 ih) ws
theorem l8 (ws:List E):c5 ws=a4 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (c5 ws)=Nat.lor w.s0 (a4 false ws);rw [ih]
theorem Is (ws:List E):F0 ws=a4 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (F0 ws)=Nat.lor w.s1 (a4 true ws);rw [ih]
theorem E0 {ws:List E} (h:∀ w ∈ ws,g8 w) :
  d6 ws=c5 ws&&&b7:=by
 induction ws with
 | nil=>simp [d6,c5]
 | cons w ws ih =>
  have hw:=h w (by simp)
  have htl:=ih (fun x hx=>h x (by simp [hx]))
  change (w.s00|||d6 ws)=(w.s0|||c5 ws)&&&b7
  rw [hw.2.2,htl,m2]
def D7 (m60 m63:ℕ) (next:ℕ->ℕ->List E->Bool)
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
      (n1 mid post fun m=>n1 pre m fun r =>
       next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩::r))
      (Nat.beq (Nat.lor (Nat.lor (Nat.lor (c5 pre) (c5 mid)) (c5 post)) zs0) m60))
   (Nat.beq (Nat.lor (Nat.lor pmCut0 (d6 post)) zs00) m63)
def D8 (cell m60 m63 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (D7 m60 m63 next a b pmCut0 pre mid post isOr tt x y zc pz0)
    (g1 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def n3 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (D8 cell m60 m63 guard pz next ws a b pmCut0 pre mid post isOr tt)
   (h6 ls a.tt b.tt tt)
def q4 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut0 =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut0 b.s00)) true
     (n3 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post true))
    true
    (n3 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post false))
  rem mid pmCut0
def r4 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s00)) true
    (q4 cell m60 m63 guard ls pz next ws a pre rest [] preCut0))
  rem pre preCut0
def L8 (m60:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b3 (Nat.xor zlo zhi) fun zs1 =>
 b3 (Nat.land zlo zs1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
    b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
    b3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
     n1 mid post fun m=>n1 pre m fun r =>
      next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩::r))
   (Nat.beq (Nat.lor (Nat.lor pmCut (c5 post)) zs0) m60)
def L9 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (L8 m60 next a b pmCut pre mid post isOr tt x y zc pz0)
    (g1 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def t5 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (L9 cell m60 guard pz next ws a b pmCut pre mid post isOr tt)
   (h6 ls a.tt b.tt tt)
def z4 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (t5 cell m60 guard ls pz next ws a b pmCut pre mid post true))
    true
    (t5 cell m60 guard ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def z5 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (z4 cell m60 guard ls pz next ws a pre rest [] preCut))
  rem pre preCut
def O8 (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b3 (Nat.xor zlo zhi) fun zs1 =>
 b3 (Nat.lor (Nat.lor pmCut (F0 post)) zs1) fun baseZ =>
  let mk:=fun (k:E->List E->Bool) =>
   b3 (Nat.land zlo zs1) fun zs0 =>
   b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
   b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
   b3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    n1 mid post fun m=>n1 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩ r
  e5
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>u3 m60 false (Nat.beq sz maxNext) next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble (Nat.sub sz 1) maxNext))
  (e5
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>u3 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ a.s1) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble sz maxNext))
  (e5
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.sub pz0 b.c) fun pzb =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>u3 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pzb (nw::b::r))
       (Nat.beq (Nat.lor baseZ b.s1) m60))
      (Nat.beq (Nat.land pzb guard) guard))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>u3 m60 (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next tt pzab (nw::a::b::r))
      (Nat.beq (Nat.land pzab guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))))
def O9 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (O8 m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (g1 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def u7 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (O9 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (h6 ls a.tt b.tt tt)
def A9 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (u7 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (u7 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def E5 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
    (A9 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def N9 (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b3 (Nat.xor zlo zhi) fun zs1 =>
 b3 (Nat.land zlo zs1) fun zs0 =>
 b3 (Nat.lor (Nat.lor pmCut (c5 post)) zs0) fun baseZ =>
  let mk:=fun (k:E->List E->Bool) =>
   b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
   b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
   b3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    n1 mid post fun m=>n1 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩ r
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
def O0 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (N9 m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (g1 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def t9 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (O0 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (h6 ls a.tt b.tt tt)
def A3 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (t9 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (t9 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def D9 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (A3 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def f9 (pre mid post:List E):List E:=pre.reverse++(mid.reverse++post)
def m1 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List e6 :=
 if chkT then (if Nat.beq (a4 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if o8 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem Hy (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (c:List E) :
  u3 m60 chkT chkS next ls pz c=(m1 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold u3 m1;simp only [d7]
 cases chkT <;> cases chkS <;> cases Nat.beq (a4 false c) m60 <;> cases o8 m60 c <;> simp
def f6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r post:List E) (isOr:Bool):List e6 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !h6 ls a.tt b.tt tt then [] else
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
 let zlo0:=if isOr then Nat.lor a.lo0 b.lo0 else Nat.land a.lo0 b.lo0
 let zhi0:=if isOr then Nat.lor a.hi0 b.hi0 else Nat.land a.hi0 b.hi0
 let zs00:=Nat.land zlo0 (Nat.xor zlo0 zhi0)
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (a4 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then m1 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then m1 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then m1 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then m1 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def g6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  List E->List E->ℕ->List e6
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=d0 d b
  let r:=f9 pre mid post
  f6 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  f6 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  g6 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def g0 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List e6
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=d0 d a
  g6 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  g0 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma A0 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem O1 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  u7 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (f6 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (f9 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold u7 O9 O8 f6 f9
 simp only [i2,d7,u6,g7,Hy,Is,Bool.true_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases h6 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g1 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          A0,hd,Bool.and_assoc]
 . cases h6 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g1 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          A0,hd,Bool.and_assoc]
theorem Hr (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut,
   A9 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (g6 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (A9 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (u7 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
   true
   (u7 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  rw [d7,d7,ih,O1,O1]
  simp only [g6,d0,d7,List.any_append]
  cases (f6 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (f9 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (f6 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (f9 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem N4 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   E5 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (g0 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (E5 cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s1)) true
   (A9 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  rw [d7,ih,Hr]
  simp only [g0,d0,d7,List.any_append]
  cases (g6 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem N3 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  t9 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (f6 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (f9 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold t9 O0 N9 f6 f9
 simp only [i2,d7,u6,g7,m1,l8,Bool.false_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases h6 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g1 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          A0,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
 . cases h6 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g1 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          A0,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem Hh (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut,
   A3 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (g6 cell m60 guard false maxNext sz ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (A3 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (t9 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
   true
   (t9 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  rw [d7,d7,ih,N3,N3]
  simp only [g6,d0,d7,List.any_append]
  cases (f6 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (f9 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (f6 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (f9 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem M7 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   D9 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (g0 cell m60 guard false maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (D9 cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (A3 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  rw [d7,ih,Hh]
  simp only [g0,d0,d7,List.any_append]
  cases (g6 cell m60 guard false maxNext sz ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem M6 (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool) :
  n3 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post isOr=true ->
   (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0
    (Nat.lor (c5 pre) (c5 mid)) (f9 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws)=true:=by
 unfold n3 D8 D7 f6 f9
 simp only [i2,d7,u6,l8,m1,Bool.false_and]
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
theorem Gv (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut0,
   q4 cell m60 m63 guard ls pz next ws a pre rem mid pmCut0=true ->
    (g6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid
     (Nat.lor (c5 pre) (c5 mid))).any (fun s=>next s.ls s.pz s.ws)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ h;simp [q4] at h
 | cons b post ih =>
  intro mid pmCut0 h
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (q4 cell m60 m63 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut0 b.s00)) true
    (n3 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post true))
   true
   (n3 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post false)=true at h
  rw [d7,d7] at h
  simp only [g6,d0,d7,List.any_append,Bool.or_eq_true]
  split_ifs at h with hf ht
  . left;left;exact M6 cell m60 m63 guard maxNext ls pz next ws a b pmCut0 pre mid post false hf
  . left;right;exact M6 cell m60 m63 guard maxNext ls pz next ws a b pmCut0 pre mid post true ht
  . right
    have hcut:Nat.lor (Nat.lor (c5 pre) (c5 mid)) b.s0=Nat.lor (c5 pre) (c5 (b::mid)):=by
     change ((c5 pre|||c5 mid)|||b.s0)=(c5 pre|||(b.s0|||c5 mid))
     rw [Nat.or_assoc,Nat.or_comm (c5 mid) b.s0]
    rw [hcut]
    exact ih (b::mid) (Nat.lor pmCut0 b.s00) h
theorem M0 (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut0,
   r4 cell m60 m63 guard ls pz next ws rem pre preCut0=true ->
    (g0 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre (c5 pre)).any
     (fun s=>next s.ls s.pz s.ws)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ h;simp [r4] at h
 | cons a rest ih =>
  intro pre preCut0 h
  change Bool.rec (motive:=fun _=>Bool)
   (r4 cell m60 m63 guard ls pz next ws rest (a::pre) (Nat.lor preCut0 a.s00)) true
   (q4 cell m60 m63 guard ls pz next ws a pre rest [] preCut0)=true at h
  rw [d7] at h
  simp only [g0,d0,d7,List.any_append,Bool.or_eq_true]
  split_ifs at h with hi
  . left
    have h0:Nat.lor (c5 pre) (c5 [])=c5 pre:=by
     change c5 pre|||0=c5 pre;simp
    rw [← h0]
    exact Gv cell m60 m63 guard maxNext ls pz next ws a pre rest [] preCut0 hi
  . right
    have hcut:Nat.lor (c5 pre) a.s0=c5 (a::pre):=by
     change c5 pre|||a.s0=a.s0|||c5 pre;rw [Nat.or_comm]
    rw [hcut]
    exact ih (a::pre) (Nat.lor preCut0 a.s00) h
theorem K7 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pre mid post:List E) (isOr:Bool)
  (ha:g8 a) (hb:g8 b) (hpre:∀ w ∈ pre,g8 w) (hmid:∀ w ∈ mid,g8 w)
  (hpost:∀ w ∈ post,g8 w) :
  (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0
   (Nat.lor (c5 pre) (c5 mid)) (f9 pre mid post) post isOr).any
   (fun s=>next s.ls s.pz s.ws)=true ->
  n3 cell m60 (Nat.land m60 b7) guard ls pz next ws a b
   (Nat.lor (d6 pre) (d6 mid)) pre mid post isOr=true:=by
 unfold n3 D8 D7 f6 f9
 simp only [i2,d7,u6,l8,m1,Bool.false_and]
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
 have hpm0:Nat.lor (d6 pre) (d6 mid)=(Nat.lor (a4 false pre) (a4 false mid))&&&b7:=by
  change d6 pre|||d6 mid=(a4 false pre|||a4 false mid)&&&b7
  rw [E0 hpre,E0 hmid,l8,l8,m2]
 have hpost0:d6 post=a4 false post&&&b7:=by
  rw [E0 hpost,l8]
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
      rw [ha.1,hb.1,ha.2.1,hb.2.1,n0,n0,p3,n0]
     have hm63:Nat.beq (Nat.lor (Nat.lor (Nat.lor (d6 pre) (d6 mid)) (d6 post))
       (Nat.land (Nat.land a.lo0 b.lo0) (Nat.xor (Nat.land a.lo0 b.lo0) (Nat.land a.hi0 b.hi0))))
       (Nat.land m60 b7)=true:=by
      rw [Nat.beq_eq,hpm0,hpost0,hzs00]
      change (((a4 false pre|||a4 false mid)&&&b7)|||(a4 false post&&&b7)) |||
       (((a.lo&&&b.lo)&&&((a.lo&&&b.lo)^^^(a.hi&&&b.hi)))&&&b7)=m60&&&b7
      rw [m2,m2];exact congrArg (·&&&b7) hm60'
     have hp':h6 ls a.tt b.tt (Nat.land a.tt b.tt)=true:=by simpa using hp
     have hg':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard=true:=by simpa using hg
     have hf':g1 cell (Nat.land a.tt b.tt) ws=true:=by simpa using hf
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
      rw [ha.1,hb.1,ha.2.1,hb.2.1,m2,m2,p3,n0]
     have hm63:Nat.beq (Nat.lor (Nat.lor (Nat.lor (d6 pre) (d6 mid)) (d6 post))
       (Nat.land (Nat.lor a.lo0 b.lo0) (Nat.xor (Nat.lor a.lo0 b.lo0) (Nat.lor a.hi0 b.hi0))))
       (Nat.land m60 b7)=true:=by
      rw [Nat.beq_eq,hpm0,hpost0,hzs00]
      change (((a4 false pre|||a4 false mid)&&&b7)|||(a4 false post&&&b7)) |||
       (((a.lo|||b.lo)&&&((a.lo|||b.lo)^^^(a.hi|||b.hi)))&&&b7)=m60&&&b7
      rw [m2,m2];exact congrArg (·&&&b7) hm60'
     have hp':h6 ls a.tt b.tt (Nat.lor a.tt b.tt)=true:=by simpa using hp
     have hg':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard=true:=by simpa using hg
     have hf':g1 cell (Nat.lor a.tt b.tt) ws=true:=by simpa using hf
     simp only [hp',hg',hf',hm63,hm60,↓reduceIte];simpa using h
   . simp at h
theorem Ft (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) (ha:g8 a) (hpre:∀ w ∈ pre,g8 w) :
  ∀ rem mid,(∀ w ∈ rem,g8 w)->(∀ w ∈ mid,g8 w) ->
   (g6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid
    (Nat.lor (c5 pre) (c5 mid))).any (fun s=>next s.ls s.pz s.ws)=true ->
   q4 cell m60 (Nat.land m60 b7) guard ls pz next ws a pre rem mid
    (Nat.lor (d6 pre) (d6 mid))=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ _ h;simp [g6] at h
 | cons b post ih =>
  intro mid hrem hmid h
  have hb:g8 b:=hrem b (by simp)
  have hpost:∀ w ∈ post,g8 w:=fun w hw=>hrem w (by simp [hw])
  simp only [g6,d0,d7,List.any_append,Bool.or_eq_true] at h
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (q4 cell m60 (Nat.land m60 b7) guard ls pz next ws a pre post (b::mid)
     (Nat.lor (Nat.lor (d6 pre) (d6 mid)) b.s00)) true
    (n3 cell m60 (Nat.land m60 b7) guard ls pz next ws a b (Nat.lor (d6 pre) (d6 mid)) pre mid post true))
   true
   (n3 cell m60 (Nat.land m60 b7) guard ls pz next ws a b (Nat.lor (d6 pre) (d6 mid)) pre mid post false)=true
  rw [d7,d7]
  rcases h with (hf | ht) | hr
  . rw [K7 cell m60 guard maxNext ls pz next ws a b pre mid post false ha hb hpre hmid hpost hf];simp
  . rw [K7 cell m60 guard maxNext ls pz next ws a b pre mid post true ha hb hpre hmid hpost ht];simp
  . have hcut:Nat.lor (Nat.lor (c5 pre) (c5 mid)) b.s0=Nat.lor (c5 pre) (c5 (b::mid)):=by
     change ((c5 pre|||c5 mid)|||b.s0)=(c5 pre|||(b.s0|||c5 mid))
     rw [Nat.or_assoc,Nat.or_comm (c5 mid) b.s0]
    have hcut0:Nat.lor (Nat.lor (d6 pre) (d6 mid)) b.s00=Nat.lor (d6 pre) (d6 (b::mid)):=by
     change ((d6 pre|||d6 mid)|||b.s00)=(d6 pre|||(b.s00|||d6 mid))
     rw [Nat.or_assoc,Nat.or_comm (d6 mid) b.s00]
    rw [hcut] at hr;rw [hcut0]
    have hih:=ih (b::mid) hpost (fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw' <;> [exact hb;exact hmid w hw']) hr
    rw [hih];split_ifs <;> rfl
theorem J7 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre,(∀ w ∈ rem,g8 w)->(∀ w ∈ pre,g8 w) ->
   (g0 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre (c5 pre)).any
    (fun s=>next s.ls s.pz s.ws)=true ->
   r4 cell m60 (Nat.land m60 b7) guard ls pz next ws rem pre (d6 pre)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ _ h;simp [g0] at h
 | cons a rest ih =>
  intro pre hrem hpre h
  have ha:g8 a:=hrem a (by simp)
  have hrest:∀ w ∈ rest,g8 w:=fun w hw=>hrem w (by simp [hw])
  simp only [g0,d0,d7,List.any_append,Bool.or_eq_true] at h
  change Bool.rec (motive:=fun _=>Bool)
   (r4 cell m60 (Nat.land m60 b7) guard ls pz next ws rest (a::pre) (Nat.lor (d6 pre) a.s00)) true
   (q4 cell m60 (Nat.land m60 b7) guard ls pz next ws a pre rest [] (d6 pre))=true
  rw [d7]
  rcases h with hi | hr
  . have h0:Nat.lor (c5 pre) (c5 [])=c5 pre:=by change c5 pre|||0=c5 pre;simp
    have h00:Nat.lor (d6 pre) (d6 [])=d6 pre:=by change d6 pre|||0=d6 pre;simp
    rw [← h0] at hi;rw [← h00]
    rw [Ft cell m60 guard maxNext ls pz next ws a pre ha hpre rest [] hrest (fun _ h=>nomatch h) hi];simp
  . have hcut:Nat.lor (c5 pre) a.s0=c5 (a::pre):=by
     change c5 pre|||a.s0=a.s0|||c5 pre;rw [Nat.or_comm]
    have hcut0:Nat.lor (d6 pre) a.s00=d6 (a::pre):=by
     change d6 pre|||a.s00=a.s00|||d6 pre;rw [Nat.or_comm]
    rw [hcut] at hr;rw [hcut0]
    have hih:=ih (a::pre) hrest (fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw' <;> [exact ha;exact hpre w hw']) hr
    rw [hih];split_ifs <;> rfl
theorem K6 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  t5 cell m60 guard ls pz next ws a b pmCut pre mid post isOr =
   (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (f9 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold t5 L9 L8 f6 f9
 simp only [i2,d7,u6,l8,m1,Bool.false_and]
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
 . cases h6 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g1 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (a4 false post)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) m60 <;> simp
 . cases h6 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g1 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (a4 false post)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) m60 <;> simp
theorem Fs (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut,
   z4 cell m60 guard ls pz next ws a pre rem mid pmCut =
    (g6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (z4 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (t5 cell m60 guard ls pz next ws a b pmCut pre mid post true))
   true
   (t5 cell m60 guard ls pz next ws a b pmCut pre mid post false)=_
  rw [d7,d7,ih,K6 cell m60 guard maxNext,K6 cell m60 guard maxNext]
  simp only [g6,d0,List.any_append]
  cases (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (f9 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (f9 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem y8 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   z5 cell m60 guard ls pz next ws rem pre preCut =
    (g0 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (z5 cell m60 guard ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (z4 cell m60 guard ls pz next ws a pre rest [] preCut)=_
  rw [d7,ih,Fs cell m60 guard maxNext]
  simp only [g0,d0,List.any_append]
  cases (g6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Hu (d:Bool):∀ ws:List E,
  u9 d ws=match ws with | []=>[] | _::tl=>a4 d tl::u9 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold u9
   simp only [ih];rfl
def P3 (m60 m63 guard:ℕ) (maxNext sz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt pz0:ℕ):Bool :=
 (b3 (Nat.xor m60 a.lo) fun zlo =>
  b3 (Nat.xor m60 a.hi) fun zhi =>
  b3 (Nat.land a.hi a.s1) fun zs0 =>
  b3 (Nat.lor (Nat.lor preCut0 (c5 post)) zs0) fun baseZ0 =>
  let mk:=fun (k:E->List E->Bool) =>
   b3 (Nat.xor m63 a.lo0) fun zlo0 =>
   b3 (Nat.xor m63 a.hi0) fun zhi0 =>
   b3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    n1 pre post fun r=>k ⟨tt,zlo,zhi,zs0,a.s1,zlo0,zhi0,zs00,a.b,a.a,a.c⟩ r
  e5
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>next0 tt pz0 (nw::r))
     (Nat.beq baseZ0 m60))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>next0 tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ0 a.s0) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble (Nat.succ sz) maxNext)))
def P4 (cell m60 m63 guard:ℕ) (maxNext sz pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt:ℕ):Bool :=
 b3 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (P3 m60 m63 guard maxNext sz next0 a preCut0 pre post tt pz0)
    (g1 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def B2 (cell m60 m63 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E):Bool :=
 b3 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (P4 cell m60 m63 guard maxNext sz pz next0 ws a preCut0 pre post tt)
   (r9 ls a.tt tt)
def F2 (cell m60 m63 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (B2 cell m60 m63 guard maxNext sz ls pz next0 ws a preCut0 pre post))
  rem pre preCut0
def r6 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (preCut0:ℕ) (r post:List E):List e6 :=
 let tt:=Nat.xor cell a.tt
 if !r9 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !g1 cell tt ws then [] else
 let m63:=Nat.land m60 b7
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let zlo0:=Nat.xor m63 a.lo0
 let zhi0:=Nat.xor m63 a.hi0
 let zs00:=Nat.land zlo0 (Nat.xor zlo0 zhi0)
 let nw:E:=⟨tt,zlo,zhi,zs0,a.s1,zlo0,zhi0,zs00,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (a4 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def n4 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List e6
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  r6 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  n4 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
theorem Jf (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (preCut0:ℕ) (pre post:List E) :
  B2 cell m60 (Nat.land m60 b7) guard maxNext sz ls pz next0 ws a preCut0 pre post =
   (r6 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any
    (fun s=>next0 s.ls s.pz s.ws):=by
 unfold B2 P4 P3 r6
 simp only [i2,d7,u6,g7,l8]
 cases r9 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
     cases g1 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append]
       congr 1
       . cases Nat.ble sz maxNext <;>
         cases Nat.beq (Nat.lor (Nat.lor preCut0 (a4 false post)) (Nat.land a.hi a.s1)) m60 <;> simp
       . cases Nat.ble (Nat.succ sz) maxNext <;>
         cases Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) guard) guard <;>
         cases Nat.beq (Nat.lor (Nat.lor (Nat.lor preCut0 (a4 false post)) (Nat.land a.hi a.s1)) a.s0) m60 <;> simp
theorem O7 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut0,
   F2 cell m60 (Nat.land m60 b7) guard maxNext sz ls pz next0 ws rem pre preCut0 =
    (n4 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool)
   (F2 cell m60 (Nat.land m60 b7) guard maxNext sz ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (B2 cell m60 (Nat.land m60 b7) guard maxNext sz ls pz next0 ws a preCut0 pre post)=_
  rw [d7,ih,Jf]
  simp only [n4,List.any_append]
  cases (r6 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
def A6 (cell target m60 m63:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ)
  (next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 b3 (p5 ws) fun sz =>
  b3 (Nat.succ nk) fun maxNext =>
   e5 (m0 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (D9 cell m60 guard maxNext sz ls pz next0 ws ws [] 0)
      (Bool.rec (motive:=fun _=>Bool)
       (r4 cell m60 m63 guard ls pz next0 ws ws [] 0)
       (z5 cell m60 guard ls pz next0 ws ws [] 0)
       isSmall)
      (Nat.beq sz (Nat.succ maxNext)))
     (Nat.beq (c5 ws) m60))
def A8 (cell target m60 m63:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ)
  (next0 next1:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 b3 (p5 ws) fun sz =>
  b3 (Nat.succ nk) fun maxNext =>
   e5 (m0 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (e5 (E5 cell m60 guard maxNext sz ls pz next1 ws ws [] 0)
        (F2 cell m60 m63 guard maxNext sz ls pz next0 ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool)
       (r4 cell m60 m63 guard ls pz next0 ws ws [] 0)
       (z5 cell m60 guard ls pz next0 ws ws [] 0)
       isSmall)
      (Nat.beq (c5 ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def h9 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool) :=
 q8 (Nat.land m60 b7) fun m63 =>
  Ew (Nat.ble m60 r5) fun isSmall =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
    (fun _ _ ws=>m0 target ws,fun _ _ ws=>m0 target ws)
    (fun k ih =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
      (fun _ _ ws=>m4 false target ngoal ws,fun _ _ ws=>m4 true target ngoal ws)
      (fun k1 _ =>
       Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
        (fun _ _ ws=>p0 false cell target ngoal ws,fun _ _ ws=>p0 true cell target ngoal ws)
        (fun k2 _ =>
         Prod.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
          (fun ih0 ih1 =>
           (A6 cell target m60 m63 isSmall guard (Nat.succ (Nat.succ k2)) ih0,
            A8 cell target m60 m63 isSmall guard (Nat.succ (Nat.succ k2)) ih0 ih1))
          ih)
        k1)
      k)
def f1 (cell target ngoal m60 guard:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List E):Bool :=
 if nb then (h9 cell target ngoal m60 guard k).2 ls pz ws
 else (h9 cell target ngoal m60 guard k).1 ls pz ws
theorem z6 (cell target ngoal m60 guard k:ℕ) :
  h9 cell target ngoal m60 guard (k+3) =
   (A6 cell target m60 (Nat.land m60 b7) (Nat.ble m60 r5) guard (k+2)
    (h9 cell target ngoal m60 guard (k+2)).1,
    A8 cell target m60 (Nat.land m60 b7) (Nat.ble m60 r5) guard (k+2)
    (h9 cell target ngoal m60 guard (k+2)).1
    (h9 cell target ngoal m60 guard (k+2)).2):=by
 unfold h9;rw [q6,v0]
def i1 (cell m60 guard nk:ℕ) (p:Bool×e6):List (Bool×e6) :=
 let sz:=p5 p.2.ws
 let maxNext:=Nat.succ nk
 if !p.1||Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (a4 false p.2.ws) m60 then
   (g0 cell m60 guard false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (g0 cell m60 guard true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (n4 cell m60 guard maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
theorem Ih (cell target ngoal m60 guard k2:ℕ) (p:Bool×e6) :
  f1 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (m0 target p.2.ws||(i1 cell m60 guard (Nat.succ (Nat.succ k2)) p).any
    (fun q=>f1 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases hnb:p.1
 . unfold f1 i1
   simp only [hnb,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,z6]
   unfold A6
   simp only [i2,g7,d7,l8,M7,Bool.or_eq_true]
   intro h
   rcases h with hg | hrest
   . exact Or.inl hg
   . right
     cases hc:Nat.beq (a4 false p.2.ws) m60
     . simp [hc] at hrest
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at hrest ⊢
       cases hsz:Nat.beq (p5 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
       . simp only [hsz,↓reduceIte,Bool.false_eq_true] at hrest;exact hrest
       . simp only [hsz,↓reduceIte] at hrest
         rw [Nat.beq_eq.mp hsz]
         cases hm:Nat.ble m60 r5
         . simp only [hm,↓reduceIte,Bool.false_eq_true] at hrest
           exact M0 cell m60 (Nat.land m60 b7) guard (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz
            (h9 cell target ngoal m60 guard (Nat.succ (Nat.succ k2))).1 p.2.ws p.2.ws [] 0 hrest
         . simp only [hm,↓reduceIte] at hrest
           rw [y8 cell m60 guard (Nat.succ (Nat.succ (Nat.succ k2)))] at hrest
           exact hrest
 . unfold f1 i1
   simp only [hnb,↓reduceIte,Bool.not_true,Bool.false_or,z6]
   unfold A8
   simp only [i2,g7,d7,l8,N4,O7,Bool.or_eq_true]
   intro h
   rcases h with hg | hrest
   . exact Or.inl hg
   . right
     cases hsz:Nat.beq (p5 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . simp only [hsz,↓reduceIte,Bool.false_eq_true,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true] at hrest ⊢
       exact hrest
     . simp only [hsz,↓reduceIte] at hrest ⊢
       cases hc:Nat.beq (a4 false p.2.ws) m60
       . simp [hc] at hrest
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at hrest ⊢
         rw [Nat.beq_eq.mp hsz]
         cases hm:Nat.ble m60 r5
         . simp only [hm,↓reduceIte,Bool.false_eq_true] at hrest
           exact M0 cell m60 (Nat.land m60 b7) guard (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz
            (h9 cell target ngoal m60 guard (Nat.succ (Nat.succ k2))).1 p.2.ws p.2.ws [] 0 hrest
         . simp only [hm,↓reduceIte] at hrest
           rw [y8 cell m60 guard (Nat.succ (Nat.succ (Nat.succ k2)))] at hrest
           exact hrest
theorem Hg (cell target ngoal m60 guard k:ℕ) (nb:Bool) (st0:e6)
  (hlow:∀ w ∈ st0.ws,g8 w) :
  (m0 target st0.ws||(i1 cell m60 guard (k+2) (nb,st0)).any
   (fun q=>f1 cell target ngoal m60 guard (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   f1 cell target ngoal m60 guard (k+3) nb st0.ls st0.pz st0.ws=true:=by
 cases nb
 . unfold f1 i1
   simp only [Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,z6]
   unfold A6
   simp only [i2,g7,d7,l8,M7,Bool.or_eq_true]
   intro h
   rcases h with hg | hrest
   . exact Or.inl hg
   . right
     cases hc:Nat.beq (a4 false st0.ws) m60
     . simp [hc] at hrest
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at hrest ⊢
       cases hsz:Nat.beq (p5 st0.ws) (Nat.succ (Nat.succ (k+2)))
       . simp only [hsz,↓reduceIte,Bool.false_eq_true];exact hrest
       . simp only [hsz,↓reduceIte]
         rw [Nat.beq_eq.mp hsz] at hrest
         cases Nat.ble m60 r5
         . exact J7 cell m60 guard (Nat.succ (k+2)) st0.ls st0.pz
            (h9 cell target ngoal m60 guard (k+2)).1 st0.ws st0.ws [] hlow (fun _ h=>nomatch h) hrest
         . rw [y8 cell m60 guard (Nat.succ (k+2))];exact hrest
 . unfold f1 i1
   simp only [↓reduceIte,Bool.not_true,Bool.false_or,z6]
   unfold A8
   simp only [i2,g7,d7,l8,N4,O7,Bool.or_eq_true]
   intro h
   rcases h with hg | hrest
   . exact Or.inl hg
   . right
     cases hsz:Nat.beq (p5 st0.ws) (Nat.succ (Nat.succ (k+2)))
     . simp only [hsz,↓reduceIte,Bool.false_eq_true,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true] at hrest ⊢
       exact hrest
     . simp only [hsz,↓reduceIte] at hrest ⊢
       cases hc:Nat.beq (a4 false st0.ws) m60
       . simp [hc] at hrest
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at hrest ⊢
         rw [Nat.beq_eq.mp hsz] at hrest
         cases Nat.ble m60 r5
         . exact J7 cell m60 guard (Nat.succ (k+2)) st0.ls st0.pz
            (h9 cell target ngoal m60 guard (k+2)).1 st0.ws st0.ws [] hlow (fun _ h=>nomatch h) hrest
         . rw [y8 cell m60 guard (Nat.succ (k+2))];exact hrest
theorem J9 (cell target ngoal m60 guard k2:ℕ) (ps:List (Bool×e6))
  (hgoal:ps.all (fun p=>!m0 target p.2.ws)=true)
  (hkids:(ps.flatMap (i1 cell m60 guard (Nat.succ (Nat.succ k2)))).all
   (fun q=>!f1 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!f1 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at hgoal hkids ⊢
 intro p hp
 have hg:m0 target p.2.ws=false:=by simpa using hgoal p hp
 rw [Bool.not_eq_true']
 cases h:f1 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso
   have himp:=Ih cell target ngoal m60 guard k2 p h
   rw [hg,Bool.false_or,List.any_eq_true] at himp
   obtain ⟨q,hq,hnq⟩:=himp
   have hm:q ∈ ps.flatMap (i1 cell m60 guard (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩
   have:=hkids q hm
   simp [hnq] at this
theorem w3 (cell target ngoal m60 guard k2:ℕ) (rs:List e6)
  (hgoal:rs.all (fun s=>!m0 target s.ws)=true)
  (hkids:(rs.flatMap (fun s=>i1 cell m60 guard (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!f1 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!f1 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=J9 cell target ngoal m60 guard k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using hgoal)
  (by simpa [List.flatMap_map,Function.comp] using hkids)
 simpa [List.all_map,Function.comp] using h1
def d4 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def n5 (m60 guard binit k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (d4 l)) guard) guard &&
 Nat.beq (a4 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then o8 m60 l else true)
end FastEval
section Soundness
def x5 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,b2 x l ≤ 1/\(b2 x l=1->P l)
structure b9 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=l4 pairs w.tt
 hhi:w.hi=l3 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 hlo0:w.lo0=w.lo&&&b7
 hhi0:w.hi0=w.hi&&&b7
 hs00:w.s00=w.s0&&&b7
 ha:x5 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:x5 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma Ik {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
 (hw:b9 M pairs lanes w):g8 w:=⟨hw.hlo0,hw.hhi0,hw.hs00⟩
lemma n9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) :
  x5 w.c lanes.length (fun l=>d3 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r3 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,x1]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=E6 ha1 hb1
 refine ⟨h1,fun he=>(l7 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma p8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,k4,k3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma z7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,k4,k3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma w6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,k4,k3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Jh {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  b9 M pairs lanes ⟨tt,lo,hi,s0,s1,a.lo0&&&b.lo0,a.hi0&&&b.hi0,(a.lo0&&&b.lo0)&&&((a.lo0&&&b.lo0)^^^(a.hi0&&&b.hi0)),xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_,rfl⟩
 . rw [k0,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Jc]
 . rw [ha.hhi,hb.hhi,Ja]
 . dsimp only;rw [ha.hlo0,hb.hlo0,n0]
 . dsimp only;rw [ha.hhi0,hb.hhi0,n0]
 . dsimp only;rw [ha.hlo0,hb.hlo0,ha.hhi0,hb.hhi0,n0,n0,p3,n0]
 . refine ⟨r3 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [x1]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=E6 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [k0]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨w1 ha.hb.1,fun l hl=>?_⟩
   rw [q0]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=E1 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [k0,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Jq {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  b9 M pairs lanes ⟨tt,lo,hi,s0,s1,a.lo0|||b.lo0,a.hi0|||b.hi0,(a.lo0|||b.lo0)&&&((a.lo0|||b.lo0)^^^(a.hi0|||b.hi0)),xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_,rfl⟩
 . rw [k8,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Jo]
 . rw [ha.hhi,hb.hhi,Jj]
 . dsimp only;rw [ha.hlo0,hb.hlo0,m2]
 . dsimp only;rw [ha.hhi0,hb.hhi0,m2]
 . dsimp only;rw [ha.hlo0,hb.hlo0,ha.hhi0,hb.hhi0,m2,m2,p3,n0]
 . refine ⟨w1 ha.ha.1,fun l hl=>?_⟩
   rw [q0]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=E1 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [k8,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r3 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [x1]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=E6 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [k8]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,q1 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,q1 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Ji {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:b9 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let m63:=m60&&&b7
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  let lo0:=m63^^^a.lo0
  let hi0:=m63^^^a.hi0
  b9 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,lo0,hi0,lo0&&&(lo0^^^hi0),a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Jd (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Jb (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,k4,k3]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . dsimp only;rw [ha.hlo0,p3]
 . dsimp only;rw [ha.hhi0,p3]
 . dsimp only;rw [ha.hlo0,ha.hhi0,p3,p3,p3,n0]
   rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,k4,k3]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> cases b7.testBit r <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [w9 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [w9 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Fz {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b2 (a.c&&&b.c) l ≤ b2 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,q0,x1]
 . exact Gn h1 h2 h3 h4
 . exact Gw h1 h2 h3 h4
lemma Ix (M p q a b z:ℕ) (hz:z ∈ c1 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [c1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Jg (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d5 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d5,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma u0 (M p q a b z:ℕ) (hz:z ∈ c1 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [c1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Ip (M p q a b z:ℕ) (hz:z ∈ c1 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [c1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma t4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:e4 (c1 M) (d5 M) target nu zs (ws.map E.tt).toFinset) :
  a4 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [o1,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Fn (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Ix M pairs[r].1 pairs[r].2) (Jg M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [w6 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d0 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [w6 (hwf w hw)] at hwr;simp [hr] at hwr
lemma C9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:e4 (c1 M) (d5 M) target 0 zs (ws.map E.tt).toFinset) :
  a4 false ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [o1,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Fo (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (u0 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [p8 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d0 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [p8 (hwf w hw)] at hwr;simp [hr] at hwr
lemma w5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:e4 (c1 M) (d5 M) target nu zs (ws.map E.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k+1) :
  a4 false ws=2^pairs.length - 1:=by
 have hcard_le:=j7 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [o1,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=C8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (u0 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [p8 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d0 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [p8 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Fi {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),e4 (c1 M) (d5 M) target nu zs s->s.card=zs.length ->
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
    have htcard:=j7 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w,hw,hd⟩:=C8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (u0 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases u0 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases u0 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Ip M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
        . have hRrest:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
          have hSrest:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
          exact ⟨R',S',hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),hdisj,hcov⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=j7 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
    obtain ⟨w,hw,hd⟩:=C8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (u0 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma A7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List E) (hwf:∀ w ∈ rest,b9 M pairs lanes w)
  (R S:Finset ℕ) (r0 sA:ℕ)
  (hR:R ⊆ (rest.map E.tt).toFinset) (hS:S ⊆ (rest.map E.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor r0 sA) (a4 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,e3,e3]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,o1,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [w6 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [w6 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(d0 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(d0 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [w6 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Fu {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List E),(ws.map E.tt).Nodup->(∀ w ∈ ws,b9 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (r0 sA:ℕ),
   R ⊆ (ws.map E.tt).toFinset->S ⊆ (ws.map E.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) ->
   t7 (2^pairs.length - 1) ws r0 sA=true:=by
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
  have hnd':w.tt ∉ rest.map E.tt/\(rest.map E.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (q8 (Nat.land w.hi w.s1) (fun wA=>q8 (a4 true rest) (fun suf =>
   fun r0 sA=>Bool.rec (b3 (Nat.lor r0 w.s0) (fun r1=>b3 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (e5
     (Bool.rec false (t7 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (t7 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (t7 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (t7 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 r0))))
    true (Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1))))) r0 sA=true
  simp only [q6,i2,d7]
  by_cases hdone:Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map E.tt).toFinset->A.erase w.tt ⊆ (rest.map E.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length ≤ r->(Nat.lor r0 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [e3,Nat.testBit_lor,p8 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length ≤ r->r0.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [e3,Nat.testBit_lor,e7,z7 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor r0 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [e3,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [e3,Nat.testBit_lor,p8 hwf_w];simp [hr,hu1,hu2]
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
       . subst huw;right;left;rw [e3,Nat.testBit_lor,e7,z7 hwf_w];simp [hr,hu1,hu2]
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
         . subst huw;left;rw [← heq_r,e3,Nat.testBit_lor,p8 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [e3,Nat.testBit_lor,e7,z7 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=A7 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
           . subst huw;left;rw [e3,Nat.testBit_lor,p8 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,e3,Nat.testBit_lor,e7,z7 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=A7 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,g7,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=A7 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=A7 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma C7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:e4 (c1 M) (d5 M) target nu zs (ws.map E.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k) :
  o8 (2^pairs.length - 1) ws=true:=by
 unfold o8;rw [d7]
 by_cases h0:Nat.beq (a4 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=j7 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=w5 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Fi hp zs nu (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Fu ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma D0 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:e4 (c1 M) (d5 M) target nb.toNat zs (ws.map E.tt).toFinset) (hle:zs.length ≤ 1) :
  m4 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=y9 hnd h
  simp [m4,g7,ha]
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
    have hs':(ws.map E.tt).toFinset={a,b}:=by simpa using hs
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
     simp only [c1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [m4,g7,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [m4,g7,Bool.or_eq_true,Nat.beq_eq,e7];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [m4,g7,Bool.or_eq_true,Nat.beq_eq,e3];right;rw [h1,h2,Nat.or_comm,← he]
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
     have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=y9 hnd hs'
     simp only [d5,Finset.mem_filter,Finset.mem_singleton] at hz
     have hae:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
     simp [m4,g7,hx,hae]
lemma L5 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:e4 (c1 M) (d5 M) target nb.toNat zs (ws.map E.tt).toFinset) (hle:zs.length ≤ 2) :
  p0 nb M target (M^^^target) ws=true:=by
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
 . have hr1:=D0 hnd h h1
   cases ws with
   | nil=>simp [m4] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [p0,m4] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [m4,g7,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [p0,i2,g7,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [m4] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=j7 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    have hex2:∃ isU1 isU2 s1 e0,
      isU1.toNat+isU2.toNat ≤ nb.toNat /\
      j3 (c1 M) (d5 M) isU1 (ws.map E.tt).toFinset z1 s1 /\
      j3 (c1 M) (d5 M) isU2 s1 z2 e0/\e0={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨e0,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩ | ⟨hp1,hs1,⟨e0,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩⟩
     . exact ⟨false,false,s1,e0,by simp,hs1,hs2,htl⟩
     . exact ⟨false,true,s1,e0,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,false,s1,e0,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,true,s1,e0,by cases nb <;> simp at hp1 hp2,hs1,hs2,htl⟩
    obtain ⟨isU1,isU2,s1,e0,hnu12,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩:=hex2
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
       simp only [c1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
       simp only [c1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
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
       simp only [c1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
       have htz:target=z1&&&w\/target=z1|||w:=by
        rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact hz2.1
        . rcases hz2.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have habsorb:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [p0,i2,g7,Bool.or_eq_true,Nat.beq_eq,e7,e3]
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
        simp only [p0,i2,g7,Bool.or_eq_true,Nat.beq_eq,e7,e3,m5]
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
        simp only [c1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
        have htz:target=z1&&&w\/target=z1|||w:=by
         rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact hz2.1
         . rcases hz2.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [p0,i2,g7,Bool.or_eq_true,Nat.beq_eq,e7,e3,m5]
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
       simp only [c1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
       have htz:target=z1&&&c\/target=z1|||c:=by
        rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact hz2.1
        . rcases hz2.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [p0,i2,g7,Bool.or_eq_true,Nat.beq_eq,e7,e3]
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
def d9 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>b2 w.c l).sum
lemma Gf {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d9 ws l ≤ ((ws.map E.tt).toFinset.filter (fun t=>d3 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d9]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(n9 hwf_w).2 l hl
  simp only [d9,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>d3 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:d3 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d9 at iht;omega
  . have hc0:b2 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
def j4 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b2 pz l ≤ 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu ≤ 1 /\
   g2 (c1 M_l) (d5 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,e9 M_l av (w.tt&&&M_l)) /\
   b2 pz l+lb_l+d9 ws l=32+u+k
lemma Go {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List E}
  (h:j4 avM_fn lanes k nu2 pz ws) (hle:nu1 ≤ nu2) :
  j4 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩
 obtain ⟨h62,u,un,av,hun,hr,hav,heq⟩:=h.2 l hl
 exact ⟨h62,u,un,av,by omega,hr,hav,heq⟩
lemma w7 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f0 (c1 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (hinv:j4 avM_fn lanes k nu pz ws)
  (htr:e4 (c1 M) (d5 M) target nu zs (ws.map E.tt).toFinset) (hle:zs.length ≤ k) :
  pz&&&f2 lanes.length=f2 lanes.length:=by
 rw [p7 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map E.tt).toFinset,e9 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=J5 hsub_l ht0_l ht1_l zs nu (ws.map E.tt).toFinset av htr hav_fs
 have hb_all:=M3 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2 ≤ u+m:=by
  by_contra hlt
  exact hno (x0 hb_all (by omega) hun)
 have hfc:=Gf hnd hwf hl
 omega
lemma Gb {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (post:List E) (c:e6),
   (c ∈ f6 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor accCut (a4 d l1)) (f9 pre (l1.reverse++acc) post) post false \/
    c ∈ f6 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor accCut (a4 d l1)) (f9 pre (l1.reverse++acc) post) post true) ->
   c ∈ g6 cell m60 guard d maxNext sz ls pz ws a (d0 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,g6,List.mem_append,List.reverse_nil,r7,e3,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,g6,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d0 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,k9,e3,Nat.or_assoc] using hc
lemma Gc {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 post:List E) (c:e6),
   (c ∈ f6 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor (Nat.lor accCut (a4 d l0)) (a4 d l1)) (f9 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ f6 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor (Nat.lor accCut (a4 d l0)) (a4 d l1)) (f9 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ g0 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,g0,List.mem_append,List.reverse_nil,r7,e3,Nat.or_zero] at hc ⊢
  left;exact Gb l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,g0,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d0 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,k9,e3,Nat.or_assoc] using hc
lemma Hd {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (post:List E) (c:e6),
   c ∈ r6 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut (a4 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ n4 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,n4,List.mem_append,List.reverse_nil,r7,e3,Nat.or_zero] at hc ⊢
  left;exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,n4,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut y.s0) post c
  simpa [List.reverse_cons,List.append_assoc,k9,d0,e3,Nat.or_assoc] using hc
lemma N0 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):d9 l1 l=d9 l2 l :=
 (hp.map _).sum_eq
lemma Fm {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List E} {a b nw:E} (isOr:Bool)
  (hwf_a:b9 M pairs lanes a) (hwf_b:b9 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ c1 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:j4 avM_fn lanes (k+1) nu pz ws)
  (hge32:∀ l < lanes.length,32 ≤ b2 pz l)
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
  j4 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b2 pz0 l ≤ 62 /\
   b2 pz0 l+b2 nw.c l=b2 pz l+b2 (a.c&&&b.c) l):=by
 have hac_bl:=n9 hwf_a
 have hbc_bl:=n9 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=w1 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact r3 (r3 hwf_a.ha.1 hwf_b.ha.1) (w1 hwf_a.hb.1)
  . exact r3 (w1 hwf_a.ha.1) (r3 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,b2 nw.c l ≤ 1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,q0,x1]
  . exact Hj h1 h2 h3 h4
  . exact Hk h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,b2 (a.c&&&b.c) l ≤ 1:=by
  intro l hl;rw [q0]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (E1 h1 h2).1
 have hadd:=K2 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=h5 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Fz hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,b2 ((pz+(a.c&&&b.c)) - nw.c) l ≤ 62 /\
   31 ≤ b2 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b2 ((pz+(a.c&&&b.c)) - nw.c) l+b2 nw.c l=b2 pz l+b2 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1
  have h32:=hge32 l hl
  have hcz:=hzc_le1 l hl
  have hle_cz:b2 (a.c&&&b.c) l ≤ b2 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu ≤ 1 /\
    g2 (c1 M_l) (d5 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),e9 M_l av' (w.tt&&&M_l)) /\
    b2 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d9 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d9 ws l=b2 a.c l+b2 b.c l+d9 r l:=by
   rw [N0 hperm l];simp only [d9,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d9 (nw::r) l=b2 nw.c l+d9 r l:=by
   simp only [d9,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:b2 a.c l=0/\b2 b.c l=0
  . rcases L1 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,hun,K5 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:b2 (a.c&&&b.c) l=0:=by rw [q0,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,hun,K8 hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:b2 (a.c&&&b.c) l=0:=by rw [q0,hboth0.1,hboth0.2];rfl
        omega
  . have hone:b2 a.c l=1\/b2 b.c l=1:=by omega
    have hz_in:e9 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (l7 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [k0,h0];left;simp
         . rw [k8,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [k0,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [k8,h1,Nat.or_comm,q1 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (l7 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [k0,h0];left;simp
         . rw [k8,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [k0,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [k8,h1,q1 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,hun,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Hi hca1 hcb1).2 hone
      rw [q0] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=h5 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d9 (nw::b::r) l=b2 b.c l+d9 (nw::r) l:=by
    simp only [d9,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=h5 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d9 (nw::a::r) l=b2 a.c l+d9 (nw::r) l:=by
    simp only [d9,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=h5 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=h5 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:d9 (nw::a::b::r) l=b2 a.c l+b2 b.c l+d9 (nw::r) l:=by
    simp only [d9,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Fv {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (hwf_a:b9 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d5 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:j4 avM_fn lanes (k+1) 1 pz ws)
  (hge32:∀ l < lanes.length,32 ≤ b2 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  j4 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b2 pz0 l ≤ 62/\b2 pz0 l=b2 pz l - b2 a.c l):=by
 have hac_bl:=n9 hwf_a
 have hsub0:=h5 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 ≤ 1 /\
    g2 (c1 M_l) (d5 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),e9 M_l av' (w.tt&&&M_l)) /\
    b2 (pz - a.c) l+lb_l+d9 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d9 ws l=b2 a.c l+d9 r l:=by
   rw [N0 hperm l];simp only [d9,List.map_cons,List.sum_cons]
  have hsum_nwr:d9 (nw::r) l=b2 a.c l+d9 r l:=by
   simp only [d9,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:b2 a.c l=0
  . rcases L3 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,K5 hr_av,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,K9 hr_av ha' hz',?_,by omega⟩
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
  . have hca1':b2 a.c l=1:=by omega
    have hz_in:e9 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,w9 (hL_sub _ hmem)]
     rcases (l7 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
 . have hsa:=h5 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:d9 (nw::a::r) l=b2 a.c l+d9 (nw::r) l:=by
    simp only [d9,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Hv {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f0 (c1 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (hinv:j4 avM_fn lanes (k+3) nb.toNat pz ws)
  (hpor:g3 (c1 M) (d5 M) target nb.toNat ls zs (ws.map E.tt).toFinset)
  (hle:zs.length ≤ k+3) (hng:ws.map E.tt≠[target]) :
  ∃ (c:e6) (nb':Bool),
   (if !nb||Nat.beq ws.length (k+4) then
     a4 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ g0 M (2^pairs.length - 1) (f2 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ g0 M (2^pairs.length - 1) (f2 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ n4 M (2^pairs.length - 1) (f2 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length ≤ k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b9 M pairs lanes w) /\
    j4 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    g3 (c1 M) (d5 M) target nb'.toNat c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=h8 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=y9 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=f2 lanes.length
  have hge32:∀ l < lanes.length,32 ≤ b2 pz l :=
   (p7 lanes.length pz hinv.1).mp (w7 hL_ok hnd hwf hinv htr hle)
  have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at hle;omega
  have hmem_chk:∀ (nu_c:ℕ) (rest:Finset ℕ) (htl_tr:e4 (c1 M) (d5 M) target nu_c zs' (insert z rest))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
    (cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
    (cws.map E.tt).toFinset=insert z rest ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ m1 m60 chkT chkS cls cpz cws:=by
   intro nu_c rest htl_tr chkT chkS cls cpz cws hnc hwfc hfc hT hS
   unfold m1;cases chkT
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=C7 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=w5 hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases hpor with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
            ⟨hpos,⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩⟩
  . have htl_tr:=h8 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htr_card:=j7 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have hb_mem:b_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
    obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
    have hwab:wa≠wb:=fun he=>hab_tt (congrArg E.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:E} {l0 l1 post:List E},
      nu_out ≤ nb.toNat ->
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map E.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ c1 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      g3 (c1 M) (d5 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->a4 d cws=m60) ->
      ∃ c ∈ g0 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length ≤ k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b9 M pairs lanes w) /\
        j4 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        g3 (c1 M) (d5 M) target nu_out c.ls zs' (c.ws.map E.tt).toFinset:=by
     intro d nu_out a b l0 l1 post hnu_le hws hset hz' hpor_ab htl_por_out hcut_c
     have htl_tr_out:=h8 htl_por_out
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
     have hwf_a:b9 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:b9 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,b9 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:g1 M z ws=true :=
      M9 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:h6 ls a.tt b.tt z=true:=Je ls a.tt b.tt z hpor_ab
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
     have hwf_nw:b9 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact Jh hwf_a hwf_b
      . subst hz_eq;exact Jq hwf_a hwf_b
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
     have hli:=Fm (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm (Go hinv hnu_le) hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,b9 M pairs lanes w) /\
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
     have hstep_inv':j4 avM_fn lanes (k+2) nu_out cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=w7 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr_out) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [p7 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(p7 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hsub_le:b2 cpz l ≤ b2 pz0 l:=by
       rw [hcpz_eq]
       have hac_bl:=n9 hwf_a;have hbc_bl:=n9 hwf_b
       have h31:∀ j < lanes.length,31 ≤ b2 pz0 j:=by
        intro j hj
        have hq:b2 pz0 j+b2 nw.c j=b2 pz j+b2 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=hge32 j hj
        have:=(n9 hwf_nw).2 j hj |>.1
        omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(h5 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(h5 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=h5 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=h5 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=h31 j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have hcut:a4 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (a4 d l0)) (a4 d l1)) (a4 d post)=a4 d r:=by
      simp [r,z9,Nat.or_assoc]
     have hbin:⟨z,cpz,cws⟩ ∈ f6 M m60 gd d (k+3) ws.length ls pz ws a b (d0 d a) (d0 d b)
       (Nat.lor (Nat.lor 0 (a4 d l0)) (a4 d l1)) r post isOr:=by
      unfold f6
      have hpor':h6 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e7,e3,← hz_eq] using hpor_b
      have hfr':g1 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e7,e3,← hz_eq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
      have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a4 d l0)) (a4 d l1)) (a4 d post)) (if d then zs1 else zs0) =
        d0 d nw|||a4 d r:=by
       rw [hbase_cut,e3,Nat.or_comm];cases d <;> rfl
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
       cases isOr <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,zlo0,zhi0,zs00,za,zb,zc,e7,e3,m5]
      have hz_if:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       cases isOr <;> simp [hz_eq]
      have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))=pz0:=by
       cases isOr <;> rfl
      simp only [hpz0_if,hcond_pz0,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a4 d l0)) (a4 d l1)) (a4 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        d0 d nw|||a4 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,e7,e3,m5] using hbase_eq
      rw [hnw_eq,hz_if,hbase_if]
      simp only [List.mem_append]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
      . subst hcws_eq;subst hcpz_eq
        left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (d0 d nw|||a4 d r) m60=true:=by simpa [Nat.beq_eq,k9] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d0 d nw|||a4 d r) (d0 d b)) m60=true:=by
         rw [Nat.beq_eq,e3,← hcut,k9,k9]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d0 d nw).testBit i <;> cases (a4 d r).testBit i <;> cases (d0 d b).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d0 d nw|||a4 d r) (d0 d a)) m60=true:=by
         rw [Nat.beq_eq,e3,← hcut,k9,k9]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d0 d nw).testBit i <;> cases (a4 d r).testBit i <;> cases (d0 d a).testBit i <;> rfl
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
       apply Gc l0 [] 0 l1 post ⟨z,cpz,cws⟩
       have hrEq:f9 (l0.reverse++[]) l1.reverse post=r:=by simp [f9,r]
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
    . have hcut_ws:a4 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
       . cases nb with
         | false=>exact C9 hp hwf htr
         | true=>simp at hnb0
       . exact w5 hp hnd hwf htr hle (Nat.beq_eq.mp htight)
      have htl_por0:g3 (c1 M) (d5 M) target 0 z zs' (insert z rest):=by
       rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
       . cases nb with
         | false=>simpa using htl_por
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
         have hwr:ws.length ≤ rest.card+2:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
          have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
          have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have hclen:(insert z rest).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem hzr];omega
         exact Fx htl_por hclen
      have hcut_child:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->a4 false cws=m60:=fun cws _ hwfc hfc =>
       C9 hp hwfc (hfc ▸ h8 htl_por0)
      obtain ⟨l0,l1,post,hws | hws⟩:=O4 hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws hs hz hpor_pair htl_por0 hcut_child
        exact ⟨c,false,by simp [hmono,hcut_ws,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws (by rw [hs,Finset.pair_comm]) (O2 M wa.tt wb.tt ▸ hz) (by tauto) htl_por0 hcut_child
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
      obtain ⟨l0,l1,post,hws | hws⟩:=O4 hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws hs hz hpor_pair htl_por (fun _ _ hwfc hfc=>t4 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws (by rw [hs,Finset.pair_comm]) (O2 M wa.tt wb.tt ▸ hz) (by tauto) htl_por (fun _ _ hwfc hfc=>t4 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at hpos
    | true =>
     have htl_por0:g3 (c1 M) (d5 M) target 0 z zs' (insert z rest):=by simpa using htl_por
     have htl_tr0:=h8 htl_por0
     have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
     have htr_card:=j7 htl_tr0
     rw [Finset.card_insert_of_notMem hzr] at htr_card
     have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
     have hz_props:=Finset.mem_filter.mp hz
     have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
     have hws_le:ws.length ≤ k+3:=by
      rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have hfr:g1 M z ws=true :=
      M9 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_u:r9 ls a.tt z=true:=It ls a.tt z (by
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
     have hwf_a:b9 M pairs lanes a:=hwf a ha_in
     have hwf_r:∀ w ∈ r,b9 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     let m63:=m60&&&b7
     let zlo0:=m63^^^a.lo0
     let zhi0:=m63^^^a.hi0
     let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,zlo0,zhi0,zlo0&&&(zlo0^^^zhi0),a.b,a.a,a.c⟩
     have hwf_nw:b9 M pairs lanes nw:=by
      subst hzeq
      exact Ji (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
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
     have hli:=Fv (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
     have hwfc:∀ w ∈ cws,b9 M pairs lanes w:=by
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
     have hcpz_gd:cpz&&&gd=gd:=w7 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr0) hle'
     have hpz0_gd:(pz - a.c)&&&gd=gd:=by
      rw [p7 lanes.length (pz - a.c) hpz0_lt]
      intro l hl
      have h32c:=(p7 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
      cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=n9 hwf_a
        have hsa:=h5 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have hcut0:a4 false cws=m60:=C9 hp hwfc (hfc ▸ htl_tr0)
     have hbase_cut:Nat.lor (Nat.lor 0 (a4 false l0)) (a4 false post)=a4 false r:=by
      simp [r,z9]
     have hun:⟨z,cpz,cws⟩ ∈ r6 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (a4 false l0)) r post:=by
      unfold r6
      have hpor':r9 ls a.tt (Nat.xor M a.tt)=true:=by simpa [m5,← hzeq] using hpor_u
      have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hfr':g1 M (Nat.xor M a.tt) ws=true:=by simpa [m5,← hzeq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
      have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,
        Nat.xor (Nat.land m60 b7) a.lo0,Nat.xor (Nat.land m60 b7) a.hi0,
        Nat.land (Nat.xor (Nat.land m60 b7) a.lo0) (Nat.xor (Nat.xor (Nat.land m60 b7) a.lo0) (Nat.xor (Nat.land m60 b7) a.hi0)),
        a.b,a.a,a.c⟩:E)=nw:=by
       simp [nw,hzeq,m63,zlo0,zhi0,e7,m5]
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (a4 false l0)) (a4 false post)) (Nat.land a.hi a.s1) =
        d0 false nw|||a4 false r:=by
       rw [hbase_cut,e3,Nat.or_comm];rfl
      rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
      cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
      . left
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
        have hcut_b:Nat.beq (d0 false nw|||a4 false r) m60=true:=by simpa [Nat.beq_eq,k9] using hcut0
        simp [hle_b,hcut_b]
      . right
        have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d0 false nw|||a4 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,e3,← hcut0,k9,k9]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         change ((d0 false nw).testBit i||(a4 false r).testBit i||(d0 false a).testBit i) =
             ((d0 false nw).testBit i||((d0 false a).testBit i||(a4 false r).testBit i))
         cases (d0 false nw).testBit i <;> cases (a4 false r).testBit i <;> cases (d0 false a).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have hmem_un:⟨z,cpz,cws⟩ ∈ n4 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ n4 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply Hd l0 [] 0 post ⟨z,cpz,cws⟩
       simpa [r] using hun
      rwa [← hws] at htmp
     have hne_cap:Nat.beq ws.length (k+4)=false:=by
      cases hb:Nat.beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [hne_cap,hmem_un,m60,gd],zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por0⟩
theorem M2 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f0 (c1 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,b9 M pairs lanes w) ->
   j4 avM_fn lanes k nb.toNat pz ws ->
   g3 (c1 M) (d5 M) target nb.toNat ls zs (ws.map E.tt).toFinset ->
   zs.length ≤ k ->
   f1 M target (M^^^target) (2^pairs.length - 1) (f2 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=y9 hnd hpor
  cases nb <;> simp [f1,h9,q6,v0,N7,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . unfold f1 h9;simp only [q6,v0,Bool.false_eq_true,↓reduceIte];exact D0 hnd (h8 hpor) hle
   . unfold f1 h9;simp only [q6,v0,↓reduceIte];exact D0 hnd (h8 hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . unfold f1 h9;simp only [q6,v0,Bool.false_eq_true,↓reduceIte];exact L5 hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (h8 hpor) hle
    . unfold f1 h9;simp only [q6,v0,↓reduceIte];exact L5 hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (h8 hpor) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    apply Hg M target (M^^^target) (2^pairs.length - 1) (f2 lanes.length) k nb ⟨ls,pz,ws⟩
     (fun w hw=>Ik (hwf w hw))
    rw [Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [N7,hg]
    . right
      obtain ⟨c,nb',hmem,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Hv hp hL_ok hnd hwf hinv hpor hle hg
      unfold i1
      simp only [Jn]
      by_cases hmono:(!nb||Nat.beq ws.length (k+4))=true
      . simp only [hmono,↓reduceIte] at hmem ⊢
        obtain ⟨hcut_ws,rfl,hcb⟩:=hmem
        have hcb_eq:Nat.beq (a4 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr hcut_ws
        simp only [hcb_eq,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true]
        exact ⟨c,hcb,ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
      . simp only [hmono,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true,List.any_eq_true] at hmem ⊢
        rcases hmem with ⟨rfl,hcb⟩ | ⟨rfl,hcu⟩
        . left;exact ⟨c,hcb,ih true c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
        . right;exact ⟨c,hcu,ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def o5 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*o5 tt rest
def o7 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*o7 tt rest
lemma Gi (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  x5 (o5 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [o5],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold o5
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [j9];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*o5 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e7] using he
    | succ l =>
     rw [j8]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*o5 tt rest)/64 =
       o5 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Gj (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  x5 (o7 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [o7],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold o7
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [j9];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*o7 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e7] using he
    | succ l =>
     rw [j8]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*o7 tt rest)/64 =
       o7 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma x3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,b9 M pairs lanes w) (hlen:ws.length ≤ 63) :
  d4 ws < 64^lanes.length /\
  ∀ l < lanes.length,b2 (d4 ws) l=d9 ws l/\d9 ws l ≤ ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [d4,d9,A5],by simp [d9]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=n9 hwf_w
  have hadd:=K2 lanes.length w.c (d4 rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change b2 (w.c+d4 rest) l=b2 w.c l+d9 rest l /\
   b2 w.c l+d9 rest l ≤ rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def e2:ℕ:=36
def a3:ℕ:=68719476735
def e1:ℕ:=316578340
lemma Iq:a3=2^e2 - 1:=by decide +kernel
lemma q3 (r:ℕ):a3.testBit r=decide (r < e2):=by
 rw [Iq,Nat.testBit_two_pow_sub_one]
def O5:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Kj (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def p4:List (List Bool):=O5.map Kj
def X:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def v5 (M:ℕ):Finset ℕ:=(X.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def a8 (M k:ℕ):Prop:=¬ f0 (c1 M) (d5 M) (e1&&&M) k 1 (v5 M)
def u8 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (l4 pairs w.tt)&&Nat.beq w.hi (l3 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.lo0 (Nat.land w.lo b7)&&Nat.beq w.hi0 (Nat.land w.hi b7) &&
 Nat.beq w.s00 (Nat.land w.s0 b7) &&
 Nat.beq w.a (o5 w.tt lanes)&&Nat.beq w.b (o7 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def v6 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=l4 pairs w
 let hi:=l3 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let lo0:=Nat.land lo b7
 let hi0:=Nat.land hi b7
 let s00:=Nat.land s0 b7
 let a:=o5 w lanes
 let b:=o7 w lanes
 ⟨w,lo,hi,s0,s1,lo0,hi0,s00,a,b,Nat.lor a b⟩
def l9:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then l9 xs acc else l9 xs (x::acc)
lemma A4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:u8 M pairs lanes w=true):b9 M pairs lanes w:=by
 unfold u8 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e7,e3,m5] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,hlo0⟩,hhi0⟩,hs00⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,hlo0,hhi0,hs00,?_,?_,hc⟩
 . rw [ha];exact Gi w.tt lanes
 . rw [hb];exact Gj w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def d8 (E:List (List Bool)) (i:ℕ):ℕ:=p6 (E.map fun w=>w.getD i false)
theorem Hl (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem m8 (E:List (List Bool)) (i r:ℕ) :
  (d8 E i).testBit r=(E.getD r []).getD i false:=by
 rw [d8,D6,Hl]
theorem E4 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem E3 {E:List (List Bool)} {r:ℕ} (h:E.length ≤ r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Hn {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Hm {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem N5 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>step w g)).getD r []=if r < E.length then step (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem E7 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):d8 (E.map (fun w=>step w g)) i=d8 E i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [m8,m8,N5]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Hn (by rw [hl _ (E4 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [E3 (Nat.le_of_not_lt h)]
theorem Hx {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L ≤ i):d8 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [m8,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (E4 h)];exact hi)
 . rw [E3 (Nat.le_of_not_lt h)];rfl
theorem Iw {E:List (List Bool)} (hN:E.length=e2) (i r:ℕ) (hr:e2 ≤ r) :
  (d8 E i).testBit r=false:=by
 rw [m8,E3 (by omega)];rfl
lemma O3 {x:ℕ} (hx:∀ r,e2 ≤ r->x.testBit r=false):x&&&a3=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,q3]
 by_cases h:r < e2 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma O6 {x:ℕ} (hx:∀ r,e2 ≤ r->x.testBit r=false):x|||a3=a3:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,q3]
 by_cases h:r < e2 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def E8 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2
theorem o9 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=e2) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < e2->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (e2 ≤ r->z.testBit r=false)) :
  d8 (E.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [m8,N5]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Hm (w:=E.getD r []) (g:=g)
   rw [hl _ (E4 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def P1:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def m9 (gs:List Gate):ℕ :=
 (gs.filter fun g=>P1 g.op).length
lemma Fk (C:Circuit):m9 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold m9 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 cases g.op <;> rfl
theorem Ia {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=e2) (av:Finset ℕ) (hinv:∀ i,e9 a3 av (d8 E i))
  (g:Gate) (hg:E8 g) :
  ∃ z,(e9 a3 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ c1 a3 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ d5 a3 a)) /\
   d8 (E.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Iw hN
 have hmk:∀ r,e2 ≤ r->a3.testBit r=false:=fun r hr=>by rw [q3];simp;omega
 have hmk':∀ r,r < e2->a3.testBit r=true:=fun r hr=>by rw [q3];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨a3,Or.inl (Or.inr (Or.inl rfl)),o9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),o9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨a3,Or.inl (Or.inr (Or.inl rfl)),o9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d8 E i,Or.inl (hinv i),o9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [m8,GateOp.eval],hi i r⟩
  . refine ⟨d8 E i,Or.inl (hinv i),o9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [m8,GateOp.eval],hi i r⟩
  . refine ⟨a3^^^d8 E i,?_,o9 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:a3^^^d8 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:a3^^^d8 E i=a3
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,d8 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,m8,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d8 E i&&&d8 E j,?_,o9 hl hN _ _ ?_⟩
    . by_cases hz0:d8 E i&&&d8 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d8 E i&&&d8 E j=a3
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,O3 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,O3 (hi i)];exact hinv i
            . by_cases he:d8 E i=d8 E j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [m8,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨d8 E i|||d8 E j,?_,o9 hl hN _ _ ?_⟩
    . by_cases hz0:d8 E i|||d8 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d8 E i|||d8 E j=a3
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,O6 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,O6 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:d8 E i=d8 E j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [m8,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨a3^^^d8 E i,?_,o9 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:a3^^^d8 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:a3^^^d8 E i=a3
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,d8 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,m8,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def x7 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>step w g)) E
theorem Ii (gs:List Gate) :
  ∀ E,x7 gs E=E.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro E;simp [x7]
 | cons g gs ih=>intro E;show x7 gs (E.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Ij (tgt:ℕ) (gs:List Gate) (hg:∀ g ∈ gs,E8 g)
  (ht0:tgt≠0) (ht1:tgt≠a3) :
  ∀ (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),(∀ w ∈ E,w.length=L)->E.length=e2 ->
   (∀ i,e9 a3 av (d8 E i))->∀ o,d8 (x7 gs E) o=tgt ->
   f0 (c1 a3) (d5 a3) tgt gs.length (m9 gs) av:=by
 induction gs with
 | nil =>
  intro L E av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro L E av hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Ia hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 hw0]
  have hN':(E.map (fun w=>step w g)).length=e2:=by simp [hN]
  have hnc_le:m9 gs ≤ m9 (g::gs):=by
   unfold m9;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hnot,a,ha,hz⟩
  . have hinv':∀ i,e9 a3 av (d8 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [E7 hl g hi];exact hinv i
    exact Or.inl (q9 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) hnc_le)
  . have hinv':∀ i,e9 a3 (insert z av) (d8 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [E7 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     q9 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) hnc_le⟩)
  . have hinv':∀ i,e9 a3 (insert z av) (d8 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [E7 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:m9 (g::gs)=m9 gs+1:=by
     unfold m9;rw [List.filter_cons,if_pos (by simp [P1,hnot])];simp
    have hsub:m9 (g::gs) - 1=m9 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     hsub.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Jr:p4.length=e2:=by decide +kernel
lemma P0:∀ w ∈ p4,w.length=12:=by decide +kernel
lemma M4:e1≠0/\e1≠a3/\e1&&&a3=e1:=by decide +kernel
lemma Iz:(List.range 12).all (fun i =>
 let x:=d8 p4 i
 Nat.beq x 0||Nat.beq x a3||(X.map (fun u=>Nat.land u a3)).contains x)=true:=by decide +kernel
def q2 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Gs (i j w k:Nat) :
  (q2 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [q2]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [q2,if_pos h] using h
   . simp only [q2,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [q2,if_pos h] using h.symm
   . simp only [q2,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold q2
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def f5:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>q2 i j (f5 xs w)
def D4:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (D4 xs)
theorem w4 (xs:List (Nat×Nat)) (w k:Nat) :
  (f5 xs w).testBit k=w.testBit (D4 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Gs i j _ k).trans (ih _)
theorem Gq (xs:List (Nat×Nat)):Function.Injective (f5 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(D4 xs).surjective k
 simpa only [w4] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Gp (xs:List (Nat×Nat)) (a b:Nat) :
  f5 xs (a&&&b)=f5 xs a&&&f5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w4,Nat.testBit_land]
theorem Gy (xs:List (Nat×Nat)) (a b:Nat) :
  f5 xs (a|||b)=f5 xs a|||f5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w4,Nat.testBit_lor]
theorem Gr (xs:List (Nat×Nat)) (a b:Nat) :
  f5 xs (a^^^b)=f5 xs a^^^f5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w4,Nat.testBit_xor]
theorem Gk (xs:List (Nat×Nat)):f5 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [w4]
theorem K0 (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  f0 (c1 m) (d5 m) g k nu s ->
  f0 (c1 (f5 xs m)) (d5 (f5 xs m))
   (f5 xs g) k nu (s.image (f5 xs)):=by
 let f:=f5 xs
 have fi:Function.Injective f:=Gq xs
 have z0:f 0=0:=Gk xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Gp xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Gy xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hpos,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Gr xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def f3 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def N (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ f0 (c1 M) (d5 M) (e1&&&M) k 1 (f3 M A)
def q5:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::q5 xs (am/2) else q5 xs (am/2)
def B (am:ℕ):List ℕ:=q5 X am
theorem Gm {M k:ℕ} (h:a8 M k):N M X k:=h
theorem L7 {M k:ℕ} (h:N M X k):a8 M k:=h
theorem In {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):f3 M A ⊆ f3 M A':=by
 intro x hx
 simp only [f3,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem K1 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':N M A' k):N M A k :=
 fun hb=>h' (t6 hb (In h))
theorem Gd {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':N M A' k):N M A k :=
 K1 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem z8 (L:List ℕ):∀ (am a:ℕ),a ∈ q5 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [q5] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [q5] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Fl (am:ℕ) {M k:ℕ} (h:a8 M k):N M (B am) k :=
 K1 (fun a ha=>z8 X am a ha) h
def Y (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K->S ⊆ f3 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ g3 (c1 M) (d5 M) (e1&&&M) 1 0 zs S
theorem C4 {M K:ℕ} {A:List ℕ} (h:Y M A K []) :
  N M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Gx hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem Hf (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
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
   simp only [f3,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def x9 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def f8 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=m3 M target (List.range e2)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (l9 raw []).map (v6 pairs lanes)
def o3 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ):Bool :=
 let pairs:=m3 M target (List.range e2)
 Nat.beq (Nat.land M a3) M &&
 Nat.beq target (Nat.land e1 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f2 lanes.length) &&
 Nat.beq binit (f4 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e1 p.1) 0&&!Nat.beq (Nat.land e1 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K)) &&
 decide (inpw.map E.tt).Nodup &&
 inpw.all (u8 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def Z (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=m3 M target (List.range e2)
 Nat.beq (Nat.land M a3) M &&
 Nat.beq target (Nat.land e1 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f2 lanes.length) &&
 Nat.beq binit (f4 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e1 p.1) 0&&!Nat.beq (Nat.land e1 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K))
theorem Ha (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ) :
  o3 M target ngoal m60 guard binit K lanes inpw A =
   (Z M target ngoal m60 guard binit K lanes &&
   decide (inpw.map E.tt).Nodup &&
   inpw.all (u8 M (m3 M target (List.range e2)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem N2:∀ (xs acc:List ℕ) (y:ℕ),y ∈ l9 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [l9]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [l9,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [l9,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Hb:∀ (xs acc:List ℕ),acc.Nodup->(l9 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [l9];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [l9,if_pos hc];exact ih acc h
  . rw [l9,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Ki (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(v6 pairs lanes w).tt=w:=rfl
theorem If (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (v6 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Ki]
theorem N8 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (f8 M target lanes A).map E.tt =
   l9 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 If _ _ _
theorem Hz {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  u8 M pairs lanes (v6 pairs lanes y)=true:=by
 unfold u8 v6
 simp only [hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem N6 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ f8 M target lanes A) :
  ∃ x ∈ A,w=v6 (m3 M target (List.range e2)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [f8,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(N2 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem D3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:Z M target ngoal m60 guard binit K lanes=true) :
  o3 M target ngoal m60 guard binit K lanes (f8 M target lanes A) A=true:=by
 rw [Ha,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [N8];exact Hb _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=N6 hw
   exact Hz (by rw [e7,e7,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((f8 M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [N8]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (N2 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=N6 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem F {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Io ha hl
theorem Fq {M k1 k2:ℕ} {A:List ℕ} (hle:k1 ≤ k2)
  (h:N M A k2):N M A k1 :=
 fun hb=>h (x0 hb hle (le_refl 1))
theorem Gl {M K:ℕ} {A req req':List ℕ}
  (hsub:req'.all (fun r=>req.contains r)=true) (h:Y M A K req'):Y M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp hsub r hr))) hpor
theorem Fg {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K) :
  Y M A K req:=by
 intro zs S hle hS _ hpor
 exact h (t6 (x0 (J6 (h8 hpor)) hle (le_refl 1)) hS)
theorem N1 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:o3 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>x9 M req l&&n5 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length ≤ K->¬ g3 (c1 M) (d5 M) target 1 0 zs (l.map E.tt).toFinset) :
  Y M A K req:=by
 unfold o3 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e7,m5,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=m3 M target (List.range e2)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=D5 M target (List.range e2)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f0 (c1 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (f3 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e1&&&p.1:=by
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
 have hl_nd:(l.map E.tt).Nodup:=by
  have hsubl:(l.map E.tt).Sublist (inpw.map E.tt):=List.Sublist.map E.tt List.filter_sublist
  exact hnd_inpw.sublist hsubl
 have hwf_l:∀ w ∈ l,b9 M pairs lanes w:=fun w hw =>
  A4 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [f3,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':g3 (c1 M) (d5 M) target 1 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=h8 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=j7 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=z3 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=x3 hwf_l (by omega)
 have hsub_bi:=h5 lanes.length (f4 K lanes) (d4 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:j4 (fun M'=>f3 M' A) lanes K 1 (binit - d4 l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,f3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - d4 l)&&&guard=guard:=by
  rw [hguard]
  exact w7 (avM_fn:=fun M'=>f3 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=t4 hpairs hwf_l htr'
    rw [hl,r7] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < e2,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < e2
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,q3] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < e2,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < e2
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
         rw [Nat.testBit_land,q3] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,D1,x2,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:n5 m60 guard binit K l=true:=by
  unfold n5
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e7]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact t4 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact w5 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact C7 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:x9 M req l=true:=by
  simp only [x9,List.all_eq_true,e7,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>x9 M req l&&n5 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
theorem Fy {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A:List ℕ}
  (hchk:o3 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hSingle:n5 m60 guard binit K inpw=true ->
   !f1 M target ngoal m60 guard K true 0 (Nat.sub binit (d4 inpw)) inpw=true) :
  Y M A K A:=by
 unfold o3 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e7,m5,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=m3 M target (List.range e2)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=D5 M target (List.range e2)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f0 (c1 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (f3 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e1&&&p.1:=by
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
 have hwf_l:∀ w ∈ inpw,b9 M pairs lanes w:=fun w hw=>A4 (hwf_inpw w hw)
 have hl_fs:(inpw.map E.tt).toFinset=S:=by
  rw [← hl_eq]
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [f3,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':g3 (c1 M) (d5 M) target 1 0 zs (inpw.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=h8 hpor'
 have hcard_l:inpw.length ≤ K+1:=by
  have:=j7 htr'
  rw [List.toFinset_card_of_nodup hnd_inpw,List.length_map] at this;omega
 have hbi:=z3 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=x3 hwf_l (by omega)
 have hsub_bi:=h5 lanes.length (f4 K lanes) (d4 inpw) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:j4 (fun M'=>f3 M' A) lanes K 1 (binit - d4 inpw) inpw:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,f3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - d4 inpw)&&&guard=guard:=by
  rw [hguard]
  exact w7 (avM_fn:=fun M'=>f3 M' A) hL_props hnd_inpw hwf_l hinv_l htr' hzs_le
 have hne:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=t4 hpairs hwf_l htr'
    rw [hl,r7] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < e2,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < e2
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,q3] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < e2,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < e2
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
         rw [Nat.testBit_land,q3] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,D1,x2,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:n5 m60 guard binit K inpw=true:=by
  unfold n5
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e7]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq inpw.length (K+1)
    . simp only [Bool.not_false];exact t4 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact w5 hpairs hnd_inpw hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact C7 hpairs hnd_inpw hwf_l htr' hzs_le h
    . rfl
 have h1:=M2 (avM_fn:=fun M'=>f3 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - d4 inpw) zs inpw hnd_inpw hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=hSingle hok
 change !f1 M target ngoal m60 guard K true 0 (binit - d4 inpw) inpw=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem Fp {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hRoot:([⟨0,Nat.sub binit (d4 (f8 M target lanes A)),f8 M target lanes A⟩]:List e6).all
   (fun s=>!f1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K A :=
 Fy (D3 hchk) hL (fun _=>by simpa using hRoot)
theorem Ga {K m:ℕ}
  (hprop:X.all (fun x=>(Nat.land x a3==x)&&(x != 0)&&(x != a3))=true)
  (h:Y a3 (B m) K (B m)) (zs:List ℕ) (hk:zs.length ≤ K) :
  ¬ g3 (c1 a3) (d5 a3) e1 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a3=x/\x≠0/\x≠a3:=by
  have hp:=List.all_eq_true.mp hprop x (z8 X m x hx)
  simpa [Bool.and_eq_true,e7,and_assoc] using hp
 have ht:e1&&&a3=e1:=M4.2.2
 rw [← ht]
 apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
theorem a6 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':N M A' k):N M A k:=Gd h h'
theorem c0 (am:ℕ) {M k:ℕ} (h:a8 M k):N M (B am) k:=Fl am h
theorem J0 {M k1 k2:ℕ} {A:List ℕ} (hle:k1 ≤ k2) (h:N M A k2):N M A k1:=Fq hle h
theorem a9 {M k:ℕ} (h:a8 M k):N M X k:=h
theorem b8 {M k:ℕ} (h:N M X k):a8 M k:=h
theorem d2 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:Y M A' K req) (h2:Y M A K (w::req)):Y M A K req:=Hf w hA h1 h2
theorem d1 {M K:ℕ} {A req req':List ℕ} (hsub:req'.all (fun r=>req.contains r)=true) (h:Y M A K req'):Y M A K req:=Gl hsub h
theorem y1 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K):Y M A K req:=Fg req h
theorem m7 {M K:ℕ} {A:List ℕ} (h:Y M A K []):N M A K:=C4 h
theorem g9 {a b:Bool} (h:(a&&b)=true):a=true:=(Bool.and_eq_true a b ▸ h).1
theorem h7 {a b:Bool} (h:(a&&b)=true):b=true:=(Bool.and_eq_true a b ▸ h).2
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=g9 (g9 (g9 h))
theorem J {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=h7 (g9 (g9 h))
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=h7 (g9 h)
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=h7 h
def B1 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>Nat.land a M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
lemma J4 {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ B1 M A<->x ∈ f3 M A:=by
 simp only [B1,f3,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e7]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def U (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::U (n/4096)
def O (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (f5 xs M) M' &&
 Nat.beq (f5 xs (Nat.land e1 M)) (Nat.land e1 M') &&
 (B1 M A).all (fun x=>(B1 M' A').contains (f5 xs x))
theorem V {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (hchk:O xs M M' A A'=true)
  (h:N M' A' k):N M A k:=by
 unfold O at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e7,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12⟩:=hchk
 intro hb
 have hb':=K0 xs M (e1&&&M) k 1 (f3 M A) hb
 rw [hM,hT] at hb'
 apply h
 apply t6 hb'
 intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
 exact J4.mp (h12 x (J4.mpr hx))
lemma D2:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(q5 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,hnd=>by
  rw [List.nodup_cons] at hnd
  unfold q5
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun hmem=>hnd.1 (z8 xs (m/2) x hmem),D2 xs (m/2) hnd.2⟩
  . exact D2 xs (m/2) hnd.2
def c6 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 Nat.beq (Nat.land M_sub a3) M_sub &&
 !Nat.beq (Nat.land e1 M_sub) 0 &&
 !Nat.beq (Nat.land e1 M_sub) M_sub &&
 Nat.ble K ((A.filter (fun u=>d3 M_sub u)).length+K_sub)
theorem c8 {M_sub K_sub K m:ℕ}
  (hprop:X.all (fun x=>(Nat.land x a3==x)&&(x != 0)&&(x != a3))=true)
  (hnd:X.Nodup)
  (hKill:c6 M_sub K_sub K (B m)=true)
  (hL:N M_sub (B m) K_sub) :
  Y a3 (B m) K (B m):=by
 unfold c6 at hKill
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e7] at hKill
 obtain ⟨⟨⟨hM_sub,ht0_b⟩,ht1_b⟩,hlen_ge⟩:=hKill
 have ht0:e1&&&M_sub≠0:=fun h=>by simp [h] at ht0_b
 have ht1:e1&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:e1&&&a3=e1:=M4.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a3=x/\x≠0/\x≠a3:=by
  have hp:=List.all_eq_true.mp hprop x (z8 X m x hx)
  simpa [Bool.and_eq_true,e7,and_assoc] using hp
 intro zs S hzs_le hS_sub hreq hpor
 rw [ht] at hpor
 have hS_eq:S=(B m).toFinset:=by
  ext x
  constructor
  . intro hx
    have hav:=hS_sub hx
    simp only [f3,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hav
    rcases hav with ⟨⟨u,hu,rfl⟩,_,_⟩
    rw [(valid hu).1];exact List.mem_toFinset.mpr hu
  . intro hx
    have hu:=List.mem_toFinset.mp hx
    have hr:=hreq x hu
    rwa [(valid hu).1] at hr
 subst hS_eq
 have htr:=h8 hpor
 have hav_fs:∀ t ∈ (B m).toFinset,e9 M_sub (f3 M_sub (B m)) (t&&&M_sub):=by
  intro t ht_in
  have hu:=List.mem_toFinset.mp ht_in
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,hbm⟩:=J5 hM_sub ht0 ht1 zs 1 (B m).toFinset (f3 M_sub (B m)) htr hav_fs
 have hnd_m:(B m).Nodup:=D2 X m hnd
 have hflt_eq:((B m).toFinset.filter (fun w=>d3 M_sub w=true)) =
   ((B m).filter (fun w=>d3 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>d3 M_sub w=true)).card =
   ((B m).filter (fun w=>d3 M_sub w)).length:=by
  rw [hflt_eq,List.toFinset_card_of_nodup (hnd_m.filter _)]
 have hmc_le_k:mc ≤ K_sub:=by omega
 exact hL (x0 hbm hmc_le_k (le_refl 1))
def t8 (m60 guard K:ℕ) (req:List ℕ) (M:ℕ) :
  List E->List ℕ->ℕ->ℕ->ℕ->List E->List e6
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List e6) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List e6) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (o8 m60 l) (Nat.beq len K))
       (Nat.beq (a4 false l) m60)
       (Nat.beq len (K+1))))
    (!acc.isEmpty&&Nat.beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List e6) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List e6)
       (Bool.rec (motive:=fun _=>List e6) []
        (t8 m60 guard K req M ws sufsTl len pz cut1 acc)
        (Nat.beq (Nat.lor cut1 suf) m60))
       []
       (req.any (fun r=>Nat.beq (Nat.land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List e6) []
       (q8 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List e6) []
         (q8 (Nat.lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List e6) []
           (t8 m60 guard K req M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (Nat.beq (Nat.lor cut1' suf) m60))
         (Nat.beq (Nat.land pz' guard) guard))
       (Nat.ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def i0 (m60 guard binit K:ℕ) (req:List ℕ) (M:ℕ) (inpw:List E):List e6 :=
 t8 m60 guard K req M inpw (u9 true inpw) 0 binit 0 []
lemma Hw (l1 l2:List E):d4 (l1++l2)=d4 l1+d4 l2:=by
 induction l1 with
 | nil=>simp [d4]
 | cons w ws ih=>change w.c+d4 (ws++l2)=(w.c+d4 ws)+d4 l2;omega
lemma Il {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,k4,k3]
 have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma C5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List E} (hwf:∀ w ∈ ws,b9 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r) :
  (a4 d ws).testBit r=false:=by
 rw [o1]
 simp only [List.any_eq_false]
 intro w hw
 have h1:=Il (hwf w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(hwf w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma J8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,b9 M pairs lanes w) (h:a4 false ws=2^pairs.length - 1) :
  a4 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) h
   rw [hm,o1,List.any_eq_true] at hf
   obtain ⟨w,hw,hws0⟩:=hf
   rw [o1,List.any_eq_true]
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true at hws0
   rw [(hwf w hw).hs0,Nat.testBit_land,Bool.and_eq_true] at hws0
   exact hws0.2
 . have hge:pairs.length ≤ r:=by omega
   rw [C5 hwf r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma J2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List E} (hsub:l2.Sublist ws)
  (hwf1:∀ w ∈ l1,b9 M pairs lanes w) (hwfw:∀ w ∈ ws,b9 M pairs lanes w)
  (hfull:a4 true (l1++l2)=2^pairs.length - 1) :
  Nat.lor (a4 true l1) (a4 true ws)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 change ((a4 true l1)|||(a4 true ws)).testBit r=_
 rw [Nat.testBit_lor]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) hfull
   rw [hm,z9,Nat.testBit_lor,Bool.or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [o1,List.any_eq_true] at h2
     obtain ⟨w,hw,hwr⟩:=h2
     have hws:(a4 true ws).testBit r=true:=by
      rw [o1,List.any_eq_true]
      exact ⟨w,hsub.subset hw,hwr⟩
     rw [hws,Bool.or_true]
 . have hge:pairs.length ≤ r:=by omega
   rw [C5 hwf1 r hge,C5 hwfw r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma Gh {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K)
  {p q:List E} (hwf_p:∀ w ∈ p,b9 M pairs lanes w) (hwf_q:∀ w ∈ q,b9 M pairs lanes w)
  (hlen:(p++q).length ≤ K+1)
  (hg:(f4 K lanes - d4 (p++q))&&&f2 lanes.length=f2 lanes.length) :
  (f4 K lanes - d4 p)&&&f2 lanes.length=f2 lanes.length:=by
 have hbi:=z3 K lanes (by omega)
  (fun r hr=>⟨(hL_bnd r hr).1,by have:=(hL_bnd r hr).2;omega⟩)
 have hwf_pq:∀ w ∈ p++q,b9 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact hwf_p w hp
  . exact hwf_q w hq
 have hsc_pq:=x3 hwf_pq (by omega)
 have hsc_p:=x3 hwf_p (by simp at hlen;omega)
 have hsub_pq:=h5 lanes.length (f4 K lanes) (d4 (p++q)) hbi.1 hsc_pq.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_pq.2 idx hidx).1];have:=(hsc_pq.2 idx hidx).2;omega)
 have hsub_p:=h5 lanes.length (f4 K lanes) (d4 p) hbi.1 hsc_p.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_p.2 idx hidx).1];have:=(hsc_p.2 idx hidx).2;simp at hlen;omega)
 rw [p7 lanes.length _ hsub_pq.1] at hg
 rw [p7 lanes.length _ hsub_p.1]
 intro idx hidx
 have h1:=hg idx hidx
 rw [hsub_pq.2 idx hidx,(hsc_pq.2 idx hidx).1] at h1
 rw [hsub_p.2 idx hidx,(hsc_p.2 idx hidx).1]
 have hle_sl:d9 p idx ≤ d9 (p++q) idx:=by
  clear h1 hsub_pq hsub_p hsc_pq hsc_p hbi hg hwf_pq hwf_p hwf_q hlen
  induction p with
  | nil=>simp [d9]
  | cons w ws ih=>simp only [List.cons_append,d9];exact Nat.add_le_add_left ih _
 omega
lemma J3 {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K) :
  ∀ (ws acc l2:List E),
   l2.Sublist ws ->
   ((acc.reverse++ws).map E.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,b9 M pairs lanes w) ->
   x9 M req (acc.reverse++l2)=true ->
   n5 (2^pairs.length - 1) (f2 lanes.length) (f4 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,f4 K lanes - d4 (acc.reverse++l2),acc.reverse++l2⟩:e6) ∈
    t8 (2^pairs.length - 1) (f2 lanes.length) K req M ws (u9 true ws)
     acc.length (f4 K lanes - d4 acc.reverse) (a4 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 hsub _ hwf _ hok
  cases hsub
  simp only [List.append_nil] at hwf hok ⊢
  unfold n5 at hok
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,e7] at hok
  obtain ⟨⟨⟨⟨hne,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=hok
  have hacc_ne:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at hne
   | cons _ _=>rfl
  have hcut1:a4 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact J8 hwf hnc
  unfold t8
  have hcond1:(!acc.isEmpty&&Nat.beq (a4 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [hacc_ne,hcut1]
  have hcond2:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (o8 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
    (Nat.beq (a4 false acc.reverse) (2^pairs.length - 1))
    (Nat.beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [d7,Bool.false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [d7,↓reduceIte]
       have hKeq:acc.length=K:=Nat.beq_eq.mp h2
       simp [hKeq] at hdj;exact hdj
   . simp only [d7,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [hcond1]
  change (⟨0,f4 K lanes - d4 acc.reverse,acc.reverse⟩:e6) ∈
   Bool.rec (motive:=fun _=>List e6) [] [⟨0,f4 K lanes - d4 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (o8 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
     (Nat.beq (a4 false acc.reverse) (2^pairs.length - 1))
     (Nat.beq acc.length (K+1)))
  rw [hcond2]
  exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 hsub hnd hwf hreq hok
  have hwf_acc:∀ x ∈ acc.reverse,b9 M pairs lanes x:=fun x hx=>hwf x (List.mem_append_left _ hx)
  have hwf_w:b9 M pairs lanes w:=hwf w (List.mem_append_right _ (List.mem_cons_self))
  have hwf_ws:∀ x ∈ ws,b9 M pairs lanes x:=fun x hx=>hwf x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hwf_l:∀ x ∈ acc.reverse++l2,b9 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact hwf_acc x ha
   . exact hwf x (List.mem_append_right _ (hsub.subset hl))
  have hok_u:=hok
  unfold n5 at hok_u
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,e7] at hok_u
  have hcut_full:a4 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact J8 hwf_l hnc
  rw [Hu true (w::ws)]
  unfold t8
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
      . exact hnd2.1 ((List.Sublist.map E.tt hsub').subset h_in_l2)
   have hsuf_ok:Nat.lor (a4 true acc.reverse) (a4 true ws)=2^pairs.length - 1 :=
    J2 hsub' hwf_acc hwf_ws hcut_full
   simp only [hnot_req,hsuf_ok,Nat.beq_refl,d7,Bool.false_eq_true,↓reduceIte]
   have hnd':((acc.reverse++ws).map E.tt).Nodup:=by
    have hsub_all:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact hnd.sublist (hsub_all.map E.tt)
   have hwf':∀ x ∈ acc.reverse++ws,b9 M pairs lanes x:=fun x hx=>by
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
   have hsum_w:d4 (w::acc).reverse=d4 acc.reverse+w.c:=by
    rw [List.reverse_cons,Hw];change d4 acc.reverse+(w.c+0)=_;omega
   have hpz_eq:Nat.sub (f4 K lanes - d4 acc.reverse) w.c =
     f4 K lanes - d4 (w::acc).reverse:=by
    rw [hsum_w];exact Nat.sub_sub _ _ _
   have hwf_wacc:∀ x ∈ (w::acc).reverse,b9 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact hwf_acc x ha
    . exact hwf_w
   have hwf_l2':∀ x ∈ l2',b9 M pairs lanes x:=fun x hx=>hwf_ws x (hsub'.subset hx)
   have hgd_pref:(f4 K lanes - d4 (w::acc).reverse)&&&f2 lanes.length =
     f2 lanes.length:=by
    apply Gh hK15 hL_bnd hwf_wacc hwf_l2'
    . rw [happ];exact hok_u.1.1.1.2
    . rw [happ];exact hok_u.1.1.2
   have hcut1_eq:Nat.lor (a4 true acc.reverse) w.s1=a4 true (w::acc).reverse:=by
    rw [List.reverse_cons,z9]
    change (a4 true acc.reverse)|||w.s1=(a4 true acc.reverse)|||(w.s1|||0)
    simp
   have hsuf_ok:Nat.lor (a4 true (w::acc).reverse) (a4 true ws)=2^pairs.length - 1:=by
    apply J2 hsub' hwf_wacc hwf_ws
    rw [happ];exact hcut_full
   simp only [hlen_succ,d7,↓reduceIte,q6,hpz_eq,e7,hgd_pref,Nat.beq_refl,hcut1_eq,hsuf_ok]
   have hnd':(((w::acc).reverse++ws).map E.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using hnd
   have hwf':∀ x ∈ (w::acc).reverse++ws,b9 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using hwf
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [happ];exact hreq) (by rw [happ];exact hok)
   simpa [happ] using hres
theorem Gz {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:o3 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hRoots:(i0 m60 guard binit K req M inpw).all
   (fun s=>!f1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K req:=by
 have hchk0:=hchk
 unfold o3 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e7,m5,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=m3 M target (List.range e2)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=D5 M target (List.range e2)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f0 (c1 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (f3 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e1&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=fun p hp=>⟨(hL_chk p hp).1.2,(hL_chk p hp).2⟩
 have hwf_all:∀ w ∈ inpw,b9 M pairs lanes w:=fun w hw=>A4 (hwf_inpw w hw)
 apply N1 hchk0 hL
 intro l hl zs hzs_le hpor'
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist inpw:=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,binit - d4 l,l⟩:e6) ∈ i0 m60 guard binit K req M inpw:=by
  unfold i0
  rw [hm60,hguard,hbinit]
  have h1:=J3 hK15 hL_bnd inpw [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,hguard,hbinit] using hok_l)
  simpa [d4,a4] using h1
 have hwf_l:∀ w ∈ l,b9 M pairs lanes w:=fun w hw=>hwf_all w (hl_sub.subset hw)
 have hl_nd:(l.map E.tt).Nodup:=hnd_inpw.sublist (hl_sub.map E.tt)
 have htr':=h8 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=j7 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=z3 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=x3 hwf_l (by omega)
 have hsub_bi:=h5 lanes.length (f4 K lanes) (d4 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:j4 (fun M'=>f3 M' A) lanes K 1 (binit - d4 l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,f3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
 have h1:=M2 (avM_fn:=fun M'=>f3 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - d4 l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨0,binit - d4 l,l⟩ hmem_gen
 change !f1 M target ngoal m60 guard K true 0 (binit - d4 l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem c4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hRoots:(i0 m60 guard binit K req M (f8 M target lanes A)).all
   (fun s=>!f1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K req :=
 Gz (D3 hchk) hL hRoots
theorem b4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hRoots:(i0 m60 guard binit K [] M (f8 M target lanes A)).all
   (fun s=>!f1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  N M A K :=
 C4 (c4 hchk hL hRoots)
theorem g5 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,a8 p.1 (p.2 - 1))
  (hRoots:(i0 m60 guard binit K [] M (f8 M target lanes X)).all
   (fun s=>!f1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a8 M K :=
 L7 (b4 hchk (fun p hp=>Gm (hL p hp)) hRoots)
abbrev r8 (cell target ngoal m60 guard k:ℕ) (s:e6):Bool :=
 !f1 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev u5 (cell target ngoal m60 guard k:ℕ) (q:Bool×e6):Bool :=
 !f1 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a2 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (i0 M60 GD BI K req M (f8 M T L A)).all (r8 M T NG M60 GD K)
theorem Hs {K m60 ngoal:ℕ} {masks:List ℕ}
  (hchk:Z a3 e1 ngoal m60 0 0 K []=true)
  (hprop:X.all (fun x=>(Nat.land x a3==x)&&(x != 0)&&(x != a3))=true)
  (hcov:(i0 m60 0 0 K [] a3 (f8 a3 e1 [] X)).all
   (fun s=>masks.any (fun m=>s.ws.map E.tt==B m))=true)
  (every:∀ m ∈ masks,Y a3 (B m) K (B m)) :
  a8 a3 K:=by
 have hchkA:=D3 (A:=X) hchk
 have hchk0:=hchkA
 unfold o3 at hchkA
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e7,m5,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=m3 a3 e1 (List.range e2)
 have hwf_all:∀ w ∈ f8 a3 e1 [] X,b9 a3 pairs [] w :=
  fun w hw=>A4 (hwf_inpw w hw)
 apply L7
 apply C4
 apply N1 hchk0 a1
 intro l hl zs hz hp
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist (f8 a3 e1 [] X):=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,0 - d4 l,l⟩:e6) ∈
   i0 m60 0 0 K [] a3 (f8 a3 e1 [] X):=by
  unfold i0
  have h1:=J3 (lanes:=[]) hK15 (fun _ h=>by cases h)
   (f8 a3 e1 [] X) [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,f2,f4] using hok_l)
  rw [hm60]
  simpa [d4,a4,f2,f4] using h1
 have h:=List.all_eq_true.mp hcov ⟨0,0 - d4 l,l⟩ hmem_gen
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Ga hprop (every m hm) zs hz hp
abbrev ac:=[(119304199,9)]
abbrev ad:=B 4094
abbrev ae:=B 3967
abbrev af:=B 4087
abbrev ag:=B 2047
abbrev ah:=B 4063
abbrev ai:=B 4093
abbrev aj:=B 3583
abbrev ak:=B 3839
abbrev al:=B 4079
abbrev an:=B 4031
abbrev ao:=B 4091
abbrev ap:=B 3935
abbrev aq:=B 2015
abbrev ar:=B 3959
abbrev au:=B 3823
abbrev aw:=B 3999
abbrev ax:=B 3951
abbrev ay:=B 4023
abbrev az:=B 3966
abbrev aF:=B 3835
abbrev aN:=B 3055
abbrev bc:=B 4015
abbrev bd:=B 3551
abbrev be:=B 4030
abbrev bf:=B 3963
abbrev bg:=B 3965
abbrev bh:=B 3807
abbrev bi:=B 4029
abbrev bj:=B 4027
abbrev bk:=B 3838
abbrev bl:=B 3582
abbrev bn:=B 3071
abbrev bo:=B 3039
abbrev bp:=B 2911
abbrev bq:=B 2039
abbrev br:=B 3831
abbrev bs:=0xffffffffffffffffffffffff
abbrev bt:=8726282760
abbrev bu:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev bv:=4363141380
abbrev bw:=1056964608
abbrev bx:=0x7fffffffffffffff
abbrev bz:=2181570690
abbrev bL:=34905131040
abbrev bR:=1090785345
abbrev ca:=0x7ffffffffffffffffffffffff
abbrev cb:=255652815
abbrev cc:=0x6006816426c370474520738d51381f
abbrev cd:=255651855
abbrev ce:=251720655
abbrev cf:=0x1801813026034847851c63486494ca7cb64c60d3ce6cf5508517d27938547555d68d76da85c81d8e2
abbrev cg:=51266911215
abbrev ch:=0x7fffffffffffff
abbrev ci:=46903769792
abbrev cj:=0x20820820820820820820820820820820
abbrev ck:=0x1801c12422032842c548c4cd54e50f5905d16da860
abbrev cl:=0x7ffffffff
abbrev cm:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev cn:=258048
abbrev co:=0x820820820
abbrev cp:=0x7ffffffffffffffffffffff
abbrev cq:=220225995
abbrev cr:=46903767083
abbrev cs:=788724719
abbrev ct:=35426820
abbrev cu:=255652800
abbrev cv:=0x401c16423434c47c51c660830948a78b7cc78d74e44f5d08d16526136947556968177987d96da8db75c85d8608e2
abbrev cw:=16515072
abbrev cx:=0x820820
abbrev cy:=0xc16066c768864970a74b48c54d50e4cf5905d185f
abbrev cz:=46182349547
abbrev da:=0xfffffffff
abbrev db:=238551950
abbrev dc:=187478720
abbrev dd:=117469191
abbrev de:=0xfffffffffffffffffffff
abbrev df:=0x20820820820820820820820820820
abbrev dg:=51222962635
abbrev dh:=0xfffffffffffffff
abbrev di:=184595136
abbrev dj:=54093
abbrev dk:=0x6006816427436c47052072c92ca38d44f4506126536947157566d769981f8e18e2
abbrev dl:=119304199
abbrev dm:=11814089408
abbrev dn:=0x3fffffffffffff
abbrev dp:=3461965
abbrev dq:=0xffffffff
abbrev dr:=0x20820820
abbrev ds:=220225547
abbrev dt:=46860869824
abbrev du:=42530404839
abbrev dv:=11998638784
abbrev dw:=35426308
abbrev dx:=20805
abbrev dy:=11998638080
abbrev dz:=0x1801c12422032842c548c4cd54e50f5905d17987d985a81b89c8dd
abbrev ea:=0xfffff
abbrev eb:=0x6c06016427436847057466c760870964a68b70c74d6ce68f6106516927137546556d661765869971a71b75c85e85f8608e18e2
abbrev ec:=3994575
abbrev ed:=38168312000
abbrev ee:=0x20820820820
abbrev ef:=0x1c07c16427c33444c520680768864938a50b50c8cd74e4cf4505d16927936148156166976588596da7db79c81d81e89f8e1
abbrev eg:=0x18060130218378448520668738830980a50b68c64d64e60f7d04d16926d36146558566578187197da79b89c85d81e85f8e2
abbrev eh:=43948580
abbrev ei:=0x7808017c28438848c520738d5137987d981a85b89c8dd81f
abbrev ej:=0x6006816426c370474520738d6126536946d571675769981f
abbrev ek:=0x401c16423434c47c53462476c83c954a84b7cc84d74e44f5d08d18d28536147d58d67976586d975b75c81d85e8e2
abbrev el:=218128843
abbrev em:=187478027
abbrev en:=42899968
abbrev eo:=0x5005814c25435c44853864073483c944a30b4cc5cd58e54f4905115d25135d45d669871971a75c81e89f8a08e2
abbrev ep:=0x2001812421c32842c56866076c864970a74b50c48d54e4cf5905d16526d36146957167576986996da81e81f860
abbrev er:=0x7c01c16421c33444c580620768864938a50b78c80d60e7cf7904918926137148157967978586da7dc81d8de
abbrev es:=0x1c07c16423437c44c578760830978a48b48c8cd74e44f4d05d16128136947556566978596da8dc89f8e08e1
abbrev et:=0x403416421c34c47c51c63c76c854a84b7cc44d74e84f5d08d18d27d36148558d679765875975c81d7de8e2
abbrev eu:=0x401c16423437c44c51c660830978a48b4cc48d74e44f8d05d16526136947558166976586da85c7de8608e1
abbrev ev:=721599211
abbrev ew:=251659215
abbrev ex:=0x7808417c28038848c57868078487c988a8cb48c54d4ce50f5905d15135547987d981a85b89c8dd85f860
abbrev ey:=0x1802012421c32842c56066876c864970a74b48c50d54e4cf5905d16126536946d57167576d96da81f860
abbrev ez:=46860869643
abbrev fa:=45812981760
abbrev fb:=45108338730
abbrev fc:=41439725990
abbrev fd:=16361779215
abbrev fe:=3461133
abbrev ff:=0xffffffffffffffff
abbrev fg:=33591812
abbrev fh:=0x6006816427436c470560664768870974a6cb38d44f4506126936546d571675775b75c81f8e18e2
abbrev fj:=754999755
abbrev fk:=187478731
abbrev fl:=2929355
abbrev fm:=2929344
abbrev fo:=2928651
abbrev fp:=0x2003816835048051c63473886494ca7cb34c60f4907917d27938147555d68d765875c85d8e2
abbrev fq:=0xc03c12425436c48453c63473484c964a7cb4cc38d50f6908115526167976d869989d85e81f
abbrev fr:=46903593707
abbrev fs:=45812812416
abbrev ft:=39728601445
abbrev fu:=766955565
abbrev fv:=715655808
abbrev fw:=620910949
abbrev fx:=587345955
abbrev fy:=187478016
abbrev fz:=0x20820820820820
abbrev fS:=51130368
abbrev fT:=33724964
abbrev fU:=0x6006c16426837047456066876c864970a74b48c54d4ce50f5905d151355485f860
abbrev fV:=0x3403013c23834044453063473883c940a44b4cc48d54e50f5905d16586da7de860
abbrev fW:=654471207
abbrev fX:=596520995
abbrev fY:=46173003979
abbrev fZ:=42530402343
abbrev ga:=42496713155
abbrev gb:=234938382
abbrev gc:=234881934
abbrev gf:=220225984
abbrev gg:=11814088704
abbrev gh:=0x820820820820820820820
abbrev gi:=0x3802016835048053466494ca7cb60f4907917927d38147555d68d775c85d8e2
abbrev gj:=0x1c06423434c47c560830948a78b6ce5508516126536946d569681771a89d8a0
abbrev gk:=0xc02413c25436c48452463484c964a7cb3cc50f6908115526167976d889d85e
abbrev gl:=34378240
abbrev gm:=0x820820820820
abbrev gn:=0x1802411c22032842c520724848c54d4ce50f5905d15135546d96da85f860
abbrev gp:=0x401c664c60d68e6cf7107514d27de
abbrev gq:=755161965
abbrev gr:=654313959
abbrev gu:=0x20820
abbrev gv:=46182349504
abbrev gw:=42897440
abbrev gx:=39728599077
abbrev gy:=35426816
abbrev gz:=11998593024
abbrev gA:=3727374
abbrev gB:=3670926
abbrev gC:=1863687
abbrev gD:=704645802
abbrev gE:=620908581
abbrev gF:=255591375
abbrev gG:=238608398
abbrev gH:=238551936
abbrev gI:=221564941
abbrev gJ:=49932
abbrev gK:=11451072
abbrev gL:=0x1c01812422032842c54cc48d54e50f5905d16586da7de860
abbrev gM:=9345568
abbrev gN:=45771
abbrev gO:=3461952
abbrev gP:=13962105664
abbrev gQ:=13962104845
abbrev gR:=1331205
abbrev gS:=0x20050138368480548730960a78b54d6d08516567d789d
abbrev gT:=0x1c06423434c47c560830948a78b6ce55085171489781d
abbrev gU:=83910659
abbrev gV:=704815146
abbrev gW:=637536640
abbrev gX:=62415
abbrev gY:=587348160
abbrev gZ:=201327372
abbrev hB:=187433664
abbrev hC:=11980845
abbrev hE:=117469184
abbrev hG:=0xffffffffffffff
abbrev hH:=7633661959
abbrev hI:=83906885
abbrev hJ:=83906565
abbrev hO:=45812809770
abbrev hQ:=45108169386
abbrev hU:=37581109440
abbrev hV:=33691684
abbrev hW:=187245
abbrev hX:=16361780175
abbrev hY:=16361779200
abbrev hZ:=16110121935
abbrev ia:=15270937486
abbrev ib:=0x7987d981a85b89c8dd
abbrev ic:=0x10110228728840d40e59359471971a89f8a0
abbrev ie:=889409589
abbrev ig:=771940398
abbrev ii:=771754926
abbrev ij:=654473703
abbrev ik:=587204800
abbrev il:=587202595
abbrev im:=3408717
abbrev io:=238608384
abbrev ip:=234938368
abbrev iq:=2113865
abbrev ir:=201375756
abbrev it:=1872388
abbrev iu:=0xfffffffffffffffffffffffffffffffffff
abbrev iv:=0x3ffff
abbrev iw:=0xffffffffffffffffffffffffffffffff
abbrev ix:=0x259618a28a59249a69a79e59659629e5
abbrev iy:=42864672
abbrev iz:=35393540
abbrev iA:=35127812
abbrev iB:=2928640
abbrev iC:=2359881
abbrev iD:=0x3803413023c340444520651269881e
abbrev iE:=0x218639a69249259249249249218a2
abbrev iF:=754977645
abbrev iG:=255651840
abbrev iH:=255590415
abbrev iI:=238551054
abbrev iJ:=218157901
abbrev iK:=137252
abbrev iL:=119275527
abbrev iM:=62174764608
abbrev iN:=50175937454
abbrev iO:=46903593664
abbrev iP:=46860861643
abbrev iQ:=46171077355
abbrev iR:=45108338688
abbrev iS:=45097331370
abbrev iT:=45097328682
abbrev iU:=44034165353
abbrev iV:=44034165312
abbrev iW:=44034162729
abbrev iX:=42540628455
abbrev iY:=42496712707
abbrev iZ:=41876093415
abbrev ja:=39738300773
abbrev jb:=39728464193
abbrev jc:=38177484835
abbrev jd:=37380
abbrev je:=11964260544
abbrev jf:=9867300
abbrev jg:=3461120
abbrev jh:=2122187
abbrev ji:=2113545
abbrev jj:=1348100
abbrev jk:=0xfffffffffffffffffffffffff
abbrev jl:=42732064
abbrev jm:=153957
abbrev jn:=956538489
abbrev jo:=766958445
abbrev jp:=757088265
abbrev jq:=754991433
abbrev jr:=749912064
abbrev js:=738200364
abbrev jt:=732871360
abbrev ju:=704645760
abbrev jv:=664694823
abbrev jw:=654473664
abbrev jx:=630607909
abbrev jy:=620910912
abbrev jz:=596377635
abbrev jA:=553656323
abbrev jB:=316578340
abbrev jC:=234881920
abbrev jD:=220201419
abbrev jE:=203424138
abbrev jF:=184595147
abbrev jG:=184594432
abbrev jH:=184550080
abbrev jI:=153100491
abbrev jJ:=102236166
abbrev jK:=100663686
abbrev jL:=0x8628a69a69a68e49218a6
abbrev jM:=0x8618628a4965965964922
abbrev jN:=823808
abbrev jO:=170532
abbrev jP:=151589
lemma c7:X.all (fun x=>(Nat.land x a3==x)&&(x != 0)&&(x != a3))=true:=by decide +kernel
lemma c9:X.Nodup:=by decide +kernel
abbrev Ex:List (ℕ×ℕ):=[]
abbrev Ey:=[(fy,7)]
abbrev Ez:=[(dy,8)]
abbrev Fa:List (ℕ×ℕ):=[]
abbrev Cn:=[(dy,8),(ed,7),(iO,9),(fa,8)]
abbrev Co:List (ℕ×ℕ):=[]
abbrev Cp:List (ℕ×ℕ):=[]
abbrev Cq:=[(dx,5)]
abbrev Cr:=[(gZ,5),(167772810,5),(gH,7),(gB,7)]
abbrev Cs:=[(fW,9)]
abbrev Ct:=[(gZ,5),(jK,5)]
abbrev Cu:=[(jK,5)]
abbrev Cv:=[(15267267470,7),(15270937472,7)]
abbrev Cw:=[(fc,7),(hO,7),(fs,8),(50163878830,9),(ia,9)]
abbrev Cx:List (ℕ×ℕ):=[]
abbrev Cy:=[(iB,4)]
abbrev Cz:=[(gx,6)]
abbrev Da:=[(ft,8)]
abbrev Db:=[(44034333289,9)]
abbrev Dc:=[(gI,8)]
abbrev Dd:=[(gv,9)]
abbrev De:=[(gg,6)]
abbrev Df:=[(dm,8)]
abbrev Dg:=[(gv,9)]
abbrev Dh:List (ℕ×ℕ):=[]
abbrev Di:=[(iB,4)]
abbrev Dj:=[(gE,5)]
abbrev Dk:=[(iT,4)]
abbrev Dl:=[(hU,4),(iS,5)]
abbrev Dm:List (ℕ×ℕ):=[]
abbrev Dn:=[(fo,5),(gN,4),(fm,6)]
abbrev Do:=[(gE,5),(620759397,4)]
abbrev Dp:=[(gN,4)]
abbrev Dq:=[(hU,4),(44034333248,6),(iR,5),(iQ,7),(dm,7),(iU,7),(hQ,7),(fb,7),(44034330665,5)]
abbrev Dr:=[(dy,8),(hO,7),(fa,8),(fb,7),(gV,7),(fx,7)]
abbrev Ds:=[(41876090919,7)]
abbrev Dt:=[(15270993934,9),(15267323918,7),(hH,7),(gQ,8),(16361717775,8)]
abbrev Du:List (ℕ×ℕ):=[]
abbrev Dv:=[(hO,7),(hQ,7),(fs,8),(gD,7),(11998593728,7),(gz,5)]
abbrev Dw:=[(fc,7),(fW,9),(ed,7),(fx,7),(637689894,7),(hH,7)]
abbrev Dx:=[(50176122880,9),(iM,11),(65447116860,11),(cz,10),(cr,11),(fd,11),(fr,11),(du,11)]
abbrev Dy:=[(gA,7),(gB,7),(dm,8),(gP,8)]
abbrev P5:List (ℕ×ℕ):=[]
abbrev P6:=[(204473088,5),(2622090,5),(170394240,4)]
abbrev P7:=[(41439879206,7),(38168309795,7),(gx,5),(fW,8)]
abbrev P8:=[(ft,8),(fc,7),(ed,7),(fZ,9)]
abbrev P9:=[(du,11)]
abbrev Q0:=[(iX,12)]
abbrev Q1:=[(hZ,11)]
abbrev Q2:=[(fd,11)]
abbrev Q3:=[(ci,11)]
abbrev Q4:=[(dm,8),(dy,8)]
abbrev Q5:=[(dv,10)]
abbrev Q6:=[(ci,11)]
abbrev Q7:=[(gJ,4)]
abbrev Q8:=[(dj,6)]
abbrev Q9:=[(fm,6)]
abbrev R0:=[(gE,5),(jr,5),(gI,7),(hC,7)]
abbrev R1:=[(dj,6)]
abbrev R2:=[(jy,4),(gE,5),(dj,6),(js,5),(687868521,4),(hW,7)]
abbrev R3:=[(dj,6),(gO,6),(fe,6),(im,6)]
abbrev R4:=[(hC,7),(hW,7),(11983680,7),(11799405,7),(dp,8)]
abbrev R5:=[(fu,8),(gI,7),(gE,5),(jr,5),(jy,4),(698613801,4),(698616384,5),(766958400,8),(gq,8),(766774125,8),(11983725,9)]
abbrev R6:=[(gK,7),(704815104,4),(gY,6),(fv,6),(715825152,6),(dc,8),(596523200,7)]
abbrev R7:=[(ed,7),(fs,7),(iV,5),(fa,7),(jt,9)]
abbrev R8:=[(dm,8),(dc,8)]
abbrev R9:=[(iO,9),(fy,7)]
abbrev S0:=[(dc,8),(fl,7)]
abbrev S1:=[(dv,9)]
abbrev S2:=[(ed,6),(iV,5),(fa,7),(fs,7),(dm,7),(iR,5),(hU,4),(dc,8)]
abbrev S3:=[(fb,8)]
abbrev S4:=[(fa,7),(fb,7),(732692523,7),(iW,4),(dy,7)]
abbrev S5:=[(dy,8)]
abbrev S6:=[(fb,7),(dy,7),(fa,7),(iT,4),(iW,4),(fx,6),(gz,4),(gg,5),(37581107235,4),(715653162,5)]
abbrev S7:=[(gA,7),(gB,7),(dp,8),(57358,5),(910,5),(gO,7),(fl,8)]
abbrev S8:=[(ec,10),(cu,10)]
abbrev S9:=[(fy,7),(ip,5),(hE,5)]
abbrev T0:=[(iG,9)]
abbrev T1:List (ℕ×ℕ):=[]
abbrev T2:=[(jJ,5),(fS,5)]
abbrev T3:=ac
abbrev T4:List (ℕ×ℕ):=[]
abbrev T5:=[(dd,8)]
abbrev T6:=ac
abbrev T7:List (ℕ×ℕ):=[]
abbrev T8:=[(fy,7),(ip,5),(hE,5),(jJ,5),(fS,5),(gA,6),(jG,5)]
abbrev T9:=[(iG,9)]
abbrev U0:=[(fy,7),(fS,5),(fm,7),(gH,6)]
abbrev U1:=[(dj,7)]
abbrev U2:=[(dc,8),(fm,6),(gH,7),(251720640,8)]
abbrev U3:=[(jg,5),(gR,5)]
abbrev U4:=[(fe,8)]
abbrev U5:=[(dc,9)]
abbrev U6:=[(ip,5),(fS,5),(fy,7),(jC,5),(jH,5),(di,7)]
abbrev U7:=[(cd,10),(ec,10)]
abbrev U8:=[(221565773,10)]
abbrev U9:List (ℕ×ℕ):=[]
abbrev V0:=[(iC,5),(gO,7),(fe,7)]
abbrev V1:=[(dc,9)]
abbrev V2:=[(fk,10)]
abbrev V3:=[(fS,5),(di,7)]
abbrev V4:=[(dp,9)]
abbrev V5:=[(ec,10)]
abbrev V6:=[(dp,9)]
abbrev V7:=[(gA,7),(io,7)]
abbrev V8:=[(fS,5),(gR,5),(gI,7),(hE,5)]
abbrev V9:=[(gA,6),(fe,6),(fy,6),(iI,5),(io,6)]
abbrev W0:=[(dp,8),(dc,8),(fS,5),(dj,6),(im,6),(gR,5),(2396736,5),(117469639,7),(cd,9)]
abbrev W1:=[(cu,10),(cd,10)]
abbrev W2:=[(gc,8)]
abbrev W3:=[(jG,5),(jH,5)]
abbrev W4:=[(di,8)]
abbrev W5:=[(gX,9)]
abbrev W6:=[(gb,8)]
abbrev W7:=[(dd,8)]
abbrev W8:=[(ew,7),(gZ,5),(gJ,5),(dx,5),(dj,7),(ir,5),(hJ,5)]
abbrev W9:=[(ce,10)]
abbrev X0:=[(gG,9)]
abbrev X1:=[(db,9)]
abbrev X2:=[(ce,10)]
abbrev X3:=ac
abbrev X4:=[(gR,4)]
abbrev X5:=[(iI,5),(iL,6)]
abbrev X6:=[(iL,6),(gC,6),(119304192,6)]
abbrev X7:=[(204521472,5),(jg,5),(iB,5),(2662410,5),(gG,8),(iH,7),(dl,8)]
abbrev X8:=[(cd,10)]
abbrev X9:=[(gA,6),(gB,6),(fm,6),(fl,7),(dp,8),(2663040,4)]
abbrev Y0:=[(dc,8),(dp,8),(cd,9),(gH,6),(gA,6),(gO,6),(fe,6),(im,6),(fm,6),(dj,6),(iI,5),(gB,6),(di,6),(hB,6),(187432971,4),(221511693,4),(em,7),(cu,9),(ec,9)]
abbrev Y1:=[(cb,11)]
abbrev Y2:=[(fb,7),(gx,5),(cz,10),(dm,7),(iU,7),(hQ,7),(ft,7),(47244820524,5),(47244643116,5),(fc,6),(ed,6),(15036056462,6),(48330365760,8),(48330362925,8),(fs,7),(48330365805,10),(ci,10),(cr,10),(hX,11),(gQ,7),(gP,7)]
abbrev Y3:=[(iC,5),(hB,6),(iL,6),(db,8)]
abbrev Y4:=[(gJ,4)]
abbrev Y5:=[(jz,6),(596520960,5)]
abbrev Y6:=[(fX,8)]
abbrev Y7:=[(js,5),(gE,5),(fw,7),(hW,8)]
abbrev Y8:=[(fW,8),(gY,6),(fx,6),(704643114,5),(637689856,5),(gW,5),(ik,5),(il,5),(jm,6),(ii,8),(ig,8),(ij,9),(195567,9),(gq,9)]
abbrev Y9:=[(939753528,8),(939527736,8),(822287424,8),(419534400,8)]
abbrev Z0:=[(ev,11)]
abbrev Z1:=[(hJ,5)]
abbrev Z2:=[(gb,8),(dd,8),(hI,6),(57358,5),(28679,5),(ir,5),(53261,5),(dj,7),(hJ,5)]
abbrev Z3:=[(ce,11)]
abbrev Z4:=[(di,7),(167813760,5),(gV,7),(gD,7),(gY,7),(fx,7)]
abbrev Z5:=[(db,9),(153354816,5),(iC,5),(hB,7),(im,7),(ew,7)]
abbrev Z6:=[(gD,7),(jC,5),(gc,8),(jw,8),(gW,5),(ju,5),(ev,10),(ij,10)]
abbrev Z7:=[(di,7),(dd,8),(dj,7),(gc,8),(gb,8)]
abbrev Z8:=[(ce,11)]
abbrev Z9:=[(ip,5),(fW,9),(ev,10),(gV,7),(gD,7),(jw,8),(ju,5),(gW,5),(il,5),(ik,5),(587345920,5),(ii,9),(ig,9),(ce,10)]
abbrev Aa:=[(11714560,5),(180268,5),(jP,5),(fe,7)]
abbrev Ab:=[(11182122,6)]
abbrev Ac:=[(11012778,6),(10750569,6),(gK,8),(11448363,8)]
abbrev Ad:=[(jP,5)]
abbrev Ae:List (ℕ×ℕ):=[]
abbrev Af:=[(fS,5),(798723,4),(579338274,5)]
abbrev Ag:=[(dl,9),(jz,6),(647651328,6),(fX,9),(647651366,9)]
lemma a5:((((((((((O (U 0x803812026838045053863473486497ca4cb80c40d7ce70f8905918928137d461579689769871971a85c85d7de8e2) fy fv ae ai)&&(O (U 0x7807c18028438848c57867c780884988a8cb) dy em ae ae))&&(O (U 0x1401442c62ca44c4505d25d675875c8de8e2) 50176122880 hY ae ae))&&(O (U es) ed gX ae ad))&&((((O (U 0x1401421444463473083c938a40b40c44e5d25d45d675875a75c8de8e08e2) iO hY ae ae)&&(O (U 0x8c07c17828438048858867c78c884978a80b44c44e4505d25d45d675875a75c81e8a08e2) fa em ae ae))&&(ap.all (fun a=>ae.contains a)))&&(O (U ic) iM ci bo ap)))&&((((O (U ef) fc gX ae ad)&&(O (U 0x7c01c16421c33444c58c62c77484c944a5cb78c8cd60e7cf7904918127536946556166978587596da7dc89e81f8e1) hO iF ae ad))&&(O (U 0x8c07c17828438048858867c78c884978a80b80c7cd88e84f8d07915d25d45d675875a75c) fs em ae ae))&&(O (U 0x2001812421c32842c56866076c864970a74b64c6cd60e68f7107516126536946d57167576986996da81e81f860) gZ dx ai ad)))&&((((O (U 0x1c01812422032842c564c60d6ce68f7107516126536946d57167576586da7de860) 167772810 dx ai ad)&&(O (U ep) gH dj ai ad))&&(O (U gL) gB dj ai ad))&&(O (U cf) fW db ae ai)))&&(((((((O (U 0x2001c12421832842c53863473c830940a44b5125546986da81e860) 50163878830 fZ ae ae)&&(O (U 0xc00c16c660768864970a74b64c6cd68e60f7107516126536946d57167576d86d985e85f) gZ dx ad ad))&&(O (U 0x401c664c60d68e6cf7107516126536946d57167576587de) jK dx ad ad))&&(O (U er) 15267267470 ew ae ad))&&((((O (U er) 15270937472 gr ae ad)&&(O (U 0x1013064073883c934a44b59371989f) 65447116860 iN bo ap))&&(O (U eo) iB 2860 X X))&&(O (U 0x2c01811c22032442855c64874c850954a58b54c58d5ce48f4d05115125535945d575875975a75b75c8de8df8e08e18e2) gx gg aq aw)))&&((((O (U ck) 44034333289 ja aq aq)&&(O (U cc) gI em ak ae))&&(O (U 0x1802012421c32842c524724848c50d54e4cf5905d155355479881985a7db89c8dd85f860) gv fu aj ak))&&(bd.all (fun a=>aj.contains a))))&&((((O (U 0x7807c18028c38448852c92ca44f4507927d38148958d68577987d981a85b89c8dd8e18e2) hU gN X X)&&(O (U 0x7406016426836c47052c62c72c82c92ca70c74d60e64f6906d16d27137546156566976986d971a75b8de8df8e08e18e2) gE fo X X))&&(O (U dz) 44034333248 jx ah al))&&(O (U 0x8c07c17828438048858867c78c884978a80b44c44e4505d25d45d68187d989a85b8dc79d) iR fo X X))))&&(((((((O (U 0x8407c17828c38048858c67c784888978a80b3cc3ce44f4508927d38d48158567978187d989a79b8dc85d) iT gN X X)&&(O (U 0x7807c18028438848c57987d981a85b89c8dd) dm fl X X))&&(O (U 0x6806016427436c47052062072c92ca64c68d60e70f7506d16126536946d571675769869975b75c81e81f8e18e2) 620759397 gN X X))&&(O (U dz) iU fw ah al))&&((((O (U 0x1c01812422032842c54cc48d54e50f5905d17d879985a81b89c8dd) hQ fw ah al)&&(O (U 0x3403013c23834044453063473883c940a44b4cc48d54e50f5905d17d879985a81b89c8dd) fb fw ah al))&&(O (U 0xc08412425436c43c554678754848960a30b3cc8cd3ce5cf7508527d37947d56568d78588197da79b7dc8dd89f860) 44034330665 178923 X X))&&(ah.all (fun a=>a==bR||aw.contains a))))&&(((([bR,bt,bL].all (fun r=>(bR::[bt,bL]).contains r))&&(ah.all (fun a=>a==bt||bd.contains a)))&&([bt,bL].all (fun r=>(bt::[bL]).contains r)))&&(ah.all (fun a=>a==bL||aq.contains a))))&&(((([bL].all (fun r=>(bL::[]).contains r))&&(O (U ek) gV dj ae ad))&&(O (U cv) fx dj ae ad))&&(ap.all (fun a=>ah.contains a)))))&&(((((((O (U 0x6006816426c37047453063873483c940a44b51381f) 15270993934 ia bh ap)&&(O (U 0x8003816832045057c634738864934a4cb78c78d80e60f7d04918927d381471579679785885985c85d8de89f) 15267323918 ew ak ad))&&(O (U 0x80068138320450578660780830978a48b84c6cd8505518927138148557967977d87dc7dd8de) hH ew ak ad))&&(O (U ei) gQ em ak ae))&&((((O (U 0x400c13463c738830940a44b3cc3cd4d25537d885981a79b89c8dd85e85f) 41876090919 iF ad ad)&&(O (U 0x68080120338450560678768860930a48b64c7cd80e78f7d04d17128938146557d67d77588d981a71b89c7dd89e85f) 16361717775 iZ ak ad))&&(bh.all (fun a=>ak.contains a)))&&(O (U cc) fd fd ap bh)))&&((((O (U et) gD dj ae ad)&&(O (U 0x7c01c16421c33444c57867876087c930a48b80c60d68e64f6905118928137146156966978587d96da79b7dc85d8de89f860) 11998593728 gr ae ad))&&(O (U 0x3401c16421c34c47c538620768864950a80b44c80d74e7cf5d08d18d27536148158d67977d86da81c85d8e2) 637689894 dj ae ad))&&(O (U 0x7c06423431c44c57867c760830978a48b84c6ce8505518927d371485579679781881c81d8de) hH ew ae ad)))&&((((bp.all (fun a=>ae.contains a))&&(bp.all (fun a=>bo.contains a)))&&(bp.all (fun a=>ah.contains a)))&&(bp.all (fun a=>ap.contains a)))))=true:=by decide +kernel
lemma b5:((((((((((O (U gk) gA dj aj ad)&&(O (U fq) gB dj aj ad))&&(O (U 0x7808418027c38848c57867c780884988a8cb48c54d50e4cf5905d179885981a7db89c8dd) dm em aj ae))&&(O (U ex) gP em aj ae))&&((((c6 hZ 10 13 bd)&&(c6 fd 10 13 ap))&&(c6 iM 10 13 bo))&&(O (U 0x8c07412c24435c480668738950a78c60d80e78f4908d18526d38147957968d77d87db7dc89e) fc gr ag ad)))&&((((O (U 0x8c07412c21435c44457866077888c948a30b80c68d78e80f5107918526d38d47957968177d87da75b75c7dd89e860) ed gr ag ad)&&(O (U 0x8c07414422c35c480668738838950a44b78c60d78e80f4908d18526d38147957968d77d87da7db7dc89e860) 41439879206 gr ag ad))&&(O (U 0x8c07411422c35c44457866078c878948a30b80c68d44e8cf5108526d38147957968d77d875a7db7dc89e8e0) 38168309795 gr ag ad))&&(O (U 0x8c07817c28038448852c62c72c82c92ca88c8cd78e7cf8108518528938d47957d681781885989a8db79c7dd7de81f8608a18e2) gx fo X X)))&&((((O (U 0x5404815024c35845c56c660768864970a74b64c6cd68e60f7107514d255385e85f) 204473088 dx af ad)&&(O (U 0x5404814c25035845c55065474884c958a5cb4cc50d54e48f5905d16d86d96da85e85f860) 2622090 dx af ad))&&(O (U 0x1802012421c32842c54865075484c958a5cb60c68d6ce64f7107516d96da81f860) 170394240 gJ X X))&&(O (U cf) fW db ag af)))&&(((((((aq.all (fun a=>ag.contains a))&&(O (U cy) dy dm aw aw))&&(O (U ib) ft fw ah al))&&(O (U 0x8c08017828437c48852c62072c82ca44c38d44e4508927938d48558167d77d88d989a85b79c81d81e89f8a08e2) 47244820524 fo X X))&&((((O (U 0x8c08017828437c48854463873083c934a40b40c40d44e4508927938d48558167d77d88d989a85b79c81d81e89f8a08e2) 47244643116 fo X X)&&(O (U ef) fc gX X X))&&(O (U es) ed gX X X))&&(O (U 0xc08412425433c46c58467c77c84c934a64b4cc80d7ce50f7d069155279385479661785889981a79b7dc7dd8df8a0) 15036056462 gX X X)))&&((((O (U 0x7406816026c36447057066077486c968a64b44c38d44e4505d25135d45d665875971a75c8de81f8e08e2) jr fo X X)&&(O (U fU) gI fl X X))&&(O (U gn) hC gK X X))&&(O (U dz) 48330365760 fu X X)))&&((((O (U ib) 48330362925 fu X X)&&(O (U 0x8c08417827c38048857466c760864968a70b5cc54d48e4cf5105917126537546d56166978987d98da85b79c81d89e8e0) fs fl X X))&&(O (U dk) jy gN X X))&&(O (U 0x6006c16427436847056067476c870964a68b48c54d4ce5cf5105916127137546956d665785f8608e18e2) 698613801 gN X X))))&&(((((((O (U 0x7406016426c36847057067476086c964a68b68c70d74e6cf6106515d25d35d45d665869971a75c8de8df8e08e2) 698616384 fo X X)&&(O (U ck) 766958400 fu X X))&&(O (U 0x7406816026c36447054463873083c934a40b40c40d44e4507126137546d569665765875971a75c8de81f8e08e2) js fo X X))&&(O (U eb) 687868521 gN X X))&&((((O (U ck) 766774125 gq X X)&&(O (U 0x8120738d51369981f) 11983680 gK X X))&&(O (U ck) 11799405 hW X X))&&(O (U 0x8120738d51369981f) gO fm X X)))&&((((O (U gn) fe fm X X)&&(O (U ck) im dj X X))&&(O (U ib) 48330365805 jo X X))&&(O (U 0x8c07817c28438048858868c77888497ca80b80c88d8ce84f7907d15d25d35d45d67d881989a85b8dc79d) iV fo X X)))&&((((O (U 0x8c08417827c38048857466c760864968a70b5cc54d48e4cf5105915925d48987d98da85b79c81d) fa fl X X)&&(O (U ek) 704815104 gJ X X))&&(O (U dk) gY dj X X))&&(O (U 0x1400c11421447466c760864968a70b5cc54d48e4cf5105917126537546d56166978de85f8e08e2) fv fm X X))))&&(((((((O (U 0x1400c11421447466c760864968a70b5cc54d48e4cf5105915925d471875a8de85f8e08e2) 715825152 fm X X)&&(O (U cc) dc dp X X))&&(O (U 0x1c06423437c44c560830978a48b48c4cd74e44f8d05d16126536947558166976da85c8608e1) 596523200 hW X X))&&(O (U 0x7807c18028438848c5) dv fk an an))&&((((X.all (fun a=>a==bR||an.contains a))&&([bR,bz,bt,bL].all (fun r=>(bR::[bz,bt,bL]).contains r)))&&(X.all (fun a=>a==bz||ae.contains a)))&&([bz,bt,bL].all (fun r=>(bz::[bt,bL]).contains r))))&&((((X.all (fun a=>a==bt||aj.contains a))&&(X.all (fun a=>a==bL||ag.contains a)))&&(O (U fV) fb ft aq aq))&&(O (U eu) 732692523 fw aj al)))&&((((O (U 0x7808417c28c38048857868c78488897ca80b48c54d4ce5cf5105917928938d48158567d77987d981a85b89c8dd85f8608e18e2) iW gN X X)&&(O (U 0x7808418027c38848c56066c768864970a74b48c54d50e4cf5905d17987d981a85b89c8dd) dy fl X X))&&(bd.all (fun a=>ah.contains a)))&&(O (U fh) fx dj X X))))=true:=by decide +kernel
lemma a7:((((((((((O (U 0x7808418027c38848c56066c768864970a74b48c54d50e4cf5905d17927d38148558968d7) gz gN X X)&&(O (U 0x7807c18028438848c57867c780884988a8cb7987d981a85b89c8dd) gg fo X X))&&(O (U 0x7807c18028c38448857867c78088898ca84b44f4507927d38148558968d77987d981a8db85c89d8a18e2) 37581107235 gN X X))&&(O (U 0x5400c12426c33c484548654748860930a78b4cc6cd54e64f6d07d15d28537947557d68d77987998da8db75c81d7de8608e2) 715653162 fo X X))&&((((ah.all (fun a=>a==bz||ap.contains a))&&(O (U gk) 57358 dx aj ad))&&(O (U fq) 910 dx aj ad))&&(O (U 0x404c16421c37c43451c65476c884a3cb7cc58d70e84f8908914d26147967d765881c81d8e2) gO fv aj ai)))&&((((O (U cy) fl em aj ae)&&(O (U cc) cu ec aj aj))&&(O (U 0x3406421c34c47c538664768868950a80b3cc64d6ce68f5508516926536146d56967976d871a89d85e8a08a1) ip dx ae ad))&&(O (U 0x3406421c34c47c538664768868950a80b60e60f4907916126536d469569685771a89d8a08a1) hE dx ae ad)))&&((((ax.all (fun a=>ae.contains a))&&(O (U 0x1c03416423437c44c520638768864980a50b68c68d60e60f7904916526136d469585669781879971a7db89c85d7de8608e2) jJ 2860 ae ad))&&(O (U 0x401c16423437c44c51c660830978a48b64c60d68e68f8105116126536d46958566977d879971a81b89c85d8608e2) fS 2860 ae ad))&&(ar.all (fun a=>ae.contains a))))&&(((((((O (U cc) dl dl az au)&&(O (U fV) gA dj X X))&&(O (U 0x401c16423434c47c51c660830948a78b34c6ce5508516526136946d569681771a89d7de8a0) jG gJ ae ad))&&(ae.all (fun a=>a==63||az.contains a)))&&(((([63,cw,bw].all (fun r=>(63::[cw,bw]).contains r))&&(ae.all (fun a=>a==cw||ar.contains a)))&&([cw,bw].all (fun r=>(cw::[bw]).contains r)))&&(ae.all (fun a=>a==bw||ax.contains a))))&&(((([bw].all (fun r=>(bw::[]).contains r))&&(O (U cc) cd cd ak ae))&&(O (U 0x800c11021445065475884c95ca48b68c6cd70e64f7506117126537546d561669781e85f8a08e2) fm fv af ai))&&(O (U ep) gH dj X X)))&&((((ar.all (fun a=>af.contains a))&&(O (U gT) 251720640 iJ ae ad))&&(bg.all (fun a=>ai.contains a)))&&(bg.all (fun a=>ae.contains a)))))&&(((((((O (U 0x3404013c23834443054c65875485095ca48b40c44d5925d36587196da75c7de89f8608e2) jg 2860 ao ad)&&(O (U 0x20068138380450560730978a48b60c64d68e64f7d04d16126d369465585665779871981a7db89c85d85f8e2) gR 2860 ak ad))&&(aF.all (fun a=>ao.contains a)))&&(aF.all (fun a=>ak.contains a)))&&((((O (U cc) dc dp bf aF)&&(O (U 0x1c06423434c47c520664768838950a80b38c6ce5508516926536146d569679771a89d81e8a0) jC dx ae ad))&&(O (U gj) jH dx ae ad))&&(O (U gj) di dj ae ad)))&&((((ae.all (fun a=>a==cn||bf.contains a))&&([4032,cn,cw,bw].all (fun r=>(cn::[4032,cw,bw]).contains r)))&&(ae.all (fun a=>a==4032||bg.contains a)))&&([4032,cw,bw].all (fun r=>(4032::[cw,bw]).contains r))))&&((((O (U cc) ec cu ak ae)&&(O (U ei) 221565773 dv bc aw))&&(O (U 0x5404c14825035845c55064c754848958a5cb48c4cd50e54f5905d15525546d86da85e860) iC dx af ad))&&(O (U 0x400c11021031444c65475885095ca48b64c6cd70e68f7506116d269375471561665771875975a71b7de85f8a08a18e2) gO fv af ai))))&&(((((((ay.all (fun a=>af.contains a))&&(O (U cc) dc dp ay ay))&&(O (U cy) fk fk bj ay))&&(O (U 0x1813026037844853486497ca4cb68f8105116126536946d58566d77987d981a71b89c85d8e2) fS 2860 an ad))&&((((O (U ej) di dj al ad)&&(bc.all (fun a=>an.contains a)))&&(bc.all (fun a=>al.contains a)))&&(O (U fU) dp dc bi bc)))&&((((O (U cc) dp dc be bc)&&(O (U eg) gR 2860 an ad))&&(O (U 0x6014821837843056c754884a3cb60c64d4ce6cf7d065169381669779871981a85b89c7dd8e2) 2396736 2860 an ad))&&(O (U 0x1801813026034847851c63486494ca7cb64c60d3ce6cf5508514d25547158976da81d7de860) 117469639 ew an ad)))&&((((O (U 0x6c00c13c25432448456863c738850938a80b64c54d54e4cf4d07d16126d36546156967977186da89d89e85f8608a1) io dj aj ad)&&(O (U 0x60060130218348478568630738838950a80b64c60d60e64f4d07d16d26936546156168577186d989d89e89f8a08a1) hE dx an ad))&&(O (U cy) fy fm X X))&&(O (U 0x5400c12426c33c484548654748860930a78b4cc6cd54e64f6d07d151261369569681769871b89d81e85f8a1) iI fo X X))))=true:=by decide +kernel
lemma b6:((((((((((O (U 0x3803013c23434044456866076c864970a74b50c48d54e4cf5905d14d25535546d869981e81f860) io dj X X)&&([bR,bz,bv,bt].all (fun r=>(bz::[bR,bv,bt]).contains r)))&&([bR,bv,bt].all (fun r=>(bR::[bv,bt]).contains r)))&&(X.all (fun a=>a==bv||ak.contains a)))&&(((([bv,bt].all (fun r=>(bv::[bt]).contains r))&&([bt].all (fun r=>(bt::[]).contains r)))&&(an.all (fun a=>a==63||be.contains a)))&&([63,4032,cn,bw,bv,bt].all (fun r=>(63::[4032,cn,bw,bv,bt]).contains r))))&&((((an.all (fun a=>a==4032||bi.contains a))&&([4032,cn,bw,bv,bt].all (fun r=>(4032::[cn,bw,bv,bt]).contains r)))&&(an.all (fun a=>a==cn||bj.contains a)))&&([cn,bw,bv,bt].all (fun r=>(cn::[bw,bv,bt]).contains r))))&&((((an.all (fun a=>a==bw||bc.contains a))&&([bw,bv,bt].all (fun r=>(bw::[bv,bt]).contains r)))&&(O (U 0x1c02012421832842c53463873c830940a44b64c68d6ce60f7107514d25135547de81f860) gc dd bl au))&&(O (U 0x1c04c23436447c548830960a78b54e6d08516126535946d571689771a81d8a0) gX jF bk ax)))&&(((((((O (U 0x6c06816426037047452462073cc38d55251385e81f) gb dd az au)&&(O (U 0x3403813023c34044451c620764c68d60e6cf7107514d25137de81f) dd dd be au))&&(O (U 0xc00c16c660768864970a74b3cc3cd6526d369461571675785e85f) ir dx ad ad))&&(O (U 0x6066476886c970a74b6126536946d5716757) hJ dx ad ad))&&((((ad.all (fun a=>a==bR||be.contains a))&&([bR,bz,bv,bt].all (fun r=>(bR::[bz,bv,bt]).contains r)))&&(ad.all (fun a=>a==bz||az.contains a)))&&([bz,bv,bt].all (fun r=>(bz::[bv,bt]).contains r))))&&((((ad.all (fun a=>a==bv||bk.contains a))&&(ad.all (fun a=>a==bt||bl.contains a)))&&(O (U cc) ce ce al ad))&&(O (U 0x3063473883c940a44b) gG db ao ai)))&&((((br.all (fun a=>ak.contains a))&&(O (U gp) dl dl ay ar))&&(O (U 0x5404815024c35845c56c660768864970a74b3cc3cd4d25536586d985e85f) 204521472 dx af ad))&&(O (U 0x4c05815025435c44853464073883c944a30b58c5cd50e54f4904d165871975c7de89f8e2) jg 2860 af ad))))&&(((((((O (U eo) iB 2860 af ad)&&(O (U 0x5404814c25035845c55065474884c958a5cb3cc3cd3ce4d25135546d86d96da85e85f860) 2662410 dx af ad))&&(O (U 0x3063473883c940a44b) gG db af af))&&(O (U eg) gR 2860 X X))&&((((O (U gp) iL gC af af)&&(O (U 0x6006816426c37047456066476886c970a74b38d51369981f) 119304192 gC af af))&&(af.all (fun a=>a==bR||ay.contains a)))&&([bR,bz,bv].all (fun r=>(bR::[bz,bv]).contains r))))&&((((af.all (fun a=>a==bz||ar.contains a))&&([bz,bv].all (fun r=>(bz::[bv]).contains r)))&&(af.all (fun a=>a==bv||br.contains a)))&&([bv].all (fun r=>(bv::[]).contains r))))&&((((O (U gL) gB dj X X)&&(O (U ej) di dj X X))&&(O (U ey) hB dj X X))&&(O (U 0xc16066c768864970a74b48c54d50e4cf5905d16126536946d571675785f) 187432971 gN X X))))&&(((((((O (U 0x6006c16426837047456066876c864970a74b48c54d4ce50f5905d16126536946d57167576996da85f860) 221511693 gN X X)&&(O (U cy) em fl X X))&&(O (U 0x4805014c25435845c520738d69981f) 2663040 gJ X X))&&(O (U cc) cu ec X X))&&((((X.all (fun a=>a==cw||af.contains a))&&([63,4032,cn,cw,bw,bR,bz,bv,bt].all (fun r=>(cw::[63,4032,cn,bw,bR,bz,bv,bt]).contains r)))&&(X.all (fun a=>a==63||ad.contains a)))&&([63,4032,cn,bw,bR,bz,bv,bt].all (fun r=>(63::[4032,cn,bw,bR,bz,bv,bt]).contains r))))&&((((X.all (fun a=>a==4032||ai.contains a))&&([4032,cn,bw,bR,bz,bv,bt].all (fun r=>(4032::[cn,bw,bR,bz,bv,bt]).contains r)))&&(X.all (fun a=>a==cn||ao.contains a)))&&([cn,bw,bR,bz,bv,bt].all (fun r=>(cn::[bw,bR,bz,bv,bt]).contains r))))&&((((X.all (fun a=>a==bw||al.contains a))&&([bw,bR,bz,bv,bt].all (fun r=>(bw::[bR,bz,bv,bt]).contains r)))&&(O (U ex) gQ fl X X))&&(O (U ei) gP fl X X))))=true:=by decide +kernel
lemma c2:(((((((((([bR,bz,bv,bt,bL].all (fun r=>(bR::[bz,bv,bt,bL]).contains r))&&([bz,bv,bt,bL].all (fun r=>(bz::[bv,bt,bL]).contains r)))&&(ah.all (fun a=>a==bv||bh.contains a)))&&([bv,bt,bL].all (fun r=>(bv::[bt,bL]).contains r)))&&((((c6 cg 12 13 ah)&&(c6 cb 10 13 (B 4095)))&&(c6 ce 9 13 ad))&&(c6 db 8 13 ai)))&&((((c6 gG 8 13 ao)&&(c6 cd 9 13 af))&&(c6 ce 9 13 al))&&(c6 cb 10 13 an)))&&((((c6 fW 8 13 ae)&&(c6 ec 9 13 ak))&&(c6 ec 9 13 aj))&&(O (U 0x18018130260348478528648740870958a88b48c58d58e64f4d07d18927937d47555d68d77988998da8db7dc81d7de8a08e1) ie db bn ai)))&&(((((((c6 ie 8 13 bn)&&(O (U 0x7402c11424435c48c56c62474483c954a84b64c3cd84e4d07d16126d37546556167976987d98da85b75c81d81e8e2) 704643114 dx ag ad))&&(O (U 0x7401414422c35c48c568644738838950a80b64c8cd8ce44f4d07d16127536546956167976d88197da8db7dc85d7de8608e2) 637689856 dx ag ad))&&(O (U 0x7401412c24435c48c56862c738950a80b64c8cd80e8cf4d07d16127536946556167976d87d981a8db7dc85d7de8e2) gW dx ag ad))&&((((O (U 0x7401412c24435c48c560674760830948a78b64c8cd74e8cf4d07d16927936147556168176d87d97da8db75c85d85e81f8e2) ik dx ag ad)&&(O (U 0x7402c11424435c48c560660774830948a78b64c60d78e60f4d07d16927538d47958d68176d87da79c85d8e2) il dx ag ad))&&(O (U 0x1813024836047853484c964a7cb50f6908117927d38145d57568d77987d981a8db8dc85d8e2) jm gC ag af))&&(O (U gi) ii db ag af)))&&((((O (U fp) ig db ag af)&&(O (U cf) ij gF ag af))&&(O (U 0x401421431441c62c82c92ca64c60d74e68f6d07114d25d45d55d671a75b7de8e08e18e2) jz gC af af))&&(O (U eu) 596520960 183084 X X)))&&((((O (U 0x18018148260378430528678758870988a40b70c60d54e6cf8506d18527135d47558d66d78d88596da81c89f) 195567 jc ag af)&&(O (U cf) fw iH ag af))&&(O (U 0x1801814826037843051c64c86497ca34b64c60d54e6cf8506d16126535d47558d66d76586da81c7de8e08e1) hW fX ag af))&&(c6 cs 10 13 ag))))&&(((((((c6 dd 7 13 be)&&(c6 dp 8 13 bi))&&(c6 fk 9 13 bj))&&(c6 dp 8 13 ay))&&((((c6 dc 8 13 bc)&&(c6 dv 9 13 aw))&&(c6 gb 7 13 az))&&(c6 db 8 13 bg)))&&((((c6 dc 8 13 bf)&&(c6 dl 8 13 ar))&&(c6 di 7 13 ax))&&(c6 gX 8 13 bk)))&&((((c6 db 8 13 (B 3837))&&((B 3837).all (fun a=>ai.contains a)))&&(c6 fe 7 13 aF))&&(c6 ec 9 13 br))))&&(((((((c6 dd 7 13 au)&&(c6 fd 10 13 bh))&&(c6 gc 7 13 bl))&&(c6 db 8 13 (B 3581)))&&(((((B 3581).all (fun a=>ai.contains a))&&(c6 gG 8 13 (B 3579)))&&((B 3579).all (fun a=>ao.contains a)))&&(c6 ec 9 13 (B 3575))))&&(((((B 3575).all (fun a=>aj.contains a))&&(c6 ce 9 13 (B 3567)))&&((B 3567).all (fun a=>al.contains a)))&&(c6 ie 8 13 (B 3070))))&&(((((B 3070).all (fun a=>bn.contains a))&&(O (U 0x6806c17026036447453863c740830934a44b70c60d64e68f6d07515125535945956d87196da71b81e85f8a08a1) 469763868 dd (B 3069) au))&&(c6 469763868 7 13 (B 3069)))&&(c6 ie 8 13 (B 3067)))))=true:=by decide +kernel
lemma c3:(((((((((((B 3067).all (fun a=>bn.contains a))&&(O (U 0x10110328728940d40f59359571971b89f8a1) 357912597 dl (B 3063) ar))&&(c6 357912597 8 13 (B 3063)))&&(c6 ie 8 13 aN))&&((((aN.all (fun a=>bn.contains a))&&(O (U 0x2402811822c31c42052c62483cc40d3ce44f5525935545d56d87196da75b85e89f8608e1) 939753528 di aN ax))&&(O (U 0x3c04013024433443854463473c838940a30b38c40d44e44f5525935545d56d87196da75b85e89f8608e1) 939527736 di aN ax))&&(O (U 0x1011021432872882c940d40e44f5935945d571971a75b89f8a08e1) 822287424 di aN ax)))&&((((O (U ic) 419534400 di aN ax)&&(O (U 0x8110220728838d40e51359469971a81f8a0) ev jn ax aN))&&(O (U 0x400c11c624764c6cd68e60f7107514d25536d86d97de85f) gb dd aF au))&&(O (U gp) dd dd aF au)))&&((((O (U iD) hI hI ao ad)&&(O (U 0x3802015036848053464c964a7cb3cc4cd50e54f6d08515526167976d889d85e) 57358 dx ak ad))&&(O (U 0x3802015036848053464c964a7cb48f6107916d685789d) 28679 dx ak ad))&&(O (U 0x3803013c23434044456866076c864970a74b3cc38d6d26936546157167576586d96da81e81f860) ir dx ao ad)))&&(((((((O (U gS) 53261 gJ ak ad)&&(O (U gS) dj dj ak ad))&&(O (U 0x3803413023c34044456866476086c970a74b6126536946d571675769881e) hJ dx ao ad))&&(O (U cc) ce ce bf aF))&&((((O (U 0x6806c16426037047453863c734830940a44b64c60d6ce68f71075151255355481e85f860) gc dd bg au)&&(O (U 0x1c06423434c47c560830948a78b78c7cd74e44f5d08d17927d36d48d58d685775b75c81d8e2) jw iJ ae ad))&&(O (U 0x1c06423434c47c520664768838950a80b80c7cd74e44f5d08d16926536148156967977587d96da8db81c85d85e8e2) gW dx ae ad))&&(O (U et) ju gJ ae ad)))&&((((O (U ej) 167813760 gJ al ad)&&(O (U 0x6c06016427436847057466c760870964a68b3cc3cd3ce44f4507127536d469561665769871975a71b85e85f8608e18e2) gV dj al ad))&&(O (U eb) gD dj al ad))&&(O (U dk) gY dj al ad)))&&((((O (U fh) fx dj al ad)&&(O (U 0x6014821837843056c754884a3cb74d5ce8d06938167dc) ev ev ae al))&&(O (U 0x1801c12422032842c56066476c868970a74b48c4cd54e50f5905d16126536d46957167576da860) 153354816 dx ai ad))&&(O (U ck) iC dx ai ad))))&&(((((((O (U ey) hB dj ai ad)&&(O (U ck) im dj ai ad))&&(O (U 0x1801c12422032842c53ce5546da860) ew ew ai ad))&&(O (U cf) ij gF ae ai))&&((((O (U 0xc03c634738830940a44b5526d885e) gc dd au au)&&(O (U 0xc02463cc5526d885e) gb dd au au))&&(au.all (fun a=>al.contains a)))&&(au.all (fun a=>ak.contains a))))&&((((O (U cc) ce ce az au)&&(O (U cv) il dx ae ad))&&(O (U 0x1c06423434c47c560830948a78b78c7cd74e44f5d08d16126536947556968177987d96da8db75c85d8608e2) ik dx ae ad))&&(O (U cv) 587345920 gJ ae ad)))&&((((O (U gi) ii db ae ai)&&(O (U fp) ig db ae ai))&&(O (U gT) ce ce ae ad))&&([63,4032,cn,bw].all (fun r=>(63::[4032,cn,bw]).contains r)))))&&((((((([4032,cn,bw].all (fun r=>(4032::[cn,bw]).contains r))&&([cn,bw].all (fun r=>(cn::[bw]).contains r)))&&(c6 cs 11 13 (B 2943)))&&((B 2943).all (fun a=>ae.contains a)))&&((((c6 cs 10 13 (B 2046))&&((B 2046).all (fun a=>ag.contains a)))&&(c6 cs 10 13 (B 2045)))&&((B 2045).all (fun a=>ag.contains a))))&&((((c6 cs 10 13 (B 2043))&&((B 2043).all (fun a=>ag.contains a)))&&(O (U 0x1c04c23436447c548830960a78b54e6d08517927d35d48557568d77987d98da85b8dc81d8e2) 11012778 gC ag af))&&(O (U 0x1801814823036047851c64c834964a7cb34c54e6d08517d27935d48557568d77987d98da85b8dc81d7de8e2) 10750569 gC ag af)))&&((((O (U 0x3003413c23834044454864c754850958a5cb6da860) 11714560 2860 ao ad)&&(O (U 0x3003413c23834044453063473883c940a44b3ce5546da860) 180268 2860 ao ad))&&(O (U 0x3403c13023834044453c638734830940a44b38c38d3ce4d25535546586d96da7de85f860) jP 2860 ao ad))&&(O (U 0x1c02012822432c41853463874083c944a30b64c68d70e6cf7506114d25135945d675875975a75c7de81f8a08e2) fe fv ao ai))))=true:=by decide +kernel
lemma f7:(((((((O (U 0x1802012421c32842c524724848c50d54e4cf5905d15535546996da81f860) gK hC af ao)&&(O (U 0x3404c21c36447c530634748830960a78b3cc54e6d08518527d35d47957568d77987d98da85b8dc81d85e8e2) 11182122 gC ag af))&&(bq.all (fun a=>ag.contains a)))&&((bq.all (fun a=>af.contains a))&&(c6 11451115 9 13 bq)))&&((((c6 ev 9 13 (B 2031))&&(((B 2031).all (fun a=>al.contains a))&&(c6 du 10 13 aq)))&&(c6 ce 10 13 (B 2942)))&&(((B 2942).all (fun a=>az.contains a))&&(c6 cs 11 13 (B 2941)))))&&(((((B 2941).all (fun a=>ae.contains a))&&(c6 ce 10 13 (B 2939)))&&((B 2939).all (fun a=>bf.contains a)))&&((O (U 0x400c13463c738830940a44b3cc3cd4d25536586d97de85f) jP 2860 ad ad)&&(O (U 0x3406421c37c44c538664768868980a50b44c4cd74e50f8d05d15d26147557966da85c8de860) 647651328 jm ae ad))))&&((((O (U 0x1c03416423437c44c52c64477484c98ca5cb5cc5cd60e44f7904917526136946558166977596da85c8de8df8608e1) 579338274 2860 ae ad)&&((O (U iD) 647651366 fX ar ar)&&(c6 jv 10 13 (B 2935))))&&((B 2935).all (fun a=>ar.contains a)))&&((c6 ev 10 13 (B 2927))&&((B 2927).all (fun a=>ax.contains a)))))=true:=by decide +kernel
lemma i4:(((((((Z fv 42469888 673185920 ea 0 0 6 Ex)&&(Z em 34377728 153100299 cl 32 32 7 Ey))&&(Z hY 35426304 16326352896 dh 32 32 8 Ez))&&(Z gX jd 25035 dq 0 0 6 Fa))&&((((Z ci en dt ca cx 0x8a18e2 10 Cn)&&(Z iF 2596 754975049 dq 0 0 6 Co))&&(Z dx 4100 16705 255 0 0 4 Cp))&&(Z dj jd 16713 ea 32 33 6 Cq)))&&((((Z db iA jE cl cx 0x8618e3 8 Cr)&&(Z fZ 33689636 iY ch 32 31 8 Cs))&&(Z ew 33554948 218104267 0x7ffffff 2080 2145 6 Ct))&&(Z gr 33556516 620757443 dq 32 33 6 Cu)))&&((((Z ia iA 15235809674 0x3ffffffffffff 2080 2145 8 Cv)&&(Z iN 43518500 50132418954 bs dr 0x218628e3 10 Cw))&&(Z 2860 2596 264 255 0 0 3 Cx))&&(Z gg 823296 11813265408 ea 32 33 5 Cy)))=true:=by decide +kernel
lemma i5:(((((((Z ft iK jb cl 32 33 7 Cz)&&(Z ja 9836580 jb hG 32 32 8 Da))&&(Z cz gM fY ca 32 32 9 Db))&&(Z fu jf jp ff 32 32 8 Dc))&&((((Z cz gM fY ca 32 32 9 Dd)&&(Z dm jN 11813265600 cl 32 33 7 De))&&(Z gv 9345536 46173003968 ff 32 32 8 Df))&&(Z cz gM fY ca 32 32 9 Dg)))&&((((Z gN 37376 8395 iv 0 0 3 Dh)&&(Z fo 823296 2105355 ea 32 32 4 Di))&&(Z jx 9834532 620773377 cl 32 32 5 Dj))&&(Z iS 166432 45097164938 cl 32 32 4 Dk)))&&((((Z iQ 170528 46170906827 dh 2080 2146 6 Dl)&&(Z fm jN 2105536 ea 0 0 5 Dm))&&(Z fl jN 2105547 cl gu 0x208a1 6 Dn))&&(Z fw iK 620773697 cl 2080 2209 6 Do)))=true:=by decide +kernel
lemma i6:(((((((Z 178923 170528 8395 da 32 32 4 Dp)&&(Z cz gM fY ca fz 0x248a28a28a48e5 9 Dq))&&(Z cr gw ez bs co 0x8e38e28e2 10 Dr))&&(Z iZ iK 41875956163 ch 32 32 7 Ds))&&((((Z fd dw 16326352907 cp dr 0x228a38e1 10 Dt)&&(Z gz 34340864 11964252160 iv 0 0 4 Du))&&(Z fr jl iP cp co 0x9638e28e3 10 Dv))&&(Z du hV ga de co 0x8e38e3863 10 Dw)))&&((((Z a3 jB 68402898395 cm gm 0x8a28a28e28a4 13 Dx)&&(Z hZ it 16108249547 cp cx 0x8a28e3 10 Dy))&&(Z gJ 33284 16648 511 0 0 3 P5))&&(Z db iA jE cl gu 0x238a2 7 P6)))&&((((Z fZ 33689636 iY ch cx 0x823861 8 P7)&&(Z du hV ga de cx 0x8638e2 10 P8))&&(Z iX 43915300 ga iu 32 32 11 P9))&&(Z cg eh dg bu 32 32 12 Q0)))=true:=by decide +kernel
lemma i7:(((((((Z cg eh dg bu 32 33 12 Q1)&&(Z cg eh dg bu 32 33 12 Q2))&&(Z cg eh dg bu 32 33 12 Q3))&&(Z dv gl je dn 2080 2145 9 Q4))&&((((Z ci en dt ca 32 32 10 Q5)&&(Z cg eh dg bu 32 33 12 Q6))&&(Z dj jd 16713 ea 32 33 5 Q7))&&(Z gX jd 25035 dq 32 31 5 Q8)))&&((((Z gK 9345536 2105536 dq 32 32 6 Q9)&&(Z fu jf jp ff cx 0x8208a2 7 R0))&&(Z hW jO 16713 cl 32 32 6 R1))&&(Z gq jO jq bx co 0x8238a18a3 7 R2)))&&((((Z dp jj iq da cx 0x861861 7 R3)&&(Z 11983725 9869860 iq dh dr 0x20861861 8 R4))&&(Z jo 9869860 757088585 jk 0x20820820820820820 0x208618649659248a1 9 R5))&&(Z jt en 689971392 bx ee 0x218228a2921 8 R6)))=true:=by decide +kernel
lemma i8:(((((((Z ci en dt ca dr 0x208a48a2 9 R7)&&(Z ci en dt ca 2080 2145 9 R8))&&(Z ci en dt ca 2080 2208 9 R9))&&(Z fk gl jI dn 2080 2144 8 S0))&&((((Z ci en dt ca 32 32 9 S1)&&(Z ci en dt ca gm 0x8659228a2923 9 S2))&&(Z cr gw ez bs 32 33 9 S3))&&(Z cr gw ez bs dr 0x229628a2 9 S4)))&&((((Z cr gw ez bs 32 33 9 S5)&&(Z cr gw ez bs 0x820820820820820 0x9259258e59628a2 9 S6))&&(Z ec it jh bx ee 0x218a49218a2 9 S7))&&(Z cb ct cq bs 2080 2080 10 S8)))&&((((Z iG 35426304 220225536 da gu 0x238e1 8 S9)&&(Z cd dw ds bx 32 32 9 T0))&&(Z 2860 2596 264 255 0 0 4 T1))&&(Z dl iz gU da 2080 2275 8 T2)))=true:=by decide +kernel
lemma i9:(((((((Z cd dw ds bx 32 32 9 T3)&&(Z dd 33558532 gU iv 0 0 7 T4))&&(Z dl iz gU da 32 32 8 T5))&&(Z cd dw ds bx 32 32 9 T6))&&((((Z gJ 33284 16648 511 0 0 4 T7)&&(Z cd dw ds bx ee 0x248e4924922 9 T8))&&(Z cu gy gf bx 32 32 9 T9))&&(Z cu gy gf bx cx 0x8e2922 9 U0)))&&((((Z iJ jd 218120521 dq 32 32 7 U1)&&(Z cu gy gf bx cx 0x8628e1 9 U2))&&(Z fe 1347588 ji ea 2080 2210 7 U3))&&(Z dp jj iq da 32 32 8 U4)))&&((((Z cu gy gf bx 32 32 9 U5)&&(Z cu gy gf bx co 0x8a4922924 9 U6))&&(Z cb ct cq bs 2080 2080 10 U7))&&(Z cb ct cq bs 32 32 10 U8)))=true:=by decide +kernel
lemma j0:(((((((Z fe 1347588 ji ea 0 0 6 U9)&&(Z dp jj iq da gu 0x21863 8 V0))&&(Z fk gl jI dn 32 32 9 V1))&&(Z cb ct cq bs 32 32 10 V2))&&((((Z dc gl 153100480 da 2080 2147 8 V3)&&(Z ec it jh bx 32 32 9 V4))&&(Z cb ct cq bs 32 32 10 V5))&&(Z cb ct cq bs 32 33 10 V6)))&&((((Z cd dw ds bx 2080 2145 8 V7)&&(Z cd dw ds bx cx 0x8e18e3 8 V8))&&(Z cd dw ds bx dr 0x228e28a2 8 V9))&&(Z cb ct cq bs fz 0x218e59649258a2 10 W0)))&&((((Z cb ct cq bs 2080 2080 10 W1)&&(Z ce fg el ch 32 33 9 W2))&&(Z di 33591808 151003328 ea 2080 2210 7 W3))&&(Z jF 33591808 151003339 dq 32 32 8 W4)))=true:=by decide +kernel
lemma j1:(((((((Z ce fg el ch 32 32 9 W5)&&(Z ce fg el ch 32 33 9 W6))&&(Z ce fg el ch 32 33 9 W7))&&(Z ce fg el ch ee 0x24922924922 9 W8))&&((((Z cb ct cq bs 32 32 10 W9)&&(Z cb ct cq bs 32 33 10 X0))&&(Z cb ct cq bs 32 33 10 X1))&&(Z cb ct cq bs 32 32 10 X2)))&&((((Z cd dw ds bx 32 32 9 X3)&&(Z gC 1839108 24579 ea 32 33 5 X4))&&(Z iH 35389444 220200971 cl 2080 2081 6 X5))&&(Z dl iz gU da gu 0x21861 7 X6)))&&((((Z cd dw ds bx ee 0x218a1924924 9 X7)&&(Z cb ct cq bs 32 32 10 X8))&&(Z ec it jh bx co 0x9208628a2 8 X9))&&(Z cb ct cq bs df iE 10 Y0)))=true:=by decide +kernel
lemma j2:(((((((Z hX ct 16326353355 iw 32 31 10 Y1)&&(Z cg eh dg bu cj ix 12 Y2))&&(Z gF 35389956 jD dh cx 0x8228a3 8 Y3))&&(Z 183084 166436 16648 iv 32 32 4 Y4))&&((((Z fX iy jA cl 2080 2209 7 Y5)&&(Z jc iy 38134620163 hG 32 32 8 Y6))&&(Z gq jO jq bx cx 0x8218e3 8 Y7))&&(Z cs fT fj bs gh jM 10 Y8)))&&((((Z jn 268605984 687932505 bx cx 0x8a28a2 10 Y9)&&(Z cs fT fj bs 32 32 11 Z0))&&(Z hI 4100 83902785 4095 32 32 5 Z1))&&(Z ce fg el ch fz 0x258e59659648a2 10 Z2)))&&((((Z cs fT fj bs 32 32 11 Z3)&&(Z ev 33724960 687874251 bx co 0x8a28a2922 9 Z4))&&(Z gF 35389956 jD dh co 0x8a28a4920 9 Z5))&&(Z cs fT fj bs gm 0x8619a68e39a4 11 Z6)))=true:=by decide +kernel
lemma n6:(((((Z ce fg el ch dr 0x228a38a3 10 Z7)&&(Z cs fT fj bs 32 32 11 Z8))&&((Z cs fT fj bs gh jL 11 Z9)&&((Z hC jf ji dq cx 0x8228a2 7 Aa)&&(Z 11448363 9343008 2105355 cl 32 33 7 Ab))))&&((Z 11451115 gM 2105547 bx cx 0x8618e3 9 Ac)&&(Z jm iK 16705 ea 32 32 5 Ad)))&&((Z 798723 790528 8195 511 0 0 3 Ae)&&((Z fX iy jA cl gu 0x23923 8 Af)&&(Z jv 43913252 620781571 bx dr 0x21864921 10 Ag))))=true:=by decide +kernel
lemma fN:a2 fv 42469888 673185920 ea 0 0 6 [] Ex ai=true:=by decide +kernel
lemma s0:N fv ai 6:=b4 (H (H i4)) a1 fN
lemma s1:N fy ae 6:=V (H (H (H a5))) s0
lemma fO:a2 em 34377728 153100299 cl 32 32 7 [] Ey ae=true:=by decide +kernel
lemma e0:N em ae 7:=b4 (J (H i4)) (F s1 a1) fO
lemma J1:N dy ae 7:=V (J (H (H a5))) e0
lemma fP:a2 hY 35426304 16326352896 dh 32 32 8 [] Ez ae=true:=by decide +kernel
lemma Fb:N hY ae 8:=b4 (I (H i4)) (F J1 a1) fP
lemma fR:N 50176122880 ae 8:=V (I (H (H a5))) Fb
lemma fQ:a2 gX jd 25035 dq 0 0 6 [] Fa ad=true:=by decide +kernel
lemma Fc:N gX ad 6:=b4 (G (H i4)) a1 fQ
lemma Fd:N ed ae 6:=V (G (H (H a5))) Fc
lemma Fe:N iO ae 8:=V (H (J (H a5))) Fb
lemma Ff:N fa ae 7:=V (J (J (H a5))) e0
lemma cH:a2 ci en dt ca cx 0x8a18e2 10 [] Cn ap=true:=by decide +kernel
lemma Dz:N ci ap 10:=b4 (H (J i4)) (F (a6 (I (J (H a5))) J1) (F (a6 (I (J (H a5))) Fd) (F (a6 (I (J (H a5))) Fe) (F (a6 (I (J (H a5))) Ff) a1)))) cH
lemma Ea:N iM bo 10:=V (G (J (H a5))) Dz
lemma Eb:N fc ae 6:=V (H (I (H a5))) Fc
lemma cI:a2 iF 2596 754975049 dq 0 0 6 [] Co ad=true:=by decide +kernel
lemma Ec:N iF ad 6:=b4 (J (J i4)) a1 cI
lemma I1:N hO ae 6:=V (J (I (H a5))) Ec
lemma Ed:N fs ae 7:=V (I (I (H a5))) e0
lemma cJ:a2 dx 4100 16705 255 0 0 4 [] Cp ad=true:=by decide +kernel
lemma e8:N dx ad 4:=b4 (I (J i4)) a1 cJ
lemma dU:N gZ ai 4:=V (G (I (H a5))) e8
lemma dV:N 167772810 ai 4:=V (H (G (H a5))) e8
lemma cK:a2 dj jd 16713 ea 32 33 6 [] Cq ad=true:=by decide +kernel
lemma g4:N dj ad 6:=b4 (G (J i4)) (F e8 a1) cK
lemma Ee:N gH ai 6:=V (J (G (H a5))) g4
lemma dW:N gB ai 6:=V (I (G (H a5))) g4
lemma cL:a2 db iA jE cl cx 0x8618e3 8 [] Cr ai=true:=by decide +kernel
lemma n2:N db ai 8:=b4 (H (I i4)) (F dU (F dV (F Ee (F dW a1)))) cL
lemma C3:N fW ae 8:=V (G (G (H a5))) n2
lemma cM:a2 fZ 33689636 iY ch 32 31 8 [] Cs ae=true:=by decide +kernel
lemma dX:N fZ ae 8:=b4 (J (I i4)) (F C3 a1) cM
lemma dY:N 50163878830 ae 8:=V (H (H (J a5))) dX
lemma Ef:N gZ ad 4:=V (J (H (J a5))) e8
lemma Eg:N jK ad 4:=V (I (H (J a5))) e8
lemma cN:a2 ew 33554948 218104267 0x7ffffff 2080 2145 6 [] Ct ad=true:=by decide +kernel
lemma t1:N ew ad 6:=b4 (I (I i4)) (F Ef (F Eg a1)) cN
lemma dZ:N 15267267470 ae 6:=V (G (H (J a5))) t1
lemma cO:a2 gr 33556516 620757443 dq 32 33 6 [] Cu ad=true:=by decide +kernel
lemma v7:N gr ad 6:=b4 (G (I i4)) (F Eg a1) cO
lemma eA:N 15270937472 ae 6:=V (H (J (J a5))) v7
lemma cP:a2 ia iA 15235809674 0x3ffffffffffff 2080 2145 8 [] Cv ap=true:=by decide +kernel
lemma Eh:N ia ap 8:=b4 (H (G i4)) (F (a6 (I (J (H a5))) dZ) (F (a6 (I (J (H a5))) eA) a1)) cP
set_option maxHeartbeats 0 in
lemma cQ:a2 iN 43518500 50132418954 bs dr 0x218628e3 10 [] Cw ap=true:=by decide +kernel
lemma eB:N iN ap 10:=b4 (J (G i4)) (F (a6 (I (J (H a5))) Eb) (F (a6 (I (J (H a5))) I1) (F (a6 (I (J (H a5))) Ed) (F (a6 (I (J (H a5))) dY) (F Eh a1))))) cQ
lemma eC:N 65447116860 bo 10:=V (J (J (J a5))) eB
lemma cR:a2 2860 2596 264 255 0 0 3 [] Cx X=true:=by decide +kernel
lemma Ei:a8 2860 3:=g5 (I (G i4)) a1 cR
lemma Ej:a8 iB 3:=b8 (V (I (J (J a5))) (a9 Ei))
lemma cS:a2 gg 823296 11813265408 ea 32 33 5 [] Cy aw=true:=by decide +kernel
lemma Ek:N gg aw 5:=b4 (G (G i4)) (F (c0 3999 Ej) a1) cS
lemma eD:N gx aq 5:=V (G (J (J a5))) Ek
lemma cT:a2 ft iK jb cl 32 33 7 [] Cz aq=true:=by decide +kernel
lemma I2:N ft aq 7:=b4 (H (H i5)) (F eD a1) cT
lemma cU:a2 ja 9836580 jb hG 32 32 8 [] Da aq=true:=by decide +kernel
lemma eE:N ja aq 8:=b4 (J (H i5)) (F I2 a1) cU
lemma eF:N 44034333289 aq 8:=V (H (I (J a5))) eE
lemma cV:a2 cz gM fY ca 32 32 9 [] Db aq=true:=by decide +kernel
lemma eG:Y cz aq 9 []:=c4 (I (H i5)) (F eF a1) cV
lemma eH:N gI ak 7:=V (J (I (J a5))) e0
lemma cW:a2 fu jf jp ff 32 32 8 [] Dc ak=true:=by decide +kernel
lemma eI:N fu ak 8:=b4 (G (H i5)) (F eH a1) cW
lemma eJ:N gv aj 8:=V (I (I (J a5))) eI
lemma cX:a2 cz gM fY ca 32 32 9 [bL] Dd bd=true:=by decide +kernel
lemma eK:Y cz bd 9 [bL]:=c4 (H (J i5)) (F (a6 (G (I (J a5))) eJ) a1) cX
lemma cY:a2 dm jN 11813265600 cl 32 33 7 [] De aw=true:=by decide +kernel
lemma I3:N dm aw 7:=b4 (J (J i5)) (F Ek a1) cY
lemma cZ:a2 gv 9345536 46173003968 ff 32 32 8 [] Df aw=true:=by decide +kernel
lemma eL:N gv aw 8:=b4 (I (J i5)) (F I3 a1) cZ
lemma dA:a2 cz gM fY ca 32 32 9 [bt,bL] Dg aw=true:=by decide +kernel
lemma eM:Y cz aw 9 [bt,bL]:=c4 (G (J i5)) (F eL a1) dA
lemma dB:a2 gN 37376 8395 iv 0 0 3 [] Dh X=true:=by decide +kernel
lemma l5:a8 gN 3:=g5 (H (I i5)) a1 dB
lemma I4:a8 hU 3:=b8 (V (H (G (J a5))) (a9 l5))
lemma dC:a2 fo 823296 2105355 ea 32 32 4 [] Di X=true:=by decide +kernel
lemma l6:a8 fo 4:=g5 (J (I i5)) (F Ej a1) dC
lemma v8:a8 gE 4:=b8 (V (J (G (J a5))) (a9 l6))
lemma dD:a2 jx 9834532 620773377 cl 32 32 5 [] Dj al=true:=by decide +kernel
lemma eN:N jx al 5:=b4 (I (I i5)) (F (c0 4079 v8) a1) dD
lemma eO:N 44034333248 ah 5:=V (I (G (J a5))) eN
lemma El:a8 iR 4:=b8 (V (G (G (J a5))) (a9 l6))
lemma Em:a8 iT 3:=b8 (V (H (H (I a5))) (a9 l5))
lemma dE:a2 iS 166432 45097164938 cl 32 32 4 [] Dk ah=true:=by decide +kernel
lemma eP:N iS ah 4:=b4 (G (I i5)) (F (c0 4063 Em) a1) dE
lemma dF:a2 iQ 170528 46170906827 dh 2080 2146 6 [] Dl ah=true:=by decide +kernel
lemma eQ:N iQ ah 6:=b4 (H (G i5)) (F (c0 4063 I4) (F eP a1)) dF
lemma dG:a2 fm jN 2105536 ea 0 0 5 [] Dm X=true:=by decide +kernel
lemma n7:a8 fm 5:=g5 (J (G i5)) a1 dG
lemma dH:a2 fl jN 2105547 cl gu 0x208a1 6 [] Dn X=true:=by decide +kernel
lemma n8:a8 fl 6:=g5 (I (G i5)) (F l6 (F l5 (F n7 a1))) dH
lemma I5:a8 dm 6:=b8 (V (J (H (I a5))) (a9 n8))
lemma eR:a8 620759397 3:=b8 (V (I (H (I a5))) (a9 l5))
lemma dI:a2 fw iK 620773697 cl 2080 2209 6 [] Do al=true:=by decide +kernel
lemma y6:N fw al 6:=b4 (G (G i5)) (F (c0 4079 v8) (F (c0 4079 eR) a1)) dI
lemma En:N iU ah 6:=V (G (H (I a5))) y6
lemma I6:N hQ ah 6:=V (H (J (I a5))) y6
lemma y7:N fb ah 6:=V (J (J (I a5))) y6
lemma dJ:a2 178923 170528 8395 da 32 32 4 [] Dp X=true:=by decide +kernel
lemma eS:a8 178923 4:=g5 (H (H i6)) (F l5 a1) dJ
lemma eT:a8 44034330665 4:=b8 (V (I (J (I a5))) (a9 eS))
set_option maxHeartbeats 0 in
lemma dK:a2 cz gM fY ca fz 0x248a28a28a48e5 9 [bR,bt,bL] Dq ah=true:=by decide +kernel
lemma eU:Y cz ah 9 [bR,bt,bL]:=c4 (J (H i6)) (F (c0 4063 I4) (F eO (F (c0 4063 El) (F eQ (F (c0 4063 I5) (F En (F I6 (F y7 (F (c0 4063 eT) a1))))))))) dK
lemma eV:Y cz ah 9 [bt,bL]:=d2 bR (G (J (I a5))) eM (d1 (H (I (I a5))) eU)
lemma eW:Y cz ah 9 [bL]:=d2 bt (J (I (I a5))) eK (d1 (I (I (I a5))) eV)
lemma eX:Y cz ah 9 []:=d2 bL (G (I (I a5))) eG (d1 (H (G (I a5))) eW)
lemma Eo:N cz ah 9:=m7 eX
lemma Ep:N gV ae 6:=V (J (G (I a5))) g4
lemma Eq:N fx ae 6:=V (I (G (I a5))) g4
set_option maxHeartbeats 0 in
lemma dL:a2 cr gw ez bs co 0x8e38e28e2 10 [] Dr ap=true:=by decide +kernel
lemma Er:N cr ap 10:=b4 (I (H i6)) (F (a6 (I (J (H a5))) J1) (F (a6 (I (J (H a5))) I1) (F (a6 (I (J (H a5))) Ff) (F (a6 (G (G (I a5))) y7) (F (a6 (I (J (H a5))) Ep) (F (a6 (I (J (H a5))) Eq) a1)))))) dL
lemma eY:N 15270993934 bh 8:=V (H (H (G a5))) Eh
lemma eZ:N 15267323918 ak 6:=V (J (H (G a5))) t1
lemma fA:N hH ak 6:=V (I (H (G a5))) t1
lemma fB:N gQ ak 7:=V (G (H (G a5))) e0
lemma fC:N 41876090919 ad 6:=V (H (J (G a5))) Ec
lemma dM:a2 iZ iK 41875956163 ch 32 32 7 [] Ds ad=true:=by decide +kernel
lemma fD:N iZ ad 7:=b4 (G (H i6)) (F fC a1) dM
lemma fE:N 16361717775 ak 7:=V (J (J (G a5))) fD
set_option maxHeartbeats 0 in
lemma dN:a2 fd dw 16326352907 cp dr 0x228a38e1 10 [] Dt bh=true:=by decide +kernel
lemma I7:N fd bh 10:=b4 (H (J i6)) (F eY (F (a6 (I (J (G a5))) eZ) (F (a6 (I (J (G a5))) fA) (F (a6 (I (J (G a5))) fB) (F (a6 (I (J (G a5))) fE) a1))))) dN
lemma Es:N fd ap 10:=V (G (J (G a5))) I7
lemma I8:N gD ae 6:=V (H (I (G a5))) g4
lemma fF:N 11998593728 ae 6:=V (J (I (G a5))) v7
lemma dO:a2 gz 34340864 11964252160 iv 0 0 4 [] Du ap=true:=by decide +kernel
lemma fG:N gz ap 4:=b4 (J (J i6)) a1 dO
abbrev cC:=f8 fr jl Dv ap
abbrev cE:=r8 fr jl iP cp co
abbrev H9:=i0 cp co 0x9638e28e3 10 [] fr cC
abbrev H7:=H9.flatMap (fun s=>i1 fr cp co 9 (true,s))
abbrev F3:=u5 fr jl iP cp co 9
set_option maxHeartbeats 0 in
lemma Kl:(H7.take 12).all (F3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Km:(H7.drop 12).all (F3)=true:=by decide +kernel
lemma Pj:H7.all (F3)=true:=v9 Kl Km
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dP:H9.all (cE 10)=true:=w3 fr jl iP cp co 7 H9 (by decide +kernel) Pj
lemma fH:N fr ap 10:=b4 (I (J i6)) (F (a6 (I (J (H a5))) I1) (F (a6 (G (G (I a5))) I6) (F (a6 (I (J (H a5))) Ed) (F (a6 (I (J (H a5))) I8) (F (a6 (I (J (H a5))) fF) (F fG a1)))))) dP
lemma fI:N 637689894 ae 6:=V (I (I (G a5))) g4
lemma fJ:N hH ae 6:=V (G (I (G a5))) t1
abbrev cD:=f8 du hV Dw ap
abbrev cF:=r8 du hV ga de co
abbrev I0:=i0 de co 0x8e38e3863 10 [] du cD
abbrev H8:=I0.flatMap (fun s=>i1 du de co 9 (true,s))
abbrev F4:=u5 du hV ga de co 9
set_option maxHeartbeats 0 in
lemma Kn:(H8.take 14).all (F4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ko:(H8.drop 14).all (F4)=true:=by decide +kernel
lemma Pk:H8.all (F4)=true:=v9 Kn Ko
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dQ:I0.all (cF 10)=true:=w3 du hV ga de co 7 I0 (by decide +kernel) Pk
lemma fK:N du ap 10:=b4 (G (J i6)) (F (a6 (I (J (H a5))) Eb) (F (a6 (I (J (H a5))) C3) (F (a6 (I (J (H a5))) Fd) (F (a6 (I (J (H a5))) Eq) (F (a6 (I (J (H a5))) fI) (F (a6 (I (J (H a5))) fJ) a1)))))) dQ
abbrev Cm:=f8 a3 jB Dx bp
abbrev cG:=r8 a3 jB 68402898395 cm gm
abbrev dT:List e6:=[⟨0,Nat.sub 0x8a28a28e28a4 (d4 Cm),Cm⟩]
set_option maxHeartbeats 0 in
lemma dR:dT.all (cG 13)=true:=by decide +kernel
lemma fL:Y a3 bp 13 bp:=Fp (H (I i6)) (F (a6 (H (G (G a5))) fR) (F (a6 (J (G (G a5))) Ea) (F (a6 (J (G (G a5))) eC) (F (a6 (I (G (G a5))) Eo) (F (a6 (G (G (G a5))) Er) (F (a6 (G (G (G a5))) Es) (F (a6 (G (G (G a5))) fH) (F (a6 (G (G (G a5))) fK) a1)))))))) dR
lemma I9:N gA aj 6:=V (H (H (H b5))) g4
lemma Et:N gB aj 6:=V (J (H (H b5))) g4
lemma Eu:N dm aj 7:=V (I (H (H b5))) e0
lemma fM:N gP aj 7:=V (G (H (H b5))) e0
set_option maxHeartbeats 0 in
lemma dS:a2 hZ it 16108249547 cp cx 0x8a28e3 10 [] Dy bd=true:=by decide +kernel
lemma Ev:N hZ bd 10:=b4 (J (I i6)) (F (a6 (G (I (J a5))) I9) (F (a6 (G (I (J a5))) Et) (F (a6 (G (I (J a5))) Eu) (F (a6 (G (I (J a5))) fM) a1)))) dS
lemma Pl:Y a3 bd 13 bd:=c8 c7 c9 (H (J (H b5))) Ev
lemma Pm:Y a3 ap 13 ap:=c8 c7 c9 (J (J (H b5))) Es
lemma Pn:Y a3 bo 13 bo:=c8 c7 c9 (I (J (H b5))) Ea
lemma Po:N fc ag 6:=V (G (J (H b5))) v7
lemma Ah:N ed ag 6:=V (H (I (H b5))) v7
lemma Pp:N 41439879206 ag 6:=V (J (I (H b5))) v7
lemma Pq:N 38168309795 ag 6:=V (I (I (H b5))) v7
lemma Ai:a8 gx 4:=b8 (V (G (I (H b5))) (a9 l6))
lemma Pr:N 204473088 af 4:=V (H (G (H b5))) e8
lemma Ps:N 2622090 af 4:=V (J (G (H b5))) e8
lemma Kz:a2 gJ 33284 16648 511 0 0 3 [] P5 X=true:=by decide +kernel
lemma y2:a8 gJ 3:=g5 (I (I i6)) a1 Kz
lemma Pt:a8 170394240 3:=b8 (V (I (G (H b5))) (a9 y2))
lemma La:a2 db iA jE cl gu 0x238a2 7 [] P6 af=true:=by decide +kernel
lemma y3:N db af 7:=b4 (G (I i6)) (F Pr (F Ps (F (c0 4087 Pt) a1))) La
lemma Aj:N fW ag 7:=V (G (G (H b5))) y3
lemma Lb:a2 fZ 33689636 iY ch cx 0x823861 8 [] P7 ag=true:=by decide +kernel
lemma Pu:N fZ ag 8:=b4 (H (G i6)) (F Pp (F Pq (F (c0 2047 Ai) (F Aj a1)))) Lb
set_option maxHeartbeats 0 in
lemma Lc:a2 du hV ga de cx 0x8638e2 10 [] P8 aq=true:=by decide +kernel
lemma Ak:N du aq 10:=b4 (J (G i6)) (F I2 (F (a6 (H (H (J b5))) Po) (F (a6 (H (H (J b5))) Ah) (F (a6 (H (H (J b5))) Pu) a1)))) Lc
lemma Ld:a2 iX 43915300 ga iu 32 32 11 [] P9 aq=true:=by decide +kernel
lemma Pv:N iX aq 11:=b4 (I (G i6)) (F Ak a1) Ld
lemma Le:a2 cg eh dg bu 32 32 12 [] Q0 aq=true:=by decide +kernel
lemma Pw:Y cg aq 12 []:=c4 (G (G i6)) (F Pv a1) Le
lemma Lf:a2 cg eh dg bu 32 33 12 [bL] Q1 bd=true:=by decide +kernel
lemma Px:Y cg bd 12 [bL]:=c4 (H (H i7)) (F Ev a1) Lf
lemma Lg:a2 cg eh dg bu 32 33 12 [bt,bL] Q2 bh=true:=by decide +kernel
lemma Py:Y cg bh 12 [bt,bL]:=c4 (J (H i7)) (F I7 a1) Lg
lemma Lh:a2 cg eh dg bu 32 33 12 [bv,bt,bL] Q3 ap=true:=by decide +kernel
lemma Pz:Y cg ap 12 [bv,bt,bL]:=c4 (I (H i7)) (F Dz a1) Lh
lemma Al:N dy aw 7:=V (J (H (J b5))) I3
abbrev Kt:=f8 dv gl Q4 aw
abbrev Kw:=r8 dv gl je dn 2080
abbrev F7:=i0 dn 2080 2145 9 [] dv Kt
abbrev F5:=F7.flatMap (fun s=>i1 dv dn 2080 8 (true,s))
abbrev F1:=u5 dv gl je dn 2080 8
set_option maxHeartbeats 0 in
lemma Js:(F5.take 10).all (F1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jt:(F5.drop 10).all (F1)=true:=by decide +kernel
lemma Kq:F5.all (F1)=true:=v9 Js Jt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Li:F7.all (Kw 9)=true:=w3 dv gl je dn 2080 6 F7 (by decide +kernel) Kq
lemma G0:N dv aw 9:=b4 (G (H i7)) (F I3 (F Al a1)) Li
lemma Lj:a2 ci en dt ca 32 32 10 [] Q5 aw=true:=by decide +kernel
lemma Qa:N ci aw 10:=b4 (H (J i7)) (F G0 a1) Lj
lemma Lk:a2 cg eh dg bu 32 33 12 [bz,bv,bt,bL] Q6 aw=true:=by decide +kernel
lemma Qb:Y cg aw 12 [bz,bv,bt,bL]:=c4 (J (J i7)) (F Qa a1) Lk
lemma Qc:N ft ah 6:=V (I (H (J b5))) y6
lemma Qd:a8 47244820524 4:=b8 (V (G (H (J b5))) (a9 l6))
lemma Qe:a8 47244643116 4:=b8 (V (H (J (J b5))) (a9 l6))
lemma Ll:a2 dj jd 16713 ea 32 33 5 [] Q7 X=true:=by decide +kernel
lemma j5:a8 dj 5:=g5 (I (J i7)) (F y2 a1) Ll
lemma Lm:a2 gX jd 25035 dq 32 31 5 [] Q8 X=true:=by decide +kernel
lemma G1:a8 gX 5:=g5 (G (J i7)) (F j5 a1) Lm
lemma Qf:a8 fc 5:=b8 (V (J (J (J b5))) (a9 G1))
lemma Am:a8 ed 5:=b8 (V (I (J (J b5))) (a9 G1))
lemma Qg:a8 15036056462 5:=b8 (V (G (J (J b5))) (a9 G1))
lemma An:a8 jr 4:=b8 (V (H (I (J b5))) (a9 l6))
lemma G2:a8 gI 6:=b8 (V (J (I (J b5))) (a9 n8))
lemma Ln:a2 gK 9345536 2105536 dq 32 32 6 [] Q9 X=true:=by decide +kernel
lemma G3:a8 gK 6:=g5 (H (I i7)) (F n7 a1) Ln
lemma Ao:a8 hC 6:=b8 (V (I (I (J b5))) (a9 G3))
lemma Lo:a2 fu jf jp ff cx 0x8208a2 7 [] R0 X=true:=by decide +kernel
lemma B3:a8 fu 7:=g5 (J (I i7)) (F v8 (F An (F G2 (F Ao a1)))) Lo
lemma Qh:a8 48330365760 7:=b8 (V (G (I (J b5))) (a9 B3))
lemma Qi:a8 48330362925 7:=b8 (V (H (G (J b5))) (a9 B3))
lemma G4:a8 fs 6:=b8 (V (J (G (J b5))) (a9 n8))
lemma Ap:a8 jy 3:=b8 (V (I (G (J b5))) (a9 l5))
lemma Qj:a8 698613801 3:=b8 (V (G (G (J b5))) (a9 l5))
lemma Qk:a8 698616384 4:=b8 (V (H (H (I b5))) (a9 l6))
lemma Ql:a8 766958400 7:=b8 (V (J (H (I b5))) (a9 B3))
lemma Aq:a8 js 4:=b8 (V (I (H (I b5))) (a9 l6))
lemma Qm:a8 687868521 3:=b8 (V (G (H (I b5))) (a9 l5))
lemma Lp:a2 hW jO 16713 cl 32 32 6 [] R1 X=true:=by decide +kernel
lemma B4:a8 hW 6:=g5 (I (I i7)) (F j5 a1) Lp
lemma Lq:a2 gq jO jq bx co 0x8238a18a3 7 [] R2 X=true:=by decide +kernel
lemma Ar:a8 gq 7:=g5 (G (I i7)) (F Ap (F v8 (F j5 (F Aq (F Qm (F B4 a1)))))) Lq
lemma Qn:a8 766774125 7:=b8 (V (H (J (I b5))) (a9 Ar))
lemma Qo:a8 11983680 6:=b8 (V (J (J (I b5))) (a9 G3))
lemma Qp:a8 11799405 6:=b8 (V (I (J (I b5))) (a9 B4))
lemma As:a8 gO 5:=b8 (V (G (J (I b5))) (a9 n7))
lemma G5:a8 fe 5:=b8 (V (H (I (I b5))) (a9 n7))
lemma G6:a8 im 5:=b8 (V (J (I (I b5))) (a9 j5))
lemma Lr:a2 dp jj iq da cx 0x861861 7 [] R3 X=true:=by decide +kernel
lemma v2:a8 dp 7:=g5 (H (G i7)) (F j5 (F As (F G5 (F G6 a1)))) Lr
lemma Ls:a2 11983725 9869860 iq dh dr 0x20861861 8 [] R4 X=true:=by decide +kernel
lemma Qq:a8 11983725 8:=g5 (J (G i7)) (F Ao (F B4 (F Qo (F Qp (F v2 a1))))) Ls
set_option maxHeartbeats 0 in
lemma Lt:a2 jo 9869860 757088585 jk 0x20820820820820820 0x208618649659248a1 9 [] R5 X=true:=by decide +kernel
lemma Qr:a8 jo 9:=g5 (I (G i7)) (F B3 (F G2 (F v8 (F An (F Ap (F Qj (F Qk (F Ql (F Ar (F Qn (F Qq a1))))))))))) Lt
lemma Qs:a8 48330365805 9:=b8 (V (I (I (I b5))) (a9 Qr))
lemma At:a8 iV 4:=b8 (V (G (I (I b5))) (a9 l6))
lemma B5:a8 fa 6:=b8 (V (H (G (I b5))) (a9 n8))
lemma Qt:a8 704815104 3:=b8 (V (J (G (I b5))) (a9 y2))
lemma Au:a8 gY 5:=b8 (V (I (G (I b5))) (a9 j5))
lemma Qu:a8 fv 5:=b8 (V (G (G (I b5))) (a9 n7))
lemma Qv:a8 715825152 5:=b8 (V (H (H (G b5))) (a9 n7))
lemma t0:a8 dc 7:=b8 (V (J (H (G b5))) (a9 v2))
lemma Qw:a8 596523200 6:=b8 (V (I (H (G b5))) (a9 B4))
lemma Lu:a2 jt en 689971392 bx ee 0x218228a2921 8 [] R6 X=true:=by decide +kernel
lemma Qx:a8 jt 8:=g5 (G (G i7)) (F G3 (F Qt (F Au (F Qu (F Qv (F t0 (F Qw a1))))))) Lu
lemma Lv:a2 ci en dt ca dr 0x208a48a2 9 [] R7 ag=true:=by decide +kernel
lemma Qy:Y ci ag 9 []:=c4 (H (H i8)) (F Ah (F (c0 2047 G4) (F (c0 2047 At) (F (c0 2047 B5) (F (c0 2047 Qx) a1))))) Lv
lemma Lw:a2 ci en dt ca 2080 2145 9 [bL] R8 aj=true:=by decide +kernel
lemma Qz:Y ci aj 9 [bL]:=c4 (J (H i8)) (F Eu (F (c0 3583 t0) a1)) Lw
lemma Lx:a2 ci en dt ca 2080 2208 9 [bt,bL] R9 ae=true:=by decide +kernel
lemma Ra:Y ci ae 9 [bt,bL]:=c4 (I (H i8)) (F Fe (F s1 a1)) Lx
lemma Ly:a2 fk gl jI dn 2080 2144 8 [] S0 an=true:=by decide +kernel
lemma Rb:N fk an 8:=b4 (G (H i8)) (F (c0 4031 t0) (F (c0 4031 n8) a1)) Ly
lemma Rc:N dv an 8:=V (G (H (G b5))) Rb
lemma Lz:a2 ci en dt ca 32 32 9 [bz,bt,bL] S1 an=true:=by decide +kernel
lemma Rd:Y ci an 9 [bz,bt,bL]:=c4 (H (J i8)) (F Rc a1) Lz
set_option maxHeartbeats 0 in
lemma Ma:a2 ci en dt ca gm 0x8659228a2923 9 [bR,bz,bt,bL] S2 X=true:=by decide +kernel
lemma Re:Y ci X 9 [bR,bz,bt,bL]:=c4 (J (J i8)) (F (a9 Am) (F (a9 At) (F (a9 B5) (F (a9 G4) (F (a9 I5) (F (a9 El) (F (a9 I4) (F (a9 t0) a1)))))))) Ma
lemma Rf:Y ci X 9 [bz,bt,bL]:=d2 bR (H (J (G b5))) Rd (d1 (J (J (G b5))) Re)
lemma Rg:Y ci X 9 [bt,bL]:=d2 bz (I (J (G b5))) Ra (d1 (G (J (G b5))) Rf)
lemma Rh:Y ci X 9 [bL]:=d2 bt (H (I (G b5))) Qz (d1 (I (I (I a5))) Rg)
lemma Ri:Y ci X 9 []:=d2 bL (J (I (G b5))) Qy (d1 (H (G (I a5))) Rh)
lemma Rj:a8 ci 9:=b8 (m7 Ri)
lemma Rk:N fb aq 7:=V (I (I (G b5))) I2
lemma Mb:a2 cr gw ez bs 32 33 9 [] S3 aq=true:=by decide +kernel
lemma Rl:Y cr aq 9 []:=c4 (I (J i8)) (F Rk a1) Mb
lemma Rm:N 732692523 aj 6:=V (G (I (G b5))) y6
lemma Av:a8 iW 3:=b8 (V (H (G (G b5))) (a9 l5))
lemma Aw:a8 dy 6:=b8 (V (J (G (G b5))) (a9 n8))
set_option maxHeartbeats 0 in
lemma Mc:a2 cr gw ez bs dr 0x229628a2 9 [bL] S4 bd=true:=by decide +kernel
lemma Rn:Y cr bd 9 [bL]:=c4 (G (J i8)) (F (c0 3551 B5) (F (a6 (I (G (G b5))) y7) (F (a6 (G (I (J a5))) Rm) (F (c0 3551 Av) (F (c0 3551 Aw) a1))))) Mc
lemma Ro:Y cr ap 9 [bt,bL]:=y1 [bt,bL] (J0 (by decide) (Er))
lemma Md:a2 cr gw ez bs 32 33 9 [bz,bt,bL] S5 aw=true:=by decide +kernel
lemma Rp:Y cr aw 9 [bz,bt,bL]:=c4 (H (I i8)) (F Al a1) Md
lemma Ax:a8 fx 5:=b8 (V (G (G (G b5))) (a9 j5))
lemma Rq:a8 gz 3:=b8 (V (H (H (H a7))) (a9 l5))
lemma Rr:a8 gg 4:=b8 (V (J (H (H a7))) (a9 l6))
lemma Rs:a8 37581107235 3:=b8 (V (I (H (H a7))) (a9 l5))
lemma Rt:a8 715653162 4:=b8 (V (G (H (H a7))) (a9 l6))
set_option maxHeartbeats 0 in
lemma Me:a2 cr gw ez bs 0x820820820820820 0x9259258e59628a2 9 [bR,bz,bt,bL] S6 ah=true:=by decide +kernel
lemma Ru:Y cr ah 9 [bR,bz,bt,bL]:=c4 (J (I i8)) (F y7 (F (c0 4063 Aw) (F (c0 4063 B5) (F (c0 4063 Em) (F (c0 4063 Av) (F (c0 4063 Ax) (F (c0 4063 Rq) (F (c0 4063 Rr) (F (c0 4063 Rs) (F (c0 4063 Rt) a1)))))))))) Me
lemma Rv:Y cr ah 9 [bz,bt,bL]:=d2 bR (G (J (I a5))) Rp (d1 (J (J (G b5))) Ru)
lemma Rw:Y cr ah 9 [bt,bL]:=d2 bz (H (J (H a7))) Ro (d1 (G (J (G b5))) Rv)
lemma Rx:Y cr ah 9 [bL]:=d2 bt (J (I (I a5))) Rn (d1 (I (I (I a5))) Rw)
lemma Ry:Y cr ah 9 []:=d2 bL (G (I (I a5))) Rl (d1 (H (G (I a5))) Rx)
lemma Rz:N cr ah 9:=m7 Ry
lemma Sa:N 57358 aj 4:=V (J (J (H a7))) e8
lemma Sb:N 910 aj 4:=V (I (J (H a7))) e8
lemma Sc:N gO aj 6:=V (G (J (H a7))) s0
lemma Sd:N fl aj 7:=V (H (I (H a7))) e0
lemma Mf:a2 ec it jh bx ee 0x218a49218a2 9 [] S7 aj=true:=by decide +kernel
lemma B6:N ec aj 9:=b4 (I (I i8)) (F I9 (F Et (F (c0 3583 v2) (F Sa (F Sb (F Sc (F Sd a1))))))) Mf
lemma Se:N cu aj 9:=V (J (I (H a7))) B6
lemma Mg:a2 cb ct cq bs 2080 2080 10 [] S8 aj=true:=by decide +kernel
lemma Sf:Y cb aj 10 []:=c4 (G (I i8)) (F B6 (F Se a1)) Mg
lemma B7:N ip ae 4:=V (I (I (H a7))) e8
lemma Ay:N hE ae 4:=V (G (I (H a7))) e8
lemma Mh:a2 iG 35426304 220225536 da gu 0x238e1 8 [] S9 ax=true:=by decide +kernel
lemma Az:N iG ax 8:=b4 (H (G i8)) (F (a6 (H (G (H a7))) s1) (F (a6 (H (G (H a7))) B7) (F (a6 (H (G (H a7))) Ay) a1))) Mh
lemma Mi:a2 cd dw ds bx 32 32 9 [] T0 ax=true:=by decide +kernel
lemma Sg:Y cd ax 9 []:=c4 (J (G i8)) (F Az a1) Mi
lemma Mj:a2 2860 2596 264 255 0 0 4 [] T1 ad=true:=by decide +kernel
lemma k7:N 2860 ad 4:=b4 (I (G i8)) a1 Mj
lemma Ba:N jJ ae 4:=V (J (G (H a7))) k7
lemma y4:N fS ae 4:=V (I (G (H a7))) k7
lemma Mk:a2 dl iz gU da 2080 2275 8 [] T2 ar=true:=by decide +kernel
lemma y5:N dl ar 8:=b4 (G (G i8)) (F (a6 (G (G (H a7))) Ba) (F (a6 (G (G (H a7))) y4) a1)) Mk
lemma Ml:a2 cd dw ds bx 32 32 9 [bw] T3 ar=true:=by decide +kernel
lemma Sh:Y cd ar 9 [bw]:=c4 (H (H i9)) (F y5 a1) Ml
lemma Mm:a2 dd 33558532 gU iv 0 0 7 [] T4 au=true:=by decide +kernel
lemma m6:N dd au 7:=b4 (J (H i9)) a1 Mm
lemma Mn:a2 dl iz gU da 32 32 8 [] T5 au=true:=by decide +kernel
lemma Si:N dl au 8:=b4 (I (H i9)) (F m6 a1) Mn
lemma Sj:N dl az 8:=V (H (H (J a7))) Si
lemma Mo:a2 cd dw ds bx 32 32 9 [cw,bw] T6 az=true:=by decide +kernel
lemma Sk:Y cd az 9 [cw,bw]:=c4 (G (H i9)) (F Sj a1) Mo
lemma B8:a8 gA 5:=b8 (V (J (H (J a7))) (a9 j5))
lemma Mp:a2 gJ 33284 16648 511 0 0 4 [] T7 ad=true:=by decide +kernel
lemma v3:N gJ ad 4:=b4 (H (J i9)) a1 Mp
lemma Bb:N jG ae 4:=V (I (H (J a7))) v3
set_option maxHeartbeats 0 in
lemma Mq:a2 cd dw ds bx ee 0x248e4924922 9 [63,cw,bw] T8 ae=true:=by decide +kernel
lemma Sl:Y cd ae 9 [63,cw,bw]:=c4 (J (J i9)) (F s1 (F B7 (F Ay (F Ba (F y4 (F (c0 3967 B8) (F Bb a1))))))) Mq
lemma Sm:Y cd ae 9 [cw,bw]:=d2 63 (G (H (J a7))) Sk (d1 (H (J (J a7))) Sl)
lemma Sn:Y cd ae 9 [bw]:=d2 cw (J (J (J a7))) Sh (d1 (I (J (J a7))) Sm)
lemma So:Y cd ae 9 []:=d2 bw (G (J (J a7))) Sg (d1 (H (I (J a7))) Sn)
lemma B9:N cd ae 9:=m7 So
lemma G7:N cd ak 9:=V (J (I (J a7))) B9
lemma Mr:a2 cu gy gf bx 32 32 9 [] T9 ax=true:=by decide +kernel
lemma Sp:Y cu ax 9 []:=c4 (I (J i9)) (F Az a1) Mr
lemma Sq:N fm af 6:=V (I (I (J a7))) s0
lemma Bc:a8 gH 5:=b8 (V (G (I (J a7))) (a9 j5))
lemma Ms:a2 cu gy gf bx cx 0x8e2922 9 [bw] U0 ar=true:=by decide +kernel
lemma Sr:Y cu ar 9 [bw]:=c4 (G (J i9)) (F (a6 (G (G (H a7))) s1) (F (a6 (G (G (H a7))) y4) (F (a6 (H (G (J a7))) Sq) (F (c0 3959 Bc) a1)))) Ms
lemma Mt:a2 iJ jd 218120521 dq 32 32 7 [] U1 ad=true:=by decide +kernel
lemma Bd:N iJ ad 7:=b4 (H (I i9)) (F g4 a1) Mt
lemma Ss:N 251720640 ae 7:=V (J (G (J a7))) Bd
lemma Mu:a2 cu gy gf bx cx 0x8628e1 9 [cw,bw] U2 bg=true:=by decide +kernel
lemma Su:Y cu bg 9 [cw,bw]:=c4 (J (I i9)) (F (c0 3965 t0) (F (c0 3965 n7) (F (a6 (I (G (J a7))) Ee) (F (a6 (G (G (J a7))) Ss) a1)))) Mu
lemma Sv:N jg ao 4:=V (H (H (I a7))) k7
lemma Sw:N gR ak 4:=V (J (H (I a7))) k7
lemma Mv:a2 fe 1347588 ji ea 2080 2210 7 [] U3 aF=true:=by decide +kernel
lemma Be:N fe aF 7:=b4 (I (I i9)) (F (a6 (I (H (I a7))) Sv) (F (a6 (G (H (I a7))) Sw) a1)) Mv
lemma Mw:a2 dp jj iq da 32 32 8 [] U4 aF=true:=by decide +kernel
lemma Sx:N dp aF 8:=b4 (G (I i9)) (F Be a1) Mw
lemma Bf:N dc bf 8:=V (H (J (I a7))) Sx
lemma Mx:a2 cu gy gf bx 32 32 9 [4032,cw,bw] U5 bf=true:=by decide +kernel
lemma Sy:Y cu bf 9 [4032,cw,bw]:=c4 (H (G i9)) (F Bf a1) Mx
lemma Bg:N jC ae 4:=V (J (J (I a7))) e8
lemma Bh:N jH ae 4:=V (I (J (I a7))) e8
lemma Sz:N di ae 6:=V (G (J (I a7))) g4
lemma My:a2 cu gy gf bx co 0x8a4922924 9 [4032,cn,cw,bw] U6 ae=true:=by decide +kernel
lemma Ta:Y cu ae 9 [4032,cn,cw,bw]:=c4 (J (G i9)) (F B7 (F y4 (F s1 (F Bg (F Bh (F Sz a1)))))) My
lemma Tb:Y cu ae 9 [4032,cw,bw]:=d2 cn (H (I (I a7))) Sy (d1 (J (I (I a7))) Ta)
lemma Tc:Y cu ae 9 [cw,bw]:=d2 4032 (I (I (I a7))) Su (d1 (G (I (I a7))) Tb)
lemma Td:Y cu ae 9 [bw]:=d2 cw (J (J (J a7))) Sr (d1 (I (J (J a7))) Tc)
lemma Te:Y cu ae 9 []:=d2 bw (G (J (J a7))) Sp (d1 (H (I (J a7))) Td)
lemma Bi:N cu ae 9:=m7 Te
lemma G8:N ec ak 9:=V (H (G (I a7))) Bi
lemma Mz:a2 cb ct cq bs 2080 2080 10 [bt] U7 ak=true:=by decide +kernel
lemma Tf:Y cb ak 10 [bt]:=c4 (I (G i9)) (F G7 (F G8 a1)) Mz
lemma Tg:N 221565773 bc 9:=V (J (G (I a7))) G0
lemma Na:a2 cb ct cq bs 32 32 10 [bv,bt] U8 bc=true:=by decide +kernel
lemma Th:Y cb bc 10 [bv,bt]:=c4 (G (G i9)) (F Tg a1) Na
lemma Bj:N iC af 4:=V (I (G (I a7))) e8
lemma Ti:N gO af 6:=V (G (G (I a7))) s0
lemma Nb:a2 fe 1347588 ji ea 0 0 6 [] U9 ay=true:=by decide +kernel
lemma Tj:N fe ay 6:=b4 (H (H j0)) a1 Nb
lemma Nc:a2 dp jj iq da gu 0x21863 8 [] V0 ay=true:=by decide +kernel
lemma Bk:N dp ay 8:=b4 (J (H j0)) (F (a6 (H (H (G a7))) Bj) (F (a6 (H (H (G a7))) Ti) (F Tj a1))) Nc
lemma Tk:N dc ay 8:=V (J (H (G a7))) Bk
lemma Nd:a2 fk gl jI dn 32 32 9 [] V1 ay=true:=by decide +kernel
lemma Tl:N fk ay 9:=b4 (I (H j0)) (F Tk a1) Nd
lemma Bl:N fk bj 9:=V (I (H (G a7))) Tl
lemma Nf:a2 cb ct cq bs 32 32 10 [bw,bv,bt] V2 bj=true:=by decide +kernel
lemma Tm:Y cb bj 10 [bw,bv,bt]:=c4 (G (H j0)) (F Bl a1) Nf
lemma G9:N fS an 4:=V (G (H (G a7))) k7
lemma H0:N di al 6:=V (H (J (G a7))) g4
lemma Ng:a2 dc gl 153100480 da 2080 2147 8 [] V3 bc=true:=by decide +kernel
lemma H1:N dc bc 8:=b4 (H (J j0)) (F (a6 (J (J (G a7))) G9) (F (a6 (I (J (G a7))) H0) a1)) Ng
lemma Bm:N dp bi 8:=V (G (J (G a7))) H1
lemma Nh:a2 ec it jh bx 32 32 9 [] V4 bi=true:=by decide +kernel
lemma Tn:N ec bi 9:=b4 (J (J j0)) (F Bm a1) Nh
lemma Ni:a2 cb ct cq bs 32 32 10 [cn,bw,bv,bt] V5 bi=true:=by decide +kernel
lemma To:Y cb bi 10 [cn,bw,bv,bt]:=c4 (I (J j0)) (F Tn a1) Ni
lemma Tp:N dp be 8:=V (H (I (G a7))) H1
lemma Nj:a2 cb ct cq bs 32 33 10 [4032,cn,bw,bv,bt] V6 be=true:=by decide +kernel
lemma Tq:Y cb be 10 [4032,cn,bw,bv,bt]:=c4 (G (J j0)) (F Tp a1) Nj
lemma Bn:N gR an 4:=V (J (I (G a7))) k7
lemma Tr:N 2396736 an 4:=V (I (I (G a7))) k7
lemma Ts:N 117469639 an 6:=V (G (I (G a7))) t1
lemma Tt:N io aj 6:=V (H (G (G a7))) g4
lemma Nk:a2 cd dw ds bx 2080 2145 8 [] V7 aj=true:=by decide +kernel
lemma Tu:Y cd aj 8 []:=c4 (H (I j0)) (F I9 (F Tt a1)) Nk
lemma Tv:Y cd ak 8 [bt]:=y1 [bt] (J0 (by decide) (G7))
lemma Tw:N hE an 4:=V (J (G (G a7))) e8
lemma Nl:a2 cd dw ds bx cx 0x8e18e3 8 [bv,bt] V8 an=true:=by decide +kernel
lemma Tx:Y cd an 8 [bv,bt]:=c4 (J (I j0)) (F G9 (F Bn (F (c0 4031 G2) (F Tw a1)))) Nl
lemma Ty:Y cd ae 8 [bR,bv,bt]:=y1 [bR,bv,bt] (J0 (by decide) (B9))
lemma Tz:a8 fy 5:=b8 (V (I (G (G a7))) (a9 n7))
lemma H2:a8 iI 4:=b8 (V (G (G (G a7))) (a9 l6))
lemma Ua:a8 io 5:=b8 (V (H (H (H b6))) (a9 j5))
lemma Nm:a2 cd dw ds bx dr 0x228e28a2 8 [bR,bz,bv,bt] V9 X=true:=by decide +kernel
lemma Ub:Y cd X 8 [bR,bz,bv,bt]:=c4 (I (I j0)) (F (a9 B8) (F (a9 G5) (F (a9 Tz) (F (a9 H2) (F (a9 Ua) a1))))) Nm
lemma Uc:Y cd X 8 [bR,bv,bt]:=d2 bz (I (J (G b5))) Ty (d1 (J (H (H b6))) Ub)
lemma Ud:Y cd X 8 [bv,bt]:=d2 bR (H (J (G b5))) Tx (d1 (I (H (H b6))) Uc)
lemma Ue:Y cd X 8 [bt]:=d2 bv (G (H (H b6))) Tv (d1 (H (J (H b6))) Ud)
lemma Uf:Y cd X 8 []:=d2 bt (H (I (G b5))) Tu (d1 (J (J (H b6))) Ue)
lemma Bo:a8 cd 8:=b8 (m7 Uf)
set_option maxHeartbeats 0 in
lemma Nn:a2 cb ct cq bs fz 0x218e59649258a2 10 [63,4032,cn,bw,bv,bt] W0 an=true:=by decide +kernel
lemma Ug:Y cb an 10 [63,4032,cn,bw,bv,bt]:=c4 (G (I j0)) (F (c0 4031 v2) (F (c0 4031 t0) (F G9 (F (c0 4031 j5) (F (c0 4031 G6) (F Bn (F Tr (F Ts (F (c0 4031 Bo) a1))))))))) Nn
lemma Uh:Y cb an 10 [4032,cn,bw,bv,bt]:=d2 63 (I (J (H b6))) Tq (d1 (G (J (H b6))) Ug)
lemma Ui:Y cb an 10 [cn,bw,bv,bt]:=d2 4032 (H (I (H b6))) To (d1 (J (I (H b6))) Uh)
lemma Uj:Y cb an 10 [bw,bv,bt]:=d2 cn (I (I (H b6))) Tm (d1 (G (I (H b6))) Ui)
lemma Uk:Y cb an 10 [bv,bt]:=d2 bw (H (G (H b6))) Th (d1 (J (G (H b6))) Uj)
lemma No:a2 cb ct cq bs 2080 2080 10 [bR,bv,bt] W1 ae=true:=by decide +kernel
lemma Ul:Y cb ae 10 [bR,bv,bt]:=c4 (H (G j0)) (F Bi (F B9 a1)) No
lemma Bp:N gc bl 7:=V (I (G (H b6))) m6
lemma Np:a2 ce fg el ch 32 33 9 [] W2 bl=true:=by decide +kernel
lemma Um:Y ce bl 9 []:=c4 (J (G j0)) (F Bp a1) Np
lemma Nq:a2 di 33591808 151003328 ea 2080 2210 7 [] W3 ax=true:=by decide +kernel
lemma v4:N di ax 7:=b4 (I (G j0)) (F (a6 (H (G (H a7))) Bb) (F (a6 (H (G (H a7))) Bh) a1)) Nq
lemma Nr:a2 jF 33591808 151003339 dq 32 32 8 [] W4 ax=true:=by decide +kernel
lemma Un:N jF ax 8:=b4 (G (G j0)) (F v4 a1) Nr
lemma Bq:N gX bk 8:=V (G (G (H b6))) Un
lemma Ns:a2 ce fg el ch 32 32 9 [bt] W5 bk=true:=by decide +kernel
lemma Uo:Y ce bk 9 [bt]:=c4 (H (H j1)) (F Bq a1) Ns
lemma Br:N gb az 7:=V (H (H (J b6))) m6
lemma Nt:a2 ce fg el ch 32 33 9 [bv,bt] W6 az=true:=by decide +kernel
lemma Up:Y ce az 9 [bv,bt]:=c4 (J (H j1)) (F Br a1) Nt
lemma Bs:N dd be 7:=V (J (H (J b6))) m6
lemma Nu:a2 ce fg el ch 32 33 9 [bz,bv,bt] W7 be=true:=by decide +kernel
lemma Uq:Y ce be 9 [bz,bv,bt]:=c4 (I (H j1)) (F Bs a1) Nu
lemma Ur:N ir ad 4:=V (I (H (J b6))) e8
lemma Bt:N hJ ad 4:=V (G (H (J b6))) e8
lemma Nv:a2 ce fg el ch ee 0x24922924922 9 [bR,bz,bv,bt] W8 ad=true:=by decide +kernel
lemma Us:Y ce ad 9 [bR,bz,bv,bt]:=c4 (G (H j1)) (F t1 (F Ef (F v3 (F e8 (F g4 (F Ur (F Bt a1))))))) Nv
lemma Ut:Y ce ad 9 [bz,bv,bt]:=d2 bR (H (J (J b6))) Uq (d1 (J (J (J b6))) Us)
lemma Uu:Y ce ad 9 [bv,bt]:=d2 bz (I (J (J b6))) Up (d1 (G (J (J b6))) Ut)
lemma Uv:Y ce ad 9 [bt]:=d2 bv (H (I (J b6))) Uo (d1 (H (J (H b6))) Uu)
lemma Uw:Y ce ad 9 []:=d2 bt (J (I (J b6))) Um (d1 (J (J (H b6))) Uv)
lemma C0:N ce ad 9:=m7 Uw
lemma H3:N ce al 9:=V (I (I (J b6))) C0
lemma Nw:a2 cb ct cq bs 32 32 10 [bR,bz,bv,bt] W9 al=true:=by decide +kernel
lemma Ux:Y cb al 10 [bR,bz,bv,bt]:=c4 (H (J j1)) (F H3 a1) Nw
lemma H4:N gG ao 8:=V (G (I (J b6))) n2
lemma Nx:a2 cb ct cq bs 32 33 10 [bw,bR,bz,bv,bt] X0 ao=true:=by decide +kernel
lemma Uy:Y cb ao 10 [bw,bR,bz,bv,bt]:=c4 (J (J j1)) (F H4 a1) Nx
lemma Ny:a2 cb ct cq bs 32 33 10 [cn,bw,bR,bz,bv,bt] X1 ai=true:=by decide +kernel
lemma Uz:Y cb ai 10 [cn,bw,bR,bz,bv,bt]:=c4 (I (J j1)) (F n2 a1) Ny
lemma Nz:a2 cb ct cq bs 32 32 10 [4032,cn,bw,bR,bz,bv,bt] X2 ad=true:=by decide +kernel
lemma Va:Y cb ad 10 [4032,cn,bw,bR,bz,bv,bt]:=c4 (G (J j1)) (F C0 a1) Nz
lemma Vb:Y cd br 9 []:=y1 [] (a6 (H (G (J b6))) G7)
lemma Vc:Y cd ar 9 [bv]:=y1 [bv] (a6 (G (G (H a7))) B9)
lemma Vd:N dl ay 8:=V (J (G (J b6))) y5
lemma Oa:a2 cd dw ds bx 32 32 9 [bz,bv] X3 ay=true:=by decide +kernel
lemma Ve:Y cd ay 9 [bz,bv]:=c4 (H (I j1)) (F Vd a1) Oa
lemma Vf:N 204521472 af 4:=V (I (G (J b6))) e8
lemma Vg:N jg af 4:=V (G (G (J b6))) k7
lemma Vh:N iB af 4:=V (H (H (I b6))) k7
lemma Vi:N 2662410 af 4:=V (J (H (I b6))) e8
lemma Vj:N gG af 7:=V (I (H (I b6))) y3
lemma Vk:a8 gR 3:=b8 (V (G (H (I b6))) (a9 Ei))
lemma Ob:a2 gC 1839108 24579 ea 32 33 5 [] X4 af=true:=by decide +kernel
lemma q7:N gC af 5:=b4 (J (I j1)) (F (c0 4087 Vk) a1) Ob
lemma H5:N iL af 5:=V (H (J (I b6))) q7
lemma Oc:a2 iH 35389444 220200971 cl 2080 2081 6 [] X5 af=true:=by decide +kernel
lemma Bu:N iH af 6:=b4 (I (I j1)) (F (c0 4087 H2) (F H5 a1)) Oc
lemma Vl:N 119304192 af 5:=V (J (J (I b6))) q7
lemma Od:a2 dl iz gU da gu 0x21861 7 [] X6 af=true:=by decide +kernel
lemma Vm:N dl af 7:=b4 (G (I j1)) (F H5 (F q7 (F Vl a1))) Od
set_option maxHeartbeats 0 in
lemma Oe:a2 cd dw ds bx ee 0x218a1924924 9 [bR,bz,bv] X7 af=true:=by decide +kernel
lemma Vn:Y cd af 9 [bR,bz,bv]:=c4 (H (G j1)) (F Vf (F Vg (F Vh (F Vi (F Vj (F Bu (F Vm a1))))))) Oe
lemma Vo:Y cd af 9 [bz,bv]:=d2 bR (I (J (I b6))) Ve (d1 (G (J (I b6))) Vn)
lemma Vp:Y cd af 9 [bv]:=d2 bz (H (I (I b6))) Vc (d1 (J (I (I b6))) Vo)
lemma Vq:Y cd af 9 []:=d2 bv (I (I (I b6))) Vb (d1 (G (I (I b6))) Vp)
lemma Bv:N cd af 9:=m7 Vq
lemma Of:a2 cb ct cq bs 32 32 10 [63,4032,cn,bw,bR,bz,bv,bt] X8 af=true:=by decide +kernel
lemma Vr:Y cb af 10 [63,4032,cn,bw,bR,bz,bv,bt]:=c4 (J (G j1)) (F Bv a1) Of
lemma Bw:a8 gB 5:=b8 (V (H (G (I b6))) (a9 j5))
lemma Vs:a8 di 5:=b8 (V (J (G (I b6))) (a9 j5))
lemma Bx:a8 hB 5:=b8 (V (I (G (I b6))) (a9 j5))
lemma Vt:a8 187432971 3:=b8 (V (G (G (I b6))) (a9 l5))
lemma Vu:a8 221511693 3:=b8 (V (H (H (G b6))) (a9 l5))
lemma Vv:a8 em 6:=b8 (V (J (H (G b6))) (a9 n8))
lemma Vw:a8 2663040 3:=b8 (V (I (H (G b6))) (a9 y2))
lemma Og:a2 ec it jh bx co 0x9208628a2 8 [] X9 X=true:=by decide +kernel
lemma By:a8 ec 8:=g5 (I (G j1)) (F B8 (F Bw (F n7 (F n8 (F v2 (F Vw a1)))))) Og
lemma Vx:a8 cu 8:=b8 (V (G (H (G b6))) (a9 By))
abbrev Ku:=f8 cb ct Y0 X
abbrev Kx:=r8 cb ct cq bs df
abbrev F8:=i0 bs df iE 10 [63,4032,cn,cw,bw,bR,bz,bv,bt] cb Ku
abbrev y0:=F8.flatMap (fun s=>i1 cb bs df 9 (true,s))
abbrev x8:=u5 cb ct cq bs df 9
set_option maxHeartbeats 0 in
lemma Ju:(y0.take 7).all (x8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jv:((y0.drop 7).take 4).all (x8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jw:((y0.drop 11).take 14).all (x8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jx:(y0.drop 25).all (x8)=true:=by decide +kernel
lemma Kr:y0.all (x8)=true:=v9 Ju (j6 Jv (j6 Jw Jx))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oh:F8.all (Kx 10)=true:=w3 cb ct cq bs df 7 F8 (by decide +kernel) Kr
lemma Vy:Y cb X 10 [63,4032,cn,cw,bw,bR,bz,bv,bt]:=c4 (G (G j1)) (F (a9 t0) (F (a9 v2) (F (a9 Bo) (F (a9 Bc) (F (a9 B8) (F (a9 As) (F (a9 G5) (F (a9 G6) (F (a9 n7) (F (a9 j5) (F (a9 H2) (F (a9 Bw) (F (a9 Vs) (F (a9 Bx) (F (a9 Vt) (F (a9 Vu) (F (a9 Vv) (F (a9 Vx) (F (a9 By) a1))))))))))))))))))) Oh
lemma Vz:Y cb X 10 [63,4032,cn,bw,bR,bz,bv,bt]:=d2 cw (H (J (G b6))) Vr (d1 (J (J (G b6))) Vy)
lemma Wa:Y cb X 10 [4032,cn,bw,bR,bz,bv,bt]:=d2 63 (I (J (G b6))) Va (d1 (G (J (G b6))) Vz)
lemma Wb:Y cb X 10 [cn,bw,bR,bz,bv,bt]:=d2 4032 (H (I (G b6))) Uz (d1 (J (I (G b6))) Wa)
lemma Wc:Y cb X 10 [bw,bR,bz,bv,bt]:=d2 cn (I (I (G b6))) Uy (d1 (G (I (G b6))) Wb)
lemma Wd:Y cb X 10 [bR,bz,bv,bt]:=d2 bw (H (G (G b6))) Ux (d1 (J (G (G b6))) Wc)
lemma We:Y cb X 10 [bR,bv,bt]:=d2 bz (I (J (G b5))) Ul (d1 (J (H (H b6))) Wd)
lemma Wf:Y cb X 10 [bv,bt]:=d2 bR (H (J (G b5))) Uk (d1 (I (H (H b6))) We)
lemma Wg:Y cb X 10 [bt]:=d2 bv (G (H (H b6))) Tf (d1 (H (J (H b6))) Wf)
lemma Wh:Y cb X 10 []:=d2 bt (H (I (G b5))) Sf (d1 (J (J (H b6))) Wg)
lemma H6:a8 cb 10:=b8 (m7 Wh)
lemma Oi:a2 hX ct 16326353355 iw 32 31 10 [] Y1 X=true:=by decide +kernel
lemma Wi:Y hX X 10 []:=c4 (H (H j2)) (F (a9 H6) a1) Oi
lemma Wj:a8 hX 10:=b8 (m7 Wi)
lemma Wk:a8 gQ 6:=b8 (V (I (G (G b6))) (a9 n8))
lemma Wl:a8 gP 6:=b8 (V (G (G (G b6))) (a9 n8))
abbrev Kv:=f8 cg eh Y2 ah
abbrev Ky:=r8 cg eh dg bu cj
abbrev F9:=i0 bu cj ix 12 [bR,bz,bv,bt,bL] cg Kv
abbrev i3:=F9.flatMap (fun s=>i1 cg bu cj 11 (true,s))
abbrev k6:=u5 cg eh dg bu cj 11
abbrev x6:=u5 cg eh dg bu cj 10
set_option maxHeartbeats 0 in
lemma Jy:(i3.take 1).all (k6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jz:((i3.drop 1).take 1).all (k6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ka:((i3.drop 2).take 2).all (k6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kb:((i3.drop 4).take 3).all (k6)=true:=by decide +kernel
abbrev x4:=((i3.drop 7).take 1).flatMap (i1 cg bu cj 10)
set_option maxHeartbeats 0 in
lemma Ib:(x4.take 15).all (x6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ic:((x4.drop 15).take 9).all (x6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Id:((x4.drop 24).take 6).all (x6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ie:(x4.drop 30).all (x6)=true:=by decide +kernel
lemma Ir:x4.all (x6)=true:=v9 Ib (j6 Ic (j6 Id Ie))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kc:((i3.drop 7).take 1).all (k6)=true:=J9 cg eh dg bu cj 8 ((i3.drop 7).take 1) (by decide +kernel) Ir
set_option maxHeartbeats 0 in
lemma Kd:((i3.drop 8).take 3).all (k6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ke:((i3.drop 11).take 1).all (k6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kf:((i3.drop 12).take 6).all (k6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kg:((i3.drop 18).take 1).all (k6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kh:((i3.drop 19).take 6).all (k6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jk:((i3.drop 25).take 10).all (k6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jl:((i3.drop 35).take 6).all (k6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jm:(i3.drop 41).all (k6)=true:=by decide +kernel
lemma Ks:i3.all (k6)=true:=v9 Jy (j6 Jz (j6 Ka (j6 Kb (j6 Kc (j6 Kd (j6 Ke (j6 Kf (j6 Kg (j6 Kh (j6 Jk (j6 Jl Jm)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oj:F9.all (Ky 12)=true:=w3 cg eh dg bu cj 9 F9 (by decide +kernel) Ks
lemma Wm:Y cg ah 12 [bR,bz,bv,bt,bL]:=c4 (J (H j2)) (F y7 (F (c0 4063 Ai) (F Eo (F (c0 4063 I5) (F En (F I6 (F Qc (F (c0 4063 Qd) (F (c0 4063 Qe) (F (c0 4063 Qf) (F (c0 4063 Am) (F (c0 4063 Qg) (F (c0 4063 Qh) (F (c0 4063 Qi) (F (c0 4063 G4) (F (c0 4063 Qs) (F (c0 4063 Rj) (F Rz (F (c0 4063 Wj) (F (c0 4063 Wk) (F (c0 4063 Wl) a1))))))))))))))))))))) Oj
lemma Wn:Y cg ah 12 [bz,bv,bt,bL]:=d2 bR (G (J (I a5))) Qb (d1 (H (H (H c2))) Wm)
lemma Wo:Y cg ah 12 [bv,bt,bL]:=d2 bz (H (J (H a7))) Pz (d1 (J (H (H c2))) Wn)
lemma Wp:Y cg ah 12 [bt,bL]:=d2 bv (I (H (H c2))) Py (d1 (G (H (H c2))) Wo)
lemma Wq:Y cg ah 12 [bL]:=d2 bt (J (I (I a5))) Px (d1 (I (I (I a5))) Wp)
lemma Wr:Y cg ah 12 []:=d2 bL (G (I (I a5))) Pw (d1 (H (G (I a5))) Wq)
lemma Ws:N cg ah 12:=m7 Wr
lemma Wt:Y a3 ah 13 ah:=c8 c7 c9 (H (J (H c2))) Ws
lemma Wu:Y a3 (B 4095) 13 (B 4095):=c8 c7 c9 (J (J (H c2))) (c0 4095 H6)
lemma Wv:Y a3 ad 13 ad:=c8 c7 c9 (I (J (H c2))) C0
lemma Ww:Y a3 ai 13 ai:=c8 c7 c9 (G (J (H c2))) n2
lemma Wx:Y a3 ao 13 ao:=c8 c7 c9 (H (I (H c2))) H4
lemma Wy:Y a3 af 13 af:=c8 c7 c9 (J (I (H c2))) Bv
lemma Wz:Y a3 al 13 al:=c8 c7 c9 (I (I (H c2))) H3
lemma Xa:Y a3 an 13 an:=c8 c7 c9 (G (I (H c2))) (c0 4031 H6)
lemma Xb:Y a3 ae 13 ae:=c8 c7 c9 (H (G (H c2))) C3
lemma Xc:Y a3 ak 13 ak:=c8 c7 c9 (J (G (H c2))) G8
lemma Xd:Y a3 aj 13 aj:=c8 c7 c9 (I (G (H c2))) B6
lemma C1:N ie bn 8:=V (G (G (H c2))) n2
lemma Xe:Y a3 bn 13 bn:=c8 c7 c9 (H (H (J c2))) C1
lemma Xf:N 704643114 ag 4:=V (J (H (J c2))) e8
lemma Xg:N 637689856 ag 4:=V (I (H (J c2))) e8
lemma Xh:N gW ag 4:=V (G (H (J c2))) e8
lemma Xi:N ik ag 4:=V (H (J (J c2))) e8
lemma Xj:N il ag 4:=V (J (J (J c2))) e8
lemma Xk:N jm ag 5:=V (I (J (J c2))) q7
lemma Xl:N ii ag 7:=V (G (J (J c2))) y3
lemma Xm:N ig ag 7:=V (H (I (J c2))) y3
lemma Ok:a2 gF 35389956 jD dh cx 0x8228a3 8 [] Y3 af=true:=by decide +kernel
lemma Xn:N gF af 8:=b4 (I (H j2)) (F Bj (F (c0 4087 Bx) (F H5 (F y3 a1)))) Ok
lemma Xo:N ij ag 8:=V (J (I (J c2))) Xn
lemma Bz:N jz af 5:=V (I (I (J c2))) q7
lemma Ol:a2 183084 166436 16648 iv 32 32 4 [] Y4 X=true:=by decide +kernel
lemma Xp:a8 183084 4:=g5 (G (H j2)) (F y2 a1) Ol
lemma Xq:a8 596520960 4:=b8 (V (G (I (J c2))) (a9 Xp))
lemma Om:a2 fX iy jA cl 2080 2209 7 [] Y5 af=true:=by decide +kernel
lemma Ca:N fX af 7:=b4 (H (J j2)) (F Bz (F (c0 4087 Xq) a1)) Om
lemma On:a2 jc iy 38134620163 hG 32 32 8 [] Y6 af=true:=by decide +kernel
lemma Xr:N jc af 8:=b4 (J (J j2)) (F Ca a1) On
lemma Xs:N 195567 ag 8:=V (H (G (J c2))) Xr
lemma Xt:N fw ag 6:=V (J (G (J c2))) Bu
lemma Xu:N hW ag 7:=V (I (G (J c2))) Ca
lemma Oo:a2 gq jO jq bx cx 0x8218e3 8 [] Y7 ag=true:=by decide +kernel
lemma Xv:N gq ag 8:=b4 (I (J j2)) (F (c0 2047 Aq) (F (c0 2047 v8) (F Xt (F Xu a1)))) Oo
set_option maxHeartbeats 0 in
lemma Op:a2 cs fT fj bs gh jM 10 [] Y8 ag=true:=by decide +kernel
lemma C2:N cs ag 10:=b4 (G (J j2)) (F Aj (F (c0 2047 Au) (F (c0 2047 Ax) (F Xf (F Xg (F Xh (F Xi (F Xj (F Xk (F Xl (F Xm (F Xo (F Xs (F Xv a1)))))))))))))) Op
lemma Xw:Y a3 ag 13 ag:=c8 c7 c9 (G (G (J c2))) C2
lemma Xx:Y a3 be 13 be:=c8 c7 c9 (H (H (I c2))) Bs
lemma Xy:Y a3 bi 13 bi:=c8 c7 c9 (J (H (I c2))) Bm
lemma Xz:Y a3 bj 13 bj:=c8 c7 c9 (I (H (I c2))) Bl
lemma Ya:Y a3 ay 13 ay:=c8 c7 c9 (G (H (I c2))) Bk
lemma Yb:Y a3 bc 13 bc:=c8 c7 c9 (H (J (I c2))) H1
lemma Yc:Y a3 aw 13 aw:=c8 c7 c9 (J (J (I c2))) G0
lemma Yd:Y a3 az 13 az:=c8 c7 c9 (I (J (I c2))) Br
lemma Ye:Y a3 bg 13 bg:=c8 c7 c9 (G (J (I c2))) (a6 (I (G (J a7))) n2)
lemma Yf:Y a3 bf 13 bf:=c8 c7 c9 (H (I (I c2))) Bf
lemma Yg:Y a3 ar 13 ar:=c8 c7 c9 (J (I (I c2))) y5
lemma Yh:Y a3 ax 13 ax:=c8 c7 c9 (I (I (I c2))) v4
lemma Yi:Y a3 bk 13 bk:=c8 c7 c9 (G (I (I c2))) Bq
lemma Yj:Y a3 (B 3837) 13 (B 3837):=c8 c7 c9 (H (G (I c2))) (a6 (J (G (I c2))) n2)
lemma Yk:Y a3 aF 13 aF:=c8 c7 c9 (I (G (I c2))) Be
lemma Yl:Y a3 br 13 br:=c8 c7 c9 (G (G (I c2))) (a6 (H (G (J b6))) G8)
lemma Ym:Y a3 au 13 au:=c8 c7 c9 (H (H (G c2))) m6
lemma Yn:Y a3 bh 13 bh:=c8 c7 c9 (J (H (G c2))) I7
lemma Yo:Y a3 bl 13 bl:=c8 c7 c9 (I (H (G c2))) Bp
lemma Yp:Y a3 (B 3581) 13 (B 3581):=c8 c7 c9 (G (H (G c2))) (a6 (H (J (G c2))) n2)
lemma Yq:Y a3 (B 3579) 13 (B 3579):=c8 c7 c9 (J (J (G c2))) (a6 (I (J (G c2))) H4)
lemma Yr:Y a3 (B 3575) 13 (B 3575):=c8 c7 c9 (G (J (G c2))) (a6 (H (I (G c2))) B6)
lemma Ys:Y a3 (B 3567) 13 (B 3567):=c8 c7 c9 (J (I (G c2))) (a6 (I (I (G c2))) H3)
lemma Yt:Y a3 (B 3070) 13 (B 3070):=c8 c7 c9 (G (I (G c2))) (a6 (H (G (G c2))) C1)
lemma Yu:N 469763868 (B 3069) 7:=V (J (G (G c2))) m6
lemma Yv:Y a3 (B 3069) 13 (B 3069):=c8 c7 c9 (I (G (G c2))) Yu
lemma Yw:Y a3 (B 3067) 13 (B 3067):=c8 c7 c9 (G (G (G c2))) (a6 (H (H (H c3))) C1)
lemma Yx:N 357912597 (B 3063) 8:=V (J (H (H c3))) y5
lemma Yy:Y a3 (B 3063) 13 (B 3063):=c8 c7 c9 (I (H (H c3))) Yx
lemma Yz:Y a3 aN 13 aN:=c8 c7 c9 (G (H (H c3))) (a6 (H (J (H c3))) C1)
lemma Za:N 939753528 aN 7:=V (J (J (H c3))) v4
lemma Zb:N 939527736 aN 7:=V (I (J (H c3))) v4
lemma Zc:N 822287424 aN 7:=V (G (J (H c3))) v4
lemma Zd:N 419534400 aN 7:=V (H (I (H c3))) v4
lemma Oq:a2 jn 268605984 687932505 bx cx 0x8a28a2 10 [] Y9 aN=true:=by decide +kernel
lemma Ze:N jn aN 10:=b4 (H (I j2)) (F Za (F Zb (F Zc (F Zd a1)))) Oq
lemma Cb:N ev ax 10:=V (J (I (H c3))) Ze
lemma Os:a2 cs fT fj bs 32 32 11 [] Z0 ax=true:=by decide +kernel
lemma Zf:Y cs ax 11 []:=c4 (J (I j2)) (F Cb a1) Os
lemma Zg:N gb aF 7:=V (I (I (H c3))) m6
lemma Zh:N dd aF 7:=V (G (I (H c3))) m6
lemma Ot:a2 hI 4100 83902785 4095 32 32 5 [] Z1 ad=true:=by decide +kernel
lemma Zi:N hI ad 5:=b4 (I (I j2)) (F Bt a1) Ot
lemma Zj:N hI ao 5:=V (H (G (H c3))) Zi
lemma Zk:N 57358 ak 4:=V (J (G (H c3))) e8
lemma Zl:N 28679 ak 4:=V (I (G (H c3))) e8
lemma Zm:N ir ao 4:=V (G (G (H c3))) e8
lemma Zn:N 53261 ak 4:=V (H (H (J c3))) v3
lemma Cc:N dj ak 6:=V (J (H (J c3))) g4
lemma Zo:N hJ ao 4:=V (I (H (J c3))) e8
set_option maxHeartbeats 0 in
lemma Ou:a2 ce fg el ch fz 0x258e59659648a2 10 [] Z2 aF=true:=by decide +kernel
lemma Zp:N ce aF 10:=b4 (G (I j2)) (F Zg (F Zh (F (a6 (I (H (I a7))) Zj) (F (a6 (G (H (I a7))) Zk) (F (a6 (G (H (I a7))) Zl) (F (a6 (I (H (I a7))) Zm) (F (a6 (G (H (I a7))) Zn) (F (a6 (G (H (I a7))) Cc) (F (a6 (I (H (I a7))) Zo) a1))))))))) Ou
lemma Cd:N ce bf 10:=V (G (H (J c3))) Zp
lemma Ov:a2 cs fT fj bs 32 32 11 [bw] Z3 bf=true:=by decide +kernel
lemma Zq:Y cs bf 11 [bw]:=c4 (H (G j2)) (F Cd a1) Ov
lemma Zr:N gc bg 7:=V (H (J (J c3))) m6
lemma Ce:N jw ae 7:=V (J (J (J c3))) Bd
lemma Cf:N gW ae 4:=V (I (J (J c3))) e8
lemma Cg:N ju ae 4:=V (G (J (J c3))) v3
lemma Zs:N 167813760 al 4:=V (H (I (J c3))) v3
lemma Zt:N gV al 6:=V (J (I (J c3))) g4
lemma Zu:N gD al 6:=V (I (I (J c3))) g4
lemma Zv:N gY al 6:=V (G (I (J c3))) g4
lemma Zw:N fx al 6:=V (H (G (J c3))) g4
lemma Ow:a2 ev 33724960 687874251 bx co 0x8a28a2922 9 [] Z4 al=true:=by decide +kernel
lemma Ch:N ev al 9:=b4 (J (G j2)) (F H0 (F Zs (F Zt (F Zu (F Zv (F Zw a1)))))) Ow
lemma Ci:N ev ae 9:=V (J (G (J c3))) Ch
lemma Zx:N 153354816 ai 4:=V (I (G (J c3))) e8
lemma Zy:N iC ai 4:=V (G (G (J c3))) e8
lemma Zz:N hB ai 6:=V (H (H (I c3))) g4
lemma aA:N im ai 6:=V (J (H (I c3))) g4
lemma aB:N ew ai 6:=V (I (H (I c3))) t1
lemma Ox:a2 gF 35389956 jD dh co 0x8a28a4920 9 [] Z5 ai=true:=by decide +kernel
lemma aC:N gF ai 9:=b4 (I (G j2)) (F n2 (F Zx (F Zy (F Zz (F aA (F aB a1)))))) Ox
lemma aD:N ij ae 9:=V (G (H (I c3))) aC
lemma Oy:a2 cs fT fj bs gm 0x8619a68e39a4 11 [cn,bw] Z6 bg=true:=by decide +kernel
lemma aE:Y cs bg 11 [cn,bw]:=c4 (G (G j2)) (F (a6 (G (G (J a7))) I8) (F (a6 (G (G (J a7))) Bg) (F Zr (F (a6 (G (G (J a7))) Ce) (F (a6 (G (G (J a7))) Cf) (F (a6 (G (G (J a7))) Cg) (F (a6 (G (G (J a7))) Ci) (F (a6 (G (G (J a7))) aD) a1)))))))) Oy
lemma aG:N gc au 7:=V (H (J (I c3))) m6
lemma aH:N gb au 7:=V (J (J (I c3))) m6
lemma Oz:a2 ce fg el ch dr 0x228a38a3 10 [] Z7 au=true:=by decide +kernel
lemma aI:N ce au 10:=b4 (g9 (H n6)) (F (a6 (I (J (I c3))) H0) (F m6 (F (a6 (G (J (I c3))) Cc) (F aG (F aH a1))))) Oz
lemma Cj:N ce az 10:=V (H (I (I c3))) aI
lemma Pa:a2 cs fT fj bs 32 32 11 [4032,cn,bw] Z8 az=true:=by decide +kernel
lemma aJ:Y cs az 11 [4032,cn,bw]:=c4 (h7 (H n6)) (F Cj a1) Pa
lemma aK:N il ae 4:=V (J (I (I c3))) e8
lemma aL:N ik ae 4:=V (I (I (I c3))) e8
lemma aM:N 587345920 ae 4:=V (G (I (I c3))) v3
lemma aO:N ii ae 8:=V (H (G (I c3))) n2
lemma aP:N ig ae 8:=V (J (G (I c3))) n2
lemma aQ:N ce ae 9:=V (I (G (I c3))) C0
set_option maxHeartbeats 0 in
lemma Pb:a2 cs fT fj bs gh jL 11 [63,4032,cn,bw] Z9 ae=true:=by decide +kernel
lemma aR:Y cs ae 11 [63,4032,cn,bw]:=c4 (g9 (J n6)) (F B7 (F C3 (F Ci (F Ep (F I8 (F Ce (F Cg (F Cf (F aK (F aL (F aM (F aO (F aP (F aQ a1)))))))))))))) Pb
lemma aS:Y cs ae 11 [4032,cn,bw]:=d2 63 (G (H (J a7))) aJ (d1 (G (G (I c3))) aR)
lemma aT:Y cs ae 11 [cn,bw]:=d2 4032 (I (I (I a7))) aE (d1 (H (H (G c3))) aS)
lemma aU:Y cs ae 11 [bw]:=d2 cn (H (I (I a7))) Zq (d1 (J (H (G c3))) aT)
lemma aV:Y cs ae 11 []:=d2 bw (G (J (J a7))) Zf (d1 (H (I (J a7))) aU)
lemma Ck:N cs ae 11:=m7 aV
lemma aW:Y a3 (B 2943) 13 (B 2943):=c8 c7 c9 (I (H (G c3))) (a6 (G (H (G c3))) Ck)
lemma aX:Y a3 (B 2046) 13 (B 2046):=c8 c7 c9 (H (J (G c3))) (a6 (J (J (G c3))) C2)
lemma aY:Y a3 (B 2045) 13 (B 2045):=c8 c7 c9 (I (J (G c3))) (a6 (G (J (G c3))) C2)
lemma aZ:Y a3 (B 2043) 13 (B 2043):=c8 c7 c9 (H (I (G c3))) (a6 (J (I (G c3))) C2)
lemma bA:N 11012778 ag 5:=V (I (I (G c3))) q7
lemma bB:N 10750569 ag 5:=V (G (I (G c3))) q7
lemma bC:N 11714560 ao 4:=V (H (G (G c3))) k7
lemma bD:N 180268 ao 4:=V (J (G (G c3))) k7
lemma bE:N jP ao 4:=V (I (G (G c3))) k7
lemma bF:N fe ao 6:=V (G (G (G c3))) s0
lemma Pc:a2 hC jf ji dq cx 0x8228a2 7 [] Aa ao=true:=by decide +kernel
lemma bG:N hC ao 7:=b4 (g9 (h7 (J n6))) (F bC (F bD (F bE (F bF a1)))) Pc
lemma bH:N gK af 7:=V (H (H f7)) bG
lemma bI:N 11182122 ag 5:=V (J (H f7)) q7
set_option maxHeartbeats 0 in
lemma Pd:a2 11448363 9343008 2105355 cl 32 33 7 [] Ab ag=true:=by decide +kernel
lemma bJ:N 11448363 ag 7:=b4 (h7 (h7 (J n6))) (F bI a1) Pd
lemma Pe:a2 11451115 gM 2105547 bx cx 0x8618e3 9 [] Ac bq=true:=by decide +kernel
lemma bK:N 11451115 bq 9:=b4 (g9 (I n6)) (F (a6 (I (H f7)) bA) (F (a6 (I (H f7)) bB) (F (a6 (g9 (G (H f7))) bH) (F (a6 (I (H f7)) bJ) a1)))) Pe
lemma bM:Y a3 bq 13 bq:=c8 c7 c9 (h7 (G (H f7))) bK
lemma bN:Y a3 (B 2031) 13 (B 2031):=c8 c7 c9 (H (J f7)) (a6 (g9 (J (J f7))) Ch)
lemma bO:Y a3 aq 13 aq:=c8 c7 c9 (h7 (J (J f7))) Ak
lemma bP:Y a3 (B 2942) 13 (B 2942):=c8 c7 c9 (I (J f7)) (a6 (g9 (G (J f7))) Cj)
lemma bQ:Y a3 (B 2941) 13 (B 2941):=c8 c7 c9 (h7 (G (J f7))) (a6 (H (I f7)) Ck)
lemma bS:Y a3 (B 2939) 13 (B 2939):=c8 c7 c9 (J (I f7)) (a6 (I (I f7)) Cd)
lemma bT:N jP ad 4:=V (g9 (G (I f7))) k7
lemma Pf:a2 jm iK 16705 ea 32 32 5 [] Ad ad=true:=by decide +kernel
lemma bU:N jm ad 5:=b4 (h7 (I n6)) (F bT a1) Pf
lemma bV:N 647651328 ae 5:=V (h7 (G (I f7))) bU
lemma Pg:a2 798723 790528 8195 511 0 0 3 [] Ae ar=true:=by decide +kernel
lemma bW:N 798723 ar 3:=b4 (g9 (G n6)) a1 Pg
lemma bX:N 579338274 ae 4:=V (H (G f7)) k7
lemma Ph:a2 fX iy jA cl gu 0x23923 8 [] Af ar=true:=by decide +kernel
lemma Cl:N fX ar 8:=b4 (g9 (h7 (G n6))) (F (a6 (G (G (H a7))) y4) (F bW (F (a6 (G (G (H a7))) bX) a1))) Ph
lemma bY:N 647651366 ar 8:=V (g9 (J (G f7))) Cl
lemma Pi:a2 jv 43913252 620781571 bx dr 0x21864921 10 [] Ag ar=true:=by decide +kernel
lemma bZ:N jv ar 10:=b4 (h7 (h7 (G n6))) (F y5 (F (a6 (H (G (J a7))) Bz) (F (a6 (G (G (H a7))) bV) (F Cl (F bY a1))))) Pi
lemma cA:Y a3 (B 2935) 13 (B 2935):=c8 c7 c9 (h7 (J (G f7))) (a6 (I (G f7)) bZ)
lemma cB:Y a3 (B 2927) 13 (B 2927):=c8 c7 c9 (g9 (G (G f7))) (a6 (h7 (G (G f7))) Cb)
abbrev Iu:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,2911,2927,2935,2939,2941,2942,2943,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iy:Z a3 e1 68402898395 cm 0 0 13 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hq:(i0 cm 0 0 13 [] a3 (f8 a3 e1 [] X)).all (fun s=>Iu.any (fun m=>s.ws.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ht:a8 a3 13:=Hs Iy c7 Hq (F bO (F bN (F bM (F aZ (F aY (F aX (F Xw (F fL (F cB (F cA (F bS (F bQ (F bP (F aW (F Pn (F Yz (F Yy (F Yw (F Yv (F Yt (F Xe (F Pl (F Ys (F Yr (F Yq (F Yp (F Yo (F Xd (F Yn (F Ym (F Yl (F Yk (F Yj (F Yi (F Xc (F Pm (F Yh (F Yg (F Yf (F Ye (F Yd (F Xb (F Yc (F Yb (F Ya (F Xz (F Xy (F Xx (F Xa (F Wt (F Wz (F Wy (F Wx (F Ww (F Wv (F Wu a1))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev B0:List (Nat×Nat):=[]
abbrev p9:Nat:=jB
lemma M5:p9≠0/\p9≠a3:=by decide +kernel
lemma He:p6 (O5.map (fun p=>(p9:ℕ).testBit (6*p.1.val+p.2.val)))=p9:=by decide +kernel
lemma Ig:f5 B0 a3=a3:=by decide +kernel
lemma Hp:f5 B0 p9=e1&&&a3:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ho:(v5 a3).image (f5 B0)=v5 a3:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,E8 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(316578340:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,e9 a3 (v5 a3) (d8 p4 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Iz i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:d8 p4 i=0
      . exact Or.inl hx0
      . by_cases hx1:d8 p4 i=a3
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Hx P0 (Nat.le_of_not_lt h))
 have hfin:d8 (x7 C.gates p4) C.output=p9:=by
  rw [← He,d8,Ii,List.map_map]
  congr 1;unfold p4;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=x0 (nu2:=1) (Ij p9 C.gates hF M5.1 M5.2 12 p4 (v5 a3) P0 Jr hinv C.output hfin) hs (by rw [Fk];exact hN)
 have moved:=K0 B0 a3 p9 13 1 (v5 a3) hb
 rw [Ig,Hp,Ho] at moved
 exact Ht moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Kp (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (316578340:ℕ).testBit (6*u.val+v.val)) C):14 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124609__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def E9:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[3,11]⟩,⟨.or,[4,9]⟩,⟨.or,[5,13]⟩,⟨.and,[0,8]⟩,⟨.or,[12,15]⟩,⟨.not,[14]⟩,⟨.or,[1,10]⟩,⟨.or,[6,9]⟩,⟨.and,[2,19]⟩,⟨.or,[7,18]⟩,⟨.or,[13,16]⟩,⟨.or,[17,21]⟩,⟨.and,[22,23]⟩,⟨.or,[20,24]⟩],25⟩
theorem Kk:PEqualNP.MetaComplexity.FanInTwo E9:=by
 intro g hg
 simp only [E9,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124609__k14_aux
open PEqualNP.Outside.V_meta_124609__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124609__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 316578340 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 316578340 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨E9, Kk, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Kp C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
