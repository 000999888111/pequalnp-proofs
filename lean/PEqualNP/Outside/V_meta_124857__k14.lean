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
namespace PEqualNP.Outside.V_meta_124857__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def f0:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>f0 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,f0 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,f0 k (nu - 1) (insert z av))
def g0:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>g0 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,g0 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,g0 u (un - 1) (insert z av0) av)
def Q0 (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def i6 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Q0 bop uop isU A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def e4:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (i6 bop uop false s z s'/\e4 nu zs s') \/
   (0 < nu/\i6 bop uop true s z s'/\e4 (nu - 1) zs s')
variable {bop uop goal}
theorem r3 {k nu1 nu2:ℕ} {av:Finset α} (h:f0 bop uop goal k nu1 av) (hle:nu1 ≤ nu2) :
  f0 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hle)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail hle⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem F2 {k n nu1 nu2:ℕ} {av:Finset α} (h:f0 bop uop goal k nu1 av)
  (hle:k ≤ n) (hnu:nu1 ≤ nu2):f0 bop uop goal n nu2 av:=by
 have h1:f0 bop uop goal k nu2 av:=r3 h hnu
 induction hle with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem w9 {k nu:ℕ} {av1 av2:Finset α} (h:f0 bop uop goal k nu av1) (hsub:av1 ⊆ av2) :
  f0 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem E1 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:g0 bop uop u un av0 av1) (hsub:av2 ⊆ av1):g0 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,ha,z,hz,ih tail⟩)
theorem N1 {u un m mn:ℕ} {av0 av:Finset α}
  (hr:g0 bop uop u un av0 av) (hb:f0 bop uop goal m mn av) :
  f0 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using r3 (w9 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
  . have hsub:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,hsub ▸ ih tail⟩)
theorem L6 {u un:ℕ} {av0 av:Finset α} (h:g0 bop uop u un av0 av) :
 g0 bop uop (u+1) un av0 av:=Or.inl h
theorem M0 {u un:ℕ} {av0 av:Finset α} (h:g0 bop uop u un av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  g0 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,x,hx,w,hw,ih tail⟩)
theorem M1 {u un:ℕ} {av0 av:Finset α} (h:g0 bop uop u un av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  g0 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . have heq:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [heq] using ih tail⟩)
theorem L4 {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:g0 bop uop u un av0 s) (hs:i6 bop uop isU s z s') :
  g0 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases hok with ⟨a,b,hab,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using E1 (M0 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 | true =>
  rcases hok with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using E1 (M1 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem L5 {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:e4 bop uop goal nu1 zs s) (hle:nu1 ≤ nu2) :
  e4 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
  . exact ⟨s',Or.inl ⟨hst,ih htl hle⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,hst,ih htl (by omega)⟩⟩
theorem M9 {k nu:ℕ} {av:Finset α} (h:f0 bop uop goal k nu av) :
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
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,L5 htr (by omega)⟩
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
theorem Dt {nu:ℕ} {zs:List α} {s:Finset α} (h:e4 bop uop goal nu zs s) :
  f0 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hseq,rfl⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hseq,rfl⟩,htl⟩⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,w9 hb hsub⟩)
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,rfl,hz⟩
    exact Or.inr (Or.inr ⟨hpos,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,w9 hb hsub⟩)
theorem i9 {nu:ℕ} {zs:List α} {s:Finset α} (h:e4 bop uop goal nu zs s) :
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
theorem Ds (D:α->Prop) (hd:D goal)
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
theorem Du (D:α->Prop) (hd:D goal)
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
theorem E4 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:e4 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,hout,rfl,rfl⟩,htl⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,hout,rfl,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
    have ht:=i9 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
    have ht:=i9 htl;rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le ({a}:Finset α) rest
    simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def x0 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,Q0 bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def g3:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (x0 bop uop false ls s z s'/\g3 nu z zs s') \/
   (0 < nu/\x0 bop uop true ls s z s'/\g3 (nu - 1) z zs s')
variable {bop uop goal}
theorem i5 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:g3 bop uop goal nu ls zs s) :
  e4 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
  . exact ⟨s',Or.inr ⟨hpos,⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
theorem Eb {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:g3 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  g3 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,hpc,hout,hs,rfl⟩,htl⟩ | ⟨_,⟨A,rest,hok,_,hout,hs,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=i9 (i5 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest
    have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];rw [hs] at hc;simp only [List.length_cons] at hc;omega
    exact ⟨insert z rest,Or.inl ⟨⟨{a,b},rest,⟨a,b,hab,rfl,hz⟩,hpc,hout,hs,rfl⟩,ih htl hcard'⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=i9 (i5 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,rfl,_⟩
    have hu:=Finset.card_union_le ({a}:Finset ℕ) rest
    rw [hs] at hc;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
lemma Ex {isU1 isU2:Bool} {s0 s1 d5:Finset ℕ} {z1 z2:ℕ}
  (h1:i6 bop uop isU1 s0 z1 s1) (h2:i6 bop uop isU2 s1 z2 d5)
  (hnot:¬ x0 bop uop isU2 z1 s1 z2 d5) :
  (∃ s' ⊆ s0,i6 bop uop isU1 s' z1 d5) \/
  (z2 < z1/\∃ sm,i6 bop uop isU2 s0 z2 sm/\i6 bop uop isU1 sm z1 d5):=by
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
def u8:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\u8 xs ys)
 | _,_=>False
lemma Ea (pfx:List ℕ) {xs ys:List ℕ} (h:u8 xs ys) :
  u8 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Fg:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ u8 ys xs:=by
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
def j6 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (i6 bop uop false s0 z sm/\j6 bop uop un zs sm s) \/
   (0 < un/\i6 bop uop true s0 z sm/\j6 bop uop (un - 1) zs sm s)
lemma Ek {u1 u2:ℕ} {p q:List ℕ} {s0 s1 d5:Finset ℕ}
  (h1:j6 bop uop u1 p s0 s1) (h2:j6 bop uop u2 q s1 d5) :
  j6 bop uop (u1+u2) (p++q) s0 d5:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Ey {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 d5:Finset ℕ} {z:ℕ}
  (h1:j6 bop uop un p s0 s1) (h2:i6 bop uop isU s1 z d5) :
  j6 bop uop (un+isU.toNat) (p++[z]) s0 d5:=by
 apply Ek h1
 cases isU with
 | false=>exact ⟨d5,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨d5,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Dm {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:j6 bop uop u1 p s0 s1) (h2:e4 bop uop goal u2 q s1) :
  e4 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Dv {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:j6 bop uop un p s0 s) :
  g0 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 d5:Finset ℕ),
   g0 bop uop u un0 av0 s1->j6 bop uop un1 p s1 d5 ->
   g0 bop uop (u+p.length) (un0+un1) av0 d5:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 d5 hr htr
   rcases htr with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 d5 hr htr
   rcases htr with ⟨sm,⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
   . have hr':=L4 hr hst
     have res:=ih (u+1) un0 un1 sm d5 (by simpa using hr') htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=L4 hr hst
     have res:=ih (u+1) (un0+1) (un1 - 1) sm d5 (by simpa using hr') htl
     have heq:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [heq] at res
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s hsub h
lemma Do:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  j6 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\j6 bop uop u_prev L s_cur s_prev/\i6 bop uop isU1 s_prev z1 s:=by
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
lemma Ei {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e4 bop uop goal nu_tot zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,e4 bop uop goal nu_tot ys s')->¬ u8 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx ≤ nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   j6 bop uop un_pfx pfx s0 s ->
   e4 bop uop goal nu_sfx sfx s ->
   g3 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum heq_full hlen hreach htr
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl ≤ nu_sfx ->
    i6 bop uop isU2 s z2 s_next ->
    e4 bop uop goal nu_tl sfx s_next ->
    x0 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    g3 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 hst2 htr_tl
   have hpor2:x0 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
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
      Do prev_rev.reverse un_pfx z1 s0 s (hp ▸ hreach)
     rcases Ex hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:g0 bop uop prev_rev.reverse.length u_prev av0 s' :=
        E1 (Dv hs0 hr_prev) hs'sub
       have htr_short:e4 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨hst_short,by simpa using htr_tl⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_short,by simpa using htr_tl⟩⟩
       have hb_tl:f0 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using Dt htr_short
       have hb_all:f0 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        r3 (N1 hr_av hb_tl) (by omega)
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=M9 hb_all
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
        L5 (Dm hr_prev htr_tail) (by omega)
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:u8 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Ea prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':j6 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Ey hreach hst2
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
theorem Fb {k nu:ℕ} {av0:Finset ℕ} (h:f0 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length ≤ k/\∃ s ⊆ av0,g3 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=M9 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e4 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t ≤ k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e4 bop uop goal nu zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e4 bop uop goal nu zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Fg t (fun xs=>∃ s ⊆ av0,e4 bop uop goal nu xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Ei hs hmin_len hlex_min zs [] 0 nu s (by omega) rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end Por
section Lists
theorem Hc {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem Hp {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem q9 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Hc L f c h1 h2
theorem e7 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Hp L f s c h1 h2
theorem a3 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem He {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem A3 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma P2 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma e6 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma e2 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma l7 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem d3 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a9 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma B4 (x l:ℕ):a9 x l=(x/64^l) % 64:=by
 unfold a9
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma j2 (x:ℕ):a9 x 0=x % 64:=by rw [B4];simp
lemma j1 (x l:ℕ):a9 x (l+1)=a9 (x/64) l:=by
 rw [B4,B4,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma p7 (x y l:ℕ):a9 (x&&&y) l=a9 x l&&&a9 y l:=by
 unfold a9
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma x2 (x y l:ℕ):a9 (x|||y) l=a9 x l|||a9 y l:=by
 unfold a9
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma L3:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a9 x l+a9 y l < 64) ->
  x+y < 64^L/\∀ l < L,a9 (x+y) l=a9 x l+a9 y l:=by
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
  have h0:x % 64+y % 64 < 64:=by simpa [j2] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a9 (x/64) l+a9 (y/64) l < 64:=fun l hl=>by
   simpa [j1] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [j2,j2,j2,hmod]
    | succ l=>rw [j1,j1,j1,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma h5:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a9 y l ≤ a9 x l) ->
  x - y < 64^L/\∀ l < L,a9 (x - y) l=a9 x l - a9 y l:=by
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
  have h0:y % 64 ≤ x % 64:=by simpa [j2] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a9 (y/64) l ≤ a9 (x/64) l:=fun l hl=>by
   simpa [j1] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64 ≤ x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,a9 b l ≤ a9 a l)->b ≤ a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64 ≤ a % 64:=by simpa [j2] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [j1] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [j2,j2,j2,hmod]
  | succ l=>rw [j1,j1,j1,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def f2:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f2 L
def f4 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*f4 K rest
lemma p4:∀ (L x:ℕ),x < 64^L ->
  (x&&&f2 L=f2 L<->∀ l < L,32 ≤ a9 x l):=by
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
    | zero=>rw [j2];exact h0
    | succ l=>rw [j1];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [j2] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [j1] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma A4 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K ≤ 30) (hLb:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 19+K) :
  f4 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a9 (f4 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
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
    | zero=>rw [j2];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [j1]
     have hdiv:((32+K - p.2)+64*f4 K rest)/64=f4 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma w4 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma G3 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u|||v) ≤ 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma F8 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u&&&v) ≤ 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Fm {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Er {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Fa {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Fn {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u|||x)|||(v&&&y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Fo {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u&&&x)|||(v|||y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma r4 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def b9 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d1 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def e8 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma P0 (M a b:ℕ):b9 M a b=b9 M b a:=by
 simp [b9,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma j3 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma j9 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma x1 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma p8 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma M2 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:e8 M' av (a&&&M')) (hb:e8 M' av (b&&&M'))
  (hz:z ∈ b9 M a b) :
  e8 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ b9 M' a' b'):=by
 simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [j3] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,j3];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [j9] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,p8 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,p8 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma M3 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:e8 M' av (a&&&M')) (hz:z ∈ d1 M a) :
  e8 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d1 M' a'):=by
 simp only [d1,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [x1 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def c8 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma k6 (M' w:ℕ):c8 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold c8;simp
theorem K4 {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   e4 (b9 M) (d1 M) target nu zs s ->
   (∀ w ∈ s,e8 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>c8 M' w=true)).card ≤ zs.length /\
    f0 (b9 M') (d1 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av htr hinv
  change s={target} at htr;subst htr
  have hnf:c8 M' target=false:=by
   cases h:c8 M' target
   . rfl
   . rcases (k6 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>c8 M' w=true)=∅:=by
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
    have hinv_rest:∀ w ∈ rest,e8 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>c8 M' w=true)).card ≤
      (rest.filter (fun w=>c8 M' w=true)).card +
      (if c8 M' a=true then 1 else 0)+(if c8 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>c8 M' w=true))
      (rest.filter (fun w=>c8 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>c8 M' w=true)).card ≤
       (if c8 M' a=true then 1 else 0)+(if c8 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>c8 M' w=true)).card =
      (rest.filter (fun w=>c8 M' w=true)).card+(if c8 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:c8 M' a=true->c8 M' b=true->c8 M' z=true:=by
     intro hfa hfb
     rw [k6] at hfa hfb ⊢
     simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [j3]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [j9]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:c8 M' a=true\/c8 M' b=true\/c8 M' z=true
    . have hz_in:e8 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (k6 M' a).mp hfa with h0 | h1
         . simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [j3,h0];left;simp
           . rw [j9,h0,Nat.zero_or];exact hb_inv
         . simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [j3,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [j9,h1,Nat.or_comm,p8 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (k6 M' b).mp hfb with h0 | h1
         . simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [j3,h0];left;simp
           . rw [j9,h0,Nat.or_zero];exact ha_inv
         . simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [j3,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [j9,h1,p8 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (k6 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,e8 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:c8 M' a <;> cases hfb:c8 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':c8 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':c8 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':c8 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases M2 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,e8 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,e8 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have hinv_rest:∀ w ∈ rest,e8 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:c8 M' z=c8 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,k6,k6,x1 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>c8 M' w=true)).card ≤
      (rest.filter (fun w=>c8 M' w=true)).card+(if c8 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if c8 M' a=true then {a} else ∅)
      (rest.filter (fun w=>c8 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>c8 M' w=true)).card =
      (rest.filter (fun w=>c8 M' w=true)).card+(if c8 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:c8 M' a=true
    . have hz_in:e8 M' av (z&&&M'):=by
       rcases (k6 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,e8 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,r3 hb' (by omega)⟩
    . rcases M3 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,e8 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,r3 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z rest,e8 M' (insert (z&&&M') av) (w&&&M'):=by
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
def o7:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*o7 l
theorem F3 (l:List Bool) (i:ℕ):(o7 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [o7]
 | cons b l ih =>
  cases i with
  | zero=>simp only [o7,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [o7];cases b
   . simp
   . simp;omega
def k5 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=o7 (pairs.map fun pq=>w.testBit pq.1)
def k4 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=o7 (pairs.map fun pq=>w.testBit pq.2)
lemma N6 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma j5 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (k5 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [k5,F3,N6]
lemma j4 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (k4 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [k4,F3,N6]
lemma Hw (pairs:List (ℕ×ℕ)) (a b:ℕ):k5 pairs (a&&&b)=k5 pairs a&&&k5 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,j5,j5,j5]
 split_ifs <;> simp
lemma Io (pairs:List (ℕ×ℕ)) (a b:ℕ):k5 pairs (a|||b)=k5 pairs a|||k5 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,j5,j5,j5]
 split_ifs <;> simp
lemma Hu (pairs:List (ℕ×ℕ)) (a b:ℕ):k4 pairs (a&&&b)=k4 pairs a&&&k4 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,j4,j4,j4]
 split_ifs <;> simp
lemma Id (pairs:List (ℕ×ℕ)) (a b:ℕ):k4 pairs (a|||b)=k4 pairs a|||k4 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,j4,j4,j4]
 split_ifs <;> simp
lemma Hx {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  k5 pairs (M^^^a)=(2^pairs.length - 1)^^^k5 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,j5,j5]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Hv {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  k4 pairs (M^^^a)=(2^pairs.length - 1)^^^k4 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,j4,j4]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def x3 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def F9 (pq:ℕ×ℕ):Bool :=
 Nat.beq (pq.1/6) (pq.2/6)||Nat.beq (pq.1 % 6) (pq.2 % 6)
def l5 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>F9 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!F9 (p,q)).map fun q=>(p,q))
lemma E7 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ l5 M target cells<->pq ∈ x3 M target cells:=by
 simp only [l5,x3,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter]
 constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:F9 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma F1 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ l5 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 rw [E7] at hpq
 simp only [x3,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end Encoding
def b5:ℕ:=9223372036854775807
def r6:ℕ:=1267650600228229401496703205375
def Dg {α:Type} (b:Bool) (f:Bool->α):α :=
 Bool.rec (motive:=fun _=>α) (f false) (f true) b
lemma v4 {α:Type} (b:Bool) (f:Bool->α):Dg b f=f b:=by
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
 w.lo0=w.lo&&&b5/\w.hi0=w.hi&&&b5/\w.s00=w.s0&&&b5
lemma m2 (x y:ℕ):(x&&&b5)&&&(y&&&b5)=(x&&&y)&&&b5:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases x.testBit r <;> cases y.testBit r <;> cases b5.testBit r <;> rfl
lemma l4 (x y:ℕ):(x&&&b5)|||(y&&&b5)=(x|||y)&&&b5:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases x.testBit r <;> cases y.testBit r <;> cases b5.testBit r <;> rfl
lemma o4 (x y:ℕ):(x&&&b5)^^^(y&&&b5)=(x^^^y)&&&b5:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor]
 cases x.testBit r <;> cases y.testBit r <;> cases b5.testBit r <;> rfl
structure e3 where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
section FastEval
def b4 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def q8 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem h8 (n:ℕ) (f:ℕ->Bool):b4 n f=f n:=by cases n <;> rfl
theorem q3 {α:Type} (n:ℕ) (f:ℕ->α):q8 n f=f n:=by cases n <;> rfl
def e5 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem g6 (x y:Bool):e5 x y=(x||y):=by cases x <;> rfl
def h6 (ls a b s:ℕ):Bool :=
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
theorem Hy (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):h6 ls a b s=true:=by
 unfold h6;simp only [d3]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Hn (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):t0 ls a s=true:=by
 unfold t0;simp only [d3]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def c5 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a4 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (c5 d w) ih) ws
theorem r8 (d:Bool):a4 d []=0:=rfl
theorem k0 (d:Bool) (w:E) (ws:List E):a4 d (w::ws)=(c5 d w)|||a4 d ws:=rfl
theorem B0 (d:Bool) (l1 l2:List E):a4 d (l1++l2)=a4 d l1|||a4 d l2:=by
 induction l1 with
 | nil=>simp [r8]
 | cons x xs ih=>simp [k0,ih,Nat.or_assoc]
theorem n4 (d:Bool) (ws:List E) (r:ℕ) :
  (a4 d ws).testBit r=ws.any (fun w=>(c5 d w).testBit r):=by
 induction ws with
 | nil=>simp [r8]
 | cons w ws ih=>simp [k0,ih]
def u3 (m60:ℕ) (ws:List E):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun r0 sA=>Nat.beq (Nat.lor r0 sA) m60)
  (fun w tl ih =>
   q8 (Nat.land w.hi w.s1) (fun wA =>
   q8 (a4 true tl) (fun suf =>
   fun r0 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (b4 (Nat.lor r0 w.s0) (fun r1 =>
      b4 (Nat.lor sA wA) (fun s1 =>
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
def n8 (m60:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool) (u3 m60 ws 0 0) true (Nat.beq (a4 false ws) m60)
def H4 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Ip (z:ℕ) (ws:List E):H4 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (H4 z xs) true (Nat.beq z x.tt)=_
  rw [d3,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def f9 (cell z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (H4 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem N7 {cell z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map E.tt) :
  f9 cell z ws=true:=by
 unfold f9;simp only [d3,Ip]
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
def m5 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem u9 (xs:List E):∀ acc k,m5 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change m5 xs (x::acc) k=_;rw [ih];simp
def k9 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem O5 (target:ℕ) (ws:List E):k9 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [k9];rfl
  | cons _ _=>simp [k9]
def l6 (nb:Bool) (target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e5 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (e5 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def o3 (nb:Bool) (cell target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e5 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (b4 (Nat.land a.tt b.tt) fun ab =>
     b4 (Nat.lor a.tt b.tt) fun aob =>
      e5 (Nat.beq a.tt target)
      (e5 (Nat.beq b.tt target)
      (e5 (Nat.beq ab target)
      (e5 (Nat.beq aob target)
       (Bool.rec (motive:=fun _=>Bool) false
        (e5 (Nat.beq ab ngoal)
        (e5 (Nat.beq aob ngoal)
         (b4 (Nat.xor cell a.tt) fun na =>
         b4 (Nat.xor cell b.tt) fun nbw =>
          e5 (Nat.beq (Nat.land na b.tt) target)
          (e5 (Nat.beq (Nat.lor na b.tt) target)
          (e5 (Nat.beq (Nat.land a.tt nbw) target)
             (Nat.beq (Nat.lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (b4 (Nat.land a.tt b.tt) fun ab =>
      b4 (Nat.lor a.tt b.tt) fun aob =>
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
def o6 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem In (ws:List E):o6 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change o6 _+1=_+1;rw [ih]
def u7 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls z:ℕ) (c:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (n8 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (a4 false c) m60))
  chkT
def v3 (d:Bool):List E->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=v3 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,d5::_=>Nat.lor (c5 d w2) d5::rest
  | _,[]=>[0]
def c1 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def H0 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
def d2 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s00 ih) ws
theorem k7 (ws:List E):c1 ws=a4 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (c1 ws)=Nat.lor w.s0 (a4 false ws);rw [ih]
theorem Hm (ws:List E):H0 ws=a4 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (H0 ws)=Nat.lor w.s1 (a4 true ws);rw [ih]
theorem F7 {ws:List E} (h:∀ w ∈ ws,g8 w) :
  d2 ws=c1 ws&&&b5:=by
 induction ws with
 | nil=>simp [d2,c1]
 | cons w ws ih =>
  have hw:=h w (by simp)
  have htl:=ih (fun x hx=>h x (by simp [hx]))
  change (w.s00|||d2 ws)=(w.s0|||c1 ws)&&&b5
  rw [hw.2.2,htl,l4]
def F4 (m60 m63:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
 b4 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
  Bool.rec (motive:=fun _=>Bool) false
   (b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
    b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
    b4 (Nat.xor zlo zhi) fun zs1 =>
    b4 (Nat.land zlo zs1) fun zs0 =>
     Bool.rec (motive:=fun _=>Bool) false
      (m5 mid post fun m=>m5 pre m fun r =>
       next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩::r))
      (Nat.beq (Nat.lor (Nat.lor (Nat.lor (c1 pre) (c1 mid)) (c1 post)) zs0) m60))
   (Nat.beq (Nat.lor (Nat.lor pmCut0 (d2 post)) zs00) m63)
def F5 (cell m60 m63 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b4 (Nat.lor x y) fun zc =>
 b4 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (F4 m60 m63 next a b pmCut0 pre mid post isOr tt x y zc pz0)
    (f9 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def m9 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (F5 cell m60 m63 guard pz next ws a b pmCut0 pre mid post isOr tt)
   (h6 ls a.tt b.tt tt)
def q1 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut0 =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut0 b.s00)) true
     (m9 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post true))
    true
    (m9 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post false))
  rem mid pmCut0
def r5 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s00)) true
    (q1 cell m60 m63 guard ls pz next ws a pre rest [] preCut0))
  rem pre preCut0
def M6 (m60:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b4 (Nat.xor zlo zhi) fun zs1 =>
 b4 (Nat.land zlo zs1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
    b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
    b4 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
     m5 mid post fun m=>m5 pre m fun r =>
      next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩::r))
   (Nat.beq (Nat.lor (Nat.lor pmCut (c1 post)) zs0) m60)
def M7 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b4 (Nat.lor x y) fun zc =>
 b4 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (M6 m60 next a b pmCut pre mid post isOr tt x y zc pz0)
    (f9 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def u0 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (M7 cell m60 guard pz next ws a b pmCut pre mid post isOr tt)
   (h6 ls a.tt b.tt tt)
def A5 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (u0 cell m60 guard ls pz next ws a b pmCut pre mid post true))
    true
    (u0 cell m60 guard ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def A6 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (A5 cell m60 guard ls pz next ws a pre rest [] preCut))
  rem pre preCut
def P6 (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b4 (Nat.xor zlo zhi) fun zs1 =>
 b4 (Nat.lor (Nat.lor pmCut (H0 post)) zs1) fun baseZ =>
  let mk:=fun (k:E->List E->Bool) =>
   b4 (Nat.land zlo zs1) fun zs0 =>
   b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
   b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
   b4 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    m5 mid post fun m=>m5 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩ r
  e5
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>u7 m60 false (Nat.beq sz maxNext) next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble (Nat.sub sz 1) maxNext))
  (e5
   (Bool.rec (motive:=fun _=>Bool) false
    (b4 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>u7 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ a.s1) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble sz maxNext))
  (e5
   (Bool.rec (motive:=fun _=>Bool) false
    (b4 (Nat.sub pz0 b.c) fun pzb =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>u7 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pzb (nw::b::r))
       (Nat.beq (Nat.lor baseZ b.s1) m60))
      (Nat.beq (Nat.land pzb guard) guard))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (b4 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>u7 m60 (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next tt pzab (nw::a::b::r))
      (Nat.beq (Nat.land pzab guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))))
def P7 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b4 (Nat.lor x y) fun zc =>
 b4 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (P6 m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (f9 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def v0 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (P7 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (h6 ls a.tt b.tt tt)
def B8 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (v0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (v0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def G2 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
    (B8 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def O7 (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 b4 (Nat.xor zlo zhi) fun zs1 =>
 b4 (Nat.land zlo zs1) fun zs0 =>
 b4 (Nat.lor (Nat.lor pmCut (c1 post)) zs0) fun baseZ =>
  let mk:=fun (k:E->List E->Bool) =>
   b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
   b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
   b4 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    m5 mid post fun m=>m5 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩ r
  e5
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble (Nat.sub sz 1) maxNext))
  (e5
   (Bool.rec (motive:=fun _=>Bool) false
    (b4 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>next tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ a.s0) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble sz maxNext))
  (e5
   (Bool.rec (motive:=fun _=>Bool) false
    (b4 (Nat.sub pz0 b.c) fun pzb =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>next tt pzb (nw::b::r))
       (Nat.beq (Nat.lor baseZ b.s0) m60))
      (Nat.beq (Nat.land pzb guard) guard))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (b4 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>next tt pzab (nw::a::b::r))
      (Nat.beq (Nat.land pzab guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))))
def O8 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 b4 (Nat.lor x y) fun zc =>
 b4 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (O7 m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (f9 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def u5 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (O8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (h6 ls a.tt b.tt tt)
def B2 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (u5 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (u5 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def F6 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (B2 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def f7 (pre mid post:List E):List E:=pre.reverse++(mid.reverse++post)
def l3 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List e3 :=
 if chkT then (if Nat.beq (a4 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if n8 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem Gc (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (c:List E) :
  u7 m60 chkT chkS next ls pz c=(l3 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold u7 l3;simp only [d3]
 cases chkT <;> cases chkS <;> cases Nat.beq (a4 false c) m60 <;> cases n8 m60 c <;> simp
def f6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r post:List E) (isOr:Bool):List e3 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !h6 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !f9 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let zlo0:=if isOr then Nat.lor a.lo0 b.lo0 else Nat.land a.lo0 b.lo0
 let zhi0:=if isOr then Nat.lor a.hi0 b.hi0 else Nat.land a.hi0 b.hi0
 let zs00:=Nat.land zlo0 (Nat.xor zlo0 zhi0)
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (a4 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then l3 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then l3 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then l3 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then l3 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def g5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  List E->List E->ℕ->List e3
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=c5 d b
  let r:=f7 pre mid post
  f6 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  f6 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  g5 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def f8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List e3
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=c5 d a
  g5 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  f8 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma B1 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem O9 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  v0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (f6 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (f7 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold v0 P7 P6 f6 f7
 simp only [h8,d3,u9,g6,Gc,Hm,Bool.true_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases h6 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases f9 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          B1,hd,Bool.and_assoc]
 . cases h6 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases f9 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          B1,hd,Bool.and_assoc]
theorem Fv (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut,
   B8 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (g5 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (B8 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (v0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
   true
   (v0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  rw [d3,d3,ih,O9,O9]
  simp only [g5,c5,d3,List.any_append]
  cases (f6 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (f7 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (f6 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (f7 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem O2 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   G2 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (f8 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (G2 cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s1)) true
   (B8 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  rw [d3,ih,Fv]
  simp only [f8,c5,d3,List.any_append]
  cases (g5 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem O1 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  u5 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (f6 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (f7 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold u5 O8 O7 f6 f7
 simp only [h8,d3,u9,g6,l3,k7,Bool.false_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases h6 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases f9 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          B1,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
 . cases h6 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases f9 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          B1,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem Fl (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut,
   B2 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (g5 cell m60 guard false maxNext sz ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (B2 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (u5 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
   true
   (u5 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  rw [d3,d3,ih,O1,O1]
  simp only [g5,c5,d3,List.any_append]
  cases (f6 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (f7 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (f6 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (f7 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem N5 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   F6 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (f8 cell m60 guard false maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (F6 cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (B2 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  rw [d3,ih,Fl]
  simp only [f8,c5,d3,List.any_append]
  cases (g5 cell m60 guard false maxNext sz ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem N4 (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut0:ℕ) (pre mid post:List E) (isOr:Bool) :
  m9 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post isOr=true ->
   (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0
    (Nat.lor (c1 pre) (c1 mid)) (f7 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws)=true:=by
 unfold m9 F5 F4 f6 f7
 simp only [h8,d3,u9,k7,l3,Bool.false_and]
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
theorem Ez (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut0,
   q1 cell m60 m63 guard ls pz next ws a pre rem mid pmCut0=true ->
    (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid
     (Nat.lor (c1 pre) (c1 mid))).any (fun s=>next s.ls s.pz s.ws)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ h;simp [q1] at h
 | cons b post ih =>
  intro mid pmCut0 h
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (q1 cell m60 m63 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut0 b.s00)) true
    (m9 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post true))
   true
   (m9 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post false)=true at h
  rw [d3,d3] at h
  simp only [g5,c5,d3,List.any_append,Bool.or_eq_true]
  split_ifs at h with hf ht
  . left;left;exact N4 cell m60 m63 guard maxNext ls pz next ws a b pmCut0 pre mid post false hf
  . left;right;exact N4 cell m60 m63 guard maxNext ls pz next ws a b pmCut0 pre mid post true ht
  . right
    have hcut:Nat.lor (Nat.lor (c1 pre) (c1 mid)) b.s0=Nat.lor (c1 pre) (c1 (b::mid)):=by
     change ((c1 pre|||c1 mid)|||b.s0)=(c1 pre|||(b.s0|||c1 mid))
     rw [Nat.or_assoc,Nat.or_comm (c1 mid) b.s0]
    rw [hcut]
    exact ih (b::mid) (Nat.lor pmCut0 b.s00) h
theorem M8 (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut0,
   r5 cell m60 m63 guard ls pz next ws rem pre preCut0=true ->
    (f8 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre (c1 pre)).any
     (fun s=>next s.ls s.pz s.ws)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ h;simp [r5] at h
 | cons a rest ih =>
  intro pre preCut0 h
  change Bool.rec (motive:=fun _=>Bool)
   (r5 cell m60 m63 guard ls pz next ws rest (a::pre) (Nat.lor preCut0 a.s00)) true
   (q1 cell m60 m63 guard ls pz next ws a pre rest [] preCut0)=true at h
  rw [d3] at h
  simp only [f8,c5,d3,List.any_append,Bool.or_eq_true]
  split_ifs at h with hi
  . left
    have h0:Nat.lor (c1 pre) (c1 [])=c1 pre:=by
     change c1 pre|||0=c1 pre;simp
    rw [← h0]
    exact Ez cell m60 m63 guard maxNext ls pz next ws a pre rest [] preCut0 hi
  . right
    have hcut:Nat.lor (c1 pre) a.s0=c1 (a::pre):=by
     change c1 pre|||a.s0=a.s0|||c1 pre;rw [Nat.or_comm]
    rw [hcut]
    exact ih (a::pre) (Nat.lor preCut0 a.s00) h
theorem L9 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pre mid post:List E) (isOr:Bool)
  (ha:g8 a) (hb:g8 b) (hpre:∀ w ∈ pre,g8 w) (hmid:∀ w ∈ mid,g8 w)
  (hpost:∀ w ∈ post,g8 w) :
  (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0
   (Nat.lor (c1 pre) (c1 mid)) (f7 pre mid post) post isOr).any
   (fun s=>next s.ls s.pz s.ws)=true ->
  m9 cell m60 (Nat.land m60 b5) guard ls pz next ws a b
   (Nat.lor (d2 pre) (d2 mid)) pre mid post isOr=true:=by
 unfold m9 F5 F4 f6 f7
 simp only [h8,d3,u9,k7,l3,Bool.false_and]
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
 have hpm0:Nat.lor (d2 pre) (d2 mid)=(Nat.lor (a4 false pre) (a4 false mid))&&&b5:=by
  change d2 pre|||d2 mid=(a4 false pre|||a4 false mid)&&&b5
  rw [F7 hpre,F7 hmid,k7,k7,l4]
 have hpost0:d2 post=a4 false post&&&b5:=by
  rw [F7 hpost,k7]
 intro h
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,hble0,hble1,hble2,
  Bool.true_and,Bool.false_and,List.append_nil] at h ⊢
 . split_ifs at h with hp hg hf hm60
   . simp at h
   . simp at h
   . simp at h
   . have hm60':=Nat.beq_eq.mp hm60
     have hzs00:Nat.land (Nat.land a.lo0 b.lo0) (Nat.xor (Nat.land a.lo0 b.lo0) (Nat.land a.hi0 b.hi0)) =
       (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))&&&b5:=by
      change (a.lo0&&&b.lo0)&&&((a.lo0&&&b.lo0)^^^(a.hi0&&&b.hi0)) =
       ((a.lo&&&b.lo)&&&((a.lo&&&b.lo)^^^(a.hi&&&b.hi)))&&&b5
      rw [ha.1,hb.1,ha.2.1,hb.2.1,m2,m2,o4,m2]
     have hm63:Nat.beq (Nat.lor (Nat.lor (Nat.lor (d2 pre) (d2 mid)) (d2 post))
       (Nat.land (Nat.land a.lo0 b.lo0) (Nat.xor (Nat.land a.lo0 b.lo0) (Nat.land a.hi0 b.hi0))))
       (Nat.land m60 b5)=true:=by
      rw [Nat.beq_eq,hpm0,hpost0,hzs00]
      change (((a4 false pre|||a4 false mid)&&&b5)|||(a4 false post&&&b5)) |||
       (((a.lo&&&b.lo)&&&((a.lo&&&b.lo)^^^(a.hi&&&b.hi)))&&&b5)=m60&&&b5
      rw [l4,l4];exact congrArg (·&&&b5) hm60'
     have hp':h6 ls a.tt b.tt (Nat.land a.tt b.tt)=true:=by simpa using hp
     have hg':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard=true:=by simpa using hg
     have hf':f9 cell (Nat.land a.tt b.tt) ws=true:=by simpa using hf
     simp only [hp',hg',hf',hm63,hm60,↓reduceIte];simpa using h
   . simp at h
 . split_ifs at h with hp hg hf hm60
   . simp at h
   . simp at h
   . simp at h
   . have hm60':=Nat.beq_eq.mp hm60
     have hzs00:Nat.land (Nat.lor a.lo0 b.lo0) (Nat.xor (Nat.lor a.lo0 b.lo0) (Nat.lor a.hi0 b.hi0)) =
       (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))&&&b5:=by
      change (a.lo0|||b.lo0)&&&((a.lo0|||b.lo0)^^^(a.hi0|||b.hi0)) =
       ((a.lo|||b.lo)&&&((a.lo|||b.lo)^^^(a.hi|||b.hi)))&&&b5
      rw [ha.1,hb.1,ha.2.1,hb.2.1,l4,l4,o4,m2]
     have hm63:Nat.beq (Nat.lor (Nat.lor (Nat.lor (d2 pre) (d2 mid)) (d2 post))
       (Nat.land (Nat.lor a.lo0 b.lo0) (Nat.xor (Nat.lor a.lo0 b.lo0) (Nat.lor a.hi0 b.hi0))))
       (Nat.land m60 b5)=true:=by
      rw [Nat.beq_eq,hpm0,hpost0,hzs00]
      change (((a4 false pre|||a4 false mid)&&&b5)|||(a4 false post&&&b5)) |||
       (((a.lo|||b.lo)&&&((a.lo|||b.lo)^^^(a.hi|||b.hi)))&&&b5)=m60&&&b5
      rw [l4,l4];exact congrArg (·&&&b5) hm60'
     have hp':h6 ls a.tt b.tt (Nat.lor a.tt b.tt)=true:=by simpa using hp
     have hg':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard=true:=by simpa using hg
     have hf':f9 cell (Nat.lor a.tt b.tt) ws=true:=by simpa using hf
     simp only [hp',hg',hf',hm63,hm60,↓reduceIte];simpa using h
   . simp at h
theorem Dx (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) (ha:g8 a) (hpre:∀ w ∈ pre,g8 w) :
  ∀ rem mid,(∀ w ∈ rem,g8 w)->(∀ w ∈ mid,g8 w) ->
   (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid
    (Nat.lor (c1 pre) (c1 mid))).any (fun s=>next s.ls s.pz s.ws)=true ->
   q1 cell m60 (Nat.land m60 b5) guard ls pz next ws a pre rem mid
    (Nat.lor (d2 pre) (d2 mid))=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ _ h;simp [g5] at h
 | cons b post ih =>
  intro mid hrem hmid h
  have hb:g8 b:=hrem b (by simp)
  have hpost:∀ w ∈ post,g8 w:=fun w hw=>hrem w (by simp [hw])
  simp only [g5,c5,d3,List.any_append,Bool.or_eq_true] at h
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (q1 cell m60 (Nat.land m60 b5) guard ls pz next ws a pre post (b::mid)
     (Nat.lor (Nat.lor (d2 pre) (d2 mid)) b.s00)) true
    (m9 cell m60 (Nat.land m60 b5) guard ls pz next ws a b (Nat.lor (d2 pre) (d2 mid)) pre mid post true))
   true
   (m9 cell m60 (Nat.land m60 b5) guard ls pz next ws a b (Nat.lor (d2 pre) (d2 mid)) pre mid post false)=true
  rw [d3,d3]
  rcases h with (hf | ht) | hr
  . rw [L9 cell m60 guard maxNext ls pz next ws a b pre mid post false ha hb hpre hmid hpost hf];simp
  . rw [L9 cell m60 guard maxNext ls pz next ws a b pre mid post true ha hb hpre hmid hpost ht];simp
  . have hcut:Nat.lor (Nat.lor (c1 pre) (c1 mid)) b.s0=Nat.lor (c1 pre) (c1 (b::mid)):=by
     change ((c1 pre|||c1 mid)|||b.s0)=(c1 pre|||(b.s0|||c1 mid))
     rw [Nat.or_assoc,Nat.or_comm (c1 mid) b.s0]
    have hcut0:Nat.lor (Nat.lor (d2 pre) (d2 mid)) b.s00=Nat.lor (d2 pre) (d2 (b::mid)):=by
     change ((d2 pre|||d2 mid)|||b.s00)=(d2 pre|||(b.s00|||d2 mid))
     rw [Nat.or_assoc,Nat.or_comm (d2 mid) b.s00]
    rw [hcut] at hr;rw [hcut0]
    have hih:=ih (b::mid) hpost (fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw' <;> [exact hb;exact hmid w hw']) hr
    rw [hih];split_ifs <;> rfl
theorem K6 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre,(∀ w ∈ rem,g8 w)->(∀ w ∈ pre,g8 w) ->
   (f8 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre (c1 pre)).any
    (fun s=>next s.ls s.pz s.ws)=true ->
   r5 cell m60 (Nat.land m60 b5) guard ls pz next ws rem pre (d2 pre)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ _ h;simp [f8] at h
 | cons a rest ih =>
  intro pre hrem hpre h
  have ha:g8 a:=hrem a (by simp)
  have hrest:∀ w ∈ rest,g8 w:=fun w hw=>hrem w (by simp [hw])
  simp only [f8,c5,d3,List.any_append,Bool.or_eq_true] at h
  change Bool.rec (motive:=fun _=>Bool)
   (r5 cell m60 (Nat.land m60 b5) guard ls pz next ws rest (a::pre) (Nat.lor (d2 pre) a.s00)) true
   (q1 cell m60 (Nat.land m60 b5) guard ls pz next ws a pre rest [] (d2 pre))=true
  rw [d3]
  rcases h with hi | hr
  . have h0:Nat.lor (c1 pre) (c1 [])=c1 pre:=by change c1 pre|||0=c1 pre;simp
    have h00:Nat.lor (d2 pre) (d2 [])=d2 pre:=by change d2 pre|||0=d2 pre;simp
    rw [← h0] at hi;rw [← h00]
    rw [Dx cell m60 guard maxNext ls pz next ws a pre ha hpre rest [] hrest (fun _ h=>nomatch h) hi];simp
  . have hcut:Nat.lor (c1 pre) a.s0=c1 (a::pre):=by
     change c1 pre|||a.s0=a.s0|||c1 pre;rw [Nat.or_comm]
    have hcut0:Nat.lor (d2 pre) a.s00=d2 (a::pre):=by
     change d2 pre|||a.s00=a.s00|||d2 pre;rw [Nat.or_comm]
    rw [hcut] at hr;rw [hcut0]
    have hih:=ih (a::pre) hrest (fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw' <;> [exact ha;exact hpre w hw']) hr
    rw [hih];split_ifs <;> rfl
theorem L7 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  u0 cell m60 guard ls pz next ws a b pmCut pre mid post isOr =
   (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (f7 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold u0 M7 M6 f6 f7
 simp only [h8,d3,u9,k7,l3,Bool.false_and]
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
       cases f9 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (a4 false post)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) m60 <;> simp
 . cases h6 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases f9 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (a4 false post)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) m60 <;> simp
theorem Dw (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut,
   A5 cell m60 guard ls pz next ws a pre rem mid pmCut =
    (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (A5 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (u0 cell m60 guard ls pz next ws a b pmCut pre mid post true))
   true
   (u0 cell m60 guard ls pz next ws a b pmCut pre mid post false)=_
  rw [d3,d3,ih,L7 cell m60 guard maxNext,L7 cell m60 guard maxNext]
  simp only [g5,c5,List.any_append]
  cases (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (f7 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (f7 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem A0 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   A6 cell m60 guard ls pz next ws rem pre preCut =
    (f8 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (A6 cell m60 guard ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (A5 cell m60 guard ls pz next ws a pre rest [] preCut)=_
  rw [d3,ih,Dw cell m60 guard maxNext]
  simp only [f8,c5,List.any_append]
  cases (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Fy (d:Bool):∀ ws:List E,
  v3 d ws=match ws with | []=>[] | _::tl=>a4 d tl::v3 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold v3
   simp only [ih];rfl
def Q1 (m60 m63 guard:ℕ) (maxNext sz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt pz0:ℕ):Bool :=
 (b4 (Nat.xor m60 a.lo) fun zlo =>
  b4 (Nat.xor m60 a.hi) fun zhi =>
  b4 (Nat.land a.hi a.s1) fun zs0 =>
  b4 (Nat.lor (Nat.lor preCut0 (c1 post)) zs0) fun baseZ0 =>
  let mk:=fun (k:E->List E->Bool) =>
   b4 (Nat.xor m63 a.lo0) fun zlo0 =>
   b4 (Nat.xor m63 a.hi0) fun zhi0 =>
   b4 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    m5 pre post fun r=>k ⟨tt,zlo,zhi,zs0,a.s1,zlo0,zhi0,zs00,a.b,a.a,a.c⟩ r
  e5
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>next0 tt pz0 (nw::r))
     (Nat.beq baseZ0 m60))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (b4 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>next0 tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ0 a.s0) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble (Nat.succ sz) maxNext)))
def Q2 (cell m60 m63 guard:ℕ) (maxNext sz pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt:ℕ):Bool :=
 b4 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Q1 m60 m63 guard maxNext sz next0 a preCut0 pre post tt pz0)
    (f9 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def C2 (cell m60 m63 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E):Bool :=
 b4 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Q2 cell m60 m63 guard maxNext sz pz next0 ws a preCut0 pre post tt)
   (t0 ls a.tt tt)
def H2 (cell m60 m63 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (C2 cell m60 m63 guard maxNext sz ls pz next0 ws a preCut0 pre post))
  rem pre preCut0
def r7 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (preCut0:ℕ) (r post:List E):List e3 :=
 let tt:=Nat.xor cell a.tt
 if !t0 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !f9 cell tt ws then [] else
 let m63:=Nat.land m60 b5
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
def n0 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List e3
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  r7 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  n0 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
theorem Hz (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (preCut0:ℕ) (pre post:List E) :
  C2 cell m60 (Nat.land m60 b5) guard maxNext sz ls pz next0 ws a preCut0 pre post =
   (r7 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any
    (fun s=>next0 s.ls s.pz s.ws):=by
 unfold C2 Q2 Q1 r7
 simp only [h8,d3,u9,g6,k7]
 cases t0 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
     cases f9 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append]
       congr 1
       . cases Nat.ble sz maxNext <;>
         cases Nat.beq (Nat.lor (Nat.lor preCut0 (a4 false post)) (Nat.land a.hi a.s1)) m60 <;> simp
       . cases Nat.ble (Nat.succ sz) maxNext <;>
         cases Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) guard) guard <;>
         cases Nat.beq (Nat.lor (Nat.lor (Nat.lor preCut0 (a4 false post)) (Nat.land a.hi a.s1)) a.s0) m60 <;> simp
theorem P5 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut0,
   H2 cell m60 (Nat.land m60 b5) guard maxNext sz ls pz next0 ws rem pre preCut0 =
    (n0 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool)
   (H2 cell m60 (Nat.land m60 b5) guard maxNext sz ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (C2 cell m60 (Nat.land m60 b5) guard maxNext sz ls pz next0 ws a preCut0 pre post)=_
  rw [d3,ih,Hz]
  simp only [n0,List.any_append]
  cases (r7 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
def B5 (cell target m60 m63:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ)
  (next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 b4 (o6 ws) fun sz =>
  b4 (Nat.succ nk) fun maxNext =>
   e5 (k9 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (F6 cell m60 guard maxNext sz ls pz next0 ws ws [] 0)
      (Bool.rec (motive:=fun _=>Bool)
       (r5 cell m60 m63 guard ls pz next0 ws ws [] 0)
       (A6 cell m60 guard ls pz next0 ws ws [] 0)
       isSmall)
      (Nat.beq sz (Nat.succ maxNext)))
     (Nat.beq (c1 ws) m60))
def B7 (cell target m60 m63:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ)
  (next0 next1:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 b4 (o6 ws) fun sz =>
  b4 (Nat.succ nk) fun maxNext =>
   e5 (k9 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (e5 (G2 cell m60 guard maxNext sz ls pz next1 ws ws [] 0)
        (H2 cell m60 m63 guard maxNext sz ls pz next0 ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool)
       (r5 cell m60 m63 guard ls pz next0 ws ws [] 0)
       (A6 cell m60 guard ls pz next0 ws ws [] 0)
       isSmall)
      (Nat.beq (c1 ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def h7 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool) :=
 q8 (Nat.land m60 b5) fun m63 =>
  Dg (Nat.ble m60 r6) fun isSmall =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
    (fun _ _ ws=>k9 target ws,fun _ _ ws=>k9 target ws)
    (fun k ih =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
      (fun _ _ ws=>l6 false target ngoal ws,fun _ _ ws=>l6 true target ngoal ws)
      (fun k1 _ =>
       Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
        (fun _ _ ws=>o3 false cell target ngoal ws,fun _ _ ws=>o3 true cell target ngoal ws)
        (fun k2 _ =>
         Prod.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
          (fun ih0 ih1 =>
           (B5 cell target m60 m63 isSmall guard (Nat.succ (Nat.succ k2)) ih0,
            B7 cell target m60 m63 isSmall guard (Nat.succ (Nat.succ k2)) ih0 ih1))
          ih)
        k1)
      k)
def f1 (cell target ngoal m60 guard:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List E):Bool :=
 if nb then (h7 cell target ngoal m60 guard k).2 ls pz ws
 else (h7 cell target ngoal m60 guard k).1 ls pz ws
theorem A7 (cell target ngoal m60 guard k:ℕ) :
  h7 cell target ngoal m60 guard (k+3) =
   (B5 cell target m60 (Nat.land m60 b5) (Nat.ble m60 r6) guard (k+2)
    (h7 cell target ngoal m60 guard (k+2)).1,
    B7 cell target m60 (Nat.land m60 b5) (Nat.ble m60 r6) guard (k+2)
    (h7 cell target ngoal m60 guard (k+2)).1
    (h7 cell target ngoal m60 guard (k+2)).2):=by
 unfold h7;rw [q3,v4]
def g7 (cell m60 guard nk:ℕ) (p:Bool×e3):List (Bool×e3) :=
 let sz:=o6 p.2.ws
 let maxNext:=Nat.succ nk
 if !p.1||Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (a4 false p.2.ws) m60 then
   (f8 cell m60 guard false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (f8 cell m60 guard true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (n0 cell m60 guard maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
theorem Gx (cell target ngoal m60 guard k2:ℕ) (p:Bool×e3) :
  f1 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (k9 target p.2.ws||(g7 cell m60 guard (Nat.succ (Nat.succ k2)) p).any
    (fun q=>f1 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases hnb:p.1
 . unfold f1 g7
   simp only [hnb,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,A7]
   unfold B5
   simp only [h8,g6,d3,k7,N5,Bool.or_eq_true]
   intro h
   rcases h with hg | hrest
   . exact Or.inl hg
   . right
     cases hc:Nat.beq (a4 false p.2.ws) m60
     . simp [hc] at hrest
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at hrest ⊢
       cases hsz:Nat.beq (o6 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
       . simp only [hsz,↓reduceIte,Bool.false_eq_true] at hrest;exact hrest
       . simp only [hsz,↓reduceIte] at hrest
         rw [Nat.beq_eq.mp hsz]
         cases hm:Nat.ble m60 r6
         . simp only [hm,↓reduceIte,Bool.false_eq_true] at hrest
           exact M8 cell m60 (Nat.land m60 b5) guard (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz
            (h7 cell target ngoal m60 guard (Nat.succ (Nat.succ k2))).1 p.2.ws p.2.ws [] 0 hrest
         . simp only [hm,↓reduceIte] at hrest
           rw [A0 cell m60 guard (Nat.succ (Nat.succ (Nat.succ k2)))] at hrest
           exact hrest
 . unfold f1 g7
   simp only [hnb,↓reduceIte,Bool.not_true,Bool.false_or,A7]
   unfold B7
   simp only [h8,g6,d3,k7,O2,P5,Bool.or_eq_true]
   intro h
   rcases h with hg | hrest
   . exact Or.inl hg
   . right
     cases hsz:Nat.beq (o6 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . simp only [hsz,↓reduceIte,Bool.false_eq_true,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true] at hrest ⊢
       exact hrest
     . simp only [hsz,↓reduceIte] at hrest ⊢
       cases hc:Nat.beq (a4 false p.2.ws) m60
       . simp [hc] at hrest
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at hrest ⊢
         rw [Nat.beq_eq.mp hsz]
         cases hm:Nat.ble m60 r6
         . simp only [hm,↓reduceIte,Bool.false_eq_true] at hrest
           exact M8 cell m60 (Nat.land m60 b5) guard (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz
            (h7 cell target ngoal m60 guard (Nat.succ (Nat.succ k2))).1 p.2.ws p.2.ws [] 0 hrest
         . simp only [hm,↓reduceIte] at hrest
           rw [A0 cell m60 guard (Nat.succ (Nat.succ (Nat.succ k2)))] at hrest
           exact hrest
theorem Fk (cell target ngoal m60 guard k:ℕ) (nb:Bool) (st0:e3)
  (hlow:∀ w ∈ st0.ws,g8 w) :
  (k9 target st0.ws||(g7 cell m60 guard (k+2) (nb,st0)).any
   (fun q=>f1 cell target ngoal m60 guard (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   f1 cell target ngoal m60 guard (k+3) nb st0.ls st0.pz st0.ws=true:=by
 cases nb
 . unfold f1 g7
   simp only [Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,A7]
   unfold B5
   simp only [h8,g6,d3,k7,N5,Bool.or_eq_true]
   intro h
   rcases h with hg | hrest
   . exact Or.inl hg
   . right
     cases hc:Nat.beq (a4 false st0.ws) m60
     . simp [hc] at hrest
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at hrest ⊢
       cases hsz:Nat.beq (o6 st0.ws) (Nat.succ (Nat.succ (k+2)))
       . simp only [hsz,↓reduceIte,Bool.false_eq_true];exact hrest
       . simp only [hsz,↓reduceIte]
         rw [Nat.beq_eq.mp hsz] at hrest
         cases Nat.ble m60 r6
         . exact K6 cell m60 guard (Nat.succ (k+2)) st0.ls st0.pz
            (h7 cell target ngoal m60 guard (k+2)).1 st0.ws st0.ws [] hlow (fun _ h=>nomatch h) hrest
         . rw [A0 cell m60 guard (Nat.succ (k+2))];exact hrest
 . unfold f1 g7
   simp only [↓reduceIte,Bool.not_true,Bool.false_or,A7]
   unfold B7
   simp only [h8,g6,d3,k7,O2,P5,Bool.or_eq_true]
   intro h
   rcases h with hg | hrest
   . exact Or.inl hg
   . right
     cases hsz:Nat.beq (o6 st0.ws) (Nat.succ (Nat.succ (k+2)))
     . simp only [hsz,↓reduceIte,Bool.false_eq_true,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true] at hrest ⊢
       exact hrest
     . simp only [hsz,↓reduceIte] at hrest ⊢
       cases hc:Nat.beq (a4 false st0.ws) m60
       . simp [hc] at hrest
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at hrest ⊢
         rw [Nat.beq_eq.mp hsz] at hrest
         cases Nat.ble m60 r6
         . exact K6 cell m60 guard (Nat.succ (k+2)) st0.ls st0.pz
            (h7 cell target ngoal m60 guard (k+2)).1 st0.ws st0.ws [] hlow (fun _ h=>nomatch h) hrest
         . rw [A0 cell m60 guard (Nat.succ (k+2))];exact hrest
theorem t8 (cell target ngoal m60 guard k2:ℕ) (ps:List (Bool×e3))
  (hgoal:ps.all (fun p=>!k9 target p.2.ws)=true)
  (hkids:(ps.flatMap (g7 cell m60 guard (Nat.succ (Nat.succ k2)))).all
   (fun q=>!f1 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!f1 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at hgoal hkids ⊢
 intro p hp
 have hg:k9 target p.2.ws=false:=by simpa using hgoal p hp
 rw [Bool.not_eq_true']
 cases h:f1 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso
   have himp:=Gx cell target ngoal m60 guard k2 p h
   rw [hg,Bool.false_or,List.any_eq_true] at himp
   obtain ⟨q,hq,hnq⟩:=himp
   have hm:q ∈ ps.flatMap (g7 cell m60 guard (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩
   have:=hkids q hm
   simp [hnq] at this
theorem E2 (cell target ngoal m60 guard k2:ℕ) (rs:List e3)
  (hgoal:rs.all (fun s=>!k9 target s.ws)=true)
  (hkids:(rs.flatMap (fun s=>g7 cell m60 guard (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!f1 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!f1 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=t8 cell target ngoal m60 guard k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using hgoal)
  (by simpa [List.flatMap_map,Function.comp] using hkids)
 simpa [List.all_map,Function.comp] using h1
def c9 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def n1 (m60 guard binit k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (c9 l)) guard) guard &&
 Nat.beq (a4 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then n8 m60 l else true)
end FastEval
section Soundness
def x6 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a9 x l ≤ 1/\(a9 x l=1->P l)
structure b6 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=k5 pairs w.tt
 hhi:w.hi=k4 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 hlo0:w.lo0=w.lo&&&b5
 hhi0:w.hi0=w.hi&&&b5
 hs00:w.s00=w.s0&&&b5
 ha:x6 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:x6 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma Ha {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
 (hw:b6 M pairs lanes w):g8 w:=⟨hw.hlo0,hw.hhi0,hw.hs00⟩
lemma n3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b6 M pairs lanes w) :
  x6 w.c lanes.length (fun l=>c8 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r4 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,x2]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=G3 ha1 hb1
 refine ⟨h1,fun he=>(k6 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma p5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b6 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,j5,j4]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma A8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b6 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,j5,j4]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma w7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b6 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,j5,j4]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Ib {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b6 M pairs lanes a) (hb:b6 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  b6 M pairs lanes ⟨tt,lo,hi,s0,s1,a.lo0&&&b.lo0,a.hi0&&&b.hi0,(a.lo0&&&b.lo0)&&&((a.lo0&&&b.lo0)^^^(a.hi0&&&b.hi0)),xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_,rfl⟩
 . rw [j3,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Hw]
 . rw [ha.hhi,hb.hhi,Hu]
 . dsimp only;rw [ha.hlo0,hb.hlo0,m2]
 . dsimp only;rw [ha.hhi0,hb.hhi0,m2]
 . dsimp only;rw [ha.hlo0,hb.hlo0,ha.hhi0,hb.hhi0,m2,m2,o4,m2]
 . refine ⟨r4 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [x2]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=G3 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [j3]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨w4 ha.hb.1,fun l hl=>?_⟩
   rw [p7]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=F8 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [j3,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Iq {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b6 M pairs lanes a) (hb:b6 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  b6 M pairs lanes ⟨tt,lo,hi,s0,s1,a.lo0|||b.lo0,a.hi0|||b.hi0,(a.lo0|||b.lo0)&&&((a.lo0|||b.lo0)^^^(a.hi0|||b.hi0)),xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_,rfl⟩
 . rw [j9,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Io]
 . rw [ha.hhi,hb.hhi,Id]
 . dsimp only;rw [ha.hlo0,hb.hlo0,l4]
 . dsimp only;rw [ha.hhi0,hb.hhi0,l4]
 . dsimp only;rw [ha.hlo0,hb.hlo0,ha.hhi0,hb.hhi0,l4,l4,o4,m2]
 . refine ⟨w4 ha.ha.1,fun l hl=>?_⟩
   rw [p7]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=F8 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [j9,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r4 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [x2]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=G3 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [j9]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,p8 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,p8 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Ic {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:b6 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let m63:=m60&&&b5
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  let lo0:=m63^^^a.lo0
  let hi0:=m63^^^a.hi0
  b6 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,lo0,hi0,lo0&&&(lo0^^^hi0),a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Hx (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Hv (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,j5,j4]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . dsimp only;rw [ha.hlo0,o4]
 . dsimp only;rw [ha.hhi0,o4]
 . dsimp only;rw [ha.hlo0,ha.hhi0,o4,o4,o4,m2]
   rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,j5,j4]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> cases b5.testBit r <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [x1 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [x1 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Ed {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b6 M pairs lanes a) (hb:b6 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a9 (a.c&&&b.c) l ≤ a9 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,p7,x2]
 . exact Er h1 h2 h3 h4
 . exact Fa h1 h2 h3 h4
lemma Hr (M p q a b z:ℕ) (hz:z ∈ b9 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Ia (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d1 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d1,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma u6 (M p q a b z:ℕ) (hz:z ∈ b9 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Hf (M p q a b z:ℕ) (hz:z ∈ b9 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma t9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b6 M pairs lanes w)
  (h:e4 (b9 M) (d1 M) target nu zs (ws.map E.tt).toFinset) :
  a4 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [n4,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Ds (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Hr M pairs[r].1 pairs[r].2) (Ia M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [w7 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c5 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [w7 (hwf w hw)] at hwr;simp [hr] at hwr
lemma E5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b6 M pairs lanes w)
  (h:e4 (b9 M) (d1 M) target 0 zs (ws.map E.tt).toFinset) :
  a4 false ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [n4,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Du (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (u6 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [p5 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c5 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [p5 (hwf w hw)] at hwr;simp [hr] at hwr
lemma w6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b6 M pairs lanes w)
  (h:e4 (b9 M) (d1 M) target nu zs (ws.map E.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k+1) :
  a4 false ws=2^pairs.length - 1:=by
 have hcard_le:=i9 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [n4,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=E4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (u6 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [p5 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c5 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [p5 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Dn {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),e4 (b9 M) (d1 M) target nu zs s->s.card=zs.length ->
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
    have htcard:=i9 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w,hw,hd⟩:=E4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (u6 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases u6 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases u6 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Hf M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
        . have hRrest:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
          have hSrest:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
          exact ⟨R',S',hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),hdisj,hcov⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=i9 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
    obtain ⟨w,hw,hd⟩:=E4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (u6 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma B6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List E) (hwf:∀ w ∈ rest,b6 M pairs lanes w)
  (R S:Finset ℕ) (r0 sA:ℕ)
  (hR:R ⊆ (rest.map E.tt).toFinset) (hS:S ⊆ (rest.map E.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor r0 sA) (a4 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,e2,e2]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,n4,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [w7 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [w7 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(c5 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(c5 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [w7 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Dy {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List E),(ws.map E.tt).Nodup->(∀ w ∈ ws,b6 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (r0 sA:ℕ),
   R ⊆ (ws.map E.tt).toFinset->S ⊆ (ws.map E.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) ->
   u3 (2^pairs.length - 1) ws r0 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S r0 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,e2];apply Nat.eq_of_testBit_eq;intro r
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
  have hwf_r:∀ x ∈ rest,b6 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (q8 (Nat.land w.hi w.s1) (fun wA=>q8 (a4 true rest) (fun suf =>
   fun r0 sA=>Bool.rec (b4 (Nat.lor r0 w.s0) (fun r1=>b4 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (e5
     (Bool.rec false (u3 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (u3 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (u3 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (u3 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 r0))))
    true (Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1))))) r0 sA=true
  simp only [q3,h8,d3]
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
     rw [e2,Nat.testBit_lor,p5 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length ≤ r->r0.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [e2,Nat.testBit_lor,e6,A8 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor r0 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [e2,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [e2,Nat.testBit_lor,p5 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),r0.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [e2,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [e2,Nat.testBit_lor,e6,A8 hwf_w];simp [hr,hu1,hu2]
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
       . right;left;rw [e2,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,e2,Nat.testBit_lor,p5 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [e2,Nat.testBit_lor,e6,A8 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=B6 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
         . left;rw [e2,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [e2,Nat.testBit_lor,p5 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,e2,Nat.testBit_lor,e6,A8 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=B6 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,g6,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=B6 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=B6 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma E3 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b6 M pairs lanes w)
  (h:e4 (b9 M) (d1 M) target nu zs (ws.map E.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k) :
  n8 (2^pairs.length - 1) ws=true:=by
 unfold n8;rw [d3]
 by_cases h0:Nat.beq (a4 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=i9 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=w6 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Dn hp zs nu (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Dy ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma E6 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:e4 (b9 M) (d1 M) target nb.toNat zs (ws.map E.tt).toFinset) (hle:zs.length ≤ 1) :
  l6 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=A3 hnd h
  simp [l6,g6,ha]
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
     simp only [b9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [l6,g6,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [l6,g6,Bool.or_eq_true,Nat.beq_eq,e6];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [l6,g6,Bool.or_eq_true,Nat.beq_eq,e2];right;rw [h1,h2,Nat.or_comm,← he]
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
     obtain ⟨x,rfl,hx⟩:=A3 hnd hs'
     simp only [d1,Finset.mem_filter,Finset.mem_singleton] at hz
     have hae:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
     simp [l6,g6,hx,hae]
lemma M4 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:e4 (b9 M) (d1 M) target nb.toNat zs (ws.map E.tt).toFinset) (hle:zs.length ≤ 2) :
  o3 nb M target (M^^^target) ws=true:=by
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
 . have hr1:=E6 hnd h h1
   cases ws with
   | nil=>simp [l6] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [o3,l6] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [l6,g6,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [o3,h8,g6,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [l6] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=i9 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    have hex2:∃ isU1 isU2 s1 d5,
      isU1.toNat+isU2.toNat ≤ nb.toNat /\
      i6 (b9 M) (d1 M) isU1 (ws.map E.tt).toFinset z1 s1 /\
      i6 (b9 M) (d1 M) isU2 s1 z2 d5/\d5={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨d5,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩ | ⟨hp1,hs1,⟨d5,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩⟩
     . exact ⟨false,false,s1,d5,by simp,hs1,hs2,htl⟩
     . exact ⟨false,true,s1,d5,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,false,s1,d5,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,true,s1,d5,by cases nb <;> simp at hp1 hp2,hs1,hs2,htl⟩
    obtain ⟨isU1,isU2,s1,d5,hnu12,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩:=hex2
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
       simp only [o3,h8,g6,Bool.or_eq_true,Nat.beq_eq,e6,e2]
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
        simp only [o3,h8,g6,Bool.or_eq_true,Nat.beq_eq,e6,e2,l7]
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
        simp only [o3,h8,g6,Bool.or_eq_true,Nat.beq_eq,e6,e2,l7]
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
       simp only [o3,h8,g6,Bool.or_eq_true,Nat.beq_eq,e6,e2]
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
def d7 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a9 w.c l).sum
lemma Ej {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b6 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d7 ws l ≤ ((ws.map E.tt).toFinset.filter (fun t=>c8 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d7]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b6 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(n3 hwf_w).2 l hl
  simp only [d7,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>c8 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:c8 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d7 at iht;omega
  . have hc0:a9 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
def i7 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a9 pz l ≤ 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu ≤ 1 /\
   g0 (b9 M_l) (d1 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,e8 M_l av (w.tt&&&M_l)) /\
   a9 pz l+lb_l+d7 ws l=32+u+k
lemma Es {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List E}
  (h:i7 avM_fn lanes k nu2 pz ws) (hle:nu1 ≤ nu2) :
  i7 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩
 obtain ⟨h62,u,un,av,hun,hr,hav,heq⟩:=h.2 l hl
 exact ⟨h62,u,un,av,by omega,hr,hav,heq⟩
lemma w8 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f0 (b9 p.1) (d1 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b6 M pairs lanes w)
  (hinv:i7 avM_fn lanes k nu pz ws)
  (htr:e4 (b9 M) (d1 M) target nu zs (ws.map E.tt).toFinset) (hle:zs.length ≤ k) :
  pz&&&f2 lanes.length=f2 lanes.length:=by
 rw [p4 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map E.tt).toFinset,e8 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=K4 hsub_l ht0_l ht1_l zs nu (ws.map E.tt).toFinset av htr hav_fs
 have hb_all:=N1 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2 ≤ u+m:=by
  by_contra hlt
  exact hno (F2 hb_all (by omega) hun)
 have hfc:=Ej hnd hwf hl
 omega
lemma Ef {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (post:List E) (c:e3),
   (c ∈ f6 cell m60 guard d maxNext sz ls pz ws a b (c5 d a) (c5 d b)
      (Nat.lor accCut (a4 d l1)) (f7 pre (l1.reverse++acc) post) post false \/
    c ∈ f6 cell m60 guard d maxNext sz ls pz ws a b (c5 d a) (c5 d b)
      (Nat.lor accCut (a4 d l1)) (f7 pre (l1.reverse++acc) post) post true) ->
   c ∈ g5 cell m60 guard d maxNext sz ls pz ws a (c5 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,g5,List.mem_append,List.reverse_nil,r8,e2,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,g5,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c5 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,k0,e2,Nat.or_assoc] using hc
lemma Eg {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 post:List E) (c:e3),
   (c ∈ f6 cell m60 guard d maxNext sz ls pz ws a b (c5 d a) (c5 d b)
      (Nat.lor (Nat.lor accCut (a4 d l0)) (a4 d l1)) (f7 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ f6 cell m60 guard d maxNext sz ls pz ws a b (c5 d a) (c5 d b)
      (Nat.lor (Nat.lor accCut (a4 d l0)) (a4 d l1)) (f7 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ f8 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,f8,List.mem_append,List.reverse_nil,r8,e2,Nat.or_zero] at hc ⊢
  left;exact Ef l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,f8,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c5 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,k0,e2,Nat.or_assoc] using hc
lemma Fh {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (post:List E) (c:e3),
   c ∈ r7 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut (a4 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ n0 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,n0,List.mem_append,List.reverse_nil,r8,e2,Nat.or_zero] at hc ⊢
  left;exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,n0,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut y.s0) post c
  simpa [List.reverse_cons,List.append_assoc,k0,c5,e2,Nat.or_assoc] using hc
lemma N8 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):d7 l1 l=d7 l2 l :=
 (hp.map _).sum_eq
lemma Dr {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List E} {a b nw:E} (isOr:Bool)
  (hwf_a:b6 M pairs lanes a) (hwf_b:b6 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ b9 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:i7 avM_fn lanes (k+1) nu pz ws)
  (hge32:∀ l < lanes.length,32 ≤ a9 pz l)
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
  i7 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a9 pz0 l ≤ 62 /\
   a9 pz0 l+a9 nw.c l=a9 pz l+a9 (a.c&&&b.c) l):=by
 have hac_bl:=n3 hwf_a
 have hbc_bl:=n3 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=w4 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact r4 (r4 hwf_a.ha.1 hwf_b.ha.1) (w4 hwf_a.hb.1)
  . exact r4 (w4 hwf_a.ha.1) (r4 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a9 nw.c l ≤ 1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,p7,x2]
  . exact Fn h1 h2 h3 h4
  . exact Fo h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a9 (a.c&&&b.c) l ≤ 1:=by
  intro l hl;rw [p7]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (F8 h1 h2).1
 have hadd:=L3 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=h5 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Ed hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,a9 ((pz+(a.c&&&b.c)) - nw.c) l ≤ 62 /\
   31 ≤ a9 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a9 ((pz+(a.c&&&b.c)) - nw.c) l+a9 nw.c l=a9 pz l+a9 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1
  have h32:=hge32 l hl
  have hcz:=hzc_le1 l hl
  have hle_cz:a9 (a.c&&&b.c) l ≤ a9 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu ≤ 1 /\
    g0 (b9 M_l) (d1 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),e8 M_l av' (w.tt&&&M_l)) /\
    a9 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d7 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d7 ws l=a9 a.c l+a9 b.c l+d7 r l:=by
   rw [N8 hperm l];simp only [d7,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d7 (nw::r) l=a9 nw.c l+d7 r l:=by
   simp only [d7,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:a9 a.c l=0/\a9 b.c l=0
  . rcases M2 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,hun,L6 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:a9 (a.c&&&b.c) l=0:=by rw [p7,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,hun,M0 hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:a9 (a.c&&&b.c) l=0:=by rw [p7,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a9 a.c l=1\/a9 b.c l=1:=by omega
    have hz_in:e8 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (k6 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [j3,h0];left;simp
         . rw [j9,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [j3,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [j9,h1,Nat.or_comm,p8 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (k6 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [j3,h0];left;simp
         . rw [j9,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [j3,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [j9,h1,p8 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,hun,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Fm hca1 hcb1).2 hone
      rw [p7] at hpz0_eq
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
   have hsc:d7 (nw::b::r) l=a9 b.c l+d7 (nw::r) l:=by
    simp only [d7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=h5 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d7 (nw::a::r) l=a9 a.c l+d7 (nw::r) l:=by
    simp only [d7,List.map_cons,List.sum_cons];omega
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
   have hsc:d7 (nw::a::b::r) l=a9 a.c l+a9 b.c l+d7 (nw::r) l:=by
    simp only [d7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Dz {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (hwf_a:b6 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d1 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:i7 avM_fn lanes (k+1) 1 pz ws)
  (hge32:∀ l < lanes.length,32 ≤ a9 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  i7 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a9 pz0 l ≤ 62/\a9 pz0 l=a9 pz l - a9 a.c l):=by
 have hac_bl:=n3 hwf_a
 have hsub0:=h5 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 ≤ 1 /\
    g0 (b9 M_l) (d1 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),e8 M_l av' (w.tt&&&M_l)) /\
    a9 (pz - a.c) l+lb_l+d7 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d7 ws l=a9 a.c l+d7 r l:=by
   rw [N8 hperm l];simp only [d7,List.map_cons,List.sum_cons]
  have hsum_nwr:d7 (nw::r) l=a9 a.c l+d7 r l:=by
   simp only [d7,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:a9 a.c l=0
  . rcases M3 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,L6 hr_av,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,M1 hr_av ha' hz',?_,by omega⟩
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
  . have hca1':a9 a.c l=1:=by omega
    have hz_in:e8 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,x1 (hL_sub _ hmem)]
     rcases (k6 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
   have hsc:d7 (nw::a::r) l=a9 a.c l+d7 (nw::r) l:=by
    simp only [d7,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Fz {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f0 (b9 p.1) (d1 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b6 M pairs lanes w)
  (hinv:i7 avM_fn lanes (k+3) nb.toNat pz ws)
  (hpor:g3 (b9 M) (d1 M) target nb.toNat ls zs (ws.map E.tt).toFinset)
  (hle:zs.length ≤ k+3) (hng:ws.map E.tt≠[target]) :
  ∃ (c:e3) (nb':Bool),
   (if !nb||Nat.beq ws.length (k+4) then
     a4 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ f8 M (2^pairs.length - 1) (f2 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ f8 M (2^pairs.length - 1) (f2 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ n0 M (2^pairs.length - 1) (f2 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length ≤ k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b6 M pairs lanes w) /\
    i7 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    g3 (b9 M) (d1 M) target nb'.toNat c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=i5 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=A3 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=f2 lanes.length
  have hge32:∀ l < lanes.length,32 ≤ a9 pz l :=
   (p4 lanes.length pz hinv.1).mp (w8 hL_ok hnd hwf hinv htr hle)
  have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at hle;omega
  have hmem_chk:∀ (nu_c:ℕ) (rest:Finset ℕ) (htl_tr:e4 (b9 M) (d1 M) target nu_c zs' (insert z rest))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
    (cws.map E.tt).Nodup->(∀ w ∈ cws,b6 M pairs lanes w) ->
    (cws.map E.tt).toFinset=insert z rest ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ l3 m60 chkT chkS cls cpz cws:=by
   intro nu_c rest htl_tr chkT chkS cls cpz cws hnc hwfc hfc hT hS
   unfold l3;cases chkT
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=E3 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=w6 hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases hpor with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
            ⟨hpos,⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩⟩
  . have htl_tr:=i5 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htr_card:=i9 htl_tr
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
      z ∈ b9 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      g3 (b9 M) (d1 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,b6 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->a4 d cws=m60) ->
      ∃ c ∈ f8 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length ≤ k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b6 M pairs lanes w) /\
        i7 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        g3 (b9 M) (d1 M) target nu_out c.ls zs' (c.ws.map E.tt).toFinset:=by
     intro d nu_out a b l0 l1 post hnu_le hws hset hz' hpor_ab htl_por_out hcut_c
     have htl_tr_out:=i5 htl_por_out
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
     have hwf_a:b6 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:b6 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,b6 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:f9 M z ws=true :=
      N7 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:h6 ls a.tt b.tt z=true:=Hy ls a.tt b.tt z hpor_ab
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
     have hwf_nw:b6 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact Ib hwf_a hwf_b
      . subst hz_eq;exact Iq hwf_a hwf_b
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
     have hli:=Dr (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm (Es hinv hnu_le) hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,b6 M pairs lanes w) /\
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
     have hstep_inv':i7 avM_fn lanes (k+2) nu_out cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=w8 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr_out) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [p4 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(p4 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hsub_le:a9 cpz l ≤ a9 pz0 l:=by
       rw [hcpz_eq]
       have hac_bl:=n3 hwf_a;have hbc_bl:=n3 hwf_b
       have h31:∀ j < lanes.length,31 ≤ a9 pz0 j:=by
        intro j hj
        have hq:a9 pz0 j+a9 nw.c j=a9 pz j+a9 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=hge32 j hj
        have:=(n3 hwf_nw).2 j hj |>.1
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
      simp [r,B0,Nat.or_assoc]
     have hbin:⟨z,cpz,cws⟩ ∈ f6 M m60 gd d (k+3) ws.length ls pz ws a b (c5 d a) (c5 d b)
       (Nat.lor (Nat.lor 0 (a4 d l0)) (a4 d l1)) r post isOr:=by
      unfold f6
      have hpor':h6 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e6,e2,← hz_eq] using hpor_b
      have hfr':f9 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e6,e2,← hz_eq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
      have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a4 d l0)) (a4 d l1)) (a4 d post)) (if d then zs1 else zs0) =
        c5 d nw|||a4 d r:=by
       rw [hbase_cut,e2,Nat.or_comm];cases d <;> rfl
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
       cases isOr <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,zlo0,zhi0,zs00,za,zb,zc,e6,e2,l7]
      have hz_if:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       cases isOr <;> simp [hz_eq]
      have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))=pz0:=by
       cases isOr <;> rfl
      simp only [hpz0_if,hcond_pz0,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a4 d l0)) (a4 d l1)) (a4 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        c5 d nw|||a4 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,e6,e2,l7] using hbase_eq
      rw [hnw_eq,hz_if,hbase_if]
      simp only [List.mem_append]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
      . subst hcws_eq;subst hcpz_eq
        left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (c5 d nw|||a4 d r) m60=true:=by simpa [Nat.beq_eq,k0] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c5 d nw|||a4 d r) (c5 d b)) m60=true:=by
         rw [Nat.beq_eq,e2,← hcut,k0,k0]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (c5 d nw).testBit i <;> cases (a4 d r).testBit i <;> cases (c5 d b).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c5 d nw|||a4 d r) (c5 d a)) m60=true:=by
         rw [Nat.beq_eq,e2,← hcut,k0,k0]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (c5 d nw).testBit i <;> cases (a4 d r).testBit i <;> cases (c5 d a).testBit i <;> rfl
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
     have hmem_out:⟨z,cpz,cws⟩ ∈ f8 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ f8 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Eg l0 [] 0 l1 post ⟨z,cpz,cws⟩
       have hrEq:f7 (l0.reverse++[]) l1.reverse post=r:=by simp [f7,r]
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
         | false=>exact E5 hp hwf htr
         | true=>simp at hnb0
       . exact w6 hp hnd hwf htr hle (Nat.beq_eq.mp htight)
      have htl_por0:g3 (b9 M) (d1 M) target 0 z zs' (insert z rest):=by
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
         exact Eb htl_por hclen
      have hcut_child:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,b6 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->a4 false cws=m60:=fun cws _ hwfc hfc =>
       E5 hp hwfc (hfc ▸ i5 htl_por0)
      obtain ⟨l0,l1,post,hws | hws⟩:=P2 hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws hs hz hpor_pair htl_por0 hcut_child
        exact ⟨c,false,by simp [hmono,hcut_ws,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws (by rw [hs,Finset.pair_comm]) (P0 M wa.tt wb.tt ▸ hz) (by tauto) htl_por0 hcut_child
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
      obtain ⟨l0,l1,post,hws | hws⟩:=P2 hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws hs hz hpor_pair htl_por (fun _ _ hwfc hfc=>t9 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws (by rw [hs,Finset.pair_comm]) (P0 M wa.tt wb.tt ▸ hz) (by tauto) htl_por (fun _ _ hwfc hfc=>t9 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at hpos
    | true =>
     have htl_por0:g3 (b9 M) (d1 M) target 0 z zs' (insert z rest):=by simpa using htl_por
     have htl_tr0:=i5 htl_por0
     have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
     have htr_card:=i9 htl_tr0
     rw [Finset.card_insert_of_notMem hzr] at htr_card
     have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
     have hz_props:=Finset.mem_filter.mp hz
     have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
     have hws_le:ws.length ≤ k+3:=by
      rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have hfr:f9 M z ws=true :=
      N7 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_u:t0 ls a.tt z=true:=Hn ls a.tt z (by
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
     have hwf_a:b6 M pairs lanes a:=hwf a ha_in
     have hwf_r:∀ w ∈ r,b6 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     let m63:=m60&&&b5
     let zlo0:=m63^^^a.lo0
     let zhi0:=m63^^^a.hi0
     let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,zlo0,zhi0,zlo0&&&(zlo0^^^zhi0),a.b,a.a,a.c⟩
     have hwf_nw:b6 M pairs lanes nw:=by
      subst hzeq
      exact Ic (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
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
     have hli:=Dz (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
     have hwfc:∀ w ∈ cws,b6 M pairs lanes w:=by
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
     have hcpz_gd:cpz&&&gd=gd:=w8 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr0) hle'
     have hpz0_gd:(pz - a.c)&&&gd=gd:=by
      rw [p4 lanes.length (pz - a.c) hpz0_lt]
      intro l hl
      have h32c:=(p4 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
      cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=n3 hwf_a
        have hsa:=h5 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have hcut0:a4 false cws=m60:=E5 hp hwfc (hfc ▸ htl_tr0)
     have hbase_cut:Nat.lor (Nat.lor 0 (a4 false l0)) (a4 false post)=a4 false r:=by
      simp [r,B0]
     have hun:⟨z,cpz,cws⟩ ∈ r7 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (a4 false l0)) r post:=by
      unfold r7
      have hpor':t0 ls a.tt (Nat.xor M a.tt)=true:=by simpa [l7,← hzeq] using hpor_u
      have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hfr':f9 M (Nat.xor M a.tt) ws=true:=by simpa [l7,← hzeq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
      have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,
        Nat.xor (Nat.land m60 b5) a.lo0,Nat.xor (Nat.land m60 b5) a.hi0,
        Nat.land (Nat.xor (Nat.land m60 b5) a.lo0) (Nat.xor (Nat.xor (Nat.land m60 b5) a.lo0) (Nat.xor (Nat.land m60 b5) a.hi0)),
        a.b,a.a,a.c⟩:E)=nw:=by
       simp [nw,hzeq,m63,zlo0,zhi0,e6,l7]
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (a4 false l0)) (a4 false post)) (Nat.land a.hi a.s1) =
        c5 false nw|||a4 false r:=by
       rw [hbase_cut,e2,Nat.or_comm];rfl
      rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
      cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
      . left
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
        have hcut_b:Nat.beq (c5 false nw|||a4 false r) m60=true:=by simpa [Nat.beq_eq,k0] using hcut0
        simp [hle_b,hcut_b]
      . right
        have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c5 false nw|||a4 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,e2,← hcut0,k0,k0]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         change ((c5 false nw).testBit i||(a4 false r).testBit i||(c5 false a).testBit i) =
             ((c5 false nw).testBit i||((c5 false a).testBit i||(a4 false r).testBit i))
         cases (c5 false nw).testBit i <;> cases (a4 false r).testBit i <;> cases (c5 false a).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have hmem_un:⟨z,cpz,cws⟩ ∈ n0 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ n0 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply Fh l0 [] 0 post ⟨z,cpz,cws⟩
       simpa [r] using hun
      rwa [← hws] at htmp
     have hne_cap:Nat.beq ws.length (k+4)=false:=by
      cases hb:Nat.beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [hne_cap,hmem_un,m60,gd],zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por0⟩
theorem N0 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f0 (b9 p.1) (d1 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,b6 M pairs lanes w) ->
   i7 avM_fn lanes k nb.toNat pz ws ->
   g3 (b9 M) (d1 M) target nb.toNat ls zs (ws.map E.tt).toFinset ->
   zs.length ≤ k ->
   f1 M target (M^^^target) (2^pairs.length - 1) (f2 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=A3 hnd hpor
  cases nb <;> simp [f1,h7,q3,v4,O5,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . unfold f1 h7;simp only [q3,v4,Bool.false_eq_true,↓reduceIte];exact E6 hnd (i5 hpor) hle
   . unfold f1 h7;simp only [q3,v4,↓reduceIte];exact E6 hnd (i5 hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . unfold f1 h7;simp only [q3,v4,Bool.false_eq_true,↓reduceIte];exact M4 hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (i5 hpor) hle
    . unfold f1 h7;simp only [q3,v4,↓reduceIte];exact M4 hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (i5 hpor) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    apply Fk M target (M^^^target) (2^pairs.length - 1) (f2 lanes.length) k nb ⟨ls,pz,ws⟩
     (fun w hw=>Ha (hwf w hw))
    rw [Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [O5,hg]
    . right
      obtain ⟨c,nb',hmem,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Fz hp hL_ok hnd hwf hinv hpor hle hg
      unfold g7
      simp only [In]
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
def n6 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*n6 tt rest
def n7 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*n7 tt rest
lemma Em (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  x6 (n6 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [n6],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold n6
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [j2];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*n6 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e6] using he
    | succ l =>
     rw [j1]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*n6 tt rest)/64 =
       n6 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma En (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  x6 (n7 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [n7],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold n7
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [j2];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*n7 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e6] using he
    | succ l =>
     rw [j1]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*n7 tt rest)/64 =
       n7 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma x4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,b6 M pairs lanes w) (hlen:ws.length ≤ 63) :
  c9 ws < 64^lanes.length /\
  ∀ l < lanes.length,a9 (c9 ws) l=d7 ws l/\d7 ws l ≤ ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [c9,d7,B4],by simp [d7]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b6 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=n3 hwf_w
  have hadd:=L3 lanes.length w.c (c9 rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a9 (w.c+c9 rest) l=a9 w.c l+d7 rest l /\
   a9 w.c l+d7 rest l ≤ rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def e1:ℕ:=36
def Y:ℕ:=68719476735
def d8:ℕ:=45990789308
lemma Hg:Y=2^e1 - 1:=by decide +kernel
lemma q0 (r:ℕ):Y.testBit r=decide (r < e1):=by
 rw [Hg,Nat.testBit_two_pow_sub_one]
def P3:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Jp (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def o5:List (List Bool):=P3.map Jp
def a1:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def v8 (M:ℕ):Finset ℕ:=(a1.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def b7 (M k:ℕ):Prop:=¬ f0 (b9 M) (d1 M) (d8&&&M) k 1 (v8 M)
def v2 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (k5 pairs w.tt)&&Nat.beq w.hi (k4 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.lo0 (Nat.land w.lo b5)&&Nat.beq w.hi0 (Nat.land w.hi b5) &&
 Nat.beq w.s00 (Nat.land w.s0 b5) &&
 Nat.beq w.a (n6 w.tt lanes)&&Nat.beq w.b (n7 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def v9 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=k5 pairs w
 let hi:=k4 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let lo0:=Nat.land lo b5
 let hi0:=Nat.land hi b5
 let s00:=Nat.land s0 b5
 let a:=n6 w lanes
 let b:=n7 w lanes
 ⟨w,lo,hi,s0,s1,lo0,hi0,s00,a,b,Nat.lor a b⟩
def k8:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then k8 xs acc else k8 xs (x::acc)
lemma B3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:v2 M pairs lanes w=true):b6 M pairs lanes w:=by
 unfold v2 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e6,e2,l7] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,hlo0⟩,hhi0⟩,hs00⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,hlo0,hhi0,hs00,?_,?_,hc⟩
 . rw [ha];exact Em w.tt lanes
 . rw [hb];exact En w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def d4 (E:List (List Bool)) (i:ℕ):ℕ:=o7 (E.map fun w=>w.getD i false)
theorem Fp (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem m0 (E:List (List Bool)) (i r:ℕ) :
  (d4 E i).testBit r=(E.getD r []).getD i false:=by
 rw [d4,F3,Fp]
theorem G1 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem G0 {E:List (List Bool)} {r:ℕ} (h:E.length ≤ r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Fr {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Fq {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem O3 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>step w g)).getD r []=if r < E.length then step (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem G7 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):d4 (E.map (fun w=>step w g)) i=d4 E i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [m0,m0,O3]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Fr (by rw [hl _ (G1 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [G0 (Nat.le_of_not_lt h)]
theorem Gb {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L ≤ i):d4 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [m0,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (G1 h)];exact hi)
 . rw [G0 (Nat.le_of_not_lt h)];rfl
theorem Hq {E:List (List Bool)} (hN:E.length=e1) (i r:ℕ) (hr:e1 ≤ r) :
  (d4 E i).testBit r=false:=by
 rw [m0,G0 (by omega)];rfl
lemma P1 {x:ℕ} (hx:∀ r,e1 ≤ r->x.testBit r=false):x&&&Y=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,q0]
 by_cases h:r < e1 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma P4 {x:ℕ} (hx:∀ r,e1 ≤ r->x.testBit r=false):x|||Y=Y:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,q0]
 by_cases h:r < e1 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def G8 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2
theorem n9 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=e1) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < e1->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (e1 ≤ r->z.testBit r=false)) :
  d4 (E.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [m0,O3]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Fq (w:=E.getD r []) (g:=g)
   rw [hl _ (G1 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def P9:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def m1 (gs:List Gate):ℕ :=
 (gs.filter fun g=>P9 g.op).length
lemma Dp (C:Circuit):m1 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold m1 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 cases g.op <;> rfl
theorem Ge {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=e1) (av:Finset ℕ) (hinv:∀ i,e8 Y av (d4 E i))
  (g:Gate) (hg:G8 g) :
  ∃ z,(e8 Y av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ b9 Y a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ d1 Y a)) /\
   d4 (E.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Hq hN
 have hmk:∀ r,e1 ≤ r->Y.testBit r=false:=fun r hr=>by rw [q0];simp;omega
 have hmk':∀ r,r < e1->Y.testBit r=true:=fun r hr=>by rw [q0];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨Y,Or.inl (Or.inr (Or.inl rfl)),n9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),n9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨Y,Or.inl (Or.inr (Or.inl rfl)),n9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d4 E i,Or.inl (hinv i),n9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [m0,GateOp.eval],hi i r⟩
  . refine ⟨d4 E i,Or.inl (hinv i),n9 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [m0,GateOp.eval],hi i r⟩
  . refine ⟨Y^^^d4 E i,?_,n9 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:Y^^^d4 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:Y^^^d4 E i=Y
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,d4 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,m0,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d4 E i&&&d4 E j,?_,n9 hl hN _ _ ?_⟩
    . by_cases hz0:d4 E i&&&d4 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d4 E i&&&d4 E j=Y
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,P1 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,P1 (hi i)];exact hinv i
            . by_cases he:d4 E i=d4 E j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [m0,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨d4 E i|||d4 E j,?_,n9 hl hN _ _ ?_⟩
    . by_cases hz0:d4 E i|||d4 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d4 E i|||d4 E j=Y
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,P4 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,P4 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:d4 E i=d4 E j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [m0,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨Y^^^d4 E i,?_,n9 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:Y^^^d4 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:Y^^^d4 E i=Y
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,d4 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,m0,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def x7 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>step w g)) E
theorem Gy (gs:List Gate) :
  ∀ E,x7 gs E=E.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro E;simp [x7]
 | cons g gs ih=>intro E;show x7 gs (E.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Gz (tgt:ℕ) (gs:List Gate) (hg:∀ g ∈ gs,G8 g)
  (ht0:tgt≠0) (ht1:tgt≠Y) :
  ∀ (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),(∀ w ∈ E,w.length=L)->E.length=e1 ->
   (∀ i,e8 Y av (d4 E i))->∀ o,d4 (x7 gs E) o=tgt ->
   f0 (b9 Y) (d1 Y) tgt gs.length (m1 gs) av:=by
 induction gs with
 | nil =>
  intro L E av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro L E av hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Ge hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 hw0]
  have hN':(E.map (fun w=>step w g)).length=e1:=by simp [hN]
  have hnc_le:m1 gs ≤ m1 (g::gs):=by
   unfold m1;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hnot,a,ha,hz⟩
  . have hinv':∀ i,e8 Y av (d4 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [G7 hl g hi];exact hinv i
    exact Or.inl (r3 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) hnc_le)
  . have hinv':∀ i,e8 Y (insert z av) (d4 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [G7 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     r3 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) hnc_le⟩)
  . have hinv':∀ i,e8 Y (insert z av) (d4 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [G7 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:m1 (g::gs)=m1 gs+1:=by
     unfold m1;rw [List.filter_cons,if_pos (by simp [P9,hnot])];simp
    have hsub:m1 (g::gs) - 1=m1 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     hsub.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Ir:o5.length=e1:=by decide +kernel
lemma P8:∀ w ∈ o5,w.length=12:=by decide +kernel
lemma N2:d8≠0/\d8≠Y/\d8&&&Y=d8:=by decide +kernel
lemma Ht:(List.range 12).all (fun i =>
 let x:=d4 o5 i
 Nat.beq x 0||Nat.beq x Y||(a1.map (fun u=>Nat.land u Y)).contains x)=true:=by decide +kernel
def p9 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Ew (i j w k:Nat) :
  (p9 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [p9]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [p9,if_pos h] using h
   . simp only [p9,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [p9,if_pos h] using h.symm
   . simp only [p9,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold p9
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def f5:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>p9 i j (f5 xs w)
def F0:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (F0 xs)
theorem w5 (xs:List (Nat×Nat)) (w k:Nat) :
  (f5 xs w).testBit k=w.testBit (F0 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Ew i j _ k).trans (ih _)
theorem Eu (xs:List (Nat×Nat)):Function.Injective (f5 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(F0 xs).surjective k
 simpa only [w5] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Et (xs:List (Nat×Nat)) (a b:Nat) :
  f5 xs (a&&&b)=f5 xs a&&&f5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w5,Nat.testBit_land]
theorem Fc (xs:List (Nat×Nat)) (a b:Nat) :
  f5 xs (a|||b)=f5 xs a|||f5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w5,Nat.testBit_lor]
theorem Ev (xs:List (Nat×Nat)) (a b:Nat) :
  f5 xs (a^^^b)=f5 xs a^^^f5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w5,Nat.testBit_xor]
theorem Eo (xs:List (Nat×Nat)):f5 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [w5]
theorem K8 (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  f0 (b9 m) (d1 m) g k nu s ->
  f0 (b9 (f5 xs m)) (d1 (f5 xs m))
   (f5 xs g) k nu (s.image (f5 xs)):=by
 let f:=f5 xs
 have fi:Function.Injective f:=Eu xs
 have z0:f 0=0:=Eo xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Et xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fc xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hpos,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Ev xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def f3 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def N (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ f0 (b9 M) (d1 M) (d8&&&M) k 1 (f3 M A)
def q2:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::q2 xs (am/2) else q2 xs (am/2)
def B (am:ℕ):List ℕ:=q2 a1 am
theorem Eq {M k:ℕ} (h:b7 M k):N M a1 k:=h
theorem M5 {M k:ℕ} (h:N M a1 k):b7 M k:=h
theorem Hd {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):f3 M A ⊆ f3 M A':=by
 intro x hx
 simp only [f3,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem K9 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':N M A' k):N M A k :=
 fun hb=>h' (w9 hb (Hd h))
theorem Eh {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':N M A' k):N M A k :=
 K9 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem A9 (L:List ℕ):∀ (am a:ℕ),a ∈ q2 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [q2] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [q2] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Dq (am:ℕ) {M k:ℕ} (h:b7 M k):N M (B am) k :=
 K9 (fun a ha=>A9 a1 am a ha) h
def Z (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K->S ⊆ f3 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ g3 (b9 M) (d1 M) (d8&&&M) 1 0 zs S
theorem D9 {M K:ℕ} {A:List ℕ} (h:Z M A K []) :
  N M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Fb hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem Fj (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=by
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
def g2 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=l5 M target (List.range e1)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (k8 raw []).map (v9 pairs lanes)
def n5 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ):Bool :=
 let pairs:=l5 M target (List.range e1)
 Nat.beq (Nat.land M Y) M &&
 Nat.beq target (Nat.land d8 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f2 lanes.length) &&
 Nat.beq binit (f4 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land d8 p.1) 0&&!Nat.beq (Nat.land d8 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K)) &&
 decide (inpw.map E.tt).Nodup &&
 inpw.all (v2 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def a2 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=l5 M target (List.range e1)
 Nat.beq (Nat.land M Y) M &&
 Nat.beq target (Nat.land d8 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f2 lanes.length) &&
 Nat.beq binit (f4 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land d8 p.1) 0&&!Nat.beq (Nat.land d8 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K))
theorem Fe (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ) :
  n5 M target ngoal m60 guard binit K lanes inpw A =
   (a2 M target ngoal m60 guard binit K lanes &&
   decide (inpw.map E.tt).Nodup &&
   inpw.all (v2 M (l5 M target (List.range e1)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem O0:∀ (xs acc:List ℕ) (y:ℕ),y ∈ k8 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [k8]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [k8,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [k8,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Ff:∀ (xs acc:List ℕ),acc.Nodup->(k8 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [k8];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [k8,if_pos hc];exact ih acc h
  . rw [k8,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Jo (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(v9 pairs lanes w).tt=w:=rfl
theorem Gv (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (v9 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Jo]
theorem O6 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (g2 M target lanes A).map E.tt =
   k8 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Gv _ _ _
theorem Gd {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  v2 M pairs lanes (v9 pairs lanes y)=true:=by
 unfold v2 v9
 simp only [hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem O4 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ g2 M target lanes A) :
  ∃ x ∈ A,w=v9 (l5 M target (List.range e1)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [g2,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(O0 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem E9 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a2 M target ngoal m60 guard binit K lanes=true) :
  n5 M target ngoal m60 guard binit K lanes (g2 M target lanes A) A=true:=by
 rw [Fe,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [O6];exact Ff _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=O4 hw
   exact Gd (by rw [e6,e6,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((g2 M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [O6]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (O0 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=O4 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem F {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=He ha hl
theorem Ep {M K:ℕ} {A req req':List ℕ}
  (hsub:req'.all (fun r=>req.contains r)=true) (h:Z M A K req'):Z M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp hsub r hr))) hpor
theorem N9 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:n5 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>x9 M req l&&n1 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length ≤ K->¬ g3 (b9 M) (d1 M) target 1 0 zs (l.map E.tt).toFinset) :
  Z M A K req:=by
 unfold n5 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e6,l7,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=l5 M target (List.range e1)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=F1 M target (List.range e1)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f0 (b9 p.1) (d1 p.1) (target&&&p.1) (p.2 - 1) 1 (f3 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=d8&&&p.1:=by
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
 have hwf_l:∀ w ∈ l,b6 M pairs lanes w:=fun w hw =>
  B3 (hwf_inpw w (List.mem_filter.mp hw).1)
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
 have hpor':g3 (b9 M) (d1 M) target 1 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=i5 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=i9 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=A4 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=x4 hwf_l (by omega)
 have hsub_bi:=h5 lanes.length (f4 K lanes) (c9 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i7 (fun M'=>f3 M' A) lanes K 1 (binit - c9 l) l:=by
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
 have hgd_l:(binit - c9 l)&&&guard=guard:=by
  rw [hguard]
  exact w8 (avM_fn:=fun M'=>f3 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=t9 hpairs hwf_l htr'
    rw [hl,r8] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < e1,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < e1
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,q0] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < e1,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < e1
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
         rw [Nat.testBit_land,q0] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,E7,x3,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:n1 m60 guard binit K l=true:=by
  unfold n1
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e6]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact t9 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact w6 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact E3 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:x9 M req l=true:=by
  simp only [x9,List.all_eq_true,e6,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>x9 M req l&&n1 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
theorem Ec {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A:List ℕ}
  (hchk:n5 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hSingle:n1 m60 guard binit K inpw=true ->
   !f1 M target ngoal m60 guard K true 0 (Nat.sub binit (c9 inpw)) inpw=true) :
  Z M A K A:=by
 unfold n5 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e6,l7,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=l5 M target (List.range e1)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=F1 M target (List.range e1)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f0 (b9 p.1) (d1 p.1) (target&&&p.1) (p.2 - 1) 1 (f3 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=d8&&&p.1:=by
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
 have hwf_l:∀ w ∈ inpw,b6 M pairs lanes w:=fun w hw=>B3 (hwf_inpw w hw)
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
 have hpor':g3 (b9 M) (d1 M) target 1 0 zs (inpw.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=i5 hpor'
 have hcard_l:inpw.length ≤ K+1:=by
  have:=i9 htr'
  rw [List.toFinset_card_of_nodup hnd_inpw,List.length_map] at this;omega
 have hbi:=A4 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=x4 hwf_l (by omega)
 have hsub_bi:=h5 lanes.length (f4 K lanes) (c9 inpw) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i7 (fun M'=>f3 M' A) lanes K 1 (binit - c9 inpw) inpw:=by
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
 have hgd_l:(binit - c9 inpw)&&&guard=guard:=by
  rw [hguard]
  exact w8 (avM_fn:=fun M'=>f3 M' A) hL_props hnd_inpw hwf_l hinv_l htr' hzs_le
 have hne:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=t9 hpairs hwf_l htr'
    rw [hl,r8] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < e1,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < e1
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,q0] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < e1,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < e1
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
         rw [Nat.testBit_land,q0] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,E7,x3,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:n1 m60 guard binit K inpw=true:=by
  unfold n1
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e6]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq inpw.length (K+1)
    . simp only [Bool.not_false];exact t9 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact w6 hpairs hnd_inpw hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact E3 hpairs hnd_inpw hwf_l htr' hzs_le h
    . rfl
 have h1:=N0 (avM_fn:=fun M'=>f3 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - c9 inpw) zs inpw hnd_inpw hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=hSingle hok
 change !f1 M target ngoal m60 guard K true 0 (binit - c9 inpw) inpw=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem K5 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a2 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hRoot:([⟨0,Nat.sub binit (c9 (g2 M target lanes A)),g2 M target lanes A⟩]:List e3).all
   (fun s=>!f1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K A :=
 Ec (E9 hchk) hL (fun _=>by simpa using hRoot)
theorem Ee {K m:ℕ}
  (hprop:a1.all (fun x=>(Nat.land x Y==x)&&(x != 0)&&(x != Y))=true)
  (h:Z Y (B m) K (B m)) (zs:List ℕ) (hk:zs.length ≤ K) :
  ¬ g3 (b9 Y) (d1 Y) d8 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&Y=x/\x≠0/\x≠Y:=by
  have hp:=List.all_eq_true.mp hprop x (A9 a1 m x hx)
  simpa [Bool.and_eq_true,e6,and_assoc] using hp
 have ht:d8&&&Y=d8:=N2.2.2
 rw [← ht]
 apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
theorem X {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':N M A' k):N M A k:=Eh h h'
theorem a5 (am:ℕ) {M k:ℕ} (h:b7 M k):N M (B am) k:=Dq am h
theorem c0 {M k:ℕ} (h:b7 M k):N M a1 k:=h
theorem d6 {M k:ℕ} (h:N M a1 k):b7 M k:=h
theorem e0 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=Fj w hA h1 h2
theorem d9 {M K:ℕ} {A req req':List ℕ} (hsub:req'.all (fun r=>req.contains r)=true) (h:Z M A K req'):Z M A K req:=Ep hsub h
theorem p0 {M K:ℕ} {A:List ℕ} (h:Z M A K []):N M A K:=D9 h
theorem l9 {a b:Bool} (h:(a&&b)=true):a=true:=(Bool.and_eq_true a b ▸ h).1
theorem p3 {a b:Bool} (h:(a&&b)=true):b=true:=(Bool.and_eq_true a b ▸ h).2
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=l9 (l9 (l9 h))
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=p3 (l9 (l9 h))
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=p3 (l9 h)
theorem J {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=p3 h
def C1 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>Nat.land a M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
lemma K3 {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ C1 M A<->x ∈ f3 M A:=by
 simp only [C1,f3,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e6]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def U (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::U (n/4096)
def O (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (f5 xs M) M' &&
 Nat.beq (f5 xs (Nat.land d8 M)) (Nat.land d8 M') &&
 (C1 M A).all (fun x=>(C1 M' A').contains (f5 xs x))
theorem V {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (hchk:O xs M M' A A'=true)
  (h:N M' A' k):N M A k:=by
 unfold O at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e6,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12⟩:=hchk
 intro hb
 have hb':=K8 xs M (d8&&&M) k 1 (f3 M A) hb
 rw [hM,hT] at hb'
 apply h
 apply w9 hb'
 intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
 exact K3.mp (h12 x (K3.mpr hx))
lemma E8:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(q2 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,hnd=>by
  rw [List.nodup_cons] at hnd
  unfold q2
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun hmem=>hnd.1 (A9 xs (m/2) x hmem),E8 xs (m/2) hnd.2⟩
  . exact E8 xs (m/2) hnd.2
def c3 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 Nat.beq (Nat.land M_sub Y) M_sub &&
 !Nat.beq (Nat.land d8 M_sub) 0 &&
 !Nat.beq (Nat.land d8 M_sub) M_sub &&
 Nat.ble K ((A.filter (fun u=>c8 M_sub u)).length+K_sub)
theorem c6 {M_sub K_sub K m:ℕ}
  (hprop:a1.all (fun x=>(Nat.land x Y==x)&&(x != 0)&&(x != Y))=true)
  (hnd:a1.Nodup)
  (hKill:c3 M_sub K_sub K (B m)=true)
  (hL:N M_sub (B m) K_sub) :
  Z Y (B m) K (B m):=by
 unfold c3 at hKill
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e6] at hKill
 obtain ⟨⟨⟨hM_sub,ht0_b⟩,ht1_b⟩,hlen_ge⟩:=hKill
 have ht0:d8&&&M_sub≠0:=fun h=>by simp [h] at ht0_b
 have ht1:d8&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:d8&&&Y=d8:=N2.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&Y=x/\x≠0/\x≠Y:=by
  have hp:=List.all_eq_true.mp hprop x (A9 a1 m x hx)
  simpa [Bool.and_eq_true,e6,and_assoc] using hp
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
 have htr:=i5 hpor
 have hav_fs:∀ t ∈ (B m).toFinset,e8 M_sub (f3 M_sub (B m)) (t&&&M_sub):=by
  intro t ht_in
  have hu:=List.mem_toFinset.mp ht_in
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,hbm⟩:=K4 hM_sub ht0 ht1 zs 1 (B m).toFinset (f3 M_sub (B m)) htr hav_fs
 have hnd_m:(B m).Nodup:=E8 a1 m hnd
 have hflt_eq:((B m).toFinset.filter (fun w=>c8 M_sub w=true)) =
   ((B m).filter (fun w=>c8 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>c8 M_sub w=true)).card =
   ((B m).filter (fun w=>c8 M_sub w)).length:=by
  rw [hflt_eq,List.toFinset_card_of_nodup (hnd_m.filter _)]
 have hmc_le_k:mc ≤ K_sub:=by omega
 exact hL (F2 hbm hmc_le_k (le_refl 1))
def u4 (m60 guard K:ℕ) (req:List ℕ) (M:ℕ) :
  List E->List ℕ->ℕ->ℕ->ℕ->List E->List e3
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List e3) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List e3) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (n8 m60 l) (Nat.beq len K))
       (Nat.beq (a4 false l) m60)
       (Nat.beq len (K+1))))
    (!acc.isEmpty&&Nat.beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List e3) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List e3)
       (Bool.rec (motive:=fun _=>List e3) []
        (u4 m60 guard K req M ws sufsTl len pz cut1 acc)
        (Nat.beq (Nat.lor cut1 suf) m60))
       []
       (req.any (fun r=>Nat.beq (Nat.land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List e3) []
       (q8 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List e3) []
         (q8 (Nat.lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List e3) []
           (u4 m60 guard K req M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (Nat.beq (Nat.lor cut1' suf) m60))
         (Nat.beq (Nat.land pz' guard) guard))
       (Nat.ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def k3 (m60 guard binit K:ℕ) (req:List ℕ) (M:ℕ) (inpw:List E):List e3 :=
 u4 m60 guard K req M inpw (v3 true inpw) 0 binit 0 []
lemma Ga (l1 l2:List E):c9 (l1++l2)=c9 l1+c9 l2:=by
 induction l1 with
 | nil=>simp [c9]
 | cons w ws ih=>change w.c+c9 (ws++l2)=(w.c+c9 ws)+c9 l2;omega
lemma Hb {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b6 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,j5,j4]
 have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma E0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List E} (hwf:∀ w ∈ ws,b6 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r) :
  (a4 d ws).testBit r=false:=by
 rw [n4]
 simp only [List.any_eq_false]
 intro w hw
 have h1:=Hb (hwf w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(hwf w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma K7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,b6 M pairs lanes w) (h:a4 false ws=2^pairs.length - 1) :
  a4 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) h
   rw [hm,n4,List.any_eq_true] at hf
   obtain ⟨w,hw,hws0⟩:=hf
   rw [n4,List.any_eq_true]
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true at hws0
   rw [(hwf w hw).hs0,Nat.testBit_land,Bool.and_eq_true] at hws0
   exact hws0.2
 . have hge:pairs.length ≤ r:=by omega
   rw [E0 hwf r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma K1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List E} (hsub:l2.Sublist ws)
  (hwf1:∀ w ∈ l1,b6 M pairs lanes w) (hwfw:∀ w ∈ ws,b6 M pairs lanes w)
  (hfull:a4 true (l1++l2)=2^pairs.length - 1) :
  Nat.lor (a4 true l1) (a4 true ws)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 change ((a4 true l1)|||(a4 true ws)).testBit r=_
 rw [Nat.testBit_lor]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) hfull
   rw [hm,B0,Nat.testBit_lor,Bool.or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [n4,List.any_eq_true] at h2
     obtain ⟨w,hw,hwr⟩:=h2
     have hws:(a4 true ws).testBit r=true:=by
      rw [n4,List.any_eq_true]
      exact ⟨w,hsub.subset hw,hwr⟩
     rw [hws,Bool.or_true]
 . have hge:pairs.length ≤ r:=by omega
   rw [E0 hwf1 r hge,E0 hwfw r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma El {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K)
  {p q:List E} (hwf_p:∀ w ∈ p,b6 M pairs lanes w) (hwf_q:∀ w ∈ q,b6 M pairs lanes w)
  (hlen:(p++q).length ≤ K+1)
  (hg:(f4 K lanes - c9 (p++q))&&&f2 lanes.length=f2 lanes.length) :
  (f4 K lanes - c9 p)&&&f2 lanes.length=f2 lanes.length:=by
 have hbi:=A4 K lanes (by omega)
  (fun r hr=>⟨(hL_bnd r hr).1,by have:=(hL_bnd r hr).2;omega⟩)
 have hwf_pq:∀ w ∈ p++q,b6 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact hwf_p w hp
  . exact hwf_q w hq
 have hsc_pq:=x4 hwf_pq (by omega)
 have hsc_p:=x4 hwf_p (by simp at hlen;omega)
 have hsub_pq:=h5 lanes.length (f4 K lanes) (c9 (p++q)) hbi.1 hsc_pq.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_pq.2 idx hidx).1];have:=(hsc_pq.2 idx hidx).2;omega)
 have hsub_p:=h5 lanes.length (f4 K lanes) (c9 p) hbi.1 hsc_p.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_p.2 idx hidx).1];have:=(hsc_p.2 idx hidx).2;simp at hlen;omega)
 rw [p4 lanes.length _ hsub_pq.1] at hg
 rw [p4 lanes.length _ hsub_p.1]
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
lemma K2 {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K) :
  ∀ (ws acc l2:List E),
   l2.Sublist ws ->
   ((acc.reverse++ws).map E.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,b6 M pairs lanes w) ->
   x9 M req (acc.reverse++l2)=true ->
   n1 (2^pairs.length - 1) (f2 lanes.length) (f4 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,f4 K lanes - c9 (acc.reverse++l2),acc.reverse++l2⟩:e3) ∈
    u4 (2^pairs.length - 1) (f2 lanes.length) K req M ws (v3 true ws)
     acc.length (f4 K lanes - c9 acc.reverse) (a4 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 hsub _ hwf _ hok
  cases hsub
  simp only [List.append_nil] at hwf hok ⊢
  unfold n1 at hok
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,e6] at hok
  obtain ⟨⟨⟨⟨hne,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=hok
  have hacc_ne:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at hne
   | cons _ _=>rfl
  have hcut1:a4 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact K7 hwf hnc
  unfold u4
  have hcond1:(!acc.isEmpty&&Nat.beq (a4 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [hacc_ne,hcut1]
  have hcond2:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (n8 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
    (Nat.beq (a4 false acc.reverse) (2^pairs.length - 1))
    (Nat.beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [d3,Bool.false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [d3,↓reduceIte]
       have hKeq:acc.length=K:=Nat.beq_eq.mp h2
       simp [hKeq] at hdj;exact hdj
   . simp only [d3,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [hcond1]
  change (⟨0,f4 K lanes - c9 acc.reverse,acc.reverse⟩:e3) ∈
   Bool.rec (motive:=fun _=>List e3) [] [⟨0,f4 K lanes - c9 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (n8 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
     (Nat.beq (a4 false acc.reverse) (2^pairs.length - 1))
     (Nat.beq acc.length (K+1)))
  rw [hcond2]
  exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 hsub hnd hwf hreq hok
  have hwf_acc:∀ x ∈ acc.reverse,b6 M pairs lanes x:=fun x hx=>hwf x (List.mem_append_left _ hx)
  have hwf_w:b6 M pairs lanes w:=hwf w (List.mem_append_right _ (List.mem_cons_self))
  have hwf_ws:∀ x ∈ ws,b6 M pairs lanes x:=fun x hx=>hwf x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hwf_l:∀ x ∈ acc.reverse++l2,b6 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact hwf_acc x ha
   . exact hwf x (List.mem_append_right _ (hsub.subset hl))
  have hok_u:=hok
  unfold n1 at hok_u
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,e6] at hok_u
  have hcut_full:a4 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact K7 hwf_l hnc
  rw [Fy true (w::ws)]
  unfold u4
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
    K1 hsub' hwf_acc hwf_ws hcut_full
   simp only [hnot_req,hsuf_ok,Nat.beq_refl,d3,Bool.false_eq_true,↓reduceIte]
   have hnd':((acc.reverse++ws).map E.tt).Nodup:=by
    have hsub_all:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact hnd.sublist (hsub_all.map E.tt)
   have hwf':∀ x ∈ acc.reverse++ws,b6 M pairs lanes x:=fun x hx=>by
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
   have hsum_w:c9 (w::acc).reverse=c9 acc.reverse+w.c:=by
    rw [List.reverse_cons,Ga];change c9 acc.reverse+(w.c+0)=_;omega
   have hpz_eq:Nat.sub (f4 K lanes - c9 acc.reverse) w.c =
     f4 K lanes - c9 (w::acc).reverse:=by
    rw [hsum_w];exact Nat.sub_sub _ _ _
   have hwf_wacc:∀ x ∈ (w::acc).reverse,b6 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact hwf_acc x ha
    . exact hwf_w
   have hwf_l2':∀ x ∈ l2',b6 M pairs lanes x:=fun x hx=>hwf_ws x (hsub'.subset hx)
   have hgd_pref:(f4 K lanes - c9 (w::acc).reverse)&&&f2 lanes.length =
     f2 lanes.length:=by
    apply El hK15 hL_bnd hwf_wacc hwf_l2'
    . rw [happ];exact hok_u.1.1.1.2
    . rw [happ];exact hok_u.1.1.2
   have hcut1_eq:Nat.lor (a4 true acc.reverse) w.s1=a4 true (w::acc).reverse:=by
    rw [List.reverse_cons,B0]
    change (a4 true acc.reverse)|||w.s1=(a4 true acc.reverse)|||(w.s1|||0)
    simp
   have hsuf_ok:Nat.lor (a4 true (w::acc).reverse) (a4 true ws)=2^pairs.length - 1:=by
    apply K1 hsub' hwf_wacc hwf_ws
    rw [happ];exact hcut_full
   simp only [hlen_succ,d3,↓reduceIte,q3,hpz_eq,e6,hgd_pref,Nat.beq_refl,hcut1_eq,hsuf_ok]
   have hnd':(((w::acc).reverse++ws).map E.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using hnd
   have hwf':∀ x ∈ (w::acc).reverse++ws,b6 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using hwf
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [happ];exact hreq) (by rw [happ];exact hok)
   simpa [happ] using hres
theorem Fd {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:n5 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hRoots:(k3 m60 guard binit K req M inpw).all
   (fun s=>!f1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K req:=by
 have hchk0:=hchk
 unfold n5 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e6,l7,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=l5 M target (List.range e1)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=F1 M target (List.range e1)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f0 (b9 p.1) (d1 p.1) (target&&&p.1) (p.2 - 1) 1 (f3 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=d8&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=fun p hp=>⟨(hL_chk p hp).1.2,(hL_chk p hp).2⟩
 have hwf_all:∀ w ∈ inpw,b6 M pairs lanes w:=fun w hw=>B3 (hwf_inpw w hw)
 apply N9 hchk0 hL
 intro l hl zs hzs_le hpor'
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist inpw:=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,binit - c9 l,l⟩:e3) ∈ k3 m60 guard binit K req M inpw:=by
  unfold k3
  rw [hm60,hguard,hbinit]
  have h1:=K2 hK15 hL_bnd inpw [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,hguard,hbinit] using hok_l)
  simpa [c9,a4] using h1
 have hwf_l:∀ w ∈ l,b6 M pairs lanes w:=fun w hw=>hwf_all w (hl_sub.subset hw)
 have hl_nd:(l.map E.tt).Nodup:=hnd_inpw.sublist (hl_sub.map E.tt)
 have htr':=i5 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=i9 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=A4 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=x4 hwf_l (by omega)
 have hsub_bi:=h5 lanes.length (f4 K lanes) (c9 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i7 (fun M'=>f3 M' A) lanes K 1 (binit - c9 l) l:=by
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
 have h1:=N0 (avM_fn:=fun M'=>f3 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - c9 l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨0,binit - c9 l,l⟩ hmem_gen
 change !f1 M target ngoal m60 guard K true 0 (binit - c9 l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem d0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (hchk:a2 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hRoots:(k3 m60 guard binit K req M (g2 M target lanes A)).all
   (fun s=>!f1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K req :=
 Fd (E9 hchk) hL hRoots
theorem c2 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a2 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hRoots:(k3 m60 guard binit K [] M (g2 M target lanes A)).all
   (fun s=>!f1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  N M A K :=
 D9 (d0 hchk hL hRoots)
theorem j0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (hchk:a2 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,b7 p.1 (p.2 - 1))
  (hRoots:(k3 m60 guard binit K [] M (g2 M target lanes a1)).all
   (fun s=>!f1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  b7 M K :=
 M5 (c2 hchk (fun p hp=>Eq (hL p hp)) hRoots)
abbrev x8 (cell target ngoal m60 guard k:ℕ) (s:e3):Bool :=
 !f1 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev C0 (cell target ngoal m60 guard k:ℕ) (q:Bool×e3):Bool :=
 !f1 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a6 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (k3 M60 GD BI K req M (g2 M T L A)).all (x8 M T NG M60 GD K)
theorem Fw {K m60 ngoal:ℕ} {masks:List ℕ}
  (hchk:a2 Y d8 ngoal m60 0 0 K []=true)
  (hprop:a1.all (fun x=>(Nat.land x Y==x)&&(x != 0)&&(x != Y))=true)
  (hcov:(k3 m60 0 0 K [] Y (g2 Y d8 [] a1)).all
   (fun s=>masks.any (fun m=>s.ws.map E.tt==B m))=true)
  (every:∀ m ∈ masks,Z Y (B m) K (B m)) :
  b7 Y K:=by
 have hchkA:=E9 (A:=a1) hchk
 have hchk0:=hchkA
 unfold n5 at hchkA
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e6,l7,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=l5 Y d8 (List.range e1)
 have hwf_all:∀ w ∈ g2 Y d8 [] a1,b6 Y pairs [] w :=
  fun w hw=>B3 (hwf_inpw w hw)
 apply M5
 apply D9
 apply N9 hchk0 a3
 intro l hl zs hz hp
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist (g2 Y d8 [] a1):=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,0 - c9 l,l⟩:e3) ∈
   k3 m60 0 0 K [] Y (g2 Y d8 [] a1):=by
  unfold k3
  have h1:=K2 (lanes:=[]) hK15 (fun _ h=>by cases h)
   (g2 Y d8 [] a1) [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,f2,f4] using hok_l)
  rw [hm60]
  simpa [c9,a4,f2,f4] using h1
 have h:=List.all_eq_true.mp hcov ⟨0,0 - c9 l,l⟩ hmem_gen
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Ee hprop (every m hm) zs hz hp
abbrev ac:=[(27917289114,7),(29444014107,8),(28991031003,8),(27917287450,5),(10737418890,5),(150995529,5),(167772810,5),(419432025,6),(318768339,6),(419430425,5),(19327354002,5),(436209306,6),(29444014107,9)]
abbrev ad:=[(53700201650,9)]
abbrev ae:=[(29444014107,9)]
abbrev af:=[(27924104858,9)]
abbrev ag:=B 4094
abbrev ah:=B 4079
abbrev ai:=B 4093
abbrev aj:=B 4063
abbrev ak:=B 2046
abbrev al:=B 2047
abbrev an:=B 3966
abbrev ao:=B 3071
abbrev ap:=B 3967
abbrev aq:=B 3582
abbrev ar:=B 3070
abbrev au:=B 4030
abbrev aw:=B 4091
abbrev ax:=B 3583
abbrev ay:=B 3838
abbrev az:=B 3839
abbrev aA:=B 3831
abbrev aB:=B 4031
abbrev aC:=B 4087
abbrev aD:=B 4023
abbrev aE:=B 3999
abbrev aF:=B 3575
abbrev aG:=B 3567
abbrev aH:=B 3551
abbrev aI:=B 2039
abbrev aJ:=B 2031
abbrev aK:=B 2015
abbrev aL:=B 3581
abbrev aM:=B 3067
abbrev aN:=B 3066
abbrev aO:=B 2045
abbrev aP:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev aQ:=0xfffffffffffffffffffffffff
abbrev aR:=63265312442
abbrev aS:=8726282760
abbrev aT:=17452565520
abbrev aU:=67645734912
abbrev aV:=0x7fffffffffffffff
abbrev aW:=1090785345
abbrev aX:=34905131040
abbrev aY:=0x820820820820820820820820820820820820
abbrev aZ:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev bc:=0x7ffffffffffffffffffffffff
abbrev bd:=2181570690
abbrev be:=45906657464
abbrev bf:=17358654978
abbrev bg:=1056964608
abbrev bh:=29444015835
abbrev bi:=4363141380
abbrev bj:=59992968695
abbrev bk:=0x7ffffffff
abbrev bl:=63265308730
abbrev bn:=33814216735
abbrev bo:=0xffffffffffffffff
abbrev bp:=851971200
abbrev bq:=54525955200
abbrev br:=54539062400
abbrev bs:=0x20820820820
abbrev bt:=55629840435
abbrev bu:=53700201650
abbrev bv:=29444014107
abbrev bw:=16515072
abbrev bx:=0x20820820820820820820820
abbrev bz:=0x820820820820
abbrev bA:=687865897
abbrev bB:=53687091250
abbrev bC:=0x20820820820820820820
abbrev bD:=37077649536
abbrev bE:=27924104858
abbrev bF:=988286650
abbrev bG:=53700198450
abbrev bH:=45990789308
abbrev bI:=37400608948
abbrev bJ:=36507224226
abbrev bK:=22592359747
abbrev bL:=20719861779
abbrev bM:=18421384771
abbrev bN:=11022631064
abbrev bO:=436209306
abbrev bP:=53687094450
abbrev bQ:=30541873180
abbrev bR:=27917287450
abbrev bS:=22728687427
abbrev bT:=0x820820820820820820820
abbrev bU:=0x820820
abbrev bV:=61083746304
abbrev bW:=22720282627
abbrev bX:=16357785615
abbrev bY:=11093934108
abbrev bZ:=0x820820820
abbrev ca:=579340416
abbrev cb:=0x24b6536d77557166126940590dd15b11c01809a0c53d1863
abbrev cc:=0xfffff
abbrev cd:=0x18700b48960a7863087930577956567d235401915d05b15c8d845a8c11050038804027cd89178f8d084c78e85f81e
abbrev ce:=306709632
abbrev cf:=61083749888
abbrev cg:=28353496730
abbrev ch:=16357786575
abbrev ci:=0x7076cb74964a6066886537576d571661269489985d8db7dc79881a7c18c584388478080288d8518cf7d078c80e
abbrev cj:=0x3414453c3404300382
abbrev ck:=0x5915d0db11c01809a
abbrev cl:=0x7c778b8c988a8468080530171551160d209461d61b7c18457838848c08027cd7918cf89084c80e8637a1
abbrev cm:=61083746360
abbrev cn:=55629843699
abbrev co:=54539059200
abbrev cp:=45801802410
abbrev cq:=37333499952
abbrev cr:=28353496704
abbrev cs:=27924103194
abbrev ct:=18296340483
abbrev cu:=11995709451
abbrev cv:=0xfffffffffffffff
abbrev cw:=63265312384
abbrev cx:=63250104378
abbrev cy:=56922210357
abbrev cz:=54774202419
abbrev cA:=54760836339
abbrev cB:=52626194481
abbrev cC:=46892321515
abbrev cD:=40802191782
abbrev cE:=0x8477cb8c988a7868085535576d96dd8c18457c38847808027cd8d184f89078c80e85f863
abbrev cF:=0x58754b5c94ca48650889985d8db7dc79881a7c18c584388478080288d8518cf7d078c80e
abbrev cG:=687868521
abbrev cH:=419430425
abbrev cI:=0x20820820820820
abbrev cJ:=13110450
abbrev cK:=704645802
abbrev cL:=40802189350
abbrev cM:=27924104832
abbrev cN:=26172456984
abbrev cO:=167772810
abbrev cP:=0x18700b60978a4863084930576557d63546190dd85c3da0018c444230d81079f
abbrev cQ:=5768598
abbrev cR:=0x24b5570590dd15b11c01809a3d1863
abbrev cS:=0x208e49238e4924921862
abbrev cT:=0xffffffff
abbrev cU:=0x20820820
abbrev cV:=0x20820
abbrev cW:=61069066240
abbrev cX:=52357496832
abbrev cY:=38177341475
abbrev cZ:=29444126400
abbrev da:=27917289114
abbrev db:=26178748416
abbrev dc:=25776095256
abbrev dd:=0x24b5576dd0c53d1863
abbrev de:=0x24b2896536d77157566126940590dd11b15c01809a3d140f8638a1
abbrev df:=0xc704b14910a0060885535571590dd05b11c01809a3cd3d185f863
abbrev dg:=988286592
abbrev dh:=721423083
abbrev di:=553648168
abbrev dj:=460064475
abbrev dk:=184550091
abbrev dl:=0x18a49661c7c18c58437848808027cd8d184f89078c80e7a2
abbrev dm:=0x7ffffffffffffffffffffff
abbrev dn:=63265550010
abbrev dp:=55848206388
abbrev dq:=53448278016
abbrev dr:=45906657336
abbrev ds:=30072111132
abbrev dt:=27262976025
abbrev du:=17358651394
abbrev dv:=11995710155
abbrev dw:=0xfffffffff
abbrev dx:=0x64b4c904a3467c86d70d63d285415c4588da40088278e
abbrev dy:=0x48700b60978a3080576557d63540dd85c3da8c4442810
abbrev dz:=0x3ffff
abbrev dA:=688033833
abbrev dB:=318768339
abbrev dC:=0x28b18959749505911d01b15c0d809a41130f8a37a1
abbrev dD:=0x1872894935957998dd89b85c7d881a00110330d40f
abbrev dE:=8929673244
abbrev dF:=62292230202
abbrev dG:=61069069824
abbrev dH:=55616471091
abbrev dI:=38168166435
abbrev dJ:=37333500080
abbrev dK:=33294125023
abbrev dL:=29451093696
abbrev dM:=12586032
abbrev dN:=10737418890
abbrev dO:=0x9e89e79a89e89e8a289a88e59249669a18a2
abbrev dP:=0x7fffffffffffffffffffffffffffffffffff
abbrev dQ:=869010675
abbrev dR:=809500800
abbrev dS:=6817434
abbrev dT:=587204835
abbrev dU:=570427554
abbrev dV:=1573254
abbrev dW:=134217729
abbrev dX:=9814671936
abbrev dY:=3271557123
abbrev dZ:=50331843
abbrev ea:=12848241
abbrev eb:=0x18949505915d01b11c0d809a30f7a1
abbrev ec:=0xc22483ce6126536d4695716757860
abbrev ed:=973082240
abbrev ee:=971243577
abbrev ef:=954207744
abbrev eg:=596377635
abbrev eh:=587202595
abbrev ei:=150995529
abbrev ej:=64340627195
abbrev ek:=63265549952
abbrev el:=63250108090
abbrev em:=62159585337
abbrev en:=57996217782
abbrev eo:=54774205683
abbrev ep:=54525952050
abbrev er:=51552190512
abbrev es:=46892318763
abbrev et:=45906657408
abbrev eu:=43759173688
abbrev ev:=38177343680
abbrev ew:=37312528512
abbrev ex:=36511416496
abbrev ey:=36511416368
abbrev ez:=34363932724
abbrev eA:=32723437470
abbrev eB:=32723435550
abbrev eC:=31632654365
abbrev eD:=30541874972
abbrev eE:=28991031003
abbrev eF:=28353495066
abbrev eG:=27269529600
abbrev eH:=26172458496
abbrev eI:=24702091287
abbrev eJ:=22558277633
abbrev eK:=21612199936
abbrev eL:=20724842496
abbrev eM:=18296343619
abbrev eN:=17358654976
abbrev eO:=17324572672
abbrev eP:=17213426688
abbrev eQ:=16357848000
abbrev eR:=15032385550
abbrev eS:=14180155405
abbrev eT:=11995710144
abbrev eU:=6444023814
abbrev eV:=1005326075
abbrev eW:=0xffffffffffffffffffffffff
abbrev eX:=0x208a38a3
abbrev eY:=0x278e59e79a69a69a2924862
abbrev eZ:=0x209a58e39249249248a28a2
abbrev fa:=809500856
abbrev fb:=715653162
abbrev fc:=511182750
abbrev fd:=272629888
abbrev fe:=238551054
abbrev ff:=221511693
abbrev fg:=218103821
abbrev fh:=204472332
abbrev fj:=178785794
abbrev fk:=134220353
abbrev fl:=0x9a58e39249249248a28a2
abbrev fm:=8915106
abbrev fo:=0x278e49659668628a28e4
abbrev fp:=0x218e49238e4924921862
lemma c4:a1.all (fun x=>(Nat.land x Y==x)&&(x != 0)&&(x != Y))=true:=by decide +kernel
lemma c7:a1.Nodup:=by decide +kernel
abbrev Dh:List (ℕ×ℕ):=[]
abbrev Di:List (ℕ×ℕ):=[]
abbrev Dj:=[(ce,5),(ca,5)]
abbrev Dk:=[(bO,7),(dS,7),(cJ,7),(cK,7),(bp,7),(dU,5)]
abbrev Bi:List (ℕ×ℕ):=[]
abbrev Bj:=[(eT,7),(cM,7),(eG,6),(eL,6),(323749056,6)]
abbrev Bk:List (ℕ×ℕ):=[]
abbrev Bl:=[(bL,7),(bR,5),(cu,6)]
abbrev Bm:List (ℕ×ℕ):=[]
abbrev Bn:List (ℕ×ℕ):=[]
abbrev Bo:=[(dt,7),(44711280640,5),(cW,5),(bA,5)]
abbrev Bp:=[(bV,7),(cs,7),(bG,7),(co,7),(cx,8),(db,5)]
abbrev Bq:List (ℕ×ℕ):=[]
abbrev Br:=[(bG,7),(bP,7),(fm,5)]
abbrev Bs:=af
abbrev Bt:=af
abbrev Bu:=[(cg,9)]
abbrev Bv:=af
abbrev Bw:=[(bF,10)]
abbrev Bx:List (ℕ×ℕ):=[]
abbrev By:=[(co,6),(bq,6),(53700201600,6),(bp,6)]
abbrev Bz:List (ℕ×ℕ):=[]
abbrev Ca:=[(bA,4)]
abbrev R7:List (ℕ×ℕ):=[]
abbrev Cb:=[(bV,6),(dG,5),(ef,4)]
abbrev Q5:List (ℕ×ℕ):=[]
abbrev Y1:=[(br,8),(bV,6),(cr,6),(cM,6),(cf,7),(db,4),(cM,7)]
abbrev Y2:=[(br,8),(bV,6),(cr,6),(cM,6),(cf,7),(db,4)]
abbrev Cc:List (ℕ×ℕ):=[]
abbrev Cd:=[(cK,6)]
abbrev Ce:=[(cg,8),(bE,8),(cw,9),(cW,5),(dc,5),(bO,6),(cf,7),(cp,7),(cr,6)]
abbrev Cf:=ad
abbrev Cg:=ad
abbrev Ch:=[(br,9)]
abbrev Ci:=[(br,9)]
abbrev Cj:=[(bF,10)]
abbrev Ck:=[(bR,5),(bB,5)]
abbrev Cl:List (ℕ×ℕ):=[]
abbrev Cm:=[(bV,6),(60144222264,5)]
abbrev X9:=[(bR,5),(bB,5),(dF,7),(cm,7),(bG,7)]
abbrev Y0:=[(bR,5),(bB,5),(dF,7),(cm,7)]
abbrev Q6:=[(cg,8),(bP,6),(bq,6),(cK,6),(cx,7),(cp,7),(3250,4),(ep,5)]
abbrev Q7:=[(bp,6)]
abbrev Q8:=[(bu,8),(br,8),(bl,9),(el,9),(cX,5),(bJ,5),(bD,5),(715655850,7)]
abbrev Q9:=[(bG,7)]
abbrev R0:=[(bl,10),(cf,8),(cg,8),(bu,8),(bO,6),(cJ,6),(bp,6)]
abbrev R1:=[(cu,7),(38168166400,5),(bA,5)]
abbrev R2:List (ℕ×ℕ):=[]
abbrev R3:=[(bF,10),(bE,8),(br,8),(cp,8),(bB,5),(co,6)]
abbrev R4:=[(bl,10)]
abbrev R5:=[(da,7),(bP,7),(bl,9),(dN,5),(cO,5),(bO,6),(cJ,6)]
abbrev R6:=[(cr,7),(bq,7),(cW,5),(54525952000,5),(bD,5),(dg,7),(bO,6)]
abbrev X3:=[(cg,8),(bE,8),(bu,8),(br,8),(bV,6),(cs,6),(co,6),(bq,6),(cJ,6),(cK,6),(cf,7),(cp,7),(dG,5),(fb,4),(bF,10)]
abbrev X4:=[(cg,8),(bE,8),(bu,8),(br,8),(bV,6),(cs,6),(co,6),(bq,6),(cJ,6),(cK,6),(cf,7),(cp,7),(dG,5),(fb,4)]
abbrev R8:List (ℕ×ℕ):=[]
abbrev R9:=[(dT,7),(cK,7),(dZ,5),(cO,5),(2795,5),(721423040,5)]
abbrev S0:=[(dX,5),(dY,5),(3271557312,4)]
abbrev X5:=[(bL,7),(eF,7),(dv,8),(dX,5),(dY,5),(bR,5),(cN,5),(eH,5),(cr,6),(eT,7),(cu,7)]
abbrev X6:=[(bL,7),(eF,7),(dv,8),(dX,5),(dY,5),(bR,5),(cN,5),(eH,5),(cr,6)]
abbrev S1:List (ℕ×ℕ):=[]
abbrev S2:=[(cL,5),(2470,5),(bJ,5)]
abbrev S3:=[(bP,8),(cD,8),(23628087318,7),(cQ,7),(bB,5),(eU,5),(2470,5)]
abbrev S4:=[(cX,4)]
abbrev S5:=[(ds,6),(30534533148,5)]
abbrev S6:=[(bA,5)]
abbrev S7:=[(dp,6),(cB,5)]
abbrev S8:List (ℕ×ℕ):=[]
abbrev S9:=[(bG,7),(dH,8),(bB,5),(37580963875,4),(eh,4),(dI,6),(er,5)]
abbrev T0:=[(eh,4)]
abbrev T1:=[(fm,5),(eg,5),(dT,6),(ea,5)]
abbrev T2:=[(bu,9),(bt,10),(bG,7),(bP,7),(dQ,9),(bB,5),(er,5),(bJ,5),(2275,5),(fm,5),(eh,4),(3250,4),(dI,6),(dH,8),(dU,4)]
abbrev T3:=[(cn,12)]
abbrev T4:=[(cO,5)]
abbrev T5:=[(dk,8),(bv,9),(eE,8),(cH,5),(ei,5),(bL,6),(dB,6)]
abbrev T6:=[(bh,11)]
abbrev T7:=[(cN,5),(dc,5),(13086228492,5),(fh,4)]
abbrev T8:=[(bQ,9)]
abbrev T9:=[(bQ,9)]
abbrev U0:=[(cO,5),(dS,6),(6293016,4),(fh,4)]
abbrev U1:=[(bE,9),(15267267470,9),(eD,10),(eB,10),(fc,9),(cN,5),(bO,6),(dS,6)]
abbrev U2:=[(425984025,6)]
abbrev U3:=[(dt,7),(bQ,8),(494141469,8),(dc,5)]
abbrev U4:=[(cs,7),(da,7),(ds,6),(cQ,6),(26850099225,6),(1235,5),(dS,6)]
abbrev U5:=[(cH,5),(153354249,5),(dZ,5),(dB,6),(bO,6),(460064448,7)]
abbrev U6:=[(bO,6),(cJ,6)]
abbrev U7:=[(ee,8),(dj,9),(bF,9),(cH,5),(1235,5),(bO,6),(cJ,6),(452986587,8)]
abbrev U8:=[(ek,11)]
abbrev U9:=[(cD,7),(25087967255,9),(391906775,9),(dV,5),(dp,6),(eU,5),(cL,5)]
abbrev V0:List (ℕ×ℕ):=[]
abbrev V1:=[(fg,4)]
abbrev V2:=[(ff,6)]
abbrev V3:List (ℕ×ℕ):=[]
abbrev V4:=[(cz,8),(cA,8),(13372659,7),(ea,5)]
abbrev V5:=[(eo,10)]
abbrev V6:=[(59070221815,11)]
abbrev V7:=ad
abbrev V8:=[(bP,8)]
abbrev V9:=[(41875933671,9)]
abbrev W0:=[(cB,5)]
abbrev X8:=[(bB,5),(bL,6),(cB,5),(cY,6),(cz,8)]
abbrev Y4:=[(bB,5),(bL,6),(cB,5),(cY,6),(dH,8)]
abbrev Y7:=[(eL,6),(bL,7),(co,6),(bB,5),(ep,5),(cX,4),(cB,5),(cY,6)]
abbrev Y8:=[(bB,5),(bL,6),(cB,5),(cY,6)]
abbrev W1:=[(cD,7),(cA,8),(bt,9),(bB,5),(dp,6),(dB,6),(cJ,6),(eI,7)]
abbrev W2:=[(bV,7)]
abbrev W3:=[(bv,9),(31632773120,10),(dK,11),(eV,11),(dn,11),(bj,12),(53700403200,7),(bQ,8),(27924211328,8),(cx,8),(bF,9),(bl,10),(bO,6)]
abbrev X7:=ac
abbrev Y3:=ac
abbrev Y5:=[(da,7),(bv,8),(eE,8),(bR,5),(dN,5),(ei,5),(cO,5),(419432025,6),(dB,6),(cH,5),(19327354002,5),(bO,6),(dk,8)]
abbrev Y6:=[(da,7),(bv,8),(bR,5),(dN,5),(ei,5),(cO,5),(dB,6),(cH,5),(bO,6)]
abbrev Jx:=[(ch,10)]
abbrev W4:=[(bX,9)]
abbrev W5:=ae
abbrev W6:=ae
abbrev W7:=[(bX,9)]
abbrev W8:=ae
abbrev W9:=[(bX,8),(bQ,8),(bv,8),(eR,5),(bR,5),(cH,5),(eI,7),(ds,6)]
abbrev X0:=[(38168168640,7)]
abbrev X1:=[(bn,11),(dn,11),(59993193920,12),(40802347392,7),(da,7),(30541987840,8),(dj,9),(63265546240,9),(15036113792,8),(eQ,10),(cH,5),(cy,7),(eR,5),(dV,5),(dA,5),(ds,6),(bB,5),(dp,6),(2622090,5),(13372659,7),(bO,6),(cQ,6),(218157056,5),(234881934,6)]
abbrev X2:=[(dh,9)]
lemma a8:((((((((((O (U cb) bO bp ai ai)&&(O (U cR) dS bp ai ai))&&(O (U ck) cJ bp ai ai))&&(O (U de) cK bp ai ai))&&((((O (U de) dU ce ai ai)&&(O (U dx) bF bF ap ai))&&(c3 bF 9 13 (B 3959)))&&((B 3959).all (fun a=>ap.contains a))))&&((((O (U 0x60718b48978a0063086d34978560d23d461d7dc05835a0058c44427cd79184f8908cc88e822) eT bp aB ai)&&(O (U cF) cM bp aC ai))&&(O (U 0x84778b7c988a8c68085534976d961d7c18c584388478080284d7917cf8908cc80e) eG bp a1 a1))&&(O (U 0x34f65b7e10431c94d535165d7e30451cb4d734e65a7e00421c84d4) eL eG a1 a1)))&&((((O (U 0x18b18949749561d61b00500331130f7a37a1) 323749056 bp a1 a1)&&(aD.all (fun a=>aB.contains a)))&&(aD.all (fun a=>aC.contains a)))&&(O (U 0x20651269808038c81e) 32723437440 dL aA aD)))&&(((((((c3 32723437440 9 13 aA)&&(O (U 0x7c704b7c964a4c634879301779561631489911d89b41a8c18c344284d8d17cf89078c7ce81f) bL bp ap ai))&&(O (U 0x1071530df08d01988b0c58d786381179d28810289426028e19a58985588f49b40a31c306792) bR bJ ag ap))&&(O (U 0x20b20920651751551205909d15b11c0d801a00508339138f38c82382181e) cQ bp a1 a1))&&((((O (U 0x8007817c28838448c56866076487096ca74b64c68d60e6cf7107517d28137948558968d771b8a1) cu cQ a1 a1)&&(an.all (fun a=>ap.contains a)))&&(an.all (fun a=>ag.contains a)))&&(O (U 0x5470cb6c984a6c63c84930176157966d23146d905d7dc35a0010038c444230d30f81079f7a1) br bv aI an)))&&((((c3 br 8 13 aI)&&(c3 dL 9 13 aD))&&(O (U 0x5c774b1498ca74644849361701579675231475905b7dc35a0010058443c230d31181079f7a3) bE bv aF an))&&(c3 bE 8 13 aF)))&&((((O (U 0x5875cb5494ca4865088998dd85b7dc79881a7c18c584388478080240d89f) bG bq aj ah)&&(O (U 0x85f85e6826c174570464060368e60d7517106cc64f553552247246) bV bG aj aj))&&(O (U 0x86385e0c50c03d13cc5575526dd6d824b246) cs bG aj aj))&&(O (U 0x6826417457046006c368e64d75171060c6cf) co bG aj aj))))&&(((((((O (U 0x84788b7c978a8c68087d37978558d68928146d971d61c8418c57c38847808023cd4113108a37a2) dt bq ah ah)&&(O (U 0x7c18c58438847808027cd8d184f89078c80e) 44711280640 bA ah ah))&&(O (U dl) cW bA ah ah))&&(O (U dD) cx em aj ah))&&((((O (U cE) db ce aj ai)&&(O (U dy) bl bl ao aj))&&(c3 bl 9 13 (B 3063)))&&((B 3063).all (fun a=>ao.contains a))))&&((((O (U ck) bP bq ag ah)&&(O (U 0x14704b0c910a0060885d305915d0db11c01809a14144d8df) fm ca ag ai))&&(ak.all (fun a=>ag.contains a)))&&(O (U 0x58754b5c94ca4865087196dd8818458c37c478080240d3d1) bE bu aH ak)))&&((((O (U dd) bE bu aq ak)&&(O (U 0x7475cb1498ca5c644861349701579631461d05b7dc35a0058443c23118107a3) cg bv aG an))&&(aL.all (fun a=>ai.contains a)))&&(O (U 0x5875cb5494ca4865088998dd85b7dc79881a10140d) co bq a1 a1))))&&(((((((O (U 0x5875cb5494ca4865088998dd85b7dc79881a7c18c584388478080288d8d184f7d078c80e) 53700201600 bp a1 a1)&&(O (U cb) cg br a1 a1))&&(O (U cR) bE br a1 a1))&&(O (U 0x5875cb4c954a4865085535958998dd7db85c79881a10110340d40f85f8a1) bV bq a1 a1))&&((((O (U ci) cr bp a1 a1)&&(O (U cF) cM bp a1 a1))&&(O (U dl) dG cG a1 a1))&&(O (U cE) db ce a1 a1)))&&((((a1.all (fun a=>a==bw||aC.contains a))&&([bw].all (fun r=>(bw::[]).contains r)))&&(O (U 0x8476cb54a0c63c87d36578557d605235489971d85b7dc11841a78110578430280d4118108df) cW bD ax ai))&&(O (U 0x4b4c964a7c63480531571557568d24540590dd15b15c8583da1058804027cd8918cf85078c78e8638a181e) dc bA ax ah)))&&((((O (U ec) bO cQ a1 a1)&&(O (U 0xc21442482ca3ce4506126536d46957567178608e2) cK cQ a1 a1))&&(ax.all (fun a=>a==4032||aL.contains a)))&&([63,4032,bw,bg,aU].all (fun r=>(4032::[63,bw,bg,aU]).contains r)))))=true:=by decide +kernel
lemma b8:((((((((((ax.all (fun a=>a==bw||aF.contains a))&&([63,bw,bg,aU].all (fun r=>(bw::[63,bg,aU]).contains r)))&&(ax.all (fun a=>a==bg||aG.contains a)))&&([63,bg,aU].all (fun r=>(bg::[63,aU]).contains r)))&&((((ax.all (fun a=>a==63||aq.contains a))&&([63,aU].all (fun r=>(63::[aU]).contains r)))&&(ax.all (fun a=>a==aU||aH.contains a)))&&([aU].all (fun r=>(aU::[]).contains r))))&&((((O (U 0x5875cb5494ca4865087198818c58437c478080240d) bu bu aK ak)&&(O (U ck) br bu aJ ak))&&(aO.all (fun a=>ai.contains a)))&&(O (U ck) bu br a1 a1)))&&((((O (U 0x24718a5534960d915d05b01c11809a8418c57c378488080284d8d17cf79088c80e) bB bA ag ah)&&(O (U 0x4b7c964a4c634801779561631411d89b41a8c34427cd8d184f89078c84e821) 60144222264 dA a1 a1))&&(ag.all (fun a=>a==aX||ak.contains a)))&&([aX].all (fun r=>(aX::[]).contains r))))&&(((((((O (U dy) bl bl al ag)&&(O (U ck) bP bq a1 a1))&&(O (U cP) cx cm a1 a1))&&(O (U 0x4cb64904a3467c87551564528d405915d71b11c41889a1033c084240f78e8a1) 3250 ce a1 a1))&&((((O (U 0x24728918a5535954968598dd89b79c7d881a8818c57837c484080278d8d17cf85088c80e) ep dA a1 a1)&&(O (U 0x7472c11538df5cd45944b74545775168868269468e6c96c36d56cf70a70471671060660061260c) bD bJ al ap))&&(O (U 0x7984868dd5cb81a50889940d10158771f29385b549) cX bD al al))&&(O (U 0x1472c15d38df44d7590880c910a006) bJ bJ al ap)))&&((((O (U dx) 715655850 dg al ah)&&(al.all (fun a=>a==4032||aO.contains a)))&&([63,4032,bw,bg,aU,aS].all (fun r=>(4032::[63,bw,bg,aU,aS]).contains r)))&&(al.all (fun a=>a==bw||aI.contains a))))&&(((([63,bw,bg,aU,aS].all (fun r=>(bw::[63,bg,aU,aS]).contains r))&&(al.all (fun a=>a==bg||aJ.contains a)))&&([63,bg,aU,aS].all (fun r=>(bg::[63,aU,aS]).contains r)))&&(al.all (fun a=>a==63||ak.contains a)))))&&((((((([63,aU,aS].all (fun r=>(63::[aU,aS]).contains r))&&(al.all (fun a=>a==aU||aK.contains a)))&&([aU,aS].all (fun r=>(aU::[aS]).contains r)))&&(O (U 0x12059f72329e4211425c17457042c044374e50d69171020c74f6945536d77162527556da7591d82c824724b) cf cz ao aj))&&((((O (U ck) cJ bp a1 a1)&&(O (U 0x60764b7496ca7066880130571550d61120947997dd8db85c89881a8418857837c48c08027cd8d184f89078c80e79f7a37a17a2) cu bp ah ai))&&(O (U 0x2475536d98418c57c38847808027cd8d184f89078c80e85f) 38168166400 bA ah ah))&&(O (U 0x70788b10958a5864086137970154963147dd05b61c35a8450043c28113107a2) cp es ap ah)))&&((((O (U 0x2881025948a040e71a2891035958a140f71b) bB cL ap ap)&&(O (U cR) da bq ag ah))&&(O (U df) dN bD ag ai))&&(O (U 0x8704b1490ca10600851351751551651201909d05b15c0d811a10100508338d39138f39038c81f82382182281e) dV ca ag ai)))&&((((O (U ec) cO dV ag ag)&&(O (U ci) cr bp ah ai))&&(O (U 0x24718a5534966d961c8418c57c37848808027cd8d184f89078c80e85f7a2) 54525952000 bA ah ah))&&(O (U 0x74764b6c970a6066885d314144d8df) bD bD ah ai))))&&(((((((O (U 0x58754b5c94ca48650889985d8db7dc79881a7c18c584388478080240d3d189f863) cs bq a1 a1)&&(O (U 0x58754b4c95ca4865087136d76557566126941190dd05b15c01809a40d3d140f89f8638a1) fb ef a1 a1))&&(a1.all (fun a=>a==4032||ai.contains a)))&&([63,4032,bg,aU,bd,aS,aT,aX].all (fun r=>(4032::[63,bg,aU,bd,aS,aT,aX]).contains r)))&&((((a1.all (fun a=>a==bg||ah.contains a))&&([63,bg,aU,bd,aS,aT,aX].all (fun r=>(bg::[63,aU,bd,aS,aT,aX]).contains r)))&&(a1.all (fun a=>a==63||ag.contains a)))&&([63,aU,bd,aS,aT,aX].all (fun r=>(63::[aU,bd,aS,aT,aX]).contains r))))&&((((a1.all (fun a=>a==aU||aj.contains a))&&([aU,bd,aS,aT,aX].all (fun r=>(aU::[bd,aS,aT,aX]).contains r)))&&(a1.all (fun a=>a==bd||ap.contains a)))&&([bd,aS,aT,aX].all (fun r=>(bd::[aS,aT,aX]).contains r))))&&((((a1.all (fun a=>a==aT||ao.contains a))&&([aS,aT,aX].all (fun r=>(aT::[aS,aX]).contains r)))&&(a1.all (fun a=>a==aX||al.contains a)))&&([aS,aX].all (fun r=>(aX::[aS]).contains r)))))=true:=by decide +kernel
lemma b3:((((((((((a1.all (fun a=>a==aS||ax.contains a))&&([aS].all (fun r=>(aS::[]).contains r)))&&(c3 aR 10 13 aC))&&(O (U 0x18b18a0530170d515611209461d61c1050043113107a37a2) dT bp ai ai))&&((((O (U 0x18b18918a0530171550d611209461d61b61c10500331130f3107a37a17a2) dZ ca ai ai)&&(O (U cb) cO ca ai ai))&&(O (U 0x18918a49549605915d01b0dc11809a10300430f3107a17a2) 2795 ed ai ai))&&(O (U 0x18a49661c0043107a2) 721423040 ed ai ai)))&&((((c3 dh 8 13 (B 3965))&&((B 3965).all (fun a=>ai.contains a)))&&(O (U cl) bL bp aj ai))&&(O (U 0x7076cb74964a6066886537576d571661269489985d8db7dc79881a7c18c584388478080240d3d189f863) eF bq aj ah)))&&((((O (U 0x84778b7c98ca8868087d38978557968d28146d961d61c8418c57c38847808027cd79184f8d088c80e85f8a37a2) dX ca aj ai)&&(O (U 0x8007817c28438848c56866076486c970a74b64c68d60e6cf7107517d28137948558968d7) dY dV aj ag))&&(O (U 0x60774b6c964a7066887137576d56166526947998dd85b7dc89881a7818c58437c488080288d8d184f7907cc80e) 3271557312 ce a1 a1))&&(O (U 0x2c724b28918a5d35575954968d985d89b79c7d881a1410c510300484d89178f7d08cc80e89f7a38a17a2) bR bA aj ah)))&&(((((((O (U 0x84788b7c98ca7868087d38d78558967928146d971d8418857c38c47808023cd411) cN bD aj ai)&&(O (U 0x84788b7c98ca7868087d38d78558967928146d971d8418857c38c47808027cd8d184f89078c80e85f8a3) eH ca aj ai))&&(O (U 0x9a09839d51c81b21906021e3634e27e11df0c20403c55441c324124e1cc1d149020f18d2461cb5ca5545525574d5) 15267267456 cu az ah))&&(O (U 0x30218e00861a4947a018401030a61c4967a23c124d0c76d955385f00531118b61d4977a330018c24324f) cu 15267267456 aB az))&&((((aE.all (fun a=>aj.contains a))&&(aE.all (fun a=>aB.contains a)))&&(aj.all (fun a=>a==aW||aE.contains a)))&&([aW].all (fun r=>(aW::[]).contains r))))&&((((O (U 0x60748b00978a3087531558d645405b7dc35a8443c27cd8d184f89078c88e822) ch bh az aj)&&(c3 ch 9 13 (B 3837)))&&((B 3837).all (fun a=>az.contains a)))&&(c3 dh 8 13 aO)))&&((((c3 dh 8 13 (B 4029))&&((B 4029).all (fun a=>ai.contains a)))&&(c3 dh 8 13 aL))&&(c3 bF 9 13 (B 3069)))))&&((((((((B 3069).all (fun a=>ai.contains a))&&(c3 bF 9 13 ai))&&(O (U 0x8a010240e59471a288) bP cD an an))&&(O (U 0x7c74cb7c904a64634881351735509669239489909d05b11c11841a8c138580338408044284d8517cf8108cc7ce79f8238a1) 23628087318 bp ap ai))&&((((O (U 0x4cb64904a3467c87d351769509639281405909d71b11c41889a7c18050838044408c27cd89180f8d080c84e86381e) cQ bp ap ai)&&(O (U 0x8704b1490ca1060085135175155165128197dd8db85c89879a00108500308478d8117cf8d084c88e89f7a3821) eU ca ag ai))&&(c3 en 10 13 (B 3962)))&&((B 3962).all (fun a=>an.contains a))))&&((((O (U 0x64b4c904a7c63486d70d68523d415c8d845a8804027cd8d184f89078c78e81e) cX bA a1 a1)&&(O (U 0x24b2065575120590dd15b11c09801a3d138c86381e) ds dq ag ah))&&(O (U 0x4b6494ca7c63480531577551568d24540dd0dc8583da10588040241180c8a3) 30534533148 dA a1 a1))&&(O (U 0x24754b8496ca3c60c83d34977956163120146d961d89b41811a7813058c34044403028cd80f38c85f82381e) dH bQ al ag)))&&((((O (U cd) cB cG al ah)&&(O (U 0x20651205915d0db11c09801a38c81e) dp dq ag ah))&&(O (U cd) cB cG a1 a1))&&(O (U 0x2476cb3c984a5460c83d36573557d63d205485971d41b89c7d811a4018854438c484088244d8d138f81080c88e8df8217a2) cY cy al ag))))&&(((((((O (U 0x18700b48978a6063086130576157d66523540dd61b85c3da0010038c444278d8d17cf89084c88e85f7a1822) 37580963875 dM ak ak)&&(O (U 0x4b4c964a3467c83530174956163127943590dd31b31c3d885a0030044408c231088e7a17a2) eh dM ak ak))&&(O (U 0x2476cb54984a0c63c85536577d60523546d98dc15845a8418c57c38848804023cd81080c7a2) dI dq al ah))&&(O (U 0x4b4c964a7c63480d76d68523d405915d0db15c8d845a1058804027cd89184f8d078c78e81e) er bA al ah))&&((((ak.all (fun a=>al.contains a))&&(O (U 0x6806416026c37447052062ca38c4506126536946d571675769875c81e8e2) dT cQ a1 a1))&&(O (U 0x4b64934a4c67c801761531679435911d71b41c31889a1034448c240f84e8a1) ea eg ak ak))&&(O (U 0x1475c974a4468c801345749561631279405915d01b05c3587da0c14453030043c08423cd31088e85f7a17a2) 2275 ca al ai)))&&((((O (U 0x7c77cb4c904a64634889305759511671241481935d41b09c69839a8c17c58c37c434044284d8917cf8d08cc7ce79f8238a1) 23622320150 ce a1 a1)&&(O (U 0x601df1e366235e4e11422c11c57444405c31ce20d2d16901cc50f7542936577166927152da19921d61c1d82db18824728b) dU 23622320150 a1 a1))&&(O (U 0x7c704b7c964a4c634879301779561631489911d89b41a8010853434043003828cd39180f85f) bn cn ay ak))&&(c3 bn 11 13 (B 3834))))&&(((((B 3834).all (fun a=>ay.contains a))&&(c3 bj 12 13 (B 2042)))&&((B 2042).all (fun a=>ak.contains a)))&&(O (U 0x60774b6c970a64668849300130d79f) dk dk au an))))=true:=by decide +kernel
lemma a7:((((((((((O (U dD) bv bv au an)&&(O (U 0xa011f16306201e0e140d2142932d71d619225521a1d92dd29c19825b287) cA cz ag aj))&&(O (U dd) eE cA ag ag))&&(O (U dC) cH bA ag ah))&&((((O (U 0x400c26466076c868970a74b34c3ce6126536946d57167576586da7de860) ei dV ag ag)&&(O (U cl) bL bp a1 a1))&&(O (U 0x18b1890530171551160d209461d61b0c500331130f7a37a1) dB bp a1 a1))&&(au.all (fun a=>ag.contains a))))&&((((c3 ej 11 13 (B 4026))&&((B 4026).all (fun a=>au.contains a)))&&(O (U 0x24b20a2066536d775569671261461c6980c50840803d139038c86382281e) 15267267470 bu aq ak))&&(O (U 0x8476c12530df54d3d988b70529712359141d0c83c28546e024e55a10940389572128f59b58a88441642271078660079261e60c) cN bJ ax ap)))&&((((O (U 0x4b6494ca7c63480531577551568d24540dd0dc8583da3410853c344480038239088c823822) 13086228492 bA ax ah)&&(O (U 0x4c754b5c950a5864886536d77556967126146dd0c50840803d139038c86382281e) fh dM aq ak))&&(aq.all (fun a=>ax.contains a)))&&(O (U 0xc22483ce5546da860) dS cQ a1 a1)))&&(((((((O (U dd) 6293016 dM aq ak)&&(aq.all (fun a=>ag.contains a)))&&(c3 eA 11 13 (B 3578)))&&((B 3578).all (fun a=>aq.contains a)))&&((((O (U 0x7c780179385f8cd89980b0850170e309111d84884219426024e29a7891834954a100f59b88a884616622610780312) bX bu ay ak)&&(O (U 0x10228840e59471a8a0) bv bX ar ay))&&(O (U 0x18728b18918a7938977d58568d28148d985d79b7dc89881a00110500300430d41130f31089f8a38a17a2) dt bG ar ak))&&(O (U 0x2475418530df3cd6d928b58589712341171d2488420d45603ce6da2898831155a140f71b884896480792) 425984025 dI ao al)))&&((((O (U 0x20b08551782339169d) 494141469 ee ao ao)&&(O (U 0x18700b78960a4863084930577d565635461911d89b41a7810c58438847c03c27cd8518cf89078c84e79f821) 26850099225 cG ao ah))&&(O (U 0x58788129311f40d71954b8452570e33d16dd2881025948a040e71a58a884486780) dc bJ ao ap))&&(ar.all (fun a=>ag.contains a))))&&((((ar.all (fun a=>ao.contains a))&&(O (U cj) 31632773120 eC aM ar))&&(O (U 0x7c704b7c94ca6463488d315705515675245489911d8db15c15841a78100588330280d31180f31085f8a37a2) cs bq ao ah))&&(O (U 0x10714b0c904a0060880531570d51160120948998dd85b7dc79881a1017cd8d184f89078c80e89f) 19327354002 ce ag ai))))&&(((((((O (U 0x10728b58970a40688801341749561631279405911d01b05c3587da1414034408c240d41130f84e8df8a37a1) 1235 ca ao ai)&&(O (U 0x28b59771d1054118a3) cH bA ah ah))&&(O (U 0x6076cb64974a7066884935574954960190dd05b15c11809a14100510300430d3d130f31079f8637a17a2) 153354249 ca ah ai))&&(O (U 0x6806416026c370474520638c6126536946d571675769881e) dZ dV ah ag))&&((((O (U 0x18b49761d0053117a3) 460064448 dg ah ah)&&(O (U eb) dj dj ag ah))&&(O (U 0x1801813026034847852466073c86c954a84b3cc3cd68f5108118527938147555d68d76d979c7dd7de85f8e2) 452986587 dv ao aj))&&(O (U cj) ek aR a1 a1)))&&((((O (U 0x20a20651651205915d0db09c11801a00408039038c82281e) cD bq ag ah)&&(O (U 0x7c780b08551722339169d84988a786) 25087967255 dQ ay ak))&&(O (U 0x20b08551782339169d) 391906775 dQ ay ak))&&(O (U 0x8780b20950a6863880d38573953966d23d40597dd09b0dc05835a1018853c33843c04023cd79138c89f82182281e) cL bD az ai)))&&((((ay.all (fun a=>ag.contains a))&&(ay.all (fun a=>az.contains a)))&&(O (U 0x2476cb8493ca5460c85536177953160143d971d89b41c31811a8814058c34443004028cd80f39085f823822) cz eS au aA))&&(O (U eb) 13372659 dg ag ah))))&&(((((((O (U 0x64b4c934a7c60487d361749531679201461b45c8d815a3414453034048804027cd8d178f79084c84e8a181e) ea fe au aA)&&(O (U dd) 59070221815 dK ar ar))&&(O (U 0x20a51669c084390822) 41875933671 cA an an))&&(O (U 0x6035f3636624de1e11424413457445c02c334e69050c20f5d45d361619575a75929b2c82c7) cY cy a1 a1))&&((((ag.all (fun a=>a==bd||an.contains a))&&([aW,bd,aX].all (fun r=>(bd::[aW,aX]).contains r)))&&([aW,aX].all (fun r=>(aX::[aW]).contains r)))&&(ag.all (fun a=>a==aW||au.contains a))))&&((((O (U 0x7c780b78988a8c684851749551205909d01b11c1580da7c18458c38848007827cd8d184f89078c80e8237a181e) eI dg ag ah)&&([aW,bd,bi,aT,aX].all (fun r=>(bd::[aW,bi,aT,aX]).contains r)))&&([aW,bi,aT,aX].all (fun r=>(aX::[aW,bi,aT]).contains r)))&&(ag.all (fun a=>a==aT||ar.contains a))))&&(((([aW,bi,aT].all (fun r=>(aT::[aW,bi]).contains r))&&([aW,bi].all (fun r=>(aW::[bi]).contains r)))&&(ag.all (fun a=>a==bi||ay.contains a)))&&([bi].all (fun r=>(bi::[]).contains r)))))=true:=by decide +kernel
lemma b2:((((((((((O (U 0x7c734b7c94ca6460488533d77d57d66d20d489941d85b7dc7d811a7813058838447c07c280d39178f89084c7ce8df8217a2) 53700403200 bq ao ah)&&(O (U 0x24b5573593dd45b41c31839a3414453c34043003823d1863) 27924211328 br a1 a1))&&(O (U cP) cx cm ao aj))&&(aN.all (fun a=>ar.contains a)))&&((((aN.all (fun a=>aM.contains a))&&(aN.all (fun a=>ag.contains a)))&&(aN.all (fun a=>ao.contains a)))&&(O (U 0x7c704b7c964a4c634879301779561631481909d35b69c31839a8c18c308444288d80f39085f) bX br a1 a1)))&&((((O (U 0x8a08a310210540e41159459771a71d28828b) bv bX a1 a1)&&(O (U dC) 419432025 cG ag ah))&&([aW,bd,aT].all (fun r=>(bd::[aW,aT]).contains r)))&&([aW,aT].all (fun r=>(aW::[aT]).contains r))))&&(((([aT].all (fun r=>(aT::[]).contains r))&&(O (U cj) cZ bh aw ag))&&(O (U 0x20a51669c084390822) ch bh ag ag))&&(O (U 0x6e061f76372265e6a10c20013ce30d554493248187) bX bX aq ay)))&&(((((((O (U 0x871530df10d01980b0c58d786389179d81426028e19a85558f49b89631c792) eR bJ ag ap)&&([aW,bd,bi,aS,aT].all (fun r=>(bd::[aW,bi,aS,aT]).contains r)))&&([aW,bi,aS,aT].all (fun r=>(bi::[aW,aS,aT]).contains r)))&&([aW,aS,aT].all (fun r=>(aT::[aW,aS]).contains r)))&&(((([aW,aS].all (fun r=>(aW::[aS]).contains r))&&(ag.all (fun a=>a==aS||aq.contains a)))&&(O (U cj) 59993193920 bj aw ag))&&(O (U 0x20a20651651235945d3db39c41831a3414453c330438040282281e) 40802347392 bq aw ah)))&&((((O (U cj) 30541987840 bQ aw ag)&&(O (U cj) 63265546240 bl aw ag))&&(O (U 0x18a49661c0043107a2) 38168168640 bq ah ah))&&(O (U 0x24b2065575123593dd45b41c39831a3414453c34043003823d138c86381e) 15036113792 ev aw ah)))&&((((O (U 0x3823414454043003c3) eQ ch aw ag)&&(O (U df) 2622090 ca ag ai))&&(O (U 0x3dd45735130b4053a355b3554cf48958352135960770169f49831228021e59c4160a251a394) 218157056 bD aw al))&&(O (U 0xc21032482893ce40f6126536d471569675771a71b8608a1) 234881934 cQ a1 a1))))&&((((((((B 4090).all (fun a=>ag.contains a))&&((B 4090).all (fun a=>aw.contains a)))&&(c3 bP 7 13 an))&&(c3 ch 9 13 ay))&&((((c3 bu 8 13 ak)&&(c3 bh 9 13 au))&&(c3 bE 8 13 aq))&&(c3 bv 8 13 ar)))&&((((c3 bh 9 13 ag)&&(c3 bl 9 13 (B 3935)))&&((B 3935).all (fun a=>aj.contains a)))&&(c3 ch 9 13 (B 3807))))&&(((((B 3807).all (fun a=>az.contains a))&&(c3 bu 8 13 aK))&&(O (U 0x60778b00948a3087138971154147dd05b35a8453c2811) cC cC aB ai))&&(c3 cC 9 13 aE))))&&(((((((c3 bE 8 13 aH)&&(c3 bl 9 13 (B 3039)))&&((B 3039).all (fun a=>aj.contains a)))&&(c3 bl 9 13 aj))&&((((c3 bF 9 13 (B 3951))&&((B 3951).all (fun a=>ap.contains a)))&&(c3 ch 9 13 (B 3823)))&&((B 3823).all (fun a=>az.contains a))))&&((((c3 br 8 13 aJ)&&(c3 cC 9 13 (B 4015)))&&((B 4015).all (fun a=>aB.contains a)))&&(c3 cg 8 13 aG)))&&((((c3 bl 9 13 (B 3055))&&((B 3055).all (fun a=>ao.contains a)))&&(c3 aR 10 13 ah))&&(c3 cZ 9 13 (B 3963)))))=true:=by decide +kernel
lemma g9:((((((((B 3963).all (fun a=>aw.contains a))&&(c3 eQ 9 13 (B 3835)))&&((B 3835).all (fun a=>aw.contains a)))&&(c3 ek 10 13 (B 2043)))&&((((c3 cZ 9 13 (B 4027))&&((B 4027).all (fun a=>aw.contains a)))&&(c3 cZ 9 13 (B 3579)))&&(((B 3579).all (fun a=>aw.contains a))&&(c3 cZ 9 13 aM))))&&((((aM.all (fun a=>aw.contains a))&&(c3 cZ 9 13 aw))&&(c3 bF 9 13 ap))&&(c3 ch 9 13 az)))&&((((c3 aR 10 13 al)&&(c3 cC 9 13 aB))&&(c3 aR 10 13 ax))&&((c3 bl 9 13 ao)&&(c3 aR 10 13 (B 4095)))))=true:=by decide +kernel
lemma h9:(((((((a2 ce fd 34079744 511 0 0 4 Dh)&&(a2 ca 536871040 42469376 255 0 0 4 Di))&&(a2 bp dR 42470400 cc 2080 2145 6 Dj))&&(a2 bF fa fj aV bZ 0x9228a28a2 9 Dk))&&((((a2 bp dR 42470400 cc 0 0 5 Bi)&&(a2 dL 11026825344 18424268352 cv cU 0x238e38a2 9 Bj))&&(a2 bJ 36507222176 2050 255 0 0 4 Bk))&&(a2 bv 11022630936 18421383171 dw cV 0x228e1 8 Bl)))&&((((a2 bq ew eP cc 0 0 6 Bm)&&(a2 bA di dW 255 0 0 4 Bn))&&(a2 em 43771756600 18387828737 cT bU 0x8a28a0 7 Bo))&&(a2 bl dr du aV bZ 0x9218a28a2 9 Bp)))&&((((a2 bG ey 17188782082 cc 0 0 6 Bq)&&(a2 bu ex 17188785154 dw cV 0x23861 8 Br))&&(a2 aR be bf aQ 32 33 10 Bs))&&(a2 aR be bf aQ 32 33 10 Bt)))=true:=by decide +kernel
lemma i0:(((((((a2 aR be bf aQ 32 33 10 Bu)&&(a2 aR be bf aQ 32 33 10 Bv))&&(a2 aR be bf aQ 32 32 10 Bw))&&(a2 bq ew eP cc 0 0 5 Bx))&&((((a2 br 37316722816 17222339584 dw bU 0x861861 7 By)&&(a2 bA di dW 255 0 0 3 Bz))&&(a2 cG di fk cc 32 32 4 Ca))&&(a2 ef 809500672 144707072 dz 0 0 3 R7)))&&((((a2 cf 43759173632 17324576256 bk cV 0x22860 6 Cb)&&(a2 ce fd 34079744 511 0 0 3 Q5))&&(a2 cw et eN aV bs 0x219218a28a0 8 Y1))&&(a2 cw et eN aV bZ 0x9218a28a0 8 Y2)))&&((((a2 bD 37044093056 33556480 255 0 0 4 Cc)&&(a2 cp 45634027688 167774722 bk 32 32 6 Cd))&&(a2 aR be bf aQ cI 0x248e39259618a2 10 Ce))&&(a2 aR be bf aQ 32 33 10 Cf)))=true:=by decide +kernel
lemma i1:(((((((a2 aR be bf aQ 32 33 10 Cg)&&(a2 aR be bf aQ 32 33 10 Ch))&&(a2 aR be bf aQ 32 33 10 Ci))&&(a2 aR be bf aQ 32 32 10 Cj))&&((((a2 dF 45101350968 17190879234 bk 2080 2145 6 Ck)&&(a2 dA 553812008 134221825 dz 0 0 4 Cl))&&(a2 cm eu eO cT 2080 2144 6 Cm))&&(a2 bl dr du aV cU 0x218618e3 8 X9)))&&((((a2 bl dr du aV bU 0x8618e3 8 Y0)&&(a2 el 45902463160 17347644930 aV bz 0x8e48618a28a0 8 Q6))&&(a2 dg dR 178785792 cT 32 32 6 Q7))&&(a2 aR be bf aQ bz 0x8e59658618a2 10 Q8)))&&((((a2 cz ey 18262786051 bk 32 32 7 Q9)&&(a2 aR be bf aQ bs 0x249248a28a0 10 R0))&&(a2 es 45650804776 1241513987 bk cV 0x228a0 7 R1))&&(a2 cL 36507222052 4294967298 255 0 0 4 R2)))=true:=by decide +kernel
lemma i2:(((((((a2 aR be bf aQ bZ 0x9258a28a0 10 R3)&&(a2 aR be bf aQ 32 32 10 R4))&&(a2 aR be bf aQ bs 0x249259618e3 10 R5))&&(a2 aR be bf aQ bs 0x248e59658e3 10 R6))&&((((a2 aR be bf aQ bx eZ 10 X3)&&(a2 aR be bf aQ bT fl 10 X4))&&(a2 ed 805306496 167775744 32767 0 0 4 R8))&&(a2 dh 553648296 167774787 bk bZ 0x8e38e3861 8 R9)))&&((((a2 dv 10754195592 1241514563 bk cV 0x238a2 7 S0)&&(a2 bh bN bM aV 0x20820820820820820 0x228a39249249218a2 9 X5))&&(a2 bh bN bM aV cI 0x239249249218a2 9 X6))&&(a2 2470 164 2306 511 0 0 4 S1)))&&((((a2 cD 36507222180 4294969602 cc cV 0x228a2 7 S2)&&(a2 en 36511416500 21484801282 aV bs 0x259658e38a2 10 S3))&&(a2 dq 35186016256 18262261760 cc 32 33 5 S4))&&(a2 bQ dE eK bk 2080 2209 7 S5)))=true:=by decide +kernel
lemma i3:(((((((a2 cG di fk cc 32 32 5 S6)&&(a2 cy ez eJ bk 2080 2144 6 S7))&&(a2 dM 4194352 8391680 511 0 0 3 S8))&&(a2 bt cq ct bo bs 0x248e5964862 9 S9))&&((((a2 eg 553648160 42729475 dz 32 32 4 T0)&&(a2 dQ 826278064 42732611 aV bU 0x8e28e3 8 T1))&&(a2 cn dJ eM bc bx eY 11 T2))&&(a2 bj bI bK aZ 32 32 12 T3)))&&((((a2 dk 16777352 167772739 dz 32 34 7 T4)&&(a2 bh bN bM aV bs 0x24925962862 10 T5))&&(a2 ej 45919240376 18421386819 aQ 32 32 11 T6))&&(a2 bQ dE eK bk bU 0x9238e3 8 T7)))&&((((a2 eD dE 21612201728 0xffffffffffffff 32 32 9 T8)&&(a2 eB 11077156892 21646278658 bo 32 32 9 T9))&&(a2 fc 339738780 171443970 aV bU 0x9248a3 8 U0))&&(a2 eA 11077157020 21646280450 bc bz 0x9659a28618a2 11 U1)))=true:=by decide +kernel
lemma i4:(((((((a2 ee 826277944 144965633 bk 32 33 7 U2)&&(a2 eC 8946450460 22686203905 bo bU 0x921862 9 U3))&&(a2 dK 10741612700 22552512323 dm bs 0x249649248e3 10 U4))&&(a2 dj 289407128 170657347 cv bZ 0x8628a38e3 8 U5))&&((((a2 bF fa fj aV 2080 2210 8 U6)&&(a2 eV 826278072 179048003 eW bz 0x8a4925961862 10 U7))&&(a2 dn 45906886840 17358663170 dP 32 31 10 U8))&&(a2 bj bI bK aZ bs 0x269a59a28a4 11 U9)))&&((((a2 fg 83886092 dW 255 0 0 3 V0)&&(a2 ff 83886092 137625601 cc 32 33 5 V1))&&(a2 eS 8673820684 5506334721 bk 32 33 7 V2))&&(a2 fe 67108876 171442178 dz 0 0 4 V3)))&&((((a2 eo ex 18262789187 cv bU 0x922861 9 V4)&&(a2 bj bI bK aZ 32 33 11 V5))&&(a2 bj bI bK aZ 32 32 11 V6))&&(a2 bj bI bK aZ 32 34 11 V7)))=true:=by decide +kernel
lemma i8:(((((((a2 cA 36507222192 18253614147 bk 32 32 8 V8)&&(a2 bj bI bK aZ 32 34 11 V9))&&(a2 cy ez eJ bk 32 32 5 W0))&&(a2 bt cq ct bo cU eX 8 X8))&&((((a2 bt cq ct bo cU eX 8 Y4)&&(a2 bt cq ct bo bz 0x8a39238e2862 8 Y7))&&(a2 bt cq ct bo bU 0x8a38a3 8 Y8))&&(a2 bj bI bK aZ bz 0x9259659a28e4 11 W1)))&&((((a2 cm eu eO cT 32 32 7 W2)&&(a2 Y bH bS aP bC fo 13 W3))&&(a2 bh bN bM aV bC cS 9 X7))&&(a2 bh bN bM aV bC cS 9 Y3)))&&((((a2 bh bN bM aV bC fp 9 Y5)&&(a2 bh bN bM aV cI 0x23923924924862 9 Y6))&&(a2 16361718735 10821304460 5540414275 dm 32 32 10 Jx))&&(a2 bn bY bW bc 32 33 10 W4)))=true:=by decide +kernel
lemma q5:(((((a2 bn bY bW bc 32 33 10 W5)&&(a2 bn bY bW bc 32 33 10 W6))&&((a2 bn bY bW bc 32 33 10 W7)&&(a2 bn bY bW bc 32 33 10 W8)))&&((a2 bn bY bW bc bz 0x9239659628a2 10 W9)&&(a2 ev 37060870272 1116473408 bk 32 32 7 X0)))&&((a2 Y bH bS aP aY dO 13 X1)&&(a2 cC 45650804904 1241516611 bo 32 32 9 X2)))=true:=by decide +kernel
lemma Yc:a6 ce fd 34079744 511 0 0 4 [] Dh ai=true:=by decide +kernel
lemma s0:N ce ai 4:=c2 (H (H h9)) a3 Yc
lemma Yd:a6 ca 536871040 42469376 255 0 0 4 [] Di ai=true:=by decide +kernel
lemma s1:N ca ai 4:=c2 (G (H h9)) a3 Yd
lemma Ye:a6 bp dR 42470400 cc 2080 2145 6 [] Dj ai=true:=by decide +kernel
lemma d5:N bp ai 6:=c2 (I (H h9)) (F s0 (F s1 a3)) Ye
lemma Yg:N bO ai 6:=V (H (H (H a8))) d5
lemma Yh:N dS ai 6:=V (G (H (H a8))) d5
lemma Yi:N cJ ai 6:=V (I (H (H a8))) d5
lemma Dl:N cK ai 6:=V (J (H (H a8))) d5
lemma Yj:N dU ai 4:=V (H (G (H a8))) s0
lemma Yf:a6 bF fa fj aV bZ 0x9228a28a2 9 [] Dk ai=true:=by decide +kernel
lemma w3:N bF ai 9:=c2 (J (H h9)) (F Yg (F Yh (F Yi (F Dl (F d5 (F Yj a3)))))) Yf
lemma D8:N bF ap 9:=V (G (G (H a8))) w3
lemma Wq:Z Y (B 3959) 13 (B 3959):=c6 c4 c7 (I (G (H a8))) (X (J (G (H a8))) D8)
lemma Cn:N eT aB 6:=V (H (I (H a8))) d5
lemma Co:N cM aC 6:=V (G (I (H a8))) d5
lemma Vl:a6 bp dR 42470400 cc 0 0 5 [] Bi a1=true:=by decide +kernel
lemma l8:b7 bp 5:=j0 (H (G h9)) a3 Vl
lemma Cp:b7 eG 5:=d6 (V (I (I (H a8))) (c0 l8))
lemma Cq:b7 eL 5:=d6 (V (J (I (H a8))) (c0 Cp))
lemma Wr:b7 323749056 5:=d6 (V (H (J (H a8))) (c0 l8))
set_option maxHeartbeats 0 in
lemma Vm:a6 dL 11026825344 18424268352 cv cU 0x238e38a2 9 [] Bj aD=true:=by decide +kernel
lemma Cr:N dL aD 9:=c2 (G (G h9)) (F (X (G (J (H a8))) Cn) (F (X (I (J (H a8))) Co) (F (a5 4023 Cp) (F (a5 4023 Cq) (F (a5 4023 Wr) a3))))) Vm
lemma Ws:N 32723437440 aA 9:=V (J (J (H a8))) Cr
lemma Wt:Z Y aA 13 aA:=c6 c4 c7 (H (H (G a8))) Ws
lemma Cs:N bL ap 6:=V (G (H (G a8))) d5
lemma Vn:a6 bJ 36507222176 2050 255 0 0 4 [] Bk ap=true:=by decide +kernel
lemma t7:N bJ ap 4:=c2 (I (G h9)) a3 Vn
lemma o9:N bR ag 4:=V (I (H (G a8))) t7
lemma q7:b7 cQ 5:=d6 (V (J (H (G a8))) (c0 l8))
lemma Uh:b7 cu 5:=d6 (V (H (G (G a8))) (c0 q7))
lemma Vo:a6 bv 11022630936 18421383171 dw cV 0x228e1 8 [] Bl an=true:=by decide +kernel
lemma y7:N bv an 8:=c2 (J (G h9)) (F (X (G (G (G a8))) Cs) (F (X (I (G (G a8))) o9) (F (a5 3966 Uh) a3))) Vo
lemma Ct:N br aI 8:=V (J (G (G a8))) y7
lemma Wu:Z Y aI 13 aI:=c6 c4 c7 (H (I (G a8))) Ct
lemma Wv:Z Y aD 13 aD:=c6 c4 c7 (G (I (G a8))) Cr
lemma Cu:N bE aF 8:=V (I (I (G a8))) y7
lemma Ww:Z Y aF 13 aF:=c6 c4 c7 (J (I (G a8))) Cu
lemma Vp:a6 bq ew eP cc 0 0 6 [] Bm ah=true:=by decide +kernel
lemma m6:N bq ah 6:=c2 (H (I h9)) a3 Vp
lemma y8:N bG aj 6:=V (H (J (G a8))) m6
lemma Cv:N bV aj 6:=V (G (J (G a8))) y8
lemma Wx:N cs aj 6:=V (I (J (G a8))) y8
lemma Wy:N co aj 6:=V (J (J (G a8))) y8
lemma Wz:N dt ah 6:=V (H (H (I a8))) m6
lemma Vq:a6 bA di dW 255 0 0 4 [] Bn ah=true:=by decide +kernel
lemma j7:N bA ah 4:=c2 (G (I h9)) a3 Vq
lemma Xa:N 44711280640 ah 4:=V (G (H (I a8))) j7
lemma Cw:N cW ah 4:=V (I (H (I a8))) j7
lemma Vr:a6 em 43771756600 18387828737 cT bU 0x8a28a0 7 [] Bo ah=true:=by decide +kernel
lemma Xb:N em ah 7:=c2 (I (I h9)) (F Wz (F Xa (F Cw (F j7 a3)))) Vr
lemma Xc:N cx aj 7:=V (J (H (I a8))) Xb
lemma Xd:N db aj 4:=V (H (G (I a8))) s0
lemma Vs:a6 bl dr du aV bZ 0x9218a28a2 9 [] Bp aj=true:=by decide +kernel
lemma y9:N bl aj 9:=c2 (J (I h9)) (F Cv (F Wx (F y8 (F Wy (F Xc (F Xd a3)))))) Vs
lemma z3:N bl ao 9:=V (G (G (I a8))) y9
lemma Xe:Z Y (B 3063) 13 (B 3063):=c6 c4 c7 (I (G (I a8))) (X (J (G (I a8))) z3)
lemma Vt:a6 bG ey 17188782082 cc 0 0 6 [] Bq ak=true:=by decide +kernel
lemma z4:N bG ak 6:=c2 (H (J h9)) a3 Vt
lemma J5:N bP ag 6:=V (H (I (I a8))) m6
lemma J6:N fm ag 4:=V (G (I (I a8))) s1
lemma Vu:a6 bu ex 17188785154 dw cV 0x23861 8 [] Br ak=true:=by decide +kernel
lemma n2:N bu ak 8:=c2 (G (J h9)) (F z4 (F (X (I (I (I a8))) J5) (F (X (I (I (I a8))) J6) a3))) Vu
lemma Cx:N bE aH 8:=V (J (I (I a8))) n2
lemma Vv:a6 aR be bf aQ 32 33 10 [] Bs aH=true:=by decide +kernel
lemma Xf:Z aR aH 10 []:=d0 (I (J h9)) (F Cx a3) Vv
lemma J7:N bE aq 8:=V (H (J (I a8))) n2
lemma Vw:a6 aR be bf aQ 32 33 10 [aU] Bt aq=true:=by decide +kernel
lemma Xg:Z aR aq 10 [aU]:=d0 (J (J h9)) (F J7 a3) Vw
lemma Cy:N cg aG 8:=V (G (J (I a8))) y7
lemma Vx:a6 aR be bf aQ 32 33 10 [63,aU] Bu aG=true:=by decide +kernel
lemma Xh:Z aR aG 10 [63,aU]:=d0 (H (H i0)) (F Cy a3) Vx
lemma Vy:a6 aR be bf aQ 32 33 10 [63,bg,aU] Bv aF=true:=by decide +kernel
lemma Xi:Z aR aF 10 [63,bg,aU]:=d0 (G (H i0)) (F Cu a3) Vy
lemma Vz:a6 aR be bf aQ 32 32 10 [63,bw,bg,aU] Bw aL=true:=by decide +kernel
lemma Xj:Z aR aL 10 [63,bw,bg,aU]:=d0 (I (H i0)) (F (X (I (J (I a8))) w3) a3) Vz
lemma Wa:a6 bq ew eP cc 0 0 5 [] Bx a1=true:=by decide +kernel
lemma q6:b7 bq 5:=j0 (J (H i0)) a3 Wa
lemma z5:b7 co 5:=d6 (V (J (J (I a8))) (c0 q6))
lemma Xk:b7 53700201600 5:=d6 (V (H (H (J a8))) (c0 l8))
lemma Wb:a6 br 37316722816 17222339584 dw bU 0x861861 7 [] By a1=true:=by decide +kernel
lemma m7:b7 br 7:=j0 (H (G i0)) (F z5 (F q6 (F Xk (F l8 a3)))) Wb
lemma z6:b7 cg 7:=d6 (V (G (H (J a8))) (c0 m7))
lemma D3:b7 bE 7:=d6 (V (I (H (J a8))) (c0 m7))
lemma w1:b7 bV 5:=d6 (V (J (H (J a8))) (c0 q6))
lemma z7:b7 cr 5:=d6 (V (H (G (J a8))) (c0 l8))
lemma Cz:b7 cM 5:=d6 (V (G (G (J a8))) (c0 l8))
lemma Wc:a6 bA di dW 255 0 0 3 [] Bz a1=true:=by decide +kernel
lemma Da:b7 bA 3:=j0 (G (G i0)) a3 Wc
lemma Wd:a6 cG di fk cc 32 32 4 [] Ca a1=true:=by decide +kernel
lemma Db:b7 cG 4:=j0 (I (G i0)) (F Da a3) Wd
lemma J8:b7 dG 4:=d6 (V (I (G (J a8))) (c0 Db))
lemma Ko:a6 ef 809500672 144707072 dz 0 0 3 [] R7 a1=true:=by decide +kernel
lemma Z7:b7 ef 3:=j0 (J (G i0)) a3 Ko
lemma We:a6 cf 43759173632 17324576256 bk cV 0x22860 6 [] Cb a1=true:=by decide +kernel
lemma z8:b7 cf 6:=j0 (H (I i0)) (F w1 (F J8 (F Z7 a3))) We
lemma Kc:a6 ce fd 34079744 511 0 0 3 [] Q5 a1=true:=by decide +kernel
lemma C3:b7 ce 3:=j0 (G (I i0)) a3 Kc
lemma Bh:b7 db 3:=d6 (V (J (G (J a8))) (c0 C3))
lemma Na:a6 cw et eN aV bs 0x219218a28a0 8 [] Y1 aC=true:=by decide +kernel
lemma Uy:Z cw aC 8 []:=d0 (I (I i0)) (F (a5 4087 m7) (F (a5 4087 w1) (F (a5 4087 z7) (F (a5 4087 Cz) (F (a5 4087 z8) (F (a5 4087 Bh) (F Co a3))))))) Na
lemma Nb:a6 cw et eN aV bZ 0x9218a28a0 8 [bw] Y2 a1=true:=by decide +kernel
lemma Uz:Z cw a1 8 [bw]:=d0 (J (I i0)) (F (c0 m7) (F (c0 w1) (F (c0 z7) (F (c0 Cz) (F (c0 z8) (F (c0 Bh) a3)))))) Nb
lemma Va:Z cw a1 8 []:=e0 bw (H (I (J a8))) Uy (d9 (G (I (J a8))) Uz)
lemma Xl:b7 cw 8:=d6 (p0 Va)
lemma Wf:a6 bD 37044093056 33556480 255 0 0 4 [] Cc ai=true:=by decide +kernel
lemma z9:N bD ai 4:=c2 (H (J i0)) a3 Wf
lemma Xm:N cW ax 4:=V (I (I (J a8))) z9
lemma Dc:N dc ax 4:=V (J (I (J a8))) j7
lemma j8:b7 bO 5:=d6 (V (H (J (J a8))) (c0 q7))
lemma D4:b7 cK 5:=d6 (V (G (J (J a8))) (c0 q7))
lemma Wg:a6 cp 45634027688 167774722 bk 32 32 6 [] Cd a1=true:=by decide +kernel
lemma D5:b7 cp 6:=j0 (G (J i0)) (F D4 a3) Wg
set_option maxHeartbeats 0 in
lemma Wh:a6 aR be bf aQ cI 0x248e39259618a2 10 [63,4032,bw,bg,aU] Ce ax=true:=by decide +kernel
lemma Xn:Z aR ax 10 [63,4032,bw,bg,aU]:=d0 (I (J i0)) (F (a5 3583 z6) (F (a5 3583 D3) (F (a5 3583 Xl) (F Xm (F Dc (F (a5 3583 j8) (F (a5 3583 z8) (F (a5 3583 D5) (F (a5 3583 z7) a3))))))))) Wh
lemma Xo:Z aR ax 10 [63,bw,bg,aU]:=e0 4032 (I (J (J a8))) Xj (d9 (J (J (J a8))) Xn)
lemma Xp:Z aR ax 10 [63,bg,aU]:=e0 bw (H (H (H b8))) Xi (d9 (G (H (H b8))) Xo)
lemma Xq:Z aR ax 10 [63,aU]:=e0 bg (I (H (H b8))) Xh (d9 (J (H (H b8))) Xp)
lemma Xr:Z aR ax 10 [aU]:=e0 63 (H (G (H b8))) Xg (d9 (G (G (H b8))) Xq)
lemma Xs:Z aR ax 10 []:=e0 aU (I (G (H b8))) Xf (d9 (J (G (H b8))) Xr)
lemma Dd:N bu aK 8:=V (H (I (H b8))) n2
lemma Wi:a6 aR be bf aQ 32 33 10 [aS] Cf aK=true:=by decide +kernel
lemma Xt:Z aR aK 10 [aS]:=d0 (J (J i0)) (F Dd a3) Wi
lemma Wj:a6 aR be bf aQ 32 33 10 [aU,aS] Cg ak=true:=by decide +kernel
lemma Xu:Z aR ak 10 [aU,aS]:=d0 (H (H i1)) (F n2 a3) Wj
lemma De:N br aJ 8:=V (G (I (H b8))) n2
lemma Wk:a6 aR be bf aQ 32 33 10 [63,aU,aS] Ch aJ=true:=by decide +kernel
lemma Xv:Z aR aJ 10 [63,aU,aS]:=d0 (G (H i1)) (F De a3) Wk
lemma Wl:a6 aR be bf aQ 32 33 10 [63,bg,aU,aS] Ci aI=true:=by decide +kernel
lemma Xw:Z aR aI 10 [63,bg,aU,aS]:=d0 (I (H i1)) (F Ct a3) Wl
lemma Wm:a6 aR be bf aQ 32 32 10 [63,bw,bg,aU,aS] Cj aO=true:=by decide +kernel
lemma Xx:Z aR aO 10 [63,bw,bg,aU,aS]:=d0 (J (H i1)) (F (X (I (I (H b8))) w3) a3) Wm
lemma D6:b7 bu 7:=d6 (V (J (I (H b8))) (c0 m7))
lemma m8:N bB ag 4:=V (H (J (H b8))) j7
lemma Wn:a6 dF 45101350968 17190879234 bk 2080 2145 6 [] Ck ag=true:=by decide +kernel
lemma Df:N dF ag 6:=c2 (H (G i1)) (F o9 (F m8 a3)) Wn
lemma Wo:a6 dA 553812008 134221825 dz 0 0 4 [] Cl a1=true:=by decide +kernel
lemma D7:b7 dA 4:=j0 (G (G i1)) a3 Wo
lemma Xy:b7 60144222264 4:=d6 (V (G (J (H b8))) (c0 D7))
lemma Wp:a6 cm eu eO cT 2080 2144 6 [] Cm a1=true:=by decide +kernel
lemma J9:b7 cm 6:=j0 (I (G i1)) (F w1 (F Xy a3)) Wp
lemma My:a6 bl dr du aV cU 0x218618e3 8 [] X9 ak=true:=by decide +kernel
lemma Uv:Z bl ak 8 []:=d0 (J (G i1)) (F (X (I (I (I a8))) o9) (F (X (I (I (I a8))) m8) (F (X (I (I (I a8))) Df) (F (a5 2046 J9) (F z4 a3))))) My
lemma Mz:a6 bl dr du aV bU 0x8618e3 8 [aX] Y0 ag=true:=by decide +kernel
lemma Uw:Z bl ag 8 [aX]:=d0 (H (I i1)) (F o9 (F m8 (F Df (F (a5 4094 J9) a3)))) Mz
lemma Ux:Z bl ag 8 []:=e0 aX (I (J (H b8))) Uv (d9 (J (J (H b8))) Uw)
lemma K0:N bl ag 8:=p0 Ux
lemma Xz:N bl al 8:=V (H (H (G b8))) K0
lemma Ya:b7 bP 5:=d6 (V (G (H (G b8))) (c0 q6))
lemma Yb:b7 cx 6:=d6 (V (I (H (G b8))) (c0 J9))
lemma Y9:b7 3250 3:=d6 (V (J (H (G b8))) (c0 C3))
lemma Z0:b7 ep 4:=d6 (V (H (G (G b8))) (c0 D7))
lemma Kd:a6 el 45902463160 17347644930 aV bz 0x8e48618a28a0 8 [] Q6 a1=true:=by decide +kernel
lemma Nk:b7 el 8:=j0 (G (I i1)) (F z6 (F Ya (F q6 (F D4 (F Yb (F D5 (F Y9 (F Z0 a3)))))))) Kd
lemma H8:N bD al 4:=V (G (G (G b8))) t7
lemma Nl:N cX al 4:=V (I (G (G b8))) H8
lemma Z1:N bJ al 4:=V (J (G (G b8))) t7
lemma Ke:a6 dg dR 178785792 cT 32 32 6 [] Q7 ah=true:=by decide +kernel
lemma y0:N dg ah 6:=c2 (I (I i1)) (F (a5 4079 l8) a3) Ke
lemma Nm:N 715655850 al 6:=V (H (I (G b8))) y0
set_option maxHeartbeats 0 in
lemma Kf:a6 aR be bf aQ bz 0x8e59658618a2 10 [63,4032,bw,bg,aU,aS] Q8 al=true:=by decide +kernel
lemma Nn:Z aR al 10 [63,4032,bw,bg,aU,aS]:=d0 (J (I i1)) (F (a5 2047 D6) (F (a5 2047 m7) (F Xz (F (a5 2047 Nk) (F Nl (F Z1 (F H8 (F Nm a3)))))))) Kf
lemma No:Z aR al 10 [63,bw,bg,aU,aS]:=e0 4032 (G (I (G b8))) Xx (d9 (I (I (G b8))) Nn)
lemma Np:Z aR al 10 [63,bg,aU,aS]:=e0 bw (J (I (G b8))) Xw (d9 (H (J (G b8))) No)
lemma Nq:Z aR al 10 [63,aU,aS]:=e0 bg (G (J (G b8))) Xv (d9 (I (J (G b8))) Np)
lemma Nr:Z aR al 10 [aU,aS]:=e0 63 (J (J (G b8))) Xu (d9 (H (H (I b8))) Nq)
lemma Ns:Z aR al 10 [aS]:=e0 aU (G (H (I b8))) Xt (d9 (I (H (I b8))) Nr)
lemma Kg:a6 cz ey 18262786051 bk 32 32 7 [] Q9 aj=true:=by decide +kernel
lemma Z2:N cz aj 7:=c2 (H (J i1)) (F y8 a3) Kg
lemma Nt:N cf ao 7:=V (J (H (I b8))) Z2
lemma t1:b7 cJ 5:=d6 (V (H (G (I b8))) (c0 l8))
lemma Kh:a6 aR be bf aQ bs 0x249248a28a0 10 [aS,aX] R0 ao=true:=by decide +kernel
lemma Nu:Z aR ao 10 [aS,aX]:=d0 (G (J i1)) (F z3 (F Nt (F (a5 3071 z6) (F (a5 3071 D6) (F (a5 3071 j8) (F (a5 3071 t1) (F (a5 3071 l8) a3))))))) Kh
lemma Z3:N cu ah 6:=V (G (G (I b8))) d5
lemma Nv:N 38168166400 ah 4:=V (I (G (I b8))) j7
lemma Ki:a6 es 45650804776 1241513987 bk cV 0x228a0 7 [] R1 ah=true:=by decide +kernel
lemma Nw:N es ah 7:=c2 (I (J i1)) (F Z3 (F Nv (F j7 a3))) Ki
lemma Nx:N cp ap 7:=V (J (G (I b8))) Nw
lemma Kj:a6 cL 36507222052 4294967298 255 0 0 4 [] R2 ap=true:=by decide +kernel
lemma Z4:N cL ap 4:=c2 (J (J i1)) a3 Kj
lemma Z5:N bB ap 4:=V (H (I (I b8))) Z4
lemma Kk:a6 aR be bf aQ bZ 0x9258a28a0 10 [aS,aT,aX] R3 ap=true:=by decide +kernel
lemma Ny:Z aR ap 10 [aS,aT,aX]:=d0 (H (H i2)) (F D8 (F (a5 3967 D3) (F (a5 3967 m7) (F Nx (F Z5 (F (a5 3967 z5) a3)))))) Kk
lemma Kl:a6 aR be bf aQ 32 32 10 [bd,aS,aT,aX] R4 aj=true:=by decide +kernel
lemma Nz:Z aR aj 10 [bd,aS,aT,aX]:=d0 (G (H i2)) (F y9 a3) Kl
lemma t4:N da ag 6:=V (G (I (I b8))) m6
lemma y1:N dN ag 4:=V (I (I (I b8))) z9
lemma v5:N dV ag 4:=V (J (I (I b8))) s1
lemma t5:N cO ag 4:=V (H (J (I b8))) v5
lemma Km:a6 aR be bf aQ bs 0x249259618e3 10 [aU,bd,aS,aT,aX] R5 ag=true:=by decide +kernel
lemma Oa:Z aR ag 10 [aU,bd,aS,aT,aX]:=d0 (I (H i2)) (F t4 (F J5 (F K0 (F y1 (F t5 (F (a5 4094 j8) (F (a5 4094 t1) a3))))))) Km
lemma Ob:N cr ah 6:=V (G (J (I b8))) d5
lemma Oc:N 54525952000 ah 4:=V (I (J (I b8))) j7
lemma Od:N bD ah 4:=V (J (J (I b8))) z9
set_option maxHeartbeats 0 in
lemma Kn:a6 aR be bf aQ bs 0x248e59658e3 10 [63,aU,bd,aS,aT,aX] R6 ah=true:=by decide +kernel
lemma Oe:Z aR ah 10 [63,aU,bd,aS,aT,aX]:=d0 (J (H i2)) (F Ob (F m6 (F Cw (F Oc (F Od (F y0 (F (a5 4079 j8) a3))))))) Kn
lemma Z6:b7 cs 5:=d6 (V (H (H (J b8))) (c0 q6))
lemma Z8:b7 fb 3:=d6 (V (G (H (J b8))) (c0 Z7))
lemma Ms:a6 aR be bf aQ bx eZ 10 [63,bg,aU,bd,aS,aT,aX] X3 ai=true:=by decide +kernel
lemma Uk:Z aR ai 10 [63,bg,aU,bd,aS,aT,aX]:=d0 (H (G i2)) (F (a5 4093 z6) (F (a5 4093 D3) (F (a5 4093 D6) (F (a5 4093 m7) (F (a5 4093 w1) (F (a5 4093 Z6) (F (a5 4093 z5) (F (a5 4093 q6) (F (a5 4093 t1) (F (a5 4093 D4) (F (a5 4093 z8) (F (a5 4093 D5) (F (a5 4093 J8) (F (a5 4093 Z8) (F w3 a3))))))))))))))) Ms
abbrev Jw:=g2 aR be X4 a1
abbrev Kb:=x8 aR be bf aQ bT
abbrev H7:=k3 aQ bT fl 10 [63,4032,bg,aU,bd,aS,aT,aX] aR Jw
abbrev H3:=H7.flatMap (fun s=>g7 aR aQ bT 9 (true,s))
abbrev H1:=C0 aR be bf aQ bT 9
set_option maxHeartbeats 0 in
lemma Jm:(H3.take 54).all (H1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jn:(H3.drop 54).all (H1)=true:=by decide +kernel
lemma Ju:H3.all (H1)=true:=q9 Jm Jn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mt:H7.all (Kb 10)=true:=E2 aR be bf aQ bT 7 H7 (by decide +kernel) Ju
lemma Ul:Z aR a1 10 [63,4032,bg,aU,bd,aS,aT,aX]:=d0 (G (G i2)) (F (c0 z6) (F (c0 D3) (F (c0 D6) (F (c0 m7) (F (c0 w1) (F (c0 Z6) (F (c0 z5) (F (c0 q6) (F (c0 t1) (F (c0 D4) (F (c0 z8) (F (c0 D5) (F (c0 J8) (F (c0 Z8) a3)))))))))))))) Mt
lemma Of:Z aR a1 10 [63,bg,aU,bd,aS,aT,aX]:=e0 4032 (I (H (J b8))) Uk (d9 (J (H (J b8))) Ul)
lemma Og:Z aR a1 10 [63,aU,bd,aS,aT,aX]:=e0 bg (H (G (J b8))) Oe (d9 (G (G (J b8))) Of)
lemma Oh:Z aR a1 10 [aU,bd,aS,aT,aX]:=e0 63 (I (G (J b8))) Oa (d9 (J (G (J b8))) Og)
lemma Oi:Z aR a1 10 [bd,aS,aT,aX]:=e0 aU (H (I (J b8))) Nz (d9 (G (I (J b8))) Oh)
lemma Oj:Z aR a1 10 [aS,aT,aX]:=e0 bd (I (I (J b8))) Ny (d9 (J (I (J b8))) Oi)
lemma Ok:Z aR a1 10 [aS,aX]:=e0 aT (H (J (J b8))) Nu (d9 (G (J (J b8))) Oj)
lemma Ol:Z aR a1 10 [aS]:=e0 aX (I (J (J b8))) Ns (d9 (J (J (J b8))) Ok)
lemma Om:Z aR a1 10 []:=e0 aS (H (H (H b3))) Xs (d9 (G (H (H b3))) Ol)
lemma v6:b7 aR 10:=d6 (p0 Om)
lemma On:Z Y aC 13 aC:=c6 c4 c7 (I (H (H b3))) (a5 4087 v6)
lemma Oo:N dT ai 6:=V (J (H (H b3))) d5
lemma Op:N dZ ai 4:=V (H (G (H b3))) s1
lemma Oq:N cO ai 4:=V (G (G (H b3))) s1
lemma Kp:a6 ed 805306496 167775744 32767 0 0 4 [] R8 ai=true:=by decide +kernel
lemma Z9:N ed ai 4:=c2 (I (G i2)) a3 Kp
lemma Os:N 2795 ai 4:=V (I (G (H b3))) Z9
lemma Ot:N 721423040 ai 4:=V (J (G (H b3))) Z9
set_option maxHeartbeats 0 in
lemma Kq:a6 dh 553648296 167774787 bk bZ 0x8e38e3861 8 [] R9 ai=true:=by decide +kernel
lemma y2:N dh ai 8:=c2 (J (G i2)) (F Oo (F Dl (F Op (F Oq (F Os (F Ot a3)))))) Kq
lemma Ou:Z Y (B 3965) 13 (B 3965):=c6 c4 c7 (H (I (H b3))) (X (G (I (H b3))) y2)
lemma Aa:N bL aj 6:=V (I (I (H b3))) d5
lemma Ab:N eF aj 6:=V (J (I (H b3))) m6
lemma H9:N dX aj 4:=V (H (J (H b3))) s1
lemma I0:N dY aj 4:=V (G (J (H b3))) v5
lemma Ov:b7 3271557312 3:=d6 (V (I (J (H b3))) (c0 C3))
lemma Kr:a6 dv 10754195592 1241514563 bk cV 0x238a2 7 [] S0 aj=true:=by decide +kernel
lemma I1:N dv aj 7:=c2 (H (I i2)) (F H9 (F I0 (F (a5 4063 Ov) a3))) Kr
lemma Ac:N bR aj 4:=V (J (J (H b3))) j7
lemma Ad:N cN aj 4:=V (H (H (G b3))) z9
lemma Ae:N eH aj 4:=V (G (H (G b3))) s1
lemma Vj:N 15267267456 az 6:=V (I (H (G b3))) Z3
lemma Vk:N cu aB 6:=V (J (H (G b3))) Vj
lemma Mu:a6 bh bN bM aV 0x20820820820820820 0x228a39249249218a2 9 [] X5 aE=true:=by decide +kernel
lemma Um:Z bh aE 9 []:=d0 (G (I i2)) (F (X (H (G (G b3))) Aa) (F (X (H (G (G b3))) Ab) (F (X (H (G (G b3))) I1) (F (X (H (G (G b3))) H9) (F (X (H (G (G b3))) I0) (F (X (H (G (G b3))) Ac) (F (X (H (G (G b3))) Ad) (F (X (H (G (G b3))) Ae) (F (a5 3999 z7) (F (X (G (G (G b3))) Cn) (F (X (G (G (G b3))) Vk) a3))))))))))) Mu
set_option maxHeartbeats 0 in
lemma Mv:a6 bh bN bM aV cI 0x239249249218a2 9 [aW] X6 aj=true:=by decide +kernel
lemma Un:Z bh aj 9 [aW]:=d0 (I (I i2)) (F Aa (F Ab (F I1 (F H9 (F I0 (F Ac (F Ad (F Ae (F (a5 4063 z7) a3))))))))) Mv
lemma Uo:Z bh aj 9 []:=e0 aW (I (G (G b3))) Um (d9 (J (G (G b3))) Un)
lemma Ow:N bh aj 9:=p0 Uo
lemma C4:N ch az 9:=V (H (I (G b3))) Ow
lemma Ox:Z Y (B 3837) 13 (B 3837):=c6 c4 c7 (G (I (G b3))) (X (I (I (G b3))) C4)
lemma Oy:Z Y aO 13 aO:=c6 c4 c7 (J (I (G b3))) (X (I (I (H b8))) y2)
lemma Oz:Z Y (B 4029) 13 (B 4029):=c6 c4 c7 (H (J (G b3))) (X (G (J (G b3))) y2)
lemma Pa:Z Y aL 13 aL:=c6 c4 c7 (I (J (G b3))) (X (I (J (I a8))) y2)
lemma Pb:Z Y (B 3069) 13 (B 3069):=c6 c4 c7 (J (J (G b3))) (X (H (H (I b3))) w3)
lemma Pc:Z Y ai 13 ai:=c6 c4 c7 (G (H (I b3))) w3
lemma Ks:a6 2470 164 2306 511 0 0 4 [] S1 ap=true:=by decide +kernel
lemma Af:N 2470 ap 4:=c2 (J (I i2)) a3 Ks
lemma Kt:a6 cD 36507222180 4294969602 cc cV 0x228a2 7 [] S2 an=true:=by decide +kernel
lemma Ag:N cD an 7:=c2 (H (J i2)) (F (X (G (G (G a8))) Z4) (F (X (G (G (G a8))) Af) (F (X (G (G (G a8))) t7) a3))) Kt
lemma I2:N bP an 7:=V (I (H (I b3))) Ag
lemma Pd:N 23628087318 ap 6:=V (J (H (I b3))) d5
lemma Pe:N cQ ap 6:=V (H (G (I b3))) d5
lemma Ah:N eU ag 4:=V (G (G (I b3))) s1
lemma Ku:a6 en 36511416500 21484801282 aV bs 0x259658e38a2 10 [] S3 an=true:=by decide +kernel
lemma Pf:N en an 10:=c2 (G (J i2)) (F I2 (F Ag (F (X (G (G (G a8))) Pd) (F (X (G (G (G a8))) Pe) (F (X (G (G (G a8))) Z5) (F (X (I (G (G a8))) Ah) (F (X (G (G (G a8))) Af) a3))))))) Ku
lemma Pg:Z Y (B 3962) 13 (B 3962):=c6 c4 c7 (I (G (I b3))) (X (J (G (I b3))) Pf)
lemma Ai:b7 cX 3:=d6 (V (H (I (I b3))) (c0 Da))
lemma Kv:a6 dq 35186016256 18262261760 cc 32 33 5 [] S4 ah=true:=by decide +kernel
lemma I3:N dq ah 5:=c2 (I (J i2)) (F (a5 4079 Ai) a3) Kv
lemma C5:N ds ag 5:=V (G (I (I b3))) I3
lemma Ph:b7 30534533148 4:=d6 (V (I (I (I b3))) (c0 D7))
lemma Kw:a6 bQ dE eK bk 2080 2209 7 [] S5 ag=true:=by decide +kernel
lemma y3:N bQ ag 7:=c2 (J (J i2)) (F C5 (F (a5 4094 Ph) a3)) Kw
lemma I4:N dH al 7:=V (J (I (I b3))) y3
lemma Kx:a6 cG di fk cc 32 32 5 [] S6 ah=true:=by decide +kernel
lemma Aj:N cG ah 5:=c2 (H (H i3)) (F j7 a3) Kx
lemma C6:N dp ag 5:=V (G (J (I b3))) I3
lemma v7:b7 cB 4:=d6 (V (I (J (I b3))) (c0 Db))
lemma Ky:a6 cy ez eJ bk 2080 2144 6 [] S7 ag=true:=by decide +kernel
lemma Pi:N cy ag 6:=c2 (G (H i3)) (F C6 (F (a5 4094 v7) a3)) Ky
lemma Kz:a6 dM 4194352 8391680 511 0 0 3 [] S8 ak=true:=by decide +kernel
lemma C7:N dM ak 3:=c2 (I (H i3)) a3 Kz
lemma Pj:N 37580963875 ak 3:=V (H (H (J b3))) C7
lemma I5:N eh ak 3:=V (G (H (J b3))) C7
lemma I6:N dI al 5:=V (I (H (J b3))) I3
lemma Ak:N er al 4:=V (J (H (J b3))) j7
set_option maxHeartbeats 0 in
lemma La:a6 bt cq ct bo bs 0x248e5964862 9 [] S9 ak=true:=by decide +kernel
lemma Pk:N bt ak 9:=c2 (J (H i3)) (F z4 (F (X (H (G (J b3))) I4) (F (X (I (I (I a8))) m8) (F Pj (F I5 (F (X (H (G (J b3))) I6) (F (X (H (G (J b3))) Ak) a3))))))) La
lemma Lb:a6 eg 553648160 42729475 dz 32 32 4 [] T0 ak=true:=by decide +kernel
lemma Al:N eg ak 4:=c2 (H (G i3)) (F I5 a3) Lb
lemma Ui:b7 dT 5:=d6 (V (G (G (J b3))) (c0 q7))
lemma Uj:N ea ak 4:=V (I (G (J b3))) Al
lemma Lc:a6 dQ 826278064 42732611 aV bU 0x8e28e3 8 [] T1 ak=true:=by decide +kernel
lemma I7:N dQ ak 8:=c2 (G (G i3)) (F (X (I (I (I a8))) J6) (F Al (F (a5 2046 Ui) (F Uj a3)))) Lc
lemma Pl:N 2275 al 4:=V (J (G (J b3))) s1
lemma Ud:b7 23622320150 3:=d6 (V (H (I (J b3))) (c0 C3))
lemma Ue:b7 dU 3:=d6 (V (G (I (J b3))) (c0 Ud))
abbrev Jv:=g2 cn dJ T2 ak
abbrev Jy:=x8 cn dJ eM bc bx
abbrev H5:=k3 bc bx eY 11 [] cn Jv
abbrev m4:=H5.flatMap (fun s=>g7 cn bc bx 10 (true,s))
abbrev m3:=C0 cn dJ eM bc bx 10
set_option maxHeartbeats 0 in
lemma Is:(m4.take 2).all (m3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma It:((m4.drop 2).take 1).all (m3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Iu:((m4.drop 3).take 4).all (m3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Iv:((m4.drop 7).take 1).all (m3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Iw:((m4.drop 8).take 3).all (m3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ix:((m4.drop 11).take 2).all (m3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Iy:((m4.drop 13).take 4).all (m3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Iz:((m4.drop 17).take 5).all (m3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ja:((m4.drop 22).take 3).all (m3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jb:(m4.drop 25).all (m3)=true:=by decide +kernel
lemma Js:m4.all (m3)=true:=q9 Is (e7 It (e7 Iu (e7 Iv (e7 Iw (e7 Ix (e7 Iy (e7 Iz (e7 Ja Jb))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ld:H5.all (Jy 11)=true:=E2 cn dJ eM bc bx 8 H5 (by decide +kernel) Js
lemma Am:N cn ak 11:=c2 (I (G i3)) (F n2 (F Pk (F z4 (F (X (I (I (I a8))) J5) (F I7 (F (X (I (I (I a8))) m8) (F (X (H (G (J b3))) Ak) (F (X (H (G (J b3))) Z1) (F (X (H (G (J b3))) Pl) (F (X (I (I (I a8))) J6) (F I5 (F (a5 2046 Y9) (F (X (H (G (J b3))) I6) (F (X (H (G (J b3))) I4) (F (a5 2046 Ue) a3))))))))))))))) Ld
lemma Pm:N bn ay 11:=V (I (I (J b3))) Am
lemma Pn:Z Y (B 3834) 13 (B 3834):=c6 c4 c7 (J (I (J b3))) (X (H (J (J b3))) Pm)
lemma Le:a6 bj bI bK aZ 32 32 12 [] T3 ak=true:=by decide +kernel
lemma Po:N bj ak 12:=c2 (J (G i3)) (F Am a3) Le
lemma Pp:Z Y (B 2042) 13 (B 2042):=c6 c4 c7 (G (J (J b3))) (X (I (J (J b3))) Po)
lemma Lf:a6 dk 16777352 167772739 dz 32 34 7 [] T4 an=true:=by decide +kernel
lemma An:N dk an 7:=c2 (H (I i3)) (F (X (I (G (G a8))) t5) a3) Lf
lemma Pq:N dk au 7:=V (J (J (J b3))) An
lemma I8:N bv au 8:=V (H (H (H a7))) y7
lemma I9:N cA ag 7:=V (G (H (H a7))) Z2
lemma C8:N eE ag 7:=V (I (H (H a7))) I9
lemma q4:N cH ag 4:=V (J (H (H a7))) j7
lemma y4:N ei ag 4:=V (H (G (H a7))) v5
lemma C9:b7 bL 5:=d6 (V (G (G (H a7))) (c0 l8))
lemma t6:b7 dB 5:=d6 (V (I (G (H a7))) (c0 l8))
set_option maxHeartbeats 0 in
lemma Lg:a6 bh bN bM aV bs 0x24925962862 10 [] T5 au=true:=by decide +kernel
lemma Pr:N bh au 10:=c2 (G (I i3)) (F Pq (F I8 (F (X (J (G (H a7))) C8) (F (X (J (G (H a7))) q4) (F (X (J (G (H a7))) y4) (F (a5 4030 C9) (F (a5 4030 t6) a3))))))) Lg
lemma Lh:a6 ej 45919240376 18421386819 aQ 32 32 11 [] T6 au=true:=by decide +kernel
lemma Ps:N ej au 11:=c2 (I (I i3)) (F Pr a3) Lh
lemma Pt:Z Y (B 4026) 13 (B 4026):=c6 c4 c7 (H (I (H a7))) (X (G (I (H a7))) Ps)
lemma Pu:N 15267267470 aq 8:=V (I (I (H a7))) n2
lemma Ao:N cN ax 4:=V (J (I (H a7))) t7
lemma Pv:N 13086228492 ax 4:=V (H (J (H a7))) j7
lemma Ap:N fh aq 3:=V (G (J (H a7))) C7
lemma Li:a6 bQ dE eK bk bU 0x9238e3 8 [] T7 aq=true:=by decide +kernel
lemma Aq:N bQ aq 8:=c2 (J (I i3)) (F (X (I (J (H a7))) Ao) (F (X (I (J (H a7))) Dc) (F (X (I (J (H a7))) Pv) (F Ap a3)))) Li
lemma Lj:a6 eD dE 21612201728 0xffffffffffffff 32 32 9 [] T8 aq=true:=by decide +kernel
lemma Pw:N eD aq 9:=c2 (H (J i3)) (F Aq a3) Lj
lemma Lk:a6 eB 11077156892 21646278658 bo 32 32 9 [] T9 aq=true:=by decide +kernel
lemma Px:N eB aq 9:=c2 (G (J i3)) (F Aq a3) Lk
lemma J0:b7 dS 5:=d6 (V (J (J (H a7))) (c0 q7))
lemma Py:N 6293016 aq 3:=V (H (H (G a7))) C7
lemma Ll:a6 fc 339738780 171443970 aV bU 0x9248a3 8 [] U0 aq=true:=by decide +kernel
lemma Pz:N fc aq 8:=c2 (I (J i3)) (F (X (G (H (G a7))) t5) (F (a5 3582 J0) (F Py (F Ap a3)))) Ll
lemma Lm:a6 eA 11077157020 21646280450 bc bz 0x9659a28618a2 11 [] U1 aq=true:=by decide +kernel
lemma Qa:N eA aq 11:=c2 (J (J i3)) (F J7 (F Pu (F Pw (F Px (F Pz (F (X (I (J (H a7))) Ao) (F (a5 3582 j8) (F (a5 3582 J0) a3)))))))) Lm
lemma Qb:Z Y (B 3578) 13 (B 3578):=c6 c4 c7 (I (H (G a7))) (X (J (H (G a7))) Qa)
lemma J1:N bX ay 8:=V (H (G (G a7))) n2
lemma D0:N bv ar 8:=V (G (G (G a7))) J1
lemma Qc:N dt ar 6:=V (I (G (G a7))) z4
lemma Qd:N 425984025 ao 5:=V (J (G (G a7))) I6
set_option maxHeartbeats 0 in
lemma Ln:a6 ee 826277944 144965633 bk 32 33 7 [] U2 ao=true:=by decide +kernel
lemma Ar:N ee ao 7:=c2 (H (H i4)) (F Qd a3) Ln
lemma Qe:N 494141469 ao 7:=V (H (I (G a7))) Ar
lemma Qf:N 26850099225 ao 5:=V (G (I (G a7))) Aj
lemma Uf:N dc ao 4:=V (I (I (G a7))) t7
lemma Lo:a6 eC 8946450460 22686203905 bo bU 0x921862 9 [] U3 ar=true:=by decide +kernel
lemma Qg:N eC ar 9:=c2 (G (H i4)) (F Qc (F (X (J (I (G a7))) y3) (F (X (H (J (G a7))) Qe) (F (X (H (J (G a7))) Uf) a3)))) Lo
lemma Qh:N 31632773120 aM 9:=V (G (J (G a7))) Qg
lemma Qi:N cs ao 6:=V (I (J (G a7))) m6
lemma J2:N 19327354002 ag 4:=V (J (J (G a7))) s0
lemma As:N 1235 ao 4:=V (H (H (I a7))) s1
set_option maxHeartbeats 0 in
lemma Lp:a6 dK 10741612700 22552512323 dm bs 0x249649248e3 10 [] U4 ar=true:=by decide +kernel
lemma At:N dK ar 10:=c2 (I (H i4)) (F (X (H (J (G a7))) Qi) (F (X (J (I (G a7))) t4) (F (X (J (I (G a7))) C5) (F (a5 3070 q7) (F (X (H (J (G a7))) Qf) (F (X (H (J (G a7))) As) (F (a5 3070 J0) a3))))))) Lp
lemma Qj:N cH ah 4:=V (G (H (I a7))) j7
lemma Qk:N 153354249 ah 4:=V (I (H (I a7))) s1
lemma Ql:N dZ ah 4:=V (J (H (I a7))) v5
lemma Qm:N 460064448 ah 6:=V (H (G (I a7))) y0
lemma Lq:a6 dj 289407128 170657347 cv bZ 0x8628a38e3 8 [] U5 ah=true:=by decide +kernel
lemma Qn:N dj ah 8:=c2 (J (H i4)) (F Qj (F Qk (F Ql (F (a5 4079 t6) (F (a5 4079 j8) (F Qm a3)))))) Lq
lemma Au:N dj ag 8:=V (G (G (I a7))) Qn
lemma Lr:a6 bF fa fj aV 2080 2210 8 [] U6 ar=true:=by decide +kernel
lemma Av:N bF ar 8:=c2 (H (G i4)) (F (a5 3070 j8) (F (a5 3070 t1) a3)) Lr
lemma Ug:N 452986587 ao 7:=V (I (G (I a7))) I1
lemma Ls:a6 eV 826278072 179048003 eW bz 0x8a4925961862 10 [] U7 ar=true:=by decide +kernel
lemma Qo:N eV ar 10:=c2 (G (G i4)) (F (X (H (J (G a7))) Ar) (F (X (J (I (G a7))) Au) (F Av (F (X (J (I (G a7))) q4) (F (X (H (J (G a7))) As) (F (a5 3070 j8) (F (a5 3070 t1) (F (X (H (J (G a7))) Ug) a3)))))))) Ls
lemma Aw:b7 ek 10:=d6 (V (J (G (I a7))) (c0 v6))
lemma Lt:a6 dn 45906886840 17358663170 dP 32 31 10 [] U8 a1=true:=by decide +kernel
lemma Qp:Z dn a1 10 []:=d0 (I (G i4)) (F (c0 Aw) a3) Lt
lemma Ax:b7 dn 10:=d6 (p0 Qp)
lemma Ay:N cD ag 6:=V (H (I (I a7))) m6
lemma Qq:N 25087967255 ay 8:=V (G (I (I a7))) I7
lemma Qr:N 391906775 ay 8:=V (I (I (I a7))) I7
lemma Qs:N cL az 4:=V (J (I (I a7))) z9
set_option maxHeartbeats 0 in
lemma Lu:a6 bj bI bK aZ bs 0x269a59a28a4 11 [] U9 ay=true:=by decide +kernel
lemma Qt:Z bj ay 11 []:=d0 (J (G i4)) (F (X (H (J (I a7))) Ay) (F Qq (F Qr (F (X (H (J (I a7))) v5) (F (X (H (J (I a7))) C6) (F (X (H (J (I a7))) Ah) (F (X (G (J (I a7))) Qs) a3))))))) Lu
lemma Lv:a6 fg 83886092 dW 255 0 0 3 [] V0 a1=true:=by decide +kernel
lemma Qu:b7 fg 3:=j0 (H (I i4)) a3 Lv
lemma Lw:a6 ff 83886092 137625601 cc 32 33 5 [] V1 aA=true:=by decide +kernel
lemma Qv:N ff aA 5:=c2 (G (I i4)) (F (a5 3831 Qu) a3) Lw
lemma Lx:a6 eS 8673820684 5506334721 bk 32 33 7 [] V2 aA=true:=by decide +kernel
lemma Qw:N eS aA 7:=c2 (I (I i4)) (F Qv a3) Lx
lemma Az:N cz au 7:=V (I (J (I a7))) Qw
lemma Ba:N 13372659 ag 6:=V (J (J (I a7))) y0
lemma Ly:a6 fe 67108876 171442178 dz 0 0 4 [] V3 aA=true:=by decide +kernel
lemma Qx:N fe aA 4:=c2 (J (I i4)) a3 Ly
lemma Qy:N ea au 4:=V (H (H (J a7))) Qx
lemma Lz:a6 eo ex 18262789187 cv bU 0x922861 9 [] V4 au=true:=by decide +kernel
lemma Qz:N eo au 9:=c2 (H (J i4)) (F Az (F (X (J (G (H a7))) I9) (F (X (J (G (H a7))) Ba) (F Qy a3)))) Lz
lemma Ma:a6 bj bI bK aZ 32 33 11 [bi] V5 au=true:=by decide +kernel
lemma Ra:Z bj au 11 [bi]:=d0 (G (J i4)) (F Qz a3) Ma
lemma Rb:N 59070221815 ar 10:=V (G (H (J a7))) At
lemma Mb:a6 bj bI bK aZ 32 32 11 [aW,bi] V6 ar=true:=by decide +kernel
lemma Rc:Z bj ar 11 [aW,bi]:=d0 (I (J i4)) (F Rb a3) Mb
lemma Mc:a6 bj bI bK aZ 32 34 11 [aW,bi,aT] V7 ak=true:=by decide +kernel
lemma Rd:Z bj ak 11 [aW,bi,aT]:=d0 (J (J i4)) (F n2 a3) Mc
lemma Md:a6 cA 36507222192 18253614147 bk 32 32 8 [] V8 an=true:=by decide +kernel
lemma Re:N cA an 8:=c2 (H (H i8)) (F I2 a3) Md
lemma Rf:N 41875933671 an 8:=V (I (H (J a7))) Re
lemma Me:a6 bj bI bK aZ 32 34 11 [aW,bi,aT,aX] V9 an=true:=by decide +kernel
lemma Rg:Z bj an 11 [aW,bi,aT,aX]:=d0 (G (H i8)) (F Rf a3) Me
lemma Mf:a6 cy ez eJ bk 32 32 5 [] W0 a1=true:=by decide +kernel
lemma Rh:b7 cy 5:=j0 (I (H i8)) (F v7 a3) Mf
lemma D1:b7 cY 5:=d6 (V (J (H (J a7))) (c0 Rh))
lemma Mx:a6 bt cq ct bo cU eX 8 [] X8 au=true:=by decide +kernel
lemma Us:Z bt au 8 []:=d0 (J (H i8)) (F (X (J (G (H a7))) m8) (F (a5 4030 C9) (F (a5 4030 v7) (F (a5 4030 D1) (F Az a3))))) Mx
lemma Nd:a6 bt cq ct bo cU eX 8 [aW] Y4 ak=true:=by decide +kernel
lemma Vd:Z bt ak 8 [aW]:=d0 (H (G i8)) (F (X (I (I (I a8))) m8) (F (a5 2046 C9) (F (a5 2046 v7) (F (a5 2046 D1) (F (X (H (G (J b3))) I4) a3))))) Nd
lemma Nh:a6 bt cq ct bo bz 0x8a39238e2862 8 [aW,aX] Y7 an=true:=by decide +kernel
lemma Vh:Z bt an 8 [aW,aX]:=d0 (G (G i8)) (F (a5 3966 Cq) (F (X (G (G (G a8))) Cs) (F (a5 3966 z5) (F (X (I (G (G a8))) m8) (F (a5 3966 Z0) (F (a5 3966 Ai) (F (a5 3966 v7) (F (a5 3966 D1) a3)))))))) Nh
lemma Ni:a6 bt cq ct bo bU 0x8a38a3 8 [aW,bd,aX] Y8 ag=true:=by decide +kernel
lemma Vi:Z bt ag 8 [aW,bd,aX]:=d0 (I (G i8)) (F m8 (F (a5 4094 C9) (F (a5 4094 v7) (F (a5 4094 D1) a3)))) Ni
lemma Ve:Z bt ag 8 [aW,aX]:=e0 bd (H (G (J a7))) Vh (d9 (G (G (J a7))) Vi)
lemma Ut:Z bt ag 8 [aW]:=e0 aX (I (J (H b8))) Vd (d9 (I (G (J a7))) Ve)
lemma Uu:Z bt ag 8 []:=e0 aW (J (G (J a7))) Us (d9 (J (G (G b3))) Ut)
lemma Ri:N bt ag 8:=p0 Uu
lemma Bb:N eI ag 6:=V (H (I (J a7))) y0
set_option maxHeartbeats 0 in
lemma Mg:a6 bj bI bK aZ bz 0x9259659a28e4 11 [aW,bd,bi,aT,aX] W1 ag=true:=by decide +kernel
lemma Rj:Z bj ag 11 [aW,bd,bi,aT,aX]:=d0 (J (G i8)) (F Ay (F I9 (F Ri (F m8 (F C6 (F (a5 4094 t6) (F (a5 4094 t1) (F Bb a3)))))))) Mg
lemma Rk:Z bj ag 11 [aW,bi,aT,aX]:=e0 bd (H (G (J a7))) Rg (d9 (G (I (J a7))) Rj)
lemma Rl:Z bj ag 11 [aW,bi,aT]:=e0 aX (I (J (H b8))) Rd (d9 (I (I (J a7))) Rk)
lemma Rm:Z bj ag 11 [aW,bi]:=e0 aT (J (I (J a7))) Rc (d9 (H (J (J a7))) Rl)
lemma Rn:Z bj ag 11 [bi]:=e0 aW (J (G (J a7))) Ra (d9 (G (J (J a7))) Rm)
lemma Ro:Z bj ag 11 []:=e0 bi (I (J (J a7))) Qt (d9 (J (J (J a7))) Rn)
lemma Bc:N bj ag 11:=p0 Ro
lemma Rp:N 53700403200 ao 6:=V (H (H (H b2))) m6
lemma Rq:b7 27924211328 7:=d6 (V (G (H (H b2))) (c0 m7))
lemma Mh:a6 cm eu eO cT 32 32 7 [] W2 aj=true:=by decide +kernel
lemma Rr:N cm aj 7:=c2 (H (I i8)) (F Cv a3) Mh
lemma Rs:N cx ao 7:=V (I (H (H b2))) Rr
abbrev Q3:=g2 Y bH W3 aN
abbrev Jz:=x8 Y bH bS aP bC
abbrev Nj:List e3:=[⟨0,Nat.sub fo (c9 Q3),Q3⟩]
lemma Mi:Nj.all (Jz 13)=true:=by decide +kernel
lemma Rt:Z Y aN 13 aN:=K5 (G (I i8)) (F (X (J (H (H b2))) D0) (F (X (H (G (H b2))) Qh) (F (X (J (H (H b2))) At) (F (X (J (H (H b2))) Qo) (F (a5 3066 Ax) (F (X (G (G (H b2))) Bc) (F (X (I (G (H b2))) Rp) (F (X (G (G (H b2))) y3) (F (a5 3066 Rq) (F (X (I (G (H b2))) Rs) (F (X (J (H (H b2))) Av) (F (X (I (G (H b2))) z3) (F (a5 3066 j8) a3))))))))))))) Mi
lemma Bd:b7 bX 7:=d6 (V (J (G (H b2))) (c0 m7))
lemma y5:b7 bv 7:=d6 (V (H (I (H b2))) (c0 Bd))
lemma J3:N 419432025 ag 5:=V (G (I (H b2))) Aj
lemma Mw:a6 bh bN bM aV bC cS 9 [] X7 ar=true:=by decide +kernel
lemma Up:Z bh ar 9 []:=d0 (I (I i8)) (F (X (J (I (G a7))) t4) (F (a5 3070 y5) (F (X (J (I (G a7))) C8) (F (X (J (I (G a7))) o9) (F (X (J (I (G a7))) y1) (F (X (J (I (G a7))) y4) (F (X (J (I (G a7))) t5) (F (X (J (I (G a7))) J3) (F (a5 3070 t6) (F (X (J (I (G a7))) q4) (F (X (J (I (G a7))) J2) (F (a5 3070 j8) (F D0 a3))))))))))))) Mw
lemma Nc:a6 bh bN bM aV bC cS 9 [aT] Y3 au=true:=by decide +kernel
lemma Vb:Z bh au 9 [aT]:=d0 (J (I i8)) (F (X (J (G (H a7))) t4) (F (a5 4030 y5) (F (X (J (G (H a7))) C8) (F (X (J (G (H a7))) o9) (F (X (J (G (H a7))) y1) (F (X (J (G (H a7))) y4) (F (X (J (G (H a7))) t5) (F (X (J (G (H a7))) J3) (F (a5 4030 t6) (F (X (J (G (H a7))) q4) (F (X (J (G (H a7))) J2) (F (a5 4030 j8) (F I8 a3))))))))))))) Nc
lemma Nf:a6 bh bN bM aV bC fp 9 [aW,aT] Y5 an=true:=by decide +kernel
lemma Vf:Z bh an 9 [aW,aT]:=d0 (H (J i8)) (F (X (I (G (G a8))) t4) (F (a5 3966 y5) (F (X (I (G (G a8))) C8) (F (X (I (G (G a8))) o9) (F (X (I (G (G a8))) y1) (F (X (I (G (G a8))) y4) (F (X (I (G (G a8))) t5) (F (X (I (G (G a8))) J3) (F (a5 3966 t6) (F (X (I (G (G a8))) q4) (F (X (I (G (G a8))) J2) (F (a5 3966 j8) (F An a3))))))))))))) Nf
lemma Ng:a6 bh bN bM aV cI 0x23923924924862 9 [aW,bd,aT] Y6 ag=true:=by decide +kernel
lemma Vg:Z bh ag 9 [aW,bd,aT]:=d0 (G (J i8)) (F t4 (F (a5 4094 y5) (F o9 (F y1 (F y4 (F t5 (F (a5 4094 t6) (F q4 (F (a5 4094 j8) a3))))))))) Ng
lemma Vc:Z bh ag 9 [aW,aT]:=e0 bd (H (G (J a7))) Vf (d9 (I (I (H b2))) Vg)
lemma Uq:Z bh ag 9 [aT]:=e0 aW (J (G (J a7))) Vb (d9 (J (I (H b2))) Vc)
lemma Ur:Z bh ag 9 []:=e0 aT (J (I (J a7))) Up (d9 (H (J (H b2))) Uq)
lemma D2:N bh ag 9:=p0 Ur
lemma y6:N cZ aw 9:=V (G (J (H b2))) D2
lemma Be:N ch ag 9:=V (I (J (H b2))) D2
lemma Ru:N bX aq 8:=V (J (J (H b2))) J1
lemma Mj:a6 bn bY bW bc 32 33 10 [] W4 aq=true:=by decide +kernel
lemma Rv:Z bn aq 10 []:=d0 (J (J i8)) (F Ru a3) Mj
lemma Mk:a6 bn bY bW bc 32 33 10 [aS] W5 au=true:=by decide +kernel
lemma Rw:Z bn au 10 [aS]:=d0 (l9 (H q5)) (F I8 a3) Mk
lemma Ml:a6 bn bY bW bc 32 33 10 [aW,aS] W6 ar=true:=by decide +kernel
lemma Rx:Z bn ar 10 [aW,aS]:=d0 (p3 (H q5)) (F D0 a3) Ml
lemma Mm:a6 bn bY bW bc 32 33 10 [aW,aS,aT] W7 ay=true:=by decide +kernel
lemma Ry:Z bn ay 10 [aW,aS,aT]:=d0 (l9 (G q5)) (F J1 a3) Mm
lemma Mn:a6 bn bY bW bc 32 33 10 [aW,bi,aS,aT] W8 an=true:=by decide +kernel
lemma Rz:Z bn an 10 [aW,bi,aS,aT]:=d0 (p3 (G q5)) (F y7 a3) Mn
lemma Bf:N eR ag 4:=V (H (H (G b2))) t7
set_option maxHeartbeats 0 in
lemma Mo:a6 bn bY bW bc bz 0x9239659628a2 10 [aW,bd,bi,aS,aT] W9 ag=true:=by decide +kernel
lemma Sa:Z bn ag 10 [aW,bd,bi,aS,aT]:=d0 (l9 (I q5)) (F (a5 4094 Bd) (F y3 (F (a5 4094 y5) (F Bf (F o9 (F q4 (F Bb (F C5 a3)))))))) Mo
lemma Sb:Z bn ag 10 [aW,bi,aS,aT]:=e0 bd (H (G (J a7))) Rz (d9 (G (H (G b2))) Sa)
lemma Sc:Z bn ag 10 [aW,aS,aT]:=e0 bi (I (J (J a7))) Ry (d9 (I (H (G b2))) Sb)
lemma Sd:Z bn ag 10 [aW,aS]:=e0 aT (J (I (J a7))) Rx (d9 (J (H (G b2))) Sc)
lemma Se:Z bn ag 10 [aS]:=e0 aW (J (G (J a7))) Rw (d9 (H (G (G b2))) Sd)
lemma Sf:Z bn ag 10 []:=e0 aS (G (G (G b2))) Rv (d9 (G (H (H b3))) Se)
lemma Sg:N bn ag 10:=p0 Sf
lemma Sh:N 59993193920 aw 11:=V (I (G (G b2))) Bc
lemma Si:N 40802347392 aw 6:=V (J (G (G b2))) m6
lemma Sj:N 30541987840 aw 7:=V (H (I (G b2))) y3
lemma Sk:N 63265546240 aw 8:=V (G (I (G b2))) K0
lemma Sl:N 38168168640 ah 6:=V (I (I (G b2))) m6
lemma Mp:a6 ev 37060870272 1116473408 bk 32 32 7 [] X0 ah=true:=by decide +kernel
lemma Sm:N ev ah 7:=c2 (p3 (I q5)) (F Sl a3) Mp
lemma Sn:N 15036113792 aw 7:=V (J (I (G b2))) Sm
lemma Bg:N eQ aw 9:=V (H (J (G b2))) Be
lemma So:N 2622090 ag 4:=V (G (J (G b2))) s1
lemma Ub:N 218157056 aw 4:=V (I (J (G b2))) H8
lemma Uc:b7 234881934 5:=d6 (V (J (J (G b2))) (c0 q7))
abbrev Q4:=g2 Y bH X1 (B 4090)
abbrev Ka:=x8 Y bH bS aP aY
abbrev H6:List e3:=[⟨0,Nat.sub dO (c9 Q4),Q4⟩]
abbrev e9:=H6.flatMap (fun s=>g7 Y aP aY 12 (true,s))
abbrev g4:=C0 Y bH bS aP aY 12
abbrev g1:=C0 Y bH bS aP aY 11
abbrev G4:=(e9.take 1).flatMap (g7 Y aP aY 11)
set_option maxHeartbeats 0 in
lemma Gf:(G4.take 27).all (g1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Gg:(G4.drop 27).all (g1)=true:=by decide +kernel
lemma Hh:G4.all (g1)=true:=q9 Gf Gg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jc:(e9.take 1).all (g4)=true:=t8 Y bH bS aP aY 9 (e9.take 1) (by decide +kernel) Hh
set_option maxHeartbeats 0 in
lemma Jd:((e9.drop 1).take 1).all (g4)=true:=by decide +kernel
abbrev r9:=((e9.drop 2).take 1).flatMap (g7 Y aP aY 11)
set_option maxHeartbeats 0 in
lemma Gh:(r9.take 3).all (g1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Gi:((r9.drop 3).take 4).all (g1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Gj:((r9.drop 7).take 4).all (g1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Gk:((r9.drop 11).take 11).all (g1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Gl:((r9.drop 22).take 10).all (g1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Gm:(r9.drop 32).all (g1)=true:=by decide +kernel
lemma Hi:r9.all (g1)=true:=q9 Gh (e7 Gi (e7 Gj (e7 Gk (e7 Gl Gm))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Je:((e9.drop 2).take 1).all (g4)=true:=t8 Y bH bS aP aY 9 ((e9.drop 2).take 1) (by decide +kernel) Hi
set_option maxHeartbeats 0 in
lemma Jf:((e9.drop 3).take 1).all (g4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jg:((e9.drop 4).take 1).all (g4)=true:=by decide +kernel
abbrev x5:=((e9.drop 5).take 1).flatMap (g7 Y aP aY 11)
set_option maxHeartbeats 0 in
lemma Gn:(x5.take 10).all (g1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Go:((x5.drop 10).take 16).all (g1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Gp:((x5.drop 26).take 6).all (g1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Gq:(x5.drop 32).all (g1)=true:=by decide +kernel
lemma Hj:x5.all (g1)=true:=q9 Gn (e7 Go (e7 Gp Gq))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jh:((e9.drop 5).take 1).all (g4)=true:=t8 Y bH bS aP aY 9 ((e9.drop 5).take 1) (by decide +kernel) Hj
abbrev G5:=((e9.drop 6).take 1).flatMap (g7 Y aP aY 11)
set_option maxHeartbeats 0 in
lemma Gr:(G5.take 20).all (g1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Gs:(G5.drop 20).all (g1)=true:=by decide +kernel
lemma Hk:G5.all (g1)=true:=q9 Gr Gs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ji:((e9.drop 6).take 1).all (g4)=true:=t8 Y bH bS aP aY 9 ((e9.drop 6).take 1) (by decide +kernel) Hk
abbrev G6:=((e9.drop 7).take 1).flatMap (g7 Y aP aY 11)
set_option maxHeartbeats 0 in
lemma Gt:(G6.take 25).all (g1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Gu:(G6.drop 25).all (g1)=true:=by decide +kernel
lemma Hl:G6.all (g1)=true:=q9 Gt Gu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jj:((e9.drop 7).take 1).all (g4)=true:=t8 Y bH bS aP aY 9 ((e9.drop 7).take 1) (by decide +kernel) Hl
set_option maxHeartbeats 0 in
lemma Jk:((e9.drop 8).take 4).all (g4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jl:((e9.drop 12).take 1).all (g4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ie:((e9.drop 13).take 2).all (g4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma If:((e9.drop 15).take 2).all (g4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ig:((e9.drop 17).take 2).all (g4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ih:((e9.drop 19).take 3).all (g4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ii:((e9.drop 22).take 10).all (g4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ij:((e9.drop 32).take 3).all (g4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ik:((e9.drop 35).take 1).all (g4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Il:((e9.drop 36).take 1).all (g4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Im:(e9.drop 37).all (g4)=true:=by decide +kernel
lemma Jt:e9.all (g4)=true:=q9 Jc (e7 Jd (e7 Je (e7 Jf (e7 Jg (e7 Jh (e7 Ji (e7 Jj (e7 Jk (e7 Jl (e7 Ie (e7 If (e7 Ig (e7 Ih (e7 Ii (e7 Ij (e7 Ik (e7 Il Im)))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mq:H6.all (Ka 13)=true:=E2 Y bH bS aP aY 10 H6 (by decide +kernel) Jt
lemma Sp:Z Y (B 4090) 13 (B 4090):=K5 (l9 (J q5)) (F (X (H (H (I b2))) Sg) (F (a5 4090 Ax) (F (X (G (H (I b2))) Sh) (F (X (G (H (I b2))) Si) (F (X (H (H (I b2))) t4) (F (X (G (H (I b2))) Sj) (F (X (H (H (I b2))) Au) (F (X (G (H (I b2))) Sk) (F (X (G (H (I b2))) Sn) (F (X (G (H (I b2))) Bg) (F (X (H (H (I b2))) q4) (F (X (H (H (I b2))) Pi) (F (X (H (H (I b2))) Bf) (F (X (H (H (I b2))) v5) (F (a5 4090 D7) (F (X (H (H (I b2))) C5) (F (X (H (H (I b2))) m8) (F (X (H (H (I b2))) C6) (F (X (H (H (I b2))) So) (F (X (H (H (I b2))) Ba) (F (a5 4090 j8) (F (a5 4090 q7) (F (X (G (H (I b2))) Ub) (F (a5 4090 Uc) a3)))))))))))))))))))))))) Mq
lemma Sq:Z Y an 13 an:=c6 c4 c7 (I (H (I b2))) I2
lemma Sr:Z Y ay 13 ay:=c6 c4 c7 (J (H (I b2))) (X (H (J (I a7))) Be)
lemma Ss:Z Y ak 13 ak:=c6 c4 c7 (H (G (I b2))) n2
lemma Su:Z Y au 13 au:=c6 c4 c7 (G (G (I b2))) (X (J (G (H a7))) D2)
lemma Sv:Z Y aq 13 aq:=c6 c4 c7 (I (G (I b2))) J7
lemma Sw:Z Y ar 13 ar:=c6 c4 c7 (J (G (I b2))) D0
lemma Sx:Z Y ag 13 ag:=c6 c4 c7 (H (I (I b2))) D2
lemma Sy:Z Y (B 3935) 13 (B 3935):=c6 c4 c7 (G (I (I b2))) (X (I (I (I b2))) y9)
lemma Sz:Z Y (B 3807) 13 (B 3807):=c6 c4 c7 (J (I (I b2))) (X (H (J (I b2))) C4)
lemma Ta:Z Y aK 13 aK:=c6 c4 c7 (G (J (I b2))) Dd
lemma Mr:a6 cC 45650804904 1241516611 bo 32 32 9 [] X2 ai=true:=by decide +kernel
lemma Tb:N cC ai 9:=c2 (p3 (J q5)) (F y2 a3) Mr
lemma J4:N cC aB 9:=V (I (J (I b2))) Tb
lemma Tc:Z Y aE 13 aE:=c6 c4 c7 (J (J (I b2))) (X (G (G (G b3))) J4)
lemma Td:Z Y aH 13 aH:=c6 c4 c7 (H (H (J b2))) Cx
lemma Te:Z Y (B 3039) 13 (B 3039):=c6 c4 c7 (G (H (J b2))) (X (I (H (J b2))) y9)
lemma Tf:Z Y aj 13 aj:=c6 c4 c7 (J (H (J b2))) y9
lemma Tg:Z Y (B 3951) 13 (B 3951):=c6 c4 c7 (H (G (J b2))) (X (G (G (J b2))) D8)
lemma Th:Z Y (B 3823) 13 (B 3823):=c6 c4 c7 (I (G (J b2))) (X (J (G (J b2))) C4)
lemma Ti:Z Y aJ 13 aJ:=c6 c4 c7 (H (I (J b2))) De
lemma Tj:Z Y (B 4015) 13 (B 4015):=c6 c4 c7 (G (I (J b2))) (X (I (I (J b2))) J4)
lemma Tk:Z Y aG 13 aG:=c6 c4 c7 (J (I (J b2))) Cy
lemma Tl:Z Y (B 3055) 13 (B 3055):=c6 c4 c7 (H (J (J b2))) (X (G (J (J b2))) z3)
lemma Tm:Z Y ah 13 ah:=c6 c4 c7 (I (J (J b2))) (a5 4079 v6)
lemma Tn:Z Y (B 3963) 13 (B 3963):=c6 c4 c7 (J (J (J b2))) (X (H (H g9)) y6)
lemma To:Z Y (B 3835) 13 (B 3835):=c6 c4 c7 (G (H g9)) (X (I (H g9)) Bg)
lemma Tp:Z Y (B 2043) 13 (B 2043):=c6 c4 c7 (J (H g9)) (a5 2043 Aw)
lemma Tq:Z Y (B 4027) 13 (B 4027):=c6 c4 c7 (H (G g9)) (X (G (G g9)) y6)
lemma Tr:Z Y (B 3579) 13 (B 3579):=c6 c4 c7 (I (G g9)) (X (l9 (J (G g9))) y6)
lemma Ts:Z Y aM 13 aM:=c6 c4 c7 (p3 (J (G g9))) (X (H (I g9)) y6)
lemma Tt:Z Y aw 13 aw:=c6 c4 c7 (G (I g9)) y6
lemma Tu:Z Y ap 13 ap:=c6 c4 c7 (I (I g9)) D8
lemma Tv:Z Y az 13 az:=c6 c4 c7 (J (I g9)) C4
lemma Tw:Z Y al 13 al:=c6 c4 c7 (H (J g9)) (a5 2047 v6)
lemma Tx:Z Y aB 13 aB:=c6 c4 c7 (G (J g9)) J4
lemma Ty:Z Y ax 13 ax:=c6 c4 c7 (I (J g9)) (a5 3583 v6)
lemma Tz:Z Y ao 13 ao:=c6 c4 c7 (l9 (J (J g9))) z3
lemma Ua:Z Y (B 4095) 13 (B 4095):=c6 c4 c7 (p3 (J (J g9))) (a5 4095 v6)
abbrev Ho:List ℕ:=[3959,3831,2039,4023,3575,3063,4087,3965,3837,2045,4029,3581,3069,4093,3962,3834,2042,4026,3578,3066,4090,3966,3838,2046,4030,3582,3070,4094,3935,3807,2015,3999,3551,3039,4063,3951,3823,2031,4015,3567,3055,4079,3963,3835,2043,4027,3579,3067,4091,3967,3839,2047,4031,3583,3071,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hs:a2 Y d8 bS aP 0 0 13 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fu:(k3 aP 0 0 13 [] Y (g2 Y d8 [] a1)).all (fun s=>Ho.any (fun m=>s.ws.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fx:b7 Y 13:=Fw Hs c4 Fu (F Wq (F Wt (F Wu (F Wv (F Ww (F Xe (F On (F Ou (F Ox (F Oy (F Oz (F Pa (F Pb (F Pc (F Pg (F Pn (F Pp (F Pt (F Qb (F Rt (F Sp (F Sq (F Sr (F Ss (F Su (F Sv (F Sw (F Sx (F Sy (F Sz (F Ta (F Tc (F Td (F Te (F Tf (F Tg (F Th (F Ti (F Tj (F Tk (F Tl (F Tm (F Tn (F To (F Tp (F Tq (F Tr (F Ts (F Tt (F Tu (F Tv (F Tw (F Tx (F Ty (F Tz (F Ua a3))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev B9:List (Nat×Nat):=[(32,30),(32,34),(32,33),(30,35),(30,31),(14,16),(12,15),(12,17),(16,13),(2,0),(4,5),(3,1),(17,26),(16,24),(15,28),(14,27),(13,29),(12,25),(1,20),(3,18),(2,22),(5,21),(0,23),(4,19),(5,8),(4,6),(3,10),(2,9),(1,11),(0,7)]
abbrev p6:Nat:=8300241409
lemma N3:p6≠0/\p6≠Y:=by decide +kernel
lemma Fi:o7 (P3.map (fun p=>(p6:ℕ).testBit (6*p.1.val+p.2.val)))=p6:=by decide +kernel
lemma Gw:f5 B9 Y=Y:=by decide +kernel
lemma Ft:f5 B9 p6=d8&&&Y:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fs:(v8 Y).image (f5 B9)=v8 Y:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,G8 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(8300241409:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,e8 Y (v8 Y) (d4 o5 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Ht i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:d4 o5 i=0
      . exact Or.inl hx0
      . by_cases hx1:d4 o5 i=Y
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Gb P8 (Nat.le_of_not_lt h))
 have hfin:d4 (x7 C.gates o5) C.output=p6:=by
  rw [← Fi,d4,Gy,List.map_map]
  congr 1;unfold o5;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=F2 (nu2:=1) (Gz p6 C.gates hF N3.1 N3.2 12 o5 (v8 Y) P8 Ir hinv C.output hfin) hs (by rw [Dp];exact hN)
 have moved:=K8 B9 Y p6 13 1 (v8 Y) hb
 rw [Gw,Ft,Fs] at moved
 exact Fx moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Jr (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (8300241409:ℕ).testBit (6*u.val+v.val)) C):14 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124857__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def G9:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[2,9]⟩,⟨.or,[5,8]⟩,⟨.or,[11,12]⟩,⟨.and,[13,14]⟩,⟨.or,[0,15]⟩,⟨.or,[1,10]⟩,⟨.or,[5,16]⟩,⟨.and,[6,18]⟩,⟨.or,[16,17]⟩,⟨.and,[12,17]⟩,⟨.or,[6,20]⟩,⟨.not,[22]⟩,⟨.or,[19,23]⟩,⟨.or,[21,24]⟩],25⟩
theorem Jq:PEqualNP.MetaComplexity.FanInTwo G9:=by
 intro g hg
 simp only [G9,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124857__k14_aux
open PEqualNP.Outside.V_meta_124857__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124857__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8300241409 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8300241409 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨G9, Jq, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Jr C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
