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
namespace PEqualNP.Outside.V_meta_124764__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def f6:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>f6 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,f6 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,f6 k (nu - 1) (insert z av))
def h5:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>h5 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,h5 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,h5 u (un - 1) (insert z av0) av)
def Cv (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def j9 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Cv bop uop isU A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def f1:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (j9 bop uop false s z s'/\f1 nu zs s') \/
   (0 < nu/\j9 bop uop true s z s'/\f1 (nu - 1) zs s')
variable {bop uop goal}
theorem x4 {k nu1 nu2:ℕ} {av:Finset α} (h:f6 bop uop goal k nu1 av) (hle:nu1 ≤ nu2) :
  f6 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hle)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail hle⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem F5 {k n nu1 nu2:ℕ} {av:Finset α} (h:f6 bop uop goal k nu1 av)
  (hle:k ≤ n) (hnu:nu1 ≤ nu2):f6 bop uop goal n nu2 av:=by
 have h1:f6 bop uop goal k nu2 av:=x4 h hnu
 induction hle with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem A9 {k nu:ℕ} {av1 av2:Finset α} (h:f6 bop uop goal k nu av1) (hsub:av1 ⊆ av2) :
  f6 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem S6 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:h5 bop uop u un av0 av1) (hsub:av2 ⊆ av1):h5 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,ha,z,hz,ih tail⟩)
theorem Bw {u un m mn:ℕ} {av0 av:Finset α}
  (hr:h5 bop uop u un av0 av) (hb:f6 bop uop goal m mn av) :
  f6 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using x4 (A9 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
  . have hsub:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,hsub ▸ ih tail⟩)
theorem Bm {u un:ℕ} {av0 av:Finset α} (h:h5 bop uop u un av0 av) :
 h5 bop uop (u+1) un av0 av:=Or.inl h
theorem Bn {u un:ℕ} {av0 av:Finset α} (h:h5 bop uop u un av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  h5 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,x,hx,w,hw,ih tail⟩)
theorem Bo {u un:ℕ} {av0 av:Finset α} (h:h5 bop uop u un av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  h5 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . have heq:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [heq] using ih tail⟩)
theorem Bk {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:h5 bop uop u un av0 s) (hs:j9 bop uop isU s z s') :
  h5 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases hok with ⟨a,b,hab,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using S6 (Bn hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 | true =>
  rcases hok with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using S6 (Bo hr ha hz) (Finset.insert_subset_insert z hsub)
theorem Bl {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:f1 bop uop goal nu1 zs s) (hle:nu1 ≤ nu2) :
  f1 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
  . exact ⟨s',Or.inl ⟨hst,ih htl hle⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,hst,ih htl (by omega)⟩⟩
theorem Bu {k nu:ℕ} {av:Finset α} (h:f6 bop uop goal k nu av) :
  ∃ zs:List α,zs.length ≤ k/\∃ s ⊆ av,f1 bop uop goal nu zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,Bl htr (by omega)⟩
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
theorem Bf {nu:ℕ} {zs:List α} {s:Finset α} (h:f1 bop uop goal nu zs s) :
  f6 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hseq,rfl⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hseq,rfl⟩,htl⟩⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,A9 hb hsub⟩)
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,rfl,hz⟩
    exact Or.inr (Or.inr ⟨hpos,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,A9 hb hsub⟩)
theorem k9 {nu:ℕ} {zs:List α} {s:Finset α} (h:f1 bop uop goal nu zs s) :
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
theorem Tn (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:f1 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
theorem To (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:f1 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
theorem S8 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:f1 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,hout,rfl,rfl⟩,htl⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,hout,rfl,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
    have ht:=k9 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
    have ht:=k9 htl;rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le ({a}:Finset α) rest
    simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def E7 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,Cv bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def h8:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (E7 bop uop false ls s z s'/\h8 nu z zs s') \/
   (0 < nu/\E7 bop uop true ls s z s'/\h8 (nu - 1) z zs s')
variable {bop uop goal}
theorem i5 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:h8 bop uop goal nu ls zs s) :
  f1 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
  . exact ⟨s',Or.inr ⟨hpos,⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
theorem Tu {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:h8 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  h8 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,hpc,hout,hs,rfl⟩,htl⟩ | ⟨_,⟨A,rest,hok,_,hout,hs,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=k9 (i5 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest
    have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];rw [hs] at hc;simp only [List.length_cons] at hc;omega
    exact ⟨insert z rest,Or.inl ⟨⟨{a,b},rest,⟨a,b,hab,rfl,hz⟩,hpc,hout,hs,rfl⟩,ih htl hcard'⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=k9 (i5 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,rfl,_⟩
    have hu:=Finset.card_union_le ({a}:Finset ℕ) rest
    rw [hs] at hc;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
lemma Uv {isU1 isU2:Bool} {s0 s1 d6:Finset ℕ} {z1 z2:ℕ}
  (h1:j9 bop uop isU1 s0 z1 s1) (h2:j9 bop uop isU2 s1 z2 d6)
  (hnot:¬ E7 bop uop isU2 z1 s1 z2 d6) :
  (∃ s' ⊆ s0,j9 bop uop isU1 s' z1 d6) \/
  (z2 < z1/\∃ sm,j9 bop uop isU2 s0 z2 sm/\j9 bop uop isU1 sm z1 d6):=by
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
def B3:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\B3 xs ys)
 | _,_=>False
lemma Tt (pfx:List ℕ) {xs ys:List ℕ} (h:B3 xs ys) :
  B3 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Vh:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ B3 ys xs:=by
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
   (j9 bop uop false s0 z sm/\l7 bop uop un zs sm s) \/
   (0 < un/\j9 bop uop true s0 z sm/\l7 bop uop (un - 1) zs sm s)
lemma Ug {u1 u2:ℕ} {p q:List ℕ} {s0 s1 d6:Finset ℕ}
  (h1:l7 bop uop u1 p s0 s1) (h2:l7 bop uop u2 q s1 d6) :
  l7 bop uop (u1+u2) (p++q) s0 d6:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Uw {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 d6:Finset ℕ} {z:ℕ}
  (h1:l7 bop uop un p s0 s1) (h2:j9 bop uop isU s1 z d6) :
  l7 bop uop (un+isU.toNat) (p++[z]) s0 d6:=by
 apply Ug h1
 cases isU with
 | false=>exact ⟨d6,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨d6,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Td {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:l7 bop uop u1 p s0 s1) (h2:f1 bop uop goal u2 q s1) :
  f1 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Tq {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:l7 bop uop un p s0 s) :
  h5 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 d6:Finset ℕ),
   h5 bop uop u un0 av0 s1->l7 bop uop un1 p s1 d6 ->
   h5 bop uop (u+p.length) (un0+un1) av0 d6:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 d6 hr htr
   rcases htr with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 d6 hr htr
   rcases htr with ⟨sm,⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
   . have hr':=Bk hr hst
     have res:=ih (u+1) un0 un1 sm d6 (by simpa using hr') htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Bk hr hst
     have res:=ih (u+1) (un0+1) (un1 - 1) sm d6 (by simpa using hr') htl
     have heq:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [heq] at res
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s hsub h
lemma Tg:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  l7 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\l7 bop uop u_prev L s_cur s_prev/\j9 bop uop isU1 s_prev z1 s:=by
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
lemma Ue {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ f1 bop uop goal nu_tot zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,f1 bop uop goal nu_tot ys s')->¬ B3 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx ≤ nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   l7 bop uop un_pfx pfx s0 s ->
   f1 bop uop goal nu_sfx sfx s ->
   h8 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum heq_full hlen hreach htr
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl ≤ nu_sfx ->
    j9 bop uop isU2 s z2 s_next ->
    f1 bop uop goal nu_tl sfx s_next ->
    E7 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    h8 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 hst2 htr_tl
   have hpor2:E7 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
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
      Tg prev_rev.reverse un_pfx z1 s0 s (hp ▸ hreach)
     rcases Uv hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:h5 bop uop prev_rev.reverse.length u_prev av0 s' :=
        S6 (Tq hs0 hr_prev) hs'sub
       have htr_short:f1 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨hst_short,by simpa using htr_tl⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_short,by simpa using htr_tl⟩⟩
       have hb_tl:f6 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using Bf htr_short
       have hb_all:f6 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        x4 (Bw hr_av hb_tl) (by omega)
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=Bu hb_all
       have hlt_t:zs'.length < t:=by
        rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
       exact hmin_len zs' hlt_t s_w hs_w htr_w
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have htr_tail:f1 bop uop goal (isU2.toNat+(isU1.toNat+nu_tl)) (z2::z1::sfx) s_prev:=by
        have h1:f1 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨hst_b,by simpa using htr_tl⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_b,by simpa using htr_tl⟩⟩
        cases isU2 with
        | false=>exact ⟨sm,Or.inl ⟨hst_a,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_a,by simpa using h1⟩⟩
       have htr_ys:f1 bop uop goal nu_tot ys s0 :=
        Bl (Td hr_prev htr_tail) (by omega)
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:B3 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Tt prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':l7 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Uw hreach hst2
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
theorem Uy {k nu:ℕ} {av0:Finset ℕ} (h:f6 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length ≤ k/\∃ s ⊆ av0,h8 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=Bu h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,f1 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t ≤ k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,f1 bop uop goal nu zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ f1 bop uop goal nu zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Vh t (fun xs=>∃ s ⊆ av0,f1 bop uop goal nu xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Ue hs hmin_len hlex_min zs [] 0 nu s (by omega) rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end Por
section Lists
theorem Wj {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem Wq {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem q3C {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Wj L f c h1 h2
theorem A4 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Wq L f s c h1 h2
theorem a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Wl {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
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
lemma Cp {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma f3 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma f0 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma n6 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem d9 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b9 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma L9 (x l:ℕ):b9 x l=(x/64^l) % 64:=by
 unfold b9
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma l5 (x:ℕ):b9 x 0=x % 64:=by rw [L9];simp
lemma l4 (x l:ℕ):b9 x (l+1)=b9 (x/64) l:=by
 rw [L9,L9,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma v6 (x y l:ℕ):b9 (x&&&y) l=b9 x l&&&b9 y l:=by
 unfold b9
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma F9 (x y l:ℕ):b9 (x|||y) l=b9 x l|||b9 y l:=by
 unfold b9
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Bj:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b9 x l+b9 y l < 64) ->
  x+y < 64^L/\∀ l < L,b9 (x+y) l=b9 x l+b9 y l:=by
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
  have htail:∀ l < L,b9 (x/64) l+b9 (y/64) l < 64:=fun l hl=>by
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
lemma i2:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b9 y l ≤ b9 x l) ->
  x - y < 64^L/\∀ l < L,b9 (x - y) l=b9 x l - b9 y l:=by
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
  have htail:∀ l < L,b9 (y/64) l ≤ b9 (x/64) l:=fun l hl=>by
   simpa [l4] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64 ≤ x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b9 b l ≤ b9 a l)->b ≤ a:=by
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
def f8:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f8 L
def g3 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*g3 K rest
lemma v3:∀ (L x:ℕ),x < 64^L ->
  (x&&&f8 L=f8 L<->∀ l < L,32 ≤ b9 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [f8]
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
  unfold f8
  have hm:(32+64*f8 L) % 64=32:=by omega
  have hd:(32+64*f8 L)/64=f8 L:=by omega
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
lemma K3 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K ≤ 30) (hLb:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 19+K) :
  g3 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b9 (g3 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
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
    | zero=>rw [l5];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [l4]
     have hdiv:((32+K - p.2)+64*g3 K rest)/64=g3 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma D5 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma U9 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u|||v) ≤ 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma U0 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u&&&v) ≤ 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Vm {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Up {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Ux {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Vn {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u|||x)|||(v&&&y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Vo {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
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
def c8 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def e0 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f4 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Cn (M a b:ℕ):c8 M a b=c8 M b a:=by
 simp [c8,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma l6 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma m4 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma E8 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma v7 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Bp {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:f4 M' av (a&&&M')) (hb:f4 M' av (b&&&M'))
  (hz:z ∈ c8 M a b) :
  f4 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ c8 M' a' b'):=by
 simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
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
     . rw [m4] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,v7 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,v7 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Bq {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:f4 M' av (a&&&M')) (hz:z ∈ e0 M a) :
  f4 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ e0 M' a'):=by
 simp only [e0,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [E8 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def d7 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma n2 (M' w:ℕ):d7 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold d7;simp
theorem Be {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   f1 (c8 M) (e0 M) target nu zs s ->
   (∀ w ∈ s,f4 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>d7 M' w=true)).card ≤ zs.length /\
    f6 (c8 M') (e0 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av htr hinv
  change s={target} at htr;subst htr
  have hnf:d7 M' target=false:=by
   cases h:d7 M' target
   . rfl
   . rcases (n2 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>d7 M' w=true)=∅:=by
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
    have hinv_rest:∀ w ∈ rest,f4 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>d7 M' w=true)).card ≤
      (rest.filter (fun w=>d7 M' w=true)).card +
      (if d7 M' a=true then 1 else 0)+(if d7 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>d7 M' w=true))
      (rest.filter (fun w=>d7 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>d7 M' w=true)).card ≤
       (if d7 M' a=true then 1 else 0)+(if d7 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>d7 M' w=true)).card =
      (rest.filter (fun w=>d7 M' w=true)).card+(if d7 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:d7 M' a=true->d7 M' b=true->d7 M' z=true:=by
     intro hfa hfb
     rw [n2] at hfa hfb ⊢
     simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [l6]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [m4]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:d7 M' a=true\/d7 M' b=true\/d7 M' z=true
    . have hz_in:f4 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (n2 M' a).mp hfa with h0 | h1
         . simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [l6,h0];left;simp
           . rw [m4,h0,Nat.zero_or];exact hb_inv
         . simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [l6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [m4,h1,Nat.or_comm,v7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (n2 M' b).mp hfb with h0 | h1
         . simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [l6,h0];left;simp
           . rw [m4,h0,Nat.or_zero];exact ha_inv
         . simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [l6,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [m4,h1,v7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (n2 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,f4 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:d7 M' a <;> cases hfb:d7 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':d7 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':d7 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':d7 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases Bp av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,f4 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,f4 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have hinv_rest:∀ w ∈ rest,f4 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:d7 M' z=d7 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,n2,n2,E8 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>d7 M' w=true)).card ≤
      (rest.filter (fun w=>d7 M' w=true)).card+(if d7 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if d7 M' a=true then {a} else ∅)
      (rest.filter (fun w=>d7 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>d7 M' w=true)).card =
      (rest.filter (fun w=>d7 M' w=true)).card+(if d7 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:d7 M' a=true
    . have hz_in:f4 M' av (z&&&M'):=by
       rcases (n2 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,f4 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,x4 hb' (by omega)⟩
    . rcases Bq hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,f4 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,x4 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z rest,f4 M' (insert (z&&&M') av) (w&&&M'):=by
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
def v0:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*v0 l
theorem T6 (l:List Bool) (i:ℕ):(v0 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [v0]
 | cons b l ih =>
  cases i with
  | zero=>simp only [v0,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [v0];cases b
   . simp
   . simp;omega
def m8 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=v0 (pairs.map fun pq=>w.testBit pq.1)
def m7 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=v0 (pairs.map fun pq=>w.testBit pq.2)
lemma Cc {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma m3 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (m8 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [m8,T6,Cc]
lemma m2 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (m7 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [m7,T6,Cc]
lemma Wx (pairs:List (ℕ×ℕ)) (a b:ℕ):m8 pairs (a&&&b)=m8 pairs a&&&m8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,m3,m3,m3]
 split_ifs <;> simp
lemma Xf (pairs:List (ℕ×ℕ)) (a b:ℕ):m8 pairs (a|||b)=m8 pairs a|||m8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,m3,m3,m3]
 split_ifs <;> simp
lemma Wv (pairs:List (ℕ×ℕ)) (a b:ℕ):m7 pairs (a&&&b)=m7 pairs a&&&m7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,m2,m2,m2]
 split_ifs <;> simp
lemma Xd (pairs:List (ℕ×ℕ)) (a b:ℕ):m7 pairs (a|||b)=m7 pairs a|||m7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,m2,m2,m2]
 split_ifs <;> simp
lemma Wy {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  m8 pairs (M^^^a)=(2^pairs.length - 1)^^^m8 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,m3,m3]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Ww {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  m7 pairs (M^^^a)=(2^pairs.length - 1)^^^m7 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,m2,m2]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def G0 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def U3 (pq:ℕ×ℕ):Bool :=
 Nat.beq (pq.1/6) (pq.2/6)||Nat.beq (pq.1 % 6) (pq.2 % 6)
def n4 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>U3 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!U3 (p,q)).map fun q=>(p,q))
lemma T1 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ n4 M target cells<->pq ∈ G0 M target cells:=by
 simp only [n4,G0,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter]
 constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:U3 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma T5 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ n4 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 rw [T1] at hpq
 simp only [G0,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end Encoding
def D4 {α:Type} (b:Bool) (f:Bool->α):α :=
 Bool.rec (motive:=fun _=>α) (f false) (f true) b
lemma V3 {α:Type} (b:Bool) (f:Bool->α):D4 b f=f b:=by
 cases b <;> rfl
structure U where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 deriving DecidableEq
structure e8 where
 ls:ℕ
 pz:ℕ
 ws:List U
 deriving DecidableEq
section FastEval
def b3 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def A3 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem g0 (n:ℕ) (f:ℕ->Bool):b3 n f=f n:=by cases n <;> rfl
theorem Cw {α:Type} (n:ℕ) (f:ℕ->α):A3 n f=f n:=by cases n <;> rfl
def g6 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem p7 (x y:Bool):g6 x y=(x||y):=by cases x <;> rfl
def f9 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def m0 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Wz (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):f9 ls a b s=true:=by
 unfold f9;simp only [d9]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Wo (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):m0 ls a s=true:=by
 unfold m0;simp only [d9]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def d3 (d:Bool) (w:U):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b8 (d:Bool) (ws:List U):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (d3 d w) ih) ws
theorem x6 (d:Bool):b8 d []=0:=rfl
theorem m5 (d:Bool) (w:U) (ws:List U):b8 d (w::ws)=(d3 d w)|||b8 d ws:=rfl
theorem L5 (d:Bool) (l1 l2:List U):b8 d (l1++l2)=b8 d l1|||b8 d l2:=by
 induction l1 with
 | nil=>simp [x6]
 | cons x xs ih=>simp [m5,ih,Nat.or_assoc]
theorem t0 (d:Bool) (ws:List U) (r:ℕ) :
  (b8 d ws).testBit r=ws.any (fun w=>(d3 d w).testBit r):=by
 induction ws with
 | nil=>simp [x6]
 | cons w ws ih=>simp [m5,ih]
def t9 (ws:List U):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def G5 (ws:List U):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
theorem p3 (ws:List U):t9 ws=b8 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (t9 ws)=Nat.lor w.s0 (b8 false ws);rw [ih]
theorem U4 (ws:List U):G5 ws=b8 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (G5 ws)=Nat.lor w.s1 (b8 true ws);rw [ih]
def B0 (m60:ℕ) (ws:List U):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun r0 sA=>Nat.beq (Nat.lor r0 sA) m60)
  (fun w tl ih =>
   A3 (Nat.land w.hi w.s1) (fun wA =>
   A3 (G5 tl) (fun suf =>
   fun r0 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (b3 (Nat.lor r0 w.s0) (fun r1 =>
      b3 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (Bool.rec (motive:=fun _=>Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
          true
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
        (Nat.beq r1 r0))))
     true (Nat.beq (Nat.lor r0 sA) m60))))
  ws
def l9 (m60:ℕ) (ws:List U):Bool :=
 Bool.rec (motive:=fun _=>Bool) (B0 m60 ws 0 0) true (Nat.beq (t9 ws) m60)
def V5 (z:ℕ) (ws:List U):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Xg (z:ℕ) (ws:List U):V5 z ws=(ws.map U.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (V5 z xs) true (Nat.beq z x.tt)=_
  rw [d9,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def g8 (cell z:ℕ) (ws:List U):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (V5 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem Cd {cell z:ℕ} {ws:List U} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map U.tt) :
  g8 cell z ws=true:=by
 unfold g8;simp only [d9,Xg]
 have b0:Nat.beq z 0=false:=by
  cases h:Nat.beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:Nat.beq z cell=false:=by
  cases h:Nat.beq z cell
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map U.tt).contains z=false:=by
  cases h:(ws.map U.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,Bool.false_eq_true,↓reduceIte]
def i0 (xs acc:List U) (k:List U->Bool):Bool :=
 List.rec (motive:=fun _=>List U->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem x7 (xs:List U):∀ acc k,i0 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change i0 xs (x::acc) k=_;rw [ih];simp
def i6 (target:ℕ) (ws:List U):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem Cl (target:ℕ) (ws:List U):i6 target ws=(ws.map U.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [i6];rfl
  | cons _ _=>simp [i6]
def n5 (nb:Bool) (target ngoal:ℕ) (ws:List U):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (g6 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (g6 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def t7 (nb:Bool) (cell target ngoal:ℕ) (ws:List U):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (g6 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (b3 (Nat.land a.tt b.tt) fun ab =>
     b3 (Nat.lor a.tt b.tt) fun aob =>
      g6 (Nat.beq a.tt target)
      (g6 (Nat.beq b.tt target)
      (g6 (Nat.beq ab target)
      (g6 (Nat.beq aob target)
       (Bool.rec (motive:=fun _=>Bool) false
        (g6 (Nat.beq ab ngoal)
        (g6 (Nat.beq aob ngoal)
         (b3 (Nat.xor cell a.tt) fun na =>
         b3 (Nat.xor cell b.tt) fun nbw =>
          g6 (Nat.beq (Nat.land na b.tt) target)
          (g6 (Nat.beq (Nat.lor na b.tt) target)
          (g6 (Nat.beq (Nat.land a.tt nbw) target)
             (Nat.beq (Nat.lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (b3 (Nat.land a.tt b.tt) fun ab =>
      b3 (Nat.lor a.tt b.tt) fun aob =>
       g6 (Nat.beq a.tt target)
       (g6 (Nat.beq b.tt target)
       (g6 (Nat.beq c.tt target)
       (g6 (Nat.beq (Nat.land ab c.tt) target)
       (g6 (Nat.beq (Nat.lor aob c.tt) target)
       (g6 (Nat.beq (Nat.lor ab c.tt) target)
       (g6 (Nat.beq (Nat.land aob c.tt) target)
       (g6 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (g6 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (g6 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def u0 (ws:List U):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem Xe (ws:List U):u0 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change u0 _+1=_+1;rw [ih]
def M5 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List U->Bool) (ls z:ℕ) (c:List U):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (l9 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (t9 c) m60))
  chkT
def B5 (d:Bool):List U->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=B5 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,d6::_=>Nat.lor (d3 d w2) d6::rest
  | _,[]=>[0]
theorem Vx (d:Bool):∀ ws:List U,
  B5 d ws=match ws with | []=>[] | _::tl=>b8 d tl::B5 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold B5
   simp only [ih];rfl
def T8 (m60:ℕ) (chkS:Bool) (next:ℕ->ℕ->List U->Bool)
  (pre mid post:List U) (tt zlo zhi zs1 x y zc pz:ℕ):Bool :=
 b3 (Nat.land zlo zs1) fun zs0 =>
 i0 mid post fun m=>i0 pre m fun r =>
  Bool.rec (motive:=fun _=>Bool)
   (next tt pz (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
   (Bool.rec (motive:=fun _=>Bool) false
    (next tt pz (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
    (l9 m60 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r)))
   chkS
def L6 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List U->Bool)
  (k1:U) (pre mid post:List U) (tt zlo zhi zs1 x y zc pz:ℕ):Bool :=
 b3 (Nat.land zlo zs1) fun zs0 =>
 i0 mid post fun m=>i0 pre m fun r =>
  M5 m60 chkT chkS next tt pz (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::k1::r)
def T9 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List U->Bool)
  (a b:U) (pre mid post:List U) (tt zlo zhi zs1 x y zc pz:ℕ):Bool :=
 b3 (Nat.land zlo zs1) fun zs0 =>
 i0 mid post fun m=>i0 pre m fun r =>
  M5 m60 chkT chkS next tt pz (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r)
def J9 (m60:ℕ) (next:ℕ->ℕ->List U->Bool)
  (pmCut:ℕ) (pre mid post:List U) (tt x y zc pz0 zlo zhi:ℕ):Bool :=
 b3 (Nat.xor zlo zhi) fun zs1 =>
 b3 (Nat.land zlo zs1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (i0 mid post fun m=>i0 pre m fun r =>
    next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
   (Nat.beq (Nat.lor (Nat.lor pmCut (t9 post)) zs0) m60)
def o4 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List U->Bool) (ws:List U)
  (a b:U) (pmCut:ℕ) (pre mid post:List U) (tt:ℕ):Bool :=
 b3 (Nat.lor a.a b.a) fun x=>b3 (Nat.land a.b b.b) fun y=>b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.land a.lo b.lo) fun zlo=>b3 (Nat.land a.hi b.hi) fun zhi =>
     J9 m60 next pmCut pre mid post tt x y zc pz0 zlo zhi)
    (g8 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def k8 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List U->Bool) (ws:List U)
  (a b:U) (pmCut:ℕ) (pre mid post:List U) (tt:ℕ):Bool :=
 b3 (Nat.land a.a b.a) fun x=>b3 (Nat.lor a.b b.b) fun y=>b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.lor a.lo b.lo) fun zlo=>b3 (Nat.lor a.hi b.hi) fun zhi =>
     J9 m60 next pmCut pre mid post tt x y zc pz0 zlo zhi)
    (g8 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def F4 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List U->Bool) (ws:List U)
  (a:U) (pre:List U) (rem mid:List U) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List U->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (b3 (Nat.lor a.tt b.tt) fun tt=>k8 cell m60 guard pz next ws a b pmCut pre mid post tt))
    true
    (b3 (Nat.land a.tt b.tt) fun tt=>o4 cell m60 guard pz next ws a b pmCut pre mid post tt))
  rem mid pmCut
def F2 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List U->Bool) (ws:List U)
  (a:U) (pre:List U) (rem mid:List U) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List U->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
      (b3 (Nat.lor a.tt b.tt) fun tt =>
       Bool.rec (motive:=fun _=>Bool) (k8 cell m60 guard pz next ws a b pmCut pre mid post tt) false (Nat.ble tt ls)))
     true
     (Bool.rec (motive:=fun _=>Bool)
      (b3 (Nat.land a.tt b.tt) fun tt =>
       Bool.rec (motive:=fun _=>Bool) (o4 cell m60 guard pz next ws a b pmCut pre mid post tt) false (Nat.ble tt ls))
      false (Nat.ble b.tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
      (b3 (Nat.lor a.tt b.tt) fun tt=>k8 cell m60 guard pz next ws a b pmCut pre mid post tt))
     true
     (b3 (Nat.land a.tt b.tt) fun tt=>o4 cell m60 guard pz next ws a b pmCut pre mid post tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def F3 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List U->Bool) (ws:List U)
  (a:U) (pre:List U) (rem mid:List U) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List U->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (b3 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (k8 cell m60 guard pz next ws a b pmCut pre mid post tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
      (b3 (Nat.lor a.tt b.tt) fun tt=>k8 cell m60 guard pz next ws a b pmCut pre mid post tt))
     true
     (b3 (Nat.land a.tt b.tt) fun tt=>o4 cell m60 guard pz next ws a b pmCut pre mid post tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def K5 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List U->Bool) (ws:List U)
  (rem pre:List U) (preCut:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List U->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (F2 cell m60 guard ls pz next ws a pre rest [] preCut)
       (F3 cell m60 guard ls pz next ws a pre rest [] preCut)
       (Nat.ble a.tt ls))
      (F4 cell m60 guard pz next ws a pre rest [] preCut)
      (Nat.beq a.tt ls)))
   rem pre preCut)
  (List.rec (motive:=fun _=>List U->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
     (F4 cell m60 guard pz next ws a pre rest [] preCut))
   rem pre preCut)
  (Nat.beq ls 0)
def L3 (m60 guard:ℕ) (eq0 eq1 eq2:Bool) (next:ℕ->ℕ->List U->Bool)
  (a b:U) (pmCut:ℕ) (pre mid post:List U) (tt x y zc pz0 zlo zhi:ℕ):Bool :=
 b3 (Nat.xor zlo zhi) fun zs1 =>
 b3 (Nat.lor (Nat.lor pmCut (G5 post)) zs1) fun baseZ =>
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool)
      (b3 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
       Bool.rec (motive:=fun _=>Bool) false
        (T9 m60 eq1 eq2 next a b pre mid post tt zlo zhi zs1 x y zc pzab)
        (Nat.beq (Nat.land pzab guard) guard))
      false eq0)
     true
     (b3 (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (L6 m60 eq0 eq1 next b pre mid post tt zlo zhi zs1 x y zc pzb)
        (Nat.beq (Nat.lor baseZ b.s1) m60))
       (Nat.beq (Nat.land pzb guard) guard)))
    true
    (b3 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (L6 m60 eq0 eq1 next a pre mid post tt zlo zhi zs1 x y zc pza)
       (Nat.beq (Nat.lor baseZ a.s1) m60))
      (Nat.beq (Nat.land pza guard) guard)))
   true
   (Bool.rec (motive:=fun _=>Bool) false
    (T8 m60 eq0 next pre mid post tt zlo zhi zs1 x y zc pz0)
    (Nat.beq baseZ m60))
def o6 (cell m60 guard:ℕ) (eq0 eq1 eq2:Bool) (pz:ℕ) (next:ℕ->ℕ->List U->Bool) (ws:List U)
  (a b:U) (pmCut:ℕ) (pre mid post:List U) (tt:ℕ):Bool :=
 b3 (Nat.lor a.a b.a) fun x=>b3 (Nat.land a.b b.b) fun y=>b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.land a.lo b.lo) fun zlo=>b3 (Nat.land a.hi b.hi) fun zhi =>
      L3 m60 guard eq0 eq1 eq2 next a b pmCut pre mid post tt x y zc pz0 zlo zhi)
    (g8 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def l8 (cell m60 guard:ℕ) (eq0 eq1 eq2:Bool) (pz:ℕ) (next:ℕ->ℕ->List U->Bool) (ws:List U)
  (a b:U) (pmCut:ℕ) (pre mid post:List U) (tt:ℕ):Bool :=
 b3 (Nat.land a.a b.a) fun x=>b3 (Nat.lor a.b b.b) fun y=>b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.lor a.lo b.lo) fun zlo=>b3 (Nat.lor a.hi b.hi) fun zhi =>
      L3 m60 guard eq0 eq1 eq2 next a b pmCut pre mid post tt x y zc pz0 zlo zhi)
    (g8 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def F1 (cell m60 guard:ℕ) (eq0 eq1 eq2:Bool) (pz:ℕ) (next:ℕ->ℕ->List U->Bool) (ws:List U)
  (a:U) (pre:List U) (rem mid:List U) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List U->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (b3 (Nat.lor a.tt b.tt) fun tt=>l8 cell m60 guard eq0 eq1 eq2 pz next ws a b pmCut pre mid post tt))
    true
    (b3 (Nat.land a.tt b.tt) fun tt=>o6 cell m60 guard eq0 eq1 eq2 pz next ws a b pmCut pre mid post tt))
  rem mid pmCut
def E9 (cell m60 guard:ℕ) (eq0 eq1 eq2:Bool) (ls pz:ℕ) (next:ℕ->ℕ->List U->Bool) (ws:List U)
  (a:U) (pre:List U) (rem mid:List U) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List U->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
      (b3 (Nat.lor a.tt b.tt) fun tt =>
       Bool.rec (motive:=fun _=>Bool) (l8 cell m60 guard eq0 eq1 eq2 pz next ws a b pmCut pre mid post tt) false (Nat.ble tt ls)))
     true
     (Bool.rec (motive:=fun _=>Bool)
      (b3 (Nat.land a.tt b.tt) fun tt =>
       Bool.rec (motive:=fun _=>Bool) (o6 cell m60 guard eq0 eq1 eq2 pz next ws a b pmCut pre mid post tt) false (Nat.ble tt ls))
      false (Nat.ble b.tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
      (b3 (Nat.lor a.tt b.tt) fun tt=>l8 cell m60 guard eq0 eq1 eq2 pz next ws a b pmCut pre mid post tt))
     true
     (b3 (Nat.land a.tt b.tt) fun tt=>o6 cell m60 guard eq0 eq1 eq2 pz next ws a b pmCut pre mid post tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def F0 (cell m60 guard:ℕ) (eq0 eq1 eq2:Bool) (ls pz:ℕ) (next:ℕ->ℕ->List U->Bool) (ws:List U)
  (a:U) (pre:List U) (rem mid:List U) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List U->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (b3 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (l8 cell m60 guard eq0 eq1 eq2 pz next ws a b pmCut pre mid post tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
      (b3 (Nat.lor a.tt b.tt) fun tt=>l8 cell m60 guard eq0 eq1 eq2 pz next ws a b pmCut pre mid post tt))
     true
     (b3 (Nat.land a.tt b.tt) fun tt=>o6 cell m60 guard eq0 eq1 eq2 pz next ws a b pmCut pre mid post tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def U8 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List U->Bool) (ws:List U)
  (rem pre:List U) (preCut:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool) false
  (D4 (Nat.beq sz maxNext) fun eq0 =>
   D4 (Nat.beq (Nat.succ sz) maxNext) fun eq1 =>
   D4 (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) fun eq2 =>
   Bool.rec (motive:=fun _=>Bool)
    (List.rec (motive:=fun _=>List U->ℕ->Bool) (fun _ _=>false)
     (fun a rest ih pre preCut =>
      Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
       (Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (E9 cell m60 guard eq0 eq1 eq2 ls pz next ws a pre rest [] preCut)
         (F0 cell m60 guard eq0 eq1 eq2 ls pz next ws a pre rest [] preCut)
         (Nat.ble a.tt ls))
        (F1 cell m60 guard eq0 eq1 eq2 pz next ws a pre rest [] preCut)
        (Nat.beq a.tt ls)))
     rem pre preCut)
    (List.rec (motive:=fun _=>List U->ℕ->Bool) (fun _ _=>false)
     (fun a rest ih pre preCut =>
      Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
       (F1 cell m60 guard eq0 eq1 eq2 pz next ws a pre rest [] preCut))
     rem pre preCut)
    (Nat.beq ls 0))
  (Nat.ble sz maxNext)
def U1 (next:ℕ->ℕ->List U->Bool) (pre mid post:List U) (tt zlo zhi zs0 zs1 x y zc pz:ℕ):Bool :=
 i0 mid post fun m=>i0 pre m fun r=>next tt pz (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r)
def M2 (next:ℕ->ℕ->List U->Bool) (k1:U) (pre mid post:List U) (tt zlo zhi zs0 zs1 x y zc pz:ℕ):Bool :=
 i0 mid post fun m=>i0 pre m fun r=>next tt pz (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::k1::r)
def U2 (next:ℕ->ℕ->List U->Bool) (a b:U) (pre mid post:List U) (tt zlo zhi zs0 zs1 x y zc pz:ℕ):Bool :=
 i0 mid post fun m=>i0 pre m fun r=>next tt pz (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r)
def K8 (m60 guard:ℕ) (eq0:Bool) (next:ℕ->ℕ->List U->Bool)
  (a b:U) (pmCut:ℕ) (pre mid post:List U) (tt x y zc pz0 zlo zhi:ℕ):Bool :=
 b3 (Nat.xor zlo zhi) fun zs1 =>
 b3 (Nat.land zlo zs1) fun zs0 =>
 b3 (Nat.lor (Nat.lor pmCut (t9 post)) zs0) fun baseZ =>
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool)
      (b3 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
       Bool.rec (motive:=fun _=>Bool) false
        (U2 next a b pre mid post tt zlo zhi zs0 zs1 x y zc pzab)
        (Nat.beq (Nat.land pzab guard) guard))
      false eq0)
     true
     (b3 (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (M2 next b pre mid post tt zlo zhi zs0 zs1 x y zc pzb)
        (Nat.beq (Nat.lor baseZ b.s0) m60))
       (Nat.beq (Nat.land pzb guard) guard)))
    true
    (b3 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (M2 next a pre mid post tt zlo zhi zs0 zs1 x y zc pza)
       (Nat.beq (Nat.lor baseZ a.s0) m60))
      (Nat.beq (Nat.land pza guard) guard)))
   true
   (Bool.rec (motive:=fun _=>Bool) false
    (U1 next pre mid post tt zlo zhi zs0 zs1 x y zc pz0)
    (Nat.beq baseZ m60))
def o5 (cell m60 guard:ℕ) (eq0:Bool) (pz:ℕ) (next:ℕ->ℕ->List U->Bool) (ws:List U)
  (a b:U) (pmCut:ℕ) (pre mid post:List U) (tt:ℕ):Bool :=
 b3 (Nat.lor a.a b.a) fun x=>b3 (Nat.land a.b b.b) fun y=>b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.land a.lo b.lo) fun zlo=>b3 (Nat.land a.hi b.hi) fun zhi =>
     K8 m60 guard eq0 next a b pmCut pre mid post tt x y zc pz0 zlo zhi)
    (g8 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def l3 (cell m60 guard:ℕ) (eq0:Bool) (pz:ℕ) (next:ℕ->ℕ->List U->Bool) (ws:List U)
  (a b:U) (pmCut:ℕ) (pre mid post:List U) (tt:ℕ):Bool :=
 b3 (Nat.land a.a b.a) fun x=>b3 (Nat.lor a.b b.b) fun y=>b3 (Nat.lor x y) fun zc =>
 b3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.lor a.lo b.lo) fun zlo=>b3 (Nat.lor a.hi b.hi) fun zhi =>
     K8 m60 guard eq0 next a b pmCut pre mid post tt x y zc pz0 zlo zhi)
    (g8 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def E3 (cell m60 guard:ℕ) (eq0:Bool) (pz:ℕ) (next:ℕ->ℕ->List U->Bool) (ws:List U)
  (a:U) (pre:List U) (rem mid:List U) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List U->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (b3 (Nat.lor a.tt b.tt) fun tt=>l3 cell m60 guard eq0 pz next ws a b pmCut pre mid post tt))
    true
    (b3 (Nat.land a.tt b.tt) fun tt=>o5 cell m60 guard eq0 pz next ws a b pmCut pre mid post tt))
  rem mid pmCut
def E1 (cell m60 guard:ℕ) (eq0:Bool) (ls pz:ℕ) (next:ℕ->ℕ->List U->Bool) (ws:List U)
  (a:U) (pre:List U) (rem mid:List U) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List U->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
      (b3 (Nat.lor a.tt b.tt) fun tt =>
       Bool.rec (motive:=fun _=>Bool) (l3 cell m60 guard eq0 pz next ws a b pmCut pre mid post tt) false (Nat.ble tt ls)))
     true
     (Bool.rec (motive:=fun _=>Bool)
      (b3 (Nat.land a.tt b.tt) fun tt =>
       Bool.rec (motive:=fun _=>Bool) (o5 cell m60 guard eq0 pz next ws a b pmCut pre mid post tt) false (Nat.ble tt ls))
      false (Nat.ble b.tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
      (b3 (Nat.lor a.tt b.tt) fun tt=>l3 cell m60 guard eq0 pz next ws a b pmCut pre mid post tt))
     true
     (b3 (Nat.land a.tt b.tt) fun tt=>o5 cell m60 guard eq0 pz next ws a b pmCut pre mid post tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def E2 (cell m60 guard:ℕ) (eq0:Bool) (ls pz:ℕ) (next:ℕ->ℕ->List U->Bool) (ws:List U)
  (a:U) (pre:List U) (rem mid:List U) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List U->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (b3 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (l3 cell m60 guard eq0 pz next ws a b pmCut pre mid post tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
      (b3 (Nat.lor a.tt b.tt) fun tt=>l3 cell m60 guard eq0 pz next ws a b pmCut pre mid post tt))
     true
     (b3 (Nat.land a.tt b.tt) fun tt=>o5 cell m60 guard eq0 pz next ws a b pmCut pre mid post tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def T7 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List U->Bool) (ws:List U)
  (rem pre:List U) (preCut:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool) false
  (D4 (Nat.beq sz maxNext) fun eq0 =>
   Bool.rec (motive:=fun _=>Bool)
    (List.rec (motive:=fun _=>List U->ℕ->Bool) (fun _ _=>false)
     (fun a rest ih pre preCut =>
      Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
       (Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (E1 cell m60 guard eq0 ls pz next ws a pre rest [] preCut)
         (E2 cell m60 guard eq0 ls pz next ws a pre rest [] preCut)
         (Nat.ble a.tt ls))
        (E3 cell m60 guard eq0 pz next ws a pre rest [] preCut)
        (Nat.beq a.tt ls)))
     rem pre preCut)
    (List.rec (motive:=fun _=>List U->ℕ->Bool) (fun _ _=>false)
     (fun a rest ih pre preCut =>
      Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
       (E3 cell m60 guard eq0 pz next ws a pre rest [] preCut))
     rem pre preCut)
    (Nat.beq ls 0))
  (Nat.ble sz maxNext)
def d4 (pre mid post:List U):List U:=pre.reverse++(mid.reverse++post)
def i7 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List U):List e8 :=
 if chkT then (if Nat.beq (b8 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if l9 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem Ck (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List U->Bool) (ls pz:ℕ) (c:List U) :
  M5 m60 chkT chkS next ls pz c=(i7 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold M5 i7;simp only [d9,p3]
 cases chkT <;> cases chkS <;> cases Nat.beq (b8 false c) m60 <;> cases l9 m60 c <;> simp
def d1 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List U)
  (a b:U) (sa sb pmCut:ℕ) (r post:List U) (isOr:Bool):List e8 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !f9 ls a.tt b.tt tt then [] else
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
 let nw:U:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (b8 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then i7 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then i7 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then i7 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then i7 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def f2 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List U) (a:U) (sa:ℕ) (pre:List U) :
  List U->List U->ℕ->List e8
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=d3 d b
  let r:=d4 pre mid post
  d1 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  d1 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  f2 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def g7 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List U):List U->List U->ℕ->List e8
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=d3 d a
  f2 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  g7 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma F8 (a b:Bool):(if a=true then true else b)=(a||b):=by cases a <;> rfl
lemma E6 (c a:Bool):(if c=true then a else false)=(c&&a):=by cases c <;> rfl
lemma F7 (c a:Bool):(if c=true then false else a)=(!c&&a):=by cases c <;> rfl
lemma F6 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma Tk {a b ls:ℕ} (h:Nat.ble a ls=true) :
  Nat.ble (Nat.land a b) ls=true:=by
 rw [Nat.ble_eq] at h ⊢
 exact le_trans Nat.and_le_left h
lemma Th {a b ls:ℕ} (h:Nat.ble b ls=true) :
  Nat.ble (Nat.land a b) ls=true:=by
 rw [Nat.ble_eq] at h ⊢
 exact le_trans Nat.and_le_right h
lemma A7 {ls a b s:ℕ} (h:Nat.beq ls 0=true):f9 ls a b s=true:=by
 unfold f9;simp [d9,h]
lemma A6 {ls a b s:ℕ} (h:Nat.beq a ls=true):f9 ls a b s=true:=by
 unfold f9;simp only [d9,h];cases Nat.beq ls 0 <;> rfl
lemma n1 {ls a b s:ℕ} (h:Nat.beq b ls=true):f9 ls a b s=true:=by
 unfold f9;simp only [d9,h];cases Nat.beq ls 0 <;> cases Nat.beq a ls <;> rfl
lemma h7 {ls a b s:ℕ} (h0:Nat.beq ls 0=false) (ha:Nat.beq a ls=false) (hb:Nat.beq b ls=false) :
  f9 ls a b s=!(Nat.ble s ls):=by
 unfold f9;simp only [d9,h0,ha,hb,Bool.false_eq_true,↓reduceIte]
 cases Nat.ble s ls <;> rfl
lemma S3 {ls a b:ℕ} (h0:Nat.beq ls 0=false) (ha:Nat.beq a ls=false)
  (hb:Nat.beq b ls=false) (hle:Nat.ble a ls=true) :
  f9 ls a b (Nat.land a b)=false:=by
 rw [h7 h0 ha hb,Tk hle];rfl
lemma S2 {ls a b:ℕ} (h0:Nat.beq ls 0=false) (ha:Nat.beq a ls=false)
  (hb:Nat.beq b ls=false) (hle:Nat.ble b ls=true) :
  f9 ls a b (Nat.land a b)=false:=by
 rw [h7 h0 ha hb,Th hle];rfl
lemma Tl {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List U}
  {a b:U} {sa sb pmCut:ℕ} {r post:List U} {isOr:Bool}
  (hgt:Nat.ble sz maxNext=false) (hne:Nat.beq sz (Nat.succ maxNext)=false) :
  d1 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post isOr=[]:=by
 have h1:Nat.ble (Nat.sub sz 1) maxNext=false:=by
  cases h:Nat.ble (Nat.sub sz 1) maxNext
  . rfl
  . exfalso
    have hle1:sz - 1 ≤ maxNext:=Nat.ble_eq.mp h
    have hgt':¬ sz ≤ maxNext:=fun hl=>by simp [Nat.ble_eq.mpr hl] at hgt
    have hne':sz≠maxNext+1:=fun he=>by simp [Nat.beq_eq.mpr he] at hne
    omega
 have h2:Nat.ble (Nat.succ sz) maxNext=false:=by
  cases h:Nat.ble (Nat.succ sz) maxNext
  . rfl
  . exfalso
    have hle2:sz+1 ≤ maxNext:=Nat.ble_eq.mp h
    have hgt':¬ sz ≤ maxNext:=fun hl=>by simp [Nat.ble_eq.mpr hl] at hgt
    omega
 unfold d1
 simp only [h1,hgt,h2,Bool.false_and,Bool.false_eq_true,↓reduceIte,List.append_nil]
 split_ifs <;> rfl
lemma Tf {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List U}
  {a:U} {sa:ℕ} {pre:List U}
  (hgt:Nat.ble sz maxNext=false) (hne:Nat.beq sz (Nat.succ maxNext)=false) :
  ∀ rem mid pmCut,f2 cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut=[]:=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  simp only [f2,Tl hgt hne,ih,List.append_nil]
lemma Bd {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List U}
  (hgt:Nat.ble sz maxNext=false) (hne:Nat.beq sz (Nat.succ maxNext)=false) :
  ∀ rem pre preCut,g7 cell m60 guard d maxNext sz ls pz ws rem pre preCut=[]:=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  simp only [g7,Tf hgt hne,ih,List.append_nil]
lemma K9 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List U->Bool)
  (ws:List U) (a b:U) (pmCut:ℕ) (pre mid post:List U)
  (hle:Nat.ble sz maxNext=true) (hp:f9 ls a.tt b.tt (Nat.land a.tt b.tt)=true) :
  o6 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
   (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) pz next ws a b pmCut pre mid post (Nat.land a.tt b.tt) =
   (d1 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (d4 pre mid post) post false).any
    (fun s=>next s.ls s.pz s.ws):=by
 have hble0:Nat.ble (Nat.sub sz 1) maxNext=true:=by
  rw [Nat.ble_eq] at hle ⊢;change sz - 1 ≤ maxNext;omega
 have hble2:Nat.ble (Nat.succ sz) maxNext=!(Nat.beq sz maxNext):=by
  cases heq:Nat.beq sz maxNext
  . rw [Nat.ble_eq] at hle;have hne:sz≠maxNext:=fun h=>by simp [Nat.beq_eq.mpr h] at heq
    exact Nat.ble_eq.mpr (by omega)
  . have h:=Nat.beq_eq.mp heq
    cases hb:Nat.ble (Nat.succ sz) maxNext
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
 have hcc0:∀ (chkS:Bool) (tt pz0:ℕ) (c:List U),
   (if chkS=true then (if l9 m60 c=true then next tt pz0 c else false) else next tt pz0 c) =
   (i7 m60 false chkS tt pz0 c).any (fun s=>next s.ls s.pz s.ws):=by
  intro chkS tt pz0 c;unfold i7
  cases chkS <;> cases l9 m60 c <;> simp
 unfold o6 L3 T8 L6 T9 d1 d4
 simp only [g0,d9,x7,Ck,hcc0,U4,Bool.true_and,
  Bool.false_eq_true,↓reduceIte,hp,Bool.not_true,hble0,hle,hble2]
 cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
 . simp
 . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
   cases g8 cell (Nat.land a.tt b.tt) ws
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,
      F6,F8,E6,F7,Bool.true_and,Bool.or_assoc,Bool.and_assoc,
      List.any_cons,List.any_nil,Bool.or_false]
lemma E4 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List U->Bool)
  (ws:List U) (a b:U) (pmCut:ℕ) (pre mid post:List U)
  (hle:Nat.ble sz maxNext=true) (hp:f9 ls a.tt b.tt (Nat.lor a.tt b.tt)=true) :
  l8 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
   (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) pz next ws a b pmCut pre mid post (Nat.lor a.tt b.tt) =
   (d1 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (d4 pre mid post) post true).any
    (fun s=>next s.ls s.pz s.ws):=by
 have hble0:Nat.ble (Nat.sub sz 1) maxNext=true:=by
  rw [Nat.ble_eq] at hle ⊢;change sz - 1 ≤ maxNext;omega
 have hble2:Nat.ble (Nat.succ sz) maxNext=!(Nat.beq sz maxNext):=by
  cases heq:Nat.beq sz maxNext
  . rw [Nat.ble_eq] at hle;have hne:sz≠maxNext:=fun h=>by simp [Nat.beq_eq.mpr h] at heq
    exact Nat.ble_eq.mpr (by omega)
  . have h:=Nat.beq_eq.mp heq
    cases hb:Nat.ble (Nat.succ sz) maxNext
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
 have hcc0:∀ (chkS:Bool) (tt pz0:ℕ) (c:List U),
   (if chkS=true then (if l9 m60 c=true then next tt pz0 c else false) else next tt pz0 c) =
   (i7 m60 false chkS tt pz0 c).any (fun s=>next s.ls s.pz s.ws):=by
  intro chkS tt pz0 c;unfold i7
  cases chkS <;> cases l9 m60 c <;> simp
 unfold l8 L3 T8 L6 T9 d1 d4
 simp only [g0,d9,x7,Ck,hcc0,U4,Bool.true_and,
  Bool.false_eq_true,↓reduceIte,hp,Bool.not_true,hble0,hle,hble2]
 cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
 . simp
 . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
   cases g8 cell (Nat.lor a.tt b.tt) ws
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,
      F6,F8,E6,F7,Bool.true_and,Bool.or_assoc,Bool.and_assoc,
      List.any_cons,List.any_nil,Bool.or_false]
lemma j8 {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List U}
  {a b:U} {sa sb pmCut:ℕ} {r post:List U} {isOr:Bool}
  (hp:f9 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=false) :
  d1 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post isOr=[]:=by
 unfold d1;cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hp ⊢ <;> simp only [hp,Bool.not_false,↓reduceIte]
lemma Bx (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List U->Bool)
  (ws:List U) (a:U) (pre:List U)
  (hle:Nat.ble sz maxNext=true) (hok:Nat.beq ls 0=true\/Nat.beq a.tt ls=true) :
  ∀ rem mid pmCut,
   F1 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
    (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) pz next ws a pre rem mid pmCut =
    (f2 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  have hpA:f9 ls a.tt b.tt (Nat.land a.tt b.tt)=true:=hok.elim A7 A6
  have hpO:f9 ls a.tt b.tt (Nat.lor a.tt b.tt)=true:=hok.elim A7 A6
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (F1 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
    (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (b3 (Nat.lor a.tt b.tt) fun tt=>l8 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
     (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) pz next ws a b pmCut pre mid post tt))
   true
   (b3 (Nat.land a.tt b.tt) fun tt=>o6 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
    (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) pz next ws a b pmCut pre mid post tt)=_
  simp only [g0,d9,ih,K9 _ _ _ _ _ ls _ _ _ _ _ _ _ _ _ hle hpA,
   E4 _ _ _ _ _ ls _ _ _ _ _ _ _ _ _ hle hpO,f2,d3,List.any_append]
  cases (d1 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (d4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (d1 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
lemma Vb (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List U->Bool)
  (ws:List U) (a:U) (pre:List U)
  (hle:Nat.ble sz maxNext=true) (h0:Nat.beq ls 0=false) (ha:Nat.beq a.tt ls=false) :
  ∀ rem mid pmCut,
   E9 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
    (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) ls pz next ws a pre rem mid pmCut =
    (f2 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (E9 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
     (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
     (b3 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (l8 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
       (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) pz next ws a b pmCut pre mid post tt) false (Nat.ble tt ls)))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (b3 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (o6 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
       (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) pz next ws a b pmCut pre mid post tt) false (Nat.ble tt ls))
     false (Nat.ble b.tt ls)))
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (E9 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
     (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
     (b3 (Nat.lor a.tt b.tt) fun tt=>l8 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
      (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) pz next ws a b pmCut pre mid post tt))
    true
    (b3 (Nat.land a.tt b.tt) fun tt=>o6 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
     (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) pz next ws a b pmCut pre mid post tt))
   (Nat.beq b.tt ls)=_
  simp only [g0,d9,ih,f2,d3,List.any_append]
  cases hb:Nat.beq b.tt ls
  . simp only [Bool.false_eq_true,↓reduceIte]
    have hA:(if Nat.ble b.tt ls=true then false else if Nat.ble (Nat.land a.tt b.tt) ls=true then false
      else o6 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
       (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) pz next ws a b pmCut pre mid post (Nat.land a.tt b.tt)) =
      (d1 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (d4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws):=by
     cases hble_b:Nat.ble b.tt ls
     . simp only [Bool.false_eq_true,↓reduceIte]
       cases hble_t:Nat.ble (Nat.land a.tt b.tt) ls
       . simp only [Bool.false_eq_true,↓reduceIte]
         exact K9 _ _ _ _ _ ls _ _ _ _ _ _ _ _ _ hle (by rw [h7 h0 ha hb,hble_t];rfl)
       . simp only [↓reduceIte]
         rw [j8 (by simp only [Bool.false_eq_true,↓reduceIte];rw [h7 h0 ha hb,hble_t];rfl)];rfl
     . simp only [↓reduceIte]
       rw [j8 (by simp only [Bool.false_eq_true,↓reduceIte];exact S2 h0 ha hb hble_b)];rfl
    have hO:(if Nat.ble (Nat.lor a.tt b.tt) ls=true then false
      else l8 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
       (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) pz next ws a b pmCut pre mid post (Nat.lor a.tt b.tt)) =
      (d1 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws):=by
     cases hble_t:Nat.ble (Nat.lor a.tt b.tt) ls
     . simp only [Bool.false_eq_true,↓reduceIte]
       exact E4 _ _ _ _ _ ls _ _ _ _ _ _ _ _ _ hle (by rw [h7 h0 ha hb,hble_t];rfl)
     . simp only [↓reduceIte]
       rw [j8 (by simp only [↓reduceIte];rw [h7 h0 ha hb,hble_t];rfl)];rfl
    rw [hA,hO]
    cases (d1 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (d4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
    cases (d1 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
  . simp only [↓reduceIte,K9 _ _ _ _ _ ls _ _ _ _ _ _ _ _ _ hle (n1 hb),
     E4 _ _ _ _ _ ls _ _ _ _ _ _ _ _ _ hle (n1 hb)]
    cases (d1 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (d4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
    cases (d1 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
lemma Vc (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List U->Bool)
  (ws:List U) (a:U) (pre:List U)
  (hle:Nat.ble sz maxNext=true) (h0:Nat.beq ls 0=false) (ha:Nat.beq a.tt ls=false) (hale:Nat.ble a.tt ls=true) :
  ∀ rem mid pmCut,
   F0 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
    (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) ls pz next ws a pre rem mid pmCut =
    (f2 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (F0 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
    (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (b3 (Nat.lor a.tt b.tt) fun tt =>
     Bool.rec (motive:=fun _=>Bool) (l8 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
      (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) pz next ws a b pmCut pre mid post tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (F0 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
     (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
     (b3 (Nat.lor a.tt b.tt) fun tt=>l8 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
      (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) pz next ws a b pmCut pre mid post tt))
    true
    (b3 (Nat.land a.tt b.tt) fun tt=>o6 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
     (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) pz next ws a b pmCut pre mid post tt))
   (Nat.beq b.tt ls)=_
  simp only [g0,d9,ih,f2,d3,List.any_append]
  cases hb:Nat.beq b.tt ls
  . simp only [Bool.false_eq_true,↓reduceIte]
    have hA:(d1 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (d4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws)=false:=by
     rw [j8 (by simp only [Bool.false_eq_true,↓reduceIte];exact S3 h0 ha hb hale)];rfl
    have hO:(if Nat.ble (Nat.lor a.tt b.tt) ls=true then false
      else l8 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext)
       (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) pz next ws a b pmCut pre mid post (Nat.lor a.tt b.tt)) =
      (d1 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws):=by
     cases hble_t:Nat.ble (Nat.lor a.tt b.tt) ls
     . simp only [Bool.false_eq_true,↓reduceIte]
       exact E4 _ _ _ _ _ ls _ _ _ _ _ _ _ _ _ hle (by rw [h7 h0 ha hb,hble_t];rfl)
     . simp only [↓reduceIte]
       rw [j8 (by simp only [↓reduceIte];rw [h7 h0 ha hb,hble_t];rfl)];rfl
    rw [hA,hO]
    cases (d1 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
  . simp only [↓reduceIte,K9 _ _ _ _ _ ls _ _ _ _ _ _ _ _ _ hle (n1 hb),
     E4 _ _ _ _ _ ls _ _ _ _ _ _ _ _ _ hle (n1 hb)]
    cases (d1 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (d4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
    cases (d1 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Ch (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List U->Bool)
  (ws:List U) (hne:Nat.beq sz (Nat.succ maxNext)=false) :
  ∀ rem pre preCut,
   U8 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (g7 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem pre preCut
 unfold U8
 simp only [V3,d9]
 cases hle:Nat.ble sz maxNext
 . simp only [Bool.false_eq_true,↓reduceIte,Bd hle hne,List.any_nil]
 . simp only [↓reduceIte]
   cases h0:Nat.beq ls 0
   . simp only [Bool.false_eq_true,↓reduceIte]
     induction rem generalizing pre preCut with
     | nil=>rfl
     | cons a rest ih =>
      dsimp only
      rw [ih]
      simp only [g7,d3,List.any_append]
      have hi:(if Nat.beq a.tt ls=true
        then F1 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) pz next ws a pre rest [] preCut
        else if Nat.ble a.tt ls=true
         then F0 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) ls pz next ws a pre rest [] preCut
         else E9 cell m60 guard (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) ls pz next ws a pre rest [] preCut) =
        (f2 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws):=by
       cases ha:Nat.beq a.tt ls
       . simp only [Bool.false_eq_true,↓reduceIte]
         cases hale:Nat.ble a.tt ls
         . simp only [Bool.false_eq_true,↓reduceIte];exact Vb _ _ _ _ _ _ _ _ _ _ _ hle h0 ha rest [] preCut
         . simp only [↓reduceIte];exact Vc _ _ _ _ _ _ _ _ _ _ _ hle h0 ha hale rest [] preCut
       . simp only [↓reduceIte];exact Bx _ _ _ _ _ _ _ _ _ _ _ hle (Or.inr ha) rest [] preCut
      rw [hi]
      cases (f2 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
   . simp only [↓reduceIte]
     induction rem generalizing pre preCut with
     | nil=>rfl
     | cons a rest ih =>
      dsimp only
      rw [ih,Bx _ _ _ _ _ _ _ _ _ _ _ hle (Or.inl h0)]
      simp only [g7,d3,d9,List.any_append]
      cases (f2 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
lemma K4 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List U->Bool)
  (ws:List U) (a b:U) (pmCut:ℕ) (pre mid post:List U)
  (hle:Nat.ble sz maxNext=true) (hp:f9 ls a.tt b.tt (Nat.land a.tt b.tt)=true) :
  o5 cell m60 guard (Nat.beq sz maxNext) pz next ws a b pmCut pre mid post (Nat.land a.tt b.tt) =
   (d1 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post false).any
    (fun s=>next s.ls s.pz s.ws):=by
 have hble0:Nat.ble (Nat.sub sz 1) maxNext=true:=by
  rw [Nat.ble_eq] at hle ⊢;change sz - 1 ≤ maxNext;omega
 have hble2:Nat.ble (Nat.succ sz) maxNext=!(Nat.beq sz maxNext):=by
  cases heq:Nat.beq sz maxNext
  . rw [Nat.ble_eq] at hle;have hne:sz≠maxNext:=fun h=>by simp [Nat.beq_eq.mpr h] at heq
    exact Nat.ble_eq.mpr (by omega)
  . have h:=Nat.beq_eq.mp heq
    cases hb:Nat.ble (Nat.succ sz) maxNext
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
 unfold o5 K8 U1 M2 U2 d1 d4
 simp only [g0,d9,x7,i7,p3,Bool.false_and,
  Bool.false_eq_true,↓reduceIte,hp,Bool.not_true,hble0,hle,hble2]
 cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
 . simp
 . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
   cases g8 cell (Nat.land a.tt b.tt) ws
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,
      F6,F8,E6,F7,Bool.true_and,Bool.or_assoc,Bool.and_assoc,
      List.any_cons,List.any_nil,Bool.or_false]
lemma D7 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List U->Bool)
  (ws:List U) (a b:U) (pmCut:ℕ) (pre mid post:List U)
  (hle:Nat.ble sz maxNext=true) (hp:f9 ls a.tt b.tt (Nat.lor a.tt b.tt)=true) :
  l3 cell m60 guard (Nat.beq sz maxNext) pz next ws a b pmCut pre mid post (Nat.lor a.tt b.tt) =
   (d1 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post true).any
    (fun s=>next s.ls s.pz s.ws):=by
 have hble0:Nat.ble (Nat.sub sz 1) maxNext=true:=by
  rw [Nat.ble_eq] at hle ⊢;change sz - 1 ≤ maxNext;omega
 have hble2:Nat.ble (Nat.succ sz) maxNext=!(Nat.beq sz maxNext):=by
  cases heq:Nat.beq sz maxNext
  . rw [Nat.ble_eq] at hle;have hne:sz≠maxNext:=fun h=>by simp [Nat.beq_eq.mpr h] at heq
    exact Nat.ble_eq.mpr (by omega)
  . have h:=Nat.beq_eq.mp heq
    cases hb:Nat.ble (Nat.succ sz) maxNext
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
 unfold l3 K8 U1 M2 U2 d1 d4
 simp only [g0,d9,x7,i7,p3,Bool.false_and,
  Bool.false_eq_true,↓reduceIte,hp,Bool.not_true,hble0,hle,hble2]
 cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
 . simp
 . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
   cases g8 cell (Nat.lor a.tt b.tt) ws
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,
      F6,F8,E6,F7,Bool.true_and,Bool.or_assoc,Bool.and_assoc,
      List.any_cons,List.any_nil,Bool.or_false]
lemma Br (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List U->Bool)
  (ws:List U) (a:U) (pre:List U)
  (hle:Nat.ble sz maxNext=true) (hok:Nat.beq ls 0=true\/Nat.beq a.tt ls=true) :
  ∀ rem mid pmCut,
   E3 cell m60 guard (Nat.beq sz maxNext) pz next ws a pre rem mid pmCut =
    (f2 cell m60 guard false maxNext sz ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  have hpA:f9 ls a.tt b.tt (Nat.land a.tt b.tt)=true:=hok.elim A7 A6
  have hpO:f9 ls a.tt b.tt (Nat.lor a.tt b.tt)=true:=hok.elim A7 A6
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (E3 cell m60 guard (Nat.beq sz maxNext) pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (b3 (Nat.lor a.tt b.tt) fun tt=>l3 cell m60 guard (Nat.beq sz maxNext) pz next ws a b pmCut pre mid post tt))
   true
   (b3 (Nat.land a.tt b.tt) fun tt=>o5 cell m60 guard (Nat.beq sz maxNext) pz next ws a b pmCut pre mid post tt)=_
  simp only [g0,d9,ih,K4 _ _ _ _ _ ls _ _ _ _ _ _ _ _ _ hle hpA,
   D7 _ _ _ _ _ ls _ _ _ _ _ _ _ _ _ hle hpO,f2,d3,List.any_append]
  cases (d1 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (d1 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
lemma Un (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List U->Bool)
  (ws:List U) (a:U) (pre:List U)
  (hle:Nat.ble sz maxNext=true) (h0:Nat.beq ls 0=false) (ha:Nat.beq a.tt ls=false) :
  ∀ rem mid pmCut,
   E1 cell m60 guard (Nat.beq sz maxNext) ls pz next ws a pre rem mid pmCut =
    (f2 cell m60 guard false maxNext sz ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (E1 cell m60 guard (Nat.beq sz maxNext) ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
     (b3 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (l3 cell m60 guard (Nat.beq sz maxNext) pz next ws a b pmCut pre mid post tt) false (Nat.ble tt ls)))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (b3 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (o5 cell m60 guard (Nat.beq sz maxNext) pz next ws a b pmCut pre mid post tt) false (Nat.ble tt ls))
     false (Nat.ble b.tt ls)))
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (E1 cell m60 guard (Nat.beq sz maxNext) ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
     (b3 (Nat.lor a.tt b.tt) fun tt=>l3 cell m60 guard (Nat.beq sz maxNext) pz next ws a b pmCut pre mid post tt))
    true
    (b3 (Nat.land a.tt b.tt) fun tt=>o5 cell m60 guard (Nat.beq sz maxNext) pz next ws a b pmCut pre mid post tt))
   (Nat.beq b.tt ls)=_
  simp only [g0,d9,ih,f2,d3,List.any_append]
  cases hb:Nat.beq b.tt ls
  . simp only [Bool.false_eq_true,↓reduceIte]
    have hA:(if Nat.ble b.tt ls=true then false else if Nat.ble (Nat.land a.tt b.tt) ls=true then false
      else o5 cell m60 guard (Nat.beq sz maxNext) pz next ws a b pmCut pre mid post (Nat.land a.tt b.tt)) =
      (d1 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws):=by
     cases hble_b:Nat.ble b.tt ls
     . simp only [Bool.false_eq_true,↓reduceIte]
       cases hble_t:Nat.ble (Nat.land a.tt b.tt) ls
       . simp only [Bool.false_eq_true,↓reduceIte]
         exact K4 _ _ _ _ _ ls _ _ _ _ _ _ _ _ _ hle (by rw [h7 h0 ha hb,hble_t];rfl)
       . simp only [↓reduceIte]
         rw [j8 (by simp only [Bool.false_eq_true,↓reduceIte];rw [h7 h0 ha hb,hble_t];rfl)];rfl
     . simp only [↓reduceIte]
       rw [j8 (by simp only [Bool.false_eq_true,↓reduceIte];exact S2 h0 ha hb hble_b)];rfl
    have hO:(if Nat.ble (Nat.lor a.tt b.tt) ls=true then false
      else l3 cell m60 guard (Nat.beq sz maxNext) pz next ws a b pmCut pre mid post (Nat.lor a.tt b.tt)) =
      (d1 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws):=by
     cases hble_t:Nat.ble (Nat.lor a.tt b.tt) ls
     . simp only [Bool.false_eq_true,↓reduceIte]
       exact D7 _ _ _ _ _ ls _ _ _ _ _ _ _ _ _ hle (by rw [h7 h0 ha hb,hble_t];rfl)
     . simp only [↓reduceIte]
       rw [j8 (by simp only [↓reduceIte];rw [h7 h0 ha hb,hble_t];rfl)];rfl
    rw [hA,hO]
    cases (d1 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
    cases (d1 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
  . simp only [↓reduceIte,K4 _ _ _ _ _ ls _ _ _ _ _ _ _ _ _ hle (n1 hb),
     D7 _ _ _ _ _ ls _ _ _ _ _ _ _ _ _ hle (n1 hb)]
    cases (d1 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
    cases (d1 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
lemma Uo (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List U->Bool)
  (ws:List U) (a:U) (pre:List U)
  (hle:Nat.ble sz maxNext=true) (h0:Nat.beq ls 0=false) (ha:Nat.beq a.tt ls=false) (hale:Nat.ble a.tt ls=true) :
  ∀ rem mid pmCut,
   E2 cell m60 guard (Nat.beq sz maxNext) ls pz next ws a pre rem mid pmCut =
    (f2 cell m60 guard false maxNext sz ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (E2 cell m60 guard (Nat.beq sz maxNext) ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (b3 (Nat.lor a.tt b.tt) fun tt =>
     Bool.rec (motive:=fun _=>Bool) (l3 cell m60 guard (Nat.beq sz maxNext) pz next ws a b pmCut pre mid post tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (E2 cell m60 guard (Nat.beq sz maxNext) ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
     (b3 (Nat.lor a.tt b.tt) fun tt=>l3 cell m60 guard (Nat.beq sz maxNext) pz next ws a b pmCut pre mid post tt))
    true
    (b3 (Nat.land a.tt b.tt) fun tt=>o5 cell m60 guard (Nat.beq sz maxNext) pz next ws a b pmCut pre mid post tt))
   (Nat.beq b.tt ls)=_
  simp only [g0,d9,ih,f2,d3,List.any_append]
  cases hb:Nat.beq b.tt ls
  . simp only [Bool.false_eq_true,↓reduceIte]
    have hA:(d1 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws)=false:=by
     rw [j8 (by simp only [Bool.false_eq_true,↓reduceIte];exact S3 h0 ha hb hale)];rfl
    have hO:(if Nat.ble (Nat.lor a.tt b.tt) ls=true then false
      else l3 cell m60 guard (Nat.beq sz maxNext) pz next ws a b pmCut pre mid post (Nat.lor a.tt b.tt)) =
      (d1 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws):=by
     cases hble_t:Nat.ble (Nat.lor a.tt b.tt) ls
     . simp only [Bool.false_eq_true,↓reduceIte]
       exact D7 _ _ _ _ _ ls _ _ _ _ _ _ _ _ _ hle (by rw [h7 h0 ha hb,hble_t];rfl)
     . simp only [↓reduceIte]
       rw [j8 (by simp only [↓reduceIte];rw [h7 h0 ha hb,hble_t];rfl)];rfl
    rw [hA,hO]
    cases (d1 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
  . simp only [↓reduceIte,K4 _ _ _ _ _ ls _ _ _ _ _ _ _ _ _ hle (n1 hb),
     D7 _ _ _ _ _ ls _ _ _ _ _ _ _ _ _ hle (n1 hb)]
    cases (d1 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
    cases (d1 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Cb (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List U->Bool)
  (ws:List U) (hne:Nat.beq sz (Nat.succ maxNext)=false) :
  ∀ rem pre preCut,
   T7 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (g7 cell m60 guard false maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem pre preCut
 unfold T7
 simp only [V3,d9]
 cases hle:Nat.ble sz maxNext
 . simp only [Bool.false_eq_true,↓reduceIte,Bd hle hne,List.any_nil]
 . simp only [↓reduceIte]
   cases h0:Nat.beq ls 0
   . simp only [Bool.false_eq_true,↓reduceIte]
     induction rem generalizing pre preCut with
     | nil=>rfl
     | cons a rest ih =>
      dsimp only
      rw [ih]
      simp only [g7,d3,List.any_append]
      have hi:(if Nat.beq a.tt ls=true
        then E3 cell m60 guard (Nat.beq sz maxNext) pz next ws a pre rest [] preCut
        else if Nat.ble a.tt ls=true
         then E2 cell m60 guard (Nat.beq sz maxNext) ls pz next ws a pre rest [] preCut
         else E1 cell m60 guard (Nat.beq sz maxNext) ls pz next ws a pre rest [] preCut) =
        (f2 cell m60 guard false maxNext sz ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws):=by
       cases ha:Nat.beq a.tt ls
       . simp only [Bool.false_eq_true,↓reduceIte]
         cases hale:Nat.ble a.tt ls
         . simp only [Bool.false_eq_true,↓reduceIte];exact Un _ _ _ _ _ _ _ _ _ _ _ hle h0 ha rest [] preCut
         . simp only [↓reduceIte];exact Uo _ _ _ _ _ _ _ _ _ _ _ hle h0 ha hale rest [] preCut
       . simp only [↓reduceIte];exact Br _ _ _ _ _ _ _ _ _ _ _ hle (Or.inr ha) rest [] preCut
      rw [hi]
      cases (f2 cell m60 guard false maxNext sz ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
   . simp only [↓reduceIte]
     induction rem generalizing pre preCut with
     | nil=>rfl
     | cons a rest ih =>
      dsimp only
      rw [ih,Br _ _ _ _ _ _ _ _ _ _ _ hle (Or.inl h0)]
      simp only [g7,d3,d9,List.any_append]
      cases (f2 cell m60 guard false maxNext sz ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
lemma L1 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List U->Bool)
  (ws:List U) (a b:U) (pmCut:ℕ) (pre mid post:List U)
  (hp:f9 ls a.tt b.tt (Nat.land a.tt b.tt)=true) :
  o4 cell m60 guard pz next ws a b pmCut pre mid post (Nat.land a.tt b.tt) =
   (d1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post false).any
    (fun s=>next s.ls s.pz s.ws):=by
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
 unfold o4 J9 d1 d4
 simp only [g0,d9,x7,i7,p3,Bool.false_and,Bool.true_and,
  Bool.false_eq_true,↓reduceIte,hp,Bool.not_true,hble0,hble1,hble2,List.append_nil]
 cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
 . simp
 . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
   cases g8 cell (Nat.land a.tt b.tt) ws
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
     cases Nat.beq (Nat.lor (Nat.lor pmCut (b8 false post)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) m60 <;> simp
lemma E5 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List U->Bool)
  (ws:List U) (a b:U) (pmCut:ℕ) (pre mid post:List U)
  (hp:f9 ls a.tt b.tt (Nat.lor a.tt b.tt)=true) :
  k8 cell m60 guard pz next ws a b pmCut pre mid post (Nat.lor a.tt b.tt) =
   (d1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post true).any
    (fun s=>next s.ls s.pz s.ws):=by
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
 unfold k8 J9 d1 d4
 simp only [g0,d9,x7,i7,p3,Bool.false_and,Bool.true_and,
  Bool.false_eq_true,↓reduceIte,hp,Bool.not_true,hble0,hble1,hble2,List.append_nil]
 cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
 . simp
 . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
   cases g8 cell (Nat.lor a.tt b.tt) ws
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
     cases Nat.beq (Nat.lor (Nat.lor pmCut (b8 false post)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) m60 <;> simp
lemma By (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List U->Bool)
  (ws:List U) (a:U) (pre:List U)
  (hok:Nat.beq ls 0=true\/Nat.beq a.tt ls=true) :
  ∀ rem mid pmCut,
   F4 cell m60 guard pz next ws a pre rem mid pmCut =
    (f2 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  have hpA:f9 ls a.tt b.tt (Nat.land a.tt b.tt)=true:=hok.elim A7 A6
  have hpO:f9 ls a.tt b.tt (Nat.lor a.tt b.tt)=true:=hok.elim A7 A6
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (F4 cell m60 guard pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (b3 (Nat.lor a.tt b.tt) fun tt=>k8 cell m60 guard pz next ws a b pmCut pre mid post tt))
   true
   (b3 (Nat.land a.tt b.tt) fun tt=>o4 cell m60 guard pz next ws a b pmCut pre mid post tt)=_
  simp only [g0,d9,ih,L1 _ _ _ maxNext ls _ _ _ _ _ _ _ _ _ hpA,
   E5 _ _ _ maxNext ls _ _ _ _ _ _ _ _ _ hpO,f2,d3,List.any_append]
  cases (d1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (d1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
lemma Vd (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List U->Bool)
  (ws:List U) (a:U) (pre:List U)
  (h0:Nat.beq ls 0=false) (ha:Nat.beq a.tt ls=false) :
  ∀ rem mid pmCut,
   F2 cell m60 guard ls pz next ws a pre rem mid pmCut =
    (f2 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (F2 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
     (b3 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (k8 cell m60 guard pz next ws a b pmCut pre mid post tt) false (Nat.ble tt ls)))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (b3 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (o4 cell m60 guard pz next ws a b pmCut pre mid post tt) false (Nat.ble tt ls))
     false (Nat.ble b.tt ls)))
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (F2 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
     (b3 (Nat.lor a.tt b.tt) fun tt=>k8 cell m60 guard pz next ws a b pmCut pre mid post tt))
    true
    (b3 (Nat.land a.tt b.tt) fun tt=>o4 cell m60 guard pz next ws a b pmCut pre mid post tt))
   (Nat.beq b.tt ls)=_
  simp only [g0,d9,ih,f2,d3,List.any_append]
  cases hb:Nat.beq b.tt ls
  . simp only [Bool.false_eq_true,↓reduceIte]
    have hA:(if Nat.ble b.tt ls=true then false else if Nat.ble (Nat.land a.tt b.tt) ls=true then false
      else o4 cell m60 guard pz next ws a b pmCut pre mid post (Nat.land a.tt b.tt)) =
      (d1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws):=by
     cases hble_b:Nat.ble b.tt ls
     . simp only [Bool.false_eq_true,↓reduceIte]
       cases hble_t:Nat.ble (Nat.land a.tt b.tt) ls
       . simp only [Bool.false_eq_true,↓reduceIte]
         exact L1 _ _ _ maxNext ls _ _ _ _ _ _ _ _ _ (by rw [h7 h0 ha hb,hble_t];rfl)
       . simp only [↓reduceIte]
         rw [j8 (by simp only [Bool.false_eq_true,↓reduceIte];rw [h7 h0 ha hb,hble_t];rfl)];rfl
     . simp only [↓reduceIte]
       rw [j8 (by simp only [Bool.false_eq_true,↓reduceIte];exact S2 h0 ha hb hble_b)];rfl
    have hO:(if Nat.ble (Nat.lor a.tt b.tt) ls=true then false
      else k8 cell m60 guard pz next ws a b pmCut pre mid post (Nat.lor a.tt b.tt)) =
      (d1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws):=by
     cases hble_t:Nat.ble (Nat.lor a.tt b.tt) ls
     . simp only [Bool.false_eq_true,↓reduceIte]
       exact E5 _ _ _ maxNext ls _ _ _ _ _ _ _ _ _ (by rw [h7 h0 ha hb,hble_t];rfl)
     . simp only [↓reduceIte]
       rw [j8 (by simp only [↓reduceIte];rw [h7 h0 ha hb,hble_t];rfl)];rfl
    rw [hA,hO]
    cases (d1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
    cases (d1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
  . simp only [↓reduceIte,L1 _ _ _ maxNext ls _ _ _ _ _ _ _ _ _ (n1 hb),
     E5 _ _ _ maxNext ls _ _ _ _ _ _ _ _ _ (n1 hb)]
    cases (d1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
    cases (d1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
lemma Ve (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List U->Bool)
  (ws:List U) (a:U) (pre:List U)
  (h0:Nat.beq ls 0=false) (ha:Nat.beq a.tt ls=false) (hale:Nat.ble a.tt ls=true) :
  ∀ rem mid pmCut,
   F3 cell m60 guard ls pz next ws a pre rem mid pmCut =
    (f2 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (F3 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (b3 (Nat.lor a.tt b.tt) fun tt =>
     Bool.rec (motive:=fun _=>Bool) (k8 cell m60 guard pz next ws a b pmCut pre mid post tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (F3 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
     (b3 (Nat.lor a.tt b.tt) fun tt=>k8 cell m60 guard pz next ws a b pmCut pre mid post tt))
    true
    (b3 (Nat.land a.tt b.tt) fun tt=>o4 cell m60 guard pz next ws a b pmCut pre mid post tt))
   (Nat.beq b.tt ls)=_
  simp only [g0,d9,ih,f2,d3,List.any_append]
  cases hb:Nat.beq b.tt ls
  . simp only [Bool.false_eq_true,↓reduceIte]
    have hA:(d1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws)=false:=by
     rw [j8 (by simp only [Bool.false_eq_true,↓reduceIte];exact S3 h0 ha hb hale)];rfl
    have hO:(if Nat.ble (Nat.lor a.tt b.tt) ls=true then false
      else k8 cell m60 guard pz next ws a b pmCut pre mid post (Nat.lor a.tt b.tt)) =
      (d1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws):=by
     cases hble_t:Nat.ble (Nat.lor a.tt b.tt) ls
     . simp only [Bool.false_eq_true,↓reduceIte]
       exact E5 _ _ _ maxNext ls _ _ _ _ _ _ _ _ _ (by rw [h7 h0 ha hb,hble_t];rfl)
     . simp only [↓reduceIte]
       rw [j8 (by simp only [↓reduceIte];rw [h7 h0 ha hb,hble_t];rfl)];rfl
    rw [hA,hO]
    cases (d1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
  . simp only [↓reduceIte,L1 _ _ _ maxNext ls _ _ _ _ _ _ _ _ _ (n1 hb),
     E5 _ _ _ maxNext ls _ _ _ _ _ _ _ _ _ (n1 hb)]
    cases (d1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
    cases (d1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (d4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem K1 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List U->Bool)
  (ws:List U) :
  ∀ rem pre preCut,
   K5 cell m60 guard ls pz next ws rem pre preCut =
    (g7 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem pre preCut
 unfold K5
 simp only [d9]
 cases h0:Nat.beq ls 0
 . simp only [Bool.false_eq_true,↓reduceIte]
   induction rem generalizing pre preCut with
   | nil=>rfl
   | cons a rest ih =>
    dsimp only
    rw [ih]
    simp only [g7,d3,List.any_append]
    have hi:(if Nat.beq a.tt ls=true
      then F4 cell m60 guard pz next ws a pre rest [] preCut
      else if Nat.ble a.tt ls=true
       then F3 cell m60 guard ls pz next ws a pre rest [] preCut
       else F2 cell m60 guard ls pz next ws a pre rest [] preCut) =
      (f2 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws):=by
     cases ha:Nat.beq a.tt ls
     . simp only [Bool.false_eq_true,↓reduceIte]
       cases hale:Nat.ble a.tt ls
       . simp only [Bool.false_eq_true,↓reduceIte];exact Vd _ _ _ maxNext _ _ _ _ _ _ h0 ha rest [] preCut
       . simp only [↓reduceIte];exact Ve _ _ _ maxNext _ _ _ _ _ _ h0 ha hale rest [] preCut
     . simp only [↓reduceIte];exact By _ _ _ maxNext _ _ _ _ _ _ (Or.inr ha) rest [] preCut
    rw [hi]
    cases (f2 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
 . simp only [↓reduceIte]
   induction rem generalizing pre preCut with
   | nil=>rfl
   | cons a rest ih =>
    dsimp only
    rw [ih,By _ _ _ maxNext _ _ _ _ _ _ (Or.inl h0)]
    simp only [g7,d3,d9,List.any_append]
    cases (f2 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
def Cx (m60 guard:ℕ) (eq0:Bool) (next0:ℕ->ℕ->List U->Bool)
  (a:U) (preCut0:ℕ) (pre post:List U) (tt pz0:ℕ):Bool :=
 b3 (Nat.land a.hi a.s1) fun zs0 =>
 b3 (Nat.lor (Nat.lor preCut0 (t9 post)) zs0) fun baseZ0 =>
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (b3 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (b3 (Nat.xor m60 a.lo) fun zlo =>
        b3 (Nat.xor m60 a.hi) fun zhi =>
         i0 pre post fun r=>next0 tt pza (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::a::r))
       (Nat.beq (Nat.lor baseZ0 a.s0) m60))
      (Nat.beq (Nat.land pza guard) guard))
    false eq0)
   true
   (Bool.rec (motive:=fun _=>Bool) false
    (b3 (Nat.xor m60 a.lo) fun zlo =>
     b3 (Nat.xor m60 a.hi) fun zhi =>
      i0 pre post fun r=>next0 tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
    (Nat.beq baseZ0 m60))
def x8 (cell m60 guard:ℕ) (eq0:Bool) (pz:ℕ) (next0:ℕ->ℕ->List U->Bool) (ws:List U)
  (a:U) (preCut0:ℕ) (pre post:List U) (tt:ℕ):Bool :=
 b3 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Cx m60 guard eq0 next0 a preCut0 pre post tt pz0)
    (g8 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def V4 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List U->Bool) (ws:List U)
  (rem pre:List U) (preCut0:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool) false
  (D4 (Nat.beq sz maxNext) fun eq0 =>
   Bool.rec (motive:=fun _=>Bool)
    (List.rec (motive:=fun _=>List U->ℕ->Bool) (fun _ _=>false)
     (fun a post ih pre preCut0 =>
      Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
       (b3 (Nat.xor cell a.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (x8 cell m60 guard eq0 pz next0 ws a preCut0 pre post tt)
          false (Nat.ble tt ls))
         (x8 cell m60 guard eq0 pz next0 ws a preCut0 pre post tt)
         (Nat.beq a.tt ls)))
     rem pre preCut0)
    (List.rec (motive:=fun _=>List U->ℕ->Bool) (fun _ _=>false)
     (fun a post ih pre preCut0 =>
      Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
       (b3 (Nat.xor cell a.tt) fun tt=>x8 cell m60 guard eq0 pz next0 ws a preCut0 pre post tt))
     rem pre preCut0)
    (Nat.beq ls 0))
  (Nat.ble sz maxNext)
def p0 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List U) (a:U) (preCut0:ℕ) (r post:List U):List e8 :=
 let tt:=Nat.xor cell a.tt
 if !m0 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !g8 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:U:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (b8 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def m6 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List U):List U->List U->ℕ->List e8
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  p0 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  m6 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
lemma Tz {cell m60 guard maxNext sz ls pz:ℕ} {ws:List U}
  (hgt:Nat.ble sz maxNext=false) :
  ∀ rem pre preCut0,m6 cell m60 guard maxNext sz ls pz ws rem pre preCut0=[]:=by
 have h2:Nat.ble (Nat.succ sz) maxNext=false:=by
  cases h:Nat.ble (Nat.succ sz) maxNext
  . rfl
  . exfalso
    have hle2:sz+1 ≤ maxNext:=Nat.ble_eq.mp h
    have hgt':¬ sz ≤ maxNext:=fun hl=>by simp [Nat.ble_eq.mpr hl] at hgt
    omega
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  simp only [m6,ih,List.append_nil]
  unfold p0
  simp only [hgt,h2,Bool.false_and,Bool.false_eq_true,↓reduceIte,List.append_nil]
  split_ifs <;> rfl
lemma U7 (cell m60 guard maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List U->Bool)
  (ws:List U) (a:U) (preCut0:ℕ) (pre post:List U)
  (hle:Nat.ble sz maxNext=true) (hp:m0 ls a.tt (Nat.xor cell a.tt)=true) :
  x8 cell m60 guard (Nat.beq sz maxNext) pz next0 ws a preCut0 pre post (Nat.xor cell a.tt) =
   (p0 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any
    (fun s=>next0 s.ls s.pz s.ws):=by
 have hble2:Nat.ble (Nat.succ sz) maxNext=!(Nat.beq sz maxNext):=by
  cases heq:Nat.beq sz maxNext
  . rw [Nat.ble_eq] at hle;have hne:sz≠maxNext:=fun h=>by simp [Nat.beq_eq.mpr h] at heq
    exact Nat.ble_eq.mpr (by omega)
  . have h:=Nat.beq_eq.mp heq
    cases hb:Nat.ble (Nat.succ sz) maxNext
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
 unfold x8 Cx p0
 simp only [g0,d9,x7,p3,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte,hle,hble2,Bool.true_and]
 cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
 . simp
 . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
   cases g8 cell (Nat.xor cell a.tt) ws
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,
      F6,F8,E6,F7,Bool.true_and,Bool.or_assoc,Bool.and_assoc,
      List.any_cons,List.any_nil,Bool.or_false]
theorem Cs (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List U->Bool)
  (ws:List U) :
  ∀ rem pre preCut0,
   V4 cell m60 guard maxNext sz ls pz next0 ws rem pre preCut0 =
    (m6 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 intro rem pre preCut0
 unfold V4
 simp only [V3,d9]
 cases hle:Nat.ble sz maxNext
 . simp only [Bool.false_eq_true,↓reduceIte,Tz hle,List.any_nil]
 . simp only [↓reduceIte]
   cases h0:Nat.beq ls 0
   . simp only [Bool.false_eq_true,↓reduceIte]
     induction rem generalizing pre preCut0 with
     | nil=>rfl
     | cons a post ih =>
      dsimp only
      rw [ih,g0]
      have hu:(if Nat.beq a.tt ls=true
        then x8 cell m60 guard (Nat.beq sz maxNext) pz next0 ws a preCut0 pre post (Nat.xor cell a.tt)
        else if Nat.ble (Nat.xor cell a.tt) ls=true then false
         else x8 cell m60 guard (Nat.beq sz maxNext) pz next0 ws a preCut0 pre post (Nat.xor cell a.tt)) =
        (p0 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws):=by
       cases ha:Nat.beq a.tt ls
       . simp only [Bool.false_eq_true,↓reduceIte]
         cases hbt:Nat.ble (Nat.xor cell a.tt) ls
         . simp only [Bool.false_eq_true,↓reduceIte]
           have hp:m0 ls a.tt (Nat.xor cell a.tt)=true:=by unfold m0;simp only [d9,h0,ha,hbt,Bool.false_eq_true,↓reduceIte]
           exact U7 _ _ _ _ _ _ _ _ _ _ _ _ _ hle hp
         . simp only [↓reduceIte]
           have hp:m0 ls a.tt (Nat.xor cell a.tt)=false:=by unfold m0;simp only [d9,h0,ha,hbt,Bool.false_eq_true,↓reduceIte]
           unfold p0;simp only [hp,Bool.not_false,↓reduceIte];rfl
       . simp only [↓reduceIte]
         have hp:m0 ls a.tt (Nat.xor cell a.tt)=true:=by unfold m0;simp only [d9,h0,ha,Bool.false_eq_true,↓reduceIte]
         exact U7 _ _ _ _ _ _ _ _ _ _ _ _ _ hle hp
      rw [hu]
      simp only [m6,List.any_append]
      cases (p0 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
   . simp only [↓reduceIte]
     induction rem generalizing pre preCut0 with
     | nil=>rfl
     | cons a post ih =>
      dsimp only
      have hp:m0 ls a.tt (Nat.xor cell a.tt)=true:=by unfold m0;rw [d9,h0];rfl
      rw [ih,g0,U7 _ _ _ _ _ _ _ _ _ _ _ _ _ hle hp]
      simp only [m6,List.any_append]
      cases (p0 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
def M0 (cell target m60 guard:ℕ) (nk:ℕ)
  (next0:ℕ->ℕ->List U->Bool) (ls pz:ℕ) (ws:List U):Bool :=
 b3 (u0 ws) fun sz =>
  b3 (Nat.succ nk) fun maxNext =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (T7 cell m60 guard maxNext sz ls pz next0 ws ws [] 0)
      (K5 cell m60 guard ls pz next0 ws ws [] 0)
      (Nat.beq sz (Nat.succ maxNext)))
     (Nat.beq (t9 ws) m60))
    true (i6 target ws)
def M3 (cell target m60 guard:ℕ) (nk:ℕ)
  (next0 next1:ℕ->ℕ->List U->Bool) (ls pz:ℕ) (ws:List U):Bool :=
 b3 (u0 ws) fun sz =>
  b3 (Nat.succ nk) fun maxNext =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool)
      (V4 cell m60 guard maxNext sz ls pz next0 ws ws [] 0)
      true
      (U8 cell m60 guard maxNext sz ls pz next1 ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false
      (K5 cell m60 guard ls pz next0 ws ws [] 0)
      (Nat.beq (t9 ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
    true (i6 target ws)
def o9 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List U->Bool)×(ℕ->ℕ->List U->Bool) :=
 Nat.rec (motive:=fun _=>(ℕ->ℕ->List U->Bool)×(ℕ->ℕ->List U->Bool))
  (fun _ _ ws=>i6 target ws,fun _ _ ws=>i6 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List U->Bool)×(ℕ->ℕ->List U->Bool))
    (fun _ _ ws=>n5 false target ngoal ws,fun _ _ ws=>n5 true target ngoal ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List U->Bool)×(ℕ->ℕ->List U->Bool))
      (fun _ _ ws=>t7 false cell target ngoal ws,fun _ _ ws=>t7 true cell target ngoal ws)
      (fun k2 _ =>
       Prod.rec (motive:=fun _=>(ℕ->ℕ->List U->Bool)×(ℕ->ℕ->List U->Bool))
        (fun ih0 ih1 =>
         (M0 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0,
          M3 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0 ih1))
        ih)
      k1)
    k)
def f7 (cell target ngoal m60 guard:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List U):Bool :=
 if nb then (o9 cell target ngoal m60 guard k).2 ls pz ws
 else (o9 cell target ngoal m60 guard k).1 ls pz ws
theorem K6 (cell target ngoal m60 guard k:ℕ) :
  o9 cell target ngoal m60 guard (k+3) =
   (M0 cell target m60 guard (k+2)
    (o9 cell target ngoal m60 guard (k+2)).1,
    M3 cell target m60 guard (k+2)
    (o9 cell target ngoal m60 guard (k+2)).1
    (o9 cell target ngoal m60 guard (k+2)).2):=rfl
def p6 (cell m60 guard nk:ℕ) (p:Bool×e8):List (Bool×e8) :=
 let sz:=u0 p.2.ws
 let maxNext:=Nat.succ nk
 if !p.1||Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (b8 false p.2.ws) m60 then
   (g7 cell m60 guard false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (g7 cell m60 guard true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (m6 cell m60 guard maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
theorem Wf (cell target ngoal m60 guard k2:ℕ) (p:Bool×e8) :
  f7 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (i6 target p.2.ws||(p6 cell m60 guard (Nat.succ (Nat.succ k2)) p).any
    (fun q=>f7 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases hnb:p.1
 . unfold f7 p6
   simp only [hnb,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,K6]
   unfold M0
   simp only [g0,d9,p3]
   intro h
   cases hg:i6 target p.2.ws
   . simp only [hg,Bool.false_eq_true,↓reduceIte,Bool.false_or] at h ⊢
     cases hc:Nat.beq (b8 false p.2.ws) m60
     . simp [hc] at h
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at h ⊢
       cases hsz:Nat.beq (u0 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
       . simp only [hsz,↓reduceIte,Bool.false_eq_true] at h
         rwa [Cb _ _ _ _ _ _ _ _ _ hsz] at h
       . simp only [hsz,↓reduceIte] at h
         rw [Nat.beq_eq.mp hsz]
         rwa [K1 cell m60 guard (Nat.succ (Nat.succ (Nat.succ k2)))] at h
   . simp
 . unfold f7 p6
   simp only [hnb,↓reduceIte,Bool.not_true,Bool.false_or,K6]
   unfold M3
   simp only [g0,d9,p3]
   intro h
   cases hg:i6 target p.2.ws
   . simp only [hg,Bool.false_eq_true,↓reduceIte,Bool.false_or] at h ⊢
     cases hsz:Nat.beq (u0 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . simp only [hsz,↓reduceIte,Bool.false_eq_true,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true] at h ⊢
       rw [Ch _ _ _ _ _ _ _ _ _ hsz,Cs] at h
       split_ifs at h with h1
       . exact Or.inl h1
       . exact Or.inr h
     . simp only [hsz,↓reduceIte] at h ⊢
       cases hc:Nat.beq (b8 false p.2.ws) m60
       . simp [hc] at h
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at h ⊢
         rw [Nat.beq_eq.mp hsz]
         rwa [K1 cell m60 guard (Nat.succ (Nat.succ (Nat.succ k2)))] at h
   . simp
theorem Vl (cell target ngoal m60 guard k:ℕ) (nb:Bool) (st0:e8) :
  (i6 target st0.ws||(p6 cell m60 guard (k+2) (nb,st0)).any
   (fun q=>f7 cell target ngoal m60 guard (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   f7 cell target ngoal m60 guard (k+3) nb st0.ls st0.pz st0.ws=true:=by
 cases nb
 . unfold f7 p6
   simp only [Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,K6]
   unfold M0
   simp only [g0,d9,p3]
   intro h
   cases hg:i6 target st0.ws
   . simp only [hg,Bool.false_eq_true,↓reduceIte,Bool.false_or] at h ⊢
     cases hc:Nat.beq (b8 false st0.ws) m60
     . simp [hc] at h
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at h ⊢
       cases hsz:Nat.beq (u0 st0.ws) (Nat.succ (Nat.succ (k+2)))
       . simp only [hsz,↓reduceIte,Bool.false_eq_true]
         rw [Cb _ _ _ _ _ _ _ _ _ hsz];exact h
       . simp only [hsz,↓reduceIte]
         rw [Nat.beq_eq.mp hsz] at h
         rw [K1 cell m60 guard (Nat.succ (k+2))];exact h
   . simp
 . unfold f7 p6
   simp only [↓reduceIte,Bool.not_true,Bool.false_or,K6]
   unfold M3
   simp only [g0,d9,p3]
   intro h
   cases hg:i6 target st0.ws
   . simp only [hg,Bool.false_eq_true,↓reduceIte,Bool.false_or] at h ⊢
     cases hsz:Nat.beq (u0 st0.ws) (Nat.succ (Nat.succ (k+2)))
     . simp only [hsz,↓reduceIte,Bool.false_eq_true,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true] at h ⊢
       rw [Ch _ _ _ _ _ _ _ _ _ hsz,Cs]
       rcases h with h1 | h2
       . simp [h1]
       . split_ifs <;> [rfl;exact h2]
     . simp only [hsz,↓reduceIte] at h ⊢
       cases hc:Nat.beq (b8 false st0.ws) m60
       . simp [hc] at h
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at h ⊢
         rw [Nat.beq_eq.mp hsz] at h
         rw [K1 cell m60 guard (Nat.succ (k+2))];exact h
   . simp
theorem Tv (cell target ngoal m60 guard k2:ℕ) (ps:List (Bool×e8))
  (hgoal:ps.all (fun p=>!i6 target p.2.ws)=true)
  (hkids:(ps.flatMap (p6 cell m60 guard (Nat.succ (Nat.succ k2)))).all
   (fun q=>!f7 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!f7 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at hgoal hkids ⊢
 intro p hp
 have hg:i6 target p.2.ws=false:=by simpa using hgoal p hp
 rw [Bool.not_eq_true']
 cases h:f7 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso
   have himp:=Wf cell target ngoal m60 guard k2 p h
   rw [hg,Bool.false_or,List.any_eq_true] at himp
   obtain ⟨q,hq,hnq⟩:=himp
   have hm:q ∈ ps.flatMap (p6 cell m60 guard (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩
   have:=hkids q hm
   simp [hnq] at this
theorem Uc (cell target ngoal m60 guard k2:ℕ) (rs:List e8)
  (hgoal:rs.all (fun s=>!i6 target s.ws)=true)
  (hkids:(rs.flatMap (fun s=>p6 cell m60 guard (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!f7 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!f7 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Tv cell target ngoal m60 guard k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using hgoal)
  (by simpa [List.flatMap_map,Function.comp] using hkids)
 simpa [List.all_map,Function.comp] using h1
def d5 (ws:List U):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def q4 (m60 guard binit k:ℕ) (l:List U):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (d5 l)) guard) guard &&
 Nat.beq (b8 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then l9 m60 l else true)
end FastEval
section Soundness
def G2 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,b9 x l ≤ 1/\(b9 x l=1->P l)
structure c7 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:U):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=m8 pairs w.tt
 hhi:w.hi=m7 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:G2 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:G2 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma r9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:U}
  (hw:c7 M pairs lanes w) :
  G2 w.c lanes.length (fun l=>d7 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ x5 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,F9]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=U9 ha1 hb1
 refine ⟨h1,fun he=>(n2 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma v4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:U}
  (hw:c7 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,m3,m2]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma K7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:U}
  (hw:c7 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,m3,m2]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma D9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:U}
  (hw:c7 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,m3,m2]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Xb {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:U}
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
 . rw [ha.hlo,hb.hlo,Wx]
 . rw [ha.hhi,hb.hhi,Wv]
 . refine ⟨x5 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [F9]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=U9 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [l6]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨D5 ha.hb.1,fun l hl=>?_⟩
   rw [v6]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=U0 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [l6,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Xi {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:U}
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
 . rw [m4,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Xf]
 . rw [ha.hhi,hb.hhi,Xd]
 . refine ⟨D5 ha.ha.1,fun l hl=>?_⟩
   rw [v6]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=U0 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [m4,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨x5 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [F9]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=U9 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [m4]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,v7 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,v7 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Xc {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:U}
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
 . rw [ha.hlo,Wy (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Ww (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,m3,m2]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [E8 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [E8 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Tx {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:U}
  (ha:c7 M pairs lanes a) (hb:c7 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b9 (a.c&&&b.c) l ≤ b9 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,v6,F9]
 . exact Up h1 h2 h3 h4
 . exact Ux h1 h2 h3 h4
lemma Ws (M p q a b z:ℕ) (hz:z ∈ c8 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Xa (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ e0 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [e0,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma B2 (M p q a b z:ℕ) (hz:z ∈ c8 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Wm (M p q a b z:ℕ) (hz:z ∈ c8 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma A8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List U} (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (h:f1 (c8 M) (e0 M) target nu zs (ws.map U.tt).toFinset) :
  b8 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [t0,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Tn (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Ws M pairs[r].1 pairs[r].2) (Xa M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [D9 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d3 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [D9 (hwf w hw)] at hwr;simp [hr] at hwr
lemma S9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List U} (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (h:f1 (c8 M) (e0 M) target 0 zs (ws.map U.tt).toFinset) :
  b8 false ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [t0,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=To (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (B2 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [v4 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d3 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [v4 (hwf w hw)] at hwr;simp [hr] at hwr
lemma D8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List U} (hnd:(ws.map U.tt).Nodup)
  (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (h:f1 (c8 M) (e0 M) target nu zs (ws.map U.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k+1) :
  b8 false ws=2^pairs.length - 1:=by
 have hcard_le:=k9 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [t0,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=S8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (B2 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [v4 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d3 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [v4 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Te {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),f1 (c8 M) (e0 M) target nu zs s->s.card=zs.length ->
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
    have htcard:=k9 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w,hw,hd⟩:=S8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (B2 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases B2 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases B2 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Wm M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
        . have hRrest:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
          have hSrest:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
          exact ⟨R',S',hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),hdisj,hcov⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=k9 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
    obtain ⟨w,hw,hd⟩:=S8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (B2 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma M1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List U) (hwf:∀ w ∈ rest,c7 M pairs lanes w)
  (R S:Finset ℕ) (r0 sA:ℕ)
  (hR:R ⊆ (rest.map U.tt).toFinset) (hS:S ⊆ (rest.map U.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor r0 sA) (b8 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,f0,f0]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,t0,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [D9 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [D9 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(d3 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(d3 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [D9 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Tr {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List U),(ws.map U.tt).Nodup->(∀ w ∈ ws,c7 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (r0 sA:ℕ),
   R ⊆ (ws.map U.tt).toFinset->S ⊆ (ws.map U.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) ->
   B0 (2^pairs.length - 1) ws r0 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S r0 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,f0];apply Nat.eq_of_testBit_eq;intro r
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
  have hnd':w.tt ∉ rest.map U.tt/\(rest.map U.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c7 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (A3 (Nat.land w.hi w.s1) (fun wA=>A3 (G5 rest) (fun suf =>
   fun r0 sA=>Bool.rec (b3 (Nat.lor r0 w.s0) (fun r1=>b3 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec
     (Bool.rec
      (Bool.rec false (B0 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1)))
      true
      (Bool.rec false (B0 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1))))
     (Bool.rec false (B0 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (B0 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 r0))))
    true (Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1))))) r0 sA=true
  simp only [Cw,g0,d9,U4]
  by_cases hdone:Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map U.tt).toFinset->A.erase w.tt ⊆ (rest.map U.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length ≤ r->(Nat.lor r0 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [f0,Nat.testBit_lor,v4 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length ≤ r->r0.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [f0,Nat.testBit_lor,f3,K7 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor r0 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [f0,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [f0,Nat.testBit_lor,v4 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),r0.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [f0,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [f0,Nat.testBit_lor,f3,K7 hwf_w];simp [hr,hu1,hu2]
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
       . right;left;rw [f0,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,f0,Nat.testBit_lor,v4 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [f0,Nat.testBit_lor,f3,K7 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=M1 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
         . left;rw [f0,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [f0,Nat.testBit_lor,v4 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,f0,Nat.testBit_lor,f3,K7 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=M1 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte]
        by_cases hwS:w.tt ∈ S
        . have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map U.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=M1 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          have hrec:=ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          simp only [hsuf,hrec,↓reduceIte];split_ifs <;> rfl
        . have hSrest:S ⊆ (rest.map U.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=M1 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          have hrec:=ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
          simp only [hsuf,hrec,↓reduceIte]
lemma S7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List U} (hnd:(ws.map U.tt).Nodup)
  (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (h:f1 (c8 M) (e0 M) target nu zs (ws.map U.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k) :
  l9 (2^pairs.length - 1) ws=true:=by
 unfold l9;rw [d9,p3]
 by_cases h0:Nat.beq (b8 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=k9 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=D8 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Te hp zs nu (ws.map U.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Tr ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma T0 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List U}
  (hnd:(ws.map U.tt).Nodup)
  (h:f1 (c8 M) (e0 M) target nb.toNat zs (ws.map U.tt).toFinset) (hle:zs.length ≤ 1) :
  n5 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=K2 hnd h
  simp [n5,p7,ha]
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
    have hs':(ws.map U.tt).toFinset={a,b}:=by simpa using hs
    have hlen:ws.length=2:=by
     rw [← List.length_map U.tt,← List.toFinset_card_of_nodup hnd,hs',Finset.card_pair hab]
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
     simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [n5,p7,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [n5,p7,Bool.or_eq_true,Nat.beq_eq,f3];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [n5,p7,Bool.or_eq_true,Nat.beq_eq,f0];right;rw [h1,h2,Nat.or_comm,← he]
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
     have hs':(ws.map U.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=K2 hnd hs'
     simp only [e0,Finset.mem_filter,Finset.mem_singleton] at hz
     have hae:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
     simp [n5,p7,hx,hae]
lemma Bs {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List U}
  (hnd:(ws.map U.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:f1 (c8 M) (e0 M) target nb.toNat zs (ws.map U.tt).toFinset) (hle:zs.length ≤ 2) :
  t7 nb M target (M^^^target) ws=true:=by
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
 . have hr1:=T0 hnd h h1
   cases ws with
   | nil=>simp [n5] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [t7,n5] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [n5,p7,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [t7,g0,p7,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [n5] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=k9 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    have hex2:∃ isU1 isU2 s1 d6,
      isU1.toNat+isU2.toNat ≤ nb.toNat /\
      j9 (c8 M) (e0 M) isU1 (ws.map U.tt).toFinset z1 s1 /\
      j9 (c8 M) (e0 M) isU2 s1 z2 d6/\d6={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨d6,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩ | ⟨hp1,hs1,⟨d6,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩⟩
     . exact ⟨false,false,s1,d6,by simp,hs1,hs2,htl⟩
     . exact ⟨false,true,s1,d6,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,false,s1,d6,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,true,s1,d6,by cases nb <;> simp at hp1 hp2,hs1,hs2,htl⟩
    obtain ⟨isU1,isU2,s1,d6,hnu12,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩:=hex2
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
       simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
       simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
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
       simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
       have htz:target=z1&&&w\/target=z1|||w:=by
        rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact hz2.1
        . rcases hz2.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have habsorb:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [t7,g0,p7,Bool.or_eq_true,Nat.beq_eq,f3,f0]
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
        simp only [t7,g0,p7,Bool.or_eq_true,Nat.beq_eq,f3,f0,n6]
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
        simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
        have htz:target=z1&&&w\/target=z1|||w:=by
         rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact hz2.1
         . rcases hz2.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [t7,g0,p7,Bool.or_eq_true,Nat.beq_eq,f3,f0,n6]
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
       simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
       have htz:target=z1&&&c\/target=z1|||c:=by
        rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact hz2.1
        . rcases hz2.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [t7,g0,p7,Bool.or_eq_true,Nat.beq_eq,f3,f0]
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
def e5 (ws:List U) (l:ℕ):ℕ:=(ws.map fun w=>b9 w.c l).sum
lemma Uf {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List U} (hnd:(ws.map U.tt).Nodup) (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  e5 ws l ≤ ((ws.map U.tt).toFinset.filter (fun t=>d7 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [e5]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c7 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(r9 hwf_w).2 l hl
  simp only [e5,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map U.tt).toFinset.filter (fun t=>d7 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:d7 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold e5 at iht;omega
  . have hc0:b9 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
def k0 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List U):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b9 pz l ≤ 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu ≤ 1 /\
   h5 (c8 M_l) (e0 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,f4 M_l av (w.tt&&&M_l)) /\
   b9 pz l+lb_l+e5 ws l=32+u+k
lemma Uq {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List U}
  (h:k0 avM_fn lanes k nu2 pz ws) (hle:nu1 ≤ nu2) :
  k0 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩
 obtain ⟨h62,u,un,av,hun,hr,hav,heq⟩:=h.2 l hl
 exact ⟨h62,u,un,av,by omega,hr,hav,heq⟩
lemma E0 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f6 (c8 p.1) (e0 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List U}
  (hnd:(ws.map U.tt).Nodup) (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (hinv:k0 avM_fn lanes k nu pz ws)
  (htr:f1 (c8 M) (e0 M) target nu zs (ws.map U.tt).toFinset) (hle:zs.length ≤ k) :
  pz&&&f8 lanes.length=f8 lanes.length:=by
 rw [v3 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map U.tt).toFinset,f4 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Be hsub_l ht0_l ht1_l zs nu (ws.map U.tt).toFinset av htr hav_fs
 have hb_all:=Bw hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2 ≤ u+m:=by
  by_contra hlt
  exact hno (F5 hb_all (by omega) hun)
 have hfc:=Uf hnd hwf hl
 omega
lemma Ua {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List U} {a b:U} :
  ∀ (l1 acc:List U) (accCut:ℕ) (post:List U) (c:e8),
   (c ∈ d1 cell m60 guard d maxNext sz ls pz ws a b (d3 d a) (d3 d b)
      (Nat.lor accCut (b8 d l1)) (d4 pre (l1.reverse++acc) post) post false \/
    c ∈ d1 cell m60 guard d maxNext sz ls pz ws a b (d3 d a) (d3 d b)
      (Nat.lor accCut (b8 d l1)) (d4 pre (l1.reverse++acc) post) post true) ->
   c ∈ f2 cell m60 guard d maxNext sz ls pz ws a (d3 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,f2,List.mem_append,List.reverse_nil,x6,f0,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,f2,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d3 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,m5,f0,Nat.or_assoc] using hc
lemma Ub {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List U} {a b:U} :
  ∀ (l0 acc:List U) (accCut:ℕ) (l1 post:List U) (c:e8),
   (c ∈ d1 cell m60 guard d maxNext sz ls pz ws a b (d3 d a) (d3 d b)
      (Nat.lor (Nat.lor accCut (b8 d l0)) (b8 d l1)) (d4 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ d1 cell m60 guard d maxNext sz ls pz ws a b (d3 d a) (d3 d b)
      (Nat.lor (Nat.lor accCut (b8 d l0)) (b8 d l1)) (d4 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ g7 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,g7,List.mem_append,List.reverse_nil,x6,f0,Nat.or_zero] at hc ⊢
  left;exact Ua l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,g7,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d3 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,m5,f0,Nat.or_assoc] using hc
lemma Vi {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List U} {a:U} :
  ∀ (l0 acc:List U) (accCut:ℕ) (post:List U) (c:e8),
   c ∈ p0 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut (b8 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ m6 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,m6,List.mem_append,List.reverse_nil,x6,f0,Nat.or_zero] at hc ⊢
  left;exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,m6,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut y.s0) post c
  simpa [List.reverse_cons,List.append_assoc,m5,d3,f0,Nat.or_assoc] using hc
lemma Ce {l1 l2:List U} (hp:l1.Perm l2) (l:ℕ):e5 l1 l=e5 l2 l :=
 (hp.map _).sum_eq
lemma Tm {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List U} {a b nw:U} (isOr:Bool)
  (hwf_a:c7 M pairs lanes a) (hwf_b:c7 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ c8 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:k0 avM_fn lanes (k+1) nu pz ws)
  (hge32:∀ l < lanes.length,32 ≤ b9 pz l)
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
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b9 pz0 l ≤ 62 /\
   b9 pz0 l+b9 nw.c l=b9 pz l+b9 (a.c&&&b.c) l):=by
 have hac_bl:=r9 hwf_a
 have hbc_bl:=r9 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=D5 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact x5 (x5 hwf_a.ha.1 hwf_b.ha.1) (D5 hwf_a.hb.1)
  . exact x5 (D5 hwf_a.ha.1) (x5 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,b9 nw.c l ≤ 1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,v6,F9]
  . exact Vn h1 h2 h3 h4
  . exact Vo h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,b9 (a.c&&&b.c) l ≤ 1:=by
  intro l hl;rw [v6]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (U0 h1 h2).1
 have hadd:=Bj lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=i2 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Tx hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,b9 ((pz+(a.c&&&b.c)) - nw.c) l ≤ 62 /\
   31 ≤ b9 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b9 ((pz+(a.c&&&b.c)) - nw.c) l+b9 nw.c l=b9 pz l+b9 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1
  have h32:=hge32 l hl
  have hcz:=hzc_le1 l hl
  have hle_cz:b9 (a.c&&&b.c) l ≤ b9 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu ≤ 1 /\
    h5 (c8 M_l) (e0 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),f4 M_l av' (w.tt&&&M_l)) /\
    b9 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+e5 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:e5 ws l=b9 a.c l+b9 b.c l+e5 r l:=by
   rw [Ce hperm l];simp only [e5,List.map_cons,List.sum_cons];omega
  have hsum_nwr:e5 (nw::r) l=b9 nw.c l+e5 r l:=by
   simp only [e5,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:b9 a.c l=0/\b9 b.c l=0
  . rcases Bp av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,hun,Bm hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:b9 (a.c&&&b.c) l=0:=by rw [v6,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,hun,Bn hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:b9 (a.c&&&b.c) l=0:=by rw [v6,hboth0.1,hboth0.2];rfl
        omega
  . have hone:b9 a.c l=1\/b9 b.c l=1:=by omega
    have hz_in:f4 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (n2 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [l6,h0];left;simp
         . rw [m4,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [l6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [m4,h1,Nat.or_comm,v7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (n2 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [l6,h0];left;simp
         . rw [m4,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [l6,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [m4,h1,v7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,hun,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Vm hca1 hcb1).2 hone
      rw [v6] at hpz0_eq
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
   have hsc:e5 (nw::b::r) l=b9 b.c l+e5 (nw::r) l:=by
    simp only [e5,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=i2 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:e5 (nw::a::r) l=b9 a.c l+e5 (nw::r) l:=by
    simp only [e5,List.map_cons,List.sum_cons];omega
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
   have hsc:e5 (nw::a::b::r) l=b9 a.c l+b9 b.c l+e5 (nw::r) l:=by
    simp only [e5,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Ts {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List U} {a nw:U}
  (hwf_a:c7 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ e0 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:k0 avM_fn lanes (k+1) 1 pz ws)
  (hge32:∀ l < lanes.length,32 ≤ b9 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  k0 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b9 pz0 l ≤ 62/\b9 pz0 l=b9 pz l - b9 a.c l):=by
 have hac_bl:=r9 hwf_a
 have hsub0:=i2 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 ≤ 1 /\
    h5 (c8 M_l) (e0 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),f4 M_l av' (w.tt&&&M_l)) /\
    b9 (pz - a.c) l+lb_l+e5 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:e5 ws l=b9 a.c l+e5 r l:=by
   rw [Ce hperm l];simp only [e5,List.map_cons,List.sum_cons]
  have hsum_nwr:e5 (nw::r) l=b9 a.c l+e5 r l:=by
   simp only [e5,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:b9 a.c l=0
  . rcases Bq (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Bm hr_av,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Bo hr_av ha' hz',?_,by omega⟩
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
  . have hca1':b9 a.c l=1:=by omega
    have hz_in:f4 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,E8 (hL_sub _ hmem)]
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
 . have hsa:=i2 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:e5 (nw::a::r) l=b9 a.c l+e5 (nw::r) l:=by
    simp only [e5,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Vy {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f6 (c8 p.1) (e0 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List U}
  (hnd:(ws.map U.tt).Nodup) (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (hinv:k0 avM_fn lanes (k+3) nb.toNat pz ws)
  (hpor:h8 (c8 M) (e0 M) target nb.toNat ls zs (ws.map U.tt).toFinset)
  (hle:zs.length ≤ k+3) (hng:ws.map U.tt≠[target]) :
  ∃ (c:e8) (nb':Bool),
   (if !nb||Nat.beq ws.length (k+4) then
     b8 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ g7 M (2^pairs.length - 1) (f8 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ g7 M (2^pairs.length - 1) (f8 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ m6 M (2^pairs.length - 1) (f8 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length ≤ k+2 /\
    (c.ws.map U.tt).Nodup/\(∀ w ∈ c.ws,c7 M pairs lanes w) /\
    k0 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    h8 (c8 M) (e0 M) target nb'.toNat c.ls zs' (c.ws.map U.tt).toFinset:=by
 have htr:=i5 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=K2 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=f8 lanes.length
  have hge32:∀ l < lanes.length,32 ≤ b9 pz l :=
   (v3 lanes.length pz hinv.1).mp (E0 hL_ok hnd hwf hinv htr hle)
  have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at hle;omega
  have hmem_chk:∀ (nu_c:ℕ) (rest:Finset ℕ) (htl_tr:f1 (c8 M) (e0 M) target nu_c zs' (insert z rest))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List U),
    (cws.map U.tt).Nodup->(∀ w ∈ cws,c7 M pairs lanes w) ->
    (cws.map U.tt).toFinset=insert z rest ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ i7 m60 chkT chkS cls cpz cws:=by
   intro nu_c rest htl_tr chkT chkS cls cpz cws hnc hwfc hfc hT hS
   unfold i7;cases chkT
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=S7 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=D8 hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases hpor with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
            ⟨hpos,⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩⟩
  . have htl_tr:=i5 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htr_card:=k9 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have ha_mem:a_tt ∈ ws.map U.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have hb_mem:b_tt ∈ ws.map U.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
    obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
    have hwab:wa≠wb:=fun he=>hab_tt (congrArg U.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:U} {l0 l1 post:List U},
      nu_out ≤ nb.toNat ->
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map U.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ c8 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      h8 (c8 M) (e0 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List U,(cws.map U.tt).Nodup->(∀ w ∈ cws,c7 M pairs lanes w) ->
       (cws.map U.tt).toFinset=insert z rest->b8 d cws=m60) ->
      ∃ c ∈ g7 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length ≤ k+2 /\
        (c.ws.map U.tt).Nodup/\(∀ w ∈ c.ws,c7 M pairs lanes w) /\
        k0 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        h8 (c8 M) (e0 M) target nu_out c.ls zs' (c.ws.map U.tt).toFinset:=by
     intro d nu_out a b l0 l1 post hnu_le hws hset hz' hpor_ab htl_por_out hcut_c
     have htl_tr_out:=i5 htl_por_out
     let r:=l0++l1++post
     have hperm:ws.Perm (a::b::r):=by
      rw [hws]
      have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle
      have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have hnd_abr:((a::b::r).map U.tt).Nodup:=(hperm.map U.tt).nodup_iff.mp hnd
     have ha_nr:a.tt ∉ r.map U.tt:=fun hm=>(List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
     have hb_nr:b.tt ∉ r.map U.tt:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
     have hr_nd:(r.map U.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
     have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp hnd_abr).1 (by simp [he])
     have hr_len:ws.length=r.length+2:=by simpa using hperm.length_eq
     have hwf_a:c7 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:c7 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,c7 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:g8 M z ws=true :=
      Cd hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:f9 ls a.tt b.tt z=true:=Wz ls a.tt b.tt z hpor_ab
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
     let nw:U:=⟨z,zlo,zhi,zs0,zs1,za,zb,zc⟩
     have hwf_nw:c7 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact Xb hwf_a hwf_b
      . subst hz_eq;exact Xi hwf_a hwf_b
     have henne:∀ v,v ∈ r.map U.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v
      have hbase:(ws.map U.tt).toFinset=insert a.tt (insert b.tt (r.map U.tt).toFinset):=by
       ext x;simp [(hperm.map U.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map U.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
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
     have hli:=Tm (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm (Uq hinv hnu_le) hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map U.tt).Nodup/\(∀ w ∈ cws,c7 M pairs lanes w) /\
       (cws.map U.tt).toFinset=insert z rest/\cws.length ≤ k+3:=by
      have hz_nr:z ∉ r.map U.tt:=fun hm=>hzr (henne z |>.mp hm).1
      have hz_na:z≠a.tt:=fun he=>hout (hset ▸ by simp [he])
      have hz_nb:z≠b.tt:=fun he=>hout (hset ▸ by simp [he])
      cases hka:keepA <;> cases hkb:keepB
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::r).map U.tt).Nodup:=List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
        have hfs_c:((nw::r).map U.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have hlen_c:(nw::r).length ≤ k+3:=by
         rw [← List.length_map U.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::r,pz0,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::b::r).map U.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_nb,hz_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩
        have hfs_c:((nw::b::r).map U.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have hlen_c:(nw::b::r).length ≤ k+3:=by
         rw [← List.length_map U.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::r).map U.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
        have hfs_c:((nw::a::r).map U.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have hlen_c:(nw::a::r).length ≤ k+3:=by
         rw [← List.length_map U.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::b::r).map U.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nb,hz_nr],List.nodup_cons.mpr ⟨by simp [hab',ha_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩⟩
        have hfs_c:((nw::a::b::r).map U.tt).toFinset=insert z rest:=by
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
         rw [← List.length_map U.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
     obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:=h_cws_def
     have hstep_inv':k0 avM_fn lanes (k+2) nu_out cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=E0 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr_out) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [v3 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(v3 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hsub_le:b9 cpz l ≤ b9 pz0 l:=by
       rw [hcpz_eq]
       have hac_bl:=r9 hwf_a;have hbc_bl:=r9 hwf_b
       have h31:∀ j < lanes.length,31 ≤ b9 pz0 j:=by
        intro j hj
        have hq:b9 pz0 j+b9 nw.c j=b9 pz j+b9 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=hge32 j hj
        have:=(r9 hwf_nw).2 j hj |>.1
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
     have hcut:b8 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (b8 d l0)) (b8 d l1)) (b8 d post)=b8 d r:=by
      simp [r,L5,Nat.or_assoc]
     have hbin:⟨z,cpz,cws⟩ ∈ d1 M m60 gd d (k+3) ws.length ls pz ws a b (d3 d a) (d3 d b)
       (Nat.lor (Nat.lor 0 (b8 d l0)) (b8 d l1)) r post isOr:=by
      unfold d1
      have hpor':f9 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [f3,f0,← hz_eq] using hpor_b
      have hfr':g8 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [f3,f0,← hz_eq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
      have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b8 d l0)) (b8 d l1)) (b8 d post)) (if d then zs1 else zs0) =
        d3 d nw|||b8 d r:=by
       rw [hbase_cut,f0,Nat.or_comm];cases d <;> rfl
      have hnw_eq:(⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
        if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
        if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
        Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
        Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
        if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
        if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
        Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩:U)=nw:=by
       cases isOr <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,za,zb,zc,f3,f0,n6]
      have hz_if:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       cases isOr <;> simp [hz_eq]
      have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))=pz0:=by
       cases isOr <;> rfl
      simp only [hpz0_if,hcond_pz0,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b8 d l0)) (b8 d l1)) (b8 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        d3 d nw|||b8 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,f3,f0,n6] using hbase_eq
      rw [hnw_eq,hz_if,hbase_if]
      simp only [List.mem_append]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
      . subst hcws_eq;subst hcpz_eq
        left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (d3 d nw|||b8 d r) m60=true:=by simpa [Nat.beq_eq,m5] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d3 d nw|||b8 d r) (d3 d b)) m60=true:=by
         rw [Nat.beq_eq,f0,← hcut,m5,m5]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d3 d nw).testBit i <;> cases (b8 d r).testBit i <;> cases (d3 d b).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d3 d nw|||b8 d r) (d3 d a)) m60=true:=by
         rw [Nat.beq_eq,f0,← hcut,m5,m5]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d3 d nw).testBit i <;> cases (b8 d r).testBit i <;> cases (d3 d a).testBit i <;> rfl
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
       apply Ub l0 [] 0 l1 post ⟨z,cpz,cws⟩
       have hrEq:d4 (l0.reverse++[]) l1.reverse post=r:=by simp [d4,r]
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
         | false=>exact S9 hp hwf htr
         | true=>simp at hnb0
       . exact D8 hp hnd hwf htr hle (Nat.beq_eq.mp htight)
      have htl_por0:h8 (c8 M) (e0 M) target 0 z zs' (insert z rest):=by
       rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
       . cases nb with
         | false=>simpa using htl_por
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
         have hwr:ws.length ≤ rest.card+2:=by
          rw [← List.length_map U.tt,← List.toFinset_card_of_nodup hnd,hs]
          have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
          have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have hclen:(insert z rest).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem hzr];omega
         exact Tu htl_por hclen
      have hcut_child:∀ (cws:List U),(cws.map U.tt).Nodup->(∀ w ∈ cws,c7 M pairs lanes w) ->
        (cws.map U.tt).toFinset=insert z rest->b8 false cws=m60:=fun cws _ hwfc hfc =>
       S9 hp hwfc (hfc ▸ i5 htl_por0)
      obtain ⟨l0,l1,post,hws | hws⟩:=Cp hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws hs hz hpor_pair htl_por0 hcut_child
        exact ⟨c,false,by simp [hmono,hcut_ws,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws (by rw [hs,Finset.pair_comm]) (Cn M wa.tt wb.tt ▸ hz) (by tauto) htl_por0 hcut_child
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
      obtain ⟨l0,l1,post,hws | hws⟩:=Cp hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws hs hz hpor_pair htl_por (fun _ _ hwfc hfc=>A8 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws (by rw [hs,Finset.pair_comm]) (Cn M wa.tt wb.tt ▸ hz) (by tauto) htl_por (fun _ _ hwfc hfc=>A8 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at hpos
    | true =>
     have htl_por0:h8 (c8 M) (e0 M) target 0 z zs' (insert z rest):=by simpa using htl_por
     have htl_tr0:=i5 htl_por0
     have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
     have htr_card:=k9 htl_tr0
     rw [Finset.card_insert_of_notMem hzr] at htr_card
     have ha_mem:a_tt ∈ ws.map U.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
     have hz_props:=Finset.mem_filter.mp hz
     have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
     have hws_le:ws.length ≤ k+3:=by
      rw [← List.length_map U.tt,← List.toFinset_card_of_nodup hnd,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have hfr:g8 M z ws=true :=
      Cd hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_u:m0 ls a.tt z=true:=Wo ls a.tt z (by
      rcases hpor_c with h0 | hm | hlt
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr hlt))
     obtain ⟨l0,post,hws⟩:=List.append_of_mem ha_in
     let r:=l0++post
     have hperm:ws.Perm (a::r):=by rw [hws];exact List.perm_middle
     have hnd_ar:((a::r).map U.tt).Nodup:=(hperm.map U.tt).nodup_iff.mp hnd
     have ha_nr:a.tt ∉ r.map U.tt:=(List.nodup_cons.mp hnd_ar).1
     have hr_nd:(r.map U.tt).Nodup:=(List.nodup_cons.mp hnd_ar).2
     have hr_len:ws.length=r.length+1:=by simpa using hperm.length_eq
     have hwf_a:c7 M pairs lanes a:=hwf a ha_in
     have hwf_r:∀ w ∈ r,c7 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     let nw:U:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
     have hwf_nw:c7 M pairs lanes nw:=by
      subst hzeq
      exact Xc (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
     have henne:∀ v,v ∈ r.map U.tt<->v ∈ rest/\v≠a.tt:=by
      intro v
      have hbase:(ws.map U.tt).toFinset=insert a.tt (r.map U.tt).toFinset:=by
       ext x;simp [(hperm.map U.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map U.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← hbase,← hs]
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
     have hli:=Ts (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have hz_nr:z ∉ r.map U.tt:=fun hm=>hzr (henne z |>.mp hm).1
     have hz_na:z≠a.tt:=fun he=>hout (hs ▸ by simp [he])
     let cws:=if keepA then nw::a::r else nw::r
     let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
     have hnd_c:(cws.map U.tt).Nodup:=by
      cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . exact List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
     have hwfc:∀ w ∈ cws,c7 M pairs lanes w:=by
      cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw
     have hfc:(cws.map U.tt).toFinset=insert z rest:=by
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
      rw [← List.length_map U.tt,← List.toFinset_card_of_nodup hnd_c,hfc,Finset.card_insert_of_notMem hzr];omega
     have hcpz_gd:cpz&&&gd=gd:=E0 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr0) hle'
     have hpz0_gd:(pz - a.c)&&&gd=gd:=by
      rw [v3 lanes.length (pz - a.c) hpz0_lt]
      intro l hl
      have h32c:=(v3 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
      cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=r9 hwf_a
        have hsa:=i2 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have hcut0:b8 false cws=m60:=S9 hp hwfc (hfc ▸ htl_tr0)
     have hbase_cut:Nat.lor (Nat.lor 0 (b8 false l0)) (b8 false post)=b8 false r:=by
      simp [r,L5]
     have hun:⟨z,cpz,cws⟩ ∈ p0 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (b8 false l0)) r post:=by
      unfold p0
      have hpor':m0 ls a.tt (Nat.xor M a.tt)=true:=by simpa [n6,← hzeq] using hpor_u
      have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hfr':g8 M (Nat.xor M a.tt) ws=true:=by simpa [n6,← hzeq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
      have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,
        a.b,a.a,a.c⟩:U)=nw:=by
       simp [nw,hzeq,f3,n6]
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (b8 false l0)) (b8 false post)) (Nat.land a.hi a.s1) =
        d3 false nw|||b8 false r:=by
       rw [hbase_cut,f0,Nat.or_comm];rfl
      rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
      cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
      . left
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
        have hcut_b:Nat.beq (d3 false nw|||b8 false r) m60=true:=by simpa [Nat.beq_eq,m5] using hcut0
        simp [hle_b,hcut_b]
      . right
        have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d3 false nw|||b8 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,f0,← hcut0,m5,m5]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         change ((d3 false nw).testBit i||(b8 false r).testBit i||(d3 false a).testBit i) =
             ((d3 false nw).testBit i||((d3 false a).testBit i||(b8 false r).testBit i))
         cases (d3 false nw).testBit i <;> cases (b8 false r).testBit i <;> cases (d3 false a).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have hmem_un:⟨z,cpz,cws⟩ ∈ m6 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ m6 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply Vi l0 [] 0 post ⟨z,cpz,cws⟩
       simpa [r] using hun
      rwa [← hws] at htmp
     have hne_cap:Nat.beq ws.length (k+4)=false:=by
      cases hb:Nat.beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [hne_cap,hmem_un,m60,gd],zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por0⟩
theorem Bv {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f6 (c8 p.1) (e0 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List U),
   (ws.map U.tt).Nodup->(∀ w ∈ ws,c7 M pairs lanes w) ->
   k0 avM_fn lanes k nb.toNat pz ws ->
   h8 (c8 M) (e0 M) target nb.toNat ls zs (ws.map U.tt).toFinset ->
   zs.length ≤ k ->
   f7 M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=K2 hnd hpor
  cases nb <;> simp [f7,o9,Cl,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . unfold f7 o9;simp only [Bool.false_eq_true,↓reduceIte];exact T0 hnd (i5 hpor) hle
   . unfold f7 o9;simp only [↓reduceIte];exact T0 hnd (i5 hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . unfold f7 o9;simp only [Bool.false_eq_true,↓reduceIte];exact Bs hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (i5 hpor) hle
    . unfold f7 o9;simp only [↓reduceIte];exact Bs hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (i5 hpor) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    apply Vl M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) k nb ⟨ls,pz,ws⟩
    rw [Bool.or_eq_true]
    by_cases hg:ws.map U.tt=[target]
    . left;simp [Cl,hg]
    . right
      obtain ⟨c,nb',hmem,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Vy hp hL_ok hnd hwf hinv hpor hle hg
      unfold p6
      simp only [Xe]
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
def t4 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*t4 tt rest
def t5 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*t5 tt rest
lemma Ui (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  G2 (t4 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [t4],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold t4
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [l5];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*t4 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,f3] using he
    | succ l =>
     rw [l4]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*t4 tt rest)/64 =
       t4 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Uj (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  G2 (t5 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [t5],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold t5
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [l5];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*t5 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,f3] using he
    | succ l =>
     rw [l4]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*t5 tt rest)/64 =
       t5 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma G1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List U} (hwf:∀ w ∈ ws,c7 M pairs lanes w) (hlen:ws.length ≤ 63) :
  d5 ws < 64^lanes.length /\
  ∀ l < lanes.length,b9 (d5 ws) l=e5 ws l/\e5 ws l ≤ ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [d5,e5,L9],by simp [e5]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c7 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=r9 hwf_w
  have hadd:=Bj lanes.length w.c (d5 rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change b9 (w.c+d5 rest) l=b9 w.c l+e5 rest l /\
   b9 w.c l+e5 rest l ≤ rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def e9:ℕ:=36
def a9:ℕ:=68719476735
def e7:ℕ:=62774537474
lemma Wn:a9=2^e9 - 1:=by decide +kernel
lemma v9 (r:ℕ):a9.testBit r=decide (r < e9):=by
 rw [Wn,Nat.testBit_two_pow_sub_one]
def Cq:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Xu (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def t8:List (List Bool):=Cq.map Xu
def X:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def C8 (M:ℕ):Finset ℕ:=(X.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def a6 (M k:ℕ):Prop:=¬ f6 (c8 M) (e0 M) (e7&&&M) k 1 (C8 M)
def B4 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:U):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (m8 pairs w.tt)&&Nat.beq w.hi (m7 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (t4 w.tt lanes)&&Nat.beq w.b (t5 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def C9 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):U :=
 let lo:=m8 pairs w
 let hi:=m7 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=t4 w lanes
 let b:=t5 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def n3:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then n3 xs acc else n3 xs (x::acc)
lemma L8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:U}
  (h:B4 M pairs lanes w=true):c7 M pairs lanes w:=by
 unfold B4 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,f3,f0,n6] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Ui w.tt lanes
 . rw [hb];exact Uj w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def e2 (U:List (List Bool)) (i:ℕ):ℕ:=v0 (U.map fun w=>w.getD i false)
theorem Vp (U:List (List Bool)) (i r:ℕ) :
  (U.map fun w=>w.getD i false).getD r false=(U.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases U[r]? <;> simp
theorem o8 (U:List (List Bool)) (i r:ℕ) :
  (e2 U i).testBit r=(U.getD r []).getD i false:=by
 rw [e2,T6,Vp]
theorem U6 {U:List (List Bool)} {r:ℕ} (h:r < U.length):U.getD r [] ∈ U:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem U5 {U:List (List Bool)} {r:ℕ} (h:U.length ≤ r):U.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Vr {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Vq {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Ci (U:List (List Bool)) (g:Gate) (r:ℕ) :
  (U.map (fun w=>step w g)).getD r []=if r < U.length then step (U.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < U.length
 . simp [h]
 . simp [h]
theorem V0 {U:List (List Bool)} {L:ℕ} (hl:∀ w ∈ U,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):e2 (U.map (fun w=>step w g)) i=e2 U i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [o8,o8,Ci]
 by_cases h:r < U.length
 . simp only [h,↓reduceIte];rw [Vr (by rw [hl _ (U6 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [U5 (Nat.le_of_not_lt h)]
theorem Wa {U:List (List Bool)} {L:ℕ} (hl:∀ w ∈ U,w.length=L) {i:ℕ}
  (hi:L ≤ i):e2 U i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [o8,Nat.zero_testBit]
 by_cases h:r < U.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (U6 h)];exact hi)
 . rw [U5 (Nat.le_of_not_lt h)];rfl
theorem Wr {U:List (List Bool)} (hN:U.length=e9) (i r:ℕ) (hr:e9 ≤ r) :
  (e2 U i).testBit r=false:=by
 rw [o8,U5 (by omega)];rfl
lemma Co {x:ℕ} (hx:∀ r,e9 ≤ r->x.testBit r=false):x&&&a9=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,v9]
 by_cases h:r < e9 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Cr {x:ℕ} (hx:∀ r,e9 ≤ r->x.testBit r=false):x|||a9=a9:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,v9]
 by_cases h:r < e9 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def V1 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2
theorem t6 {U:List (List Bool)} {L:ℕ} (hl:∀ w ∈ U,w.length=L)
  (hN:U.length=e9) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < e9->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(U.getD r []).getD i false)) /\
   (e9 ≤ r->z.testBit r=false)) :
  e2 (U.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [o8,Ci]
 by_cases h:r < U.length
 . simp only [h,↓reduceIte]
   have:=Vq (w:=U.getD r []) (g:=g)
   rw [hl _ (U6 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Cu:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def p4 (gs:List Gate):ℕ :=
 (gs.filter fun g=>Cu g.op).length
lemma Ti (C:Circuit):p4 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold p4 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 cases g.op <;> rfl
theorem Wc {U:List (List Bool)} {L:ℕ} (hl:∀ w ∈ U,w.length=L)
  (hN:U.length=e9) (av:Finset ℕ) (hinv:∀ i,f4 a9 av (e2 U i))
  (g:Gate) (hg:V1 g) :
  ∃ z,(f4 a9 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ c8 a9 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ e0 a9 a)) /\
   e2 (U.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Wr hN
 have hmk:∀ r,e9 ≤ r->a9.testBit r=false:=fun r hr=>by rw [v9];simp;omega
 have hmk':∀ r,r < e9->a9.testBit r=true:=fun r hr=>by rw [v9];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨a9,Or.inl (Or.inr (Or.inl rfl)),t6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),t6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨a9,Or.inl (Or.inr (Or.inl rfl)),t6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨e2 U i,Or.inl (hinv i),t6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [o8,GateOp.eval],hi i r⟩
  . refine ⟨e2 U i,Or.inl (hinv i),t6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [o8,GateOp.eval],hi i r⟩
  . refine ⟨a9^^^e2 U i,?_,t6 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:a9^^^e2 U i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:a9^^^e2 U i=a9
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,e2 U i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,o8,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨e2 U i&&&e2 U j,?_,t6 hl hN _ _ ?_⟩
    . by_cases hz0:e2 U i&&&e2 U j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:e2 U i&&&e2 U j=a9
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,Co (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,Co (hi i)];exact hinv i
            . by_cases he:e2 U i=e2 U j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [o8,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨e2 U i|||e2 U j,?_,t6 hl hN _ _ ?_⟩
    . by_cases hz0:e2 U i|||e2 U j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:e2 U i|||e2 U j=a9
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,Cr (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,Cr (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:e2 U i=e2 U j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [o8,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨a9^^^e2 U i,?_,t6 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:a9^^^e2 U i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:a9^^^e2 U i=a9
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,e2 U i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,o8,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def G3 (gs:List Gate) (U:List (List Bool)):List (List Bool) :=
 gs.foldl (fun U g=>U.map (fun w=>step w g)) U
theorem Wg (gs:List Gate) :
  ∀ U,G3 gs U=U.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro U;simp [G3]
 | cons g gs ih=>intro U;show G3 gs (U.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Wh (tgt:ℕ) (gs:List Gate) (hg:∀ g ∈ gs,V1 g)
  (ht0:tgt≠0) (ht1:tgt≠a9) :
  ∀ (L:ℕ) (U:List (List Bool)) (av:Finset ℕ),(∀ w ∈ U,w.length=L)->U.length=e9 ->
   (∀ i,f4 a9 av (e2 U i))->∀ o,e2 (G3 gs U) o=tgt ->
   f6 (c8 a9) (e0 a9) tgt gs.length (p4 gs) av:=by
 induction gs with
 | nil =>
  intro L U av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro L U av hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Wc hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ U.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 hw0]
  have hN':(U.map (fun w=>step w g)).length=e9:=by simp [hN]
  have hnc_le:p4 gs ≤ p4 (g::gs):=by
   unfold p4;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hnot,a,ha,hz⟩
  . have hinv':∀ i,f4 a9 av (e2 (U.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [V0 hl g hi];exact hinv i
    exact Or.inl (x4 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) hnc_le)
  . have hinv':∀ i,f4 a9 (insert z av) (e2 (U.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [V0 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     x4 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) hnc_le⟩)
  . have hinv':∀ i,f4 a9 (insert z av) (e2 (U.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [V0 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:p4 (g::gs)=p4 gs+1:=by
     unfold p4;rw [List.filter_cons,if_pos (by simp [Cu,hnot])];simp
    have hsub:p4 (g::gs) - 1=p4 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     hsub.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Xj:t8.length=e9:=by decide +kernel
lemma Ct:∀ w ∈ t8,w.length=12:=by decide +kernel
lemma Bz:e7≠0/\e7≠a9/\e7&&&a9=e7:=by decide +kernel
lemma Wu:(List.range 12).all (fun i =>
 let x:=e2 t8 i
 Nat.beq x 0||Nat.beq x a9||(X.map (fun u=>Nat.land u a9)).contains x)=true:=by decide +kernel
def v8 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Uu (i j w k:Nat) :
  (v8 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [v8]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [v8,if_pos h] using h
   . simp only [v8,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [v8,if_pos h] using h.symm
   . simp only [v8,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold v8
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def g4:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>v8 i j (g4 xs w)
def T4:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (T4 xs)
theorem D6 (xs:List (Nat×Nat)) (w k:Nat) :
  (g4 xs w).testBit k=w.testBit (T4 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Uu i j _ k).trans (ih _)
theorem Us (xs:List (Nat×Nat)):Function.Injective (g4 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(T4 xs).surjective k
 simpa only [D6] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Ur (xs:List (Nat×Nat)) (a b:Nat) :
  g4 xs (a&&&b)=g4 xs a&&&g4 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [D6,Nat.testBit_land]
theorem Uz (xs:List (Nat×Nat)) (a b:Nat) :
  g4 xs (a|||b)=g4 xs a|||g4 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [D6,Nat.testBit_lor]
theorem Ut (xs:List (Nat×Nat)) (a b:Nat) :
  g4 xs (a^^^b)=g4 xs a^^^g4 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [D6,Nat.testBit_xor]
theorem Uk (xs:List (Nat×Nat)):g4 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [D6]
theorem Bh (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  f6 (c8 m) (e0 m) g k nu s ->
  f6 (c8 (g4 xs m)) (e0 (g4 xs m))
   (g4 xs g) k nu (s.image (g4 xs)):=by
 let f:=g4 xs
 have fi:Function.Injective f:=Us xs
 have z0:f 0=0:=Uk xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Ur xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Uz xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hpos,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Ut xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def g2 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ f6 (c8 M) (e0 M) (e7&&&M) k 1 (g2 M A)
def w1:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::w1 xs (am/2) else w1 xs (am/2)
def B (am:ℕ):List ℕ:=w1 X am
theorem Um {M k:ℕ} (h:a6 M k):V M X k:=h
theorem Bt {M k:ℕ} (h:V M X k):a6 M k:=h
theorem Wk {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):g2 M A ⊆ g2 M A':=by
 intro x hx
 simp only [g2,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem Bi {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (A9 hb (Wk h))
theorem Ud {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':V M A' k):V M A k :=
 Bi (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem L4 (L:List ℕ):∀ (am a:ℕ),a ∈ w1 L am->a ∈ L:=by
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
theorem Tj (am:ℕ) {M k:ℕ} (h:a6 M k):V M (B am) k :=
 Bi (fun a ha=>L4 X am a ha) h
def Z (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K->S ⊆ g2 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ h8 (c8 M) (e0 M) (e7&&&M) 1 0 zs S
theorem S4 {M K:ℕ} {A:List ℕ} (h:Z M A K []) :
  V M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Uy hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem Vk (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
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
   simp only [g2,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def G6 (M:ℕ) (req:List ℕ) (l:List U):Bool :=
 req.all (fun r=>(l.map U.tt).contains (Nat.land r M))
def h6 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List U :=
 let pairs:=n4 M target (List.range e9)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (n3 raw []).map (C9 pairs lanes)
def t1 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List U)
  (A:List ℕ):Bool :=
 let pairs:=n4 M target (List.range e9)
 Nat.beq (Nat.land M a9) M &&
 Nat.beq target (Nat.land e7 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f8 lanes.length) &&
 Nat.beq binit (g3 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e7 p.1) 0&&!Nat.beq (Nat.land e7 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K)) &&
 decide (inpw.map U.tt).Nodup &&
 inpw.all (B4 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map U.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def a2 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=n4 M target (List.range e9)
 Nat.beq (Nat.land M a9) M &&
 Nat.beq target (Nat.land e7 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f8 lanes.length) &&
 Nat.beq binit (g3 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e7 p.1) 0&&!Nat.beq (Nat.land e7 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K))
theorem Vf (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List U)
  (A:List ℕ) :
  t1 M target ngoal m60 guard binit K lanes inpw A =
   (a2 M target ngoal m60 guard binit K lanes &&
   decide (inpw.map U.tt).Nodup &&
   inpw.all (B4 M (n4 M target (List.range e9)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map U.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem Cg:∀ (xs acc:List ℕ) (y:ℕ),y ∈ n3 xs acc<->y ∈ xs\/y ∈ acc:=by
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
theorem Vg:∀ (xs acc:List ℕ),acc.Nodup->(n3 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [n3];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [n3,if_pos hc];exact ih acc h
  . rw [n3,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Xt (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(C9 pairs lanes w).tt=w:=rfl
theorem Wd (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (C9 pairs lanes)).map U.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Xt]
theorem Cm (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (h6 M target lanes A).map U.tt =
   n3 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Wd _ _ _
theorem Wb {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  B4 M pairs lanes (C9 pairs lanes y)=true:=by
 unfold B4 C9
 simp only [hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem Cj {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:U}
  (hw:w ∈ h6 M target lanes A) :
  ∃ x ∈ A,w=C9 (n4 M target (List.range e9)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [h6,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(Cg _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem T3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a2 M target ngoal m60 guard binit K lanes=true) :
  t1 M target ngoal m60 guard binit K lanes (h6 M target lanes A) A=true:=by
 rw [Vf,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Cm];exact Vg _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=Cj hw
   exact Wb (by rw [f3,f3,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((h6 M target lanes A).map U.tt).contains (Nat.land x M))=true
   rw [Cm]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (Cg _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=Cj hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Wl ha hl
theorem Tp {M k1 k2:ℕ} {A:List ℕ} (hle:k1 ≤ k2)
  (h:V M A k2):V M A k1 :=
 fun hb=>h (F5 hb hle (le_refl 1))
theorem Ul {M K:ℕ} {A req req':List ℕ}
  (hsub:req'.all (fun r=>req.contains r)=true) (h:Z M A K req'):Z M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp hsub r hr))) hpor
theorem Tc {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:V M A K) :
  Z M A K req:=by
 intro zs S hle hS _ hpor
 exact h (A9 (F5 (Bf (i5 hpor)) hle (le_refl 1)) hS)
theorem Cf {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List U}
  {A req:List ℕ}
  (hchk:t1 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>G6 M req l&&q4 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length ≤ K->¬ h8 (c8 M) (e0 M) target 1 0 zs (l.map U.tt).toFinset) :
  Z M A K req:=by
 unfold t1 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f3,n6,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=n4 M target (List.range e9)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=T5 M target (List.range e9)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f6 (c8 p.1) (e0 p.1) (target&&&p.1) (p.2 - 1) 1 (g2 p.1 A):=by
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
 have hl_nd:(l.map U.tt).Nodup:=by
  have hsubl:(l.map U.tt).Sublist (inpw.map U.tt):=List.Sublist.map U.tt List.filter_sublist
  exact hnd_inpw.sublist hsubl
 have hwf_l:∀ w ∈ l,c7 M pairs lanes w:=fun w hw =>
  L8 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map U.tt).toFinset=S:=by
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
 have hpor':h8 (c8 M) (e0 M) target 1 0 zs (l.map U.tt).toFinset:=hl_fs ▸ hpor
 have htr':=i5 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=k9 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=K3 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=G1 hwf_l (by omega)
 have hsub_bi:=i2 lanes.length (g3 K lanes) (d5 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:k0 (fun M'=>g2 M' A) lanes K 1 (binit - d5 l) l:=by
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
 have hgd_l:(binit - d5 l)&&&guard=guard:=by
  rw [hguard]
  exact E0 (avM_fn:=fun M'=>g2 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=A8 hpairs hwf_l htr'
    rw [hl,x6] at h1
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
         rw [Nat.testBit_land,v9] at this;simp [hb'] at this;exact this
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
         rw [Nat.testBit_land,v9] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,T1,G0,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:q4 m60 guard binit K l=true:=by
  unfold q4
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,f3]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact A8 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact D8 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact S7 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:G6 M req l=true:=by
  simp only [G6,List.all_eq_true,f3,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>G6 M req l&&q4 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
theorem Tw {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List U}
  {A:List ℕ}
  (hchk:t1 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hSingle:q4 m60 guard binit K inpw=true ->
   !f7 M target ngoal m60 guard K true 0 (Nat.sub binit (d5 inpw)) inpw=true) :
  Z M A K A:=by
 unfold t1 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f3,n6,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=n4 M target (List.range e9)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=T5 M target (List.range e9)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f6 (c8 p.1) (e0 p.1) (target&&&p.1) (p.2 - 1) 1 (g2 p.1 A):=by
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
 have hwf_l:∀ w ∈ inpw,c7 M pairs lanes w:=fun w hw=>L8 (hwf_inpw w hw)
 have hl_fs:(inpw.map U.tt).toFinset=S:=by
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
 have hpor':h8 (c8 M) (e0 M) target 1 0 zs (inpw.map U.tt).toFinset:=hl_fs ▸ hpor
 have htr':=i5 hpor'
 have hcard_l:inpw.length ≤ K+1:=by
  have:=k9 htr'
  rw [List.toFinset_card_of_nodup hnd_inpw,List.length_map] at this;omega
 have hbi:=K3 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=G1 hwf_l (by omega)
 have hsub_bi:=i2 lanes.length (g3 K lanes) (d5 inpw) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:k0 (fun M'=>g2 M' A) lanes K 1 (binit - d5 inpw) inpw:=by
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
 have hgd_l:(binit - d5 inpw)&&&guard=guard:=by
  rw [hguard]
  exact E0 (avM_fn:=fun M'=>g2 M' A) hL_props hnd_inpw hwf_l hinv_l htr' hzs_le
 have hne:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=A8 hpairs hwf_l htr'
    rw [hl,x6] at h1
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
         rw [Nat.testBit_land,v9] at this;simp [hb'] at this;exact this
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
         rw [Nat.testBit_land,v9] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,T1,G0,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:q4 m60 guard binit K inpw=true:=by
  unfold q4
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,f3]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq inpw.length (K+1)
    . simp only [Bool.not_false];exact A8 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact D8 hpairs hnd_inpw hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact S7 hpairs hnd_inpw hwf_l htr' hzs_le h
    . rfl
 have h1:=Bv (avM_fn:=fun M'=>g2 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - d5 inpw) zs inpw hnd_inpw hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=hSingle hok
 change !f7 M target ngoal m60 guard K true 0 (binit - d5 inpw) inpw=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem K0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a2 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hRoot:([⟨0,Nat.sub binit (d5 (h6 M target lanes A)),h6 M target lanes A⟩]:List e8).all
   (fun s=>!f7 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K A :=
 Tw (T3 hchk) hL (fun _=>by simpa using hRoot)
theorem Ty {K m:ℕ}
  (hprop:X.all (fun x=>(Nat.land x a9==x)&&(x != 0)&&(x != a9))=true)
  (h:Z a9 (B m) K (B m)) (zs:List ℕ) (hk:zs.length ≤ K) :
  ¬ h8 (c8 a9) (e0 a9) e7 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a9=x/\x≠0/\x≠a9:=by
  have hp:=List.all_eq_true.mp hprop x (L4 X m x hx)
  simpa [Bool.and_eq_true,f3,and_assoc] using hp
 have ht:e7&&&a9=e7:=Bz.2.2
 rw [← ht]
 apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
theorem a3 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':V M A' k):V M A k:=Ud h h'
theorem Y (am:ℕ) {M k:ℕ} (h:a6 M k):V M (B am) k:=Tj am h
theorem q3B {M k1 k2:ℕ} {A:List ℕ} (hle:k1 ≤ k2) (h:V M A k2):V M A k1:=Tp hle h
theorem a1 {M k:ℕ} (h:a6 M k):V M X k:=h
theorem a7 {M k:ℕ} (h:V M X k):a6 M k:=h
theorem b6 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=Vk w hA h1 h2
theorem b5 {M K:ℕ} {A req req':List ℕ} (hsub:req'.all (fun r=>req.contains r)=true) (h:Z M A K req'):Z M A K req:=Ul hsub h
theorem w4 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:V M A K):Z M A K req:=Tc req h
theorem f5 {M K:ℕ} {A:List ℕ} (h:Z M A K []):V M A K:=S4 h
theorem h9 {a b:Bool} (h:(a&&b)=true):a=true:=(Bool.and_eq_true a b ▸ h).1
theorem i1 {a b:Bool} (h:(a&&b)=true):b=true:=(Bool.and_eq_true a b ▸ h).2
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=h9 (h9 (h9 h))
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=i1 (h9 (h9 h))
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=i1 (h9 h)
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=i1 h
def M6 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>Nat.land a M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
lemma Bc {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ M6 M A<->x ∈ g2 M A:=by
 simp only [M6,g2,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,f3]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def N (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::N (n/4096)
def J (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (g4 xs M) M' &&
 Nat.beq (g4 xs (Nat.land e7 M)) (Nat.land e7 M') &&
 (M6 M A).all (fun x=>(M6 M' A').contains (g4 xs x))
theorem O {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (hchk:J xs M M' A A'=true)
  (h:V M' A' k):V M A k:=by
 unfold J at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,f3,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12⟩:=hchk
 intro hb
 have hb':=Bh xs M (e7&&&M) k 1 (g2 M A) hb
 rw [hM,hT] at hb'
 apply h
 apply A9 hb'
 intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
 exact Bc.mp (h12 x (Bc.mpr hx))
lemma T2:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(w1 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,hnd=>by
  rw [List.nodup_cons] at hnd
  unfold w1
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun hmem=>hnd.1 (L4 xs (m/2) x hmem),T2 xs (m/2) hnd.2⟩
  . exact T2 xs (m/2) hnd.2
def d8 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 Nat.beq (Nat.land M_sub a9) M_sub &&
 !Nat.beq (Nat.land e7 M_sub) 0 &&
 !Nat.beq (Nat.land e7 M_sub) M_sub &&
 Nat.ble K ((A.filter (fun u=>d7 M_sub u)).length+K_sub)
theorem e3 {M_sub K_sub K m:ℕ}
  (hprop:X.all (fun x=>(Nat.land x a9==x)&&(x != 0)&&(x != a9))=true)
  (hnd:X.Nodup)
  (hKill:d8 M_sub K_sub K (B m)=true)
  (hL:V M_sub (B m) K_sub) :
  Z a9 (B m) K (B m):=by
 unfold d8 at hKill
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f3] at hKill
 obtain ⟨⟨⟨hM_sub,ht0_b⟩,ht1_b⟩,hlen_ge⟩:=hKill
 have ht0:e7&&&M_sub≠0:=fun h=>by simp [h] at ht0_b
 have ht1:e7&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:e7&&&a9=e7:=Bz.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a9=x/\x≠0/\x≠a9:=by
  have hp:=List.all_eq_true.mp hprop x (L4 X m x hx)
  simpa [Bool.and_eq_true,f3,and_assoc] using hp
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
 have hav_fs:∀ t ∈ (B m).toFinset,f4 M_sub (g2 M_sub (B m)) (t&&&M_sub):=by
  intro t ht_in
  have hu:=List.mem_toFinset.mp ht_in
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,hbm⟩:=Be hM_sub ht0 ht1 zs 1 (B m).toFinset (g2 M_sub (B m)) htr hav_fs
 have hnd_m:(B m).Nodup:=T2 X m hnd
 have hflt_eq:((B m).toFinset.filter (fun w=>d7 M_sub w=true)) =
   ((B m).filter (fun w=>d7 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>d7 M_sub w=true)).card =
   ((B m).filter (fun w=>d7 M_sub w)).length:=by
  rw [hflt_eq,List.toFinset_card_of_nodup (hnd_m.filter _)]
 have hmc_le_k:mc ≤ K_sub:=by omega
 exact hL (F5 hbm hmc_le_k (le_refl 1))
def B1 (m60 guard K:ℕ) (req:List ℕ) (M:ℕ) :
  List U->List ℕ->ℕ->ℕ->ℕ->List U->List e8
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List e8) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List e8) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (l9 m60 l) (Nat.beq len K))
       (Nat.beq (b8 false l) m60)
       (Nat.beq len (K+1))))
    (!acc.isEmpty&&Nat.beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List e8) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List e8)
       (Bool.rec (motive:=fun _=>List e8) []
        (B1 m60 guard K req M ws sufsTl len pz cut1 acc)
        (Nat.beq (Nat.lor cut1 suf) m60))
       []
       (req.any (fun r=>Nat.beq (Nat.land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List e8) []
       (A3 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List e8) []
         (A3 (Nat.lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List e8) []
           (B1 m60 guard K req M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (Nat.beq (Nat.lor cut1' suf) m60))
         (Nat.beq (Nat.land pz' guard) guard))
       (Nat.ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def p5 (m60 guard binit K:ℕ) (req:List ℕ) (M:ℕ) (inpw:List U):List e8 :=
 B1 m60 guard K req M inpw (B5 true inpw) 0 binit 0 []
lemma Vz (l1 l2:List U):d5 (l1++l2)=d5 l1+d5 l2:=by
 induction l1 with
 | nil=>simp [d5]
 | cons w ws ih=>change w.c+d5 (ws++l2)=(w.c+d5 ws)+d5 l2;omega
lemma Wi {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:U}
  (hw:c7 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,m3,m2]
 have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma S5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List U} (hwf:∀ w ∈ ws,c7 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r) :
  (b8 d ws).testBit r=false:=by
 rw [t0]
 simp only [List.any_eq_false]
 intro w hw
 have h1:=Wi (hwf w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(hwf w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma Bg {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List U} (hwf:∀ w ∈ ws,c7 M pairs lanes w) (h:b8 false ws=2^pairs.length - 1) :
  b8 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) h
   rw [hm,t0,List.any_eq_true] at hf
   obtain ⟨w,hw,hws0⟩:=hf
   rw [t0,List.any_eq_true]
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true at hws0
   rw [(hwf w hw).hs0,Nat.testBit_land,Bool.and_eq_true] at hws0
   exact hws0.2
 . have hge:pairs.length ≤ r:=by omega
   rw [S5 hwf r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma Ba {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List U} (hsub:l2.Sublist ws)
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
   rw [hm,L5,Nat.testBit_lor,Bool.or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [t0,List.any_eq_true] at h2
     obtain ⟨w,hw,hwr⟩:=h2
     have hws:(b8 true ws).testBit r=true:=by
      rw [t0,List.any_eq_true]
      exact ⟨w,hsub.subset hw,hwr⟩
     rw [hws,Bool.or_true]
 . have hge:pairs.length ≤ r:=by omega
   rw [S5 hwf1 r hge,S5 hwfw r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma Uh {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K)
  {p q:List U} (hwf_p:∀ w ∈ p,c7 M pairs lanes w) (hwf_q:∀ w ∈ q,c7 M pairs lanes w)
  (hlen:(p++q).length ≤ K+1)
  (hg:(g3 K lanes - d5 (p++q))&&&f8 lanes.length=f8 lanes.length) :
  (g3 K lanes - d5 p)&&&f8 lanes.length=f8 lanes.length:=by
 have hbi:=K3 K lanes (by omega)
  (fun r hr=>⟨(hL_bnd r hr).1,by have:=(hL_bnd r hr).2;omega⟩)
 have hwf_pq:∀ w ∈ p++q,c7 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact hwf_p w hp
  . exact hwf_q w hq
 have hsc_pq:=G1 hwf_pq (by omega)
 have hsc_p:=G1 hwf_p (by simp at hlen;omega)
 have hsub_pq:=i2 lanes.length (g3 K lanes) (d5 (p++q)) hbi.1 hsc_pq.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_pq.2 idx hidx).1];have:=(hsc_pq.2 idx hidx).2;omega)
 have hsub_p:=i2 lanes.length (g3 K lanes) (d5 p) hbi.1 hsc_p.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_p.2 idx hidx).1];have:=(hsc_p.2 idx hidx).2;simp at hlen;omega)
 rw [v3 lanes.length _ hsub_pq.1] at hg
 rw [v3 lanes.length _ hsub_p.1]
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
lemma Bb {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K) :
  ∀ (ws acc l2:List U),
   l2.Sublist ws ->
   ((acc.reverse++ws).map U.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,c7 M pairs lanes w) ->
   G6 M req (acc.reverse++l2)=true ->
   q4 (2^pairs.length - 1) (f8 lanes.length) (g3 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,g3 K lanes - d5 (acc.reverse++l2),acc.reverse++l2⟩:e8) ∈
    B1 (2^pairs.length - 1) (f8 lanes.length) K req M ws (B5 true ws)
     acc.length (g3 K lanes - d5 acc.reverse) (b8 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 hsub _ hwf _ hok
  cases hsub
  simp only [List.append_nil] at hwf hok ⊢
  unfold q4 at hok
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,f3] at hok
  obtain ⟨⟨⟨⟨hne,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=hok
  have hacc_ne:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at hne
   | cons _ _=>rfl
  have hcut1:b8 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Bg hwf hnc
  unfold B1
  have hcond1:(!acc.isEmpty&&Nat.beq (b8 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [hacc_ne,hcut1]
  have hcond2:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (l9 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
    (Nat.beq (b8 false acc.reverse) (2^pairs.length - 1))
    (Nat.beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [d9,Bool.false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [d9,↓reduceIte]
       have hKeq:acc.length=K:=Nat.beq_eq.mp h2
       simp [hKeq] at hdj;exact hdj
   . simp only [d9,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [hcond1]
  change (⟨0,g3 K lanes - d5 acc.reverse,acc.reverse⟩:e8) ∈
   Bool.rec (motive:=fun _=>List e8) [] [⟨0,g3 K lanes - d5 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (l9 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
     (Nat.beq (b8 false acc.reverse) (2^pairs.length - 1))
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
  unfold q4 at hok_u
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,f3] at hok_u
  have hcut_full:b8 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Bg hwf_l hnc
  rw [Vx true (w::ws)]
  unfold B1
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
      . exact hnd2.1 ((List.Sublist.map U.tt hsub').subset h_in_l2)
   have hsuf_ok:Nat.lor (b8 true acc.reverse) (b8 true ws)=2^pairs.length - 1 :=
    Ba hsub' hwf_acc hwf_ws hcut_full
   simp only [hnot_req,hsuf_ok,Nat.beq_refl,d9,Bool.false_eq_true,↓reduceIte]
   have hnd':((acc.reverse++ws).map U.tt).Nodup:=by
    have hsub_all:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact hnd.sublist (hsub_all.map U.tt)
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
   have hsum_w:d5 (w::acc).reverse=d5 acc.reverse+w.c:=by
    rw [List.reverse_cons,Vz];change d5 acc.reverse+(w.c+0)=_;omega
   have hpz_eq:Nat.sub (g3 K lanes - d5 acc.reverse) w.c =
     g3 K lanes - d5 (w::acc).reverse:=by
    rw [hsum_w];exact Nat.sub_sub _ _ _
   have hwf_wacc:∀ x ∈ (w::acc).reverse,c7 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact hwf_acc x ha
    . exact hwf_w
   have hwf_l2':∀ x ∈ l2',c7 M pairs lanes x:=fun x hx=>hwf_ws x (hsub'.subset hx)
   have hgd_pref:(g3 K lanes - d5 (w::acc).reverse)&&&f8 lanes.length =
     f8 lanes.length:=by
    apply Uh hK15 hL_bnd hwf_wacc hwf_l2'
    . rw [happ];exact hok_u.1.1.1.2
    . rw [happ];exact hok_u.1.1.2
   have hcut1_eq:Nat.lor (b8 true acc.reverse) w.s1=b8 true (w::acc).reverse:=by
    rw [List.reverse_cons,L5]
    change (b8 true acc.reverse)|||w.s1=(b8 true acc.reverse)|||(w.s1|||0)
    simp
   have hsuf_ok:Nat.lor (b8 true (w::acc).reverse) (b8 true ws)=2^pairs.length - 1:=by
    apply Ba hsub' hwf_wacc hwf_ws
    rw [happ];exact hcut_full
   simp only [hlen_succ,d9,↓reduceIte,Cw,hpz_eq,f3,hgd_pref,Nat.beq_refl,hcut1_eq,hsuf_ok]
   have hnd':(((w::acc).reverse++ws).map U.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using hnd
   have hwf':∀ x ∈ (w::acc).reverse++ws,c7 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using hwf
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [happ];exact hreq) (by rw [happ];exact hok)
   simpa [happ] using hres
theorem Va {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List U}
  {A req:List ℕ}
  (hchk:t1 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hRoots:(p5 m60 guard binit K req M inpw).all
   (fun s=>!f7 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K req:=by
 have hchk0:=hchk
 unfold t1 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f3,n6,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=n4 M target (List.range e9)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=T5 M target (List.range e9)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f6 (c8 p.1) (e0 p.1) (target&&&p.1) (p.2 - 1) 1 (g2 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e7&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=fun p hp=>⟨(hL_chk p hp).1.2,(hL_chk p hp).2⟩
 have hwf_all:∀ w ∈ inpw,c7 M pairs lanes w:=fun w hw=>L8 (hwf_inpw w hw)
 apply Cf hchk0 hL
 intro l hl zs hzs_le hpor'
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist inpw:=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,binit - d5 l,l⟩:e8) ∈ p5 m60 guard binit K req M inpw:=by
  unfold p5
  rw [hm60,hguard,hbinit]
  have h1:=Bb hK15 hL_bnd inpw [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,hguard,hbinit] using hok_l)
  simpa [d5,b8] using h1
 have hwf_l:∀ w ∈ l,c7 M pairs lanes w:=fun w hw=>hwf_all w (hl_sub.subset hw)
 have hl_nd:(l.map U.tt).Nodup:=hnd_inpw.sublist (hl_sub.map U.tt)
 have htr':=i5 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=k9 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=K3 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=G1 hwf_l (by omega)
 have hsub_bi:=i2 lanes.length (g3 K lanes) (d5 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:k0 (fun M'=>g2 M' A) lanes K 1 (binit - d5 l) l:=by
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
 have h1:=Bv (avM_fn:=fun M'=>g2 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - d5 l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨0,binit - d5 l,l⟩ hmem_gen
 change !f7 M target ngoal m60 guard K true 0 (binit - d5 l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem b2 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (hchk:a2 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hRoots:(p5 m60 guard binit K req M (h6 M target lanes A)).all
   (fun s=>!f7 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K req :=
 Va (T3 hchk) hL hRoots
theorem c0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a2 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hRoots:(p5 m60 guard binit K [] M (h6 M target lanes A)).all
   (fun s=>!f7 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  V M A K :=
 S4 (b2 hchk hL hRoots)
theorem g9 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (hchk:a2 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,a6 p.1 (p.2 - 1))
  (hRoots:(p5 m60 guard binit K [] M (h6 M target lanes X)).all
   (fun s=>!f7 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a6 M K :=
 Bt (c0 hchk (fun p hp=>Um (hL p hp)) hRoots)
abbrev G4 (cell target ngoal m60 guard k:ℕ) (s:e8):Bool :=
 !f7 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev Xh (cell target ngoal m60 guard k:ℕ) (q:Bool×e8):Bool :=
 !f7 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a5 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (p5 M60 GD BI K req M (h6 M T L A)).all (G4 M T NG M60 GD K)
theorem Vv {K m60 ngoal:ℕ} {masks:List ℕ}
  (hchk:a2 a9 e7 ngoal m60 0 0 K []=true)
  (hprop:X.all (fun x=>(Nat.land x a9==x)&&(x != 0)&&(x != a9))=true)
  (hcov:(p5 m60 0 0 K [] a9 (h6 a9 e7 [] X)).all
   (fun s=>masks.any (fun m=>s.ws.map U.tt==B m))=true)
  (every:∀ m ∈ masks,Z a9 (B m) K (B m)) :
  a6 a9 K:=by
 have hchkA:=T3 (A:=X) hchk
 have hchk0:=hchkA
 unfold t1 at hchkA
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f3,n6,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=n4 a9 e7 (List.range e9)
 have hwf_all:∀ w ∈ h6 a9 e7 [] X,c7 a9 pairs [] w :=
  fun w hw=>L8 (hwf_inpw w hw)
 apply Bt
 apply S4
 apply Cf hchk0 a4
 intro l hl zs hz hp
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist (h6 a9 e7 [] X):=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,0 - d5 l,l⟩:e8) ∈
   p5 m60 0 0 K [] a9 (h6 a9 e7 [] X):=by
  unfold p5
  have h1:=Bb (lanes:=[]) hK15 (fun _ h=>by cases h)
   (h6 a9 e7 [] X) [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,f8,g3] using hok_l)
  rw [hm60]
  simpa [d5,b8,f8,g3] using h1
 have h:=List.all_eq_true.mp hcov ⟨0,0 - d5 l,l⟩ hmem_gen
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Ty hprop (every m hm) zs hz hp
abbrev ac:=[(15036056448,6),(15032386446,6),(13962052416,6),(11814044363,7),(16110059535,7),(3222011907,4),(2883595,4),(6442451334,4),(3408704,4),(16110060480,9)]
abbrev ad:=[(25087968704,10)]
abbrev ae:=[(33294124992,10)]
abbrev af:=[(16361718720,10)]
abbrev ag:=B 4063
abbrev ah:=B 4087
abbrev ai:=B 4079
abbrev aj:=B 4091
abbrev ak:=B 3071
abbrev al:=B 4031
abbrev an:=B 3967
abbrev ao:=B 4093
abbrev ap:=B 3839
abbrev aq:=B 4094
abbrev ar:=B 2047
abbrev au:=B 3965
abbrev aw:=B 2039
abbrev ax:=B 3067
abbrev ay:=B 3070
abbrev az:=B 3837
abbrev aF:=B 3583
abbrev aN:=B 4023
abbrev bc:=B 3581
abbrev bd:=B 3835
abbrev be:=B 2046
abbrev bf:=B 2043
abbrev bg:=B 4027
abbrev bh:=B 3959
abbrev bi:=B 3951
abbrev bj:=B 4030
abbrev bk:=B 3999
abbrev bl:=B 3966
abbrev bn:=B 3039
abbrev bo:=B 3935
abbrev bp:=B 3807
abbrev bq:=B 3582
abbrev br:=B 3579
abbrev bs:=B 3567
abbrev bt:=B 3055
abbrev bu:=B 3838
abbrev bv:=B 3823
abbrev bw:=B 3551
abbrev bx:=B 2045
abbrev bz:=B 3831
abbrev bL:=B 2015
abbrev bR:=B 4029
abbrev ca:=B 3575
abbrev cb:=B 4015
abbrev cc:=B 3963
abbrev cd:=B 3069
abbrev ce:=B 3063
abbrev cf:=0xfffffffffffffffffffffffffffffffffffffff
abbrev cg:=67645734912
abbrev ch:=2181570690
abbrev ci:=34905131040
abbrev cj:=0x7ffffffffffffffffffffffff
abbrev ck:=1090785345
abbrev cl:=0xfffffffffffffffffffffffff
abbrev cm:=1056964608
abbrev cn:=16515072
abbrev co:=8726282760
abbrev cp:=17452565520
abbrev cq:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev cr:=0x7fffffffffffffff
abbrev cs:=4363141380
abbrev ct:=0xffffffffffffffff
abbrev cu:=33814218688
abbrev cv:=42540468672
abbrev cw:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev cx:=0x820820820820820820
abbrev cy:=0xffffffffffffffffffffffff
abbrev cz:=0xfffffffffffffff
abbrev da:=0x820820820820
abbrev db:=0x7ffffffff
abbrev dc:=55629843699
abbrev dd:=15032442880
abbrev de:=51266908160
abbrev df:=33814343711
abbrev dg:=52626194432
abbrev dh:=20406076608
abbrev di:=0x820820820820820
abbrev dj:=67628437438
abbrev dk:=0x20820820820820820
abbrev dl:=28406187264
abbrev dm:=258048
abbrev dn:=0x20820820820820820820
abbrev dp:=7518028224
abbrev dq:=40802191744
abbrev dr:=24702186967
abbrev ds:=20406076627
abbrev dt:=0x7a086230e3d061a6dc1942121d32562952d70020c4
abbrev du:=3222012096
abbrev dv:=20724843731
abbrev dw:=16361779200
abbrev dx:=0xffffffffffffff
abbrev dy:=0x20820820820820
abbrev dz:=55629843648
abbrev ea:=5408031424
abbrev eb:=0x20820820
abbrev ec:=64356093691
abbrev ed:=51266911168
abbrev ee:=23991418880
abbrev ef:=0x20820820820
abbrev eg:=50176122926
abbrev eh:=0x820820820820820820820820820820820820820820820820820
abbrev ei:=7635468288
abbrev ej:=50175937454
abbrev ek:=32723558400
abbrev el:=20724842496
abbrev em:=16361780160
abbrev en:=0x820820
abbrev eo:=869010675
abbrev ep:=41886317031
abbrev er:=0x820820820820820820820
abbrev es:=0x820820820
abbrev et:=7635468736
abbrev eu:=66588250046
abbrev ev:=24702092736
abbrev ew:=7633633728
abbrev ex:=55629840384
abbrev ey:=53980957698
abbrev ez:=22906490880
abbrev fa:=16110121920
abbrev fb:=6544687104
abbrev fc:=6543138816
abbrev fd:=54774205683
abbrev fe:=45326163968
abbrev ff:=36599761152
abbrev fg:=30072112896
abbrev fh:=28406276098
abbrev fj:=16110120960
abbrev fk:=1648886001
abbrev fl:=0x3043d636238a45c1822541e02da30d0010d301f1871593cc4805520de2465d85c56d76e3855
abbrev fm:=48330362880
abbrev fo:=26850201625
abbrev fp:=20724842515
abbrev fq:=15267266560
abbrev fr:=835129344
abbrev fs:=5940744192
abbrev ft:=5940707520
abbrev fu:=5408067613
abbrev fv:=62174531136
abbrev fw:=55629840435
abbrev fx:=42530245056
abbrev fy:=23991418902
abbrev fz:=22554084672
abbrev ga:=13962104832
abbrev gb:=13962052416
abbrev gc:=0xfffffffff
abbrev gf:=0x8d78167938947d28557636a261f72065e6e120a1877456846017026406c339030d
abbrev gg:=7518056448
abbrev gh:=664697280
abbrev gi:=37590138880
abbrev gj:=28998217755
abbrev gk:=25776096768
abbrev gl:=15032386446
abbrev gm:=0x72261f6e176065e6a31872c830d44e4935d4001142
abbrev gn:=0xfffff
abbrev gp:=6442475904
abbrev gq:=3272343552
abbrev gr:=0x2d72561d329421219586286085e18a2480c40c20c06dc6da6d83d03ce3cc
abbrev gu:=0x21250608081e38c6981d32d751520908382138f69b21650a08482239069c
abbrev gv:=62774537474
abbrev gw:=54774205632
abbrev gx:=50164064302
abbrev gy:=41449684992
abbrev gz:=38168168640
abbrev ia:=31632773120
abbrev ib:=23628088726
abbrev ic:=22554169344
abbrev ie:=15267324800
abbrev ig:=15267323904
abbrev ii:=15036112896
abbrev ij:=11995709440
abbrev ik:=0x20820820820820820820820
abbrev il:=7518056896
abbrev im:=664537536
abbrev io:=0xffffffff
abbrev ip:=42540466176
abbrev iq:=37590138915
abbrev ir:=33294124992
abbrev it:=26850100800
abbrev iu:=26850099200
abbrev iv:=25087968704
abbrev iw:=20719861760
abbrev ix:=18543280128
abbrev iy:=16361717760
abbrev iz:=15267267456
abbrev ja:=15036056448
abbrev jb:=13086277632
abbrev jc:=11995710144
abbrev jd:=7635496960
abbrev je:=3271557312
abbrev jf:=62757276930
abbrev jg:=62707207170
abbrev jh:=45326166272
abbrev ji:=27924211328
abbrev jj:=23622321558
abbrev jk:=20719861779
abbrev jl:=20406075411
abbrev jm:=19327706370
abbrev jn:=16110060495
abbrev jo:=15270993920
abbrev jp:=15032443776
abbrev jq:=13086229248
abbrev jr:=11814088704
abbrev js:=11814043648
abbrev jt:=0x7e205f1e16604de3631dc0d925b25a5583dd04a10704910858640b0d008d10f04e50c0510961530d51145d2057144001083
abbrev ju:=323825683
abbrev jv:=323825664
abbrev jw:=7633661952
abbrev jx:=0x219a49259659658a28a28a28e38e38e3
abbrev jy:=0x20820820820820820820820820820820
abbrev jz:=0x20820
abbrev ka:=704645802
abbrev kb:=289738752
abbrev kc:=64440241920
abbrev kd:=50175937408
abbrev ke:=49404185472
abbrev kf:=32715694110
abbrev kg:=29451091968
abbrev kh:=27269632000
abbrev kk:=24702186944
abbrev kl:=16110060480
abbrev km:=0x4d67e214b04a1070880060c965c350
abbrev kn:=0x18c24f2902d120e1cd
abbrev ko:=5940744896
abbrev kp:=5374480597
abbrev kq:=4871160508
abbrev kr:=1648886521
abbrev ks:=0x20820820820820820820820820820
abbrev kt:=0x66075e69f6227216e368e6cc64d75060f71165a7186dc75b4d45d25d65d504814608700a1090cb0c0144
abbrev ku:=0x3fffffffffffff
abbrev kv:=62287514882
abbrev kw:=57811619840
abbrev kx:=52357496832
abbrev ky:=50163878830
abbrev kz:=47244820480
abbrev la:=46892497600
abbrev lc:=45309124610
abbrev ld:=45308971266
abbrev lf:=38177341440
abbrev lg:=31146233856
abbrev lh:=29444124699
abbrev li:=29444124672
abbrev lj:=27924104832
abbrev lk:=24702185495
abbrev ll:=23997186048
abbrev lm:=19612828674
abbrev ln:=16106189760
abbrev lp:=11814044363
abbrev lq:=10957906176
abbrev lr:=0x820820820820820820820820820
abbrev lu:=6444024192
abbrev lv:=5944939261
abbrev lw:=318844947
abbrev lx:=0x51e69f3a22210a358c70d28f11109a5d875911c2db15d5d319501708800614710a14904b143
abbrev ly:=6543114246
abbrev lz:=58902187392
abbrev ma:=56720621568
abbrev mb:=55616474304
abbrev md:=5403873984
abbrev me:=53448278016
abbrev mf:=4866998316
abbrev mg:=4866966188
abbrev mh:=4300735164
abbrev mi:=41886314496
abbrev mj:=40802191782
abbrev ml:=31146116928
abbrev mm:=20719939584
abbrev mo:=16357847040
abbrev mq:=13110450
abbrev mr:=12884951808
abbrev ms:=11995754496
abbrev mt:=1112015057
abbrev mu:=9701696
abbrev mv:=869010624
abbrev mw:=630607872
abbrev mx:=0x7fffffffffffff
abbrev my:=0x7177566536146926d58a37a074b70a6476886066c97057446416026806c341130e
abbrev mz:=0x3ffff
abbrev nc:=7635497408
abbrev nd:=3271569408
abbrev nf:=3222011907
abbrev ng:=954207800
abbrev nh:=869216256
abbrev ni:=783998976
abbrev nj:=54539059200
abbrev nl:=53980957696
abbrev nm:=49404370944
abbrev nn:=49085337600
abbrev np:=46892497643
abbrev nq:=45108169386
abbrev nr:=40358903808
abbrev ns:=35995779072
abbrev nt:=29451202560
abbrev nv:=28389236736
abbrev nx:=24702092759
abbrev ny:=238608398
abbrev nz:=238608384
abbrev oa:=23622321536
abbrev ob:=19327616256
abbrev oc:=16361717775
abbrev od:=11814044352
abbrev oe:=11814043659
abbrev og:=0x7d71d66540523552e276015e46170810640974570464168268038361a31b30e
abbrev oh:=0x8e245051a4984d95dc55b59d2ca144
abbrev oi:=0x7a030e61a1942121d32962552d7002
abbrev oj:=0x5132e32a221f1e019e26108169938d
abbrev ol:=0x4d67e244b34a4073883063c94454043413823003c345d35c41939a3183db
abbrev oo:=0x3e031e35f4223a14636da5542480c2
abbrev oq:=0x209238e3924924921862
abbrev os:=0x8050c20681e39269810358f2898a141571b08539120b82351769d50e4cd
abbrev ot:=817892352
abbrev ou:=704817792
abbrev ov:=630456320
abbrev ow:=613564416
abbrev ox:=596520960
abbrev oy:=5374476480
abbrev oz:=4334321664
abbrev o0:=1648885952
abbrev o2:=50176122880
abbrev o7:=46182346752
abbrev pa:=42540625920
abbrev pb:=40359055360
abbrev pc:=40349356032
abbrev pd:=39258832896
abbrev pe:=36507224226
abbrev pf:=32715573120
abbrev pg:=30541987840
abbrev ph:=28998108891
abbrev pi:=25087967232
abbrev pj:=25082032128
abbrev pk:=24702091287
abbrev pl:=23628088704
abbrev pm:=16361718720
abbrev pn:=10739777794
abbrev po:=0x8df8e28e144d45044f75975c75b5d35d65d52c72ca2c9141144143
abbrev pp:=0x8228e38e4924924921
abbrev pt:=0xa689679659659659e49e58e49e48e49259659659a69a69a28e3
abbrev pu:=5058579
abbrev pv:=834931776
abbrev pw:=664694823
abbrev px:=613419264
abbrev py:=119275968
abbrev ra:=5370319552
abbrev rb:=5370282701
abbrev rc:=13045760
abbrev rd:=0x8e18de29c1d92db21a25819d1892c644f44c5d55d2143140
abbrev re:=0x820820820820820820820820
abbrev rf:=0x5204de49f5a25e156368e64c60d71074f6d11c62c9040143
abbrev rg:=9850880
abbrev rh:=9177315
abbrev ri:=59992965175
abbrev rj:=54539062400
abbrev rk:=53700201650
abbrev rl:=53695745026
abbrev rm:=53435432960
abbrev rn:=50478382063
abbrev ro:=49073359680
abbrev rp:=46892494891
abbrev rq:=45108062466
abbrev rr:=41886316992
abbrev rt:=41886154791
abbrev ru:=40358906176
abbrev rv:=3670926
abbrev rx:=36516030722
abbrev ry:=30072225820
abbrev rz:=30072112924
abbrev sc:=30064885788
abbrev sd:=28360417280
abbrev se:=26850201600
abbrev sf:=25087967255
abbrev sg:=20406075392
abbrev sh:=20401095891
abbrev si:=19629342738
abbrev sj:=16110059535
abbrev sk:=15267266574
abbrev sl:=10957905920
abbrev sn:=10739802368
abbrev so:=851971250
abbrev sp:=85197120
abbrev sq:=851968050
abbrev sr:=818085888
abbrev ss:=630458688
abbrev su:=596379875
abbrev sv:=562434048
abbrev sw:=562300992
abbrev sx:=443131546
abbrev sy:=318844928
abbrev s2:=14683648
abbrev s3:=12848192
abbrev s4:=11182080
abbrev s5:=0x7a086248e50c4cd55058f5d161a6dc18824a0020c4
abbrev s6:=0x5204de49f5a25615e368e64c60d7106cf7511c6040
abbrev s7:=7518027776
abbrev s8:=7516193216
abbrev s9:=6442451334
abbrev ta:=5403873280
abbrev tb:=5370319597
abbrev tc:=5370286309
abbrev td:=5370040325
abbrev te:=5370020160
abbrev tf:=5059776
abbrev tg:=1078460657
abbrev th:=1077936128
abbrev ti:=65447116800
abbrev tj:=61218229824
abbrev tk:=56706990080
abbrev tm:=54048063490
abbrev tn:=53700198450
abbrev tp:=50164064256
abbrev tq:=49404373934
abbrev tr:=49404185518
abbrev ts:=49392315264
abbrev tu:=47982837760
abbrev tv:=47244643072
abbrev tw:=46903767040
abbrev tx:=45801971712
abbrev ty:=41449685030
abbrev tz:=41439725952
abbrev ua:=39258835200
abbrev ub:=39258687744
abbrev uc:=38177341475
abbrev ud:=36516134946
abbrev ue:=30072225792
abbrev uf:=28998219483
abbrev ug:=26850099225
abbrev uh:=25088061440
abbrev ui:=23997186070
abbrev uj:=22906406208
abbrev uk:=22554083328
abbrev ul:=20719939603
abbrev um:=19327354002
abbrev uo:=14180156224
abbrev uq:=13962105664
abbrev ur:=12250030
abbrev ut:=10119590
abbrev uu:=0x9659658618e0
abbrev uv:=0x8df8e144d44f75975b5d35d52c72c9141143
abbrev uw:=0x5941028a071a28840e5951038a171b28940f
abbrev ux:=0x20e18c1cd29024f2d1
abbrev uy:=988524160
abbrev uz:=988520506
abbrev va:=834928640
abbrev vb:=784001920
abbrev vc:=771754926
abbrev vd:=749912064
abbrev ve:=715825152
abbrev vf:=647498112
abbrev vg:=647495718
abbrev vh:=620759360
abbrev vi:=575144177
abbrev vj:=443129856
abbrev vk:=443025050
abbrev vl:=323747859
abbrev vm:=302063634
abbrev vn:=293866498
abbrev vo:=234881934
abbrev vp:=1863687
abbrev vq:=170434560
abbrev vr:=119275527
abbrev vs:=0x8a49a49259659658a28a28a28e38e38e3
abbrev vt:=0x820820820820820820820820820820820
abbrev vu:=5944901685
abbrev vv:=9963942
abbrev vw:=9318435
abbrev vx:=6922266
abbrev vy:=4981971
abbrev vz:=11714560
abbrev wc:=11012778
abbrev wd:=10226151
abbrev we:=0x8e144f21a1981d929c2db25d5d5143
abbrev wf:=0x7177566536946126d58a328b105411
abbrev wg:=0x42031e35f3a23e146371a594288102
abbrev wh:=0x269a69a69e79e79e48628a28a28a2
abbrev wi:=0x208e49249249249249248618628a2
abbrev wj:=954204160
abbrev wk:=835129393
abbrev wl:=786627
abbrev wm:=579338274
abbrev wn:=369098774
abbrev wo:=306708498
abbrev wp:=289670208
abbrev wq:=63366237947
abbrev wr:=63265308730
abbrev wt:=63250108090
abbrev wu:=61218459648
abbrev wv:=61083975736
abbrev ww:=60559723520
abbrev wx:=58888031616
abbrev wy:=57797726261
abbrev wz:=57797726208
abbrev xc:=56922427392
abbrev xd:=56720834560
abbrev xe:=56720624948
abbrev xf:=56720621620
abbrev xg:=54031027456
abbrev xh:=53435633664
abbrev xi:=52626197568
abbrev xj:=51900792832
abbrev xk:=51548258304
abbrev xl:=50478379008
abbrev xm:=47982840576
abbrev xn:=45801971754
abbrev xo:=45801799722
abbrev xp:=45298638850
abbrev xq:=44722031168
abbrev xr:=44711448576
abbrev xt:=42540466215
abbrev xu:=41886157287
abbrev xv:=41439879206
abbrev xw:=41439725990
abbrev xx:=41439723558
abbrev xy:=40812306470
abbrev xz:=39258685476
abbrev ya:=33294251999
abbrev yb:=32715573150
abbrev yc:=29451093696
abbrev yd:=28336791554
abbrev ye:=27924209690
abbrev yf:=27919720450
abbrev yg:=27919459328
abbrev yh:=26843648000
abbrev yi:=26258784256
abbrev yj:=25776193536
abbrev yk:=25081939392
abbrev yl:=24696063447
abbrev ym:=22906404864
abbrev yn:=22900985877
abbrev yo:=22554084693
abbrev yp:=19327706368
abbrev yq:=19327616002
abbrev yr:=19327616000
abbrev yu:=18258067473
abbrev yv:=16357848000
abbrev yw:=15267323918
abbrev yx:=14180208640
abbrev yy:=12884902668
abbrev yz:=10905231360
abbrev zd:=10740039690
abbrev ze:=0x9a69a69a69a69a69a38e48618a2
abbrev zf:=0x9659a69a69a69a69a68e1861862
abbrev zg:=0x238638e28a28a28a38e38e38e3
abbrev zh:=0x20820820820820820820820820
abbrev zi:=9318400
abbrev zj:=6656000
abbrev zk:=5591040
abbrev zl:=5059795
abbrev zm:=5058560
abbrev zn:=1864135
abbrev zo:=1864128
abbrev zp:=6544687488
abbrev zq:=6543139200
abbrev zr:=5910827008
abbrev zt:=5374480576
abbrev zu:=5373988864
abbrev zv:=5370282176
abbrev zw:=4871159936
abbrev zx:=4865425452
abbrev zy:=4300210688
abbrev zz:=2147746048
abbrev L0:=1614807616
abbrev L2:=1107333145
abbrev L7:=1107300352
abbrev St:=1078497305
abbrev aa0:=1078460625
abbrev aa1:=1078460608
abbrev aa2:=0x8659659638e38e3924924922
abbrev aa3:=0x238e18a2
abbrev aa4:=0x269658a28a28a28e38e38e3
abbrev aa5:=0x259a69a69a69a69248618a2
abbrev aa6:=0x249249249249248618628a2
abbrev aa7:=937164855
abbrev aa8:=886259712
abbrev aa9:=838864050
abbrev ab0:=749734656
abbrev ab1:=749731840
abbrev ab2:=738377728
abbrev ab3:=664694784
abbrev ab4:=664535079
abbrev ab5:=620908544
abbrev ab6:=596377635
abbrev ab7:=587348195
abbrev ab8:=587348160
abbrev ab9:=572002496
abbrev ac0:=571998400
abbrev ac1:=318768339
abbrev ac2:=294060032
abbrev ac3:=167813760
abbrev ac4:=117469184
abbrev ac5:=100687878
abbrev ac6:=0x9249248618618a28a28a2
abbrev ac7:=0x8a59a69a68a28a28e38e3
abbrev ac8:=0x8648a38e4924924924921
abbrev ac9:=0x8228a28a28a38e38e38e3
abbrev ad0:=0x7e28a28a28a38e38e38e3
abbrev ad1:=7079616
abbrev ad2:=0x22924924924924924922
abbrev ad3:=0x228e3924924924921862
abbrev ad4:=0x218a3924924924924922
abbrev ad5:=0x208e38618618a28a28a2
abbrev ad6:=0x208a49238e38e4924921
abbrev ad7:=(du,5)
abbrev ad8:=(fj,8)
abbrev ad9:=(fw,10)
abbrev ae0:=(fq,5)
abbrev ae1:=(mq,6)
abbrev ae2:=(gi,5)
abbrev ae3:=(fp,8)
abbrev ae4:=(dw,10)
abbrev ae5:=(kf,9)
abbrev ae6:=(jb,5)
abbrev ae7:=(ii,6)
abbrev ae8:=(gy,6)
abbrev ae9:=(gb,6)
abbrev af0:=(dd,5)
abbrev af1:=(ny,8)
abbrev af2:=(js,5)
abbrev af3:=(jd,8)
abbrev af4:=(ei,6)
abbrev af5:=(dq,5)
abbrev af6:=(mv,7)
abbrev af7:=(mu,5)
abbrev af8:=(me,6)
abbrev af9:=(lu,5)
abbrev ag0:=(ju,8)
abbrev ag1:=(jr,6)
abbrev ag2:=(ix,5)
abbrev ag3:=(iw,5)
abbrev ag4:=(ip,8)
abbrev ag5:=(im,7)
abbrev ag6:=(ij,5)
abbrev ag7:=(gz,6)
abbrev ag8:=(gq,5)
abbrev ag9:=(gg,6)
abbrev ah0:=(fo,7)
abbrev ah1:=(fc,5)
abbrev ah2:=(et,9)
abbrev ah3:=(ee,5)
abbrev ah4:=(dg,5)
lemma e1:X.all (fun x=>(Nat.land x a9==x)&&(x != 0)&&(x != a9))=true:=by decide +kernel
lemma e4:X.Nodup:=by decide +kernel
abbrev Sy:List (ℕ×ℕ):=[]
abbrev Sz:List (ℕ×ℕ):=[]
abbrev Ta:=[(sr,5),(rc,5),(kb,5)]
abbrev Rd:=[ae2,(rg,5),(zi,5)]
abbrev Re:List (ℕ×ℕ):=[]
abbrev Rf:=[(vm,5)]
abbrev Rg:=[(ss,8),(mw,8),(10385856,9),(ox,7),af7,(ow,5),(rg,5),(sw,5)]
abbrev Rh:=[(kd,11)]
abbrev Ri:List (ℕ×ℕ):=[]
abbrev Rj:List (ℕ×ℕ):=[]
abbrev Rk:List (ℕ×ℕ):=[]
abbrev Rm:List (ℕ×ℕ):=[]
abbrev Rl:=[(fb,5),ag3,ah3,(7633633280,5),(ei,7)]
abbrev Rn:List (ℕ×ℕ):=[]
abbrev Ro:=[(ew,7),af5,ag7,(s8,5)]
abbrev Rp:=[(6817434,8),(436315802,9),(443129882,9),(wo,5),(74898,5)]
abbrev Rq:=[(15270937486,11)]
abbrev Rr:=[(gk,5),(12888048384,5)]
abbrev Rs:List (ℕ×ℕ):=[]
abbrev Rt:List (ℕ×ℕ):=[]
abbrev Ru:=[(nd,4)]
abbrev Rv:List (ℕ×ℕ):=[]
abbrev Rw:=[(ss,6)]
abbrev Rx:=[(ei,7),af2,ae0]
abbrev Ry:=[(ab8,7),(vh,5),(sw,5),(px,5),(50344128,5),(ov,5),(sv,5),(ow,5),(ab5,5),(ac4,5),(ox,6),ag5,(654473664,8)]
abbrev Rz:=[(ka,8),(mj,8),(rv,8),(kd,10)]
abbrev Sa:=[(704645760,5),(ac3,5)]
abbrev Ey:=[ae9,(it,6),(fg,6),(fz,6)]
abbrev Ez:=[(ab0,8),(xm,8),(ja,8),(xw,8)]
abbrev Dp:=[(jl,7),(dh,7),(wl,5),(4457553,5),(yu,5),ad7,(dh,8)]
abbrev Dq:=[(jl,7),(dh,7),(wl,5),(4457553,5),(yu,5),ad7]
abbrev Fa:List (ℕ×ℕ):=[]
abbrev Fb:=[(wm,5),(wl,5),(8915106,4)]
abbrev Fc:List (ℕ×ℕ):=[]
abbrev Fd:=[(oa,4)]
abbrev Fm:=[(yy,5),(s9,5)]
abbrev Fe:=[af9,ad7]
abbrev Dd:=[(dh,8),ad7,(fz,8),(sg,4),(oa,4),(pl,5),(dp,6),(5506368,4)]
abbrev Dw:=[(dh,7),ad7,(s7,5)]
abbrev Dx:=[(dh,7),(fz,7),(5506368,4),(te,5)]
abbrev Da:=[(el,7),(ds,8),ad7,(je,5),ag2,ag8,ag3,(sh,5),(ds,9)]
abbrev Du:=[(el,7),(ds,8),ad7,ag8,(jk,7)]
abbrev Hd:=[(jv,7),(lw,7),(kb,5),(4526097,5),(vm,5)]
abbrev Ef:=[(el,7),(ds,8),ad7,(je,5),ag2,ag8,ag3,(sh,5),(um,5),(si,5),(fp,9)]
abbrev Eg:=[(el,7),(ds,8),ad7,ag2,ag8,ag3,(sh,5)]
abbrev Ff:=[(587345955,7),(117469191,7),(ac5,5),(ov,5),(sv,5),(ow,5),(ab5,5),(ac4,5),(vg,6),(102236166,5),(ab6,6)]
abbrev Ko:=[(fr,6)]
abbrev Li:=[(su,8),(va,5),(wp,5),(ot,5),(s3,5),(vl,6),(sq,6),(vy,6),ae1,(wm,5),(wl,5),af6,(so,9)]
abbrev Lj:=[(su,8),(va,5),(wp,5),(ot,5),(s3,5),(vl,6),(sq,6),(vy,6),ae1,(wm,5),(wl,5),af6]
abbrev Fg:=[(15036056462,9),(41449687462,10),(kd,10),(ky,10),(783813550,10),(15267267470,8),(43620764160,5),af5,(pe,5),(yy,5),af9,(s9,5),(204473088,5),(11537152,5),(3146508,5),(1573254,5),(wc,6),(vo,6)]
abbrev Fh:List (ℕ×ℕ):=[]
abbrev Fi:=[(fz,7)]
abbrev Fj:=[(jj,6),(pl,5)]
abbrev Fx:=[(1331205,5)]
abbrev Fk:=[(1835463,8),(vy,8),(pk,8),(fz,7),(yl,7),(6029335,6)]
abbrev Fl:=[(nx,11)]
abbrev Fn:=[(zo,8),(gg,8),(fz,8),(dh,8),(tf,7)]
abbrev Fo:=[(ab4,9)]
abbrev Fp:=[(pu,7),(jl,7),(vp,7),(ic,7),(gg,7),(18258137088,5)]
abbrev Fq:=[(il,9)]
abbrev Fr:List (ℕ×ℕ):=[]
abbrev Fs:=[(ij,4)]
abbrev Ft:List (ℕ×ℕ):=[]
abbrev Fu:=[(822284337,6),(56706990132,6),(yn,6)]
abbrev Fv:=[(zl,9),(7518056903,10),(lk,10),(kk,10),(ic,7),(24696157655,9),(1331205,5),(4526097,5),(7516221888,6),(29127,6),(zk,5)]
abbrev Fw:=[(nf,5)]
abbrev Ir:=[(jp,7)]
abbrev Fy:=[(rv,8),(dp,8),(16106128335,8),(s8,5),(975,6),(lp,8)]
abbrev Fz:=[(nx,11)]
abbrev Ga:=[(ev,9),(il,9),(tf,7),(dh,7),(zo,7),(gg,7),(s7,5),(3222024192,5),(1863680,4)]
abbrev Gb:=[(kk,11)]
abbrev Gc:=[(ds,9),(zl,9),(il,9),(lk,10),(fz,7),(tf,7),(ic,7),(zk,5),(yl,7)]
abbrev Gd:List (ℕ×ℕ):=[]
abbrev Ge:=[(sy,5),(yh,4)]
abbrev Gf:=[(pd,5)]
abbrev Gg:=[(954433536,8),(vd,8),(ma,7),(64440483840,8),(ab1,5),(886046720,5),(ow,5),(wj,5),(vz,5),(sr,5)]
abbrev Gh:=[(dp,8)]
abbrev Gi:=[(vf,6)]
abbrev Gj:=[(954433592,9)]
abbrev Gk:=[(ka,8),(40812153254,9),(ty,9),(61083749944,10)]
abbrev Gl:=[(ka,8),(rv,8),(ng,9),(15270936590,9)]
abbrev Gm:=[(il,9)]
abbrev Gn:=[(sq,8),(6817434,8),(ng,9),(wt,10)]
abbrev Go:=[(6923904,8)]
abbrev Gp:=[(fb,5)]
abbrev Gq:=[ah1]
abbrev Gr:=[(vo,8),(28353496730,9),(jj,7),(fy,7),(wn,5),(1950,6),(19629343890,6)]
abbrev Gs:=[(58888031670,11)]
abbrev Gt:=[(vg,8),(rv,8),(47982840620,9)]
abbrev Gu:=[(15208122,9),(vc,9),(so,9),(vk,9),(wt,10),(wr,10),(ib,7),(ui,7),(rz,7),(xf,7),(ng,7),(749734700,7)]
abbrev Gv:=[af2]
abbrev Gw:List (ℕ×ℕ):=[]
abbrev Gx:=[(ds,9),(oe,7),(it,7),(2622090,5),(zd,5),(6293016,5),(iu,5),(od,6),(ad1,5)]
abbrev Gy:=[(ou,7),(44711283264,7),(ab8,7),(gz,7),(xr,7),(ms,7)]
abbrev Gz:=[(704817834,9),(ab7,9),(46892321515,10),(rp,10),(la,10),(xr,7),(ms,7),(671252520,5),(553783329,5),(50344128,5),(ac3,5)]
abbrev Ha:=[(gh,11)]
abbrev Hb:=[(nc,11)]
abbrev Hc:=[(nc,11)]
abbrev He:=[(ab0,8),(xm,8),(fx,9),(kl,9)]
abbrev Hf:=[(ja,8)]
abbrev Hg:=[(ig,8),(mw,8),(fm,9)]
abbrev Hi:=[(kx,4)]
abbrev Hh:=[(lf,7),(el,7),ah4,ae2,(ns,5),ag2,(rm,5),ag3,(nj,6)]
abbrev De:=[(ei,7),(iy,8),ad8,ag6,ae0,ae6,ah1,af0,(ga,6),ag9,(jw,6),ag8,(jo,9)]
abbrev Hn:=[(iz,7),(jp,7),(jq,5),(gp,5),ae0,ae6,ah1,af0]
abbrev Dy:=[(ei,7),(iy,8),ad8,ag6,ae0,ae6,ah1,af0,(ga,6),ag9,(jw,6),ag8,(mo,9)]
abbrev Dz:=[(ei,7),ad8,ag6,ae0,ae6,ah1,af0,(ga,6),ag9,(jw,6),ag8]
abbrev Hj:=[(nd,4)]
abbrev Hk:=[(lj,6),(27924209664,5)]
abbrev Hl:=[(pd,5),ae0,(kz,5),(tx,5)]
abbrev Ld:=[(xn,8),af0,(kz,5),ae6,ah1,(pd,5),ae0,(tu,5),(xz,5),(xo,6),(xx,6),(tp,7),(tx,5),(ig,8)]
abbrev Le:=[(xn,8),af0,(kz,5),ae6,ah1,(pd,5),ae0,(tu,5),(xz,5),(xo,6),(tp,7),(tx,5)]
abbrev Hm:=[(ie,9),(kl,9),ae4,(vb,10),(gh,10),(ga,7),(jp,7),(gb,7),(tv,5),af7,af5,(pc,6)]
abbrev Ho:=[(ru,9)]
abbrev Hp:=[ah2]
abbrev Lc:=[ag4,(ov,5),(sp,5),(px,5),af7,ad7,ae2,af4,ae8,(dp,6),ag5,ah2]
abbrev Dr:=[ag4,(ov,5),(sp,5),(px,5),af7,ad7,ae2,af4,ae8,(dp,6),ag5,(ip,9)]
abbrev Ds:=[ag4,(ov,5),(sp,5),(px,5),af7,ad7,ae2,af4,(dp,6),ag5]
abbrev Hq:=[(ru,9),(gy,7),(gz,7),(et,8),ag5]
abbrev Hr:=[ah2,(tz,7),(lf,7),af5,(ub,5),ae2,(ns,5)]
abbrev La:=[(fx,8),(ew,6),ag5,af5,af7,(te,5),(sp,5),(vh,5)]
abbrev Lb:=[ag4,(fx,8),ae8,(ss,6),(nr,6),(40349206848,6),ag7,(ew,6),ag5,(vf,5),(596379840,5),(py,5)]
abbrev Hs:=[(ev,9),(it,7),(gk,5),(iu,5),af2,(ja,6),ae9,(3408704,4)]
abbrev Ht:=ae
abbrev dW:=[ag6]
abbrev Hu:=[(11182122,7),(ut,8),(12249984,8),(141474,5),(vz,5)]
abbrev Hv:=af
abbrev Hw:=ad
abbrev Hx:=[ah2]
abbrev Hy:=ad
abbrev Hz:=[(ds,9),(iq,7),(gw,8),(ud,5),(s3,5),ah4,(rh,6),ae1]
abbrev Ia:=ad
abbrev Ib:=af
abbrev Ic:=[(uj,8),(et,8),ae0,ag3,ah3,(14176748352,6),(ym,6),af4]
abbrev Id:=ae
abbrev Ie:=[(pm,10),(iv,10)]
abbrev If:=ae
abbrev Ig:=ae
abbrev Ih:=ad
abbrev Ii:=ad
abbrev Ij:=af
abbrev Ik:=[(fg,6)]
abbrev Il:=[(ic,6)]
abbrev Dn:=[(lg,8),(kh,7),(pg,7),(yx,7),(ez,7),(ym,6),(ez,8)]
abbrev Do:=[(lg,8),(kh,7),(pg,7),(yx,7),(ez,7)]
abbrev Im:=[(ml,8),(fz,6),(el,6),(iz,6),(ew,6),af4,(pf,7),(yk,7),(kg,7),(uo,7),(iy,7),(323749056,5),(ll,5),(jc,5),(238551936,5),(31632656192,9)]
abbrev In:=[(ro,9),(pb,9),(ab7,9),ad9,(ky,10),(cu,11)]
abbrev dX:=[ae0]
abbrev Io:=[(fr,8),(jv,7),(rc,5),(kb,5),(822284288,5),(sy,5),(zm,4),(sr,5)]
abbrev Ip:=[(mw,8),(ip,9),(mi,9),(ox,7),ae8,(ow,5),(39738298368,6),(sv,5),(pb,10)]
abbrev Iq:=[(dw,11)]
abbrev Is:List (ℕ×ℕ):=[]
abbrev Df:=[(jp,7),ad8,(ln,8),af2,ad7,af9,(mr,5),(gp,5),ae9,ae7,(ja,6),(il,9)]
abbrev Eb:=[(jp,7),ad8,(ln,8),af2,ad7,af9,(mr,5),(gp,5),ae9,ae7,(ja,6),(dp,8)]
abbrev Ec:=[(jp,7),ad8,af2,ad7,af9,(mr,5),(gp,5),ae9,ae7,(ja,6)]
abbrev It:=[(ig,8),ah2,(fa,10),ad7]
abbrev Iu:=[(ie,9),(ew,7),(ln,8),(je,5),ag6,(jw,6)]
abbrev Iv:=[ah2,(il,9),(yv,10),ae4,(ew,7),(je,5),ae9]
abbrev Iw:=[(dp,8),(ie,9),ae4,(jq,5)]
abbrev Ix:=[(ie,9),ah2,ae4,(fa,10),(iz,7),(ew,7),af0,ae6,(gp,5),ae0,(jq,5),(je,5),(fb,5),ad7,ag9]
abbrev Iy:=[(ni,10)]
abbrev dY:=[(s8,5)]
abbrev Iz:=[(ve,8),(nz,8),(ii,8),(771940398,9),(s4,5),ae6,(3194892,5),(234938382,6),(43631411200,6),(ab2,5)]
abbrev Ja:=[(yw,10)]
abbrev Jb:=[(ni,10)]
abbrev Jc:=[(it,7),(s2,5),(s3,5),ah4]
abbrev Jd:=[(nj,6)]
abbrev Lf:=[(tz,7),(wx,8),(rj,8),ah3,(fb,5),(tk,5),(ub,5),(oa,5),af5,af9,ae8,(nj,6),(ma,7)]
abbrev Lg:=[(tz,7),(wx,8),(rj,8),ah3,(fb,5),(tk,5),(ub,5),(oa,5),af5,af9,ae8,(nj,6)]
abbrev Je:=[(ni,9),(jo,9),(49404370990,10),(gx,10),(ve,7),af1,(41449840640,8),(3194892,5),(s4,5),(681738240,5),(vq,5),(10740080640,5),(ab2,5),(kz,5),(234938368,5),af0,ae6,(yz,5)]
abbrev Jf:=[(ro,9),(ky,10),ad9,(42530245095,10),(pw,10),(uy,10),(cv,10),(tq,11),(vd,6),(ng,7),(fm,8)]
abbrev Jg:=[(dv,11)]
abbrev Jh:=[(fv,11)]
abbrev Ji:=[(dv,11)]
abbrev Jj:=[(dz,11)]
abbrev Jk:=[(ex,10)]
abbrev Jl:List (ℕ×ℕ):=[]
abbrev Lk:=[(tj,8),(wj,5),(va,5),(ot,5),(s3,5),ah4,(ns,5),(sw,5)]
abbrev Ll:=[(it,7),(wj,5),(408946176,5),(va,5),(wp,5),ag2,(ot,5),(s2,5),(s3,5),(iu,5),ah4,(698616384,5),(xq,7)]
abbrev Jm:=[(iq,7),(rt,8),(ud,5),(wl,5),(nf,5),(1311045,5),af7,ad7,ae2,(rh,6),(vv,6),(dp,6)]
abbrev Jn:=[(10385895,10)]
abbrev Jo:=[(15208122,9),(13372659,9)]
abbrev dZ:=[ah3]
abbrev Jp:=[(ut,8),(xy,8),(il,8),(24966,5),(rg,5),(td,6),(vp,6),(gp,5)]
abbrev Jq:=[(ut,8),(xy,8),(zn,8),(il,8),(798912,5),(rg,5),(vw,6),(vp,6),(40802347430,7)]
abbrev Jr:=[(yc,10),(fv,10),(988286650,10),(eo,10),ad9,(dz,10),(ph,10),(64340627195,11),ae3,(ot,5),(kx,5),(um,5),(6817408,5),(s2,5),(ac1,6),(jk,6),(vl,6),(jl,6),ae1]
abbrev Js:=[(dr,12)]
abbrev Jt:=[(855641331,9),(vc,9),(vk,9),ad9,(uz,10),(fa,10)]
abbrev Dl:=[(fr,6),af8,(ma,6),(mw,6),(nr,6),(pc,6),(xc,7),(xd,7),(ez,7),(wz,7),(aa8,5),(xh,5),(ez,8)]
abbrev Dm:=[(fr,6),af8,(ma,6),(mw,6),(nr,6),(pc,6),(xc,7),(xd,7),(ez,7),(wz,7),(aa8,5),(xh,5)]
abbrev Ju:=[(pa,10),(jr,7),(o2,9),(nn,9),(s4,5),(ab1,5),af2,(204521472,5)]
abbrev Jv:=[(pb,9),(mo,9)]
abbrev Jw:=[(ni,9),(ab3,9)]
abbrev Jx:=[ae4,(lf,7),(o2,9),(nn,9),ae2,(tu,5),(pd,5),(kz,5)]
abbrev Jy:=[(49073541120,9)]
abbrev Jz:=[(jo,9)]
abbrev Ka:=[(mo,9)]
abbrev Kb:=[(vj,6),(jv,6),(se,6),(el,6),(ms,6),ag1,(kh,7),(sd,7),(li,7),(kg,7),(zj,4),(sg,4),(vq,4),(184594432,4)]
abbrev Cy:=[ag4,ad8,af3,(tw,9),(o2,9),(nn,9),(ox,6),ae8,(nr,6),ag1,(nz,6),(ga,6),af4,ag9,(pc,6),(ms,6),(jw,6),(nm,7),ae4]
abbrev Cz:=[ag4,ad8,af3,(tw,9),(o2,9),(nn,9),(ox,6),ae8,ag1,(nz,6),(ga,6),ag9,(pc,6),(ms,6),(jw,6)]
abbrev Kc:=[(ds,9)]
abbrev Kd:=[(ex,9),(fd,10)]
abbrev Ke:=[(so,9),(jk,7),(iq,7),ag3,(dh,6)]
abbrev Kf:=[(ds,8),ae2,ah4,(tn,6)]
abbrev Kg:=[(eo,10),ae3,(55616474355,9),ag2,(kx,5),(um,5),ah4,ad9]
abbrev Kh:=[(eo,10),(uc,8),(fd,9),(rm,5),(ns,5),(kx,5),(pe,5),(37590141120,6),ad9]
abbrev Ki:=[(eo,10)]
abbrev Kj:=[(ex,9)]
abbrev Kk:=[(13372659,9)]
abbrev Kl:=[(ds,9)]
abbrev Km:=[(38177343715,10)]
abbrev Kn:=[(eo,10)]
abbrev Kp:=[(ab6,6),(vl,6),(aa9,6),(ac1,6),ae1,(rh,6),af6,(834931825,7)]
abbrev Di:=[(el,6),ag7,(lf,6),(pv,6),af8,(dh,6),(mb,7),af6,(gw,7),(gw,8)]
abbrev Ed:=[(el,6),ag7,(lf,6),(pv,6),af8,(dh,6),(mb,7),af6,(gw,7),(ex,9)]
abbrev Ek:=[(el,6),ag7,(lf,6),(pv,6),af8,(dh,6),(mb,7),af6,(gw,7),(gz,7)]
abbrev El:=[ag7,(pv,6),af8,(dh,6),(mb,7),af6,(gw,7),(851971200,5)]
abbrev Kq:=[ae3,(uc,8),(eo,9),(dz,9),ag7,af8,(aa9,6),ae1,(dh,6),ad9]
abbrev eA:=[(ab4,9),ad9]
abbrev eB:=[ad9,(xt,10)]
abbrev eC:=[(ty,9),ad9]
abbrev eD:=[(ex,9),(ei,7),(fb,5),(tk,5),(nr,6)]
abbrev eE:=[(59992965120,10)]
abbrev Kr:=[ae3,(fy,6),(vr,6),af4,(ui,7),(ly,4)]
abbrev Ks:=[ae9,(ga,6),(3195648,4),(mr,4),(1331520,4)]
abbrev eF:=[ad9,ag4,(sf,9),(xx,6),(vr,6),(nr,6),ae8,(ma,6),af4,(rt,7),(42530242599,7),(ui,7)]
abbrev eG:=[(ml,8)]
abbrev Dc:=[(ue,6),ae7,(sd,7),ah3,ae0]
abbrev Ea:=[(vj,6),(nz,6),(pg,7),ah3,ae0]
abbrev Ei:=[(vj,6),(ue,6),(nz,6),ae7,(ig,6),(sd,7),(pg,7),(ll,5),(jo,9)]
abbrev Ej:=[(vj,6),(ue,6),(nz,6),ae7,(ig,6),(sd,7),(pg,7),(ll,5)]
abbrev Kt:=[(xf,7),(56720624896,7)]
abbrev Ku:=[ae4,(ga,7),(sf,9),(16110120975,9),ae5,(30541987868,8),af1]
abbrev Kv:=[(lk,10),(jv,7),af3,(ez,8),ae3,(sy,5),ag6]
abbrev Kw:=[(el,7),(iu,5),af2,ag6]
abbrev Kx:=[af3,(ic,6),(el,6),(jv,6),(pj,7),(ez,7),(zm,4),(mm,5)]
abbrev Ky:=[(si,5),(lw,6),(mm,5)]
abbrev Dj:=[(si,5),(vm,5),(ul,7),(li,7),(li,8)]
abbrev Dk:=[(si,5),(vm,5),(ul,7),(li,7)]
abbrev Eq:=[(kh,8),(fo,8),ae3,ag0,ae5,(ek,9),(uh,9),(lh,9),(yj,5),(kb,5),ag2,(uk,5),(jl,6),(fp,9)]
abbrev Er:=[(kh,8),(fo,8),ae3,ag0,ae5,(ek,9),(uh,9),(lh,9),(yj,5),(kb,5),(jl,6)]
abbrev Dg:=[ag1,(jl,6),(oe,6),(vx,6),(pu,6),(se,6),(ye,7),(7188507,7),ah0,(2662410,4),(zm,4),(fo,8)]
abbrev Dh:=[ag1,(jl,6),(oe,6),(vx,6),(pu,6),(se,6),(ye,7),(7188507,7),ah0,(2662410,4),(zm,4)]
abbrev Lh:=[ad8,(lg,8),af1,af3,ag0,ae3,(ia,9),(nt,9),(gj,9),ae5,(ek,9),(oc,9),ae7,(vx,6),(lw,6),(sk,6),(jk,6),ah0,(ry,7),(sc,5),ae4]
abbrev Dt:=[af1,(gj,9),ae5,(oc,9),ah0,(ry,7),(jo,9)]
abbrev Ee:=[ad8,(lg,8),af1,af3,ag0,ae3,(ia,9),(nt,9),(gj,9),ae5,(ek,9),(oc,9),ae7,(vx,6),(lw,6),(sk,6),(jk,6),ah0,(ry,7),(sc,5),(lk,10)]
abbrev Em:=[ad8,(lg,8),af1,af3,ag0,ae3,(ia,9),(nt,9),(gj,9),ae5,(ek,9),(oc,9),ae7,(vx,6),(lw,6),(sk,6),(jk,6),ah0,(ry,7),(sc,5),(jk,7),(mo,9)]
abbrev En:=[ad8,(lg,8),af1,af3,ag0,ae3,(ia,9),(nt,9),(gj,9),ae5,(ek,9),(oc,9),(sk,6),(jk,6),(sc,5)]
abbrev eH:=[(12061614,9),(wd,9)]
abbrev eI:=[(kl,9),(tr,10)]
abbrev eJ:=[(zn,9),(ur,10)]
abbrev eK:=[(il,8),(zi,5),(rg,5)]
abbrev eL:=[(30064885760,5),af0]
abbrev eM:List (ℕ×ℕ):=[]
abbrev eN:=[(pl,5)]
abbrev Xw:=[(141474,5),(pe,5),(178923,6),(45097331370,6),(174762,5)]
abbrev Xx:=[(178923,6),(45097331370,6),(145635,5)]
abbrev eO:=[(wu,7),ah0,(52626194481,5),(14909496,5)]
abbrev eP:=[(ln,7)]
abbrev eQ:=[(15036113806,10),(ut,8),(zn,8),(nm,8),(fm,8),(rr,9),(s4,5),(zi,5),(rg,5),ag1,(ts,7),(50466058287,8),(46171077355,8),(41876093415,8),(16106189775,8),(ep,11)]
abbrev Xy:=[ad8,(o7,7),(nm,7),(fm,7),(mi,7),ae2,(kz,5)]
abbrev Yd:=[ad8,(o7,7),(nm,7),(fm,7),(mi,7),(fm,8)]
abbrev Ye:=[ad8,(o7,7),(nm,7),(fm,7),(mi,7)]
abbrev eR:=[(fa,10),(ts,8),(xl,9),(tv,5),af5,ae2]
abbrev eS:=[(50478382016,11)]
abbrev Xv:=[(ja,6),(gl,6),ae9,(lp,7),(sj,7),(nf,4),(2883595,4),(s9,4),(3408704,4),(oe,7),(1311045,5)]
abbrev Xz:=ac
abbrev Ya:=[(gl,6),(lp,7),(sj,7),(s8,5),(975,6)]
abbrev Yb:=ac
abbrev Yc:=[(ja,6),(gl,6),ae9,(lp,7),(sj,7),(nf,4),(2883595,4)]
abbrev Db:=[(gl,6),(wc,6),(jj,6),(mj,6),(vv,6),ae1,(fg,6),(rz,7),(nq,7),(ib,7),(rk,7),(ke,7),(kc,7),(12061614,9)]
abbrev Dv:=[(vv,6),ae1,(ib,7),(ke,7),(kc,7),(2622090,5),(zd,5),(6293016,5),(ud,5),(s2,5)]
abbrev Eh:=[(gl,6),(wc,6),(jj,6),(mj,6),(vv,6),ae1,(fg,6),(rz,7),(nq,7),(ib,7),(rk,7),(ke,7),(kc,7),(lj,6),(tn,6),(nq,8),(27924103194,6)]
abbrev Eo:=[(gl,6),(wc,6),(jj,6),(mj,6),(vv,6),ae1,(fg,6),(rz,7),(nq,7),(ib,7),(rk,7),(ke,7),(kc,7),(tr,10)]
abbrev Ep:=[(mj,6),ae1,(fg,6),(rk,7),(ke,7),(kc,7)]
abbrev eT:=[(tq,11),ad8,(jn,9),(ep,10),ag9,ag1,(iq,6),(rh,6),(vw,6),(ln,7),(fm,7),(41876093415,8)]
abbrev Kz:=[(de,11),(664697319,11),(df,12),af1,(15036113792,8),ag0,(xw,8),(ml,8),(gj,9),(la,9),(49085156160,9),(kd,9),(57811406144,9),ad9,(ky,10),(cu,11),(uz,10),(44711283305,7),(cv,10),(tq,11),(ia,9),(kc,7),(ep,10),(wu,7),(o2,9),(25081939415,9),(tw,9),ae5,(vb,9),(uy,9),(62159818752,7),(rp,9),(47983017984,6),(sh,5)]
lemma b4:((((((((((J (N 0x41789329471211546342245f2e075e16134b40a44744864604938540434144268044331d31931a31b3d138d) sr dg ak ah)&&(J (N 0x5a051e55f4a24e15e348e58c4cd51054f5d129a21825919c1db2dd5531882861021000c1) gk fc ah ag))&&(J (N 0x8972931147124152df16075e46174b70a18700860630974570460160264034361a39b30d30e) rc gk ak ah))&&(J (N 0x7d78168d38948527953633a245f4203de32134b38a4474083c63094454043413823003c335d39c45941a3d831b) dd dg ag ah))&&((((J (N 0x5a089e71f2a242112348e28c60d19028f01151a59851921c49b09d4d42121d61d50571c824a0cb0421000c4) kb dd ak ag)&&(ax.all (fun a=>ak.contains a)))&&(J (N 0x7e07de89f8e24ce50c58d5d054f4911da2182992dc25b19d2941d22d31962552171882c62c72ca042040101144) ss fr aw ax))&&(J (N 0x5d01447568e22ca45c74e1424548e02c85da4cd65344c1405d28de2c67585d175754f6d5) mw fr aw ax)))&&((((J (N 0x4d67e21ca04465c350) gi dg ah ah)&&(J (N 0x89f86268e60c70d6d064f7516d96dc59355628724a1010c4) ee dd ag ag))&&(J (N 0x8e28e18de2dc1d929b21a25819d18a2c945044f44c5d65d55d2144143140) dq ee ag ag))&&(J (N 0x4de49f5205e35615a234630738844b3c940a3003413824453c340434c658) rg dq ah ag)))&&((((J (N 0x2e221f2a11a01de2635dc51959b49a4d855d24a1872c918855048d5cf4ce50c591144081143002) mu ee ao ag)&&(J (N 0x400814c650748854958a5cb50c48d4ce54f5905d16586997de81f) zi mu ah ao))&&(aw.all (fun a=>ah.contains a)))&&(J (N 0x2a234e0424d41e07c865a19e2e3261) 10385856 mi aw aw)))&&(((((((J (N 0x28010c88659e71241888328f58972141511b1c40507ca4e265635c6454d134b0631d77dd34264e0481e07d44da) vm kb ak al)&&(J (N 0x5d07441568e22ca45c14e4427548e02c85da48d60101379f18731900c6127515c575754f6c36d5) ox lw aw ax))&&(J (N 0x5165132e322229f1e019e2611ca20708408169c69939038d) mu dg ah ah))&&(J (N 0x14074c2c68de5d245814344f2c98e15d575b08469020a82251639c75164d) ow kb ar al))&&((((J (N 0x8de2df7605e31614625c65c760848b00930a5d365405535674060168264568338464c74d6ce61168f69071a) sw dq ar ag)&&(aw.all (fun a=>ar.contains a)))&&(J (N 0x800c25064c754848958a5cb80c7cd84e78f8908d15525546986da85e860) kd gh bx aw))&&(d8 kd 10 14 bx)))&&((((J (N 0x1e025e29f2221a12e328e18c20d1d024f2d121a2581d929c19b2dd4d45525930480c610708a00914b1020c0101) 6817434 dp ay au)&&(J (N 0x66061e69f7226e176334e4d41c8042) fb fb ai ag))&&(J (N 0x72261f6e166069e76369961a18718830d30e493494001002) iw ee ai ag))&&(J (N 0x66061e71f6e26a176370e60c6cd69064f7516da6d96dc4d45935561c828724a0421010c4) ee dd ai ag)))&&((((J (N 0x7e065e05f3624e11e364e60c00d61048f19105a05809909c51b21d0140921130560552971080060c708a04904b0c2100141) wn gq an ag)&&(J (N 0x4df0535200943104a261c01678418a01e0125610d55e3157) 7633633280 wn an an))&&(J (N 0x8d77968138947d285576362269f72065e6e174b68a6076487066c97457046416826006c361c69961a31038d30e) ei dh ag ah))&&(J (N oi) ew ei ag ag))))&&(((((((J (N 0x4de6601e306136250664768868b08938a5d26537546971554561406c26c53c444c70e711698) ei ew an ag)&&(bi.all (fun a=>ai.contains a)))&&(bi.all (fun a=>an.contains a)))&&(J (N 0x1e065e05f3620614e320e68c08d2101cf51129a71811921c09b59d2540920d31d605505718800710908b141) 436315802 pi ay bi))&&((((J (N 0x1e065e3624e106328e70c58f11121a2181d929c51b09d1942121d32962150172480cb0c20c0) ew ei an ag)&&(J (N 0x19e21f1e02e32612a251308138d699) dq dq ao ag))&&(J (N gf) ew dh X X))&&(J (N gm) gz ew X X)))&&((((J (N 0x5a041e89f7222a11234ce34c70d6501cf05149a71819b01d4d25932150971c62870cb040101) uk fb ak ag)&&(J (N 0x3500441d67e24ca65c30e0021947a048861a2d7255) s8 uk an ak))&&(au.all (fun a=>an.contains a)))&&(au.all (fun a=>ao.contains a))))&&((((J (N 0x6604de05f0621e136368e50c08d65020f6916da5580d91dc25b21d5540130161951971c800610704a0490cb102141) 443129882 fx ay au)&&(J (N 0x3500444d67e21ca65c) s7 uk an ak))&&(J (N 0x8d05f0191130c114750e12049a5945425c859056231c3c444a48c01e6c07460e18c95d1163) wo s7 aq an))&&(J (N 0x42229f42112071e5a335c1d929b05a1d84dd3ca2474090c83c654b3900cd10f08e04c5110561130d50140920970040c1142) 74898 ee ak ag))))&&(((((((ay.all (fun a=>aq.contains a))&&(ay.all (fun a=>ak.contains a)))&&(J (N 0x60d01f31979348118770e12041a8945822885a21166cc0de3d88525402466cf751163157) nc sx bz ay))&&(J (N 0x12205f0210e009e16361b61a58a4c74895485065cb11004d08f00e0cc151515494) 15270937486 nc bc bz))&&((((J (N 0x1600de05f0a202112310e00c04d1500cf09109a0d805911c01b15d1540120530960d51172c82462ca1020c0144) ka dp au au)&&(J (N 0xc024c3c66de5528582907222d176320e6a01cd65f) gk kb aF al))&&(J (N 0x1a025e21f1e22a12e330e3cc3cd3d025a29819921c1db2dd4945525535562881c624724a0020c00c10c4) 12888048384 gq ao ag))&&(bc.all (fun a=>aF.contains a))))&&((((bc.all (fun a=>ao.contains a))&&(J (N 0x89f8e28e140d45044f71975c75b0940121131560550d72872ca2c91410c4) mj fg au bc))&&(J (N 0xa00de05f02212116308e10c04d0d000f15109a01805911c0db15d55255624624a0c00c4) rv dp au au))&&(J (N 0x72261f6e176065e6a341c3193db45a35839d1872c830d44e4935d4001142) ab8 ew ai ag)))&&((((J (N 0x65e61f7606a36e17221c62c86126536947576d57166406017426856c370460c64d68e7516cf71065875a) vh dq ai ag)&&(J (N 0x6107047566a264a6dc30e6024543203483da00d6c115361f6c70d918c0c02d20de6c62582d17452e374b55d0cf6e1) sw rc ai ak))&&(J (N 0x6006cc70675e69265870324f2892e12151db68421058a5e25164dc6454d168b66309705d1c250e4e035a65f) px iu ai al))&&(J (N 0x66069e61f7226e176360e64c68d7106cf7511d42121932962552d71881c6042040) 50344128 fb ai ag))))=true:=by decide +kernel
lemma c3:((((((((((J (N 0x76065e61f7226a16e35ce4cc48d59050f5516da75b5545d52c81c62c9142040143) ov dd ai ag)&&(J (N 0x6107047566a264a6dc00e6c21546e00480da78d0c18d36df6c785960045261e6063d874576374b55d8436c9) sv rc ai ak))&&(J (N 0x76061e69f6627216e344e44d45044f5da4985194dc59b55d5945535d65d52c82c72ca2c9142141144143) ow fc ai ag))&&(J (N 0x76065e69f7226216e344e34c44d44f6da6d875975b5d44d25d35d52c81c62c72c9142040141143) ab5 dd ai ag))&&((((J (N 0x66071e69f6e262176334e40c3d06d86dc4d45925561c828624a0421000c4) ac4 dd ai ag)&&(J (N 0x3e031e41f3a236146334e3d055a49859951c4db5dd4d455624828724a0c21010c4) se jw X X))&&(J (N kn) it se X X))&&(J (N 0x81e81f8a15064874c85cb58954a4d251308008110338c38d40f69869971b) fg it X X)))&&((((J (N 0x1571160130940d205579f85e1872460c10c06196d830d3cc) jj fg X X)&&(J (N 0x70a68864760674b6c9) fy jj X X))&&(J (N 0x7cd4d978e32049a6140021888d04625dc7561442ca44f8e175b5d51432c98d15dd) vw fy X X))&&(J (N 0x6406016826c37047456066476886c970a74b4cc48d50e54f5905d16587de) ox vw X X)))&&((((J (N 0x32039e41f3624613e360e68c70d65074f6d149a5185994dc5db55d1882872c9002101143) fr ig X X)&&(J (N kn) pv fr X X))&&(J (N 0x51620a08482239069c) ss pv X X))&&(J (N 0x81e8635064c748854b5c958a0800c538c3d16986dd) js dq ag ag)))&&(((((((J (N 0x8626dc24a3d05560c4) fq ee ag ag)&&(J (N 0x66075e61f7226a16e360e6cc74d71064f69175a7586d975b1d42d21932962152571882462c72c9042140141143) 654473664 iy ai ag))&&(J (N 0x46039e35f3224213e33ce44c3d044f2da2181d919c29b25d2542d21d32161952972882462ca2c9142140144143) kd gh ao ai))&&(J (N 0xc024c3c685e5526d808421038a82251669c2d11cd) ab0 fr az ax))&&((((J (N 0xc024c3c655e8526d808421038a52281669c2d15e31cd4df) xm fr az ax)&&(J (N 0x4e051e49f5a25615e334e34c49a4d851959c55b5dd1d42121932962552d71c81c6042040) du fb ah ag))&&(J (N 0x8d78967938147d285518700161930d) du du ag ah))&&(J (N 0x25e6df8605630e13e21c66476c84cb04934a4d27535541554566406016027456433046cc68d64e75160f650698719) 704645760 du aF ag)))&&((((J (N oi) je fb ag ag)&&(J (N 0x7226df6a162065e76341c3d939b31a35845d24720918830d30f30e5535154940c1083002) ac3 je ai ag))&&(bs.all (fun a=>aF.contains a)))&&(bs.all (fun a=>ai.contains a))))&&((((J (N 0x32041e35f4623a13e340e44c3d044f19a2981d92dc21b25d2942d21d32561952172c82462ca2c9002100144143) ja ou az bs)&&(J (N 0x42239f3613e031e46359c5194db55a4985dd40a3c738934830644b59054d50f4ce48c5d1553515081083) ga ew X X))&&(J (N kn) gb ga X X))&&(J (N oj) fz dh X X))))&&(((((((J (N 0x30634738844b3c940a3003413824453c3404) lg ml X X)&&(J (N 0xc00cc10615e05209884314f8898e17d581b7c405058a5e24d651c8d104b35739d80280e5086543417cd4c7) uc lg X X))&&(J (N gu) xw uc X X))&&(J (N km) jl dh ah ah))&&((((J (N 0x16312205f0a001e0e1) wl du ah ah)&&(J (N 0x4d62e31e229f22019e26114b04a1070880060c904465c350) 4457553 du ah ah))&&(J (N km) yu du ah ah))&&(J (N 0x1d330e7a061a1940024883107a261c49600418a3cc85e6d82520c05462d7) dh ja aN az)))&&((((aN.all (fun a=>ah.contains a))&&(ah.all (fun a=>a==ck||aN.contains a)))&&([ck].all (fun r=>(ck::[]).contains r)))&&(J (N gf) et ds ag ah)))&&((((J (N 0x6a221f3a151e0a36dc2593db39a5580dd24a3494c604b3d058c1115560170c4) kl et ap ag)&&(J (N fl) 15036056462 kl ao ap))&&(J (N 0x84078c8c681e7d289884f1490a105511b89074a6a265608581180b3a335769d8081d47cd7c7) el jv ag al))&&(J (N 0x5975164941230a205f02015e0e170b68a6476087466c908500469d61c41139030e) wm du ah ah))))&&(((((((J (N 0x7a000e08c04d1100cf15161a0940120531160d515700808604710a0c914b) ly nd X X)&&(J (N 0x80d7998538818c750e86049a5545825c855086231c3d654444a48c6d26c07460d51495d1157) sg ly X X))&&(J (N 0x7d74d61d36540523557e22df76015e4611ca70810640974564470168268038361a31b35030e) 8915106 sg X X))&&(J (N 0x8978d67938147d285572376261f6a065e6e128b1877057446016826406c341130d) ds su ag ah))&&((((J (N 0x7a089f60e68c70d6506cf75149a5185994dc55b5dd494593188287002101) ix fc ag ag)&&(J (N 0x7a061a18830e494002) iw ee ag ag))&&(J (N 0x2971d62d31942122558a37e27a01cb1ca10504400271d65c61a41135030e) oa dg X X))&&(J (N 0x74b70a6476886066c97457046416826006c3) ll pl X X)))&&((((J (N 0x52051e21f6a23a10a358e68c28d71070f11149a51819951c49b01d4d42121d31962950572882470cb0420400c10c4) py ll X X)&&(J (N 0x11309f0d900714d5941025a055a4885ce89210059e8585868cc71572170974f2962d02d72e3) ug py X X))&&(J (N 0xcc14611e05209810384f8c98a17d581b1448d02ca2e21d621c2d135739d0427ce3481e04d44da1cd7c7653) sh ug X X))&&(J (N 0x26019e21f1e22a12e33ce3cd3d029a19825921c1db2dd0d40120930561151571c828724a1020c1) yy fb ao ag)))&&((((J (N 0x1a01de21f2a22612e330e34c1da21819929c25b2dd0140520931160d5157042040) s9 gq ao ag)&&(az.all (fun a=>ao.contains a)))&&(J (N 0x1e229f2211a025e2e365c69b61a4ca5875094885465cb35038f30e0561130950140d2157083002) fz gl aN az))&&(J (N 0x21a1981d929c25b2dd) lu fb ag ag))))=true:=by decide +kernel
lemma a8:((((((((((J (N 0x5204de49f5a25615e334c6581c6040) dp dp ah ag)&&(J (N oj) 5506368 sg X X))&&(bh.all (fun a=>ah.contains a)))&&(bh.all (fun a=>an.contains a)))&&((((J (N oj) fz dh ah ah)&&(J (N 0x5045854815c04c35428168977938d27d58547e286381e21c29d1992d81db25a24a20b20724639039130d38c38f) te wo ah aq))&&(ah.all (fun a=>a==ch||bh.contains a)))&&([ck,ch].all (fun r=>(ch::[ck]).contains r))))&&((((J (N 0x1e04de05f36206166320e50c08d2101cf69125a5580d91dc05b05d19401319601501728810708910b102141) zl ev al ah)&&(J (N 0x78c84f8908d180e7cd) ds zl al al))&&(bk.all (fun a=>ag.contains a)))&&(bk.all (fun a=>al.contains a))))&&((((J (N 0x34064c1c64de0527d86437cf1c90613554db4047105a27167c54d11cb36365705d4c204e1c86607d435a) fy jv an al)&&(J (N 0x30e7a061a494002188) jk fy an an))&&(bo.all (fun a=>ag.contains a)))&&(bo.all (fun a=>an.contains a))))&&(((((((J (N 0x59e29f1208a34217224c604828b34964a01459731561610538368460c64d68e71170f75071b) um dq ak ag)&&(J (N 0x12041e89f5a27212a304e34c58d4d064f1d109a05811951c09b21d0145920551970c810600704a08908b142) si dd ak ag))&&(J (N 0x3a031e35f4223e1463) jv el aj ag))&&(J (N 0x41f3993133c14473ce12009a0140c214811c7968448ca0185405c60db74915d) 4526097 s7 aj an))&&((((ax.all (fun a=>aj.contains a))&&(J (N 0x31e42246335f3e13a0) fp ju bn ax))&&(bn.all (fun a=>ag.contains a)))&&(bn.all (fun a=>ak.contains a))))&&((((ag.all (fun a=>a==cp||bn.contains a))&&([ck,ch,cp].all (fun r=>(cp::[ck,ch]).contains r)))&&(ag.all (fun a=>a==ch||bo.contains a)))&&(ag.all (fun a=>a==ck||bk.contains a))))&&((((J (N 0x3e025e55f8626e10e344e2cc5cd0d074f1510da2985996dc11d1542121531160d50970881c61470ca10904b042140) ir dv aF ag)&&(J (N 0x1d31940027a061a48830e2951038a171b58940f2d7) ir ir ak aF))&&(J (N 0x2901841d62e220a25c24e6026547606886da1cd4815df64755918c15e6060d86d10c55576e324b3dd24f6e1) 41449687462 ir ao ak))&&(J (N 0x75e61f6606a36e172214600704808b0c910a6927536146576d571608014164c68d74e6116cf710) 587345955 ew ai ag))))&&(((((((J (N 0x72065e61f6a26e176368e60c64d7106cf75171a6581140520130960d515708800604710a0c914b102040) 117469191 el ai ag)&&(J (N 0x66061e69f7226e176334e05a01809911c0db15d0540120931160d515708800604710a0c914b042) ac5 fc ai ag))&&(J (N kt) vg dp ai ag))&&(J (N 0x66061e69f7226e176368e60c64d7106cf75105a01809911c0db15d4d408800604710a0c914b042) 102236166 fb ai ag))&&((((J (N 0x1171560130940520d516312205f0a001e0e128b18710500171d61941130d) rh dh X X)&&(J (N 0x5d27461402de8cc45864765f64d44b7636c96e16cf70a7227106886a068e) ab6 rh X X))&&(J (N 0x5a071e89f4221212a35ce74c28d45014f2d149a71975c01b19d5935d609521708800610714a0c90cb0c1144) cv pw al ai))&&(J (N 0x8038c50681e21269854958a5cb4c7) cv cv ap al)))&&((((J (N 0x3043d636244a39c44e1822541e02c82da30d0010d301f14719944c6006d219e7462d87458572e36c36e16c9) ky cv ao ap)&&(J (N 0x49762372265f6a075e6e174b70a6476886066c96057046416827406c3311) va dg ah ah))&&(J (N 0x55276372265f6a06de6212467457046416826006c36d83cc) wp gk ah ah))&&(J (N 0x4d75134945521e32a221f1a025e2e164b70a6876086c67496057046c17426406836dd6d96da6d835138d30e3cc) ot gk ah ah)))&&((((J (N 0x2e32a21df22019e261) s3 dg ah ah)&&(J (N 0x28058c88611e4127181c34cf7c906135565b7c435004a1e24d665c2c55d18cb1c234e7c80604d465a7c14cd7c7) pu ga X X))&&(J (N 0x39008451682220a69c) vp pu X X))&&(J (N 0x4c04815025435845c51c664c60d68e6cf7107517de) vr vp X X))))&&(((((((J (N uw) vl vr X X)&&(J (N 0x5174964934946a362271f66075e6e108b00a1070481460c96457446017026806c361d65c69961a39131030d30e) sq dp ah ah))&&(J (N 0x5165132e322229f1e019e26114b08a1070480060c969c69939038d) vy dp ah ah))&&(J (N 0x29258610089e40c7181d32d75952891038a140f71b296214) mq rh X X))&&((((J (N 0x4904c452254a5dc30e3424943203c845a00d01f0c715918c0c05523de2462d82d12e36cb261) mv wk X X)&&(J (N og) so ev an ah))&&([ch].all (fun r=>(ch::[]).contains r)))&&(J (N 0x29711389471241522309f69e3a114774644964034331b) eo eo ak ah)))&&((((J (N 0x2901c42561a220a2dc20e3423d432045a1cd0d301f15924c0c055255e3c65d82d16d76e3855) 783813550 eo ao ak)&&(J (N 0x81e21f5200a33a16a250650748800b30960a51305735565608008144374438c38d6d0698699) jd ml X X))&&(J (N 0x7cd05f1d384e0e06da2543c25488901222960cc3de6d85528402462558d11632d7) 15267267470 jd X X))&&(J (N 0x85f86268e60c6cd65070f75121a1982591dc29b2dd2141921d32962552d724724a0c10c4) jq fc ag ag)))&&((((J (N 0x85f41c3d935b39a31845d2475530c1) gp jq ag ag)&&(J (N 0x19e2df2601e32212a26067476c864b68970a5d35541410c260c74d6ce65168f710) 43620764160 gp ao ag))&&(J (N 0x19e2df1e02232612a200614704808b0c910a5d35d43004413423853c340444d44e75975a) pe gp ao ag))&&(J (N 0x1e019e21f2a22612e334e21a1981d929c25b2dd4d41c8042) lu fb ao ag))))=true:=by decide +kernel
lemma c2:((((((((((J (N 0x2a21df22126019e2e369b58a4c75095484865cb5904cd50f54e48c5d1083) 204473088 jq ao ag)&&(J (N 0x19e21f2602e31e12a24865075485cb4c958a0810c238d3ce6996da) 11537152 dq ao ag))&&(J (N 0x2a221f1e11a025e2e359c5194db49a5585dd10a0870490080c614b1100cd00f04e08c151493515) 3146508 je ao ag))&&(J (N 0x1e019e21f2a22612e320e18c1cd29024f2d105a01809911c0db15d4d41c8) 1573254 fb ao ag))&&((((J (N 0x5522460c085e3cc6d8) wc rh X X)&&(J (N 0x3c00cc84625e6d255838308f80922169551b38409080a22269651c08539120b82351769d34204e7c81e06544da) vo ga X X))&&(ao.all (fun a=>a==cs||az.contains a)))&&([ch,cs,co,ci].all (fun r=>(cs::[ch,co,ci]).contains r))))&&((((ao.all (fun a=>a==ch||au.contains a))&&([ch,co,ci].all (fun r=>(ch::[co,ci]).contains r)))&&(ao.all (fun a=>a==co||bc.contains a)))&&([co,ci].all (fun r=>(co::[ci]).contains r))))&&((((ao.all (fun a=>a==ci||bx.contains a))&&([ci].all (fun r=>(ci::[]).contains r)))&&(d8 ej 11 14 bc))&&(J (N 0x8178d67938948527d56a376261f7206de66120b20a1872467457046416826006c369d69c6196d839139030d3cc) 1835463 ka bj bi)))&&(((((((J (N 0x8978d67938148527d572376261f6a06de66128b1872467057446416826006c36196d841130d3cc) vy ka bj bi)&&(J (N 0x1977966130143152a371f1204211cb70a64704860634904568138365d45b351) pk yo al ah))&&(J (N 0x7a031e49f6221a102348e34c4cd6501cf05161a65859929b11d4d42150971881c60cb002040) ic ei al ag))&&(J (N kn) fz ic al al))&&((((J (N 0x1570d611301405209586285f7a085e14b08a0c70481060094453c440130234038345d35c3193da39841b) fo ib X X)&&(J (N 0x18018c24324f1c405034a7e24d665c3451d104b7e34d765d04234e1c87e04d465a1c11cd) lp fo X X))&&(J (N 0x48118278330460550780938a68b58d88f7117d56578db) sj lp X X))&&(J (N 0x1d31d91940027a049a60830e6121982951038a159b70940f71629c2d72dd) yl sj X X)))&&((((J (N 0x42239f3613e031e46359c5194db55a4985dd10a0870490c800614b3cd38f5535150c1083) 1331205 je aj ag)&&(J (N 0x52009e51f3a26a122348e00c08d01060f19155a0d85590dc25d4d40520961d71c814614a100) 6029335 td al aj))&&(bj.all (fun a=>al.contains a)))&&(J (N 0x42239f3613203de46341c31939b3da35845d58a5074c94885465cb3cd30f30e1160930550140d21570c1003002) zo gl aN az)))&&((((J (N 0x42235f3a13203de46369b61a58a4c75094885465cb5904cd48f54e50c5d11160530950140d2157003002) gg gl aN az)&&(J (N 0x3e241f36132039e46335c3d941b39a31845d54a5874c94885065cb30e0d6113055014092157002) tf gl aN az))&&(J (N dt) kl ev ao ah))&&(J (N 0x72269f62166075e6e375b75810a0870090481460cb11004d14f08e0cc0115134955d2081) ab4 kl aq ao))))&&(((((((bj.all (fun a=>aq.contains a))&&(J (N 0x59f72112041e2a359c4d94db05a3581dd58a5474c90c83c64cb5905cd54f14e44c4d11165130550941520d7141002) 7518056903 aa7 bg bj))&&(J (N 0x4d646336241f3a031e3e114b04a1070880060c94454043413823003c345d41c35939a3183db350) pu dh ah ah))&&(J (N 0x51e49f4e05e35615a208600704814b0c910a4d251304008168c60d64e7516cf710658699) vp ew ah ag))&&((((J (N 0x52059e49f4e25615e368e70c60d6506cf7516587194d2593286287100101) ic ei ah ag)&&(J (N s6) gg ei ah ag))&&(J (N 0x78d61f31901348118780e6a009489072211660c61e84f6e10d58d1763157) zk wn al an))&&(J (N 0x54058c5c651e4d810f1490a105b44a3a235c2231dd7da) 18258137088 zk ah al)))&&((((J (N 0x12059e41f7212a304e4cc64f1d10da55825d014197148) lk lk al ah)&&(J (N 0x1c064c4c605e7d23582436cf5495614c43507ca1e205665c7c565104b4e31d735d04234e1c87e04d465a1c164d4c74df) et zl an al))&&(J (N 0x60d49f31979300118768e5207105a26cf5617515e3) il et al an))&&(J (N 0x7a085f60e68c6cd71064f7514945531882470020c1) ij dd X X)))&&((((J (N 0x3a031e45f3624213e33cd45075975c75b5d35d65d508800614704a1090cb0c1144) 822284337 jc ay bc)&&(J (N 0x7a08df8e28e130e44d45044f61a75975c75b4945d35d65d500808614704a1090cb0c1144) 56706990132 jc ay bc))&&(J (N 0x9e69f3a252122310c70d58f2910584db1dd0d2257146) 24696157655 wy bg ay))&&(J (N 0x6a069e21f5223a10a370e50c28d59058f11165a2181d94dc29b05d2944d22535560d71c624a00b0420400c4) 7516221888 jc bg bc))))&&(((((((J (N 0x9e21f6a23a152368e10c28d71070f59121a0581d91dc29b4dd2140d22532961d51d708800600704a1090cb1400c1) 29127 jc bg bc)&&(bg.all (fun a=>al.contains a)))&&(bg.all (fun a=>aj.contains a)))&&(J (N 0x5204de49f5a25615e334c51a4984d959c55b5dd0940520131160d515708800604710a0c914b040) nf gq ah ag))&&((((J (N dt) 16106128335 pk au bh)&&(J (N 0x2019e19f3226214a304e1cc18d19064f4d111a2981d919c19b59d0942120130561150971482c614700a04908b0c2040144) 975 td an aj))&&(J (N 0x7a085f86260e68c6cd65070f7517196dc1942122531d62952d728724a0020c10c4) jp el ag ag))&&(J (N 0x5a25df4a14e051e56375961b75a75810a1470090480860cb59054d50f5ce4cc4911160d3095154052017) rt ln ah ag)))&&((((J (N 0x89729629311441271586326271f0e03de6e16cb6ca2471484467493c544440100230060371d6d941a3583513d030e) fo rt ak ah)&&(J (N 0x181801927e235005c1c46564ca7e33511dd4c505764b4d94c11d30db24325509a202214) 11995755200 fo an ak))&&(J (N 0x49800c4d904d51a08e5dd15155b0cf59c110) lp 11995755200 an an))&&(J (N 0x5a011e29f42242172354e0cc24d3d06d15da1582d96dc4d40521d32562952d70480060070ca10914b0020c4) nx jn bR au)))&&((((J (N s6) il et ah ag)&&(J (N 0x46342235f3a031e3e14454043413823003c345d41c35939a3183db) tf dh ah ah))&&(J (N 0x4e051e49f5a25615e348e4cc50d59054f5d151a4984d959c55b5dd1d42121932962552d71881c6042040) zo ei ah ag))&&(J (N 0x5204de49f5a25615e368e64c60d7106cf75151a4984d959c55b5dd1c6040) 3222024192 gq ah ag))))=true:=by decide +kernel
lemma c6:((((((((((J (N 0x40d41f3193d338144758e3e049a5545425c889079c8563c48ca78c6d26c07460d51498d1157) 1863680 ly X X)&&(J (N 0x1e04de36266106328e58c70f11125a5580dd19401708b) kk kk bk bh))&&(J (N 0x78684988a8cb04234e7c81e04d465a) tf ic al al))&&(al.all (fun a=>a==cg||bk.contains a)))&&(((([63,4032,dm,cn,cg].all (fun r=>(cg::[63,4032,dm,cn]).contains r))&&(al.all (fun a=>a==4032||bR.contains a)))&&([63,4032,dm,cn].all (fun r=>(4032::[63,dm,cn]).contains r)))&&(al.all (fun a=>a==dm||bg.contains a))))&&(((([63,dm,cn].all (fun r=>(dm::[63,cn]).contains r))&&(al.all (fun a=>a==cn||aN.contains a)))&&([63,cn].all (fun r=>(cn::[63]).contains r)))&&(al.all (fun a=>a==63||bj.contains a))))&&(((([63].all (fun r=>(63::[]).contains r))&&(d8 dr 11 14 bR))&&(bR.all (fun a=>al.contains a)))&&(J (N 0x89e89f8e28e150e58c48d5d04cf55151a5d859955c49b4dd5525d35d65d52862872ca2c9100101144143) 954433536 fr aw ax)))&&(((((((J (N 0x7a08e28e148e50c4cd5d058f55151a4984d955c5db59d4941882ca2c9002144143) vd fr aw ax)&&(J (N 0x14074c4462de5d28d81438cf7494615d52db71070a7222d18cb76304264e3481e04d47da7cd647) ma jv ar al))&&(J (N 0x32039e41f3e236146360e68c70d6d064f75161a49459355618828724a0021010c4) sy dd aj ag))&&(J (N 0x7a085f8e28e148e50c54d5d058f4d151a4985994dc5db55d4945d35565d51882472ca2c90020c1144143) 64440483840 li aw ax))&&((((J (N 0x52049e55f4e25e15a368e60c6cd65074f71151a4985d955c59b4dd24724a2c90c10c4143) ab1 dd ah ag)&&(J (N 0x14074c4462de5d28d81438cf7494615d52db71070a7222d18cb76368e6886a064d64765f) 886046720 zk ar al))&&(J (N po) pd fc ag ag))&&(J (N 0x5a051e49f4e25615e34ce58c50d49054f5d171a7187192942121931d62552d7102100101) 52357693440 ua ah ag)))&&((((J (N 0x5575526e372265f6a075e62160b70a6476886c67497457046416826006c36dd6d83d13cc) wj dg ah ah)&&(J (N 0x5e255f5a15204de4a345c3d941b39a35831d48a5875c95085464cb31030d44f44c4d65d34955d21440c1143140) vz ee ah ag))&&(J (N 0x3e039e41f3223614636ce68c70d61064f75155a51859949c4db5dd49459255355624824628724a0c20c01010c4) 409042944 fc aj ag))&&(J (N 0x4cd5d058f54e50c4916537567156d469261769c61b75a7581441431421408e28e18e08de2ca2c92c82c6) sr 409042944 ah aj)))&&((((J (N 0x7a08628e160e68c64d6d074f71149a5184d955c5db59d1942121d32562d529724a2c90020c4143) fv ti cd aw)&&(d8 fv 10 14 cd))&&(d8 ej 11 14 az))&&(d8 jn 10 14 au))))&&(((((((d8 ej 11 14 ao)&&(J (N 0x1e025e2df2221a12a32ce18c28d1d024f21129a2582192dc19b1dd2141921d32962552d70480c614708a00910b142101) ka dp be au))&&(J (N 0x4e01de05f06236166348e18c00d1d018f6115da2d815915c2db21209309621508828610704a10914b1000c1) 40812153254 pi be bi))&&(J (N 0x4e065e05f0623611e348e60c00d65060f19159a71811905c11b29d59209309609521728614714a1491000c1) ty ev be au))&&((((J (N 0x51e69f3a22210a350e48c60d49018f01109a5d875901c2db15d59201329511708800614710a14904b100143) vf jc au bc)&&(J (N 0x3a069e09f3a222152330e60c00d69018f49171811929b59d1942920d32162552572882861472c9002100143) 954433592 im be au))&&(J (N ux) 61083749944 wv be be))&&(J (N 0x66075e6df6a26217236ce70c60d65074f69161a7596dc1d42d22532161952970481460c708a00910b0021410c4) ka dp bq au)))&&((((J (N 0x4e051e55f4a25a15e354e4cc58d51048f5d159a5584994dc51b5dd1d42122531962952d70480860c700a10914b0420400c10c4) rv dp bq au)&&(J (N 0x6a021e09f6a23a152360e18c00d21018f49171a29811921b59d5942d21532d52460c71020c0) ng im bq au))&&(J (N 0x4e065e05f0623611e348e60c00d65060f19155a6d80d901c25d55209309621708800610704a0c904b0c0141) 15270936590 pi bq bi))&&(J (N 0x66075e71f6a26216e370e6cc68d65074f6114d45d25935d504814610708a0090cb1020c0101143) sq dp ay au)))&&((((J (N 0x6a051e09f6a23a122360e48c00d51048f1916da5580d955c49b25d2545d21532161952d71881072ca0c21400c4143) ng im ay au)&&(J (N 0xcc14611e05209844942135539b1444502ca2e21d621c8cb7d781d04234e7c81e04d44da653) wr rr aq al))&&(J (N 0x8623d06dc2141921d32562952d70c4) wt wr aq aq))&&(J (N 0x7a089e85f8e260e70c6cd75064f69101a1180d915c05b09d1540920d30160551171882862472ca) vo ou bl bs))))&&(((((((J (N oh) 6923904 ou ca bs)&&(J (N 0x85f68e60c6cd71064f7510940120d3116055157247) 28353496730 ji bl ca))&&(J (N 0x1d91d321a21429c29619819225b2552dd2d7) jj fy an an))&&(J (N 0x1e07de05f3626614e318e04c00d05060f49121a1d809919c21b51d2540920d31d621521728800610704a00910b1020c0141) 1950 zp an ag))&&((((J (N 0x12009e05f0220e116300e10c04d0900cf15171a7180940120531160d5157288286102100) 19629343890 zq aq ag)&&(bl.all (fun a=>an.contains a)))&&(bl.all (fun a=>aq.contains a)))&&(J (N we) 58888031670 yb bl bl)))&&((((J (N kt) vg dp bu au)&&(J (N 0x1e025e21f1a22a12e320e28c1cd25018f2d11da19821929c25b2dd4d45525560480c608700a10914b0421000c4) rv dp bu au))&&(J (N 0x62001f3224a11a364e00c04d0504cf1d16da4980d94dc55b25d2541921531d65d52d72c80870ca142101143) 47982840620 im bu au))&&(J (N 0x19e21f1e02632e12a20060870480cb14910a5135570810c538d3d16996dd) wd kl aq ao)))&&((((J (N 0xc01022462883cc40e5525946d871a85e8a0) 15208122 wd aq aq)&&(J (N 0x7226df6a166075e62369969b10a0c708904814600b3cd38f44c1160930550d4012157140) vc kl aq ao))&&(J (N 0x12015e05f0a20210e308e0cc04d11014f01129a2d81d921c19b25d5945d25d52462c9102) so et aq ag))&&(J (N 0x1200de05f0a202116308e00c04d1100cf15171a6d85945522882461020c0) vk et aq ag))))=true:=by decide +kernel
lemma d0:((((((((((J (N 0x74b70a6476886066c9) ui ib X X)&&(J (N 0x1571160d309405201585f85e2472460010c06d96d83cd3cc) rz ib X X))&&(J (N 0x571161530940120d57e364b70a7476886066c9351) xf ib X X))&&(J (N 0x5d25865c04de50c5581531075c15df08d0d92d728b58512321125d1158895832a180f29b89670a6902146886826a0) ng mv X X))&&((((J (N 0x5d25864c055e50c5d81531070df08d1598d788b0c586381155d8952891032a120f59b89670a6908146886a0) 53448278065 mv X X)&&(J (N 0x65f1d949400262019a78830e5d214075e2d88c644c59510372129b88940f5d61448e275c2ca4502e32dd) 749734700 53448278065 X X))&&(aq.all (fun a=>a==cs||bu.contains a)))&&([ch,cs,co,cp,ci].all (fun r=>(cs::[ch,co,cp,ci]).contains r))))&&((((aq.all (fun a=>a==ch||bl.contains a))&&([ch,co,cp,ci].all (fun r=>(ch::[co,cp,ci]).contains r)))&&(aq.all (fun a=>a==cp||ay.contains a)))&&([co,cp,ci].all (fun r=>(cp::[co,ci]).contains r))))&&((((aq.all (fun a=>a==co||bq.contains a))&&(aq.all (fun a=>a==ci||be.contains a)))&&(d8 dj 12 14 be))&&(be.all (fun a=>aq.contains a))))&&(((((((d8 dj 12 14 bq)&&(bq.all (fun a=>aq.contains a)))&&(d8 dr 11 14 bj))&&(d8 sx 10 14 ay))&&((((d8 dj 12 14 bu)&&(bu.all (fun a=>aq.contains a)))&&(d8 dj 12 14 bl))&&(d8 dj 12 14 aq)))&&((((d8 ti 10 14 aw)&&(J (N 0x7177566536946d261542346235f3a03de32128b2461050c0) 704817834 ds ai ah))&&(J (N 0x7177566536946126d542346235f3a031e3e128b105) ab7 ds ai ah))&&(J (N 0x52059e49f5624e15e340c40d3d051a5585994dc49b5dd2142921932561d52d71001010c4) it el ah ag)))&&((((J (N km) oe it ah ah)&&(J (N 0x55216312205f0a00de0212466d83cc) 2622090 du ah ah))&&(J (N km) zd gk ah ah))&&(J (N 0x4d65522e31e229f22025e1a114b04a1070880c60090440c065c6d83503cc) 6293016 du ah ah))))&&(((((((J (N 0x55755355486385f86024b2472480c50c10c26dd6d96da3d13cd3ce) iu dg ah ah)&&(J (N 0x4e051e55f5a24a15e354e4cc48d59050f5d149a55851959c4db5dd1c81c62470420400c1) js dd ah ag))&&(J (N wf) 46892321515 ph ai ah))&&(J (N 0x7226df6a176065e62341c3d939b45a35831d2472092c82c644d30f44e44c5535155d45d20c1083142140) ou ew ai ag))&&((((J (N 0x85f2475530c160c6cd68e75164f710) iz jp ag ag)&&(J (N gm) 44711283264 iz ai ag))&&(J (N gm) gz ew ai ag))&&(J (N 0x72261f6e176065e6a340a3073c944834638b4935d4001142) xr iz ai ag)))&&((((J (N 0x6a065e61f6e272176350e4cc48d55058f5d11c624a0400c4) ms el ai ag)&&(J (N 0x8df44d7595d308800614710a0c904b) rp la ai ai))&&(J (N 0x7226df6616a075e62341c3d935b39a45831d10a0c704908814600b3cd44c1160530d50940121570c1140) 671252520 je ai ag))&&(J (N 0x76069e61f6627216e36ce74c68d61064f71171a6d87591540920130561150d70c814608700a04910b1020c0141) 553783329 fb ai ag)))&&((((J (N oh) uf np ah ai)&&(d8 uf 11 14 ca))&&(ca.all (fun a=>ah.contains a)))&&(d8 dr 11 14 aN))))&&(((((((aN.all (fun a=>al.contains a))&&(J (N 0x3a03de31f42236146368e6cc60d71064f7510940d20131160551572462470400c1) dv sx ce ay))&&(d8 dv 10 14 ce))&&(J (N 0x1422c844e6126537546d57166978e0) gh gh bv aw))&&((((J (N 0x4064c1c64de7d23586cf5617105a27515e368e520) nc nc bp bz)&&(J (N 0x2d01c41962a224a21c44e3423142e03c845a8cd7c179325f8472d974c2c06123de6c64581512452d78630cb85d0cf2556e1) fx ju bx ax))&&(J (N 0x76065e61f7226e16a344e34c5d44d22c81c6142040) fx fx az bx))&&(J (N 0xc03cc24655e8526d808439020a52281669c0453511cb4e37d765d) ig fr bd ax)))&&((((J (N 0x8439020a82251669c) mw fr bd ax)&&(J (N 0x10028c40659e89271824f5610441d034a4e27d665c2d15e320e5201cd4df) fm ke bd az))&&(J (N 0x8e28e145044f51a4984d95dc59b55d5565d52ca2c9144143) lf el ag ag))&&(J (N 0x8d77967d381489285518a00461c310) dg dg ag ah)))&&((((J (N 0x81e5064c74885cb54958a08038c698) gi dq ag ag)&&(J (N 0x7a08df8e28e148e50c5cd4d058f55161a75975c75b5535d61882c72ca2c9002141144143) ns fc ag ag))&&(J (N 0x7a089f8e160e68c70d65074f6d14945935d51882872c9002101143) rm dd ag ag))&&(J (N 0x5a041e89f2a27211235ce44c10d2d074f15151a5d859921c51b09d4941522d31965d50172c810628710904b002143) kx dd X X))))=true:=by decide +kernel
lemma c5:((((((((((J (N 0x2603de55f6e20e10e318e48d61000f01121a19851921c09b25d1d41d605505728810908b143) jo ex aF ag)&&(J (N 0x78c48608380f5093a121569b89058a8d15cb7cd4c7) ie jo ap aF))&&(J (N 0x443501ca7e24d665c0453511cb7e34d765d) fj lg X X))&&(J (N 0x8627a06dc61a24a1883d030e5564940c4002) ij ee ag ag))&&((((J (N 0x40a3473c938830644b) jb jq ag ag)&&(J (N 0x3908045160a220a69c7c17808c5843) gg pu X X))&&(bw.all (fun a=>ag.contains a)))&&(bw.all (fun a=>aF.contains a))))&&((((J (N 0x2d68d37541524551e266005e36114b18a04760800630900470240361c39b310) mo ie an ag)&&([ch,co].all (fun r=>(ch::[co]).contains r)))&&(ag.all (fun a=>a==co||bw.contains a)))&&([co].all (fun r=>(co::[]).contains r))))&&((((J (N 0x51e39f2226a10a34cc1d064f05155825c0dd19601710b) dw dw ap ag)&&(J (N we) lj nj ag ag))&&(J (N 0x6604de35f3621e106370e58c40d28f1116da5582991dc25b0dd2542521d329621509724628700b0c20c0101) 27924209664 mm X X))&&(J (N 0x8df8e244d45051a4985d94dc55b59d5935d608800614704a0c910b101144) xn ji ag ag)))&&(((((((J (N 0x8df8e244d45075975c5d35d62c72ca141144) kz dd ag ag)&&(J (N 0x8628df8de6dc75975824a2c72c63d044d44c5565d35d20c4141140) tu ee ag ag))&&(J (N 0x81e8df08614700804b0c910a6927536146576d571660c64d68e7516cf710698759) xz du ag ag))&&(J (N 0x7176567536946126d58a37e210b04a1470880060c96457447016826006c371d65c411350) xo lj ag ag))&&((((J (N 0x72269f6e166075e62310a0870c904814600b11004d0cf08e00c1511160930d5054152017) xx ew X X)&&(J (N 0x4e065e35f3621e10635ce74c44d0502cf15155a6d82d91dc25b0dd5525d35d62150972460c72ca00b0c0144) tx mm X X))&&(J (N 0x4a051e59f4e25e156350e48c4cd59054f5d149a5185994dc5db55d1882872c9002101143) ig fr bo ax))&&(J (N 0x29789641389411271522382239f09e6a124b68a3c77080c66c93c538434140234064365d41c31939a35835b3513cc) gh gx ap ag)))&&((((J (N 0x3cc85e6d85520c0246) vb gh ap ap)&&(J (N 0x6a239f22152051e0a36dc3d925b55a2180dd20a30718948850600b51050d48f58e54c1114965130570c40c1003002) ga ew ap ag))&&(J (N 0x51e39f0a32216a25463c70cb6ca313017616441744650) jp jp ap ag))&&(J (N 0x8050c38681e21269810358f4098a129571b29058a5d15cb20e5084cd4c7) gb ic ap al)))&&((((J (N 0x51e21f0a33a16a25462473880cb3c96ca5530173156163003c13823c53436443d17506d96dd) tv gp ap ag)&&(J (N 0x2103845160a280a69c80e2021cd1c11df18c18019e2d12c52e324f243261) mu rc ap ak))&&(J (N 0x2103848160a250a69c50e20221422018d30179301f48761948c18019219e2d12c58d72e324f243855261) dq rc ap ak))&&(J (N po) pc jw X X))))&&(((((((ap.all (fun a=>a==dm||bd.contains a))&&([4032,dm,cn,cm,cg].all (fun r=>(dm::[4032,cn,cm,cg]).contains r)))&&(ap.all (fun a=>a==4032||az.contains a)))&&([4032,cn,cm,cg].all (fun r=>(4032::[cn,cm,cg]).contains r)))&&((((ap.all (fun a=>a==cg||bp.contains a))&&([cn,cm,cg].all (fun r=>(cg::[cn,cm]).contains r)))&&(ap.all (fun a=>a==cn||bz.contains a)))&&([cn,cm].all (fun r=>(cn::[cm]).contains r))))&&((((ap.all (fun a=>a==cm||bv.contains a))&&([cm].all (fun r=>(cm::[]).contains r)))&&(d8 ed 12 14 bz))&&(bz.all (fun a=>ap.contains a))))&&((((d8 uf 11 14 bh)&&(d8 uf 11 14 ah))&&(d8 np 11 14 (B 2031)))&&((B 2031).all (fun a=>ai.contains a)))))&&(((((((d8 np 11 14 bs)&&(d8 np 11 14 cb))&&(cb.all (fun a=>ai.contains a)))&&(J (N 0x31e35f4633e151620a0843a281069c) dz gh bt bv))&&((((d8 dz 10 14 bt)&&(d8 gh 10 14 bv))&&(d8 np 11 14 bi))&&(J (N wg) ab3 ex aj ag)))&&((((J (N 0x14014114344630738834940a3cb74c60d68e64f7106d18d27938147d58968576586d975b85e8df) ro ab3 ai aj)&&(J (N 0x2d72961d325419221546342235f3e031e3a10c26da) jo ie aj ag))&&(J (N 0x401431441c62c92ca64c60d68e74f6d07117d27938148d585689771b75c8a18e2) pb jo ai aj))&&(J (N 0x59058472270a5ce4421547608c82da48d30101361f78719900c48019e6065513c50d76e384b25d) ru ie ar ap)))&&((((J (N 0x19e25f1e02a32212e22072486126d36547176957566006816c274564370460c64d68e7116cf7506d96da) fx ml X X)&&(J (N 0x7a061a58a4c75494885065cb5904cd54f50e48c5d1494002) ip fx X X))&&(J (N 0x5204de49f5a25e156368e64c60d71074f6d151a4984d959c55b5dd1c62c9040143) ov dd ah ag))&&(J (N 0x5204de49f5a25615e368e64c60d7106cf75121a1d819929c25b2dd1c6040) sp fc ah ag))))=true:=by decide +kernel
lemma b7:((((((((((J (N 0x52049e5df4e25a156320e18c2cd1d028f25175975c75b5535d62472ca141144143) px fc ah ag)&&(J (N 0x7c18027808438848c5) ei vr X X))&&(J (N my) gy dh X X))&&(J (N oi) ip fx aw bx))&&((((ah.all (fun a=>a==ci||aw.contains a))&&([ch,ci].all (fun r=>(ci::[ch]).contains r)))&&(J (N 0x401431443463073884493ca40b64c60d68e74f6d07117d27938148d58568976588a18e2) ru jo ai aj))&&(J (N my) gy dh ai ah)))&&((((J (N 0x6977566537146126d50a316205f12001e0e120b20a10508471d69c391390) et su ai ah)&&(J (N rd) tz iz ag ag))&&(J (N rd) ub jq ag ag))&&(J (N 0x3107840164a260a19c80281468844d8c11535df7472d94807925c58d78438556c9) nr jj X X)))&&((((J (N 0x38d69f8195132010873d06e285c5562440ca3cc85e6d85520c02466e12437632c5) iz fy X X)&&(J (N 0x72261f6a176065e6e329c19921b2da1d825d18730d38f44e4935155d4001083142) 40349206848 iz X X))&&(J (N 0x52051e69f2223a10a348e50c60d19050f0115da0987592dc01b15d4d45d21531d60950571c81c62c72c910b040143) vf ll X X))&&(J (N 0x1a061f4a232102320e18c68d51020f0912da0187595dc09b15d1d40121531562d505728800604714a04910b042143) 596379840 ll X X)))&&(((((((J (N 0x1447567176536126d569472276365f61e6e16a02dc29d1d919825b21a450) 570427554 wo aq aq)&&(J (N 0x2c21852842432011c05c848b58a5495074c68da79d89c85b8197d84e05235a256149f5de5ce49159054f50d4cc4944d7) te 570427554 ao aq))&&(J (N 0x3e039e35f32242146340e3cc6da6d86dc55455255624824624a0c20c00c4) yz fc aj ag))&&(J (N 0x1cc20d2d128e25018f2002812c52421841c365e69f7637206e262128624728824a4d85195dd59a55c49b592553594556) sp yz ao aj))&&((((J (N oo) dd dd aj ag)&&(J (N 0x1cc20d2912ce25018f2002c12452821841c365e69f7237606e26212c62872486987596dd71a4d2513597594556) vh dd ao aj))&&(X.all (fun a=>a==4032||ao.contains a)))&&([4032,cn,cm,cg,ck,ch,cs,ci].all (fun r=>(4032::[cn,cm,cg,ck,ch,cs,ci]).contains r))))&&((((X.all (fun a=>a==cg||ag.contains a))&&([cn,cm,cg,ck,ch,cs,ci].all (fun r=>(cg::[cn,cm,ck,ch,cs,ci]).contains r)))&&(X.all (fun a=>a==cm||ai.contains a)))&&([cn,cm,ck,ch,cs,ci].all (fun r=>(cm::[cn,ck,ch,cs,ci]).contains r))))&&((((X.all (fun a=>a==cn||ah.contains a))&&([cn,ck,ch,cs,ci].all (fun r=>(cn::[ck,ch,cs,ci]).contains r)))&&(X.all (fun a=>a==cs||ap.contains a)))&&([ck,ch,cs,ci].all (fun r=>(cs::[ck,ch,ci]).contains r)))))&&(((((((X.all (fun a=>a==ck||al.contains a))&&([ck,ch,ci].all (fun r=>(ck::[ch,ci]).contains r)))&&(X.all (fun a=>a==ch||an.contains a)))&&([ch,ci].all (fun r=>(ch::[ci]).contains r)))&&((((X.all (fun a=>a==ci||ar.contains a))&&(J (N 0x4e065e05f3621e106350e68c08d51020f4d149a01949c19b01d59411329509708800614710a2c904b1020c1) fw cv X X))&&(J (N gu) ky fw X X))&&(J (N 0x4de49f5205e35615a21c604034c658) ja gb X X)))&&((((J (N 0x51682220a08469c390) 3933120 ad1 ah ah)&&(J (N 0x48155f5995075cd5d43023e041a38844e0de11830614c89b3c98cf40a75044b) zj ly X X))&&(J (N 0x18c24f08421038a82251669c08539120b82351769d20e1cd) 3408704 zj X X))&&(J (N dt) ir ir ao ah)))&&((((J (N 0x85e8e23cc45051a5584d95dc49b59d2462ca0c0144) 11182122 lw bf ax)&&(J (N 0x32041e39f4623613e318e28c20d2d01cf2512da2582991dc19b21d0141120931560550d71081460070ca08904b) ut ji aj ag))&&(J (N 0x8e075e2df4625e116314e68c20d15050f09175a19975c49b01d5d42535d60d72c82ca04b144) 12249984 ji ar ag))&&(J (N 0x8de2df1604635e17622c604834b4c964a4523530143174556161403853836843d16d07586dd) 141474 dq ar ag))))&&(((((((J (N 0x42239f4613603de32359c5195db4da55849d10a0871490480c600b30f44c4955d2003140) 11714604 jc aj ag)&&(J (N 0xc00c13c630738834940a44b34c3cd5525536d86d985e85f) vz mu aj ao))&&(bf.all (fun a=>aj.contains a)))&&(bf.all (fun a=>ar.contains a)))&&((((J (N 0x3a03de31f46236142368e6cc60d75064f71109a0d801915c05b11d0940d20131160551572462472ca0400c1144) iv ur bt bf)&&(J (N 0x2d72561d31942122958627a00c40026dc61a3d030e) pm iv bs bt))&&(J (N 0x5974d65135548a37e281f86010b04a0870c80061490450840c10c271d65c6996da41135038d3ce) iq it ah ah))&&(J (N 0x4e059e49f5225e156334e40c40d44f49a5185994dc55b5dd1d42921932162d5257042100101143) gw iy ah ag)))&&((((J (N 0x49e5df4e05235615a200614704808b0c910a0120931540570d51163004413423853c340438d44e75975a) ud gp ah ag)&&(J (N 0x8978167938d47d28557236a261f76065e6e128b20a1877457046016826406c371d69c41139030d) iv fd ag ah))&&(J (N 0x1a049f62232102324e54d6d00d129a59911d1d405708b) iv iv al ag))&&(cb.all (fun a=>al.contains a))))&&((((J (N gr) tr fd ao ah)&&(J (N 0x407c11c24c33446451c680750938a68b34c88d58f7117d27938147d58966176588d98db85f) pm tr ap ao))&&(bv.all (fun a=>ap.contains a)))&&(J (N 0x6606de69f7226217631ce24c20d29018f2d121a1981d929c25b2dd4d45520420c0) uj ji ai ag))))=true:=by decide +kernel
lemma c4:((((((((((J (N 0x6e269f72166061e76324a2073d038d5565130c4081) fq ee ai ag)&&(J (N gf) 14176748352 lj ai ag))&&(J (N 0x51355276372269f6606de62174b70a6476886066c97457046816426c060338d3cc) ym lj ai ag))&&(ai.all (fun a=>a==cs||bv.contains a)))&&(((([4032,ck,ch,cs,co,cp].all (fun r=>(cs::[4032,ck,ch,co,cp]).contains r))&&(ai.all (fun a=>a==ck||cb.contains a)))&&([4032,ck,ch,co,cp].all (fun r=>(ck::[4032,ch,co,cp]).contains r)))&&(ai.all (fun a=>a==ch||bi.contains a))))&&(((([4032,ch,co,cp].all (fun r=>(ch::[4032,co,cp]).contains r))&&(ai.all (fun a=>a==cp||bt.contains a)))&&([4032,co,cp].all (fun r=>(cp::[4032,co]).contains r)))&&(ai.all (fun a=>a==co||bs.contains a))))&&(((([4032,co].all (fun r=>(co::[4032]).contains r))&&(J (N dt) pm iv ag ag))&&(J (N 0x30d61f79901348118730e7a061a49400218872211661e0126e10d5763157) el fy X X))&&(J (N 0x2972562d31d41922157236e275f66061e6a16cb68a7077486066496457446816c26007034113d03cd3ce) pf kc X X)))&&(((((((J (N 0x89f40d719593287101) ic gg X X)&&(J (N 0x52051e39f6a22210a348e50c50d61018f01155a2181996dc25b0dd4d41961d50571881c624a10b0420400c4) iy ez X X))&&(J (N 0x1d31c11944827a061a00830e0121802955838a171b10940f1162842d72c5) yk iy X X))&&(J (N 0x8627a06dc61a54a4c75894885065cb5904cd54f50e48c5d15564940c4002) kg pf X X))&&((((J (N 0x1931c121f2592872cd79420285a8888ce1805585865cc24370974f2841502c5) uo iy X X)&&(J (N uw) 323749056 py X X))&&(J (N dt) jc ll X X))&&(J (N 0x5520c085e6d82463cc) 238551936 py X X)))&&((((J (N 0x72241f7215a029e1236dc3d955a2580dd24a30748800b3d04ce0515560970c4) kh pf X X)&&(J (N os) pg kh X X))&&(J (N s5) yx ez X X))&&(J (N 0x32041e45f3623a13e340e34c3cd45049a5985d94dc51b55d5944d25535d600810614704a0890cb1020400c1144) xv ji aj ag)))&&((((J (N 0x8c48058817c378284075069170d64f60e6cc5dc51d5994db49a5588167978d38958547d27e27e385f7a17a02ca20b207209188) ez xv ai aj)&&(J (N ux) 31632656192 ia X X))&&([4032,cn,cm,cg,ck,ch,cs,co,cp].all (fun r=>(cs::[4032,cn,cm,cg,ck,ch,co,cp]).contains r)))&&([4032,cn,cm,cg,ck,ch,co,cp].all (fun r=>(ck::[4032,cn,cm,cg,ch,co,cp]).contains r)))))&&((((((([4032,cn,cm,cg,ch,co,cp].all (fun r=>(ch::[4032,cn,cm,cg,co,cp]).contains r))&&(X.all (fun a=>a==cp||ak.contains a)))&&([4032,cn,cm,cg,co,cp].all (fun r=>(cp::[4032,cn,cm,cg,co]).contains r)))&&(X.all (fun a=>a==co||aF.contains a)))&&(((([4032,cn,cm,cg,co].all (fun r=>(co::[4032,cn,cm,cg]).contains r))&&([4032,cn,cm,cg].all (fun r=>(cg::[4032,cn,cm]).contains r)))&&([4032,cn,cm].all (fun r=>(cn::[4032,cm]).contains r)))&&([4032,cm].all (fun r=>(cm::[4032]).contains r))))&&(((([4032].all (fun r=>(4032::[]).contains r))&&(J (N 0x32039e41f3624613e360e68c70d65074f6d161a71975b4945935d51882872c9002101143) 822284288 dd aj ag))&&(J (N 0x5a089e71f2a242112350e58c68d21050f0915da1187592dc09b15d4d42d21531d65d50572c828610710900b042143) 852172800 15270936576 ak ag))&&(J (N 0x6536140027a049a18830e6d5716757) nf ly X X)))&&((((J (N 0x5c64c059e54c51855344734141f3cd3994452a325121d3c312109b40481c382) zm nf X X)&&(J (N 0x3a031e35f4623e142351a4984d95dc55b59d2ca144) ex nh bL ax))&&(d8 ex 9 14 bL))&&(J (N 0x8a38a160664768870b7496ca6126536946d77157566006416827456c370460c64d68e71174f6d06dd71b) 45801802368 lj ag ag))))&&(((((((J (N 0x66205f0611e04de3636dc0d905b25a5583dd24a08708950638b05010d0cf08e58c0515560130150170c4141) 15032442894 45801802368 an ag)&&(J (N 0x1538c15df7592c744d0948028d25c015e7582c644c5d51438e175b2c944f1568c45e275c2ca4508d78c5) 39738298368 15032442894 ar an))&&(J (N 0x8de45f7605e32e11625c630760848b5c900a45235365435731505674038168264560368444c3cd6ce61065871a6dd) sv dq ar ag))&&(J (N 0x74c6926406c671e7198cd8137c184789f71a14e0948820c81201578c53cb4230d58432a1896) pb nh aw ax))&&((((J (N rf) dw pa bw aw)&&(d8 dw 10 14 bw))&&(J (N ol) ii fg X X))&&(J (N 0x1e019e21f2a22612e334e65a4d4042) dp dp bp au)))&&((((bp.all (fun a=>ag.contains a))&&(ag.all (fun a=>a==cs||bp.contains a)))&&([ck,cs].all (fun r=>(cs::[ck]).contains r)))&&([ck,ch,cs,co].all (fun r=>(cs::[ck,ch,co]).contains r))))&&(((([ck,ch,co].all (fun r=>(ck::[ch,co]).contains r))&&(d8 em 11 14 bk))&&(J (N 0x3a031e35f4223e1463) ex nh bn ax))&&(d8 ex 9 14 bn))))=true:=by decide +kernel
lemma c1:((((((((((d8 nc 10 14 bp)&&(d8 em 11 14 bo))&&(d8 em 11 14 ag))&&(J (N 0x7a085e8e28e130e3cc45044f49a5584d95dc59b51d5545925565d51882462ca2c90020c0144143) ni nh bf ax))&&((((J (N 0x69308151f81938720d8146a061261e3066d56e13c97561445e28dc44a2d08d7763) ve fg br bc)&&(J (N 0x49300161f79930718d4940027a061a18830e59210071e89840628c6e13c976344b) nz fg br bc))&&(J (N 0x49300179f61930718d38859210089e71840628c3c940a44b) ii fg br bc))&&(J (N 0x76065e6df6a262172370e6cc60d75064f6911540520d30960151171080c600714a04908b) 771940398 pi br bi)))&&((((J (N 0x31e35f3e04633a14224864c75485cb50958a3123533944573d54163003413824453c34043ce6da) s4 dq aj ag)&&(J (N 0x42235f3a13e031e46369b40a3473c938830644b38f515083) jb jq aj ag))&&(J (N 0x42239f3613203de46359c5194db49a5585dd10a0870490080c614b30d38f493515001083) 3194892 je aj ag))&&(J (N 0x45f3994133013c77607146026c85e248454a15e0c644f8e175b5d51438c92e3) 681738280 24696063424 aj an)))&&((((J (N 0x39008451682220a69c3cc0c055285e2466d8) vd fr X X)&&(J (N 0x7cd84e3e06da5540c22483d08626dc5560c424a84c3de6d85520c02468d1) 234938382 fy X X))&&(J (N 0x42235f3a13e031e46369b40a3473c938830644b5904cd50f54e48c5d1083) 43631411200 ua aj ag))&&(J (N 0x3a245f4213e035e32369c75969b7583ca30738940844634b5165d35155d2084141083140) ab2 ee aj ag)))&&(((((((br.all (fun a=>aj.contains a))&&(J (N 0x4a061e01f3221a16234ce64c04d0501cf01151a5180994dc21b49d5542120d31d62551971c80c610704a04908b0c2100141) yw nh cc ax))&&(J (N 0x7a085e86230e3cc3d061a6d86dc49455255618824624a0020c00c4) ni nh bd ax))&&(J (N 0x3203de35f3a24214633ce40c61a6d86dc49455255618824624a0020c00c4) ni ex aj ag))&&((((J (N 0x5522e32a21df22025e1a10c06d83cc) s2 dg ah ah)&&(J (N 0x8978167938547d28d52a322219f2601de2e170b68a6076c86467497457046416826006c371d69c6196da41139030d3ce) wx tj ag ah))&&(J (N 0x89f8e168e60c70d65074f6d15935d52872c9101143) tk dd ag ag))&&(J (N 0x29c1d925b21a1982dd) oa ee ag ag)))&&((((bL.all (fun a=>ag.contains a))&&(bL.all (fun a=>ar.contains a)))&&(ag.all (fun a=>a==ci||bL.contains a)))&&(J (N 0x7d76561d31d40523558a372229f66011e42140b6ca2473480c63c97057444016c270044361c45941a31b3ce) yc lz ak ag)))&&((((J (N fl) 49404370990 yc aj ak)&&(J (N oo) gx gx aj ag))&&(J (N 0x3a03de35f46232142351a5584d95dc49b59d2462ca0c0144) ve el aj ag))&&(J (N 0x5f0a01223cc0de6d8552840246163) ny jd X X))))&&(((((((J (N 0x6006816426c37047457868077c884988a8cb38d513) 41449840640 ut aj aj)&&(J (N 0x42235f4613e039e32359c4d95db55a51849d58a4c74895c854650b30f44e5154945d2143142140) 681738240 jq aj ag))&&(J (N 0x3a03de35f32242146340c3d06d86dc55255624624a0c00c4) vq gq aj ag))&&(J (N 0x31e35f3e03a34614224864c754850b5c958a5d45570c20c544e3d16da6dd) 10740080640 gp aj ag))&&((((J (N 0x3e031e45f3623a142340d4506da75975c5545d35d62482c72ca0c2141144) kz dd aj ag)&&(J (N 0x3a235f4213e031e46369c69b3ca34738940830644b516515084083) 234938368 ee aj ag))&&(aj.all (fun a=>a==cs||bd.contains a)))&&(aj.all (fun a=>a==ch||cc.contains a))))&&((((aj.all (fun a=>a==co||br.contains a))&&(aj.all (fun a=>a==ci||bf.contains a)))&&(d8 eg 11 14 bf))&&(d8 eg 11 14 br)))&&((((d8 dr 11 14 bg)&&(d8 nh 9 14 ax))&&(d8 eg 11 14 bd))&&(bd.all (fun a=>aj.contains a)))))&&(((((((d8 yw 9 14 cc)&&(d8 eg 11 14 aj))&&(J (N 0x5de2df76016316146248648760800b5c930a4d265405701535634030170210544340464c60d68e71174f6906da71d) ro ie ar ag))&&(J (N 0x8d78d61537542d24557e316205f6601de36134b44a0c76c82463c904470244040365d65c6d839b4113503cc) ky cv ar ah))&&((((J (N 0x4e01de66236106354e24c6d00d159a29811d21209700b) fa fa an ag)&&(J (N 0x5415df59950748d5946c276071a70860e5520c015e1186c60cc5d58438e189b74914f7442e229c2d04632dd) xt fa ah an))&&(J (N 0x2d72d67531548d245522316269f0a009e3a128b70710814640960100230371d61a35b41130e) 42530245095 xt ar ah))&&(J (N 0x6604de05f0621e136370e58c10d05028f05161a4980194dc19b59d5945d21531162d505704810608700a04914b1021400c1) pw cv ar ah)))&&((((J (N 0x7608de45f1625e12e370e14c40d11058f2916da5d85990dc55b25d5542520d30962172c614700a101) uy gx ar ag)&&(J (N 0x4e01de05f06236166348e18c00d1d018f6115da2d815915c2db2120930962152460c700a101) tq cu X X))&&(J (N 0x47854816033021807908d15cd74f8ce2cc2dc81d51969b8da2181968971932d57942922228632df25e187) fm xv ar aj))&&(J (N 0x3a03de35f4223214636d85522460c0) dv sx ay ay)))&&((((J (N 0x76372265f6a061e6e17457046416826006c3) 408946176 gk ah ah)&&(J (N 0x55276372265f6a06de62174b70a6476886066c97457046416826c06033cc) ix gk ah ah))&&(J (N 0x7568d31542d24552e362279f02019e32144b6ca3070c82463c97457046017026c040345d65c3d961a31835b3103ce) 698616384 xi X X))&&(J (N 0x7562d31548d245562219f02032174b70a70710860640974564470170260034369c39b39038d) ns dg ar ah))))=true:=by decide +kernel
lemma c9:((((((((((J (N 0x79348161f31900718d8545426e03da0c824e61278031e19889558372141b10928f4167042a28d78c576345d44b) pj kg X X)&&(J (N 0x3e031e35f4623a142355a4984d95dc51b59d2482ca0c2144) o7 pj X X))&&(J (N 0x2d21c628025e1cc2187536477016df20d69974b58556375151d6c98836cf81b70a71009c68e) xq o7 X X))&&(J (N 0x7171134142928956e30df3e025e60b00730864534245a) fv fv ak ah))&&((((J (N 0x3cc0c055285e2466d8) 988286650 eo ak ak)&&(J (N 0x7cd88e42071a59410228878c84f8d1) dz gh ak ap))&&(J (N 0x5132e32a221f1e019e26114b10a0870480060c908169938d) 1311045 du ah ah))&&(J (N gu) vv rh X X)))&&((((J (N 0x8977167131142924158636e241f0e025e3e140b64a7070487063493456046410027003033dd3dc6d935a41845b3113503ce) ph xu ak ah)&&(J (N 0x7a161b18930f495003) 10385895 ur bf bf))&&(J (N 0x10210328828940e40f59459571a71b8a08a1) 13372659 wd aq aq))&&(J (N 0x48160278318430560650768880968a38b78c54d6ce84f8108516547d56567d771a89b81d8e1) ep wq al aq)))&&((((J (N 0x4d651346336239f42031e3e144b38a4073483063c94454043413823003c345d35c39941a3183db39038d) xy rj aj ag)&&(J (N 0x42031e39f3623e146370e60c68d6506cf75111a01809905c0db15d59459310800608704a0c914b042101) il ds aj ag))&&(J (N 0xa009e39f6a222152304e04c6501cf4d101a09805909c19b49d1140120530962950970c80c60ca0cb142100) 24966 dd ap ag))&&(J (N 0x35e39f3204633e14224c65074885cb54958a3923133544573d54163403813024453c340438c38d658699) rg dq aj ag)))&&(((((((J (N 0x69e21f3a25210a308e74c2cd4505cf15121a6581d92dc4db05d2141d21930561d50170882c628714a04910b100143) 40802347392 23991508992 ap ag)&&(J (N 0x3a221f6a151e0a335c1d91db21a4d805d40a40734938858610b3d054c0d15565530170c40c1) gp ee ap ag))&&(bd.all (fun a=>ap.contains a)))&&(J (N 0x42031e39f3623e146334e40d71a71959459310800608704a0c914b042101) zn ds aj ag))&&((((J (N 0x42235f3e13a031e46359c4d955b51a4985dd) 798912 je aj ag)&&(J (N 0x36205f0611e065e4e345c1594db2da7585dd38a0870892c650b10d10f44c5911160d30550940d2057001143) 40802347430 pf X X))&&([ck,cs,ci].all (fun r=>(cs::[ck,ci]).contains r)))&&(aj.all (fun a=>a==ck||bg.contains a))))&&(((([ck,ci].all (fun r=>(ck::[ci]).contains r))&&(J (N 0x2600de6df3e256156328e10c70d58f59121a09821929c51b25d1d40522132962151d72c8146247142141143) 64340627195 ep ak aj))&&(J (N 0x5f40e12071a59488228801e0e1163) ju jd X X))&&(J (N 0x89080e7cd78c8d184f) fp ju X X)))&&((((J (N 0x2978931147124152e32a22df16075e4611cb04864634904568038365d31b351) ot dg ak ah)&&(J (N 0x8972931147124152df16075e46104864634968038331b) kx dg ak ah))&&(J (N 0x29f72142059e1232593da5580dd3484c604b50c091017) 6817408 je ak ag))&&(J (N 0x89711371441229515f76045e2e10c76c83c6642340398) s2 gk ak ah))))&&(((((((J (N 0x1571160130940520d576372261f6a065e6e118730d) ac1 dh X X)&&(J (N 0x30e7a061a494002188) jk fy X X))&&(J (N 0x89080e7cd78c8d184f) jl pu X X))&&(ak.all (fun a=>a==cg||bn.contains a)))&&(((([63,4032,cn,cm,cg].all (fun r=>(cg::[63,4032,cn,cm]).contains r))&&(ak.all (fun a=>a==cm||bt.contains a)))&&([63,4032,cn,cm].all (fun r=>(cm::[63,4032,cn]).contains r)))&&(ak.all (fun a=>a==cn||ce.contains a))))&&(((([63,4032,cn].all (fun r=>(cn::[63,4032]).contains r))&&(ak.all (fun a=>a==4032||cd.contains a)))&&([63,4032].all (fun r=>(4032::[63]).contains r)))&&(ak.all (fun a=>a==63||ay.contains a))))&&((((J (N dt) dj ec aF ak)&&(d8 dj 12 14 aF))&&(d8 ya 12 14 al))&&(d8 ec 12 14 ak))))&&(((((((d8 ed 12 14 ap)&&(J (N 0x7e205f3616601de4e305c11941b05a29859d1ca00730900848b3500cd0ce5514d6153154081) 855641331 et an ag))&&(J (N 0x7e205f3616601de4e365c09939b21851d34a0c73c93883c654b05010d04f08e10c5914d61531551520c4001) vc et an ag))&&(J (N 0x5f40e12071a5948822883cc0de6d8552840246163) vk et an an))&&((((J (N jt) uz cv an ag)&&(J (N rf) pa dw ah ag))&&(J (N ol) jr it ah ah))&&(J (N 0x7867807c77c18cb8c584984388a884808802) me pv X X)))&&((((J (N 0x44d8df7591535c12c709411644c8de7585d21402c644f8e175b1555c32c9) ma fy X X)&&(J (N 0x8439020a82251669c) mw fr X X))&&(J (N 0x7a031e61f4a21a102318e3cc6cd55024f0d101a0d87595dc2db15d2541920132562150970c82c614700a14904b0420c0144) fm ez X X))&&(J (N 0x8050c20681e39269810358f2898a141571b5d14cd) xc fm X X)))&&((((J (N lx) xd pj X X)&&(J (N uv) wz pj X X))&&(J (N lx) aa8 mm X X))&&(J (N uv) xh mm X X))))=true:=by decide +kernel
lemma d2:((((((((((J (N 0x61731679319401572342241f2a031e12168b38a38708974544470168260074365d35c41939a31835b3513d0) ez gw al ah)&&(J (N s5) nn kw X X))&&(J (N 0x4064c1c64de7d235814374f2c95e18d545b0443501ca7e24d665c68e52064d4df) o2 nn X X))&&(J (N 0x49e55f4e05e35215a23063c734844b38940a5135543003813c24453434046d96da) s4 dq ah ag))&&((((J (N 0x5a24df56152049e5e340a3473c938830644b5904cd54f50e48c5d1) 204521472 jq ah ag)&&(J (N 0x72065e61f6a27616e358e4cc48d5105cf55151a4984d959c55b5dd2881c62c9102040143) mo ex ai ag))&&(J (N 0x44d8df7595d31412c74508e275c5d61442ca) 49073541120 mo ar an))&&(J (N 0x3a235f4213e031e46369c69b50a4c75895484865cb3d038f556515084083) vj iz X X)))&&((((J (N 0x5a04de49f5225615e370e64c60d6906cf7512881c6102040) jv jw X X)&&(J (N 0x3e031e35f3a242146340e3d06da6dc55455624824a0c20c4) ms jw X X))&&(J (N 0x78c7cd80e84f8908d17987d981a85b89c8dd) iq vw X X))&&(J (N 0x30034155724b3c58630d16dd404382) jr iq X X)))&&((((J (N 0x50155f5994875cd0e011a00814e5d21403de41830644c89b3c98cf40a75044b) sd kg X X)&&(J (N oo) li pj X X))&&(J (N 0xd35416df3d984724d5540c23e025a6c884e0d254025e8583c66cc11672241c40a15776345d44b) vq ly X X))&&(J (N 0x68d61f7136c17473204143c24483107a261c7968448ca49e5405c65611495e3) 184594432 ly X X)))&&(((((((J (N oh) tw nt X X)&&(J (N 0x42235f3a13e031e46369b58a4c75095484865cb083) nz iz X X))&&(J (N 0x39220608081e50c6983d32470c185f54d6d945751620a08482239069c394) nm o7 X X))&&([dm,cn,cm,cg,ch,cs,co,ci].all (fun r=>(cs::[dm,cn,cm,cg,ch,co,ci]).contains r)))&&(((([dm,cn,cm,cg,ch,co,ci].all (fun r=>(ch::[dm,cn,cm,cg,co,ci]).contains r))&&([dm,cn,cm,cg,co,ci].all (fun r=>(co::[dm,cn,cm,cg,ci]).contains r)))&&([dm,cn,cm,cg,ci].all (fun r=>(ci::[dm,cn,cm,cg]).contains r)))&&([dm,cn,cm,cg].all (fun r=>(cg::[dm,cn,cm]).contains r))))&&((((X.all (fun a=>a==dm||aj.contains a))&&([dm,cn,cm].all (fun r=>(dm::[cn,cm]).contains r)))&&([cn,cm].all (fun r=>(cm::[cn]).contains r)))&&([cn].all (fun r=>(cn::[]).contains r))))&&((((J (N 0x2170966938143928151a302261f7a031e3a11cb04a6476083466896850c46c13823c030365d69c35a45845b3103ce) ex ie al ag)&&(J (N 0x4d930e7a049a6140021884508e25dc7561442ca44f8e175b5d51432c95dd) iq fy an an))&&(J (N 0x4d76561d30543527d566372229f12041e72134b60a18700830640930574434130244064335d69c45931a39835b3913503cc) iw gk an ah))&&(J (N 0x971561130140d205582382281f7a085e00b08a1470c80461090c500408169d69c69961a6d839139038d30e3cc) tn lj ag ag))))&&(((((((J (N 0x7d71d66540523552e276015e46170810640960230339b) fd fd ar ag)&&(J (N 0x61260c65364d71728b1058a359141d6d56cf41671069468e) 55616474355 fd ak ar))&&(J (N 0x5a041e71f2a22a112348e60d19018f01151a49851921c59b09d4d41d621505724a0cb0420c4) ix dd ak ag))&&(J (N 0x89088480e8027cd7c178c7808d18c584f843) dg rc ak ak))&&((((J (N 0x2d77561538d42d24552236a209f21e3a128b70a10768874640910564464034361c31b411310) eo eo ar ah)&&(J (N 0x2de8df7605e31614622c760848b00930a5d365405535660074168264568338444d70e70f6da) rm gp ar ag))&&(J (N 0x8d77562d31548d24558a372229f12075e42128b64a04864634910568468038361c31b411310) kx dg ar ah))&&(J (N 0x5de2df1604617624c604834964a0143156163836846d0) pe dq ar ag)))&&((((J (N 0x574d61d36543527d51630622df76045e16100b34a18760830644910530434170240034371d65c61939839b3513cc) 37590141120 lj ar ag)&&(J (N 0x2d71961d32142922557a200461c310) eo eo ao ah))&&(J (N wf) 38177343715 dv ai ah))&&(J (N 0x44014c8c675e2d25d840310f88972129559b14445074a5e28d62dc34204e7c86601d44da6474df) aa9 ga X X)))&&((((J (N kn) 834931825 wk X X)&&(J (N 0x7d21c66404de04c35834164d8d77457518556c36cf89670471081468268e) lf iq X X))&&(J (N gm) mb yk X X))&&(J (N 0x404cc3461de7d265810358f4092a189571b89058a5d15cb5e30427ce4c83601d465a1cd7c74df) gw fm X X))))&&(((((((J (N 0x1d320129f2591872cd1941825a055a4885ce29258089e8588868cc29588312189b58914f2847227502d72c57632dd) od py X X)&&(J (N 0x1c97ca4c764604834b7d58968937121144173618e241f75e1604634433444016c04423c565b75c75975a31d40f44e) 851971200 od X X))&&([cn,cm,cg].all (fun r=>(cm::[cn,cg]).contains r)))&&([cn,cg].all (fun r=>(cg::[cn]).contains r)))&&(((([63,4032,cn,cm,cg,ck,ch,cp,ci].all (fun r=>(cn::[63,4032,cm,cg,ck,ch,cp,ci]).contains r))&&([63,4032,cm,cg,ck,ch,cp,ci].all (fun r=>(cm::[63,4032,cg,ck,ch,cp,ci]).contains r)))&&(X.all (fun a=>a==63||aq.contains a)))&&([63,4032,cg,ck,ch,cp,ci].all (fun r=>(63::[4032,cg,ck,ch,cp,ci]).contains r))))&&(((([4032,cg,ck,ch,cp,ci].all (fun r=>(cg::[4032,ck,ch,cp,ci]).contains r))&&([4032,ck,ch,cp,ci].all (fun r=>(4032::[ck,ch,cp,ci]).contains r)))&&([ck,ch,cp,ci].all (fun r=>(ci::[ck,ch,cp]).contains r)))&&(J (N 0x55246342235f3a03de3212460c06d8) 988524218 dc X X)))&&((((J (N 0x5164633a235f42031e3e120a08469c) 664697319 dc X X)&&(J (N 0x7177566536146926d58a37a074b70a6476886066c910500271d61a41130e) ty ds ai ah))&&(J (N wg) fw pw ai ai))&&(J (N 0x8907848168e27ca85c78e0020141600480da14d4810135df0075598cc8c079245e1463d85d12e325d84f843855261) rt ib X X))))=true:=by decide +kernel
lemma e6:((((((((((J (N 0x3203de39f36242146318e24c20d1d028f2d149a5585194dc59b5dd2941d22531962152d70020c00c10c4) 3195648 nd X X)&&(J (N 0x3203de39f36242146318e24c20d1d028f2d129a1d825919c21b2dd1d42122932561952d70020c00c10c4) mr nd X X))&&(J (N 0x36031e39f4223e14631ce18c20d29024f2d14da49851959c55b5dd1d41922132962552d71c8042) 1331520 nd X X))&&(J (N 0x76015e45f5e28e12e368e08c68d51074f21171a11851959c5db29d0525932151d710800608704a14900b0c0) 42530242599 uq X X))&&(((([63,cn,cm,cg].all (fun r=>(cg::[63,cn,cm]).contains r))&&([63,cn,cm].all (fun r=>(cm::[63,cn]).contains r)))&&(J (N dt) 51254397935 ri X X))&&(J (N 0x7d76561d31d40523558236a221f1e009e3a108b60a18704800630900574408144369d61961a41b39130d30e) 255651855 31146235712 ap ag)))&&((((J (N 0xe03de55f8626e126310e40c58d6d070f29105a5984d955c4db1dd0941120930d605521714828614724a149002101) 16110120975 sf X X)&&(J (N 0x44b40a3473883063c94454043413823003c345d41c35939a3183db) ue fg X X))&&([dm,cm,cg].all (fun r=>(dm::[cm,cg]).contains r)))&&([cm,cg].all (fun r=>(cm::[cg]).contains r))))&&(((([cg].all (fun r=>(cg::[]).contains r))&&(J (N 0x85f41c3d935b39a31845d2471160d3055094012157) kf ek X X))&&(J (N 0x39709651381469221536306281f65e1e144b14a38734874644940508170040331d69931b3d1) ac5 dg ap ah))&&(J (N 0x2178160933926952a311f41e72114744674934064345d41c35939a31831b3cc) 56720624896 kc X X)))&&(((((((J (N 0x55755355286385f85e6cb70a7476886466090c50c10c03dd41c45939a35831b35130d3cc) 30541987868 xe X X)&&(J (N 0x18c78661210328f88942171559b0441d07ca3626564dc0453511cb7e36574dd0421ce7c83604d465a7cd7c7653) sy iu al al))&&(J (N 0x49779619301431261562386225f0e03de6e118b24a0483466493056043413024407433dd6dc61a4183d030e) ij gk al ah))&&(J (N 0x7a085f86248e50c54d4d058f5d151a49859955c4db5dd49418824724a0020c10c4) iu dd ag ag))&&((((J (N 0x2a059e41f72112320e50c20d29068f09125a5582590dd1941930171c804b042) kh kg ak ag)&&(J (N 0x1442ca4506126536946d57567178e2) lw vw X X))&&(ak.all (fun a=>a==dm||ax.contains a)))&&([dm].all (fun r=>(dm::[]).contains r))))&&((((J (N 0x5a071e89f2a242112354e6cc40d2500d151a51859921c55b09d49421319601728704b002101) yj dd ak ag)&&([cg,ck,cs].all (fun r=>(cg::[ck,cs]).contains r)))&&(J (N 0x55724b0c58633d16dd) oe iq X X))&&(J (N 0x3cc0c055285e2466d83d10c555786324b6dd) vx pu X X)))&&((((J (N 0x38d09f81951368120740e12089a5947022883cc0de8585526c02466e10db16315d) ye ez X X)&&(J (N 0x14014c0c611e05209844314f14942135539b2c445014a1621d621c8c52d17d781d7c204e3481e04d44da1c17cd653) 7188507 uq X X))&&(J (N 0xcc10615e05209840946135539b04435058a5e24d651c0453514cb4e31d721d04234e1c84e07d44da7c7653) 2662410 zj X X))&&([cp].all (fun r=>(cp::[]).contains r)))))&&(((((((J (N 0x1806122436d51c435004a7e26564dc0453511cb7e34d765d2026941c1653) la gj X X)&&(J (N 0x1520861000de10c0585d350758155f14d5d975768b7056e35916d580988388f69620a20482209051c694388) oc la X X))&&(J (N 0x3d08626dc5560c424a3cc85e6d85520c0246) sk fy X X))&&(J (N os) ry fo X X))&&((((J (N 0x68d39f8190935012076ce3e085a0d45422487107221163cc85e6d80d25402466cf6e1751763157) sc ll X X)&&([cn,cg,ck,ch,cs,co,cp].all (fun r=>(ch::[cn,cg,ck,cs,co,cp]).contains r)))&&([cn,cg,ck,cs,co,cp].all (fun r=>(cn::[cg,ck,cs,co,cp]).contains r)))&&([cg,ck,cs,co,cp].all (fun r=>(co::[cg,ck,cs,cp]).contains r))))&&(((([cg,ck,cs,cp].all (fun r=>(cg::[ck,cs,cp]).contains r))&&([ck,cs,cp].all (fun r=>(cp::[ck,cs]).contains r)))&&([ck,cs].all (fun r=>(ck::[cs]).contains r)))&&([cs].all (fun r=>(cs::[]).contains r))))&&((((J (N 0x800c25064c754848958a5cb38c3ce5525546986da81e860) 12061614 wd aq aq)&&(J (N 0x4de49f5205e35615a21c60520130941570d511604064c60d68e7516cf710) zn et ah ag))&&(J (N 0x5165524633a235f4203de32120a2460840c045d41c35939a3183db3903cc) ur fd ah ah))&&(J (N fl) 15036113806 ir aj ak))))&&(((((((J (N 0x7a085f8628e160e68c6cd65074f7117596dc1942122531d62d52972c724a0020c10c4143) ts kg ag ag)&&(J (N 0x31e35f3e04633a14224864c75485cb50958a0c26da) nm ts aj ag))&&(J (N 0x3de39f32036346142224620724824b4523133d43973554160c00810c20c56cc68d60e65174f71069875975a6dd) fm iy aj ag))&&(J (N 0x3c040639e3524581090a105515b04435058a5224d65dc0453514cb2231d74dd5087d47da653) zi kb aj al))&&((((J (N 0x8e285f8de45c3d935b39a41831d2ca2472c631044c5d65535d21440c1140) ts pf X X)&&(J (N 0x89f40d719593287101) 30064885760 dd ag ag))&&(J (N 0x3e031e35f4623a14236da75c5545d62482ca0c2144) 50466058287 33286123551 aj ag))&&(J (N 0x8573d62530d45526d54622df16085e76134a0482466494454043414023c070345d39c35941a39841b3103ce) 45097331370 57996217728 X X)))&&((((J (N 0x1de05f0604e33616622460c734854b3c96ca5521531544557563c03c10c244530360434c3ce6906d86d96da) 174762 od X X)&&(J (N 0x35864c0524c01c67de45a74e1545c22c88e03db0d541c116) 145635 py X X))&&(J (N 0x3803463de4124588037c98958db5044ca5dc08539104b82351709d20234e1c87e04d405a647) wu kh X X))&&(J (N 0x14344f2c98e15d575b) 52626194481 ug X X)))&&((((J (N 0xc024c8463de5526d81432cf8c94615d575b29088a20e8081cd7c7) 14909496 ug X X)&&(J (N 0x8c0c615e05211814380f8498e17d589b1442108ca2e21d68dc08539180b3a335721d04250e7c83604d41da1cd653) 41876093415 61218459705 X X))&&(J (N 0x4973167931940126157a33621e005e66118b38a0866896053c46416820c06c36dd45c3113cc) ln ib X X))&&(J (N 0x3503443163a23ca45c7ce7c27948488da04d0130c715900c5465d80d13c555786324b25d6c9) mi ez X X))))=true:=by decide +kernel
lemma g5:(((((((([cg,ci].all (fun r=>(ci::[cg]).contains r))&&(J (N 0x85f2475530c13cd6d9) tv dq ag ag))&&((J (N 0xde01f0a01630611222462470520d30941570151163cc3cd6d86d9) gl gb X X)&&(J (N 0x3003c33440501ca7e24d665c0453511cb7e34d765d34204e1c87e04d465a) 2883595 zj X X)))&&((J (N 0x1d921a19825b29c2dd) s9 ly X X)&&([4032,cn,ch,cs].all (fun r=>(cs::[4032,cn,ch]).contains r))))&&(([4032,cn,ch].all (fun r=>(ch::[4032,cn]).contains r))&&([4032,cn].all (fun r=>(4032::[cn]).contains r))))&&(((((J (N 0x4501445d68e22ca75c44c1405d28de2c6758) mj jj X X)&&(J (N 0x7d74d61d36540523557e22df76015e46144b34a2476c80c63c94453c43417023c040365c6d96d839b3503cc) nq gw X X))&&((J (N og) rk gw X X)&&(J (N gr) ke gw X X)))&&((J (N 0x2022058043835016802c88ca4495c77468da81d89c41b5998985e05237e23614df59e44e35054d54c5d4493) mb uj ak ai)&&(J (N 0x15e00c0581000920c68e21507dc8c481684a5e30914dd80551754b55f0cd1d98412132470a150f0db80339550922008e51a) nq mb ag ak)))&&((J (N 0x5844c55415c04835025574937e385f85e65d6d96d81cb2472463513cd3cc) 27924103194 tn ag ag)&&(([63,4032,cn,cg].all (fun r=>(4032::[63,cn,cg]).contains r))&&([63,cn,cg].all (fun r=>(cg::[63,cn]).contains r))))))&&(((((J (N 0x39781651309469221546346239f16075e2e134b38a08704864608930574468100260064341d45c31941a45839b3d135030e) ep eu X X)&&([63,4032,dm,cn].all (fun r=>(dm::[63,4032,cn]).contains r)))&&((J (N 0x38d21f8195136810870a021a2a229c2843cc25e8585526c00c60e125b2e32dd2c5) 15036113792 jd X X)&&(J (N kn) 49085156160 nn X X)))&&((J (N gr) kd dz X X)&&(J (N ux) 57811406144 kw X X)))&&((J (N 0x8038c50681e21269810340f5898a129571b5cb4c7) nx jn X X)&&((J (N jt) uz cv X X)&&(J (N 0x61200660c7531472c18df5cd4594577516d50c96cf71610a71069408868e) 44711283305 lp X X)))))&&(((((J (N 0x42229f4215a011e72335c1d929b4da0581dd30a18710948800604b39048d58f50e08c4d11135150d2097140) 25081939415 la X X)&&(J (N 0x28920a2065955165124213a235f3de3204633833043414003c244571b69c69830f31038c) vb dz X X))&&((J (N 0x18949532142235f3de3a04633c340434130038244561b30f) uy dz X X)&&(J (N 0x6466cb60a7077496887d28577968938d58147007456446016c36823583dd31c41945b39a34c35089e7e2) 45812981760 xq X X)))&&((J (N 0x31941f44d3d344138779d8a389185740580b61b72178f61530368949c5a249061678450a01848c08609a52050e094) 62159818752 45812981760 X X)&&(J (N 0x88970740610858b8d57534521546df3de0e03c340460130030244535835a38c) rp oc X X)))&&((J (N 0x85f8628e168e60c6cd65074f7117596dc5535565d524724a2c90c10c4143) 47983017984 ig X X)&&((J (N 0x5065cb54a5874c94884d65530800c40c16986dc6d938c3d03cd81e86285f) uo uj ai ai)&&(J (N 0x5db1592da8d845c4a101f1a03220d32543d608738a344) 48330181440 uo ar ai)))))=true:=by decide +kernel
lemma i9:(((((((a2 dg xk th 255 0 0 4 Sy)&&(a2 fc 2214617088 4328521728 255 0 0 4 Sz))&&(a2 fr ac2 541069312 mz jz 0x228a2 7 Ta))&&(a2 mi 36516028416 5370286080 db jz 0x238e3 8 Rd))&&((((a2 kb 285540352 4198400 255 0 0 4 Re)&&(a2 lw 285286402 33558545 gn 32 33 6 Rf))&&(a2 gh 92694784 ab9 cr da 0x9659658e18a2 10 Rg))&&(a2 ej ld mg cl 32 32 11 Rh)))&&((((a2 dp zz zv mz 0 0 7 Ri)&&(a2 fb 2214592512 4330094592 255 0 0 4 Rj))&&(a2 gq 2164523008 1107820544 511 0 0 4 Rk))&&(a2 dh yr aa1 gn 0 0 6 Rm)))&&((((a2 pi 19679936512 5408030720 gc eb 0x218e38e3 8 Rl)&&(a2 dh yr aa1 gn 0 0 5 Rn))&&(a2 fx 36591110400 5939134656 gc en 0x8e28e1 8 Ro))&&(a2 sx 404825090 38306456 dx eb 0x25961862 10 Rp)))=true:=by decide +kernel
lemma j0:(((((((a2 ej ld mg cl 32 32 11 Rq)&&(a2 fg 25771902208 zy gn 2080 2210 7 Rr))&&(a2 iu 25772163072 th 255 0 0 4 Rs))&&(a2 nd 2164269056 L7 511 0 0 3 Rt))&&((((a2 jw 2231394304 5402267648 gn 32 33 5 Ru)&&(a2 ig 10938769408 4328554496 mz 0 0 5 Rv))&&(a2 im 92539136 ac0 gc 32 32 6 Rw))&&(a2 iy 10957881344 5403836416 db jz 0x228a0 7 Rx)))&&((((a2 gh 92694784 ab9 cr dn ad4 9 Ry)&&(a2 ej ld mg cl en 0x8638e3 11 Rz))&&(a2 ou 134359040 570458752 gn 2080 2210 7 Sa))&&(a2 ml 25772164352 5373952576 gc en 0x861861 7 Ey)))&&((((a2 ej ld mg cl en 0x8e38e3 11 Ez)&&(a2 ds yq aa0 db ef 0x208e38e3861 8 Dp))&&(a2 ds yq aa0 db es 0x8e38e3861 8 Dq))&&(a2 jv 285548544 38277120 gn 0 0 6 Fa)))=true:=by decide +kernel
lemma j1:(((((((a2 su 25430018 570949857 db jz 0x238a2 7 Fb)&&(a2 dg xk th 255 0 0 3 Fc))&&(a2 pl 19327354112 4300734592 gn 32 32 4 Fd))&&(a2 gl 10737418498 4294967948 gn 2080 2210 7 Fm))&&((((a2 dp zz zv mz 2080 2080 5 Fe)&&(a2 ev ob oy db da 0x9228e49208e0 8 Dd))&&(a2 ev ob oy db jz 0x238e1 8 Dw))&&(a2 ev ob oy db en 0x8e4861 8 Dx)))&&((((a2 dv lm mt dx dy 0x20924924924862 9 Da)&&(a2 dv lm mt dx eb 0x22924862 9 Du))&&(a2 ju 285548546 38277137 gc eb 0x238e3861 8 Hd))&&(a2 dv lm mt dx dk 0x20924924924924862 9 Ef)))&&((((a2 dv lm mt dx ef 0x24924924862 9 Eg)&&(a2 pw 92692482 572002341 ct dk 0x239239249249248a2 9 Ff))&&(a2 wk ac2 541069361 gc 32 32 6 Ko))&&(a2 eo vn vi cr dn ad6 9 Li)))=true:=by decide +kernel
lemma j2:(((((((a2 eo vn vi cr cx 0x8a49238e38e4924921 9 Lj)&&(a2 ej ld mg cl lr zf 11 Fg))&&(a2 ka 134219778 570426024 mz 0 0 7 Fh))&&(a2 yo 17180132608 5373952085 io 32 32 7 Fi))&&((((a2 ib 19327354114 4300734612 db 2080 2144 6 Fj)&&(a2 td 278528 5369761797 4095 32 32 5 Fx))&&(a2 nx 19327616258 5374476501 cz es 0x9238e28a2 10 Fk))&&(a2 dr jm kp cj 32 32 11 Fl)))&&((((a2 dr jm kp cj eb 0x248e38e3 11 Fn)&&(a2 aa7 360972290 576192565 ku 32 32 9 Fo))&&(a2 lk 19327705090 5374480405 cr es 0x9228a28a2 9 Fp))&&(a2 kk yp zt ct 32 32 9 Fq)))&&((((a2 dd 10737442816 4295000064 255 0 0 3 Fr)&&(a2 jc 10888413184 1107296960 gn 32 33 5 Fs))&&(a2 yn 17532272640 5368713237 gc 0 0 5 Ft))&&(a2 wy 51892142080 5905584181 ct jz 0x228a2 8 Fu)))=true:=by decide +kernel
lemma j3:(((((((a2 dr jm kp cj dk 0x269659a68a4861862 11 Fv)&&(a2 pk 19327614978 5374476309 io 32 34 7 Fw))&&(a2 ln 10737443072 5368746688 db 32 32 7 Ir))&&(a2 jn pn rb cz es 0x8a49628a2 10 Fy))&&((((a2 dr jm kp cj 32 32 11 Fz)&&(a2 kk yp zt ct dy 0x269658e38e3861 10 Ga))&&(a2 dr jm kp cj 32 32 11 Gb))&&(a2 dr jm kp cj dy 0x249a49248628a2 11 Gc)))&&((((a2 yh 25769869312 1073778688 511 0 0 3 Gd)&&(a2 li 28336791552 1107333120 io 2080 2274 7 Ge))&&(a2 ua 34426996992 4831838208 4095 32 32 5 Gf))&&(a2 ti 60610002944 4837113856 mx di 0x9659659658a38a2 10 Gg)))&&((((a2 ev ob oy db 32 32 8 Gh)&&(a2 im 92539136 ac0 gc 32 34 8 Gi))&&(a2 wv 60542877696 541098040 ku 32 32 9 Gj))&&(a2 dj jf kq cf en 0x8a38e4 12 Gk)))=true:=by decide +kernel
lemma j4:(((((((a2 dj jf kq cf en 0x8e3924 12 Gl)&&(a2 rr 36516030720 5370286272 cr 32 32 9 Gm))&&(a2 dj jf kq cf en 0x8a3924 12 Gn))&&(a2 ji yg 4752000 db 32 32 8 Go))&&((((a2 zp 2214592768 4330094720 32767 32 32 5 Gp)&&(a2 zq 2214617344 4328521856 32767 32 32 5 Gq))&&(a2 yb 28387050754 4328522396 cr ef 0x249258e3862 10 Gr))&&(a2 dj jf kq cf 32 33 12 Gs)))&&((((a2 dj jf kq cf jz 0x23924 12 Gt)&&(a2 dj jf kq cf cx 0x9659659658a28e38e3 12 Gu))&&(a2 od 10739777536 1074266816 gn 32 32 5 Gv))&&(a2 ad1 2360320 4719296 32767 0 0 4 Gw)))&&((((a2 ph 27919647746 1078461145 cr dy 0x248e49249228a0 9 Gx)&&(a2 la 45248292864 1644204736 ct es 0x8a28a28a2 9 Gy))&&(a2 np 45248292866 1644204777 cj dk 0x269a69a49218618a2 11 Gz))&&(a2 ed jh ko cw 32 33 12 Ha)))=true:=by decide +kernel
lemma j5:(((((((a2 ed jh ko cw 32 33 12 Hb)&&(a2 ed jh ko cw 32 33 12 Hc))&&(a2 ed jh ko cw en 0x8e3924 12 He))&&(a2 ke 45107644672 4296540800 db 32 32 8 Hf))&&((((a2 ed jh ko cw jz 0x23924 12 Hg)&&(a2 nj 53963915264 575143936 gn 32 33 5 Hi))&&(a2 ex 53980954624 1648885760 db dy 0x228e38e38e3861 8 Hh))&&(a2 dw sl ta cr dn oq 9 De)))&&((((a2 ie 10938769664 4328555136 db da 0x8e38e38e3861 8 Hn)&&(a2 dw sl ta cr dn oq 9 Dy))&&(a2 dw sl ta cr dk 0x248e38e4924924862 9 Dz))&&(a2 mm 19612639232 L7 mz 32 32 4 Hj)))&&((((a2 ji yg 4752000 db 2080 2209 7 Hk)&&(a2 tp 45298638848 4865425408 io en 0x861861 6 Hl))&&(a2 gx xp zx cr er ac8 9 Ld))&&(a2 gx xp zx cr cx 0x9228e4924924924921 9 Le)))=true:=by decide +kernel
lemma k5:(((((((a2 ed jh ko cw cx 0x9a79e79659628a28e3 12 Hm)&&(a2 cv ff ft ct 32 32 9 Ho))&&(a2 cv ff ft ct 32 32 9 Hp))&&(a2 cv ff ft ct cx pp 9 Lc))&&((((a2 cv ff ft ct cx pp 9 Dr)&&(a2 cv ff ft ct di 0x8a38e4924924921 9 Ds))&&(a2 cv ff ft ct eb 0x228628a0 9 Hq))&&(a2 cv ff ft ct ef 0x249249228a0 9 Hr)))&&((((a2 cv ff ft ct da 0x9249249228e1 9 La)&&(a2 cv ff ft ct cx 0x9249228e38e38e3861 9 Lb))&&(a2 ir 27919648000 5374476992 dx da 0x9638e49248a0 9 Hs))&&(a2 cu dl ea cj 32 32 10 Ht)))&&((((a2 jc 10888413184 1107296960 gn 32 32 5 dW)&&(a2 ur 10643714 1606316 ct eb 0x24921862 9 Hu))&&(a2 cu dl ea cj 32 32 10 Hv))&&(a2 cu dl ea cj 32 32 10 Hw)))=true:=by decide +kernel
lemma j6:(((((((a2 iv 19679937792 5408030912 ct 32 32 9 Hx)&&(a2 cu dl ea cj 32 32 10 Hy))&&(a2 fd rl tg ct da 0x8e39249218a0 9 Hz))&&(a2 cu dl ea cj 32 32 10 Ia))&&((((a2 cu dl ea cj 32 32 10 Ib)&&(a2 cu dl ea cj da 0x9249259658a2 10 Ic))&&(a2 cu dl ea cj 32 32 10 Id))&&(a2 cu dl ea cj 2080 2080 10 Ie)))&&((((a2 cu dl ea cj 32 32 10 If)&&(a2 cu dl ea cj 32 32 10 Ig))&&(a2 cu dl ea cj 32 32 10 Ih))&&(a2 cu dl ea cj 32 32 10 Ii)))&&((((a2 cu dl ea cj 32 32 10 Ij)&&(a2 kc 60140031232 zy io 32 32 6 Ik))&&(a2 ez 17532534784 5373956096 db 32 32 6 Il))&&(a2 ia yi zu cz ef 0x208a1861860 8 Dn)))=true:=by decide +kernel
lemma k6:(((((((a2 ia yi zu cz eb 0x21861860 8 Do)&&(a2 cu dl ea cj re aa2 10 Im))&&(a2 a9 gv lv cq es 0x8e4925965 14 In))&&(a2 15270936576 10940841984 4330094592 gn 32 32 5 dX))&&((((a2 nh 294068224 575148032 db da 0x9259249248a1 9 Io)&&(a2 pa 36599914496 5940711424 cr dy 0x209649648e1862 10 Ip))&&(a2 em lq md cl 32 32 11 Iq))&&(a2 mr 8589951232 4295000576 511 0 0 4 Is)))&&((((a2 fa sn ra cr cx 0x8238e3924924921862 9 Df)&&(a2 fa sn ra cr cx 0x8638e3924924921862 9 Eb))&&(a2 fa sn ra cr di 0x8e38e4924924862 9 Ec))&&(a2 em lq md cl en 0x9a18a3 11 It)))&&((((a2 yv 10955546880 5402301120 ct es 0x8e49218a0 9 Iu)&&(a2 em lq md cl ef 0x259a48618a2 11 Iv))&&(a2 em lq md cl en 0x9a18a3 11 Iw))&&(a2 em lq md cl ik aa5 11 Ix)))=true:=by decide +kernel
lemma k3:(((((((a2 eg lc mf cj 32 33 11 Iy)&&(a2 24696063424 19327354112 5368709312 65535 32 32 5 dY))&&(a2 eg lc mf cj di 0x9a59669a68a38e3 11 Iz))&&(a2 eg lc mf cj 32 33 11 Ja))&&((((a2 eg lc mf cj 32 33 11 Jb)&&(a2 tj 60140293120 1077936704 io en 0x8a28a0 7 Jc))&&(a2 rj 53963918336 575144064 db 32 33 7 Jd))&&(a2 lz xg zw cr dn ad3 9 Lf)))&&((((a2 lz xg zw cr cx 0x8e3924924924921862 9 Lg)&&(a2 eg lc mf cj lr ze 11 Je))&&(a2 a9 gv lv cq dk 0x269e88e4924924925 14 Jf))&&(a2 ec jg kr cf 32 33 12 Jg)))&&((((a2 ec jg kr cf 32 33 12 Jh)&&(a2 ec jg kr cf 32 33 12 Ji))&&(a2 ec jg kr cf 32 33 12 Jj))&&(a2 ec jg kr cf 32 34 12 Jk)))=true:=by decide +kernel
lemma k4:(((((((a2 xi 51548261376 1077936192 mz 0 0 4 Jl)&&(a2 fv ww L0 mx da 0x924924924921 9 Lk))&&(a2 fv ww L0 mx dn ad2 9 Ll))&&(a2 xu 36515875074 5370282213 cr cx 0x8e38e4924924924862 9 Jm))&&((((a2 ep rx tc cl 32 32 10 Jn)&&(a2 wq 62287776770 1078461177 cl 2080 2145 10 Jo))&&(a2 23991508992 19662987264 4328521728 16383 32 32 5 dZ))&&(a2 ep rx tc cl da 0x9649259628a2 10 Jp)))&&((((a2 ep rx tc cl dy 0x239249658a28a2 10 Jq)&&(a2 ec jg kr cf ks wh 12 Jr))&&(a2 ya 27919738114 5374513885 cw 32 32 12 Js))&&(a2 a9 gv lv cq es 0x924925965 14 Jt)))&&((((a2 kw xj zr cz dn ad5 8 Dl)&&(a2 kw xj zr cz cx 0x8e38618618a28a28a2 8 Dm))&&(a2 de fe fs cy da uu 10 Ju))&&(a2 de fe fs cy 2080 2145 10 Jv)))=true:=by decide +kernel
lemma i8:(((((((a2 de fe fs cy 2080 2145 10 Jw)&&(a2 de fe fs cy da uu 10 Jx))&&(a2 de fe fs cy 32 33 10 Jy))&&(a2 de fe fs cy 32 33 10 Jz))&&((((a2 de fe fs cy 32 33 10 Ka)&&(a2 nt 28339150848 1112051712 cz er ac6 8 Kb))&&(a2 de fe fs cy ks wi 10 Cy))&&(a2 de fe fs cy ik aa6 10 Cz)))&&((((a2 fd rl tg ct 32 32 9 Kc)&&(a2 dc ey fk cl 2080 2081 10 Kd))&&(a2 dc ey fk cl eb 0x249638e1 10 Ke))&&(a2 fd rl tg ct en 0x8a38e0 8 Kf)))&&((((a2 dc ey fk cl da 0x8259659618a0 10 Kg)&&(a2 dc ey fk cl dy 0x209259659618a0 10 Kh))&&(a2 dc ey fk cl 32 32 10 Ki))&&(a2 dc ey fk cl 32 33 10 Kj)))=true:=by decide +kernel
lemma p8:(((((((a2 dc ey fk cl 32 33 10 Kk)&&(a2 dv lm mt dx 32 32 9 Kl))&&(a2 dc ey fk cl 32 32 10 Km))&&(a2 dc ey fk cl 32 32 10 Kn))&&((((a2 eo vn vi cr da 0x8618a28a28a2 8 Kp)&&(a2 dz nl o0 cr di 0x8218618a28a28a2 8 Di))&&(a2 dz nl o0 cr di 0x7e18618a28a28a2 8 Ed))&&(a2 dz nl o0 cr di 0x8618618a28a28a2 8 Ek)))&&((((a2 dz nl o0 cr da 0x8e18618a28a2 8 El)&&(a2 dc ey fk cl di 0x8249249248618a2 10 Kq))&&(a2 ri tm vu cj 2080 2081 10 eA))&&(a2 ri tm vu cj 2080 2080 10 eB)))&&((((a2 ri tm vu cj 2080 2081 10 eC)&&(a2 59992965120 54048063488 5944901632 dx eb 0x239248a0 9 eD))&&(a2 ri tm vu cj 32 32 10 eE))&&(a2 sf 19679936514 5408030741 cr es 0x9218a28a0 8 Kr)))=true:=by decide +kernel
lemma m1:(((((((a2 uq 8592310528 5369795136 db eb 0x228a2820 6 Ks)&&(a2 ri tm vu cj cx 0x8e38e49249249218a0 10 eF))&&(a2 31146235712 25772246272 5373989440 ct 32 32 8 eG))&&(a2 ek nv oz cz eb aa3 8 Dc))&&((((a2 ek nv oz cz eb aa3 8 Ea)&&(a2 ek nv oz cz dy 0x1f8e18628a28a2 8 Ei))&&(a2 ek nv oz cz da 0x8e18628a28a2 8 Ej))&&(a2 xe 51883543808 4837081140 dx 2080 2080 7 Kt)))&&((((a2 df fh fu cf ef 0x238e28a2921 11 Ku)&&(a2 df fh fu cf ef 0x269a38e3921 11 Kv))&&(a2 kg 28339077120 1112014848 io en 0x8a28a0 7 Kw))&&(a2 uh 19680026624 5408034816 cr da 0x8e48618a28a0 8 Kx)))&&((((a2 ul 19612639234 1107300369 db jz 0x21821 6 Ky)&&(a2 lh yd L2 cr eb 0x208618e3 8 Dj))&&(a2 lh yd L2 cr en 0x8618e3 8 Dk))&&(a2 df fh fu cf er ac7 11 Eq)))=true:=by decide +kernel
lemma w3:(((((((a2 df fh fu cf dk 0x259a68a28a28e38e3 11 Er)&&(a2 gj yf St ct cx 0x8249218618a28a28a2 8 Dg))&&(a2 gj yf St ct dk 0x249218618a28a28a2 8 Dh))&&(a2 df fh fu cf jy jx 11 Lh))&&((((a2 df fh fu cf ef 0x229248a28a3 11 Dt)&&(a2 df fh fu cf jy jx 11 Ee))&&(a2 df fh fu cf vt vs 11 Em))&&(a2 df fh fu cf ik aa4 11 En)))&&((((a2 rn rq tb cf 2080 2210 11 eH)&&(a2 rn rq tb cf 2080 2146 11 eI))&&(a2 rn rq tb cf 2080 2146 11 eJ))&&(a2 rr 36516030720 5370286272 cr jz 0x238e0 8 eK)))&&((((a2 33286123551 27917377538 5368746013 dx 2080 2210 7 eL)&&(a2 178923 141314 37609 io 0 0 5 eM))&&(a2 57996217728 53695483136 4300734592 db 32 32 5 eN))&&(a2 46171077355 45097297922 1073779433 cr eb 0x228618a2 7 Xw)))=true:=by decide +kernel
lemma Lm:(((((((a2 46171077355 45097297922 1073779433 cr jz 0x22861 7 Xx)&&(a2 61218459705 60140486656 1077973049 ct en 0x8a2820 7 eO))&&(a2 16106189775 10737443074 5368746701 cz 32 32 7 eP))&&(a2 rn rq tb cf re 0x8238e38e49669a68a38e38e1 11 eQ))&&((((a2 xl 45108060160 5370318848 ku ef 0x238e1861860 8 Xy)&&(a2 xl 45108060160 5370318848 ku es 0x821861860 8 Yd))&&(a2 xl 45108060160 5370318848 ku eb 0x21861860 8 Ye))&&(a2 50478382016 45108062464 ra cj es 0x9659618a0 10 eR)))&&((((a2 rn rq tb cf 32 32 11 eS)&&(a2 jn pn rb cz dk 0x238649249218628a2 8 Xv))&&(a2 jn pn rb cz di 0x7e49249218628a2 8 Xz))&&(a2 jn pn rb cz eb 0x228e1862 8 Ya)))&&((((a2 jn pn rb cz di 0x7e49249218628a2 8 Yb)&&(a2 jn pn rb cz ef 0x249218628a2 8 Yc))&&(a2 eu kv mh cl er ac9 9 Db))&&(a2 eu kv mh cl di 0x9249249228a28e3 9 Dv)))=true:=by decide +kernel
lemma M7:((((a2 eu kv mh cl zh zg 9 Eh)&&(a2 eu kv mh cl er ad0 9 Eo))&&(a2 eu kv mh cl es 0x8a28a38e3 9 Ep))&&((a2 rn rq tb cf cx 0x8e49259659658628e0 11 eT)&&(a2 a9 gv lv cq eh pt 14 Kz)))=true:=by decide +kernel
lemma q3D:a5 dg xk th 255 0 0 4 [] Sy ah=true:=by decide +kernel
lemma s0:V dg ah 4:=c0 (G (G i9)) a4 q3D
lemma s1:V sr ak 4:=O (G (G (G b4))) s0
lemma q3E:a5 fc 2214617088 4328521728 255 0 0 4 [] Sz ag=true:=by decide +kernel
lemma d6:V fc ag 4:=c0 (H (G i9)) a4 q3E
lemma r7:V gk ah 4:=O (H (G (G b4))) d6
lemma A5:V rc ak 4:=O (F (G (G b4))) r7
lemma g1:V dd ag 4:=O (I (G (G b4))) s0
lemma J8:V kb ak 4:=O (G (H (G b4))) g1
lemma q3F:a5 fr ac2 541069312 mz jz 0x228a2 7 [] Ta ax=true:=by decide +kernel
lemma r8:V fr ax 7:=c0 (F (G i9)) (E (a3 (H (H (G b4))) s1) (E (a3 (H (H (G b4))) A5) (E (a3 (H (H (G b4))) J8) a4))) q3F
lemma q3G:V ss aw 7:=O (F (H (G b4))) r8
lemma Tb:V mw aw 7:=O (I (H (G b4))) r8
lemma J5:V gi ah 4:=O (G (F (G b4))) s0
lemma i3:V ee ag 4:=O (H (F (G b4))) g1
lemma i4:V dq ag 4:=O (F (F (G b4))) i3
lemma Sb:V rg ah 4:=O (I (F (G b4))) i4
lemma Ao:V mu ao 4:=O (G (I (G b4))) i3
lemma q2s:V zi ah 4:=O (H (I (G b4))) Ao
lemma q2R:a5 mi 36516028416 5370286080 db jz 0x238e3 8 [] Rd aw=true:=by decide +kernel
lemma Sc:V mi aw 8:=c0 (I (G i9)) (E (a3 (F (I (G b4))) J5) (E (a3 (F (I (G b4))) Sb) (E (a3 (F (I (G b4))) q2s) a4))) q2R
lemma q3f:V 10385856 aw 8:=O (I (I (G b4))) Sc
lemma q2S:a5 kb 285540352 4198400 255 0 0 4 [] Re al=true:=by decide +kernel
lemma Ap:V kb al 4:=c0 (G (H i9)) a4 q2S
lemma R3:V vm ak 4:=O (G (G (H b4))) Ap
lemma q2T:a5 lw 285286402 33558545 gn 32 33 6 [] Rf ax=true:=by decide +kernel
lemma Aq:V lw ax 6:=c0 (H (H i9)) (E (a3 (H (H (G b4))) R3) a4) q2T
lemma Sd:V ox aw 6:=O (H (G (H b4))) Aq
lemma J6:V mu ah 4:=O (F (G (H b4))) s0
lemma Ar:V ow ar 4:=O (I (G (H b4))) Ap
lemma Rc:V sw ar 4:=O (G (H (H b4))) i4
lemma q2U:a5 gh 92694784 ab9 cr da 0x9659658e18a2 10 [] Rg aw=true:=by decide +kernel
lemma Se:V gh aw 10:=c0 (F (H i9)) (E q3G (E Tb (E q3f (E Sd (E (a3 (F (I (G b4))) J6) (E (a3 (H (H (H b4))) Ar) (E (a3 (F (I (G b4))) Sb) (E (a3 (H (H (H b4))) Rc) a4)))))))) q2U
lemma Sf:V kd bx 10:=O (F (H (H b4))) Se
lemma q3g:Z a9 bx 14 bx:=e3 e1 e4 (I (H (H b4))) Sf
lemma q2V:a5 ej ld mg cl 32 32 11 [] Rh bx=true:=by decide +kernel
lemma q3h:Z ej bx 11 []:=b2 (I (H i9)) (E Sf a4) q2V
lemma q2W:a5 dp zz zv mz 0 0 7 [] Ri au=true:=by decide +kernel
lemma n9:V dp au 7:=c0 (G (F i9)) a4 q2W
lemma Sg:V 6817434 ay 7:=O (G (F (H b4))) n9
lemma q2X:a5 fb 2214592512 4330094592 255 0 0 4 [] Rj ag=true:=by decide +kernel
lemma k7:V fb ag 4:=c0 (H (F i9)) a4 q2X
lemma q3i:V fb ai 4:=O (H (F (H b4))) k7
lemma Sh:V iw ai 4:=O (F (F (H b4))) i3
lemma As:V ee ai 4:=O (I (F (H b4))) g1
lemma q2Y:a5 gq 2164523008 1107820544 511 0 0 4 [] Rk ag=true:=by decide +kernel
lemma n0:V gq ag 4:=c0 (F (F i9)) a4 q2Y
lemma At:V wn an 4:=O (G (I (H b4))) n0
lemma q3j:V 7633633280 an 4:=O (H (I (H b4))) At
lemma q30:a5 dh yr aa1 gn 0 0 6 [] Rm ah=true:=by decide +kernel
lemma q2:V dh ah 6:=c0 (I (F i9)) a4 q30
lemma r3:V ei ag 6:=O (F (I (H b4))) q2
lemma r4:V ew ag 6:=O (I (I (H b4))) r3
lemma q2w:V ei an 6:=O (G (G (F b4))) r4
lemma q2Z:a5 pi 19679936512 5408030720 gc eb 0x218e38e3 8 [] Rl bi=true:=by decide +kernel
lemma R4:V pi bi 8:=c0 (G (I i9)) (E (a3 (H (G (F b4))) q3i) (E (a3 (H (G (F b4))) Sh) (E (a3 (H (G (F b4))) As) (E (a3 (F (G (F b4))) q3j) (E (a3 (F (G (F b4))) q2w) a4))))) q2Z
lemma q3k:V 436315802 ay 8:=O (I (G (F b4))) R4
lemma q3l:V ew an 6:=O (G (H (F b4))) r3
lemma Au:V dq ao 4:=O (H (H (F b4))) i4
lemma q31:a5 dh yr aa1 gn 0 0 5 [] Rn X=true:=by decide +kernel
lemma q3:a6 dh 5:=g9 (H (I i9)) a4 q31
lemma D0:a6 ew 5:=a7 (O (F (H (F b4))) (a1 q3))
lemma z8:a6 gz 5:=a7 (O (I (H (F b4))) (a1 D0))
lemma Av:V uk ak 4:=O (G (F (F b4))) k7
lemma Mo:V s8 an 4:=O (H (F (F b4))) Av
lemma q32:a5 fx 36591110400 5939134656 gc en 0x8e28e1 8 [] Ro au=true:=by decide +kernel
lemma q3m:V fx au 8:=c0 (F (I i9)) (E (a3 (F (F (F b4))) q3l) (E (a3 (I (F (F b4))) Au) (E (Y 3965 z8) (E (a3 (F (F (F b4))) Mo) a4)))) q32
lemma q3n:V 443129882 ay 8:=O (G (I (F b4))) q3m
lemma R5:V s7 an 4:=O (H (I (F b4))) Av
lemma Aw:V wo aq 4:=O (F (I (F b4))) R5
lemma q2x:V 74898 ak 4:=O (I (I (F b4))) i3
lemma q33:a5 sx 404825090 38306456 dx eb 0x25961862 10 [] Rp ay=true:=by decide +kernel
lemma R6:V sx ay 10:=c0 (I (I i9)) (E Sg (E q3k (E q3n (E (a3 (G (G (I b4))) Aw) (E (a3 (H (G (I b4))) q2x) a4))))) q33
lemma Ax:V nc bz 10:=O (F (G (I b4))) R6
lemma q3o:V 15270937486 bc 10:=O (I (G (I b4))) Ax
lemma q34:a5 ej ld mg cl 32 32 11 [ci] Rq bc=true:=by decide +kernel
lemma q3p:Z ej bc 11 [ci]:=b2 (G (G j0)) (E q3o a4) q34
lemma q3q:V ka au 7:=O (G (H (I b4))) n9
lemma q3r:V gk aF 4:=O (H (H (I b4))) Ap
lemma q3s:V 12888048384 ao 4:=O (F (H (I b4))) n0
lemma q35:a5 fg 25771902208 zy gn 2080 2210 7 [] Rr bc=true:=by decide +kernel
lemma R7:V fg bc 7:=c0 (H (G j0)) (E (a3 (I (H (I b4))) q3r) (E (a3 (G (F (I b4))) q3s) a4)) q35
lemma q3t:V mj au 7:=O (H (F (I b4))) R7
lemma Si:V rv au 7:=O (F (F (I b4))) n9
lemma Sj:V ab8 ai 6:=O (I (F (I b4))) r4
lemma q3u:V vh ai 4:=O (G (I (I b4))) i4
lemma q3v:V sw ai 4:=O (H (I (I b4))) A5
lemma q36:a5 iu 25772163072 th 255 0 0 4 [] Rs al=true:=by decide +kernel
lemma Sk:V iu al 4:=c0 (F (G j0)) a4 q36
lemma q3w:V px ai 4:=O (F (I (I b4))) Sk
lemma Sl:V 50344128 ai 4:=O (I (I (I b4))) k7
lemma Sm:V ov ai 4:=O (G (G (G c3))) g1
lemma Sn:V sv ai 4:=O (H (G (G c3))) A5
lemma So:V ow ai 4:=O (F (G (G c3))) d6
lemma Sp:V ab5 ai 4:=O (I (G (G c3))) g1
lemma Sq:V ac4 ai 4:=O (G (H (G c3))) g1
lemma q37:a5 nd 2164269056 L7 511 0 0 3 [] Rt X=true:=by decide +kernel
lemma D1:a6 nd 3:=g9 (I (G j0)) a4 q37
lemma q38:a5 jw 2231394304 5402267648 gn 32 33 5 [] Ru X=true:=by decide +kernel
lemma r5:a6 jw 5:=g9 (G (H j0)) (E D1 a4) q38
lemma R8:a6 se 5:=a7 (O (H (H (G c3))) (a1 r5))
lemma Sr:a6 it 5:=a7 (O (F (H (G c3))) (a1 R8))
lemma v2:a6 fg 5:=a7 (O (I (H (G c3))) (a1 Sr))
lemma z9:a6 jj 5:=a7 (O (G (F (G c3))) (a1 v2))
lemma x3:a6 fy 5:=a7 (O (H (F (G c3))) (a1 z9))
lemma R9:a6 vw 5:=a7 (O (F (F (G c3))) (a1 x3))
lemma Ay:a6 ox 5:=a7 (O (I (F (G c3))) (a1 R9))
lemma q39:a5 ig 10938769408 4328554496 mz 0 0 5 [] Rv X=true:=by decide +kernel
lemma S0:a6 ig 5:=g9 (H (H j0)) a4 q39
lemma D2:a6 fr 5:=a7 (O (G (I (G c3))) (a1 S0))
lemma D3:a6 pv 5:=a7 (O (H (I (G c3))) (a1 D2))
lemma Ss:a6 ss 5:=a7 (O (F (I (G c3))) (a1 D3))
lemma q3a:a5 im 92539136 ac0 gc 32 32 6 [] Rw X=true:=by decide +kernel
lemma A0:a6 im 6:=g9 (F (H j0)) (E Ss a4) q3a
lemma J7:V js ag 4:=O (I (I (G c3))) i4
lemma r6:V fq ag 4:=O (G (G (H c3))) i3
lemma q3b:a5 iy 10957881344 5403836416 db jz 0x228a0 7 [] Rx ag=true:=by decide +kernel
lemma S1:V iy ag 7:=c0 (I (H j0)) (E r3 (E J7 (E r6 a4))) q3b
lemma q3x:V 654473664 ai 7:=O (H (G (H c3))) S1
set_option maxHeartbeats 0 in
lemma q3c:a5 gh 92694784 ab9 cr dn ad4 9 [] Ry ai=true:=by decide +kernel
lemma q3y:V gh ai 9:=c0 (G (F j0)) (E Sj (E q3u (E q3v (E q3w (E Sl (E Sm (E Sn (E So (E Sp (E Sq (E (Y 4079 Ay) (E (Y 4079 A0) (E q3x a4))))))))))))) q3c
lemma Su:V kd ao 9:=O (F (G (H c3))) q3y
lemma q3d:a5 ej ld mg cl en 0x8638e3 11 [co,ci] Rz au=true:=by decide +kernel
lemma q3z:Z ej au 11 [co,ci]:=b2 (H (F j0)) (E q3q (E q3t (E Si (E (a3 (I (F (F b4))) Su) a4)))) q3d
lemma Sv:V ab0 az 7:=O (I (G (H c3))) r8
lemma Sw:V xm az 7:=O (G (H (H c3))) r8
lemma j7:V du ah 4:=O (H (H (H c3))) k7
lemma o1:V du ag 4:=O (F (H (H c3))) j7
lemma q3A:V 704645760 aF 4:=O (I (H (H c3))) o1
lemma o3:V je ag 4:=O (G (F (H c3))) k7
lemma Sx:V ac3 ai 4:=O (H (F (H c3))) o3
lemma q3e:a5 ou 134359040 570458752 gn 2080 2210 7 [] Sa bs=true:=by decide +kernel
lemma Az:V ou bs 7:=c0 (F (F j0)) (E (a3 (F (F (H c3))) q3A) (E (a3 (I (F (H c3))) Sx) a4)) q3e
lemma V7:V ja az 7:=O (G (I (H c3))) Az
lemma q7:a6 ga 5:=a7 (O (H (I (H c3))) (a1 D0))
lemma u3:a6 gb 5:=a7 (O (F (I (H c3))) (a1 q7))
lemma Ln:a6 fz 5:=a7 (O (I (I (H c3))) (a1 q3))
lemma eY:a5 ml 25772164352 5373952576 gc en 0x861861 7 [] Ey X=true:=by decide +kernel
lemma G7:a6 ml 7:=g9 (I (F j0)) (E u3 (E Sr (E v2 (E Ln a4)))) eY
lemma w5:a6 lg 7:=a7 (O (G (G (F c3))) (a1 G7))
lemma V8:a6 uc 7:=a7 (O (H (G (F c3))) (a1 w5))
lemma Lo:a6 xw 7:=a7 (O (F (G (F c3))) (a1 V8))
lemma eZ:a5 ej ld mg cl en 0x8e38e3 11 [ch,co,ci] Ez az=true:=by decide +kernel
lemma mB:Z ej az 11 [ch,co,ci]:=b2 (G (I j0)) (E Sv (E Sw (E V7 (E (Y 3837 Lo) a4)))) eZ
lemma V9:V jl ah 6:=O (I (G (F c3))) q2
lemma B6:V wl ah 4:=O (G (H (F c3))) j7
lemma Lp:V 4457553 ah 4:=O (H (H (F c3))) j7
lemma Lq:V yu ah 4:=O (F (H (F c3))) j7
lemma W6:V dh aN 7:=O (I (H (F c3))) V7
lemma Yy:a5 ds yq aa0 db ef 0x208e38e3861 8 [] Dp aN=true:=by decide +kernel
lemma bO:Z ds aN 8 []:=b2 (H (I j0)) (E (a3 (G (F (F c3))) V9) (E (a3 (G (F (F c3))) q2) (E (a3 (G (F (F c3))) B6) (E (a3 (G (F (F c3))) Lp) (E (a3 (G (F (F c3))) Lq) (E (a3 (G (F (F c3))) j7) (E W6 a4))))))) Yy
lemma Yz:a5 ds yq aa0 db es 0x8e38e3861 8 [ck] Dq ah=true:=by decide +kernel
lemma bP:Z ds ah 8 [ck]:=b2 (F (I j0)) (E V9 (E q2 (E B6 (E Lp (E Lq (E j7 a4)))))) Yz
lemma bQ:Z ds ah 8 []:=b6 ck (H (F (F c3))) bO (b5 (F (F (F c3))) bP)
lemma B7:V ds ah 8:=f5 bQ
lemma q8:V et ag 8:=O (I (F (F c3))) B7
lemma Lr:V kl ap 8:=O (G (I (F c3))) q8
lemma mC:V 15036056462 ao 8:=O (H (I (F c3))) Lr
lemma fA:a5 jv 285548544 38277120 gn 0 0 6 [] Fa al=true:=by decide +kernel
lemma M8:V jv al 6:=c0 (I (I j0)) a4 fA
lemma m9:V el ag 6:=O (F (I (F c3))) M8
lemma W0:V wm ah 4:=O (I (I (F c3))) j7
lemma x9:a6 ly 3:=a7 (O (G (G (I c3))) (a1 D1))
lemma M9:a6 sg 3:=a7 (O (H (G (I c3))) (a1 x9))
lemma mD:a6 8915106 3:=a7 (O (F (G (I c3))) (a1 M9))
lemma fB:a5 su 25430018 570949857 db jz 0x238a2 7 [] Fb ah=true:=by decide +kernel
lemma N0:V su ah 7:=c0 (G (G j1)) (E W0 (E B6 (E (Y 4087 mD) a4))) fB
lemma y0:V ds ag 7:=O (I (G (I c3))) N0
lemma N1:V ix ag 4:=O (G (H (I c3))) d6
lemma N2:V iw ag 4:=O (H (H (I c3))) i3
lemma fC:a5 dg xk th 255 0 0 3 [] Fc X=true:=by decide +kernel
lemma mE:a6 dg 3:=g9 (H (G j1)) a4 fC
lemma Ls:a6 oa 3:=a7 (O (F (H (I c3))) (a1 mE))
lemma fD:a5 pl 19327354112 4300734592 gn 32 32 4 [] Fd X=true:=by decide +kernel
lemma W1:a6 pl 4:=g9 (F (G j1)) (E Ls a4) fD
lemma w6:a6 ll 4:=a7 (O (I (H (I c3))) (a1 W1))
lemma G8:a6 py 4:=a7 (O (G (F (I c3))) (a1 w6))
lemma mF:a6 ug 4:=a7 (O (H (F (I c3))) (a1 G8))
lemma N3:a6 sh 4:=a7 (O (F (F (I c3))) (a1 mF))
lemma Ma:V yy ao 4:=O (I (F (I c3))) k7
lemma Mb:V s9 ao 4:=O (G (I (I c3))) n0
lemma fM:a5 gl 10737418498 4294967948 gn 2080 2210 7 [] Fm az=true:=by decide +kernel
lemma O0:V gl az 7:=c0 (I (G j1)) (E (a3 (H (I (I c3))) Ma) (E (a3 (H (I (I c3))) Mb) a4)) fM
lemma Mh:V fz aN 7:=O (F (I (I c3))) O0
lemma B8:V lu ag 4:=O (I (I (I c3))) k7
lemma fE:a5 dp zz zv mz 2080 2080 5 [] Fe ag=true:=by decide +kernel
lemma Lv:V dp ag 5:=c0 (G (H j1)) (E B8 (E o1 a4)) fE
lemma y1:V dp ah 5:=O (G (G (G a8))) Lv
lemma Mi:a6 5506368 3:=a7 (O (H (G (G a8))) (a1 M9))
lemma Ym:a5 ev ob oy db da 0x9228e49208e0 8 [] Dd aN=true:=by decide +kernel
lemma aP:Z ev aN 8 []:=b2 (H (H j1)) (E W6 (E (a3 (G (F (F c3))) j7) (E Mh (E (Y 4023 M9) (E (Y 4023 Ls) (E (Y 4023 W1) (E (a3 (G (F (F c3))) y1) (E (Y 4023 Mi) a4)))))))) Ym
lemma Zf:a5 ev ob oy db jz 0x238e1 8 [ck] Dw bh=true:=by decide +kernel
lemma cA:Z ev bh 8 [ck]:=b2 (F (H j1)) (E (a3 (F (G (G a8))) q2) (E (a3 (F (G (G a8))) j7) (E (a3 (I (G (G a8))) R5) a4))) Zf
lemma Md:V fz ah 6:=O (G (H (G a8))) q2
lemma dF:V te ah 4:=O (H (H (G a8))) Aw
set_option maxHeartbeats 0 in
lemma Zg:a5 ev ob oy db en 0x8e4861 8 [ck,ch] Dx ah=true:=by decide +kernel
lemma cB:Z ev ah 8 [ck,ch]:=b2 (I (H j1)) (E q2 (E Md (E (Y 4087 Mi) (E dF a4)))) Zg
lemma aQ:Z ev ah 8 [ck]:=b6 ch (F (H (G a8))) cA (b5 (I (H (G a8))) cB)
lemma aR:Z ev ah 8 []:=b6 ck (H (F (F c3))) aP (b5 (F (F (F c3))) aQ)
lemma H0:V ev ah 8:=f5 aR
lemma O1:V zl al 8:=O (G (F (G a8))) H0
lemma W9:V ds al 8:=O (H (F (G a8))) O1
lemma Yj:a5 dv lm mt dx dy 0x20924924924862 9 [] Da bk=true:=by decide +kernel
lemma aE:Z dv bk 9 []:=b2 (G (F j1)) (E (a3 (F (F (G a8))) m9) (E (a3 (F (F (G a8))) y0) (E (a3 (F (F (G a8))) o1) (E (a3 (F (F (G a8))) o3) (E (a3 (F (F (G a8))) N1) (E (a3 (F (F (G a8))) n0) (E (a3 (F (F (G a8))) N2) (E (Y 3999 N3) (E (a3 (I (F (G a8))) W9) a4))))))))) Yj
lemma O5:V fy an 6:=O (G (I (G a8))) M8
lemma Ah:V jk an 6:=O (H (I (G a8))) O5
lemma Zd:a5 dv lm mt dx eb 0x22924862 9 [ck] Du bo=true:=by decide +kernel
lemma bW:Z dv bo 9 [ck]:=b2 (H (F j1)) (E (a3 (F (I (G a8))) m9) (E (a3 (F (I (G a8))) y0) (E (a3 (F (I (G a8))) o1) (E (a3 (F (I (G a8))) n0) (E (a3 (I (I (G a8))) Ah) a4))))) Zd
lemma Ab:V um ak 4:=O (G (G (H a8))) i4
lemma Q5:V si ak 4:=O (H (G (H a8))) g1
lemma Nj:V jv aj 6:=O (F (G (H a8))) m9
lemma Nk:V 4526097 aj 4:=O (I (G (H a8))) R5
lemma hG:a5 ju 285548546 38277137 gc eb 0x238e3861 8 [] Hd ax=true:=by decide +kernel
lemma Nl:V ju ax 8:=c0 (F (F j1)) (E (a3 (G (H (H a8))) Nj) (E Aq (E (a3 (H (H (G b4))) J8) (E (a3 (G (H (H a8))) Nk) (E (a3 (H (H (G b4))) R3) a4))))) hG
lemma Es:V fp bn 8:=O (H (H (H a8))) Nl
lemma Zo:a5 dv lm mt dx dk 0x20924924924924862 9 [ck,ch] Ef bn=true:=by decide +kernel
lemma cM:Z dv bn 9 [ck,ch]:=b2 (I (F j1)) (E (a3 (F (H (H a8))) m9) (E (a3 (F (H (H a8))) y0) (E (a3 (F (H (H a8))) o1) (E (a3 (F (H (H a8))) o3) (E (a3 (F (H (H a8))) N1) (E (a3 (F (H (H a8))) n0) (E (a3 (F (H (H a8))) N2) (E (Y 3039 N3) (E (a3 (I (H (H a8))) Ab) (E (a3 (I (H (H a8))) Q5) (E Es a4))))))))))) Zo
set_option maxHeartbeats 0 in
lemma Zp:a5 dv lm mt dx ef 0x24924924862 9 [ck,ch,cp] Eg ag=true:=by decide +kernel
lemma cN:Z dv ag 9 [ck,ch,cp]:=b2 (G (I j1)) (E m9 (E y0 (E o1 (E N1 (E n0 (E N2 (E (Y 4063 N3) a4))))))) Zp
lemma bX:Z dv ag 9 [ck,ch]:=b6 cp (G (F (H a8))) cM (b5 (H (F (H a8))) cN)
lemma aG:Z dv ag 9 [ck]:=b6 ch (F (F (H a8))) bW (b5 (I (H (G a8))) bX)
lemma aH:Z dv ag 9 []:=b6 ck (I (F (H a8))) aE (b5 (F (F (F c3))) aG)
lemma mG:V dv ag 9:=f5 aH
lemma Lt:V ir aF 9:=O (G (I (H a8))) mG
lemma Lu:V ir ak 9:=O (H (I (H a8))) Lt
lemma mH:V 41449687462 ao 9:=O (F (I (H a8))) Lu
lemma mI:V 587345955 ai 6:=O (I (I (H a8))) r4
lemma mJ:V 117469191 ai 6:=O (G (G (F a8))) m9
lemma mK:V ac5 ai 4:=O (H (G (F a8))) d6
lemma mL:V vg ai 5:=O (F (G (F a8))) Lv
lemma mM:V 102236166 ai 4:=O (I (G (F a8))) k7
lemma y2:a6 rh 5:=a7 (O (G (H (F a8))) (a1 q3))
lemma Qh:a6 ab6 5:=a7 (O (H (H (F a8))) (a1 y2))
set_option maxHeartbeats 0 in
lemma fF:a5 pw 92692482 572002341 ct dk 0x239239249249248a2 9 [] Ff ai=true:=by decide +kernel
lemma mN:V pw ai 9:=c0 (H (I j1)) (E mI (E mJ (E mK (E Sm (E Sn (E So (E Sp (E Sq (E mL (E mM (E (Y 4079 Qh) a4))))))))))) fF
lemma Lw:V cv al 9:=O (F (H (F a8))) mN
lemma Lx:V cv ap 9:=O (I (H (F a8))) Lw
lemma mO:V ky ao 9:=O (G (F (F a8))) Lx
lemma N4:V va ah 4:=O (H (F (F a8))) s0
lemma W2:V wp ah 4:=O (F (F (F a8))) r7
lemma N5:V ot ah 4:=O (I (F (F a8))) r7
lemma B9:V s3 ah 4:=O (G (I (F a8))) s0
lemma C0:a6 pu 5:=a7 (O (H (I (F a8))) (a1 q7))
lemma W3:a6 vp 5:=a7 (O (F (I (F a8))) (a1 C0))
lemma W4:a6 vr 5:=a7 (O (I (I (F a8))) (a1 W3))
lemma N6:a6 vl 5:=a7 (O (G (G (I a8))) (a1 W4))
lemma Ly:V sq ah 5:=O (H (G (I a8))) y1
lemma Lz:V vy ah 5:=O (F (G (I a8))) y1
lemma p9:a6 mq 5:=a7 (O (I (G (I a8))) (a1 y2))
lemma lA:a5 wk ac2 541069361 gc 32 32 6 [] Ko X=true:=by decide +kernel
lemma Qj:a6 wk 6:=g9 (F (I j1)) (E D2 a4) lA
lemma u8:a6 mv 6:=a7 (O (G (H (I a8))) (a1 Qj))
lemma Qd:V so an 8:=O (H (H (I a8))) H0
lemma lU:a5 eo vn vi cr dn ad6 9 [] Li bh=true:=by decide +kernel
lemma q2L:Z eo bh 9 []:=b2 (I (I j1)) (E (a3 (F (G (G a8))) N0) (E (a3 (F (G (G a8))) N4) (E (a3 (F (G (G a8))) W2) (E (a3 (F (G (G a8))) N5) (E (a3 (F (G (G a8))) B9) (E (Y 3959 N6) (E (a3 (F (G (G a8))) Ly) (E (a3 (F (G (G a8))) Lz) (E (Y 3959 p9) (E (a3 (F (G (G a8))) W0) (E (a3 (F (G (G a8))) B6) (E (Y 3959 u8) (E (a3 (I (G (G a8))) Qd) a4))))))))))))) lU
set_option maxHeartbeats 0 in
lemma lV:a5 eo vn vi cr cx 0x8a49238e38e4924921 9 [ch] Lj ah=true:=by decide +kernel
lemma q2M:Z eo ah 9 [ch]:=b2 (G (G j2)) (E N0 (E N4 (E W2 (E N5 (E B9 (E (Y 4087 N6) (E Ly (E Lz (E (Y 4087 p9) (E W0 (E B6 (E (Y 4087 u8) a4)))))))))))) lV
lemma q2N:Z eo ah 9 []:=b6 ch (F (H (G a8))) q2L (b5 (F (H (I a8))) q2M)
lemma N7:V eo ah 9:=f5 q2N
lemma N8:V eo ak 9:=O (I (H (I a8))) N7
lemma mP:V 783813550 ao 9:=O (G (F (I a8))) N8
lemma n7:a6 jd 7:=a7 (O (H (F (I a8))) (a1 G7))
lemma mQ:a6 15267267470 7:=a7 (O (F (F (I a8))) (a1 n7))
lemma q9:V jq ag 4:=O (I (F (I a8))) d6
lemma q0:V gp ag 4:=O (G (I (I a8))) q9
lemma mR:V 43620764160 ao 4:=O (H (I (I a8))) q0
lemma mS:V pe ao 4:=O (F (I (I a8))) q0
lemma mT:V lu ao 4:=O (I (I (I a8))) k7
lemma mU:V 204473088 ao 4:=O (G (G (G c2))) q9
lemma mV:V 11537152 ao 4:=O (H (G (G c2))) i4
lemma mW:V 3146508 ao 4:=O (F (G (G c2))) o3
lemma mX:V 1573254 ao 4:=O (I (G (G c2))) k7
lemma N9:a6 wc 5:=a7 (O (G (H (G c2))) (a1 y2))
lemma mY:a6 vo 5:=a7 (O (H (H (G c2))) (a1 q7))
set_option maxHeartbeats 0 in
lemma fG:a5 ej ld mg cl lr zf 11 [ch,cs,co,ci] Fg ao=true:=by decide +kernel
lemma mZ:Z ej ao 11 [ch,cs,co,ci]:=b2 (H (G j2)) (E mC (E mH (E Su (E mO (E mP (E (Y 4093 mQ) (E mR (E Au (E mS (E Ma (E mT (E Mb (E mU (E mV (E mW (E mX (E (Y 4093 N9) (E (Y 4093 mY) a4)))))))))))))))))) fG
lemma nA:Z ej ao 11 [ch,co,ci]:=b6 cs (F (H (G c2))) mB (b5 (I (H (G c2))) mZ)
lemma nB:Z ej ao 11 [co,ci]:=b6 ch (G (F (G c2))) q3z (b5 (H (F (G c2))) nA)
lemma nC:Z ej ao 11 [ci]:=b6 co (F (F (G c2))) q3p (b5 (I (F (G c2))) nB)
lemma nD:Z ej ao 11 []:=b6 ci (G (I (G c2))) q3h (b5 (H (I (G c2))) nC)
lemma W5:V ej ao 11:=f5 nD
lemma nE:Z a9 bc 14 bc:=e3 e1 e4 (F (I (G c2))) (a3 (G (F (I b4))) W5)
lemma fH:a5 ka 134219778 570426024 mz 0 0 7 [] Fh bi=true:=by decide +kernel
lemma Mc:V ka bi 7:=c0 (F (G j2)) a4 fH
lemma nF:V 1835463 bj 7:=O (I (I (G c2))) Mc
lemma nG:V vy bj 7:=O (G (G (H c2))) Mc
lemma fI:a5 yo 17180132608 5373952085 io 32 32 7 [] Fi ah=true:=by decide +kernel
lemma nH:V yo ah 7:=c0 (I (G j2)) (E Md a4) fI
lemma nI:V pk al 7:=O (H (G (H c2))) nH
lemma G9:V ic al 6:=O (F (G (H c2))) r3
lemma Me:V fz al 6:=O (I (G (H c2))) G9
lemma fJ:a5 ib 19327354114 4300734612 db 2080 2144 6 [] Fj X=true:=by decide +kernel
lemma u4:a6 ib 6:=g9 (G (H j2)) (E z9 (E W1 a4)) fJ
lemma w7:a6 fo 6:=a7 (O (G (H (H c2))) (a1 u4))
lemma Mf:a6 lp 6:=a7 (O (H (H (H c2))) (a1 w7))
lemma nJ:a6 sj 6:=a7 (O (F (H (H c2))) (a1 Mf))
lemma Mg:a6 yl 6:=a7 (O (I (H (H c2))) (a1 nJ))
lemma Mm:V 1331205 aj 4:=O (G (F (H c2))) o3
lemma fX:a5 td 278528 5369761797 4095 32 32 5 [] Fx aj=true:=by decide +kernel
lemma W8:V td aj 5:=c0 (H (H j2)) (E Mm a4) fX
lemma q2h:V 6029335 al 5:=O (H (F (H c2))) W8
set_option maxHeartbeats 0 in
lemma fK:a5 nx 19327616258 5374476501 cz es 0x9238e28a2 10 [] Fk bj=true:=by decide +kernel
lemma nK:V nx bj 10:=c0 (F (H j2)) (E nF (E nG (E (a3 (F (F (H c2))) nI) (E (a3 (F (F (H c2))) Me) (E (Y 4030 Mg) (E (a3 (F (F (H c2))) q2h) a4)))))) fK
lemma fL:a5 dr jm kp cj 32 32 11 [] Fl bj=true:=by decide +kernel
lemma nL:Z dr bj 11 []:=b2 (I (H j2)) (E nK a4) fL
lemma nM:V zo aN 7:=O (I (F (H c2))) O0
lemma nN:V gg aN 7:=O (G (I (H c2))) O0
lemma nO:V tf aN 7:=O (H (I (H c2))) O0
lemma fN:a5 dr jm kp cj eb 0x248e38e3 11 [63] Fn aN=true:=by decide +kernel
lemma nP:Z dr aN 11 [63]:=b2 (G (F j2)) (E (nM) (E (nN) (E (Mh) (E (W6) (E (q3B (by decide) (nO)) a4))))) fN
lemma O2:V kl ao 8:=O (F (I (H c2))) H0
lemma nQ:V ab4 aq 8:=O (I (I (H c2))) O2
lemma fO:a5 aa7 360972290 576192565 ku 32 32 9 [] Fo bj=true:=by decide +kernel
lemma nR:V aa7 bj 9:=c0 (H (F j2)) (E (a3 (G (G (F c2))) nQ) a4) fO
lemma nS:V 7518056903 bg 9:=O (H (G (F c2))) nR
lemma nT:V pu ah 6:=O (F (G (F c2))) q2
lemma nU:V vp ah 6:=O (I (G (F c2))) r4
lemma nV:V ic ah 6:=O (G (H (F c2))) r3
lemma Mj:V gg ah 6:=O (H (H (F c2))) r3
lemma O3:V zk al 4:=O (F (H (F c2))) At
lemma nW:V 18258137088 ah 4:=O (I (H (F c2))) O3
lemma fP:a5 lk 19327705090 5374480405 cr es 0x9228a28a2 9 [] Fp ah=true:=by decide +kernel
lemma Mk:V lk ah 9:=c0 (F (F j2)) (E nT (E V9 (E nU (E nV (E Mj (E nW a4)))))) fP
lemma W7:V lk al 9:=O (G (F (F c2))) Mk
lemma H1:V et an 8:=O (H (F (F c2))) O1
lemma H2:V il al 8:=O (F (F (F c2))) H1
lemma fQ:a5 kk yp zt ct 32 32 9 [] Fq al=true:=by decide +kernel
lemma nX:V kk al 9:=c0 (I (F j2)) (E H2 a4) fQ
lemma fR:a5 dd 10737442816 4295000064 255 0 0 3 [] Fr X=true:=by decide +kernel
lemma Ml:a6 dd 3:=g9 (G (I j2)) a4 fR
lemma nY:a6 ij 3:=a7 (O (I (F (F c2))) (a1 Ml))
lemma fS:a5 jc 10888413184 1107296960 gn 32 33 5 [] Fs bc=true:=by decide +kernel
lemma H3:V jc bc 5:=c0 (H (I j2)) (E (Y 3581 nY) a4) fS
lemma nZ:V 822284337 ay 5:=O (G (I (F c2))) H3
lemma oA:V 56706990132 ay 5:=O (H (I (F c2))) H3
lemma fT:a5 yn 17532272640 5368713237 gc 0 0 5 [] Ft ay=true:=by decide +kernel
lemma oB:V yn ay 5:=c0 (F (I j2)) a4 fT
lemma fU:a5 wy 51892142080 5905584181 ct jz 0x228a2 8 [] Fu ay=true:=by decide +kernel
lemma oC:V wy ay 8:=c0 (I (I j2)) (E nZ (E oA (E oB a4))) fU
lemma oD:V 24696157655 bg 8:=O (F (I (F c2))) oC
lemma q2n:V 7516221888 bg 5:=O (I (I (F c2))) H3
lemma q2o:V 29127 bg 5:=O (G (G (I c2))) H3
set_option maxHeartbeats 0 in
lemma fV:a5 dr jm kp cj dk 0x269659a68a4861862 11 [63,cn] Fv bg=true:=by decide +kernel
lemma oE:Z dr bg 11 [63,cn]:=b2 (G (G j3)) (E (a3 (H (G (I c2))) O1) (E nS (E (a3 (H (G (I c2))) W7) (E (a3 (H (G (I c2))) nX) (E (a3 (H (G (I c2))) G9) (E oD (E (a3 (F (G (I c2))) Mm) (E (a3 (F (G (I c2))) Nk) (E q2n (E q2o (E (a3 (H (G (I c2))) O3) a4))))))))))) fV
lemma Mn:V nf ah 4:=O (I (G (I c2))) n0
lemma fW:a5 pk 19327614978 5374476309 io 32 34 7 [] Fw bh=true:=by decide +kernel
lemma oF:V pk bh 7:=c0 (H (G j3)) (E (a3 (F (G (G a8))) Mn) a4) fW
lemma oG:V 16106128335 au 7:=O (G (H (I c2))) oF
lemma oH:V 975 an 5:=O (H (H (I c2))) W8
lemma y4:V jp ag 6:=O (F (H (I c2))) m9
lemma jD:a5 ln 10737443072 5368746688 db 32 32 7 [] Ir ag=true:=by decide +kernel
lemma P7:V ln ag 7:=c0 (F (G j3)) (E y4 a4) jD
lemma Pm:V rt ah 7:=O (I (H (I c2))) P7
lemma Q4:V fo ak 7:=O (G (F (I c2))) Pm
lemma dL:V 11995755200 an 7:=O (H (F (I c2))) Q4
lemma dM:V lp an 7:=O (F (F (I c2))) dL
lemma fY:a5 jn pn rb cz es 0x8a49628a2 10 [] Fy au=true:=by decide +kernel
lemma Mp:V jn au 10:=c0 (I (G j3)) (E Si (E n9 (E oG (E (a3 (F (F (F b4))) Mo) (E (a3 (F (F (F b4))) oH) (E (a3 (F (F (F b4))) dM) a4)))))) fY
lemma oI:V nx bR 10:=O (I (F (I c2))) Mp
lemma fZ:a5 dr jm kp cj 32 32 11 [63,dm,cn] Fz bR=true:=by decide +kernel
lemma oJ:Z dr bR 11 [63,dm,cn]:=b2 (G (H j3)) (E oI a4) fZ
lemma oK:V il ah 8:=O (G (I (I c2))) q8
lemma oL:V tf ah 6:=O (H (I (I c2))) q2
lemma oM:V zo ah 6:=O (F (I (I c2))) r3
lemma oN:V 3222024192 ah 4:=O (I (I (I c2))) n0
lemma q2i:a6 1863680 3:=a7 (O (G (G (G c6))) (a1 x9))
set_option maxHeartbeats 0 in
lemma gA:a5 kk yp zt ct dy 0x269658e38e3861 10 [] Ga bh=true:=by decide +kernel
lemma oO:V kk bh 10:=c0 (H (H j3)) (E (a3 (F (G (G a8))) H0) (E (a3 (F (G (G a8))) oK) (E (a3 (F (G (G a8))) oL) (E (a3 (F (G (G a8))) q2) (E (a3 (F (G (G a8))) oM) (E (a3 (F (G (G a8))) Mj) (E (a3 (I (G (G a8))) R5) (E (a3 (F (G (G a8))) oN) (E (Y 3959 q2i) a4))))))))) gA
lemma oP:V kk bk 10:=O (H (G (G c6))) oO
lemma gB:a5 dr jm kp cj 32 32 11 [63,4032,dm,cn] Gb bk=true:=by decide +kernel
lemma oQ:Z dr bk 11 [63,4032,dm,cn]:=b2 (F (H j3)) (E oP a4) gB
lemma oR:V tf al 6:=O (F (G (G c6))) G9
set_option maxHeartbeats 0 in
lemma gC:a5 dr jm kp cj dy 0x249a49248628a2 11 [63,4032,dm,cn,cg] Gc al=true:=by decide +kernel
lemma oS:Z dr al 11 [63,4032,dm,cn,cg]:=b2 (I (H j3)) (E W9 (E O1 (E H2 (E W7 (E Me (E oR (E G9 (E O3 (E (Y 4031 Mg) a4))))))))) gC
lemma oT:Z dr al 11 [63,4032,dm,cn]:=b6 cg (I (G (G c6))) oQ (b5 (G (H (G c6))) oS)
lemma oU:Z dr al 11 [63,dm,cn]:=b6 4032 (H (H (G c6))) oJ (b5 (F (H (G c6))) oT)
lemma oV:Z dr al 11 [63,cn]:=b6 dm (I (H (G c6))) oE (b5 (G (F (G c6))) oU)
lemma oW:Z dr al 11 [63]:=b6 cn (H (F (G c6))) nP (b5 (F (F (G c6))) oV)
lemma oX:Z dr al 11 []:=b6 63 (I (F (G c6))) nL (b5 (G (I (G c6))) oW)
lemma H4:V dr al 11:=f5 oX
lemma oY:Z a9 bR 14 bR:=e3 e1 e4 (H (I (G c6))) (a3 (F (I (G c6))) H4)
lemma oZ:V 954433536 aw 7:=O (I (I (G c6))) r8
lemma pA:V vd aw 7:=O (G (G (H c6))) r8
lemma Mq:V ma ar 6:=O (H (G (H c6))) M8
lemma Mr:V sy aj 4:=O (F (G (H c6))) g1
lemma gD:a5 yh 25769869312 1073778688 511 0 0 3 [] Gd ax=true:=by decide +kernel
lemma pB:V yh ax 3:=c0 (G (F j3)) a4 gD
lemma gE:a5 li 28336791552 1107333120 io 2080 2274 7 [] Ge ax=true:=by decide +kernel
lemma Ms:V li ax 7:=c0 (H (F j3)) (E (a3 (G (H (H a8))) Mr) (E pB a4)) gE
lemma pC:V 64440483840 aw 7:=O (I (G (H c6))) Ms
lemma Mt:V ab1 ah 4:=O (G (H (H c6))) g1
lemma pD:V 886046720 ar 4:=O (H (H (H c6))) O3
lemma H5:V pd ag 4:=O (F (H (H c6))) d6
lemma gF:a5 ua 34426996992 4831838208 4095 32 32 5 [] Gf ag=true:=by decide +kernel
lemma pE:V ua ag 5:=c0 (F (F j3)) (E H5 a4) gF
lemma Aa:V wj ah 4:=O (G (F (H c6))) s0
lemma q2m:V vz ah 4:=O (H (F (H c6))) i3
lemma dR:V 409042944 aj 4:=O (F (F (H c6))) d6
lemma dS:V sr ah 4:=O (I (F (H c6))) dR
set_option maxHeartbeats 0 in
lemma gG:a5 ti 60610002944 4837113856 mx di 0x9659659658a38a2 10 [] Gg aw=true:=by decide +kernel
lemma Mu:V ti aw 10:=c0 (I (F j3)) (E oZ (E pA (E (a3 (H (H (H b4))) Mq) (E pC (E (a3 (F (I (G b4))) Mt) (E (a3 (H (H (H b4))) pD) (E (a3 (H (H (H b4))) Ar) (E (a3 (F (I (G b4))) Aa) (E (a3 (F (I (G b4))) q2m) (E (a3 (F (I (G b4))) dS) a4)))))))))) gG
lemma Mv:V fv cd 10:=O (G (I (H c6))) Mu
lemma pF:Z a9 cd 14 cd:=e3 e1 e4 (H (I (H c6))) Mv
lemma pG:Z a9 az 14 az:=e3 e1 e4 (F (I (H c6))) (a3 (H (I (I c3))) W5)
lemma pH:Z a9 au 14 au:=e3 e1 e4 (I (I (H c6))) Mp
lemma pI:Z a9 ao 14 ao:=e3 e1 e4 (G (G (F c6))) W5
lemma pJ:V ka be 7:=O (H (G (F c6))) n9
lemma pK:V 40812153254 be 8:=O (F (G (F c6))) R4
lemma gH:a5 ev ob oy db 32 32 8 [] Gh au=true:=by decide +kernel
lemma pL:V ev au 8:=c0 (G (I j3)) (E n9 a4) gH
lemma pM:V ty be 8:=O (I (G (F c6))) pL
lemma pN:V vf au 5:=O (G (H (F c6))) H3
set_option maxHeartbeats 0 in
lemma gI:a5 im 92539136 ac0 gc 32 34 8 [] Gi au=true:=by decide +kernel
lemma O4:V im au 8:=c0 (H (I j3)) (E pN a4) gI
lemma pO:V 954433592 be 8:=O (H (H (F c6))) O4
lemma gJ:a5 wv 60542877696 541098040 ku 32 32 9 [] Gj be=true:=by decide +kernel
lemma pP:V wv be 9:=c0 (F (I j3)) (E pO a4) gJ
lemma pQ:V 61083749944 be 9:=O (F (H (F c6))) pP
lemma gK:a5 dj jf kq cf en 0x8a38e4 12 [] Gk be=true:=by decide +kernel
lemma pR:Z dj be 12 []:=b2 (I (I j3)) (E pJ (E pK (E pM (E pQ a4)))) gK
lemma pS:V ka bq 7:=O (I (H (F c6))) n9
lemma pT:V rv bq 7:=O (G (F (F c6))) n9
lemma pU:V ng bq 8:=O (H (F (F c6))) O4
lemma pV:V 15270936590 bq 8:=O (F (F (F c6))) R4
lemma gL:a5 dj jf kq cf en 0x8e3924 12 [ci] Gl bq=true:=by decide +kernel
lemma pW:Z dj bq 12 [ci]:=b2 (G (G j4)) (E pS (E pT (E pU (E pV a4)))) gL
lemma pX:V sq ay 7:=O (I (F (F c6))) n9
lemma pY:V ng ay 8:=O (G (I (F c6))) O4
lemma gM:a5 rr 36516030720 5370286272 cr 32 32 9 [] Gm al=true:=by decide +kernel
lemma pZ:V rr al 9:=c0 (H (G j4)) (E H2 a4) gM
lemma Mw:V wr aq 9:=O (H (I (F c6))) pZ
lemma Mx:V wt aq 9:=O (F (I (F c6))) Mw
lemma gN:a5 dj jf kq cf en 0x8a3924 12 [co,ci] Gn ay=true:=by decide +kernel
lemma qA:Z dj ay 12 [co,ci]:=b2 (F (G j4)) (E pX (E Sg (E pY (E (a3 (G (G (I b4))) Mx) a4)))) gN
lemma qB:V vo bl 7:=O (I (I (F c6))) Az
lemma qC:V 6923904 ca 7:=O (G (G (I c6))) Az
lemma gO:a5 ji yg 4752000 db 32 32 8 [] Go ca=true:=by decide +kernel
lemma qD:V ji ca 8:=c0 (I (G j4)) (E qC a4) gO
lemma qE:V 28353496730 bl 8:=O (H (G (I c6))) qD
lemma qF:V jj an 6:=O (F (G (I c6))) O5
lemma gP:a5 zp 2214592768 4330094720 32767 32 32 5 [] Gp ag=true:=by decide +kernel
lemma qG:V zp ag 5:=c0 (G (H j4)) (E k7 a4) gP
lemma qH:V 1950 an 5:=O (I (G (I c6))) qG
lemma gQ:a5 zq 2214617344 4328521856 32767 32 32 5 [] Gq ag=true:=by decide +kernel
lemma qI:V zq ag 5:=c0 (H (H j4)) (E d6 a4) gQ
lemma qJ:V 19629343890 aq 5:=O (G (H (I c6))) qI
lemma gR:a5 yb 28387050754 4328522396 cr ef 0x249258e3862 10 [] Gr bl=true:=by decide +kernel
lemma qK:V yb bl 10:=c0 (F (H j4)) (E qB (E qE (E (a3 (H (H (I c6))) qF) (E (a3 (H (H (I c6))) O5) (E (a3 (H (H (I c6))) At) (E (a3 (H (H (I c6))) qH) (E (a3 (F (H (I c6))) qJ) a4))))))) gR
lemma qL:V 58888031670 bl 10:=O (I (H (I c6))) qK
lemma gS:a5 dj jf kq cf 32 33 12 [co,cp,ci] Gs bl=true:=by decide +kernel
lemma qM:Z dj bl 12 [co,cp,ci]:=b2 (I (H j4)) (E qL a4) gS
lemma qN:V vg bu 7:=O (G (F (I c6))) n9
lemma qO:V rv bu 7:=O (H (F (I c6))) n9
lemma qP:V 47982840620 bu 8:=O (F (F (I c6))) O4
lemma gT:a5 dj jf kq cf jz 0x23924 12 [ch,co,cp,ci] Gt bu=true:=by decide +kernel
lemma qQ:Z dj bu 12 [ch,co,cp,ci]:=b2 (G (F j4)) (E qN (E qO (E qP a4))) gT
lemma X0:V wd aq 8:=O (I (F (I c6))) O2
lemma My:V 15208122 aq 8:=O (G (I (I c6))) X0
lemma qR:V vc aq 8:=O (H (I (I c6))) O2
lemma qS:V so aq 8:=O (F (I (I c6))) q8
lemma qT:V vk aq 8:=O (I (I (I c6))) q8
lemma Qk:a6 ui 6:=a7 (O (G (G (G d0))) (a1 u4))
lemma R0:a6 rz 6:=a7 (O (H (G (G d0))) (a1 u4))
lemma Qm:a6 xf 6:=a7 (O (F (G (G d0))) (a1 u4))
lemma Qy:a6 ng 6:=a7 (O (I (G (G d0))) (a1 u8))
lemma q2f:a6 53448278065 6:=a7 (O (G (H (G d0))) (a1 u8))
lemma q2g:a6 749734700 6:=a7 (O (H (H (G d0))) (a1 q2f))
set_option maxHeartbeats 0 in
lemma gU:a5 dj jf kq cf cx 0x9659659658a28e38e3 12 [ch,cs,co,cp,ci] Gu aq=true:=by decide +kernel
lemma qU:Z dj aq 12 [ch,cs,co,cp,ci]:=b2 (H (F j4)) (E My (E qR (E qS (E qT (E Mx (E Mw (E (Y 4094 u4) (E (Y 4094 Qk) (E (Y 4094 R0) (E (Y 4094 Qm) (E (Y 4094 Qy) (E (Y 4094 q2g) a4)))))))))))) gU
lemma qV:Z dj aq 12 [ch,co,cp,ci]:=b6 cs (F (H (G d0))) qQ (b5 (I (H (G d0))) qU)
lemma qW:Z dj aq 12 [co,cp,ci]:=b6 ch (G (F (G d0))) qM (b5 (H (F (G d0))) qV)
lemma qX:Z dj aq 12 [co,ci]:=b6 cp (F (F (G d0))) qA (b5 (I (F (G d0))) qW)
lemma qY:Z dj aq 12 [ci]:=b6 co (G (I (G d0))) pW (b5 (I (F (G c2))) qX)
lemma qZ:Z dj aq 12 []:=b6 ci (H (I (G d0))) pR (b5 (H (I (G c2))) qY)
lemma H6:V dj aq 12:=f5 qZ
lemma rA:Z a9 be 14 be:=e3 e1 e4 (F (I (G d0))) (a3 (I (I (G d0))) H6)
lemma rB:Z a9 bq 14 bq:=e3 e1 e4 (G (G (H d0))) (a3 (H (G (H d0))) H6)
lemma rC:Z a9 bj 14 bj:=e3 e1 e4 (F (G (H d0))) (a3 (F (F (H c2))) H4)
lemma rD:Z a9 ay 14 ay:=e3 e1 e4 (I (G (H d0))) R6
lemma rE:Z a9 bu 14 bu:=e3 e1 e4 (G (H (H d0))) (a3 (H (H (H d0))) H6)
lemma rF:Z a9 bl 14 bl:=e3 e1 e4 (F (H (H d0))) (a3 (F (H (I c6))) H6)
lemma rG:Z a9 aq 14 aq:=e3 e1 e4 (I (H (H d0))) H6
lemma rH:Z a9 aw 14 aw:=e3 e1 e4 (G (F (H d0))) Mu
lemma rI:V 704817834 ai 8:=O (H (F (H d0))) B7
lemma Mz:V ab7 ai 8:=O (F (F (H d0))) B7
lemma y3:V it ah 6:=O (I (F (H d0))) m9
lemma rJ:V oe ah 6:=O (G (I (H d0))) y3
lemma Na:V 2622090 ah 4:=O (H (I (H d0))) j7
lemma Nb:V zd ah 4:=O (F (I (H d0))) r7
lemma Nc:V 6293016 ah 4:=O (I (I (H d0))) j7
lemma X1:V iu ah 4:=O (G (G (F d0))) s0
lemma X2:V js ah 4:=O (H (G (F d0))) g1
lemma gV:a5 od 10739777536 1074266816 gn 32 32 5 [] Gv ah=true:=by decide +kernel
lemma rK:V od ah 5:=c0 (F (F j4)) (E X2 a4) gV
lemma gW:a5 ad1 2360320 4719296 32767 0 0 4 [] Gw ah=true:=by decide +kernel
lemma rL:V ad1 ah 4:=c0 (I (F j4)) a4 gW
lemma gX:a5 ph 27919647746 1078461145 cr dy 0x248e49249228a0 9 [] Gx ah=true:=by decide +kernel
lemma rM:V ph ah 9:=c0 (G (I j4)) (E B7 (E rJ (E y3 (E Na (E Nb (E Nc (E X1 (E rK (E rL a4))))))))) gX
lemma rN:V 46892321515 ai 9:=O (F (G (F d0))) rM
lemma rO:V ou ai 6:=O (I (G (F d0))) r4
lemma H7:V iz ag 6:=O (G (H (F d0))) y4
lemma rP:V 44711283264 ai 6:=O (H (H (F d0))) H7
lemma X3:V gz ai 6:=O (F (H (F d0))) r4
lemma Nd:V xr ai 6:=O (I (H (F d0))) H7
lemma Nf:V ms ai 6:=O (G (F (F d0))) m9
lemma gY:a5 la 45248292864 1644204736 ct es 0x8a28a28a2 9 [] Gy ai=true:=by decide +kernel
lemma Ng:V la ai 9:=c0 (H (I j4)) (E rO (E rP (E Sj (E X3 (E Nd (E Nf a4)))))) gY
lemma rQ:V rp ai 9:=O (H (F (F d0))) Ng
lemma rR:V 671252520 ai 4:=O (F (F (F d0))) o3
lemma rS:V 553783329 ai 4:=O (I (F (F d0))) k7
set_option maxHeartbeats 0 in
lemma gZ:a5 np 45248292866 1644204777 cj dk 0x269a69a49218618a2 11 [] Gz ai=true:=by decide +kernel
lemma H8:V np ai 11:=c0 (F (I j4)) (E rI (E Mz (E rN (E rQ (E Ng (E Nd (E Nf (E rR (E rS (E Sl (E Sx a4))))))))))) gZ
lemma X4:V uf ah 11:=O (G (I (F d0))) H8
lemma rT:Z a9 ca 14 ca:=e3 e1 e4 (H (I (F d0))) (a3 (F (I (F d0))) X4)
lemma rU:Z a9 aN 14 aN:=e3 e1 e4 (I (I (F d0))) (a3 (G (G (I d0))) H4)
lemma Nh:V dv ce 10:=O (H (G (I d0))) R6
lemma rV:Z a9 ce 14 ce:=e3 e1 e4 (F (G (I d0))) Nh
lemma X5:V gh bv 10:=O (I (G (I d0))) Se
lemma hB:a5 ed jh ko cw 32 33 12 [] Ha bv=true:=by decide +kernel
lemma rW:Z ed bv 12 []:=b2 (I (I j4)) (E X5 a4) hB
lemma hC:a5 ed jh ko cw 32 33 12 [cm] Hb bz=true:=by decide +kernel
lemma rX:Z ed bz 12 [cm]:=b2 (G (G j5)) (E Ax a4) hC
lemma Ni:V nc bp 10:=O (G (H (I d0))) Ax
lemma hE:a5 ed jh ko cw 32 33 12 [cn,cm] Hc bp=true:=by decide +kernel
lemma rY:Z ed bp 12 [cn,cm]:=b2 (H (G j5)) (E Ni a4) hE
lemma Nm:V fx bx 8:=O (H (H (I d0))) Nl
lemma rZ:V fx az 8:=O (F (H (I d0))) Nm
lemma hH:a5 ed jh ko cw en 0x8e3924 12 [cn,cm,cg] He az=true:=by decide +kernel
lemma sB:Z ed az 12 [cn,cm,cg]:=b2 (F (G j5)) (E Sv (E Sw (E rZ (E (a3 (H (I (I c3))) O2) a4)))) hH
lemma sC:V ig bd 7:=O (I (H (I d0))) r8
lemma sD:V mw bd 7:=O (G (F (I d0))) r8
lemma hI:a5 ke 45107644672 4296540800 db 32 32 8 [] Hf az=true:=by decide +kernel
lemma sE:V ke az 8:=c0 (I (G j5)) (E V7 a4) hI
lemma sF:V fm bd 8:=O (H (F (I d0))) sE
lemma hJ:a5 ed jh ko cw jz 0x23924 12 [4032,cn,cm,cg] Hg bd=true:=by decide +kernel
lemma sG:Z ed bd 12 [4032,cn,cm,cg]:=b2 (G (H j5)) (E sC (E sD (E sF a4))) hJ
lemma X6:V lf ag 6:=O (F (F (I d0))) m9
lemma Nn:V dg ag 4:=O (I (F (I d0))) s0
lemma O6:V gi ag 4:=O (G (I (I d0))) i4
lemma No:V ns ag 4:=O (H (I (I d0))) d6
lemma sH:V rm ag 4:=O (F (I (I d0))) g1
lemma sI:a6 kx 3:=a7 (O (I (I (I d0))) (a1 Ml))
lemma hU:a5 nj 53963915264 575143936 gn 32 33 5 [] Hi ag=true:=by decide +kernel
lemma I0:V nj ag 5:=c0 (H (H j5)) (E (Y 4063 sI) a4) hU
lemma hQ:a5 ex 53980954624 1648885760 db dy 0x228e38e38e3861 8 [] Hh ag=true:=by decide +kernel
lemma C1:V ex ag 8:=c0 (F (H j5)) (E X6 (E m9 (E Nn (E O6 (E No (E N1 (E sH (E N2 (E I0 a4))))))))) hQ
lemma O7:V jo aF 8:=O (G (G (G c5))) C1
lemma Np:V ie ap 8:=O (H (G (G c5))) O7
lemma n8:a6 fj 7:=a7 (O (F (G (G c5))) (a1 w5))
lemma H9:V ij ag 4:=O (I (G (G c5))) i3
lemma y5:V jb ag 4:=O (G (H (G c5))) q9
lemma y6:a6 gg 5:=a7 (O (H (H (G c5))) (a1 C0))
lemma Yn:a5 dw sl ta cr dn oq 9 [] De bw=true:=by decide +kernel
lemma aS:Z dw bw 9 []:=b2 (I (H j5)) (E (a3 (F (H (G c5))) r3) (E (a3 (F (H (G c5))) S1) (E (Y 3551 n8) (E (a3 (F (H (G c5))) H9) (E (a3 (F (H (G c5))) r6) (E (a3 (F (H (G c5))) y5) (E (a3 (F (H (G c5))) d6) (E (a3 (F (H (G c5))) g1) (E (Y 3551 q7) (E (Y 3551 y6) (E (Y 3551 r5) (E (a3 (F (H (G c5))) n0) (E (a3 (I (H (G c5))) O7) a4))))))))))))) Yn
lemma hZ:a5 ie 10938769664 4328555136 db da 0x8e38e38e3861 8 [] Hn ag=true:=by decide +kernel
lemma y8:V ie ag 8:=c0 (G (F j5)) (E H7 (E y4 (E q9 (E q0 (E r6 (E y5 (E d6 (E g1 a4)))))))) hZ
lemma P9:V mo an 8:=O (G (F (G c5))) y8
lemma Zh:a5 dw sl ta cr dn oq 9 [co] Dy bo=true:=by decide +kernel
lemma cC:Z dw bo 9 [co]:=b2 (H (F j5)) (E (a3 (F (I (G a8))) r3) (E (a3 (F (I (G a8))) S1) (E (Y 3935 n8) (E (a3 (F (I (G a8))) H9) (E (a3 (F (I (G a8))) r6) (E (a3 (F (I (G a8))) y5) (E (a3 (F (I (G a8))) d6) (E (a3 (F (I (G a8))) g1) (E (Y 3935 q7) (E (Y 3935 y6) (E (Y 3935 r5) (E (a3 (F (I (G a8))) n0) (E (a3 (I (I (G a8))) P9) a4))))))))))))) Zh
set_option maxHeartbeats 0 in
lemma Zi:a5 dw sl ta cr dk 0x248e38e4924924862 9 [ch,co] Dz ag=true:=by decide +kernel
lemma cD:Z dw ag 9 [ch,co]:=b2 (F (F j5)) (E r3 (E (Y 4063 n8) (E H9 (E r6 (E y5 (E d6 (E g1 (E (Y 4063 q7) (E (Y 4063 y6) (E (Y 4063 r5) (E n0 a4))))))))))) Zi
lemma aT:Z dw ag 9 [co]:=b6 ch (F (F (H a8))) cC (b5 (H (F (G c5))) cD)
lemma aU:Z dw ag 9 []:=b6 co (F (F (G c5))) aS (b5 (I (F (G c5))) aT)
lemma y7:V dw ag 9:=f5 aU
lemma X7:V dw ap 9:=O (G (I (G c5))) y7
lemma w8:V lj ag 5:=O (H (I (G c5))) I0
lemma hV:a5 mm 19612639232 L7 mz 32 32 4 [] Hj X=true:=by decide +kernel
lemma C2:a6 mm 4:=g9 (I (F j5)) (E D1 a4) hV
lemma sJ:a6 27924209664 4:=a7 (O (F (I (G c5))) (a1 C2))
lemma hW:a5 ji yg 4752000 db 2080 2209 7 [] Hk ag=true:=by decide +kernel
lemma I1:V ji ag 7:=c0 (G (I j5)) (E w8 (E (Y 4063 sJ) a4)) hW
lemma Nq:V xn ag 7:=O (I (I (G c5))) I1
lemma O8:V kz ag 4:=O (G (G (H c5))) g1
lemma X8:V tu ag 4:=O (H (G (H c5))) i3
lemma Nr:V xz ag 4:=O (F (G (H c5))) o1
lemma Ns:V xo ag 5:=O (I (G (H c5))) w8
lemma sK:a6 xx 5:=a7 (O (G (H (H c5))) (a1 D0))
lemma X9:a6 tx 4:=a7 (O (H (H (H c5))) (a1 C2))
lemma hX:a5 tp 45298638848 4865425408 io en 0x861861 6 [] Hl ag=true:=by decide +kernel
lemma Nt:V tp ag 6:=c0 (H (I j5)) (E H5 (E r6 (E O8 (E (Y 4063 X9) a4)))) hX
lemma Ou:V ig bo 7:=O (F (H (H c5))) r8
lemma lP:a5 gx xp zx cr er ac8 9 [] Ld bo=true:=by decide +kernel
lemma q2D:Z gx bo 9 []:=b2 (F (I j5)) (E (a3 (F (I (G a8))) Nq) (E (a3 (F (I (G a8))) g1) (E (a3 (F (I (G a8))) O8) (E (a3 (F (I (G a8))) y5) (E (a3 (F (I (G a8))) d6) (E (a3 (F (I (G a8))) H5) (E (a3 (F (I (G a8))) r6) (E (a3 (F (I (G a8))) X8) (E (a3 (F (I (G a8))) Nr) (E (a3 (F (I (G a8))) Ns) (E (Y 3935 sK) (E (a3 (F (I (G a8))) Nt) (E (Y 3935 X9) (E Ou a4)))))))))))))) lP
set_option maxHeartbeats 0 in
lemma lQ:a5 gx xp zx cr cx 0x9228e4924924924921 9 [ch] Le ag=true:=by decide +kernel
lemma q2E:Z gx ag 9 [ch]:=b2 (I (I j5)) (E Nq (E g1 (E O8 (E y5 (E d6 (E H5 (E r6 (E X8 (E Nr (E Ns (E Nt (E (Y 4063 X9) a4)))))))))))) lQ
lemma q2F:Z gx ag 9 []:=b6 ch (F (F (H a8))) q2D (b5 (F (H (I a8))) q2E)
lemma Y0:V gx ag 9:=f5 q2F
lemma Y1:V gh ap 9:=O (I (H (H c5))) Y0
lemma sL:V vb ap 9:=O (G (F (H c5))) Y1
lemma Nu:V ga ap 6:=O (H (F (H c5))) r4
lemma sM:V jp ap 6:=O (F (F (H c5))) y4
lemma sN:V gb ap 6:=O (I (F (H c5))) G9
lemma sO:V tv ap 4:=O (G (I (H c5))) q0
lemma sP:V mu ap 4:=O (H (I (H c5))) A5
lemma sQ:V dq ap 4:=O (F (I (H c5))) A5
lemma I2:a6 pc 5:=a7 (O (I (I (H c5))) (a1 r5))
set_option maxHeartbeats 0 in
lemma hY:a5 ed jh ko cw cx 0x9a79e79659628a28e3 12 [4032,dm,cn,cm,cg] Hm ap=true:=by decide +kernel
lemma sR:Z ed ap 12 [4032,dm,cn,cm,cg]:=b2 (G (G k5)) (E Np (E Lr (E X7 (E sL (E Y1 (E Nu (E sM (E sN (E sO (E sP (E sQ (E (Y 3839 I2) a4)))))))))))) hY
lemma sS:Z ed ap 12 [4032,cn,cm,cg]:=b6 dm (G (G (F c5))) sG (b5 (H (G (F c5))) sR)
lemma sT:Z ed ap 12 [cn,cm,cg]:=b6 4032 (F (G (F c5))) sB (b5 (I (G (F c5))) sS)
lemma sU:Z ed ap 12 [cn,cm]:=b6 cg (G (H (F c5))) rY (b5 (H (H (F c5))) sT)
lemma sV:Z ed ap 12 [cm]:=b6 cn (F (H (F c5))) rX (b5 (I (H (F c5))) sU)
lemma sW:Z ed ap 12 []:=b6 cm (G (F (F c5))) rW (b5 (H (F (F c5))) sV)
lemma Nv:V ed ap 12:=f5 sW
lemma sX:Z a9 bz 14 bz:=e3 e1 e4 (F (F (F c5))) (a3 (I (F (F c5))) Nv)
lemma sY:Z a9 bh 14 bh:=e3 e1 e4 (G (I (F c5))) (a3 (F (G (G a8))) X4)
lemma sZ:Z a9 ah 14 ah:=e3 e1 e4 (H (I (F c5))) X4
lemma tA:Z a9 (B 2031) 14 (B 2031):=e3 e1 e4 (F (I (F c5))) (a3 (I (I (F c5))) H8)
lemma tB:Z a9 bs 14 bs:=e3 e1 e4 (G (G (I c5))) (a3 (I (F (H c3))) H8)
lemma tC:Z a9 cb 14 cb:=e3 e1 e4 (H (G (I c5))) (a3 (F (G (I c5))) H8)
lemma Nw:V dz bt 10:=O (I (G (I c5))) X5
lemma tD:Z a9 bt 14 bt:=e3 e1 e4 (G (H (I c5))) Nw
lemma tE:Z a9 bv 14 bv:=e3 e1 e4 (H (H (I c5))) X5
lemma tF:Z a9 bi 14 bi:=e3 e1 e4 (F (H (I c5))) (a3 (H (G (F b4))) H8)
lemma Nx:V ab3 aj 8:=O (I (H (I c5))) C1
lemma tG:V ro ai 8:=O (G (F (I c5))) Nx
lemma O9:V jo aj 8:=O (H (F (I c5))) y8
lemma Ny:V pb ai 8:=O (F (F (I c5))) O9
lemma tH:V ru ar 8:=O (I (F (I c5))) Np
lemma iA:a5 cv ff ft ct 32 32 9 [] Ho ar=true:=by decide +kernel
lemma Nz:V cv ar 9:=c0 (H (G k5)) (E tH a4) iA
lemma tI:Z cv ar 9 []:=w4 [] Nz
lemma iB:a5 cv ff ft ct 32 32 9 [] Hp an=true:=by decide +kernel
lemma tJ:V cv an 9:=c0 (F (G k5)) (E H1 a4) iB
lemma tK:Z cv an 9 [ci]:=w4 [ci] tJ
lemma tL:Z cv al 9 [ch,ci]:=w4 [ch,ci] Lw
lemma tM:Z cv ap 9 [ck,ch,ci]:=w4 [ck,ch,ci] Lx
lemma Y2:a6 fx 7:=a7 (O (G (I (I c5))) (a1 G7))
lemma C3:a6 ip 7:=a7 (O (H (I (I c5))) (a1 Y2))
lemma Y3:V ov ah 4:=O (F (I (I c5))) g1
lemma Y4:V sp ah 4:=O (I (I (I c5))) d6
lemma Y5:V px ah 4:=O (G (G (G b7))) d6
lemma y9:a6 ei 5:=a7 (O (H (G (G b7))) (a1 W4))
lemma w9:a6 gy 5:=a7 (O (F (G (G b7))) (a1 q3))
lemma lO:a5 cv ff ft ct cx pp 9 [] Lc bh=true:=by decide +kernel
lemma q2A:Z cv bh 9 []:=b2 (I (G k5)) (E (Y 3959 C3) (E (a3 (F (G (G a8))) Y3) (E (a3 (F (G (G a8))) Y4) (E (a3 (F (G (G a8))) Y5) (E (a3 (F (G (G a8))) J6) (E (a3 (F (G (G a8))) j7) (E (a3 (F (G (G a8))) J5) (E (Y 3959 y9) (E (Y 3959 w9) (E (a3 (F (G (G a8))) y1) (E (Y 3959 A0) (E (a3 (I (G (G a8))) H1) a4)))))))))))) lO
lemma Os:V ip aw 8:=O (I (G (G b7))) Nm
lemma Za:a5 cv ff ft ct cx pp 9 [ch] Dr aw=true:=by decide +kernel
lemma bS:Z cv aw 9 [ch]:=b2 (G (H k5)) (E (Y 2039 C3) (E (a3 (F (I (G b4))) Y3) (E (a3 (F (I (G b4))) Y4) (E (a3 (F (I (G b4))) Y5) (E (a3 (F (I (G b4))) J6) (E (a3 (F (I (G b4))) j7) (E (a3 (F (I (G b4))) J5) (E (Y 2039 y9) (E (Y 2039 w9) (E (a3 (F (I (G b4))) y1) (E (Y 2039 A0) (E Os a4)))))))))))) Za
set_option maxHeartbeats 0 in
lemma Zb:a5 cv ff ft ct di 0x8a38e4924924921 9 [ch,ci] Ds ah=true:=by decide +kernel
lemma bT:Z cv ah 9 [ch,ci]:=b2 (H (H k5)) (E (Y 4087 C3) (E Y3 (E Y4 (E Y5 (E J6 (E j7 (E J5 (E (Y 4087 y9) (E y1 (E (Y 4087 A0) a4)))))))))) Zb
lemma q2B:Z cv ah 9 [ch]:=b6 ci (G (H (G b7))) bS (b5 (H (H (G b7))) bT)
lemma q2C:Z cv ah 9 []:=b6 ch (F (H (G a8))) q2A (b5 (F (H (I a8))) q2B)
lemma Y6:V cv ah 9:=f5 q2C
lemma tN:Z cv ah 9 [ck,ch,cs,ci]:=w4 [ck,ch,cs,ci] Y6
lemma tO:V ru ai 8:=O (F (H (G b7))) O9
lemma tP:V gy ai 6:=O (I (H (G b7))) q2
lemma Oa:V et ai 7:=O (G (F (G b7))) N0
lemma iC:a5 cv ff ft ct eb 0x228628a0 9 [] Hq ai=true:=by decide +kernel
lemma tQ:V cv ai 9:=c0 (F (H k5)) (E tO (E tP (E X3 (E Oa (E (Y 4079 A0) a4))))) iC
lemma tR:Z cv ai 9 [cn,ck,ch,cs,ci]:=w4 [cn,ck,ch,cs,ci] tQ
lemma Y7:V tz ag 6:=O (H (F (G b7))) H7
lemma Y8:V ub ag 4:=O (F (F (G b7))) q9
lemma iD:a5 cv ff ft ct ef 0x249249228a0 9 [] Hr ag=true:=by decide +kernel
lemma Ob:V cv ag 9:=c0 (I (H k5)) (E q8 (E Y7 (E X6 (E i4 (E Y8 (E O6 (E No a4))))))) iD
lemma tS:Z cv ag 9 [cn,cm,ck,ch,cs,ci]:=w4 [cn,cm,ck,ch,cs,ci] Ob
lemma P0:a6 nr 5:=a7 (O (I (F (G b7))) (a1 z9))
lemma P1:a6 iz 5:=a7 (O (G (I (G b7))) (a1 x3))
lemma tT:a6 40349206848 5:=a7 (O (H (I (G b7))) (a1 P1))
lemma tU:a6 vf 4:=a7 (O (F (I (G b7))) (a1 w6))
lemma tV:a6 596379840 4:=a7 (O (I (I (G b7))) (a1 w6))
lemma dD:V 570427554 aq 4:=O (G (G (H b7))) Aw
lemma dE:V te ao 4:=O (H (G (H b7))) dD
lemma Pj:V yz aj 4:=O (F (G (H b7))) d6
lemma dU:V sp ao 4:=O (I (G (H b7))) Pj
lemma Pi:V dd aj 4:=O (G (H (H b7))) g1
lemma dV:V vh ao 4:=O (H (H (H b7))) Pi
set_option maxHeartbeats 0 in
lemma lM:a5 cv ff ft ct da 0x9249249228e1 9 [cn,cm,cg,ck,ch,cs,ci] La ao=true:=by decide +kernel
lemma q2y:Z cv ao 9 [cn,cm,cg,ck,ch,cs,ci]:=b2 (G (F k5)) (E (Y 4093 Y2) (E (Y 4093 D0) (E (Y 4093 A0) (E Au (E Ao (E dE (E dU (E dV a4)))))))) lM
set_option maxHeartbeats 0 in
lemma lN:a5 cv ff ft ct cx 0x9249228e38e38e3861 9 [4032,cn,cm,cg,ck,ch,cs,ci] Lb X=true:=by decide +kernel
lemma q2z:Z cv X 9 [4032,cn,cm,cg,ck,ch,cs,ci]:=b2 (H (F k5)) (E (a1 C3) (E (a1 Y2) (E (a1 w9) (E (a1 Ss) (E (a1 P0) (E (a1 tT) (E (a1 z8) (E (a1 D0) (E (a1 A0) (E (a1 tU) (E (a1 tV) (E (a1 G8) a4)))))))))))) lN
lemma tW:Z cv X 9 [cn,cm,cg,ck,ch,cs,ci]:=b6 4032 (F (H (H b7))) q2y (b5 (I (H (H b7))) q2z)
lemma tX:Z cv X 9 [cn,cm,ck,ch,cs,ci]:=b6 cg (G (F (H b7))) tS (b5 (H (F (H b7))) tW)
lemma tY:Z cv X 9 [cn,ck,ch,cs,ci]:=b6 cm (F (F (H b7))) tR (b5 (I (F (H b7))) tX)
lemma tZ:Z cv X 9 [ck,ch,cs,ci]:=b6 cn (G (I (H b7))) tN (b5 (H (I (H b7))) tY)
lemma uA:Z cv X 9 [ck,ch,ci]:=b6 cs (F (I (H b7))) tM (b5 (I (I (H b7))) tZ)
lemma uB:Z cv X 9 [ch,ci]:=b6 ck (G (G (F b7))) tL (b5 (H (G (F b7))) uA)
lemma uC:Z cv X 9 [ci]:=b6 ch (F (G (F b7))) tK (b5 (I (G (F b7))) uB)
lemma uD:Z cv X 9 []:=b6 ci (G (H (F b7))) tI (b5 (H (I (G c2))) uC)
lemma Y9:a6 cv 9:=a7 (f5 uD)
lemma u5:a6 fw 9:=a7 (O (H (H (F b7))) (a1 Y9))
lemma Oc:a6 ky 9:=a7 (O (F (H (F b7))) (a1 u5))
lemma P2:a6 ja 5:=a7 (O (I (H (F b7))) (a1 u3))
lemma Af:a6 zj 3:=a7 (O (H (F (F b7))) (a1 x9))
lemma q23:a6 3408704 3:=a7 (O (F (F (F b7))) (a1 Af))
lemma iE:a5 ir 27919648000 5374476992 dx da 0x9638e49248a0 9 [] Hs ah=true:=by decide +kernel
lemma Od:V ir ah 9:=c0 (F (F k5)) (E H0 (E y3 (E r7 (E X1 (E X2 (E (Y 4087 P2) (E (Y 4087 u3) (E (Y 4087 q23) a4)))))))) iE
lemma uE:V ir ao 9:=O (I (F (F b7))) Od
lemma iF:a5 cu dl ea cj 32 32 10 [] Ht ao=true:=by decide +kernel
lemma uF:Z cu ao 10 []:=b2 (I (F k5)) (E uE a4) iF
lemma uG:V 11182122 bf 6:=O (G (I (F b7))) Aq
lemma P3:V ut aj 7:=O (H (I (F b7))) I1
lemma uH:V 12249984 ar 7:=O (F (I (F b7))) I1
lemma uI:V 141474 ar 4:=O (I (I (F b7))) i4
lemma q2u:V vz aj 4:=O (H (G (I b7))) Ao
lemma iG:a5 ur 10643714 1606316 ct eb 0x24921862 9 [] Hu bf=true:=by decide +kernel
lemma Oe:V ur bf 9:=c0 (H (I k5)) (E uG (E (a3 (F (G (I b7))) P3) (E (a3 (I (G (I b7))) uH) (E (a3 (I (G (I b7))) uI) (E (a3 (F (G (I b7))) q2u) a4))))) iG
lemma Of:V iv bt 9:=O (G (H (I b7))) Oe
lemma uJ:V pm bs 9:=O (H (H (I b7))) Of
lemma iH:a5 cu dl ea cj 32 32 10 [4032] Hv bs=true:=by decide +kernel
lemma uK:Z cu bs 10 [4032]:=b2 (F (I k5)) (E uJ a4) iH
lemma iI:a5 cu dl ea cj 32 32 10 [4032,co] Hw bt=true:=by decide +kernel
lemma uL:Z cu bt 10 [4032,co]:=b2 (I (I k5)) (E Of a4) iI
lemma iJ:a5 iv 19679937792 5408030912 ct 32 32 9 [] Hx an=true:=by decide +kernel
lemma Og:V iv an 9:=c0 (G (G j6)) (E H1 a4) iJ
lemma iK:a5 cu dl ea cj 32 32 10 [4032,co,cp] Hy bi=true:=by decide +kernel
lemma uM:Z cu bi 10 [4032,co,cp]:=b2 (H (G j6)) (E (a3 (F (G (F b4))) Og) a4) iK
lemma Oh:V iq ah 6:=O (F (H (I b7))) y3
lemma Z0:V gw ah 7:=O (I (H (I b7))) S1
lemma Z1:V ud ah 4:=O (G (F (I b7))) q0
lemma iL:a5 fd rl tg ct da 0x8e39249218a0 9 [] Hz ah=true:=by decide +kernel
lemma Oi:V fd ah 9:=c0 (F (G j6)) (E B7 (E Oh (E Z0 (E Z1 (E B9 (E s0 (E (Y 4087 y2) (E (Y 4087 p9) a4)))))))) iL
lemma Z2:V iv ag 9:=O (H (F (I b7))) Oi
lemma Oj:V iv al 9:=O (F (F (I b7))) Z2
lemma iM:a5 cu dl ea cj 32 32 10 [4032,ch,co,cp] Ia cb=true:=by decide +kernel
lemma uN:Z cu cb 10 [4032,ch,co,cp]:=b2 (I (G j6)) (E (a3 (I (F (I b7))) Oj) a4) iM
lemma Ok:V tr ao 9:=O (G (I (I b7))) Oi
lemma Ol:V pm ap 9:=O (H (I (I b7))) Ok
lemma iN:a5 cu dl ea cj 32 32 10 [4032,ck,ch,co,cp] Ib bv=true:=by decide +kernel
lemma uO:Z cu bv 10 [4032,ck,ch,co,cp]:=b2 (G (H j6)) (E (a3 (F (I (I b7))) Ol) a4) iN
lemma Om:V uj ai 7:=O (I (I (I b7))) I1
lemma On:V fq ai 4:=O (G (G (G c4))) i3
lemma uQ:V 14176748352 ai 5:=O (H (G (G c4))) w8
lemma Oo:V ym ai 5:=O (F (G (G c4))) w8
set_option maxHeartbeats 0 in
lemma iO:a5 cu dl ea cj da 0x9249259658a2 10 [4032,ck,ch,cs,co,cp] Ic ai=true:=by decide +kernel
lemma uR:Z cu ai 10 [4032,ck,ch,cs,co,cp]:=b2 (H (H j6)) (E Om (E Oa (E On (E Sh (E As (E uQ (E Oo (E (Y 4079 y9) a4)))))))) iO
lemma uS:Z cu ai 10 [4032,ck,ch,co,cp]:=b6 cs (I (G (G c4))) uO (b5 (G (H (G c4))) uR)
lemma uT:Z cu ai 10 [4032,ch,co,cp]:=b6 ck (H (H (G c4))) uN (b5 (F (H (G c4))) uS)
lemma uU:Z cu ai 10 [4032,co,cp]:=b6 ch (I (H (G c4))) uM (b5 (G (F (G c4))) uT)
lemma uV:Z cu ai 10 [4032,co]:=b6 cp (H (F (G c4))) uL (b5 (F (F (G c4))) uU)
lemma uW:Z cu ai 10 [4032]:=b6 co (I (F (G c4))) uK (b5 (G (I (G c4))) uV)
lemma iP:a5 cu dl ea cj 32 32 10 [4032,cm] Id ah=true:=by decide +kernel
lemma uX:Z cu ah 10 [4032,cm]:=b2 (F (H j6)) (E Od a4) iP
lemma uY:V pm ag 9:=O (H (I (G c4))) Z2
lemma iQ:a5 cu dl ea cj 2080 2080 10 [4032,cn,cm] Ie ag=true:=by decide +kernel
lemma uZ:Z cu ag 10 [4032,cn,cm]:=b2 (I (H j6)) (E uY (E Z2 a4)) iQ
lemma iR:a5 cu dl ea cj 32 32 10 [4032,cn,cm,cg] If aF=true:=by decide +kernel
lemma vA:Z cu aF 10 [4032,cn,cm,cg]:=b2 (G (F j6)) (E Lt a4) iR
lemma iS:a5 cu dl ea cj 32 32 10 [4032,cn,cm,cg,co] Ig ak=true:=by decide +kernel
lemma vB:Z cu ak 10 [4032,cn,cm,cg,co]:=b2 (H (F j6)) (E Lu a4) iS
lemma iT:a5 cu dl ea cj 32 32 10 [4032,cn,cm,cg,co,cp] Ih an=true:=by decide +kernel
lemma vC:Z cu an 10 [4032,cn,cm,cg,co,cp]:=b2 (F (F j6)) (E Og a4) iT
lemma iU:a5 cu dl ea cj 32 32 10 [4032,cn,cm,cg,ch,co,cp] Ii al=true:=by decide +kernel
lemma vD:Z cu al 10 [4032,cn,cm,cg,ch,co,cp]:=b2 (I (F j6)) (E Oj a4) iU
lemma iV:a5 cu dl ea cj 32 32 10 [4032,cn,cm,cg,ck,ch,co,cp] Ij ap=true:=by decide +kernel
lemma vE:Z cu ap 10 [4032,cn,cm,cg,ck,ch,co,cp]:=b2 (G (I j6)) (E Ol a4) iV
lemma C4:a6 el 5:=a7 (O (F (I (G c4))) (a1 x3))
lemma iW:a5 kc 60140031232 zy io 32 32 6 [] Ik X=true:=by decide +kernel
lemma x0:a6 kc 6:=g9 (H (I j6)) (E v2 a4) iW
lemma P4:a6 pf 6:=a7 (O (I (I (G c4))) (a1 x0))
lemma Op:a6 ic 5:=a7 (O (G (G (H c4))) (a1 y6))
lemma iX:a5 ez 17532534784 5373956096 db 32 32 6 [] Il X=true:=by decide +kernel
lemma u6:a6 ez 6:=g9 (F (I j6)) (E Op a4) iX
lemma Z3:a6 iy 6:=a7 (O (H (G (H c4))) (a1 u6))
lemma Oq:a6 yk 6:=a7 (O (F (G (H c4))) (a1 Z3))
lemma P5:a6 kg 6:=a7 (O (I (G (H c4))) (a1 P4))
lemma vF:a6 uo 6:=a7 (O (G (H (H c4))) (a1 Z3))
lemma vG:a6 323749056 4:=a7 (O (H (H (H c4))) (a1 G8))
lemma vH:a6 jc 4:=a7 (O (F (H (H c4))) (a1 w6))
lemma vI:a6 238551936 4:=a7 (O (I (H (H c4))) (a1 G8))
lemma I9:a6 kh 6:=a7 (O (G (F (H c4))) (a1 P4))
lemma J2:a6 pg 6:=a7 (O (H (F (H c4))) (a1 I9))
lemma Qt:a6 yx 6:=a7 (O (F (F (H c4))) (a1 u6))
lemma Et:V xv aj 7:=O (I (F (H c4))) I1
lemma dT:V ez ai 7:=O (G (I (H c4))) Et
lemma Yw:a5 ia yi zu cz ef 0x208a1861860 8 [] Dn ai=true:=by decide +kernel
lemma bK:Z ia ai 8 []:=b2 (I (I j6)) (E (Y 4079 w5) (E (Y 4079 I9) (E (Y 4079 J2) (E (Y 4079 Qt) (E (Y 4079 u6) (E Oo (E dT a4))))))) Yw
lemma Yx:a5 ia yi zu cz eb 0x21861860 8 [cm] Do X=true:=by decide +kernel
lemma bM:Z ia X 8 [cm]:=b2 (G (G k6)) (E (a1 w5) (E (a1 I9) (E (a1 J2) (E (a1 Qt) (E (a1 u6) a4))))) Yx
lemma bN:Z ia X 8 []:=b6 cm (F (F (H b7))) bK (b5 (H (F (F c5))) bM)
lemma C6:a6 ia 8:=a7 (f5 bN)
lemma q2e:a6 31632656192 8:=a7 (O (H (I (H c4))) (a1 C6))
set_option maxHeartbeats 0 in
lemma iY:a5 cu dl ea cj re aa2 10 [4032,cn,cm,cg,ck,ch,cs,co,cp] Im X=true:=by decide +kernel
lemma vJ:Z cu X 10 [4032,cn,cm,cg,ck,ch,cs,co,cp]:=b2 (H (G k6)) (E (a1 G7) (E (a1 Ln) (E (a1 C4) (E (a1 P1) (E (a1 D0) (E (a1 y9) (E (a1 P4) (E (a1 Oq) (E (a1 P5) (E (a1 vF) (E (a1 Z3) (E (a1 vG) (E (a1 w6) (E (a1 vH) (E (a1 vI) (E (a1 q2e) a4)))))))))))))))) iY
lemma vK:Z cu X 10 [4032,cn,cm,cg,ck,ch,co,cp]:=b6 cs (F (I (H b7))) vE (b5 (F (I (H c4))) vJ)
lemma vL:Z cu X 10 [4032,cn,cm,cg,ch,co,cp]:=b6 ck (G (G (F b7))) vD (b5 (I (I (H c4))) vK)
lemma vM:Z cu X 10 [4032,cn,cm,cg,co,cp]:=b6 ch (F (G (F b7))) vC (b5 (G (G (F c4))) vL)
lemma vN:Z cu X 10 [4032,cn,cm,cg,co]:=b6 cp (H (G (F c4))) vB (b5 (F (G (F c4))) vM)
lemma vO:Z cu X 10 [4032,cn,cm,cg]:=b6 co (I (G (F c4))) vA (b5 (G (H (F c4))) vN)
lemma vQ:Z cu X 10 [4032,cn,cm]:=b6 cg (G (F (H b7))) uZ (b5 (H (H (F c4))) vO)
lemma vR:Z cu X 10 [4032,cm]:=b6 cn (G (I (H b7))) uX (b5 (F (H (F c4))) vQ)
lemma vS:Z cu X 10 [4032]:=b6 cm (F (F (H b7))) uW (b5 (I (H (F c4))) vR)
lemma vT:Z cu X 10 []:=b6 4032 (F (H (H b7))) uF (b5 (G (F (F c4))) vS)
lemma Z4:a6 cu 10:=a7 (f5 vT)
abbrev Eu:=h6 a9 gv In ai
abbrev eU:=G4 a9 gv lv cq es
abbrev lY:List e8:=[⟨0,Nat.sub 0x8e4925965 (d5 Eu),Eu⟩]
lemma iZ:lY.all (eU 14)=true:=by decide +kernel
lemma vU:Z a9 ai 14 ai:=K0 (F (G k6)) (E tG (E Ny (E Mz (E (Y 4079 u5) (E (Y 4079 Oc) (E (Y 4079 Z4) a4)))))) iZ
lemma vV:V 822284288 aj 4:=O (H (F (F c4))) g1
lemma vW:a6 nf 3:=a7 (O (I (F (F c4))) (a1 x9))
lemma P6:a6 zm 3:=a7 (O (G (I (F c4))) (a1 vW))
set_option maxHeartbeats 0 in
lemma jA:a5 nh 294068224 575148032 db da 0x9259249248a1 9 [] Io ax=true:=by decide +kernel
lemma z3:V nh ax 9:=c0 (G (H k6)) (E r8 (E (a3 (G (H (H a8))) Nj) (E (a3 (H (H (G b4))) A5) (E (a3 (H (H (G b4))) J8) (E (a3 (G (H (H a8))) vV) (E (a3 (G (H (H a8))) Mr) (E (Y 3067 P6) (E (a3 (H (H (G b4))) s1) a4)))))))) jA
lemma vX:V ex bL 9:=O (H (I (F c4))) z3
lemma vY:Z a9 bL 14 bL:=e3 e1 e4 (F (I (F c4))) vX
lemma q2j:V 45801802368 ag 5:=O (I (I (F c4))) w8
lemma q2k:V 15032442894 an 5:=O (G (G (I c4))) q2j
lemma q2l:V 39738298368 ar 5:=O (H (G (I c4))) q2k
lemma q2v:V sv ar 4:=O (F (G (I c4))) i4
lemma dG:V pb aw 9:=O (I (G (I c4))) z3
lemma jB:a5 pa 36599914496 5940711424 cr dy 0x209649648e1862 10 [] Ip aw=true:=by decide +kernel
lemma vZ:V pa aw 10:=c0 (H (H k6)) (E Tb (E Os (E Sc (E Sd (E (Y 2039 w9) (E (a3 (H (H (H b4))) Ar) (E (a3 (H (H (H b4))) q2l) (E (a3 (H (H (H b4))) q2v) (E dG a4))))))))) jB
lemma Ot:V dw bw 10:=O (G (H (I c4))) vZ
lemma wB:Z a9 bw 14 bw:=e3 e1 e4 (H (H (I c4))) Ot
lemma jC:a5 em lq md cl 32 32 11 [] Iq bw=true:=by decide +kernel
lemma wC:Z em bw 11 []:=b2 (F (H k6)) (E Ot a4) jC
lemma jE:a5 mr 8589951232 4295000576 511 0 0 4 [] Is ag=true:=by decide +kernel
lemma Z5:V mr ag 4:=c0 (I (H k6)) a4 jE
lemma u7:a6 ii 5:=a7 (O (F (H (I c4))) (a1 v2))
lemma Yo:a5 fa sn ra cr cx 0x8238e3924924921862 9 [] Df bk=true:=by decide +kernel
lemma aV:Z fa bk 9 []:=b2 (G (F k6)) (E (a3 (F (F (G a8))) y4) (E (Y 3999 n8) (E (a3 (F (F (G a8))) P7) (E (a3 (F (F (G a8))) J7) (E (a3 (F (F (G a8))) o1) (E (a3 (F (F (G a8))) B8) (E (a3 (F (F (G a8))) Z5) (E (a3 (F (F (G a8))) q0) (E (Y 3999 u3) (E (Y 3999 u7) (E (Y 3999 P2) (E (a3 (I (F (G a8))) H2) a4)))))))))))) Yo
lemma Ov:V dp bp 7:=O (I (H (I c4))) n9
lemma Zk:a5 fa sn ra cr cx 0x8638e3924924921862 9 [ck] Eb bp=true:=by decide +kernel
lemma cG:Z fa bp 9 [ck]:=b2 (H (F k6)) (E (a3 (G (F (I c4))) y4) (E (Y 3807 n8) (E (a3 (G (F (I c4))) P7) (E (a3 (G (F (I c4))) J7) (E (a3 (G (F (I c4))) o1) (E (a3 (G (F (I c4))) B8) (E (a3 (G (F (I c4))) Z5) (E (a3 (G (F (I c4))) q0) (E (Y 3807 u3) (E (Y 3807 u7) (E (Y 3807 P2) (E Ov a4)))))))))))) Zk
set_option maxHeartbeats 0 in
lemma Zl:a5 fa sn ra cr di 0x8e38e4924924862 9 [ck,cs] Ec ag=true:=by decide +kernel
lemma cH:Z fa ag 9 [ck,cs]:=b2 (F (F k6)) (E y4 (E (Y 4063 n8) (E J7 (E o1 (E B8 (E Z5 (E q0 (E (Y 4063 u3) (E (Y 4063 u7) (E (Y 4063 P2) a4)))))))))) Zl
lemma aW:Z fa ag 9 [ck]:=b6 cs (H (F (I c4))) cG (b5 (F (F (I c4))) cH)
lemma aX:Z fa ag 9 []:=b6 ck (I (F (H a8))) aV (b5 (F (F (F c3))) aW)
lemma Z6:V fa ag 9:=f5 aX
lemma jF:a5 em lq md cl en 0x9a18a3 11 [co] It bo=true:=by decide +kernel
lemma wD:Z em bo 11 [co]:=b2 (I (F k6)) (E Ou (E (a3 (F (I (G a8))) q8) (E (a3 (F (I (G a8))) Z6) (E (a3 (F (I (G a8))) o1) a4)))) jF
lemma jG:a5 yv 10955546880 5402301120 ct es 0x8e49218a0 9 [] Iu ag=true:=by decide +kernel
lemma wE:V yv ag 9:=c0 (G (I k6)) (E y8 (E r4 (E P7 (E o3 (E H9 (E (Y 4063 r5) a4)))))) jG
lemma jH:a5 em lq md cl ef 0x259a48618a2 11 [ch,co] Iv bk=true:=by decide +kernel
lemma wF:Z em bk 11 [ch,co]:=b2 (H (I k6)) (E (a3 (F (F (G a8))) q8) (E (a3 (I (F (G a8))) H2) (E (a3 (F (F (G a8))) wE) (E (a3 (F (F (G a8))) y7) (E (a3 (F (F (G a8))) r4) (E (a3 (F (F (G a8))) o3) (E (Y 3999 u3) a4))))))) jH
lemma jI:a5 em lq md cl en 0x9a18a3 11 [ck,ch,co] Iw bp=true:=by decide +kernel
lemma wG:Z em bp 11 [ck,ch,co]:=b2 (F (I k6)) (E Ov (E (a3 (G (F (I c4))) y8) (E (a3 (G (F (I c4))) y7) (E (a3 (G (F (I c4))) q9) a4)))) jI
set_option maxHeartbeats 0 in
lemma jJ:a5 em lq md cl ik aa5 11 [ck,ch,cs,co] Ix ag=true:=by decide +kernel
lemma wH:Z em ag 11 [ck,ch,cs,co]:=b2 (I (I k6)) (E y8 (E q8 (E y7 (E Z6 (E H7 (E r4 (E g1 (E y5 (E q0 (E r6 (E q9 (E o3 (E k7 (E o1 (E (Y 4063 y6) a4))))))))))))))) jJ
lemma wI:Z em ag 11 [ck,ch,co]:=b6 cs (H (F (I c4))) wG (b5 (I (F (I c4))) wH)
lemma wJ:Z em ag 11 [ch,co]:=b6 ck (I (F (H a8))) wF (b5 (G (I (I c4))) wI)
lemma wK:Z em ag 11 [co]:=b6 ch (F (F (H a8))) wD (b5 (H (F (G c5))) wJ)
lemma wL:Z em ag 11 []:=b6 co (F (F (G c5))) wC (b5 (I (F (G c5))) wK)
lemma Z7:V em ag 11:=f5 wL
lemma wM:Z a9 bk 14 bk:=e3 e1 e4 (H (I (I c4))) (a3 (F (F (G a8))) Z7)
lemma Ow:V ex bn 9:=O (F (I (I c4))) z3
lemma wN:Z a9 bn 14 bn:=e3 e1 e4 (I (I (I c4))) Ow
lemma wO:Z a9 bp 14 bp:=e3 e1 e4 (G (G (G c1))) Ni
lemma wP:Z a9 bo 14 bo:=e3 e1 e4 (H (G (G c1))) (a3 (F (I (G a8))) Z7)
lemma wQ:Z a9 ag 14 ag:=e3 e1 e4 (F (G (G c1))) Z7
lemma wR:V ni bf 9:=O (I (G (G c1))) z3
lemma jK:a5 eg lc mf cj 32 33 11 [] Iy bf=true:=by decide +kernel
lemma wS:Z eg bf 11 []:=b2 (G (G k3)) (E wR a4) jK
lemma wT:V ve br 7:=O (G (H (G c1))) R7
lemma wU:V nz br 7:=O (H (H (G c1))) R7
lemma wV:V ii br 7:=O (F (H (G c1))) R7
lemma wW:V 771940398 br 8:=O (I (H (G c1))) R4
lemma Ox:V s4 aj 4:=O (G (F (G c1))) i4
lemma Oy:V jb aj 4:=O (H (F (G c1))) q9
lemma Oz:V 3194892 aj 4:=O (F (F (G c1))) o3
lemma wX:a6 vd 5:=a7 (O (G (I (G c1))) (a1 D2))
lemma q2p:a6 234938382 5:=a7 (O (H (I (G c1))) (a1 x3))
lemma q2q:V 43631411200 aj 5:=O (F (I (G c1))) pE
lemma Ph:V ab2 aj 4:=O (I (I (G c1))) i3
lemma jL:a5 eg lc mf cj di 0x9a59669a68a38e3 11 [ci] Iz br=true:=by decide +kernel
lemma wY:Z eg br 11 [ci]:=b2 (F (G k3)) (E wT (E wU (E wV (E wW (E (a3 (G (G (H c1))) Ox) (E (a3 (G (G (H c1))) Oy) (E (a3 (G (G (H c1))) Oz) (E (Y 3579 q2p) (E (a3 (G (G (H c1))) q2q) (E (a3 (G (G (H c1))) Ph) a4)))))))))) jL
lemma Pa:V yw cc 9:=O (H (G (H c1))) z3
lemma jM:a5 eg lc mf cj 32 33 11 [co,ci] Ja cc=true:=by decide +kernel
lemma wZ:Z eg cc 11 [co,ci]:=b2 (I (G k3)) (E Pa a4) jM
lemma xA:V ni bd 9:=O (F (G (H c1))) z3
lemma jN:a5 eg lc mf cj 32 33 11 [ch,co,ci] Jb bd=true:=by decide +kernel
lemma xB:Z eg bd 11 [ch,co,ci]:=b2 (G (H k3)) (E xA a4) jN
lemma Pb:V ni aj 8:=O (I (G (H c1))) C1
lemma Z8:V s2 ah 4:=O (G (H (H c1))) s0
lemma jO:a5 tj 60140293120 1077936704 io en 0x8a28a0 7 [] Jc ah=true:=by decide +kernel
lemma Pc:V tj ah 7:=c0 (H (H k3)) (E y3 (E Z8 (E B9 (E s0 a4)))) jO
lemma Pd:V wx ag 7:=O (H (H (H c1))) Pc
set_option maxHeartbeats 0 in
lemma jP:a5 rj 53963918336 575144064 db 32 33 7 [] Jd ag=true:=by decide +kernel
lemma Z9:V rj ag 7:=c0 (F (H k3)) (E I0 a4) jP
lemma Pe:V tk ag 4:=O (F (H (H c1))) g1
lemma Pf:V oa ag 4:=O (I (H (H c1))) i3
lemma lR:a5 lz xg zw cr dn ad3 9 [] Lf bL=true:=by decide +kernel
lemma q2G:Z lz bL 9 []:=b2 (I (H k3)) (E (a3 (G (F (H c1))) Y7) (E (a3 (G (F (H c1))) Pd) (E (a3 (G (F (H c1))) Z9) (E (a3 (G (F (H c1))) i3) (E (a3 (G (F (H c1))) k7) (E (a3 (G (F (H c1))) Pe) (E (a3 (G (F (H c1))) Y8) (E (a3 (G (F (H c1))) Pf) (E (a3 (G (F (H c1))) i4) (E (a3 (G (F (H c1))) B8) (E (Y 2015 w9) (E (a3 (G (F (H c1))) I0) (E (a3 (H (F (H c1))) Mq) a4))))))))))))) lR
set_option maxHeartbeats 0 in
lemma lS:a5 lz xg zw cr cx 0x8e3924924924921862 9 [ci] Lg ag=true:=by decide +kernel
lemma q2H:Z lz ag 9 [ci]:=b2 (G (F k3)) (E Y7 (E Pd (E Z9 (E i3 (E k7 (E Pe (E Y8 (E Pf (E i4 (E B8 (E (Y 4063 w9) (E I0 a4)))))))))))) lS
lemma q2I:Z lz ag 9 []:=b6 ci (F (F (H c1))) q2G (b5 (H (I (G c2))) q2H)
lemma xC:V lz ag 9:=f5 q2I
lemma Pg:V yc ak 9:=O (I (F (H c1))) xC
lemma xD:V 49404370990 aj 9:=O (G (I (H c1))) Pg
lemma xE:V gx aj 9:=O (H (I (H c1))) Y0
lemma xF:V ve aj 6:=O (F (I (H c1))) m9
lemma x1:a6 ny 7:=a7 (O (I (I (H c1))) (a1 n7))
lemma xG:V 41449840640 aj 7:=O (G (G (F c1))) P3
lemma xH:V 681738240 aj 4:=O (H (G (F c1))) q9
lemma xI:V vq aj 4:=O (F (G (F c1))) n0
lemma xJ:V 10740080640 aj 4:=O (I (G (F c1))) q0
lemma xK:V kz aj 4:=O (G (H (F c1))) g1
lemma xL:V 234938368 aj 4:=O (H (H (F c1))) i3
set_option maxHeartbeats 0 in
lemma jQ:a5 eg lc mf cj lr ze 11 [ch,cs,co,ci] Je aj=true:=by decide +kernel
lemma xM:Z eg aj 11 [ch,cs,co,ci]:=b2 (H (F k3)) (E Pb (E O9 (E xD (E xE (E xF (E (Y 4091 x1) (E xG (E Oz (E Ox (E xH (E xI (E xJ (E Ph (E xK (E xL (E Pi (E Oy (E Pj a4)))))))))))))))))) jQ
lemma xN:Z eg aj 11 [ch,co,ci]:=b6 cs (F (H (F c1))) xB (b5 (I (H (G c2))) xM)
lemma xO:Z eg aj 11 [co,ci]:=b6 ch (I (H (F c1))) wZ (b5 (H (F (G c2))) xN)
lemma xP:Z eg aj 11 [ci]:=b6 co (G (F (F c1))) wY (b5 (I (F (G c2))) xO)
lemma xQ:Z eg aj 11 []:=b6 ci (H (F (F c1))) wS (b5 (H (I (G c2))) xP)
lemma P8:V eg aj 11:=f5 xQ
lemma xR:Z a9 bf 14 bf:=e3 e1 e4 (F (F (F c1))) (a3 (F (G (I b7))) P8)
lemma xS:Z a9 br 14 br:=e3 e1 e4 (I (F (F c1))) (a3 (G (G (H c1))) P8)
lemma xT:Z a9 bg 14 bg:=e3 e1 e4 (G (I (F c1))) (a3 (H (G (I c2))) H4)
lemma xU:Z a9 ax 14 ax:=e3 e1 e4 (H (I (F c1))) z3
lemma xV:Z a9 bd 14 bd:=e3 e1 e4 (F (I (F c1))) (a3 (I (I (F c1))) P8)
lemma xW:Z a9 cc 14 cc:=e3 e1 e4 (G (G (I c1))) Pa
lemma xX:Z a9 aj 14 aj:=e3 e1 e4 (H (G (I c1))) P8
lemma xY:V ro ar 8:=O (F (G (I c1))) y8
lemma xZ:V ky ar 9:=O (I (G (I c1))) Y6
lemma Pk:V fa an 9:=O (G (H (I c1))) Z6
lemma yA:V xt ah 9:=O (H (H (I c1))) Pk
lemma yB:V 42530245095 ar 9:=O (F (H (I c1))) yA
lemma yC:V pw ar 9:=O (I (H (I c1))) Y6
lemma yD:V uy ar 9:=O (G (F (I c1))) Y0
lemma Pl:a6 tq 10:=a7 (O (H (F (I c1))) (a1 Z4))
lemma dQ:V fm ar 7:=O (F (F (I c1))) Et
abbrev Ev:=h6 a9 gv Jf ar
abbrev eV:=G4 a9 gv lv cq dk
abbrev lZ:List e8:=[⟨0,Nat.sub 0x269e88e4924924925 (d5 Ev),Ev⟩]
set_option maxHeartbeats 0 in
lemma jR:lZ.all (eV 14)=true:=by decide +kernel
lemma yE:Z a9 ar 14 ar:=K0 (F (F k3)) (E xY (E xZ (E (Y 2047 u5) (E yB (E yC (E yD (E Nz (E (Y 2047 Pl) (E (Y 2047 wX) (E (Y 2047 Qy) (E dQ a4))))))))))) jR
lemma yF:V dv ay 10:=O (I (F (I c1))) R6
lemma jS:a5 ec jg kr cf 32 33 12 [] Jg ay=true:=by decide +kernel
lemma yG:Z ec ay 12 []:=b2 (I (F k3)) (E yF a4) jS
lemma jT:a5 ec jg kr cf 32 33 12 [63] Jh cd=true:=by decide +kernel
lemma yH:Z ec cd 12 [63]:=b2 (G (I k3)) (E Mv a4) jT
lemma jU:a5 ec jg kr cf 32 33 12 [63,4032] Ji ce=true:=by decide +kernel
lemma yI:Z ec ce 12 [63,4032]:=b2 (H (I k3)) (E Nh a4) jU
lemma jV:a5 ec jg kr cf 32 33 12 [63,4032,cn] Jj bt=true:=by decide +kernel
lemma yJ:Z ec bt 12 [63,4032,cn]:=b2 (F (I k3)) (E Nw a4) jV
lemma jW:a5 ec jg kr cf 32 34 12 [63,4032,cn,cm] Jk bn=true:=by decide +kernel
lemma yK:Z ec bn 12 [63,4032,cn,cm]:=b2 (I (I k3)) (E Ow a4) jW
lemma yL:V 408946176 ah 4:=O (G (I (I c1))) r7
lemma yM:V ix ah 4:=O (H (I (I c1))) r7
lemma jX:a5 xi 51548261376 1077936192 mz 0 0 4 [] Jl X=true:=by decide +kernel
lemma yN:a6 xi 4:=g9 (G (G k4)) a4 jX
lemma yO:a6 698616384 4:=a7 (O (F (I (I c1))) (a1 yN))
lemma Qg:V ns ar 4:=O (I (I (I c1))) s0
lemma lW:a5 fv ww L0 mx da 0x924924924921 9 [] Lk aw=true:=by decide +kernel
lemma q2O:Z fv aw 9 []:=b2 (H (G k4)) (E (a3 (F (I (G b4))) Pc) (E (a3 (F (I (G b4))) Aa) (E (a3 (F (I (G b4))) N4) (E (a3 (F (I (G b4))) N5) (E (a3 (F (I (G b4))) B9) (E (a3 (F (I (G b4))) s0) (E (a3 (H (H (H b4))) Qg) (E (a3 (H (H (H b4))) Rc) a4)))))))) lW
lemma I6:a6 pj 6:=a7 (O (G (G (G c9))) (a1 P5))
lemma Qc:a6 o7 6:=a7 (O (H (G (G c9))) (a1 I6))
lemma Qz:a6 xq 6:=a7 (O (F (G (G c9))) (a1 Qc))
set_option maxHeartbeats 0 in
lemma lX:a5 fv ww L0 mx dn ad2 9 [ci] Ll ah=true:=by decide +kernel
lemma q2P:Z fv ah 9 [ci]:=b2 (F (G k4)) (E y3 (E Aa (E yL (E N4 (E W2 (E yM (E N5 (E Z8 (E B9 (E X1 (E s0 (E (Y 4087 yO) (E (Y 4087 Qz) a4))))))))))))) lX
lemma q2Q:Z fv ah 9 []:=b6 ci (G (H (G b7))) q2O (b5 (H (I (G c2))) q2P)
lemma yP:V fv ah 9:=f5 q2Q
lemma yQ:V fv ak 9:=O (I (G (G c9))) yP
lemma yR:V 988286650 ak 9:=O (G (H (G c9))) N8
lemma yS:V dz ak 9:=O (H (H (G c9))) Y1
lemma yT:V 1311045 ah 4:=O (F (H (G c9))) j7
lemma I3:a6 vv 5:=a7 (O (I (H (G c9))) (a1 y2))
set_option maxHeartbeats 0 in
lemma jY:a5 xu 36515875074 5370282213 cr cx 0x8e38e4924924924862 9 [] Jm ah=true:=by decide +kernel
lemma yU:V xu ah 9:=c0 (I (G k4)) (E Oh (E Pm (E Z1 (E B6 (E Mn (E yT (E J6 (E j7 (E J5 (E (Y 4087 y2) (E (Y 4087 I3) (E y1 a4)))))))))))) jY
lemma yV:V ph ak 9:=O (G (F (G c9))) yU
lemma yW:V 10385895 bf 9:=O (H (F (G c9))) Oe
lemma jZ:a5 ep rx tc cl 32 32 10 [] Jn bf=true:=by decide +kernel
lemma yX:Z ep bf 10 []:=b2 (G (H k4)) (E yW a4) jZ
lemma Pn:V 13372659 aq 8:=O (F (F (G c9))) X0
lemma kA:a5 wq 62287776770 1078461177 cl 2080 2145 10 [] Jo aq=true:=by decide +kernel
lemma yY:V wq aq 10:=c0 (H (H k4)) (E My (E Pn a4)) kA
lemma yZ:V ep al 10:=O (I (F (G c9))) yY
lemma zA:Z ep bg 10 [ci]:=w4 [ci] (a3 (H (G (I c2))) yZ)
lemma Po:V xy aj 7:=O (G (I (G c9))) Z9
lemma Pp:V il aj 7:=O (H (I (G c9))) y0
lemma zB:V 24966 ap 4:=O (F (I (G c9))) g1
lemma Pq:V rg aj 4:=O (I (I (G c9))) i4
lemma q2r:V gp ap 4:=O (H (G (H c9))) i3
lemma kB:a5 ep rx tc cl da 0x9649259628a2 10 [ck,ci] Jp bd=true:=by decide +kernel
lemma zC:Z ep bd 10 [ck,ci]:=b2 (I (H k4)) (E (a3 (I (I (F c1))) P3) (E (a3 (I (I (F c1))) Po) (E (a3 (I (I (F c1))) Pp) (E (a3 (F (G (H c9))) zB) (E (a3 (I (I (F c1))) Pq) (E (a3 (I (I (F c1))) W8) (E (Y 3835 W3) (E (a3 (F (G (H c9))) q2r) a4)))))))) kB
lemma zD:V zn aj 7:=O (I (G (H c9))) y0
lemma zE:V 798912 aj 4:=O (G (H (H c9))) o3
lemma zF:a6 40802347430 6:=a7 (O (H (H (H c9))) (a1 P4))
set_option maxHeartbeats 0 in
lemma kC:a5 ep rx tc cl dy 0x239249658a28a2 10 [ck,cs,ci] Jq aj=true:=by decide +kernel
lemma zG:Z ep aj 10 [ck,cs,ci]:=b2 (G (F k4)) (E P3 (E Po (E zD (E Pp (E zE (E Pq (E (Y 4091 R9) (E (Y 4091 W3) (E (Y 4091 zF) a4))))))))) kC
lemma zH:Z ep aj 10 [ck,ci]:=b6 cs (F (H (F c1))) zC (b5 (F (H (H c9))) zG)
lemma zI:Z ep aj 10 [ci]:=b6 ck (I (H (H c9))) zA (b5 (G (F (H c9))) zH)
lemma zJ:Z ep aj 10 []:=b6 ci (H (F (F c1))) yX (b5 (H (I (G c2))) zI)
lemma zK:V ep aj 10:=f5 zJ
lemma zL:V 64340627195 ak 10:=O (H (F (H c9))) zK
lemma x2:a6 ju 7:=a7 (O (F (F (H c9))) (a1 n7))
lemma q1:a6 fp 7:=a7 (O (I (F (H c9))) (a1 x2))
lemma zM:V ot ak 4:=O (G (I (H c9))) s0
lemma Pr:V kx ak 4:=O (H (I (H c9))) s0
lemma zN:V 6817408 ak 4:=O (F (I (H c9))) o3
lemma zO:V s2 ak 4:=O (I (I (H c9))) r7
lemma Ps:a6 ac1 5:=a7 (O (G (G (F c9))) (a1 q3))
lemma I4:a6 jk 5:=a7 (O (H (G (F c9))) (a1 x3))
lemma I5:a6 jl 5:=a7 (O (F (G (F c9))) (a1 C0))
set_option maxHeartbeats 0 in
lemma kD:a5 ec jg kr cf ks wh 12 [63,4032,cn,cm,cg] Jr ak=true:=by decide +kernel
lemma zP:Z ec ak 12 [63,4032,cn,cm,cg]:=b2 (H (F k4)) (E Pg (E yQ (E yR (E N8 (E (Y 3071 u5) (E yS (E yV (E zL (E (Y 3071 q1) (E zM (E Pr (E Ab (E zN (E zO (E (Y 3071 Ps) (E (Y 3071 I4) (E (Y 3071 N6) (E (Y 3071 I5) (E (Y 3071 p9) a4))))))))))))))))))) kD
lemma zQ:Z ec ak 12 [63,4032,cn,cm]:=b6 cg (I (G (F c9))) yK (b5 (G (H (F c9))) zP)
lemma zR:Z ec ak 12 [63,4032,cn]:=b6 cm (H (H (F c9))) yJ (b5 (F (H (F c9))) zQ)
lemma zS:Z ec ak 12 [63,4032]:=b6 cn (I (H (F c9))) yI (b5 (G (F (F c9))) zR)
lemma zT:Z ec ak 12 [63]:=b6 4032 (H (F (F c9))) yH (b5 (F (F (F c9))) zS)
lemma zU:Z ec ak 12 []:=b6 63 (I (F (F c9))) yG (b5 (G (I (G c6))) zT)
lemma Pt:V ec ak 12:=f5 zU
lemma zV:V dj aF 12:=O (G (I (F c9))) Pt
lemma zW:Z a9 aF 14 aF:=e3 e1 e4 (H (I (F c9))) zV
lemma kE:a5 ya 27919738114 5374513885 cw 32 32 12 [] Js al=true:=by decide +kernel
lemma zX:V ya al 12:=c0 (F (F k4)) (E H4 a4) kE
lemma zY:Z a9 al 14 al:=e3 e1 e4 (F (I (F c9))) zX
lemma zZ:Z a9 ak 14 ak:=e3 e1 e4 (I (I (F c9))) Pt
lemma qa:Z a9 ap 14 ap:=e3 e1 e4 (G (G (I c9))) Nv
lemma qb:V 855641331 an 8:=O (H (G (I c9))) q8
lemma qc:V vc an 8:=O (F (G (I c9))) q8
lemma qd:V vk an 8:=O (I (G (I c9))) H1
lemma qe:V uz an 9:=O (G (H (I c9))) Ob
abbrev Ew:=h6 a9 gv Jt an
abbrev eW:=G4 a9 gv lv cq es
abbrev mA:List e8:=[⟨0,Nat.sub 0x924925965 (d5 Ew),Ew⟩]
lemma kF:mA.all (eW 14)=true:=by decide +kernel
lemma qf:Z a9 an 14 an:=K0 (I (F k4)) (E qb (E qc (E qd (E (Y 3967 u5) (E qe (E Pk a4)))))) kF
lemma qg:V pa ah 9:=O (H (H (I c9))) y7
lemma qh:V jr ah 6:=O (F (H (I c9))) y3
lemma z4:a6 me 5:=a7 (O (I (H (I c9))) (a1 D3))
lemma Pu:a6 ma 5:=a7 (O (G (F (I c9))) (a1 x3))
lemma Pv:a6 mw 5:=a7 (O (H (F (I c9))) (a1 D2))
lemma Pw:a6 fm 6:=a7 (O (F (F (I c9))) (a1 u6))
lemma Px:a6 xc 6:=a7 (O (I (F (I c9))) (a1 Pw))
lemma Py:a6 xd 6:=a7 (O (G (I (I c9))) (a1 I6))
lemma Pz:a6 wz 6:=a7 (O (H (I (I c9))) (a1 I6))
lemma Ra:a6 aa8 4:=a7 (O (F (I (I c9))) (a1 C2))
lemma Rb:a6 xh 4:=a7 (O (I (I (I c9))) (a1 C2))
lemma Qn:V ez al 7:=O (G (G (G d2))) Z0
lemma Yu:a5 kw xj zr cz dn ad5 8 [] Dl al=true:=by decide +kernel
lemma bH:Z kw al 8 []:=b2 (G (I k4)) (E (Y 4031 D2) (E (Y 4031 z4) (E (Y 4031 Pu) (E (Y 4031 Pv) (E (Y 4031 P0) (E (Y 4031 I2) (E (Y 4031 Px) (E (Y 4031 Py) (E (Y 4031 u6) (E (Y 4031 Pz) (E (Y 4031 Ra) (E (Y 4031 Rb) (E Qn a4))))))))))))) Yu
lemma Yv:a5 kw xj zr cz cx 0x8e38618618a28a28a2 8 [ck] Dm X=true:=by decide +kernel
lemma bI:Z kw X 8 [ck]:=b2 (H (I k4)) (E (a1 D2) (E (a1 z4) (E (a1 Pu) (E (a1 Pv) (E (a1 P0) (E (a1 I2) (E (a1 Px) (E (a1 Py) (E (a1 u6) (E (a1 Pz) (E (a1 Ra) (E (a1 Rb) a4)))))))))))) Yv
lemma bJ:Z kw X 8 []:=b6 ck (G (G (F b7))) bH (b5 (F (F (F c3))) bI)
lemma Qa:a6 kw 8:=a7 (f5 bJ)
lemma C5:a6 nn 8:=a7 (O (H (G (G d2))) (a1 Qa))
lemma I7:a6 o2 8:=a7 (O (F (G (G d2))) (a1 C5))
lemma qi:V s4 ah 4:=O (I (G (G d2))) i4
lemma qj:V 204521472 ah 4:=O (G (H (G d2))) q9
lemma kG:a5 de fe fs cy da uu 10 [] Ju ah=true:=by decide +kernel
lemma qk:Z de ah 10 []:=b2 (F (I k4)) (E qg (E qh (E (Y 4087 I7) (E (Y 4087 C5) (E qi (E Mt (E X2 (E qj a4)))))))) kG
lemma ql:V mo ai 8:=O (H (H (G d2))) C1
lemma kH:a5 de fe fs cy 2080 2145 10 [cn] Jv ai=true:=by decide +kernel
lemma qm:Z de ai 10 [cn]:=b2 (I (I k4)) (E Ny (E ql a4)) kH
lemma kI:a5 de fe fs cy 2080 2145 10 [cn,cm] Jw aj=true:=by decide +kernel
lemma qn:Z de aj 10 [cn,cm]:=b2 (G (G i8)) (E Pb (E Nx a4)) kI
lemma kJ:a5 de fe fs cy da uu 10 [dm,cn,cm] Jx ag=true:=by decide +kernel
lemma qo:Z de ag 10 [dm,cn,cm]:=b2 (H (G i8)) (E y7 (E X6 (E (Y 4063 I7) (E (Y 4063 C5) (E O6 (E X8 (E H5 (E O8 a4)))))))) kJ
lemma qp:V 49073541120 ar 8:=O (F (H (G d2))) P9
lemma kK:a5 de fe fs cy 32 33 10 [dm,cn,cm,cg] Jy ar=true:=by decide +kernel
lemma qq:Z de ar 10 [dm,cn,cm,cg]:=b2 (F (G i8)) (E qp a4) kK
lemma kL:a5 de fe fs cy 32 33 10 [dm,cn,cm,cg,ci] Jz aF=true:=by decide +kernel
lemma qr:Z de aF 10 [dm,cn,cm,cg,ci]:=b2 (I (G i8)) (E O7 a4) kL
lemma kM:a5 de fe fs cy 32 33 10 [dm,cn,cm,cg,co,ci] Ka an=true:=by decide +kernel
lemma qs:Z de an 10 [dm,cn,cm,cg,co,ci]:=b2 (G (H i8)) (E P9 a4) kM
lemma Q0:a6 vj 5:=a7 (O (I (H (G d2))) (a1 P1))
lemma Qb:a6 jv 5:=a7 (O (G (F (G d2))) (a1 r5))
lemma Ac:a6 ms 5:=a7 (O (H (F (G d2))) (a1 r5))
lemma Ad:a6 iq 5:=a7 (O (F (F (G d2))) (a1 R9))
lemma I8:a6 jr 5:=a7 (O (I (F (G d2))) (a1 Ad))
lemma Q1:a6 sd 6:=a7 (O (G (I (G d2))) (a1 P5))
lemma Ae:a6 li 6:=a7 (O (H (I (G d2))) (a1 I6))
lemma qt:a6 vq 3:=a7 (O (F (I (G d2))) (a1 x9))
lemma qu:a6 184594432 3:=a7 (O (I (I (G d2))) (a1 x9))
lemma kN:a5 nt 28339150848 1112051712 cz er ac6 8 [] Kb X=true:=by decide +kernel
lemma J0:a6 nt 8:=g9 (H (H i8)) (E Q0 (E Qb (E R8 (E C4 (E Ac (E I8 (E I9 (E Q1 (E Ae (E P5 (E Af (E M9 (E qt (E qu a4)))))))))))))) kN
lemma Ag:a6 tw 8:=a7 (O (G (G (H d2))) (a1 J0))
lemma J1:a6 nz 5:=a7 (O (H (G (H d2))) (a1 P1))
lemma qv:a6 nm 6:=a7 (O (F (G (H d2))) (a1 Qc))
lemma Yh:a5 de fe fs cy ks wi 10 [dm,cn,cm,cg,ch,co,ci] Cy ap=true:=by decide +kernel
lemma aC:Z de ap 10 [dm,cn,cm,cg,ch,co,ci]:=b2 (F (H i8)) (E (Y 3839 C3) (E (Y 3839 n8) (E (Y 3839 n7) (E (Y 3839 Ag) (E (Y 3839 I7) (E (Y 3839 C5) (E (Y 3839 Ay) (E (Y 3839 w9) (E (Y 3839 P0) (E (Y 3839 I8) (E (Y 3839 J1) (E (Y 3839 q7) (E (Y 3839 y9) (E (Y 3839 y6) (E (Y 3839 I2) (E (Y 3839 Ac) (E (Y 3839 r5) (E (Y 3839 qv) (E X7 a4))))))))))))))))))) Yh
set_option maxHeartbeats 0 in
lemma Yi:a5 de fe fs cy ik aa6 10 [dm,cn,cm,cg,ch,cs,co,ci] Cz X=true:=by decide +kernel
lemma aD:Z de X 10 [dm,cn,cm,cg,ch,cs,co,ci]:=b2 (I (H i8)) (E (a1 C3) (E (a1 n8) (E (a1 n7) (E (a1 Ag) (E (a1 I7) (E (a1 C5) (E (a1 Ay) (E (a1 w9) (E (a1 I8) (E (a1 J1) (E (a1 q7) (E (a1 y6) (E (a1 I2) (E (a1 Ac) (E (a1 r5) a4))))))))))))))) Yi
lemma qw:Z de X 10 [dm,cn,cm,cg,ch,co,ci]:=b6 cs (F (I (H b7))) aC (b5 (I (G (H d2))) aD)
lemma qx:Z de X 10 [dm,cn,cm,cg,co,ci]:=b6 ch (F (G (F b7))) qs (b5 (G (H (H d2))) qw)
lemma qy:Z de X 10 [dm,cn,cm,cg,ci]:=b6 co (I (G (F c4))) qr (b5 (H (H (H d2))) qx)
lemma qz:Z de X 10 [dm,cn,cm,cg]:=b6 ci (G (H (F b7))) qq (b5 (F (H (H d2))) qy)
lemma q10:Z de X 10 [dm,cn,cm]:=b6 cg (G (F (H b7))) qo (b5 (I (H (H d2))) qz)
lemma q11:Z de X 10 [cn,cm]:=b6 dm (G (F (H d2))) qn (b5 (H (F (H d2))) q10)
lemma q12:Z de X 10 [cn]:=b6 cm (F (F (H b7))) qm (b5 (F (F (H d2))) q11)
lemma q13:Z de X 10 []:=b6 cn (G (I (H b7))) qk (b5 (I (F (H d2))) q12)
lemma q14:a6 de 10:=a7 (f5 q13)
lemma q15:V ex al 8:=O (G (I (H d2))) y8
lemma kO:a5 fd rl tg ct 32 32 9 [] Kc al=true:=by decide +kernel
lemma q16:V fd al 9:=c0 (G (F i8)) (E W9 a4) kO
lemma kP:a5 dc ey fk cl 2080 2081 10 [] Kd al=true:=by decide +kernel
lemma q17:Z dc al 10 []:=b2 (H (F i8)) (E q15 (E q16 a4)) kP
lemma q18:V iq an 6:=O (H (I (H d2))) O5
lemma q19:V iw an 4:=O (F (I (H d2))) r7
lemma kQ:a5 dc ey fk cl eb 0x249638e1 10 [ck] Ke an=true:=by decide +kernel
lemma q1a:Z dc an 10 [ck]:=b2 (F (F i8)) (E Qd (E Ah (E q18 (E q19 (E (Y 3967 q3) a4))))) kQ
lemma Ai:V tn ag 5:=O (I (I (H d2))) w8
lemma kR:a5 fd rl tg ct en 0x8a38e0 8 [] Kf ag=true:=by decide +kernel
lemma q1b:V fd ag 8:=c0 (I (F i8)) (E y0 (E O6 (E Nn (E Ai a4)))) kR
lemma Qe:V fd ar 8:=O (G (G (F d2))) q1b
lemma q1c:V 55616474355 ak 8:=O (H (G (F d2))) Qe
lemma Qf:V ix ak 4:=O (F (G (F d2))) g1
lemma q1d:V dg ak 4:=O (I (G (F d2))) A5
lemma kS:a5 dc ey fk cl da 0x8259659618a0 10 [ck,ch] Kg ak=true:=by decide +kernel
lemma q1e:Z dc ak 10 [ck,ch]:=b2 (G (I i8)) (E N8 (E (Y 3071 q1) (E q1c (E Qf (E Pr (E Ab (E q1d (E (Y 3071 u5) a4)))))))) kS
lemma q1f:V eo ar 9:=O (G (H (F d2))) N7
lemma q1g:V rm ar 4:=O (H (H (F d2))) q0
lemma q1h:V kx ar 4:=O (F (H (F d2))) s0
lemma q1i:V pe ar 4:=O (I (H (F d2))) i4
lemma q1j:V 37590141120 ar 5:=O (G (F (F d2))) w8
lemma kT:a5 dc ey fk cl dy 0x209259659618a0 10 [ck,ch,cp] Kh ar=true:=by decide +kernel
lemma q1k:Z dc ar 10 [ck,ch,cp]:=b2 (H (I i8)) (E q1f (E (Y 2047 V8) (E Qe (E q1g (E Qg (E q1h (E q1i (E q1j (E (Y 2047 u5) a4))))))))) kT
lemma q1l:V eo ao 9:=O (H (F (F d2))) N7
lemma kU:a5 dc ey fk cl 32 32 10 [ck,ch,cp,ci] Ki ao=true:=by decide +kernel
lemma q1m:Z dc ao 10 [ck,ch,cp,ci]:=b2 (F (I i8)) (E q1l a4) kU
lemma kV:a5 dc ey fk cl 32 33 10 [4032,ck,ch,cp,ci] Kj ag=true:=by decide +kernel
lemma q1n:Z dc ag 10 [4032,ck,ch,cp,ci]:=b2 (I (I i8)) (E C1 a4) kV
lemma kW:a5 dc ey fk cl 32 33 10 [4032,cg,ck,ch,cp,ci] Kk aq=true:=by decide +kernel
lemma q1o:Z dc aq 10 [4032,cg,ck,ch,cp,ci]:=b2 (G (G p8)) (E Pn a4) kW
lemma kX:a5 dv lm mt dx 32 32 9 [] Kl ah=true:=by decide +kernel
lemma q1p:V dv ah 9:=c0 (H (G p8)) (E B7 a4) kX
lemma q1q:V 38177343715 ai 9:=O (F (F (F d2))) q1p
lemma kY:a5 dc ey fk cl 32 32 10 [63,4032,cg,ck,ch,cp,ci] Km ai=true:=by decide +kernel
lemma q1r:Z dc ai 10 [63,4032,cg,ck,ch,cp,ci]:=b2 (F (G p8)) (E q1q a4) kY
lemma kZ:a5 dc ey fk cl 32 32 10 [63,4032,cm,cg,ck,ch,cp,ci] Kn ah=true:=by decide +kernel
lemma q1s:Z dc ah 10 [63,4032,cm,cg,ck,ch,cp,ci]:=b2 (I (G p8)) (E N7 a4) kZ
lemma Qi:a6 aa9 5:=a7 (O (I (F (F d2))) (a1 q7))
lemma q1t:a6 834931825 6:=a7 (O (G (I (F d2))) (a1 Qj))
lemma lB:a5 eo vn vi cr da 0x8618a28a28a2 8 [] Kp X=true:=by decide +kernel
lemma q1u:a6 eo 8:=g9 (G (H p8)) (E Qh (E N6 (E Qi (E Ps (E p9 (E y2 (E u8 (E q1t a4)))))))) lB
lemma Aj:a6 lf 5:=a7 (O (H (I (F d2))) (a1 Ad))
lemma Q2:a6 mb 6:=a7 (O (F (I (F d2))) (a1 Oq))
lemma z5:a6 gw 6:=a7 (O (I (I (F d2))) (a1 Pw))
lemma Yr:a5 dz nl o0 cr di 0x8218618a28a28a2 8 [] Di ah=true:=by decide +kernel
lemma bB:Z dz ah 8 []:=b2 (H (H p8)) (E (Y 4087 C4) (E (Y 4087 z8) (E (Y 4087 Aj) (E (Y 4087 D3) (E (Y 4087 z4) (E (Y 4087 q3) (E (Y 4087 Q2) (E (Y 4087 u8) (E (Y 4087 z5) (E Z0 a4)))))))))) Yr
lemma Zm:a5 dz nl o0 cr di 0x7e18618a28a28a2 8 [cn] Ed ag=true:=by decide +kernel
lemma cI:Z dz ag 8 [cn]:=b2 (F (H p8)) (E (Y 4063 C4) (E (Y 4063 z8) (E (Y 4063 Aj) (E (Y 4063 D3) (E (Y 4063 z4) (E (Y 4063 q3) (E (Y 4063 Q2) (E (Y 4063 u8) (E (Y 4063 z5) (E C1 a4)))))))))) Zm
lemma Zt:a5 dz nl o0 cr di 0x8618618a28a28a2 8 [cn,cg] Ek ai=true:=by decide +kernel
lemma cS:Z dz ai 8 [cn,cg]:=b2 (I (H p8)) (E (Y 4079 C4) (E (Y 4079 z8) (E (Y 4079 Aj) (E (Y 4079 D3) (E (Y 4079 z4) (E (Y 4079 q3) (E (Y 4079 Q2) (E (Y 4079 u8) (E (Y 4079 z5) (E X3 a4)))))))))) Zt
lemma q2t:a6 od 4:=a7 (O (G (G (I d2))) (a1 G8))
lemma dH:a6 851971200 4:=a7 (O (H (G (I d2))) (a1 q2t))
lemma Zu:a5 dz nl o0 cr da 0x8e18618a28a2 8 [cn,cm,cg] El X=true:=by decide +kernel
lemma cT:Z dz X 8 [cn,cm,cg]:=b2 (G (F p8)) (E (a1 z8) (E (a1 D3) (E (a1 z4) (E (a1 q3) (E (a1 Q2) (E (a1 u8) (E (a1 z5) (E (a1 dH) a4)))))))) Zu
lemma cJ:Z dz X 8 [cn,cg]:=b6 cm (F (F (H b7))) cS (b5 (F (G (I d2))) cT)
lemma bC:Z dz X 8 [cn]:=b6 cg (G (F (H b7))) cI (b5 (I (G (I d2))) cJ)
lemma bD:Z dz X 8 []:=b6 cn (G (I (H b7))) bB (b5 (I (F (H d2))) bC)
lemma Q3:a6 dz 8:=a7 (f5 bD)
lemma lC:a5 dc ey fk cl di 0x8249249248618a2 10 [63,4032,cn,cm,cg,ck,ch,cp,ci] Kq X=true:=by decide +kernel
lemma q1v:Z dc X 10 [63,4032,cn,cm,cg,ck,ch,cp,ci]:=b2 (H (F p8)) (E (a1 q1) (E (a1 V8) (E (a1 q1u) (E (a1 Q3) (E (a1 z8) (E (a1 z4) (E (a1 Qi) (E (a1 p9) (E (a1 q3) (E (a1 u5) a4)))))))))) lC
lemma q1w:Z dc X 10 [63,4032,cm,cg,ck,ch,cp,ci]:=b6 cn (G (I (H b7))) q1s (b5 (G (H (I d2))) q1v)
lemma q1x:Z dc X 10 [63,4032,cg,ck,ch,cp,ci]:=b6 cm (F (F (H b7))) q1r (b5 (H (H (I d2))) q1w)
lemma q1y:Z dc X 10 [4032,cg,ck,ch,cp,ci]:=b6 63 (F (H (I d2))) q1o (b5 (I (H (I d2))) q1x)
lemma q1z:Z dc X 10 [4032,ck,ch,cp,ci]:=b6 cg (G (F (H b7))) q1n (b5 (G (F (I d2))) q1y)
lemma q1A:Z dc X 10 [ck,ch,cp,ci]:=b6 4032 (F (H (H b7))) q1m (b5 (H (F (I d2))) q1z)
lemma q1B:Z dc X 10 [ck,ch,cp]:=b6 ci (G (H (F b7))) q1k (b5 (F (F (I d2))) q1A)
lemma q1C:Z dc X 10 [ck,ch]:=b6 cp (H (G (F c4))) q1e (b5 (H (F (H a8))) q1B)
lemma q1D:Z dc X 10 [ck]:=b6 ch (F (G (F b7))) q1a (b5 (I (H (G a8))) q1C)
lemma q1E:Z dc X 10 []:=b6 ck (G (G (F b7))) q17 (b5 (F (F (F c3))) q1D)
lemma q1F:a6 dc 10:=a7 (f5 q1E)
lemma q1G:a6 664697319 10:=a7 (O (G (I (I d2))) (a1 q1F))
lemma lD:a5 sf 19679936514 5408030741 cr es 0x9218a28a0 8 [] Kr X=true:=by decide +kernel
lemma Ql:a6 sf 8:=g9 (I (I p8)) (E q1 (E x3 (E W4 (E y9 (E Qk (E x9 a4)))))) lD
lemma q1H:a6 3195648 3:=a7 (O (G (G (G e6))) (a1 D1))
lemma q1I:a6 mr 3:=a7 (O (H (G (G e6))) (a1 D1))
lemma q1J:a6 1331520 3:=a7 (O (F (G (G e6))) (a1 D1))
lemma lE:a5 uq 8592310528 5369795136 db eb 0x228a2820 6 [] Ks X=true:=by decide +kernel
lemma q1K:a6 uq 6:=g9 (G (G m1)) (E u3 (E q7 (E q1H (E q1I (E q1J a4))))) lE
lemma q1L:a6 16110120975 8:=a7 (O (G (F (G e6))) (a1 Ql))
lemma Ak:a6 ue 5:=a7 (O (H (F (G e6))) (a1 v2))
lemma Yl:a5 ek nv oz cz eb aa3 8 [] Dc ag=true:=by decide +kernel
lemma aL:Z ek ag 8 []:=b2 (I (G m1)) (E (Y 4063 Ak) (E (Y 4063 u7) (E (Y 4063 Q1) (E i3 (E r6 a4))))) Yl
lemma Zj:a5 ek nv oz cz eb aa3 8 [cg] Ea ai=true:=by decide +kernel
lemma cE:Z ek ai 8 [cg]:=b2 (G (H m1)) (E (Y 4079 Q0) (E (Y 4079 J1) (E (Y 4079 J2) (E As (E On a4))))) Zj
lemma Zr:a5 ek nv oz cz dy 0x1f8e18628a28a2 8 [cm,cg] Ei aj=true:=by decide +kernel
lemma cQ:Z ek aj 8 [cm,cg]:=b2 (H (H m1)) (E (Y 4091 Q0) (E (Y 4091 Ak) (E (Y 4091 J1) (E (Y 4091 u7) (E (Y 4091 S0) (E (Y 4091 Q1) (E (Y 4091 J2) (E (Y 4091 w6) (E O9 a4))))))))) Zr
lemma Zs:a5 ek nv oz cz da 0x8e18628a28a2 8 [dm,cm,cg] Ej X=true:=by decide +kernel
lemma cR:Z ek X 8 [dm,cm,cg]:=b2 (F (H m1)) (E (a1 Q0) (E (a1 Ak) (E (a1 J1) (E (a1 u7) (E (a1 S0) (E (a1 Q1) (E (a1 J2) (E (a1 w6) a4)))))))) Zs
lemma cF:Z ek X 8 [cm,cg]:=b6 dm (G (F (H d2))) cQ (b5 (F (F (G e6))) cR)
lemma aM:Z ek X 8 [cg]:=b6 cm (F (F (H b7))) cE (b5 (I (F (G e6))) cF)
lemma aO:Z ek X 8 []:=b6 cg (G (F (H b7))) aL (b5 (G (I (G e6))) aM)
lemma z6:a6 ek 8:=a7 (f5 aO)
lemma u9:a6 kf 8:=a7 (O (H (I (G e6))) (a1 z6))
lemma q1M:a6 56720624896 6:=a7 (O (I (I (G e6))) (a1 x0))
lemma lF:a5 xe 51883543808 4837081140 dx 2080 2080 7 [] Kt X=true:=by decide +kernel
lemma q1N:a6 xe 7:=g9 (I (H m1)) (E Qm (E q1M a4)) lF
lemma q1O:a6 30541987868 7:=a7 (O (G (G (H e6))) (a1 q1N))
lemma lG:a5 df fh fu cf ef 0x238e28a2921 11 [] Ku ap=true:=by decide +kernel
lemma q1P:Z df ap 11 []:=b2 (G (F m1)) (E X7 (E Nu (E (Y 3839 Ql) (E (Y 3839 q1L) (E (Y 3839 u9) (E (Y 3839 q1O) (E (Y 3839 x1) a4))))))) lG
lemma q1Q:V sy al 4:=O (H (G (H e6))) Sk
lemma q1R:V ij al 4:=O (F (G (H e6))) r7
lemma lH:a5 df fh fu cf ef 0x269a38e3921 11 [cs] Kv al=true:=by decide +kernel
lemma q1S:Z df al 11 [cs]:=b2 (H (F m1)) (E W7 (E M8 (E (Y 4031 n7) (E Qn (E (Y 4031 q1) (E q1Q (E q1R a4))))))) lH
lemma q1T:V iu ag 4:=O (I (G (H e6))) g1
lemma lI:a5 kg 28339077120 1112014848 io en 0x8a28a0 7 [] Kw ag=true:=by decide +kernel
lemma q1U:V kg ag 7:=c0 (F (F m1)) (E m9 (E q1T (E J7 (E H9 a4)))) lI
lemma Qo:V kh ak 7:=O (G (H (H e6))) q1U
lemma lJ:a5 uh 19680026624 5408034816 cr da 0x8e48618a28a0 8 [] Kx X=true:=by decide +kernel
lemma Qp:a6 uh 8:=g9 (I (F m1)) (E n7 (E Op (E C4 (E Qb (E I6 (E u6 (E P6 (E C2 a4)))))))) lJ
lemma Q6:a6 lw 5:=a7 (O (H (H (H e6))) (a1 R9))
lemma lK:a5 ul 19612639234 1107300369 db jz 0x21821 6 [] Ky ak=true:=by decide +kernel
lemma Qq:V ul ak 6:=c0 (G (I m1)) (E Q5 (E (Y 3071 Q6) (E (Y 3071 C2) a4))) lK
lemma Ys:a5 lh yd L2 cr eb 0x208618e3 8 [] Dj ax=true:=by decide +kernel
lemma bE:Z lh ax 8 []:=b2 (H (I m1)) (E (a3 (H (H (G b4))) Q5) (E (a3 (H (H (G b4))) R3) (E (a3 (H (H (G b4))) Qq) (E (Y 3067 Ae) (E Ms a4))))) Ys
lemma Yt:a5 lh yd L2 cr en 0x8618e3 8 [dm] Dk ak=true:=by decide +kernel
lemma bF:Z lh ak 8 [dm]:=b2 (F (I m1)) (E Q5 (E R3 (E Qq (E (Y 3071 Ae) a4)))) Yt
lemma bG:Z lh ak 8 []:=b6 dm (F (H (H e6))) bE (b5 (I (H (H e6))) bF)
lemma Qr:V lh ak 8:=f5 bG
lemma Qs:V yj ak 4:=O (G (F (H e6))) g1
lemma Zz:a5 df fh fu cf er ac7 11 [ck,cs] Eq bn=true:=by decide +kernel
lemma dN:Z df bn 11 [ck,cs]:=b2 (I (I m1)) (E (a3 (I (H (H a8))) Qo) (E (a3 (I (H (H a8))) Q4) (E (Y 3039 q1) (E (Y 3039 x2) (E (Y 3039 u9) (E (Y 3039 z6) (E (Y 3039 Qp) (E (a3 (I (H (H a8))) Qr) (E (a3 (I (H (H a8))) Qs) (E (a3 (I (H (H a8))) J8) (E (a3 (I (H (H a8))) Qf) (E (a3 (I (H (H a8))) Av) (E (Y 3039 I5) (E Es a4)))))))))))))) Zz
lemma aA:a5 df fh fu cf dk 0x259a68a28a28e38e3 11 [cg,ck,cs] Er ak=true:=by decide +kernel
lemma dO:Z df ak 11 [cg,ck,cs]:=b2 (G (G w3)) (E Qo (E Q4 (E (Y 3071 q1) (E (Y 3071 x2) (E (Y 3071 u9) (E (Y 3071 z6) (E (Y 3071 Qp) (E Qr (E Qs (E J8 (E (Y 3071 I5) a4))))))))))) aA
lemma q1V:Z df ak 11 [ck,cs]:=b6 cg (I (G (F c9))) dN (b5 (H (F (H e6))) dO)
lemma Qu:a6 oe 5:=a7 (O (F (F (H e6))) (a1 Ad))
lemma J3:a6 vx 5:=a7 (O (I (F (H e6))) (a1 C0))
lemma Qv:a6 ye 6:=a7 (O (G (I (H e6))) (a1 u6))
lemma Qw:a6 7188507 6:=a7 (O (H (I (H e6))) (a1 q1K))
lemma Qx:a6 2662410 3:=a7 (O (F (I (H e6))) (a1 Af))
lemma Yp:a5 gj yf St ct cx 0x8249218618a28a28a2 8 [] Dg ak=true:=by decide +kernel
lemma aY:Z gj ak 8 []:=b2 (H (G w3)) (E (Y 3071 I8) (E (Y 3071 I5) (E (Y 3071 Qu) (E (Y 3071 J3) (E (Y 3071 C0) (E (Y 3071 R8) (E (Y 3071 Qv) (E (Y 3071 Qw) (E (Y 3071 w7) (E (Y 3071 Qx) (E (Y 3071 P6) (E Q4 a4)))))))))))) Yp
lemma Yq:a5 gj yf St ct dk 0x249218618a28a28a2 8 [cp] Dh X=true:=by decide +kernel
lemma aZ:Z gj X 8 [cp]:=b2 (F (G w3)) (E (a1 I8) (E (a1 I5) (E (a1 Qu) (E (a1 J3) (E (a1 C0) (E (a1 R8) (E (a1 Qv) (E (a1 Qw) (E (a1 w7) (E (a1 Qx) (E (a1 P6) a4))))))))))) Yq
lemma bA:Z gj X 8 []:=b6 cp (H (G (F c4))) aY (b5 (I (I (H e6))) aZ)
lemma z7:a6 gj 8:=a7 (f5 bA)
lemma Al:a6 la 8:=a7 (O (G (G (F e6))) (a1 z7))
lemma C7:a6 oc 8:=a7 (O (H (G (F e6))) (a1 Al))
lemma Q7:a6 sk 5:=a7 (O (F (G (F e6))) (a1 x3))
lemma Q8:a6 ry 6:=a7 (O (I (G (F e6))) (a1 w7))
lemma R2:a6 sc 4:=a7 (O (G (H (F e6))) (a1 w6))
lemma lT:a5 df fh fu cf jy jx 11 [ck,cs,cp] Lh ag=true:=by decide +kernel
lemma q2J:Z df ag 11 [ck,cs,cp]:=b2 (I (G w3)) (E (Y 4063 n8) (E (Y 4063 w5) (E (Y 4063 x1) (E (Y 4063 n7) (E (Y 4063 x2) (E (Y 4063 q1) (E (Y 4063 C6) (E (Y 4063 J0) (E (Y 4063 z7) (E (Y 4063 u9) (E (Y 4063 z6) (E (Y 4063 C7) (E (Y 4063 u7) (E (Y 4063 J3) (E (Y 4063 Q6) (E (Y 4063 Q7) (E (Y 4063 I4) (E (Y 4063 w7) (E (Y 4063 Q8) (E (Y 4063 R2) (E y7 a4))))))))))))))))))))) lT
lemma Zc:a5 df fh fu cf ef 0x229248a28a3 11 [cg,ck,cs,cp] Dt aF=true:=by decide +kernel
lemma bU:Z df aF 11 [cg,ck,cs,cp]:=b2 (G (H w3)) (E (Y 3583 x1) (E (Y 3583 z7) (E (Y 3583 u9) (E (Y 3583 C7) (E (Y 3583 w7) (E (Y 3583 Q8) (E O7 a4))))))) Zc
lemma Zn:a5 df fh fu cf jy jx 11 [cg,ck,cs,co,cp] Ee ah=true:=by decide +kernel
lemma cK:Z df ah 11 [cg,ck,cs,co,cp]:=b2 (H (H w3)) (E (Y 4087 n8) (E (Y 4087 w5) (E (Y 4087 x1) (E (Y 4087 n7) (E (Y 4087 x2) (E (Y 4087 q1) (E (Y 4087 C6) (E (Y 4087 J0) (E (Y 4087 z7) (E (Y 4087 u9) (E (Y 4087 z6) (E (Y 4087 C7) (E (Y 4087 u7) (E (Y 4087 J3) (E (Y 4087 Q6) (E (Y 4087 Q7) (E (Y 4087 I4) (E (Y 4087 w7) (E (Y 4087 Q8) (E (Y 4087 R2) (E Mk a4))))))))))))))))))))) Zn
lemma Zv:a5 df fh fu cf vt vs 11 [cn,cg,ck,cs,co,cp] Em an=true:=by decide +kernel
lemma cU:Z df an 11 [cn,cg,ck,cs,co,cp]:=b2 (F (H w3)) (E (Y 3967 n8) (E (Y 3967 w5) (E (Y 3967 x1) (E (Y 3967 n7) (E (Y 3967 x2) (E (Y 3967 q1) (E (Y 3967 C6) (E (Y 3967 J0) (E (Y 3967 z7) (E (Y 3967 u9) (E (Y 3967 z6) (E (Y 3967 C7) (E (Y 3967 u7) (E (Y 3967 J3) (E (Y 3967 Q6) (E (Y 3967 Q7) (E (Y 3967 I4) (E (Y 3967 w7) (E (Y 3967 Q8) (E (Y 3967 R2) (E Ah (E P9 a4)))))))))))))))))))))) Zv
set_option maxHeartbeats 0 in
lemma Zw:a5 df fh fu cf ik aa4 11 [cn,cg,ck,ch,cs,co,cp] En X=true:=by decide +kernel
lemma cV:Z df X 11 [cn,cg,ck,ch,cs,co,cp]:=b2 (I (H w3)) (E (a1 n8) (E (a1 w5) (E (a1 x1) (E (a1 n7) (E (a1 x2) (E (a1 q1) (E (a1 C6) (E (a1 J0) (E (a1 z7) (E (a1 u9) (E (a1 z6) (E (a1 C7) (E (a1 Q7) (E (a1 I4) (E (a1 R2) a4))))))))))))))) Zw
lemma cL:Z df X 11 [cn,cg,ck,cs,co,cp]:=b6 ch (F (G (F b7))) cU (b5 (H (H (F e6))) cV)
lemma bV:Z df X 11 [cg,ck,cs,co,cp]:=b6 cn (G (I (H b7))) cK (b5 (F (H (F e6))) cL)
lemma q2K:Z df X 11 [cg,ck,cs,cp]:=b6 co (I (G (F c4))) bU (b5 (I (H (F e6))) bV)
lemma q1W:Z df X 11 [ck,cs,cp]:=b6 cg (G (F (H b7))) q2J (b5 (G (F (F e6))) q2K)
lemma q1X:Z df X 11 [ck,cs]:=b6 cp (H (G (F c4))) q1V (b5 (H (F (F e6))) q1W)
lemma q1Y:Z df X 11 [cs]:=b6 ck (G (G (F b7))) q1S (b5 (F (F (F e6))) q1X)
lemma q1Z:Z df X 11 []:=b6 cs (F (I (H b7))) q1P (b5 (I (F (F e6))) q1Y)
lemma q20:a6 df 11:=a7 (f5 q1Z)
lemma q21:V 12061614 aq 8:=O (G (I (F e6))) X0
lemma q22:a6 wu 6:=a7 (O (F (F (I e6))) (a1 I9))
lemma Am:a6 gl 5:=a7 (O (h9 (H (G g5))) (a1 u3))
lemma Q9:a6 mj 5:=a7 (O (h9 (G (H g5))) (a1 z9))
lemma An:a6 nq 6:=a7 (O (i1 (G (H g5))) (a1 z5))
lemma R1:a6 rk 6:=a7 (O (h9 (H (H g5))) (a1 z5))
lemma J4:a6 ke 6:=a7 (O (i1 (H (H g5))) (a1 z5))
lemma Yk:a5 eu kv mh cl er ac9 9 [] Db aq=true:=by decide +kernel
lemma aI:Z eu aq 9 []:=b2 (F (I Lm)) (E (Y 4094 Am) (E (Y 4094 N9) (E (Y 4094 z9) (E (Y 4094 Q9) (E (Y 4094 I3) (E (Y 4094 p9) (E (Y 4094 v2) (E (Y 4094 R0) (E (Y 4094 An) (E (Y 4094 u4) (E (Y 4094 R1) (E (Y 4094 J4) (E (Y 4094 x0) (E q21 a4)))))))))))))) Yk
lemma Ze:a5 eu kv mh cl di 0x9249249228a28e3 9 [63] Dv ah=true:=by decide +kernel
lemma bY:Z eu ah 9 [63]:=b2 (I (I Lm)) (E (Y 4087 I3) (E (Y 4087 p9) (E (Y 4087 u4) (E (Y 4087 J4) (E (Y 4087 x0) (E Na (E Nb (E Nc (E Z1 (E Z8 a4)))))))))) Ze
lemma dI:V mb ak 7:=O (h9 (F (H g5))) Om
lemma dJ:V nq ag 7:=O (i1 (F (H g5))) dI
lemma dK:V 27924103194 ag 5:=O (h9 (I (H g5))) Ai
lemma Zq:a5 eu kv mh cl zh zg 9 [63,cn] Eh ag=true:=by decide +kernel
lemma cO:Z eu ag 9 [63,cn]:=b2 (G M7) (E (Y 4063 Am) (E (Y 4063 N9) (E (Y 4063 z9) (E (Y 4063 Q9) (E (Y 4063 I3) (E (Y 4063 p9) (E (Y 4063 v2) (E (Y 4063 R0) (E (Y 4063 An) (E (Y 4063 u4) (E (Y 4063 R1) (E (Y 4063 J4) (E (Y 4063 x0) (E w8 (E Ai (E dJ (E dK a4))))))))))))))))) Zq
lemma Zx:a5 eu kv mh cl er ad0 9 [63,cn,cg] Eo ao=true:=by decide +kernel
lemma cW:Z eu ao 9 [63,cn,cg]:=b2 (H M7) (E (Y 4093 Am) (E (Y 4093 N9) (E (Y 4093 z9) (E (Y 4093 Q9) (E (Y 4093 I3) (E (Y 4093 p9) (E (Y 4093 v2) (E (Y 4093 R0) (E (Y 4093 An) (E (Y 4093 u4) (E (Y 4093 R1) (E (Y 4093 J4) (E (Y 4093 x0) (E Ok a4)))))))))))))) Zx
lemma Zy:a5 eu kv mh cl es 0x8a28a38e3 9 [63,4032,cn,cg] Ep X=true:=by decide +kernel
lemma cX:Z eu X 9 [63,4032,cn,cg]:=b2 (F M7) (E (a1 Q9) (E (a1 p9) (E (a1 v2) (E (a1 R1) (E (a1 J4) (E (a1 x0) a4)))))) Zy
lemma cP:Z eu X 9 [63,cn,cg]:=b6 4032 (F (H (H b7))) cW (b5 (h9 (i1 (I (H g5)))) cX)
lemma bZ:Z eu X 9 [63,cn]:=b6 cg (G (F (H b7))) cO (b5 (i1 (i1 (I (H g5)))) cP)
lemma aJ:Z eu X 9 [63]:=b6 cn (G (I (H b7))) bY (b5 (F (F (G c6))) bZ)
lemma aK:Z eu X 9 []:=b6 63 (F (H (I d2))) aI (b5 (G (I (G c6))) aJ)
lemma q24:a6 eu 9:=a7 (f5 aK)
lemma q25:a6 ep 9:=a7 (O (h9 (G (F g5))) (a1 q24))
lemma q26:a6 15036113792 7:=a7 (O (h9 (H (F g5))) (a1 n7))
lemma q27:a6 49085156160 8:=a7 (O (i1 (H (F g5))) (a1 C5))
lemma q28:a6 kd 8:=a7 (O (h9 (F (F g5))) (a1 Q3))
lemma q29:a6 57811406144 8:=a7 (O (i1 (F (F g5))) (a1 Qa))
lemma q2b:a6 uz 9:=a7 (O (h9 (i1 (I (F g5)))) (a1 Y9))
lemma q2c:a6 44711283305 6:=a7 (O (i1 (i1 (I (F g5)))) (a1 Mf))
lemma q2d:a6 25081939415 8:=a7 (O (h9 (G (I g5))) (a1 Al))
lemma cY:a6 vb 8:=a7 (O (i1 (G (I g5))) (a1 Q3))
lemma cZ:a6 uy 8:=a7 (O (h9 (H (I g5))) (a1 Q3))
lemma dA:a6 45812981760 6:=a7 (O (i1 (H (I g5))) (a1 Qz))
lemma dB:a6 62159818752 6:=a7 (O (h9 (F (I g5))) (a1 dA))
lemma dC:a6 rp 8:=a7 (O (i1 (F (I g5))) (a1 C7))
lemma dP:a6 47983017984 5:=a7 (O (h9 (I (I g5))) (a1 S0))
abbrev Ex:=h6 a9 gv Kz (B 4095)
abbrev eX:=G4 a9 gv lv cq eh
abbrev V6:List e8:=[⟨0,Nat.sub pt (d5 Ex),Ex⟩]
abbrev q6:=V6.flatMap (fun s=>p6 a9 cq eh 13 (true,s))
abbrev q5:=Xh a9 gv lv cq eh 13
set_option maxHeartbeats 0 in
lemma Xk:(q6.take 1).all (q5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xl:((q6.drop 1).take 6).all (q5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xm:((q6.drop 7).take 3).all (q5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xn:((q6.drop 10).take 6).all (q5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xo:((q6.drop 16).take 5).all (q5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xp:((q6.drop 21).take 3).all (q5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xq:((q6.drop 24).take 6).all (q5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xr:((q6.drop 30).take 12).all (q5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xs:(q6.drop 42).all (q5)=true:=by decide +kernel
lemma aB:q6.all (q5)=true:=q3C Xk (A4 Xl (A4 Xm (A4 Xn (A4 Xo (A4 Xp (A4 Xq (A4 Xr Xs)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lL:V6.all (eX 14)=true:=Uc a9 gv lv cq eh 11 V6 (by decide +kernel) aB
lemma q2a:Z a9 (B 4095) 14 (B 4095):=K0 (i1 (I M7)) (E (Y 4095 q14) (E (Y 4095 q1G) (E (Y 4095 q20) (E (Y 4095 x1) (E (Y 4095 q26) (E (Y 4095 x2) (E (Y 4095 Lo) (E (Y 4095 G7) (E (Y 4095 z7) (E (Y 4095 Al) (E (Y 4095 q27) (E (Y 4095 q28) (E (Y 4095 q29) (E (Y 4095 u5) (E (Y 4095 Oc) (E (Y 4095 Z4) (E (Y 4095 q2b) (E (Y 4095 q2c) (E (Y 4095 Y9) (E (Y 4095 Pl) (E (Y 4095 C6) (E (Y 4095 x0) (E (Y 4095 q25) (E (Y 4095 q22) (E (Y 4095 I7) (E (Y 4095 q2d) (E (Y 4095 Ag) (E (Y 4095 u9) (E (Y 4095 cY) (E (Y 4095 cZ) (E (Y 4095 dB) (E (Y 4095 dC) (E (Y 4095 dP) (E (Y 4095 N3) a4)))))))))))))))))))))))))))))))))) lL
abbrev Wp:List ℕ:=[2045,3581,4029,3069,3837,3965,4093,2046,3582,4030,3070,3838,3966,4094,2039,3575,4023,3063,3831,3959,4087,2031,3567,4015,3055,3823,3951,4079,2015,3551,3999,3039,3807,3935,4063,2043,3579,4027,3067,3835,3963,4091,2047,3583,4031,3071,3839,3967,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wt:a2 a9 e7 lv cq 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vu:(p5 cq 0 0 14 [] a9 (h6 a9 e7 [] X)).all (fun s=>Wp.any (fun m=>s.ws.map U.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vw:a6 a9 14:=Vv Wt e1 Vu (E q3g (E nE (E oY (E pF (E pG (E pH (E pI (E rA (E rB (E rC (E rD (E rE (E rF (E rG (E rH (E rT (E rU (E rV (E sX (E sY (E sZ (E tA (E tB (E tC (E tD (E tE (E tF (E vU (E vY (E wB (E wM (E wN (E wO (E wP (E wQ (E xR (E xS (E xT (E xU (E xV (E xW (E xX (E yE (E zW (E zY (E zZ (E qa (E qf (E q2a a4)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev M4:List (Nat×Nat):=[(1,0),(1,2),(9,10),(21,22),(19,18),(18,20),(11,29),(9,27),(10,28),(6,25),(8,24),(7,26),(11,17),(10,15),(9,16),(8,13),(7,12),(6,14),(5,35),(4,33),(3,34),(2,31),(1,30),(0,32)]
abbrev v5:Nat:=4996053884
lemma Ca:v5≠0/\v5≠a9:=by decide +kernel
lemma Vj:v0 (Cq.map (fun p=>(v5:ℕ).testBit (6*p.1.val+p.2.val)))=v5:=by decide +kernel
lemma We:g4 M4 a9=a9:=by decide +kernel
lemma Vt:g4 M4 v5=e7&&&a9:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vs:(C8 a9).image (g4 M4)=C8 a9:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,V1 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(4996053884:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,f4 a9 (C8 a9) (e2 t8 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Wu i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:e2 t8 i=0
      . exact Or.inl hx0
      . by_cases hx1:e2 t8 i=a9
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Wa Ct (Nat.le_of_not_lt h))
 have hfin:e2 (G3 C.gates t8) C.output=v5:=by
  rw [← Vj,e2,Wg,List.map_map]
  congr 1;unfold t8;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=F5 (nu2:=1) (Wh v5 C.gates hF Ca.1 Ca.2 12 t8 (C8 a9) Ct Xj hinv C.output hfin) hs (by rw [Ti];exact hN)
 have moved:=Bh M4 a9 v5 14 1 (C8 a9) hb
 rw [We,Vt,Vs] at moved
 exact Vw moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Yg (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (4996053884:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124764__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def V2:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[2,6]⟩,⟨.or,[3,11]⟩,⟨.or,[10,12]⟩,⟨.or,[9,12]⟩,⟨.and,[0,14]⟩,⟨.or,[13,16]⟩,⟨.or,[15,17]⟩,⟨.and,[15,17]⟩,⟨.or,[4,18]⟩,⟨.or,[8,19]⟩,⟨.or,[8,18]⟩,⟨.or,[5,21]⟩,⟨.and,[20,23]⟩,⟨.not,[24]⟩,⟨.and,[22,25]⟩],26⟩
theorem Yf:PEqualNP.MetaComplexity.FanInTwo V2:=by
 intro g hg
 simp only [V2,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124764__k15_aux
open PEqualNP.Outside.V_meta_124764__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124764__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4996053884 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4996053884 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨V2, Yf, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Yg C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
