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
namespace PEqualNP.Outside.V_meta_124837__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def f4:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>f4 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,f4 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,f4 k (nu - 1) (insert z av))
def g8:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>g8 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,g8 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,g8 u (un - 1) (insert z av0) av)
def Be (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def j8 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Be bop uop isU A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def e9:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (j8 bop uop false s z s'/\e9 nu zs s') \/
   (0 < nu/\j8 bop uop true s z s'/\e9 (nu - 1) zs s')
variable {bop uop goal}
theorem u3 {k nu1 nu2:ℕ} {av:Finset α} (h:f4 bop uop goal k nu1 av) (hle:nu1 ≤ nu2) :
  f4 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hle)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail hle⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem H4 {k n nu1 nu2:ℕ} {av:Finset α} (h:f4 bop uop goal k nu1 av)
  (hle:k ≤ n) (hnu:nu1 ≤ nu2):f4 bop uop goal n nu2 av:=by
 have h1:f4 bop uop goal k nu2 av:=u3 h hnu
 induction hle with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem w8 {k nu:ℕ} {av1 av2:Finset α} (h:f4 bop uop goal k nu av1) (hsub:av1 ⊆ av2) :
  f4 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem M4 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:g8 bop uop u un av0 av1) (hsub:av2 ⊆ av1):g8 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,ha,z,hz,ih tail⟩)
theorem Ad {u un m mn:ℕ} {av0 av:Finset α}
  (hr:g8 bop uop u un av0 av) (hb:f4 bop uop goal m mn av) :
  f4 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using u3 (w8 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
  . have hsub:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,hsub ▸ ih tail⟩)
theorem Y9 {u un:ℕ} {av0 av:Finset α} (h:g8 bop uop u un av0 av) :
 g8 bop uop (u+1) un av0 av:=Or.inl h
theorem Z2 {u un:ℕ} {av0 av:Finset α} (h:g8 bop uop u un av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  g8 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,x,hx,w,hw,ih tail⟩)
theorem Z3 {u un:ℕ} {av0 av:Finset α} (h:g8 bop uop u un av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  g8 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . have heq:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [heq] using ih tail⟩)
theorem Y7 {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:g8 bop uop u un av0 s) (hs:j8 bop uop isU s z s') :
  g8 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases hok with ⟨a,b,hab,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using M4 (Z2 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 | true =>
  rcases hok with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using M4 (Z3 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem Y8 {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:e9 bop uop goal nu1 zs s) (hle:nu1 ≤ nu2) :
  e9 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
  . exact ⟨s',Or.inl ⟨hst,ih htl hle⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,hst,ih htl (by omega)⟩⟩
theorem Ab {k nu:ℕ} {av:Finset α} (h:f4 bop uop goal k nu av) :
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
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,Y8 htr (by omega)⟩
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
theorem Y2 {nu:ℕ} {zs:List α} {s:Finset α} (h:e9 bop uop goal nu zs s) :
  f4 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hseq,rfl⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hseq,rfl⟩,htl⟩⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,w8 hb hsub⟩)
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,rfl,hz⟩
    exact Or.inr (Or.inr ⟨hpos,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,w8 hb hsub⟩)
theorem k3 {nu:ℕ} {zs:List α} {s:Finset α} (h:e9 bop uop goal nu zs s) :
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
theorem Ow (D:α->Prop) (hd:D goal)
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
theorem Ox (D:α->Prop) (hd:D goal)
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
theorem M7 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:e9 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,hout,rfl,rfl⟩,htl⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,hout,rfl,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
    have ht:=k3 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
    have ht:=k3 htl;rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le ({a}:Finset α) rest
    simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def B8 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,Be bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def g9:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (B8 bop uop false ls s z s'/\g9 nu z zs s') \/
   (0 < nu/\B8 bop uop true ls s z s'/\g9 (nu - 1) z zs s')
variable {bop uop goal}
theorem i2 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:g9 bop uop goal nu ls zs s) :
  e9 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
  . exact ⟨s',Or.inr ⟨hpos,⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
theorem Pe {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:g9 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  g9 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,hpc,hout,hs,rfl⟩,htl⟩ | ⟨_,⟨A,rest,hok,_,hout,hs,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=k3 (i2 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest
    have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];rw [hs] at hc;simp only [List.length_cons] at hc;omega
    exact ⟨insert z rest,Or.inl ⟨⟨{a,b},rest,⟨a,b,hab,rfl,hz⟩,hpc,hout,hs,rfl⟩,ih htl hcard'⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=k3 (i2 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,rfl,_⟩
    have hu:=Finset.card_union_le ({a}:Finset ℕ) rest
    rw [hs] at hc;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
lemma Qc {isU1 isU2:Bool} {s0 s1 e3:Finset ℕ} {z1 z2:ℕ}
  (h1:j8 bop uop isU1 s0 z1 s1) (h2:j8 bop uop isU2 s1 z2 e3)
  (hnot:¬ B8 bop uop isU2 z1 s1 z2 e3) :
  (∃ s' ⊆ s0,j8 bop uop isU1 s' z1 e3) \/
  (z2 < z1/\∃ sm,j8 bop uop isU2 s0 z2 sm/\j8 bop uop isU1 sm z1 e3):=by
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
def x4:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\x4 xs ys)
 | _,_=>False
lemma Pd (pfx:List ℕ) {xs ys:List ℕ} (h:x4 xs ys) :
  x4 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Ql:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ x4 ys xs:=by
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
def k9 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (j8 bop uop false s0 z sm/\k9 bop uop un zs sm s) \/
   (0 < un/\j8 bop uop true s0 z sm/\k9 bop uop (un - 1) zs sm s)
lemma Pp {u1 u2:ℕ} {p q:List ℕ} {s0 s1 e3:Finset ℕ}
  (h1:k9 bop uop u1 p s0 s1) (h2:k9 bop uop u2 q s1 e3) :
  k9 bop uop (u1+u2) (p++q) s0 e3:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Qd {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 e3:Finset ℕ} {z:ℕ}
  (h1:k9 bop uop un p s0 s1) (h2:j8 bop uop isU s1 z e3) :
  k9 bop uop (un+isU.toNat) (p++[z]) s0 e3:=by
 apply Pp h1
 cases isU with
 | false=>exact ⟨e3,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨e3,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Op {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:k9 bop uop u1 p s0 s1) (h2:e9 bop uop goal u2 q s1) :
  e9 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Oy {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:k9 bop uop un p s0 s) :
  g8 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 e3:Finset ℕ),
   g8 bop uop u un0 av0 s1->k9 bop uop un1 p s1 e3 ->
   g8 bop uop (u+p.length) (un0+un1) av0 e3:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 e3 hr htr
   rcases htr with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 e3 hr htr
   rcases htr with ⟨sm,⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
   . have hr':=Y7 hr hst
     have res:=ih (u+1) un0 un1 sm e3 (by simpa using hr') htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Y7 hr hst
     have res:=ih (u+1) (un0+1) (un1 - 1) sm e3 (by simpa using hr') htl
     have heq:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [heq] at res
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s hsub h
lemma Os:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  k9 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\k9 bop uop u_prev L s_cur s_prev/\j8 bop uop isU1 s_prev z1 s:=by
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
lemma Pn {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e9 bop uop goal nu_tot zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,e9 bop uop goal nu_tot ys s')->¬ x4 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx ≤ nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   k9 bop uop un_pfx pfx s0 s ->
   e9 bop uop goal nu_sfx sfx s ->
   g9 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum heq_full hlen hreach htr
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl ≤ nu_sfx ->
    j8 bop uop isU2 s z2 s_next ->
    e9 bop uop goal nu_tl sfx s_next ->
    B8 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    g9 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 hst2 htr_tl
   have hpor2:B8 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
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
      Os prev_rev.reverse un_pfx z1 s0 s (hp ▸ hreach)
     rcases Qc hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:g8 bop uop prev_rev.reverse.length u_prev av0 s' :=
        M4 (Oy hs0 hr_prev) hs'sub
       have htr_short:e9 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨hst_short,by simpa using htr_tl⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_short,by simpa using htr_tl⟩⟩
       have hb_tl:f4 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using Y2 htr_short
       have hb_all:f4 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        u3 (Ad hr_av hb_tl) (by omega)
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=Ab hb_all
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
        Y8 (Op hr_prev htr_tail) (by omega)
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:x4 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Pd prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':k9 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Qd hreach hst2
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
theorem Qg {k nu:ℕ} {av0:Finset ℕ} (h:f4 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length ≤ k/\∃ s ⊆ av0,g9 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=Ab h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e9 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t ≤ k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e9 bop uop goal nu zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e9 bop uop goal nu zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Ql t (fun xs=>∃ s ⊆ av0,e9 bop uop goal nu xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Pn hs hmin_len hlex_min zs [] 0 nu s (by omega) rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end Por
section Lists
theorem Rn {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem Rv {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem M0 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Rn L f c h1 h2
theorem i1 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Rv L f s c h1 h2
theorem a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Rp {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem G6 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Aw {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma f1 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma e8 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma n3 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem e1 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma H8 (x l:ℕ):b7 x l=(x/64^l) % 64:=by
 unfold b7
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma k5 (x:ℕ):b7 x 0=x % 64:=by rw [H8];simp
lemma k4 (x l:ℕ):b7 x (l+1)=b7 (x/64) l:=by
 rw [H8,H8,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma r6 (x y l:ℕ):b7 (x&&&y) l=b7 x l&&&b7 y l:=by
 unfold b7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma C0 (x y l:ℕ):b7 (x|||y) l=b7 x l|||b7 y l:=by
 unfold b7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Y6:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b7 x l+b7 y l < 64) ->
  x+y < 64^L/\∀ l < L,b7 (x+y) l=b7 x l+b7 y l:=by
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
  have h0:x % 64+y % 64 < 64:=by simpa [k5] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,b7 (x/64) l+b7 (y/64) l < 64:=fun l hl=>by
   simpa [k4] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [k5,k5,k5,hmod]
    | succ l=>rw [k4,k4,k4,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma h8:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b7 y l ≤ b7 x l) ->
  x - y < 64^L/\∀ l < L,b7 (x - y) l=b7 x l - b7 y l:=by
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
  have h0:y % 64 ≤ x % 64:=by simpa [k5] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,b7 (y/64) l ≤ b7 (x/64) l:=fun l hl=>by
   simpa [k4] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64 ≤ x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b7 b l ≤ b7 a l)->b ≤ a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64 ≤ a % 64:=by simpa [k5] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [k4] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [k5,k5,k5,hmod]
  | succ l=>rw [k4,k4,k4,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def f6:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f6 L
def f9 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*f9 K rest
lemma r4:∀ (L x:ℕ),x < 64^L ->
  (x&&&f6 L=f6 L<->∀ l < L,32 ≤ b7 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [f6]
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
  unfold f6
  have hm:(32+64*f6 L) % 64=32:=by omega
  have hd:(32+64*f6 L)/64=f6 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32 ≤ v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [k5];exact h0
    | succ l=>rw [k4];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [k5] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [k4] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma G7 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K ≤ 30) (hLb:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 19+K) :
  f9 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b7 (f9 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [f9],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold f9
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [k5];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [k4]
     have hdiv:((32+K - p.2)+64*f9 K rest)/64=f9 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma B2 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma O5 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u|||v) ≤ 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma O0 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u&&&v) ≤ 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Qq {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Pw {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Qf {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Qr {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u|||x)|||(v&&&y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Qs {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u&&&x)|||(v|||y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma u4 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def c8 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d7 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f2 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Au (M a b:ℕ):c8 M a b=c8 M b a:=by
 simp [c8,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma k6 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma l5 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma B9 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma r7 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Z4 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:f2 M' av (a&&&M')) (hb:f2 M' av (b&&&M'))
  (hz:z ∈ c8 M a b) :
  f2 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ c8 M' a' b'):=by
 simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [k6] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,k6];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [l5] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,r7 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,r7 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Z5 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:f2 M' av (a&&&M')) (hz:z ∈ d7 M a) :
  f2 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d7 M' a'):=by
 simp only [d7,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [B9 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def d4 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma m5 (M' w:ℕ):d4 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold d4;simp
theorem Y1 {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   e9 (c8 M) (d7 M) target nu zs s ->
   (∀ w ∈ s,f2 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>d4 M' w=true)).card ≤ zs.length /\
    f4 (c8 M') (d7 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av htr hinv
  change s={target} at htr;subst htr
  have hnf:d4 M' target=false:=by
   cases h:d4 M' target
   . rfl
   . rcases (m5 M' target).mp h with h0 | h1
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
    have hinv_rest:∀ w ∈ rest,f2 M' av (w&&&M'):=fun w hw =>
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
     rw [m5] at hfa hfb ⊢
     simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [k6]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [l5]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:d4 M' a=true\/d4 M' b=true\/d4 M' z=true
    . have hz_in:f2 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (m5 M' a).mp hfa with h0 | h1
         . simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [k6,h0];left;simp
           . rw [l5,h0,Nat.zero_or];exact hb_inv
         . simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [k6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [l5,h1,Nat.or_comm,r7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (m5 M' b).mp hfb with h0 | h1
         . simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [k6,h0];left;simp
           . rw [l5,h0,Nat.or_zero];exact ha_inv
         . simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [k6,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [l5,h1,r7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (m5 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,f2 M' av (w&&&M'):=fun w hw =>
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
      rcases Z4 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,f2 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,f2 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have hinv_rest:∀ w ∈ rest,f2 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:d4 M' z=d4 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,m5,m5,B9 hsub]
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
    . have hz_in:f2 M' av (z&&&M'):=by
       rcases (m5 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,f2 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,u3 hb' (by omega)⟩
    . rcases Z5 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,f2 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,u3 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z rest,f2 M' (insert (z&&&M') av) (w&&&M'):=by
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
def r3:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*r3 l
theorem N5 (l:List Bool) (i:ℕ):(r3 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [r3]
 | cons b l ih =>
  cases i with
  | zero=>simp only [r3,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [r3];cases b
   . simp
   . simp;omega
def m0 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=r3 (pairs.map fun pq=>w.testBit pq.1)
def l8 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=r3 (pairs.map fun pq=>w.testBit pq.2)
lemma Ag {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma k8 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (m0 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [m0,N5,Ag]
lemma k7 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (l8 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [l8,N5,Ag]
lemma Sd (pairs:List (ℕ×ℕ)) (a b:ℕ):m0 pairs (a&&&b)=m0 pairs a&&&m0 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,k8,k8,k8]
 split_ifs <;> simp
lemma So (pairs:List (ℕ×ℕ)) (a b:ℕ):m0 pairs (a|||b)=m0 pairs a|||m0 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,k8,k8,k8]
 split_ifs <;> simp
lemma Sb (pairs:List (ℕ×ℕ)) (a b:ℕ):l8 pairs (a&&&b)=l8 pairs a&&&l8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,k7,k7,k7]
 split_ifs <;> simp
lemma Sk (pairs:List (ℕ×ℕ)) (a b:ℕ):l8 pairs (a|||b)=l8 pairs a|||l8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,k7,k7,k7]
 split_ifs <;> simp
lemma Se {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  m0 pairs (M^^^a)=(2^pairs.length - 1)^^^m0 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,k8,k8]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Sc {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  l8 pairs (M^^^a)=(2^pairs.length - 1)^^^l8 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,k7,k7]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def C1 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def O1 (pq:ℕ×ℕ):Bool :=
 Nat.beq (pq.1/6) (pq.2/6)||Nat.beq (pq.1 % 6) (pq.2 % 6)
def n1 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>O1 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!O1 (p,q)).map fun q=>(p,q))
lemma N0 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ n1 M target cells<->pq ∈ C1 M target cells:=by
 simp only [n1,C1,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter]
 constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:O1 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma N4 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ n1 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 rw [N0] at hpq
 simp only [C1,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end Encoding
def c5:ℕ:=9223372036854775807
def u6:ℕ:=1267650600228229401496703205375
def Oh {α:Type} (b:Bool) (f:Bool->α):α :=
 Bool.rec (motive:=fun _=>α) (f false) (f true) b
lemma x9 {α:Type} (b:Bool) (f:Bool->α):Oh b f=f b:=by
 cases b <;> rfl
structure J where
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
def h7 (w:J):Prop :=
 w.lo0=w.lo&&&c5/\w.hi0=w.hi&&&c5/\w.s00=w.s0&&&c5
lemma o2 (x y:ℕ):(x&&&c5)&&&(y&&&c5)=(x&&&y)&&&c5:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases x.testBit r <;> cases y.testBit r <;> cases c5.testBit r <;> rfl
lemma n0 (x y:ℕ):(x&&&c5)|||(y&&&c5)=(x|||y)&&&c5:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases x.testBit r <;> cases y.testBit r <;> cases c5.testBit r <;> rfl
lemma q5 (x y:ℕ):(x&&&c5)^^^(y&&&c5)=(x^^^y)&&&c5:=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor]
 cases x.testBit r <;> cases y.testBit r <;> cases c5.testBit r <;> rfl
structure e7 where
 ls:ℕ
 pz:ℕ
 ws:List J
 deriving DecidableEq
section FastEval
def c3 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def u0 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem i4 (n:ℕ) (f:ℕ->Bool):c3 n f=f n:=by cases n <;> rfl
theorem t4 {α:Type} (n:ℕ) (f:ℕ->α):u0 n f=f n:=by cases n <;> rfl
def f0 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem h6 (x y:Bool):f0 x y=(x||y):=by cases x <;> rfl
def i0 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def v0 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Sf (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i0 ls a b s=true:=by
 unfold i0;simp only [e1]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Rt (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):v0 ls a s=true:=by
 unfold v0;simp only [e1]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def d2 (d:Bool) (w:J):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b2 (d:Bool) (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (d2 d w) ih) ws
theorem u8 (d:Bool):b2 d []=0:=rfl
theorem l6 (d:Bool) (w:J) (ws:List J):b2 d (w::ws)=(d2 d w)|||b2 d ws:=rfl
theorem H3 (d:Bool) (l1 l2:List J):b2 d (l1++l2)=b2 d l1|||b2 d l2:=by
 induction l1 with
 | nil=>simp [u8]
 | cons x xs ih=>simp [l6,ih,Nat.or_assoc]
theorem p8 (d:Bool) (ws:List J) (r:ℕ) :
  (b2 d ws).testBit r=ws.any (fun w=>(d2 d w).testBit r):=by
 induction ws with
 | nil=>simp [u8]
 | cons w ws ih=>simp [l6,ih]
def w9 (m60:ℕ) (ws:List J):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun r0 sA=>Nat.beq (Nat.lor r0 sA) m60)
  (fun w tl ih =>
   u0 (Nat.land w.hi w.s1) (fun wA =>
   u0 (b2 true tl) (fun suf =>
   fun r0 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (c3 (Nat.lor r0 w.s0) (fun r1 =>
      c3 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (f0
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
        (Nat.beq r1 r0))))
     true (Nat.beq (Nat.lor r0 sA) m60))))
  ws
def q2 (m60:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool) (w9 m60 ws 0 0) true (Nat.beq (b2 false ws) m60)
def P3 (z:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Sp (z:ℕ) (ws:List J):P3 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (P3 z xs) true (Nat.beq z x.tt)=_
  rw [e1,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def g6 (cell z:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (P3 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem Ah {cell z:ℕ} {ws:List J} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map J.tt) :
  g6 cell z ws=true:=by
 unfold g6;simp only [e1,Sp]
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
def o4 (xs acc:List J) (k:List J->Bool):Bool :=
 List.rec (motive:=fun _=>List J->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem x5 (xs:List J):∀ acc k,o4 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change o4 xs (x::acc) k=_;rw [ih];simp
def m8 (target:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem Ap (target:ℕ) (ws:List J):m8 target ws=(ws.map J.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [m8];rfl
  | cons _ _=>simp [m8]
def n2 (nb:Bool) (target ngoal:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (f0 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (f0 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def q4 (nb:Bool) (cell target ngoal:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (f0 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c3 (Nat.land a.tt b.tt) fun ab =>
     c3 (Nat.lor a.tt b.tt) fun aob =>
      f0 (Nat.beq a.tt target)
      (f0 (Nat.beq b.tt target)
      (f0 (Nat.beq ab target)
      (f0 (Nat.beq aob target)
       (Bool.rec (motive:=fun _=>Bool) false
        (f0 (Nat.beq ab ngoal)
        (f0 (Nat.beq aob ngoal)
         (c3 (Nat.xor cell a.tt) fun na =>
         c3 (Nat.xor cell b.tt) fun nbw =>
          f0 (Nat.beq (Nat.land na b.tt) target)
          (f0 (Nat.beq (Nat.lor na b.tt) target)
          (f0 (Nat.beq (Nat.land a.tt nbw) target)
             (Nat.beq (Nat.lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (c3 (Nat.land a.tt b.tt) fun ab =>
      c3 (Nat.lor a.tt b.tt) fun aob =>
       f0 (Nat.beq a.tt target)
       (f0 (Nat.beq b.tt target)
       (f0 (Nat.beq c.tt target)
       (f0 (Nat.beq (Nat.land ab c.tt) target)
       (f0 (Nat.beq (Nat.lor aob c.tt) target)
       (f0 (Nat.beq (Nat.lor ab c.tt) target)
       (f0 (Nat.beq (Nat.land aob c.tt) target)
       (f0 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (f0 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (f0 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def q7 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem Sn (ws:List J):q7 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change q7 _+1=_+1;rw [ih]
def x3 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List J->Bool) (ls z:ℕ) (c:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (q2 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (b2 false c) m60))
  chkT
def x8 (d:Bool):List J->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=x8 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,e3::_=>Nat.lor (d2 d w2) e3::rest
  | _,[]=>[0]
def d1 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def O9 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
def e0 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s00 ih) ws
theorem m6 (ws:List J):d1 ws=b2 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (d1 ws)=Nat.lor w.s0 (b2 false ws);rw [ih]
theorem Rs (ws:List J):O9 ws=b2 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (O9 ws)=Nat.lor w.s1 (b2 true ws);rw [ih]
theorem N9 {ws:List J} (h:∀ w ∈ ws,h7 w) :
  e0 ws=d1 ws&&&c5:=by
 induction ws with
 | nil=>simp [e0,d1]
 | cons w ws ih =>
  have hw:=h w (by simp)
  have htl:=ih (fun x hx=>h x (by simp [hx]))
  change (w.s00|||e0 ws)=(w.s0|||d1 ws)&&&c5
  rw [hw.2.2,htl,n0]
def N6 (m60 m63:ℕ) (next:ℕ->ℕ->List J->Bool)
  (a b:J) (pmCut0:ℕ) (pre mid post:List J) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
 c3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
  Bool.rec (motive:=fun _=>Bool) false
   (c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
    c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
    c3 (Nat.xor zlo zhi) fun zs1 =>
    c3 (Nat.land zlo zs1) fun zs0 =>
     Bool.rec (motive:=fun _=>Bool) false
      (o4 mid post fun m=>o4 pre m fun r =>
       next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩::r))
      (Nat.beq (Nat.lor (Nat.lor (Nat.lor (d1 pre) (d1 mid)) (d1 post)) zs0) m60))
   (Nat.beq (Nat.lor (Nat.lor pmCut0 (e0 post)) zs00) m63)
def N7 (cell m60 m63 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut0:ℕ) (pre mid post:List J) (isOr:Bool) (tt:ℕ):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 c3 (Nat.lor x y) fun zc =>
 c3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (N6 m60 m63 next a b pmCut0 pre mid post isOr tt x y zc pz0)
    (g6 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def o9 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut0:ℕ) (pre mid post:List J) (isOr:Bool):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (N7 cell m60 m63 guard pz next ws a b pmCut0 pre mid post isOr tt)
   (i0 ls a.tt b.tt tt)
def t0 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut0 =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut0 b.s00)) true
     (o9 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post true))
    true
    (o9 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post false))
  rem mid pmCut0
def u5 (cell m60 m63 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s00)) true
    (t0 cell m60 m63 guard ls pz next ws a pre rest [] preCut0))
  rem pre preCut0
def Z8 (m60:ℕ) (next:ℕ->ℕ->List J->Bool)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 c3 (Nat.xor zlo zhi) fun zs1 =>
 c3 (Nat.land zlo zs1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
    c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
    c3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
     o4 mid post fun m=>o4 pre m fun r =>
      next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩::r))
   (Nat.beq (Nat.lor (Nat.lor pmCut (d1 post)) zs0) m60)
def Z9 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt:ℕ):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 c3 (Nat.lor x y) fun zc =>
 c3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Z8 m60 next a b pmCut pre mid post isOr tt x y zc pz0)
    (g6 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def w7 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Z9 cell m60 guard pz next ws a b pmCut pre mid post isOr tt)
   (i0 ls a.tt b.tt tt)
def G8 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (w7 cell m60 guard ls pz next ws a b pmCut pre mid post true))
    true
    (w7 cell m60 guard ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def G9 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (G8 cell m60 guard ls pz next ws a pre rest [] preCut))
  rem pre preCut
def Ba (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 c3 (Nat.xor zlo zhi) fun zs1 =>
 c3 (Nat.lor (Nat.lor pmCut (O9 post)) zs1) fun baseZ =>
  let mk:=fun (k:J->List J->Bool) =>
   c3 (Nat.land zlo zs1) fun zs0 =>
   c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
   c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
   c3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    o4 mid post fun m=>o4 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩ r
  f0
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>x3 m60 false (Nat.beq sz maxNext) next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble (Nat.sub sz 1) maxNext))
  (f0
   (Bool.rec (motive:=fun _=>Bool) false
    (c3 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>x3 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ a.s1) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble sz maxNext))
  (f0
   (Bool.rec (motive:=fun _=>Bool) false
    (c3 (Nat.sub pz0 b.c) fun pzb =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>x3 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pzb (nw::b::r))
       (Nat.beq (Nat.lor baseZ b.s1) m60))
      (Nat.beq (Nat.land pzb guard) guard))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (c3 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>x3 m60 (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next tt pzab (nw::a::b::r))
      (Nat.beq (Nat.land pzab guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))))
def Bb (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt:ℕ):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 c3 (Nat.lor x y) fun zc =>
 c3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Ba m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (g6 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def x6 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bb cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (i0 ls a.tt b.tt tt)
def I2 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (x6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (x6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def O4 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
    (I2 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def Ar (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 c3 (Nat.xor zlo zhi) fun zs1 =>
 c3 (Nat.land zlo zs1) fun zs0 =>
 c3 (Nat.lor (Nat.lor pmCut (d1 post)) zs0) fun baseZ =>
  let mk:=fun (k:J->List J->Bool) =>
   c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo0 b.lo0) (Nat.lor a.lo0 b.lo0) isOr) fun zlo0 =>
   c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi0 b.hi0) (Nat.lor a.hi0 b.hi0) isOr) fun zhi0 =>
   c3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    o4 mid post fun m=>o4 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩ r
  f0
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble (Nat.sub sz 1) maxNext))
  (f0
   (Bool.rec (motive:=fun _=>Bool) false
    (c3 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>next tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ a.s0) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble sz maxNext))
  (f0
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
def As (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt:ℕ):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 c3 (Nat.lor x y) fun zc =>
 c3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Ar m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (g6 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def x1 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool):Bool :=
 c3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (As cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (i0 ls a.tt b.tt tt)
def H6 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (x1 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (x1 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def N8 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (H6 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def g4 (pre mid post:List J):List J:=pre.reverse++(mid.reverse++post)
def m9 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J):List e7 :=
 if chkT then (if Nat.beq (b2 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if q2 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem Re (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (c:List J) :
  x3 m60 chkT chkS next ls pz c=(m9 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold x3 m9;simp only [e1]
 cases chkT <;> cases chkS <;> cases Nat.beq (b2 false c) m60 <;> cases q2 m60 c <;> simp
def g2 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb pmCut:ℕ) (r post:List J) (isOr:Bool):List e7 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !i0 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !g6 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let zlo0:=if isOr then Nat.lor a.lo0 b.lo0 else Nat.land a.lo0 b.lo0
 let zhi0:=if isOr then Nat.lor a.hi0 b.hi0 else Nat.land a.hi0 b.hi0
 let zs00:=Nat.land zlo0 (Nat.xor zlo0 zhi0)
 let nw:J:=⟨tt,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (b2 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then m9 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then m9 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then m9 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then m9 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def h5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J) (a:J) (sa:ℕ) (pre:List J) :
  List J->List J->ℕ->List e7
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=d2 d b
  let r:=g4 pre mid post
  g2 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  g2 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  h5 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def g5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List e7
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=d2 d a
  h5 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  g5 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma H5 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem At (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) :
  x6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (g2 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g4 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold x6 Bb Ba g2 g4
 simp only [i4,e1,x5,h6,Re,Rs,Bool.true_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases i0 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g6 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          H5,hd,Bool.and_assoc]
 . cases i0 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g6 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          H5,hd,Bool.and_assoc]
theorem Qx (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) :
  ∀ rem mid pmCut,
   I2 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (h5 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (I2 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (x6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
   true
   (x6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  rw [e1,e1,ih,At,At]
  simp only [h5,d2,e1,List.any_append]
  cases (g2 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (g2 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Am (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) :
  ∀ rem pre preCut,
   O4 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (g5 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (O4 cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s1)) true
   (I2 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  rw [e1,ih,Qx]
  simp only [g5,d2,e1,List.any_append]
  cases (h5 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Al (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) :
  x1 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (g2 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (g4 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold x1 As Ar g2 g4
 simp only [i4,e1,x5,h6,m9,m6,Bool.false_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases i0 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g6 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          H5,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
 . cases i0 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g6 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          H5,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem Qp (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) :
  ∀ rem mid pmCut,
   H6 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (h5 cell m60 guard false maxNext sz ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (H6 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (x1 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
   true
   (x1 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  rw [e1,e1,ih,Al,Al]
  simp only [h5,d2,e1,List.any_append]
  cases (g2 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (g4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (g2 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (g4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Af (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) :
  ∀ rem pre preCut,
   N8 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (g5 cell m60 guard false maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (N8 cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (H6 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  rw [e1,ih,Qp]
  simp only [g5,d2,e1,List.any_append]
  cases (h5 cell m60 guard false maxNext sz ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Ae (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pmCut0:ℕ) (pre mid post:List J) (isOr:Bool) :
  o9 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post isOr=true ->
   (g2 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0
    (Nat.lor (d1 pre) (d1 mid)) (g4 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws)=true:=by
 unfold o9 N7 N6 g2 g4
 simp only [i4,e1,x5,m6,m9,Bool.false_and]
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
theorem Qe (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) :
  ∀ rem mid pmCut0,
   t0 cell m60 m63 guard ls pz next ws a pre rem mid pmCut0=true ->
    (h5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid
     (Nat.lor (d1 pre) (d1 mid))).any (fun s=>next s.ls s.pz s.ws)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ h;simp [t0] at h
 | cons b post ih =>
  intro mid pmCut0 h
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (t0 cell m60 m63 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut0 b.s00)) true
    (o9 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post true))
   true
   (o9 cell m60 m63 guard ls pz next ws a b pmCut0 pre mid post false)=true at h
  rw [e1,e1] at h
  simp only [h5,d2,e1,List.any_append,Bool.or_eq_true]
  split_ifs at h with hf ht
  . left;left;exact Ae cell m60 m63 guard maxNext ls pz next ws a b pmCut0 pre mid post false hf
  . left;right;exact Ae cell m60 m63 guard maxNext ls pz next ws a b pmCut0 pre mid post true ht
  . right
    have hcut:Nat.lor (Nat.lor (d1 pre) (d1 mid)) b.s0=Nat.lor (d1 pre) (d1 (b::mid)):=by
     change ((d1 pre|||d1 mid)|||b.s0)=(d1 pre|||(b.s0|||d1 mid))
     rw [Nat.or_assoc,Nat.or_comm (d1 mid) b.s0]
    rw [hcut]
    exact ih (b::mid) (Nat.lor pmCut0 b.s00) h
theorem Aa (cell m60 m63 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) :
  ∀ rem pre preCut0,
   u5 cell m60 m63 guard ls pz next ws rem pre preCut0=true ->
    (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre (d1 pre)).any
     (fun s=>next s.ls s.pz s.ws)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ h;simp [u5] at h
 | cons a rest ih =>
  intro pre preCut0 h
  change Bool.rec (motive:=fun _=>Bool)
   (u5 cell m60 m63 guard ls pz next ws rest (a::pre) (Nat.lor preCut0 a.s00)) true
   (t0 cell m60 m63 guard ls pz next ws a pre rest [] preCut0)=true at h
  rw [e1] at h
  simp only [g5,d2,e1,List.any_append,Bool.or_eq_true]
  split_ifs at h with hi
  . left
    have h0:Nat.lor (d1 pre) (d1 [])=d1 pre:=by
     change d1 pre|||0=d1 pre;simp
    rw [← h0]
    exact Qe cell m60 m63 guard maxNext ls pz next ws a pre rest [] preCut0 hi
  . right
    have hcut:Nat.lor (d1 pre) a.s0=d1 (a::pre):=by
     change d1 pre|||a.s0=a.s0|||d1 pre;rw [Nat.or_comm]
    rw [hcut]
    exact ih (a::pre) (Nat.lor preCut0 a.s00) h
theorem Z1 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pre mid post:List J) (isOr:Bool)
  (ha:h7 a) (hb:h7 b) (hpre:∀ w ∈ pre,h7 w) (hmid:∀ w ∈ mid,h7 w)
  (hpost:∀ w ∈ post,h7 w) :
  (g2 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0
   (Nat.lor (d1 pre) (d1 mid)) (g4 pre mid post) post isOr).any
   (fun s=>next s.ls s.pz s.ws)=true ->
  o9 cell m60 (Nat.land m60 c5) guard ls pz next ws a b
   (Nat.lor (e0 pre) (e0 mid)) pre mid post isOr=true:=by
 unfold o9 N7 N6 g2 g4
 simp only [i4,e1,x5,m6,m9,Bool.false_and]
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
 have hpm0:Nat.lor (e0 pre) (e0 mid)=(Nat.lor (b2 false pre) (b2 false mid))&&&c5:=by
  change e0 pre|||e0 mid=(b2 false pre|||b2 false mid)&&&c5
  rw [N9 hpre,N9 hmid,m6,m6,n0]
 have hpost0:e0 post=b2 false post&&&c5:=by
  rw [N9 hpost,m6]
 intro h
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,hble0,hble1,hble2,
  Bool.true_and,Bool.false_and,List.append_nil] at h ⊢
 . split_ifs at h with hp hg hf hm60
   . simp at h
   . simp at h
   . simp at h
   . have hm60':=Nat.beq_eq.mp hm60
     have hzs00:Nat.land (Nat.land a.lo0 b.lo0) (Nat.xor (Nat.land a.lo0 b.lo0) (Nat.land a.hi0 b.hi0)) =
       (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))&&&c5:=by
      change (a.lo0&&&b.lo0)&&&((a.lo0&&&b.lo0)^^^(a.hi0&&&b.hi0)) =
       ((a.lo&&&b.lo)&&&((a.lo&&&b.lo)^^^(a.hi&&&b.hi)))&&&c5
      rw [ha.1,hb.1,ha.2.1,hb.2.1,o2,o2,q5,o2]
     have hm63:Nat.beq (Nat.lor (Nat.lor (Nat.lor (e0 pre) (e0 mid)) (e0 post))
       (Nat.land (Nat.land a.lo0 b.lo0) (Nat.xor (Nat.land a.lo0 b.lo0) (Nat.land a.hi0 b.hi0))))
       (Nat.land m60 c5)=true:=by
      rw [Nat.beq_eq,hpm0,hpost0,hzs00]
      change (((b2 false pre|||b2 false mid)&&&c5)|||(b2 false post&&&c5)) |||
       (((a.lo&&&b.lo)&&&((a.lo&&&b.lo)^^^(a.hi&&&b.hi)))&&&c5)=m60&&&c5
      rw [n0,n0];exact congrArg (·&&&c5) hm60'
     have hp':i0 ls a.tt b.tt (Nat.land a.tt b.tt)=true:=by simpa using hp
     have hg':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard=true:=by simpa using hg
     have hf':g6 cell (Nat.land a.tt b.tt) ws=true:=by simpa using hf
     simp only [hp',hg',hf',hm63,hm60,↓reduceIte];simpa using h
   . simp at h
 . split_ifs at h with hp hg hf hm60
   . simp at h
   . simp at h
   . simp at h
   . have hm60':=Nat.beq_eq.mp hm60
     have hzs00:Nat.land (Nat.lor a.lo0 b.lo0) (Nat.xor (Nat.lor a.lo0 b.lo0) (Nat.lor a.hi0 b.hi0)) =
       (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))&&&c5:=by
      change (a.lo0|||b.lo0)&&&((a.lo0|||b.lo0)^^^(a.hi0|||b.hi0)) =
       ((a.lo|||b.lo)&&&((a.lo|||b.lo)^^^(a.hi|||b.hi)))&&&c5
      rw [ha.1,hb.1,ha.2.1,hb.2.1,n0,n0,q5,o2]
     have hm63:Nat.beq (Nat.lor (Nat.lor (Nat.lor (e0 pre) (e0 mid)) (e0 post))
       (Nat.land (Nat.lor a.lo0 b.lo0) (Nat.xor (Nat.lor a.lo0 b.lo0) (Nat.lor a.hi0 b.hi0))))
       (Nat.land m60 c5)=true:=by
      rw [Nat.beq_eq,hpm0,hpost0,hzs00]
      change (((b2 false pre|||b2 false mid)&&&c5)|||(b2 false post&&&c5)) |||
       (((a.lo|||b.lo)&&&((a.lo|||b.lo)^^^(a.hi|||b.hi)))&&&c5)=m60&&&c5
      rw [n0,n0];exact congrArg (·&&&c5) hm60'
     have hp':i0 ls a.tt b.tt (Nat.lor a.tt b.tt)=true:=by simpa using hp
     have hg':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard=true:=by simpa using hg
     have hf':g6 cell (Nat.lor a.tt b.tt) ws=true:=by simpa using hf
     simp only [hp',hg',hf',hm63,hm60,↓reduceIte];simpa using h
   . simp at h
theorem Pa (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (ha:h7 a) (hpre:∀ w ∈ pre,h7 w) :
  ∀ rem mid,(∀ w ∈ rem,h7 w)->(∀ w ∈ mid,h7 w) ->
   (h5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid
    (Nat.lor (d1 pre) (d1 mid))).any (fun s=>next s.ls s.pz s.ws)=true ->
   t0 cell m60 (Nat.land m60 c5) guard ls pz next ws a pre rem mid
    (Nat.lor (e0 pre) (e0 mid))=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ _ h;simp [h5] at h
 | cons b post ih =>
  intro mid hrem hmid h
  have hb:h7 b:=hrem b (by simp)
  have hpost:∀ w ∈ post,h7 w:=fun w hw=>hrem w (by simp [hw])
  simp only [h5,d2,e1,List.any_append,Bool.or_eq_true] at h
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (t0 cell m60 (Nat.land m60 c5) guard ls pz next ws a pre post (b::mid)
     (Nat.lor (Nat.lor (e0 pre) (e0 mid)) b.s00)) true
    (o9 cell m60 (Nat.land m60 c5) guard ls pz next ws a b (Nat.lor (e0 pre) (e0 mid)) pre mid post true))
   true
   (o9 cell m60 (Nat.land m60 c5) guard ls pz next ws a b (Nat.lor (e0 pre) (e0 mid)) pre mid post false)=true
  rw [e1,e1]
  rcases h with (hf | ht) | hr
  . rw [Z1 cell m60 guard maxNext ls pz next ws a b pre mid post false ha hb hpre hmid hpost hf];simp
  . rw [Z1 cell m60 guard maxNext ls pz next ws a b pre mid post true ha hb hpre hmid hpost ht];simp
  . have hcut:Nat.lor (Nat.lor (d1 pre) (d1 mid)) b.s0=Nat.lor (d1 pre) (d1 (b::mid)):=by
     change ((d1 pre|||d1 mid)|||b.s0)=(d1 pre|||(b.s0|||d1 mid))
     rw [Nat.or_assoc,Nat.or_comm (d1 mid) b.s0]
    have hcut0:Nat.lor (Nat.lor (e0 pre) (e0 mid)) b.s00=Nat.lor (e0 pre) (e0 (b::mid)):=by
     change ((e0 pre|||e0 mid)|||b.s00)=(e0 pre|||(b.s00|||e0 mid))
     rw [Nat.or_assoc,Nat.or_comm (e0 mid) b.s00]
    rw [hcut] at hr;rw [hcut0]
    have hih:=ih (b::mid) hpost (fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw' <;> [exact hb;exact hmid w hw']) hr
    rw [hih];split_ifs <;> rfl
theorem Y3 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) :
  ∀ rem pre,(∀ w ∈ rem,h7 w)->(∀ w ∈ pre,h7 w) ->
   (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre (d1 pre)).any
    (fun s=>next s.ls s.pz s.ws)=true ->
   u5 cell m60 (Nat.land m60 c5) guard ls pz next ws rem pre (e0 pre)=true:=by
 intro rem;induction rem with
 | nil=>intro _ _ _ h;simp [g5] at h
 | cons a rest ih =>
  intro pre hrem hpre h
  have ha:h7 a:=hrem a (by simp)
  have hrest:∀ w ∈ rest,h7 w:=fun w hw=>hrem w (by simp [hw])
  simp only [g5,d2,e1,List.any_append,Bool.or_eq_true] at h
  change Bool.rec (motive:=fun _=>Bool)
   (u5 cell m60 (Nat.land m60 c5) guard ls pz next ws rest (a::pre) (Nat.lor (e0 pre) a.s00)) true
   (t0 cell m60 (Nat.land m60 c5) guard ls pz next ws a pre rest [] (e0 pre))=true
  rw [e1]
  rcases h with hi | hr
  . have h0:Nat.lor (d1 pre) (d1 [])=d1 pre:=by change d1 pre|||0=d1 pre;simp
    have h00:Nat.lor (e0 pre) (e0 [])=e0 pre:=by change e0 pre|||0=e0 pre;simp
    rw [← h0] at hi;rw [← h00]
    rw [Pa cell m60 guard maxNext ls pz next ws a pre ha hpre rest [] hrest (fun _ h=>nomatch h) hi];simp
  . have hcut:Nat.lor (d1 pre) a.s0=d1 (a::pre):=by
     change d1 pre|||a.s0=a.s0|||d1 pre;rw [Nat.or_comm]
    have hcut0:Nat.lor (e0 pre) a.s00=e0 (a::pre):=by
     change e0 pre|||a.s00=a.s00|||e0 pre;rw [Nat.or_comm]
    rw [hcut] at hr;rw [hcut0]
    have hih:=ih (a::pre) hrest (fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw' <;> [exact ha;exact hpre w hw']) hr
    rw [hih];split_ifs <;> rfl
theorem Z0 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) :
  w7 cell m60 guard ls pz next ws a b pmCut pre mid post isOr =
   (g2 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g4 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold w7 Z9 Z8 g2 g4
 simp only [i4,e1,x5,m6,m9,Bool.false_and]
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
 . cases i0 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g6 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (b2 false post)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) m60 <;> simp
 . cases i0 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g6 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (b2 false post)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) m60 <;> simp
theorem Oz (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) :
  ∀ rem mid pmCut,
   G8 cell m60 guard ls pz next ws a pre rem mid pmCut =
    (h5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (G8 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (w7 cell m60 guard ls pz next ws a b pmCut pre mid post true))
   true
   (w7 cell m60 guard ls pz next ws a b pmCut pre mid post false)=_
  rw [e1,e1,ih,Z0 cell m60 guard maxNext,Z0 cell m60 guard maxNext]
  simp only [h5,d2,List.any_append]
  cases (g2 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (g2 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem G4 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) :
  ∀ rem pre preCut,
   G9 cell m60 guard ls pz next ws rem pre preCut =
    (g5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (G9 cell m60 guard ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (G8 cell m60 guard ls pz next ws a pre rest [] preCut)=_
  rw [e1,ih,Oz cell m60 guard maxNext]
  simp only [g5,d2,List.any_append]
  cases (h5 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Ra (d:Bool):∀ ws:List J,
  x8 d ws=match ws with | []=>[] | _::tl=>b2 d tl::x8 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold x8
   simp only [ih];rfl
def Bf (m60 m63 guard:ℕ) (maxNext sz:ℕ) (next0:ℕ->ℕ->List J->Bool)
  (a:J) (preCut0:ℕ) (pre post:List J) (tt pz0:ℕ):Bool :=
 (c3 (Nat.xor m60 a.lo) fun zlo =>
  c3 (Nat.xor m60 a.hi) fun zhi =>
  c3 (Nat.land a.hi a.s1) fun zs0 =>
  c3 (Nat.lor (Nat.lor preCut0 (d1 post)) zs0) fun baseZ0 =>
  let mk:=fun (k:J->List J->Bool) =>
   c3 (Nat.xor m63 a.lo0) fun zlo0 =>
   c3 (Nat.xor m63 a.hi0) fun zhi0 =>
   c3 (Nat.land zlo0 (Nat.xor zlo0 zhi0)) fun zs00 =>
    o4 pre post fun r=>k ⟨tt,zlo,zhi,zs0,a.s1,zlo0,zhi0,zs00,a.b,a.a,a.c⟩ r
  f0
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
def Bg (cell m60 m63 guard:ℕ) (maxNext sz pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (preCut0:ℕ) (pre post:List J) (tt:ℕ):Bool :=
 c3 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Bf m60 m63 guard maxNext sz next0 a preCut0 pre post tt pz0)
    (g6 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def I5 (cell m60 m63 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (preCut0:ℕ) (pre post:List J):Bool :=
 c3 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bg cell m60 m63 guard maxNext sz pz next0 ws a preCut0 pre post tt)
   (v0 ls a.tt tt)
def P1 (cell m60 m63 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (I5 cell m60 m63 guard maxNext sz ls pz next0 ws a preCut0 pre post))
  rem pre preCut0
def u7 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List J) (a:J) (preCut0:ℕ) (r post:List J):List e7 :=
 let tt:=Nat.xor cell a.tt
 if !v0 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !g6 cell tt ws then [] else
 let m63:=Nat.land m60 c5
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let zlo0:=Nat.xor m63 a.lo0
 let zhi0:=Nat.xor m63 a.hi0
 let zs00:=Nat.land zlo0 (Nat.xor zlo0 zhi0)
 let nw:J:=⟨tt,zlo,zhi,zs0,a.s1,zlo0,zhi0,zs00,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (b2 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def p0 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List e7
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  u7 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  p0 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
theorem Sg (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (preCut0:ℕ) (pre post:List J) :
  I5 cell m60 (Nat.land m60 c5) guard maxNext sz ls pz next0 ws a preCut0 pre post =
   (u7 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any
    (fun s=>next0 s.ls s.pz s.ws):=by
 unfold I5 Bg Bf u7
 simp only [i4,e1,x5,h6,m6]
 cases v0 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
     cases g6 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append]
       congr 1
       . cases Nat.ble sz maxNext <;>
         cases Nat.beq (Nat.lor (Nat.lor preCut0 (b2 false post)) (Nat.land a.hi a.s1)) m60 <;> simp
       . cases Nat.ble (Nat.succ sz) maxNext <;>
         cases Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) guard) guard <;>
         cases Nat.beq (Nat.lor (Nat.lor (Nat.lor preCut0 (b2 false post)) (Nat.land a.hi a.s1)) a.s0) m60 <;> simp
theorem Az (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List J->Bool)
  (ws:List J) :
  ∀ rem pre preCut0,
   P1 cell m60 (Nat.land m60 c5) guard maxNext sz ls pz next0 ws rem pre preCut0 =
    (p0 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool)
   (P1 cell m60 (Nat.land m60 c5) guard maxNext sz ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (I5 cell m60 (Nat.land m60 c5) guard maxNext sz ls pz next0 ws a preCut0 pre post)=_
  rw [e1,ih,Sg]
  simp only [p0,List.any_append]
  cases (u7 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
def H9 (cell target m60 m63:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ)
  (next0:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 c3 (q7 ws) fun sz =>
  c3 (Nat.succ nk) fun maxNext =>
   f0 (m8 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (N8 cell m60 guard maxNext sz ls pz next0 ws ws [] 0)
      (Bool.rec (motive:=fun _=>Bool)
       (u5 cell m60 m63 guard ls pz next0 ws ws [] 0)
       (G9 cell m60 guard ls pz next0 ws ws [] 0)
       isSmall)
      (Nat.beq sz (Nat.succ maxNext)))
     (Nat.beq (d1 ws) m60))
def I1 (cell target m60 m63:ℕ) (isSmall:Bool) (guard:ℕ) (nk:ℕ)
  (next0 next1:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 c3 (q7 ws) fun sz =>
  c3 (Nat.succ nk) fun maxNext =>
   f0 (m8 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (f0 (O4 cell m60 guard maxNext sz ls pz next1 ws ws [] 0)
        (P1 cell m60 m63 guard maxNext sz ls pz next0 ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool)
       (u5 cell m60 m63 guard ls pz next0 ws ws [] 0)
       (G9 cell m60 guard ls pz next0 ws ws [] 0)
       isSmall)
      (Nat.beq (d1 ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def i3 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool) :=
 u0 (Nat.land m60 c5) fun m63 =>
  Oh (Nat.ble m60 u6) fun isSmall =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
    (fun _ _ ws=>m8 target ws,fun _ _ ws=>m8 target ws)
    (fun k ih =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
      (fun _ _ ws=>n2 false target ngoal ws,fun _ _ ws=>n2 true target ngoal ws)
      (fun k1 _ =>
       Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
        (fun _ _ ws=>q4 false cell target ngoal ws,fun _ _ ws=>q4 true cell target ngoal ws)
        (fun k2 _ =>
         Prod.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
          (fun ih0 ih1 =>
           (H9 cell target m60 m63 isSmall guard (Nat.succ (Nat.succ k2)) ih0,
            I1 cell target m60 m63 isSmall guard (Nat.succ (Nat.succ k2)) ih0 ih1))
          ih)
        k1)
      k)
def f5 (cell target ngoal m60 guard:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List J):Bool :=
 if nb then (i3 cell target ngoal m60 guard k).2 ls pz ws
 else (i3 cell target ngoal m60 guard k).1 ls pz ws
theorem H0 (cell target ngoal m60 guard k:ℕ) :
  i3 cell target ngoal m60 guard (k+3) =
   (H9 cell target m60 (Nat.land m60 c5) (Nat.ble m60 u6) guard (k+2)
    (i3 cell target ngoal m60 guard (k+2)).1,
    I1 cell target m60 (Nat.land m60 c5) (Nat.ble m60 u6) guard (k+2)
    (i3 cell target ngoal m60 guard (k+2)).1
    (i3 cell target ngoal m60 guard (k+2)).2):=by
 unfold i3;rw [t4,x9]
def l4 (cell m60 guard nk:ℕ) (p:Bool×e7):List (Bool×e7) :=
 let sz:=q7 p.2.ws
 let maxNext:=Nat.succ nk
 if !p.1||Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (b2 false p.2.ws) m60 then
   (g5 cell m60 guard false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (g5 cell m60 guard true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (p0 cell m60 guard maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
theorem Ri (cell target ngoal m60 guard k2:ℕ) (p:Bool×e7) :
  f5 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (m8 target p.2.ws||(l4 cell m60 guard (Nat.succ (Nat.succ k2)) p).any
    (fun q=>f5 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases hnb:p.1
 . unfold f5 l4
   simp only [hnb,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,H0]
   unfold H9
   simp only [i4,h6,e1,m6,Af,Bool.or_eq_true]
   intro h
   rcases h with hg | hrest
   . exact Or.inl hg
   . right
     cases hc:Nat.beq (b2 false p.2.ws) m60
     . simp [hc] at hrest
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at hrest ⊢
       cases hsz:Nat.beq (q7 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
       . simp only [hsz,↓reduceIte,Bool.false_eq_true] at hrest;exact hrest
       . simp only [hsz,↓reduceIte] at hrest
         rw [Nat.beq_eq.mp hsz]
         cases hm:Nat.ble m60 u6
         . simp only [hm,↓reduceIte,Bool.false_eq_true] at hrest
           exact Aa cell m60 (Nat.land m60 c5) guard (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz
            (i3 cell target ngoal m60 guard (Nat.succ (Nat.succ k2))).1 p.2.ws p.2.ws [] 0 hrest
         . simp only [hm,↓reduceIte] at hrest
           rw [G4 cell m60 guard (Nat.succ (Nat.succ (Nat.succ k2)))] at hrest
           exact hrest
 . unfold f5 l4
   simp only [hnb,↓reduceIte,Bool.not_true,Bool.false_or,H0]
   unfold I1
   simp only [i4,h6,e1,m6,Am,Az,Bool.or_eq_true]
   intro h
   rcases h with hg | hrest
   . exact Or.inl hg
   . right
     cases hsz:Nat.beq (q7 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . simp only [hsz,↓reduceIte,Bool.false_eq_true,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true] at hrest ⊢
       exact hrest
     . simp only [hsz,↓reduceIte] at hrest ⊢
       cases hc:Nat.beq (b2 false p.2.ws) m60
       . simp [hc] at hrest
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at hrest ⊢
         rw [Nat.beq_eq.mp hsz]
         cases hm:Nat.ble m60 u6
         . simp only [hm,↓reduceIte,Bool.false_eq_true] at hrest
           exact Aa cell m60 (Nat.land m60 c5) guard (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz
            (i3 cell target ngoal m60 guard (Nat.succ (Nat.succ k2))).1 p.2.ws p.2.ws [] 0 hrest
         . simp only [hm,↓reduceIte] at hrest
           rw [G4 cell m60 guard (Nat.succ (Nat.succ (Nat.succ k2)))] at hrest
           exact hrest
theorem Qo (cell target ngoal m60 guard k:ℕ) (nb:Bool) (st0:e7)
  (hlow:∀ w ∈ st0.ws,h7 w) :
  (m8 target st0.ws||(l4 cell m60 guard (k+2) (nb,st0)).any
   (fun q=>f5 cell target ngoal m60 guard (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   f5 cell target ngoal m60 guard (k+3) nb st0.ls st0.pz st0.ws=true:=by
 cases nb
 . unfold f5 l4
   simp only [Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,H0]
   unfold H9
   simp only [i4,h6,e1,m6,Af,Bool.or_eq_true]
   intro h
   rcases h with hg | hrest
   . exact Or.inl hg
   . right
     cases hc:Nat.beq (b2 false st0.ws) m60
     . simp [hc] at hrest
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at hrest ⊢
       cases hsz:Nat.beq (q7 st0.ws) (Nat.succ (Nat.succ (k+2)))
       . simp only [hsz,↓reduceIte,Bool.false_eq_true];exact hrest
       . simp only [hsz,↓reduceIte]
         rw [Nat.beq_eq.mp hsz] at hrest
         cases Nat.ble m60 u6
         . exact Y3 cell m60 guard (Nat.succ (k+2)) st0.ls st0.pz
            (i3 cell target ngoal m60 guard (k+2)).1 st0.ws st0.ws [] hlow (fun _ h=>nomatch h) hrest
         . rw [G4 cell m60 guard (Nat.succ (k+2))];exact hrest
 . unfold f5 l4
   simp only [↓reduceIte,Bool.not_true,Bool.false_or,H0]
   unfold I1
   simp only [i4,h6,e1,m6,Am,Az,Bool.or_eq_true]
   intro h
   rcases h with hg | hrest
   . exact Or.inl hg
   . right
     cases hsz:Nat.beq (q7 st0.ws) (Nat.succ (Nat.succ (k+2)))
     . simp only [hsz,↓reduceIte,Bool.false_eq_true,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true] at hrest ⊢
       exact hrest
     . simp only [hsz,↓reduceIte] at hrest ⊢
       cases hc:Nat.beq (b2 false st0.ws) m60
       . simp [hc] at hrest
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at hrest ⊢
         rw [Nat.beq_eq.mp hsz] at hrest
         cases Nat.ble m60 u6
         . exact Y3 cell m60 guard (Nat.succ (k+2)) st0.ls st0.pz
            (i3 cell target ngoal m60 guard (k+2)).1 st0.ws st0.ws [] hlow (fun _ h=>nomatch h) hrest
         . rw [G4 cell m60 guard (Nat.succ (k+2))];exact hrest
theorem Pf (cell target ngoal m60 guard k2:ℕ) (ps:List (Bool×e7))
  (hgoal:ps.all (fun p=>!m8 target p.2.ws)=true)
  (hkids:(ps.flatMap (l4 cell m60 guard (Nat.succ (Nat.succ k2)))).all
   (fun q=>!f5 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!f5 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at hgoal hkids ⊢
 intro p hp
 have hg:m8 target p.2.ws=false:=by simpa using hgoal p hp
 rw [Bool.not_eq_true']
 cases h:f5 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso
   have himp:=Ri cell target ngoal m60 guard k2 p h
   rw [hg,Bool.false_or,List.any_eq_true] at himp
   obtain ⟨q,hq,hnq⟩:=himp
   have hm:q ∈ ps.flatMap (l4 cell m60 guard (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩
   have:=hkids q hm
   simp [hnq] at this
theorem G5 (cell target ngoal m60 guard k2:ℕ) (rs:List e7)
  (hgoal:rs.all (fun s=>!m8 target s.ws)=true)
  (hkids:(rs.flatMap (fun s=>l4 cell m60 guard (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!f5 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!f5 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Pf cell target ngoal m60 guard k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using hgoal)
  (by simpa [List.flatMap_map,Function.comp] using hkids)
 simpa [List.all_map,Function.comp] using h1
def d3 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def p3 (m60 guard binit k:ℕ) (l:List J):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (d3 l)) guard) guard &&
 Nat.beq (b2 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then q2 m60 l else true)
end FastEval
section Soundness
def C3 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,b7 x l ≤ 1/\(b7 x l=1->P l)
structure c7 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=m0 pairs w.tt
 hhi:w.hi=l8 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 hlo0:w.lo0=w.lo&&&c5
 hhi0:w.hi0=w.hi&&&c5
 hs00:w.s00=w.s0&&&c5
 ha:C3 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:C3 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma Rl {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
 (hw:c7 M pairs lanes w):h7 w:=⟨hw.hlo0,hw.hhi0,hw.hs00⟩
lemma p7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c7 M pairs lanes w) :
  C3 w.c lanes.length (fun l=>d4 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ u4 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,C0]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=O5 ha1 hb1
 refine ⟨h1,fun he=>(m5 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma r5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c7 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,k8,k7]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma H1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c7 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,k8,k7]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma B5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c7 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,k8,k7]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Si {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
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
 . rw [k6,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Sd]
 . rw [ha.hhi,hb.hhi,Sb]
 . dsimp only;rw [ha.hlo0,hb.hlo0,o2]
 . dsimp only;rw [ha.hhi0,hb.hhi0,o2]
 . dsimp only;rw [ha.hlo0,hb.hlo0,ha.hhi0,hb.hhi0,o2,o2,q5,o2]
 . refine ⟨u4 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [C0]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=O5 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [k6]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨B2 ha.hb.1,fun l hl=>?_⟩
   rw [r6]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=O0 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [k6,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Sq {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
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
 . rw [l5,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,So]
 . rw [ha.hhi,hb.hhi,Sk]
 . dsimp only;rw [ha.hlo0,hb.hlo0,n0]
 . dsimp only;rw [ha.hhi0,hb.hhi0,n0]
 . dsimp only;rw [ha.hlo0,hb.hlo0,ha.hhi0,hb.hhi0,n0,n0,q5,o2]
 . refine ⟨B2 ha.ha.1,fun l hl=>?_⟩
   rw [r6]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=O0 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [l5,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨u4 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [C0]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=O5 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [l5]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,r7 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,r7 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Sj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:J}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:c7 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let m63:=m60&&&c5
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
 . rw [ha.hlo,Se (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Sc (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,k8,k7]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . dsimp only;rw [ha.hlo0,q5]
 . dsimp only;rw [ha.hhi0,q5]
 . dsimp only;rw [ha.hlo0,ha.hhi0,q5,q5,q5,o2]
   rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,k8,k7]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> cases c5.testBit r <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [B9 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [B9 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Pi {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:c7 M pairs lanes a) (hb:c7 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b7 (a.c&&&b.c) l ≤ b7 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,r6,C0]
 . exact Pw h1 h2 h3 h4
 . exact Qf h1 h2 h3 h4
lemma Rx (M p q a b z:ℕ) (hz:z ∈ c8 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Sh (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d7 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d7,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma x2 (M p q a b z:ℕ) (hz:z ∈ c8 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Rq (M p q a b z:ℕ) (hz:z ∈ c8 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma w6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List J} (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (h:e9 (c8 M) (d7 M) target nu zs (ws.map J.tt).toFinset) :
  b2 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [p8,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Ow (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Rx M pairs[r].1 pairs[r].2) (Sh M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [B5 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d2 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [B5 (hwf w hw)] at hwr;simp [hr] at hwr
lemma M8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List J} (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (h:e9 (c8 M) (d7 M) target 0 zs (ws.map J.tt).toFinset) :
  b2 false ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [p8,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Ox (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (x2 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [r5 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d2 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [r5 (hwf w hw)] at hwr;simp [hr] at hwr
lemma B4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (hnd:(ws.map J.tt).Nodup)
  (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (h:e9 (c8 M) (d7 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k+1) :
  b2 false ws=2^pairs.length - 1:=by
 have hcard_le:=k3 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [p8,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=M7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (x2 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [r5 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d2 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [r5 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Oq {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),e9 (c8 M) (d7 M) target nu zs s->s.card=zs.length ->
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
    have htcard:=k3 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w,hw,hd⟩:=M7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (x2 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases x2 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases x2 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Rq M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
        . have hRrest:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
          have hSrest:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
          exact ⟨R',S',hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),hdisj,hcov⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=k3 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
    obtain ⟨w,hw,hd⟩:=M7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (x2 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma I0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List J) (hwf:∀ w ∈ rest,c7 M pairs lanes w)
  (R S:Finset ℕ) (r0 sA:ℕ)
  (hR:R ⊆ (rest.map J.tt).toFinset) (hS:S ⊆ (rest.map J.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor r0 sA) (b2 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,e8,e8]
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
     change w.s1.testBit r=true;rw [B5 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [B5 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(d2 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(d2 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [B5 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Pb {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List J),(ws.map J.tt).Nodup->(∀ w ∈ ws,c7 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (r0 sA:ℕ),
   R ⊆ (ws.map J.tt).toFinset->S ⊆ (ws.map J.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) ->
   w9 (2^pairs.length - 1) ws r0 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S r0 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,e8];apply Nat.eq_of_testBit_eq;intro r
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
  change (u0 (Nat.land w.hi w.s1) (fun wA=>u0 (b2 true rest) (fun suf =>
   fun r0 sA=>Bool.rec (c3 (Nat.lor r0 w.s0) (fun r1=>c3 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (f0
     (Bool.rec false (w9 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (w9 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (w9 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (w9 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 r0))))
    true (Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1))))) r0 sA=true
  simp only [t4,i4,e1]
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
     rw [e8,Nat.testBit_lor,r5 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length ≤ r->r0.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [e8,Nat.testBit_lor,f1,H1 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor r0 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [e8,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [e8,Nat.testBit_lor,r5 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),r0.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [e8,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [e8,Nat.testBit_lor,f1,H1 hwf_w];simp [hr,hu1,hu2]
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
       . right;left;rw [e8,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,e8,Nat.testBit_lor,r5 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [e8,Nat.testBit_lor,f1,H1 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=I0 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
         . left;rw [e8,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [e8,Nat.testBit_lor,r5 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,e8,Nat.testBit_lor,f1,H1 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=I0 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,h6,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map J.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=I0 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map J.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=I0 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma M6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (hnd:(ws.map J.tt).Nodup)
  (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (h:e9 (c8 M) (d7 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k) :
  q2 (2^pairs.length - 1) ws=true:=by
 unfold q2;rw [e1]
 by_cases h0:Nat.beq (b2 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=k3 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=B4 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Oq hp zs nu (ws.map J.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Pb ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma M9 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (hnd:(ws.map J.tt).Nodup)
  (h:e9 (c8 M) (d7 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length ≤ 1) :
  n2 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=G6 hnd h
  simp [n2,h6,ha]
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
     simp only [c8,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [n2,h6,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [n2,h6,Bool.or_eq_true,Nat.beq_eq,f1];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [n2,h6,Bool.or_eq_true,Nat.beq_eq,e8];right;rw [h1,h2,Nat.or_comm,← he]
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
     obtain ⟨x,rfl,hx⟩:=G6 hnd hs'
     simp only [d7,Finset.mem_filter,Finset.mem_singleton] at hz
     have hae:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
     simp [n2,h6,hx,hae]
lemma Z6 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (hnd:(ws.map J.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:e9 (c8 M) (d7 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length ≤ 2) :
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
 . have hr1:=M9 hnd h h1
   cases ws with
   | nil=>simp [n2] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [q4,n2] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [n2,h6,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [q4,i4,h6,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [n2] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=k3 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    have hex2:∃ isU1 isU2 s1 e3,
      isU1.toNat+isU2.toNat ≤ nb.toNat /\
      j8 (c8 M) (d7 M) isU1 (ws.map J.tt).toFinset z1 s1 /\
      j8 (c8 M) (d7 M) isU2 s1 z2 e3/\e3={target}:=by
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
       simp only [q4,i4,h6,Bool.or_eq_true,Nat.beq_eq,f1,e8]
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
        simp only [q4,i4,h6,Bool.or_eq_true,Nat.beq_eq,f1,e8,n3]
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
        simp only [q4,i4,h6,Bool.or_eq_true,Nat.beq_eq,f1,e8,n3]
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
       simp only [q4,i4,h6,Bool.or_eq_true,Nat.beq_eq,f1,e8]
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
def e5 (ws:List J) (l:ℕ):ℕ:=(ws.map fun w=>b7 w.c l).sum
lemma Po {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (hnd:(ws.map J.tt).Nodup) (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  e5 ws l ≤ ((ws.map J.tt).toFinset.filter (fun t=>d4 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [e5]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c7 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(p7 hwf_w).2 l hl
  simp only [e5,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map J.tt).toFinset.filter (fun t=>d4 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:d4 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold e5 at iht;omega
  . have hc0:b7 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
def j9 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List J):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b7 pz l ≤ 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu ≤ 1 /\
   g8 (c8 M_l) (d7 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,f2 M_l av (w.tt&&&M_l)) /\
   b7 pz l+lb_l+e5 ws l=32+u+k
lemma Px {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List J}
  (h:j9 avM_fn lanes k nu2 pz ws) (hle:nu1 ≤ nu2) :
  j9 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩
 obtain ⟨h62,u,un,av,hun,hr,hav,heq⟩:=h.2 l hl
 exact ⟨h62,u,un,av,by omega,hr,hav,heq⟩
lemma B7 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f4 (c8 p.1) (d7 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List J}
  (hnd:(ws.map J.tt).Nodup) (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (hinv:j9 avM_fn lanes k nu pz ws)
  (htr:e9 (c8 M) (d7 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length ≤ k) :
  pz&&&f6 lanes.length=f6 lanes.length:=by
 rw [r4 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map J.tt).toFinset,f2 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Y1 hsub_l ht0_l ht1_l zs nu (ws.map J.tt).toFinset av htr hav_fs
 have hb_all:=Ad hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2 ≤ u+m:=by
  by_contra hlt
  exact hno (H4 hb_all (by omega) hun)
 have hfc:=Po hnd hwf hl
 omega
lemma Pk {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List J} {a b:J} :
  ∀ (l1 acc:List J) (accCut:ℕ) (post:List J) (c:e7),
   (c ∈ g2 cell m60 guard d maxNext sz ls pz ws a b (d2 d a) (d2 d b)
      (Nat.lor accCut (b2 d l1)) (g4 pre (l1.reverse++acc) post) post false \/
    c ∈ g2 cell m60 guard d maxNext sz ls pz ws a b (d2 d a) (d2 d b)
      (Nat.lor accCut (b2 d l1)) (g4 pre (l1.reverse++acc) post) post true) ->
   c ∈ h5 cell m60 guard d maxNext sz ls pz ws a (d2 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,h5,List.mem_append,List.reverse_nil,u8,e8,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,h5,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d2 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,l6,e8,Nat.or_assoc] using hc
lemma Pl {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List J} {a b:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (l1 post:List J) (c:e7),
   (c ∈ g2 cell m60 guard d maxNext sz ls pz ws a b (d2 d a) (d2 d b)
      (Nat.lor (Nat.lor accCut (b2 d l0)) (b2 d l1)) (g4 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ g2 cell m60 guard d maxNext sz ls pz ws a b (d2 d a) (d2 d b)
      (Nat.lor (Nat.lor accCut (b2 d l0)) (b2 d l1)) (g4 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ g5 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,g5,List.mem_append,List.reverse_nil,u8,e8,Nat.or_zero] at hc ⊢
  left;exact Pk l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,g5,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d2 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,l6,e8,Nat.or_assoc] using hc
lemma Qm {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List J} {a:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (post:List J) (c:e7),
   c ∈ u7 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut (b2 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ p0 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,p0,List.mem_append,List.reverse_nil,u8,e8,Nat.or_zero] at hc ⊢
  left;exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,p0,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut y.s0) post c
  simpa [List.reverse_cons,List.append_assoc,l6,d2,e8,Nat.or_assoc] using hc
lemma Ai {l1 l2:List J} (hp:l1.Perm l2) (l:ℕ):e5 l1 l=e5 l2 l :=
 (hp.map _).sum_eq
lemma Ov {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List J} {a b nw:J} (isOr:Bool)
  (hwf_a:c7 M pairs lanes a) (hwf_b:c7 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ c8 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:j9 avM_fn lanes (k+1) nu pz ws)
  (hge32:∀ l < lanes.length,32 ≤ b7 pz l)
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
  j9 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b7 pz0 l ≤ 62 /\
   b7 pz0 l+b7 nw.c l=b7 pz l+b7 (a.c&&&b.c) l):=by
 have hac_bl:=p7 hwf_a
 have hbc_bl:=p7 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=B2 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact u4 (u4 hwf_a.ha.1 hwf_b.ha.1) (B2 hwf_a.hb.1)
  . exact u4 (B2 hwf_a.ha.1) (u4 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,b7 nw.c l ≤ 1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,r6,C0]
  . exact Qr h1 h2 h3 h4
  . exact Qs h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,b7 (a.c&&&b.c) l ≤ 1:=by
  intro l hl;rw [r6]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (O0 h1 h2).1
 have hadd:=Y6 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=h8 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Pi hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,b7 ((pz+(a.c&&&b.c)) - nw.c) l ≤ 62 /\
   31 ≤ b7 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b7 ((pz+(a.c&&&b.c)) - nw.c) l+b7 nw.c l=b7 pz l+b7 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1
  have h32:=hge32 l hl
  have hcz:=hzc_le1 l hl
  have hle_cz:b7 (a.c&&&b.c) l ≤ b7 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu ≤ 1 /\
    g8 (c8 M_l) (d7 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),f2 M_l av' (w.tt&&&M_l)) /\
    b7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+e5 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:e5 ws l=b7 a.c l+b7 b.c l+e5 r l:=by
   rw [Ai hperm l];simp only [e5,List.map_cons,List.sum_cons];omega
  have hsum_nwr:e5 (nw::r) l=b7 nw.c l+e5 r l:=by
   simp only [e5,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:b7 a.c l=0/\b7 b.c l=0
  . rcases Z4 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,hun,Y9 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:b7 (a.c&&&b.c) l=0:=by rw [r6,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,hun,Z2 hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:b7 (a.c&&&b.c) l=0:=by rw [r6,hboth0.1,hboth0.2];rfl
        omega
  . have hone:b7 a.c l=1\/b7 b.c l=1:=by omega
    have hz_in:f2 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (m5 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [k6,h0];left;simp
         . rw [l5,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [k6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [l5,h1,Nat.or_comm,r7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (m5 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [k6,h0];left;simp
         . rw [l5,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [k6,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [l5,h1,r7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,hun,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Qq hca1 hcb1).2 hone
      rw [r6] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=h8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:e5 (nw::b::r) l=b7 b.c l+e5 (nw::r) l:=by
    simp only [e5,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=h8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:e5 (nw::a::r) l=b7 a.c l+e5 (nw::r) l:=by
    simp only [e5,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=h8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=h8 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:e5 (nw::a::b::r) l=b7 a.c l+b7 b.c l+e5 (nw::r) l:=by
    simp only [e5,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Pc {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List J} {a nw:J}
  (hwf_a:c7 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d7 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:j9 avM_fn lanes (k+1) 1 pz ws)
  (hge32:∀ l < lanes.length,32 ≤ b7 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  j9 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b7 pz0 l ≤ 62/\b7 pz0 l=b7 pz l - b7 a.c l):=by
 have hac_bl:=p7 hwf_a
 have hsub0:=h8 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 ≤ 1 /\
    g8 (c8 M_l) (d7 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),f2 M_l av' (w.tt&&&M_l)) /\
    b7 (pz - a.c) l+lb_l+e5 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:e5 ws l=b7 a.c l+e5 r l:=by
   rw [Ai hperm l];simp only [e5,List.map_cons,List.sum_cons]
  have hsum_nwr:e5 (nw::r) l=b7 a.c l+e5 r l:=by
   simp only [e5,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:b7 a.c l=0
  . rcases Z5 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Y9 hr_av,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Z3 hr_av ha' hz',?_,by omega⟩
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
  . have hca1':b7 a.c l=1:=by omega
    have hz_in:f2 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,B9 (hL_sub _ hmem)]
     rcases (m5 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
 . have hsa:=h8 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:e5 (nw::a::r) l=b7 a.c l+e5 (nw::r) l:=by
    simp only [e5,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Rb {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f4 (c8 p.1) (d7 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (hnd:(ws.map J.tt).Nodup) (hwf:∀ w ∈ ws,c7 M pairs lanes w)
  (hinv:j9 avM_fn lanes (k+3) nb.toNat pz ws)
  (hpor:g9 (c8 M) (d7 M) target nb.toNat ls zs (ws.map J.tt).toFinset)
  (hle:zs.length ≤ k+3) (hng:ws.map J.tt≠[target]) :
  ∃ (c:e7) (nb':Bool),
   (if !nb||Nat.beq ws.length (k+4) then
     b2 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ g5 M (2^pairs.length - 1) (f6 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ g5 M (2^pairs.length - 1) (f6 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ p0 M (2^pairs.length - 1) (f6 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length ≤ k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,c7 M pairs lanes w) /\
    j9 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    g9 (c8 M) (d7 M) target nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have htr:=i2 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=G6 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=f6 lanes.length
  have hge32:∀ l < lanes.length,32 ≤ b7 pz l :=
   (r4 lanes.length pz hinv.1).mp (B7 hL_ok hnd hwf hinv htr hle)
  have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at hle;omega
  have hmem_chk:∀ (nu_c:ℕ) (rest:Finset ℕ) (htl_tr:e9 (c8 M) (d7 M) target nu_c zs' (insert z rest))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List J),
    (cws.map J.tt).Nodup->(∀ w ∈ cws,c7 M pairs lanes w) ->
    (cws.map J.tt).toFinset=insert z rest ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ m9 m60 chkT chkS cls cpz cws:=by
   intro nu_c rest htl_tr chkT chkS cls cpz cws hnc hwfc hfc hT hS
   unfold m9;cases chkT
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=M6 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=B4 hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases hpor with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
            ⟨hpos,⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩⟩
  . have htl_tr:=i2 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htr_card:=k3 htl_tr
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
      z ∈ c8 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      g9 (c8 M) (d7 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List J,(cws.map J.tt).Nodup->(∀ w ∈ cws,c7 M pairs lanes w) ->
       (cws.map J.tt).toFinset=insert z rest->b2 d cws=m60) ->
      ∃ c ∈ g5 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length ≤ k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,c7 M pairs lanes w) /\
        j9 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        g9 (c8 M) (d7 M) target nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 post hnu_le hws hset hz' hpor_ab htl_por_out hcut_c
     have htl_tr_out:=i2 htl_por_out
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
     have hfr:g6 M z ws=true :=
      Ah hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:i0 ls a.tt b.tt z=true:=Sf ls a.tt b.tt z hpor_ab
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
     let nw:J:=⟨z,zlo,zhi,zs0,zs1,zlo0,zhi0,zs00,za,zb,zc⟩
     have hwf_nw:c7 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact Si hwf_a hwf_b
      . subst hz_eq;exact Sq hwf_a hwf_b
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
     have hli:=Ov (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm (Px hinv hnu_le) hge32 keepA keepB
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
     have hstep_inv':j9 avM_fn lanes (k+2) nu_out cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=B7 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr_out) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [r4 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(r4 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hsub_le:b7 cpz l ≤ b7 pz0 l:=by
       rw [hcpz_eq]
       have hac_bl:=p7 hwf_a;have hbc_bl:=p7 hwf_b
       have h31:∀ j < lanes.length,31 ≤ b7 pz0 j:=by
        intro j hj
        have hq:b7 pz0 j+b7 nw.c j=b7 pz j+b7 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=hge32 j hj
        have:=(p7 hwf_nw).2 j hj |>.1
        omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(h8 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(h8 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=h8 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=h8 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=h31 j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have hcut:b2 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (b2 d l0)) (b2 d l1)) (b2 d post)=b2 d r:=by
      simp [r,H3,Nat.or_assoc]
     have hbin:⟨z,cpz,cws⟩ ∈ g2 M m60 gd d (k+3) ws.length ls pz ws a b (d2 d a) (d2 d b)
       (Nat.lor (Nat.lor 0 (b2 d l0)) (b2 d l1)) r post isOr:=by
      unfold g2
      have hpor':i0 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [f1,e8,← hz_eq] using hpor_b
      have hfr':g6 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [f1,e8,← hz_eq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
      have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b2 d l0)) (b2 d l1)) (b2 d post)) (if d then zs1 else zs0) =
        d2 d nw|||b2 d r:=by
       rw [hbase_cut,e8,Nat.or_comm];cases d <;> rfl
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
        Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩:J)=nw:=by
       cases isOr <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,zlo0,zhi0,zs00,za,zb,zc,f1,e8,n3]
      have hz_if:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       cases isOr <;> simp [hz_eq]
      have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))=pz0:=by
       cases isOr <;> rfl
      simp only [hpz0_if,hcond_pz0,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b2 d l0)) (b2 d l1)) (b2 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        d2 d nw|||b2 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,f1,e8,n3] using hbase_eq
      rw [hnw_eq,hz_if,hbase_if]
      simp only [List.mem_append]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
      . subst hcws_eq;subst hcpz_eq
        left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (d2 d nw|||b2 d r) m60=true:=by simpa [Nat.beq_eq,l6] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d2 d nw|||b2 d r) (d2 d b)) m60=true:=by
         rw [Nat.beq_eq,e8,← hcut,l6,l6]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d2 d nw).testBit i <;> cases (b2 d r).testBit i <;> cases (d2 d b).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d2 d nw|||b2 d r) (d2 d a)) m60=true:=by
         rw [Nat.beq_eq,e8,← hcut,l6,l6]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d2 d nw).testBit i <;> cases (b2 d r).testBit i <;> cases (d2 d a).testBit i <;> rfl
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
     have hmem_out:⟨z,cpz,cws⟩ ∈ g5 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ g5 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Pl l0 [] 0 l1 post ⟨z,cpz,cws⟩
       have hrEq:g4 (l0.reverse++[]) l1.reverse post=r:=by simp [g4,r]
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
    . have hcut_ws:b2 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
       . cases nb with
         | false=>exact M8 hp hwf htr
         | true=>simp at hnb0
       . exact B4 hp hnd hwf htr hle (Nat.beq_eq.mp htight)
      have htl_por0:g9 (c8 M) (d7 M) target 0 z zs' (insert z rest):=by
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
         exact Pe htl_por hclen
      have hcut_child:∀ (cws:List J),(cws.map J.tt).Nodup->(∀ w ∈ cws,c7 M pairs lanes w) ->
        (cws.map J.tt).toFinset=insert z rest->b2 false cws=m60:=fun cws _ hwfc hfc =>
       M8 hp hwfc (hfc ▸ i2 htl_por0)
      obtain ⟨l0,l1,post,hws | hws⟩:=Aw hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws hs hz hpor_pair htl_por0 hcut_child
        exact ⟨c,false,by simp [hmono,hcut_ws,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws (by rw [hs,Finset.pair_comm]) (Au M wa.tt wb.tt ▸ hz) (by tauto) htl_por0 hcut_child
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
      obtain ⟨l0,l1,post,hws | hws⟩:=Aw hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws hs hz hpor_pair htl_por (fun _ _ hwfc hfc=>w6 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws (by rw [hs,Finset.pair_comm]) (Au M wa.tt wb.tt ▸ hz) (by tauto) htl_por (fun _ _ hwfc hfc=>w6 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at hpos
    | true =>
     have htl_por0:g9 (c8 M) (d7 M) target 0 z zs' (insert z rest):=by simpa using htl_por
     have htl_tr0:=i2 htl_por0
     have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
     have htr_card:=k3 htl_tr0
     rw [Finset.card_insert_of_notMem hzr] at htr_card
     have ha_mem:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
     have hz_props:=Finset.mem_filter.mp hz
     have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
     have hws_le:ws.length ≤ k+3:=by
      rw [← List.length_map J.tt,← List.toFinset_card_of_nodup hnd,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have hfr:g6 M z ws=true :=
      Ah hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_u:v0 ls a.tt z=true:=Rt ls a.tt z (by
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
     let m63:=m60&&&c5
     let zlo0:=m63^^^a.lo0
     let zhi0:=m63^^^a.hi0
     let nw:J:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,zlo0,zhi0,zlo0&&&(zlo0^^^zhi0),a.b,a.a,a.c⟩
     have hwf_nw:c7 M pairs lanes nw:=by
      subst hzeq
      exact Sj (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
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
     have hli:=Pc (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
     have hcpz_gd:cpz&&&gd=gd:=B7 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr0) hle'
     have hpz0_gd:(pz - a.c)&&&gd=gd:=by
      rw [r4 lanes.length (pz - a.c) hpz0_lt]
      intro l hl
      have h32c:=(r4 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
      cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=p7 hwf_a
        have hsa:=h8 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have hcut0:b2 false cws=m60:=M8 hp hwfc (hfc ▸ htl_tr0)
     have hbase_cut:Nat.lor (Nat.lor 0 (b2 false l0)) (b2 false post)=b2 false r:=by
      simp [r,H3]
     have hun:⟨z,cpz,cws⟩ ∈ u7 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (b2 false l0)) r post:=by
      unfold u7
      have hpor':v0 ls a.tt (Nat.xor M a.tt)=true:=by simpa [n3,← hzeq] using hpor_u
      have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hfr':g6 M (Nat.xor M a.tt) ws=true:=by simpa [n3,← hzeq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
      have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,
        Nat.xor (Nat.land m60 c5) a.lo0,Nat.xor (Nat.land m60 c5) a.hi0,
        Nat.land (Nat.xor (Nat.land m60 c5) a.lo0) (Nat.xor (Nat.xor (Nat.land m60 c5) a.lo0) (Nat.xor (Nat.land m60 c5) a.hi0)),
        a.b,a.a,a.c⟩:J)=nw:=by
       simp [nw,hzeq,m63,zlo0,zhi0,f1,n3]
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (b2 false l0)) (b2 false post)) (Nat.land a.hi a.s1) =
        d2 false nw|||b2 false r:=by
       rw [hbase_cut,e8,Nat.or_comm];rfl
      rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
      cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
      . left
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
        have hcut_b:Nat.beq (d2 false nw|||b2 false r) m60=true:=by simpa [Nat.beq_eq,l6] using hcut0
        simp [hle_b,hcut_b]
      . right
        have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d2 false nw|||b2 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,e8,← hcut0,l6,l6]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         change ((d2 false nw).testBit i||(b2 false r).testBit i||(d2 false a).testBit i) =
             ((d2 false nw).testBit i||((d2 false a).testBit i||(b2 false r).testBit i))
         cases (d2 false nw).testBit i <;> cases (b2 false r).testBit i <;> cases (d2 false a).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have hmem_un:⟨z,cpz,cws⟩ ∈ p0 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ p0 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply Qm l0 [] 0 post ⟨z,cpz,cws⟩
       simpa [r] using hun
      rwa [← hws] at htmp
     have hne_cap:Nat.beq ws.length (k+4)=false:=by
      cases hb:Nat.beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [hne_cap,hmem_un,m60,gd],zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por0⟩
theorem Ac {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f4 (c8 p.1) (d7 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,c7 M pairs lanes w) ->
   j9 avM_fn lanes k nb.toNat pz ws ->
   g9 (c8 M) (d7 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length ≤ k ->
   f5 M target (M^^^target) (2^pairs.length - 1) (f6 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=G6 hnd hpor
  cases nb <;> simp [f5,i3,t4,x9,Ap,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . unfold f5 i3;simp only [t4,x9,Bool.false_eq_true,↓reduceIte];exact M9 hnd (i2 hpor) hle
   . unfold f5 i3;simp only [t4,x9,↓reduceIte];exact M9 hnd (i2 hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . unfold f5 i3;simp only [t4,x9,Bool.false_eq_true,↓reduceIte];exact Z6 hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (i2 hpor) hle
    . unfold f5 i3;simp only [t4,x9,↓reduceIte];exact Z6 hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (i2 hpor) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    apply Qo M target (M^^^target) (2^pairs.length - 1) (f6 lanes.length) k nb ⟨ls,pz,ws⟩
     (fun w hw=>Rl (hwf w hw))
    rw [Bool.or_eq_true]
    by_cases hg:ws.map J.tt=[target]
    . left;simp [Ap,hg]
    . right
      obtain ⟨c,nb',hmem,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Rb hp hL_ok hnd hwf hinv hpor hle hg
      unfold l4
      simp only [Sn]
      by_cases hmono:(!nb||Nat.beq ws.length (k+4))=true
      . simp only [hmono,↓reduceIte] at hmem ⊢
        obtain ⟨hcut_ws,rfl,hcb⟩:=hmem
        have hcb_eq:Nat.beq (b2 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr hcut_ws
        simp only [hcb_eq,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true]
        exact ⟨c,hcb,ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
      . simp only [hmono,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true,List.any_eq_true] at hmem ⊢
        rcases hmem with ⟨rfl,hcb⟩ | ⟨rfl,hcu⟩
        . left;exact ⟨c,hcb,ih true c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
        . right;exact ⟨c,hcu,ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def q0 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*q0 tt rest
def q1 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*q1 tt rest
lemma Pr (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  C3 (q0 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [q0],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold q0
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [k5];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*q0 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,f1] using he
    | succ l =>
     rw [k4]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*q0 tt rest)/64 =
       q0 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Ps (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  C3 (q1 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [q1],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold q1
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [k5];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*q1 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,f1] using he
    | succ l =>
     rw [k4]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*q1 tt rest)/64 =
       q1 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma C2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (hwf:∀ w ∈ ws,c7 M pairs lanes w) (hlen:ws.length ≤ 63) :
  d3 ws < 64^lanes.length /\
  ∀ l < lanes.length,b7 (d3 ws) l=e5 ws l/\e5 ws l ≤ ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [d3,e5,H8],by simp [e5]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c7 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=p7 hwf_w
  have hadd:=Y6 lanes.length w.c (d3 rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change b7 (w.c+d3 rest) l=b7 w.c l+e5 rest l /\
   b7 w.c l+e5 rest l ≤ rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def e6:ℕ:=36
def a9:ℕ:=68719476735
def e4:ℕ:=7429580793
lemma Rr:a9=2^e6 - 1:=by decide +kernel
lemma r9 (r:ℕ):a9.testBit r=decide (r < e6):=by
 rw [Rr,Nat.testBit_two_pow_sub_one]
def Ax:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Tr (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def q6:List (List Bool):=Ax.map Tr
def V:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def W0 (M:ℕ):Finset ℕ:=(V.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def a5 (M k:ℕ):Prop:=¬ f4 (c8 M) (d7 M) (e4&&&M) k 1 (W0 M)
def x7 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (m0 pairs w.tt)&&Nat.beq w.hi (l8 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.lo0 (Nat.land w.lo c5)&&Nat.beq w.hi0 (Nat.land w.hi c5) &&
 Nat.beq w.s00 (Nat.land w.s0 c5) &&
 Nat.beq w.a (q0 w.tt lanes)&&Nat.beq w.b (q1 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def A6 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=m0 pairs w
 let hi:=l8 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let lo0:=Nat.land lo c5
 let hi0:=Nat.land hi c5
 let s00:=Nat.land s0 c5
 let a:=q0 w lanes
 let b:=q1 w lanes
 ⟨w,lo,hi,s0,s1,lo0,hi0,s00,a,b,Nat.lor a b⟩
def m7:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then m7 xs acc else m7 xs (x::acc)
lemma H7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (h:x7 M pairs lanes w=true):c7 M pairs lanes w:=by
 unfold x7 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,f1,e8,n3] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,hlo0⟩,hhi0⟩,hs00⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,hlo0,hhi0,hs00,?_,?_,hc⟩
 . rw [ha];exact Pr w.tt lanes
 . rw [hb];exact Ps w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def e2 (J:List (List Bool)) (i:ℕ):ℕ:=r3 (J.map fun w=>w.getD i false)
theorem Qt (J:List (List Bool)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases J[r]? <;> simp
theorem n8 (J:List (List Bool)) (i r:ℕ) :
  (e2 J i).testBit r=(J.getD r []).getD i false:=by
 rw [e2,N5,Qt]
theorem O3 {J:List (List Bool)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem O2 {J:List (List Bool)} {r:ℕ} (h:J.length ≤ r):J.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Qv {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Qu {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem An (J:List (List Bool)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < J.length
 . simp [h]
 . simp [h]
theorem O6 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):e2 (J.map (fun w=>step w g)) i=e2 J i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [n8,n8,An]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];rw [Qv (by rw [hl _ (O3 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [O2 (Nat.le_of_not_lt h)]
theorem Rd {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L ≤ i):e2 J i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [n8,Nat.zero_testBit]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (O3 h)];exact hi)
 . rw [O2 (Nat.le_of_not_lt h)];rfl
theorem Rw {J:List (List Bool)} (hN:J.length=e6) (i r:ℕ) (hr:e6 ≤ r) :
  (e2 J i).testBit r=false:=by
 rw [n8,O2 (by omega)];rfl
lemma Av {x:ℕ} (hx:∀ r,e6 ≤ r->x.testBit r=false):x&&&a9=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,r9]
 by_cases h:r < e6 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Ay {x:ℕ} (hx:∀ r,e6 ≤ r->x.testBit r=false):x|||a9=a9:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,r9]
 by_cases h:r < e6 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def O7 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2
theorem q3 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=e6) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < e6->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (e6 ≤ r->z.testBit r=false)) :
  e2 (J.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [n8,An]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte]
   have:=Qu (w:=J.getD r []) (g:=g)
   rw [hl _ (O3 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Bd:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def n9 (gs:List Gate):ℕ :=
 (gs.filter fun g=>Bd g.op).length
lemma Ot (C:Circuit):n9 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold n9 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 cases g.op <;> rfl
theorem Rg {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=e6) (av:Finset ℕ) (hinv:∀ i,f2 a9 av (e2 J i))
  (g:Gate) (hg:O7 g) :
  ∃ z,(f2 a9 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ c8 a9 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ d7 a9 a)) /\
   e2 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Rw hN
 have hmk:∀ r,e6 ≤ r->a9.testBit r=false:=fun r hr=>by rw [r9];simp;omega
 have hmk':∀ r,r < e6->a9.testBit r=true:=fun r hr=>by rw [r9];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨a9,Or.inl (Or.inr (Or.inl rfl)),q3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),q3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨a9,Or.inl (Or.inr (Or.inl rfl)),q3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨e2 J i,Or.inl (hinv i),q3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [n8,GateOp.eval],hi i r⟩
  . refine ⟨e2 J i,Or.inl (hinv i),q3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [n8,GateOp.eval],hi i r⟩
  . refine ⟨a9^^^e2 J i,?_,q3 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:a9^^^e2 J i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:a9^^^e2 J i=a9
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,e2 J i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,n8,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨e2 J i&&&e2 J j,?_,q3 hl hN _ _ ?_⟩
    . by_cases hz0:e2 J i&&&e2 J j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:e2 J i&&&e2 J j=a9
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,Av (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,Av (hi i)];exact hinv i
            . by_cases he:e2 J i=e2 J j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [n8,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨e2 J i|||e2 J j,?_,q3 hl hN _ _ ?_⟩
    . by_cases hz0:e2 J i|||e2 J j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:e2 J i|||e2 J j=a9
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,Ay (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,Ay (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:e2 J i=e2 J j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [n8,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨a9^^^e2 J i,?_,q3 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:a9^^^e2 J i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:a9^^^e2 J i=a9
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,e2 J i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,n8,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def C4 (gs:List Gate) (J:List (List Bool)):List (List Bool) :=
 gs.foldl (fun J g=>J.map (fun w=>step w g)) J
theorem Rj (gs:List Gate) :
  ∀ J,C4 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp [C4]
 | cons g gs ih=>intro J;show C4 gs (J.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Rk (gs:List Gate) (hg:∀ g ∈ gs,O7 g)
  (ht0:e4≠0) (ht1:e4≠a9) :
  ∀ (L:ℕ) (J:List (List Bool)) (av:Finset ℕ),(∀ w ∈ J,w.length=L)->J.length=e6 ->
   (∀ i,f2 a9 av (e2 J i))->∀ o,e2 (C4 gs J) o=e4 ->
   f4 (c8 a9) (d7 a9) e4 gs.length (n9 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Rg hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 hw0]
  have hN':(J.map (fun w=>step w g)).length=e6:=by simp [hN]
  have hnc_le:n9 gs ≤ n9 (g::gs):=by
   unfold n9;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hnot,a,ha,hz⟩
  . have hinv':∀ i,f2 a9 av (e2 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [O6 hl g hi];exact hinv i
    exact Or.inl (u3 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) hnc_le)
  . have hinv':∀ i,f2 a9 (insert z av) (e2 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [O6 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     u3 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) hnc_le⟩)
  . have hinv':∀ i,f2 a9 (insert z av) (e2 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [O6 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:n9 (g::gs)=n9 gs+1:=by
     unfold n9;rw [List.filter_cons,if_pos (by simp [Bd,hnot])];simp
    have hsub:n9 (g::gs) - 1=n9 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     hsub.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Sr:q6.length=e6:=by decide +kernel
lemma Bc:∀ w ∈ q6,w.length=12:=by decide +kernel
lemma B6:e4≠0/\e4≠a9/\e4&&&a9=e4:=by decide +kernel
lemma Sa:(List.range 12).all (fun i =>
 let x:=e2 q6 i
 Nat.beq x 0||Nat.beq x a9||(V.map (fun u=>Nat.land u a9)).contains x)=true:=by decide +kernel
lemma Rz:r3 (Ax.map (fun p=>(7429580793:ℕ).testBit (6*p.1.val+p.2.val)))=e4:=by decide +kernel
def r8 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Qb (i j w k:Nat) :
  (r8 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [r8]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [r8,if_pos h] using h
   . simp only [r8,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [r8,if_pos h] using h.symm
   . simp only [r8,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold r8
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def g7:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>r8 i j (g7 xs w)
def N3:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (N3 xs)
theorem B3 (xs:List (Nat×Nat)) (w k:Nat) :
  (g7 xs w).testBit k=w.testBit (N3 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Qb i j _ k).trans (ih _)
theorem Pz (xs:List (Nat×Nat)):Function.Injective (g7 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(N3 xs).surjective k
 simpa only [B3] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Py (xs:List (Nat×Nat)) (a b:Nat) :
  g7 xs (a&&&b)=g7 xs a&&&g7 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [B3,Nat.testBit_land]
theorem Qh (xs:List (Nat×Nat)) (a b:Nat) :
  g7 xs (a|||b)=g7 xs a|||g7 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [B3,Nat.testBit_lor]
theorem Qa (xs:List (Nat×Nat)) (a b:Nat) :
  g7 xs (a^^^b)=g7 xs a^^^g7 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [B3,Nat.testBit_xor]
theorem Pt (xs:List (Nat×Nat)):g7 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [B3]
theorem Pg (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  f4 (c8 m) (d7 m) g k nu s ->
  f4 (c8 (g7 xs m)) (d7 (g7 xs m))
   (g7 xs g) k nu (s.image (g7 xs)):=by
 let f:=g7 xs
 have fi:Function.Injective f:=Pz xs
 have z0:f 0=0:=Pt xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Py xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Qh xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hpos,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Qa xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def f8 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def X (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ f4 (c8 M) (d7 M) (e4&&&M) k 1 (f8 M A)
def t1:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::t1 xs (am/2) else t1 xs (am/2)
def B (am:ℕ):List ℕ:=t1 V am
theorem Pv {M k:ℕ} (h:a5 M k):X M V k:=h
theorem Z7 {M k:ℕ} (h:X M V k):a5 M k:=h
theorem Ro {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):f8 M A ⊆ f8 M A':=by
 intro x hx
 simp only [f8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem Y5 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':X M A' k):X M A k :=
 fun hb=>h' (w8 hb (Ro h))
theorem Pm {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':X M A' k):X M A k :=
 Y5 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem H2 (L:List ℕ):∀ (am a:ℕ),a ∈ t1 L am->a ∈ L:=by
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
theorem Ou (am:ℕ) {M k:ℕ} (h:a5 M k):X M (B am) k :=
 Y5 (fun a ha=>H2 V am a ha) h
def a1 (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K->S ⊆ f8 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ g9 (c8 M) (d7 M) (e4&&&M) 1 0 zs S
theorem M2 {M K:ℕ} {A:List ℕ} (h:a1 M A K []) :
  X M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Qg hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem Qn (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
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
   simp only [f8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def C5 (M:ℕ) (req:List ℕ) (l:List J):Bool :=
 req.all (fun r=>(l.map J.tt).contains (Nat.land r M))
def g3 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List J :=
 let pairs:=n1 M target (List.range e6)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (m7 raw []).map (A6 pairs lanes)
def p9 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List J)
  (A:List ℕ):Bool :=
 let pairs:=n1 M target (List.range e6)
 Nat.beq (Nat.land M a9) M &&
 Nat.beq target (Nat.land e4 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f6 lanes.length) &&
 Nat.beq binit (f9 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e4 p.1) 0&&!Nat.beq (Nat.land e4 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K)) &&
 decide (inpw.map J.tt).Nodup &&
 inpw.all (x7 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map J.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def a3 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=n1 M target (List.range e6)
 Nat.beq (Nat.land M a9) M &&
 Nat.beq target (Nat.land e4 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f6 lanes.length) &&
 Nat.beq binit (f9 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e4 p.1) 0&&!Nat.beq (Nat.land e4 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K))
theorem Qj (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List J)
  (A:List ℕ) :
  p9 M target ngoal m60 guard binit K lanes inpw A =
   (a3 M target ngoal m60 guard binit K lanes &&
   decide (inpw.map J.tt).Nodup &&
   inpw.all (x7 M (n1 M target (List.range e6)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map J.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem Ak:∀ (xs acc:List ℕ) (y:ℕ),y ∈ m7 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [m7]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [m7,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [m7,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Qk:∀ (xs acc:List ℕ),acc.Nodup->(m7 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [m7];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [m7,if_pos hc];exact ih acc h
  . rw [m7,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Tq (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(A6 pairs lanes w).tt=w:=rfl
theorem Rh (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (A6 pairs lanes)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Tq]
theorem Aq (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (g3 M target lanes A).map J.tt =
   m7 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Rh _ _ _
theorem Rf {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  x7 M pairs lanes (A6 pairs lanes y)=true:=by
 unfold x7 A6
 simp only [hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem Ao {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:J}
  (hw:w ∈ g3 M target lanes A) :
  ∃ x ∈ A,w=A6 (n1 M target (List.range e6)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [g3,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(Ak _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem N2 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a3 M target ngoal m60 guard binit K lanes=true) :
  p9 M target ngoal m60 guard binit K lanes (g3 M target lanes A) A=true:=by
 rw [Qj,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Aq];exact Qk _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=Ao hw
   exact Rf (by rw [f1,f1,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((g3 M target lanes A).map J.tt).contains (Nat.land x M))=true
   rw [Aq]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (Ak _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=Ao hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Rp ha hl
theorem Pu {M K:ℕ} {A req req':List ℕ}
  (hsub:req'.all (fun r=>req.contains r)=true) (h:a1 M A K req'):a1 M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp hsub r hr))) hpor
theorem Oo {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:X M A K) :
  a1 M A K req:=by
 intro zs S hle hS _ hpor
 exact h (w8 (H4 (Y2 (i2 hpor)) hle (le_refl 1)) hS)
theorem Aj {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A req:List ℕ}
  (hchk:p9 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>C5 M req l&&p3 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length ≤ K->¬ g9 (c8 M) (d7 M) target 1 0 zs (l.map J.tt).toFinset) :
  a1 M A K req:=by
 unfold p9 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f1,n3,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=n1 M target (List.range e6)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=N4 M target (List.range e6)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f4 (c8 p.1) (d7 p.1) (target&&&p.1) (p.2 - 1) 1 (f8 p.1 A):=by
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
 have hl_nd:(l.map J.tt).Nodup:=by
  have hsubl:(l.map J.tt).Sublist (inpw.map J.tt):=List.Sublist.map J.tt List.filter_sublist
  exact hnd_inpw.sublist hsubl
 have hwf_l:∀ w ∈ l,c7 M pairs lanes w:=fun w hw =>
  H7 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map J.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [f8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':g9 (c8 M) (d7 M) target 1 0 zs (l.map J.tt).toFinset:=hl_fs ▸ hpor
 have htr':=i2 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=k3 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=G7 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=C2 hwf_l (by omega)
 have hsub_bi:=h8 lanes.length (f9 K lanes) (d3 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:j9 (fun M'=>f8 M' A) lanes K 1 (binit - d3 l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,f8 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
  exact B7 (avM_fn:=fun M'=>f8 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=w6 hpairs hwf_l htr'
    rw [hl,u8] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < e6,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < e6
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,r9] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < e6,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < e6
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
         rw [Nat.testBit_land,r9] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,N0,C1,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:p3 m60 guard binit K l=true:=by
  unfold p3
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,f1]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact w6 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact B4 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact M6 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:C5 M req l=true:=by
  simp only [C5,List.all_eq_true,f1,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>C5 M req l&&p3 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
theorem Ph {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A:List ℕ}
  (hchk:p9 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (hSingle:p3 m60 guard binit K inpw=true ->
   !f5 M target ngoal m60 guard K true 0 (Nat.sub binit (d3 inpw)) inpw=true) :
  a1 M A K A:=by
 unfold p9 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f1,n3,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=n1 M target (List.range e6)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=N4 M target (List.range e6)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f4 (c8 p.1) (d7 p.1) (target&&&p.1) (p.2 - 1) 1 (f8 p.1 A):=by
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
 have hwf_l:∀ w ∈ inpw,c7 M pairs lanes w:=fun w hw=>H7 (hwf_inpw w hw)
 have hl_fs:(inpw.map J.tt).toFinset=S:=by
  rw [← hl_eq]
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [f8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':g9 (c8 M) (d7 M) target 1 0 zs (inpw.map J.tt).toFinset:=hl_fs ▸ hpor
 have htr':=i2 hpor'
 have hcard_l:inpw.length ≤ K+1:=by
  have:=k3 htr'
  rw [List.toFinset_card_of_nodup hnd_inpw,List.length_map] at this;omega
 have hbi:=G7 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=C2 hwf_l (by omega)
 have hsub_bi:=h8 lanes.length (f9 K lanes) (d3 inpw) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:j9 (fun M'=>f8 M' A) lanes K 1 (binit - d3 inpw) inpw:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,f8 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
  exact B7 (avM_fn:=fun M'=>f8 M' A) hL_props hnd_inpw hwf_l hinv_l htr' hzs_le
 have hne:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=w6 hpairs hwf_l htr'
    rw [hl,u8] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < e6,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < e6
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,r9] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < e6,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < e6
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
         rw [Nat.testBit_land,r9] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,N0,C1,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:p3 m60 guard binit K inpw=true:=by
  unfold p3
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,f1]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq inpw.length (K+1)
    . simp only [Bool.not_false];exact w6 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact B4 hpairs hnd_inpw hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact M6 hpairs hnd_inpw hwf_l htr' hzs_le h
    . rfl
 have h1:=Ac (avM_fn:=fun M'=>f8 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - d3 inpw) zs inpw hnd_inpw hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=hSingle hok
 change !f5 M target ngoal m60 guard K true 0 (binit - d3 inpw) inpw=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem M5 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (hRoot:([⟨0,Nat.sub binit (d3 (g3 M target lanes A)),g3 M target lanes A⟩]:List e7).all
   (fun s=>!f5 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a1 M A K A :=
 Ph (N2 hchk) hL (fun _=>by simpa using hRoot)
theorem Pj {K m:ℕ}
  (hprop:V.all (fun x=>(Nat.land x a9==x)&&(x != 0)&&(x != a9))=true)
  (h:a1 a9 (B m) K (B m)) (zs:List ℕ) (hk:zs.length ≤ K) :
  ¬ g9 (c8 a9) (d7 a9) e4 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a9=x/\x≠0/\x≠a9:=by
  have hp:=List.all_eq_true.mp hprop x (H2 V m x hx)
  simpa [Bool.and_eq_true,f1,and_assoc] using hp
 have ht:e4&&&a9=e4:=B6.2.2
 rw [← ht]
 apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
theorem a2 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':X M A' k):X M A k:=Pm h h'
theorem Y (am:ℕ) {M k:ℕ} (h:a5 M k):X M (B am) k:=Ou am h
theorem Z {M k:ℕ} (h:a5 M k):X M V k:=h
theorem a7 {M k:ℕ} (h:X M V k):a5 M k:=h
theorem b9 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:a1 M A' K req) (h2:a1 M A K (w::req)):a1 M A K req:=Qn w hA h1 h2
theorem b8 {M K:ℕ} {A req req':List ℕ} (hsub:req'.all (fun r=>req.contains r)=true) (h:a1 M A K req'):a1 M A K req:=Pu hsub h
theorem P8 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:X M A K):a1 M A K req:=Oo req h
theorem g0 {M K:ℕ} {A:List ℕ} (h:a1 M A K []):X M A K:=M2 h
theorem m2 {a b:Bool} (h:(a&&b)=true):a=true:=(Bool.and_eq_true a b ▸ h).1
theorem m3 {a b:Bool} (h:(a&&b)=true):b=true:=(Bool.and_eq_true a b ▸ h).2
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=m2 (m2 (m2 h))
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=m3 (m2 (m2 h))
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=m3 (m2 h)
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=m3 h
def I4 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>Nat.land a M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
lemma Y0 {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ I4 M A<->x ∈ f8 M A:=by
 simp only [I4,f8,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,f1]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def O (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::O (n/4096)
def N (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (g7 xs M) M' &&
 Nat.beq (g7 xs (Nat.land e4 M)) (Nat.land e4 M') &&
 (I4 M A).all (fun x=>(I4 M' A').contains (g7 xs x))
theorem U {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (hchk:N xs M M' A A'=true)
  (h:X M' A' k):X M A k:=by
 unfold N at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,f1,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12⟩:=hchk
 intro hb
 have hb':=Pg xs M (e4&&&M) k 1 (f8 M A) hb
 rw [hM,hT] at hb'
 apply h
 apply w8 hb'
 intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
 exact Y0.mp (h12 x (Y0.mpr hx))
lemma N1:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(t1 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,hnd=>by
  rw [List.nodup_cons] at hnd
  unfold t1
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun hmem=>hnd.1 (H2 xs (m/2) x hmem),N1 xs (m/2) hnd.2⟩
  . exact N1 xs (m/2) hnd.2
def d5 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 Nat.beq (Nat.land M_sub a9) M_sub &&
 !Nat.beq (Nat.land e4 M_sub) 0 &&
 !Nat.beq (Nat.land e4 M_sub) M_sub &&
 Nat.ble K ((A.filter (fun u=>d4 M_sub u)).length+K_sub)
theorem d8 {M_sub K_sub K m:ℕ}
  (hprop:V.all (fun x=>(Nat.land x a9==x)&&(x != 0)&&(x != a9))=true)
  (hnd:V.Nodup)
  (hKill:d5 M_sub K_sub K (B m)=true)
  (hL:X M_sub (B m) K_sub) :
  a1 a9 (B m) K (B m):=by
 unfold d5 at hKill
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f1] at hKill
 obtain ⟨⟨⟨hM_sub,ht0_b⟩,ht1_b⟩,hlen_ge⟩:=hKill
 have ht0:e4&&&M_sub≠0:=fun h=>by simp [h] at ht0_b
 have ht1:e4&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:e4&&&a9=e4:=B6.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a9=x/\x≠0/\x≠a9:=by
  have hp:=List.all_eq_true.mp hprop x (H2 V m x hx)
  simpa [Bool.and_eq_true,f1,and_assoc] using hp
 intro zs S hzs_le hS_sub hreq hpor
 rw [ht] at hpor
 have hS_eq:S=(B m).toFinset:=by
  ext x
  constructor
  . intro hx
    have hav:=hS_sub hx
    simp only [f8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hav
    rcases hav with ⟨⟨u,hu,rfl⟩,_,_⟩
    rw [(valid hu).1];exact List.mem_toFinset.mpr hu
  . intro hx
    have hu:=List.mem_toFinset.mp hx
    have hr:=hreq x hu
    rwa [(valid hu).1] at hr
 subst hS_eq
 have htr:=i2 hpor
 have hav_fs:∀ t ∈ (B m).toFinset,f2 M_sub (f8 M_sub (B m)) (t&&&M_sub):=by
  intro t ht_in
  have hu:=List.mem_toFinset.mp ht_in
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,hbm⟩:=Y1 hM_sub ht0 ht1 zs 1 (B m).toFinset (f8 M_sub (B m)) htr hav_fs
 have hnd_m:(B m).Nodup:=N1 V m hnd
 have hflt_eq:((B m).toFinset.filter (fun w=>d4 M_sub w=true)) =
   ((B m).filter (fun w=>d4 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>d4 M_sub w=true)).card =
   ((B m).filter (fun w=>d4 M_sub w)).length:=by
  rw [hflt_eq,List.toFinset_card_of_nodup (hnd_m.filter _)]
 have hmc_le_k:mc ≤ K_sub:=by omega
 exact hL (H4 hbm hmc_le_k (le_refl 1))
def x0 (m60 guard K:ℕ) (req:List ℕ) (M:ℕ) :
  List J->List ℕ->ℕ->ℕ->ℕ->List J->List e7
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List e7) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List e7) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (q2 m60 l) (Nat.beq len K))
       (Nat.beq (b2 false l) m60)
       (Nat.beq len (K+1))))
    (!acc.isEmpty&&Nat.beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List e7) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List e7)
       (Bool.rec (motive:=fun _=>List e7) []
        (x0 m60 guard K req M ws sufsTl len pz cut1 acc)
        (Nat.beq (Nat.lor cut1 suf) m60))
       []
       (req.any (fun r=>Nat.beq (Nat.land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List e7) []
       (u0 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List e7) []
         (u0 (Nat.lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List e7) []
           (x0 m60 guard K req M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (Nat.beq (Nat.lor cut1' suf) m60))
         (Nat.beq (Nat.land pz' guard) guard))
       (Nat.ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def l3 (m60 guard binit K:ℕ) (req:List ℕ) (M:ℕ) (inpw:List J):List e7 :=
 x0 m60 guard K req M inpw (x8 true inpw) 0 binit 0 []
lemma Rc (l1 l2:List J):d3 (l1++l2)=d3 l1+d3 l2:=by
 induction l1 with
 | nil=>simp [d3]
 | cons w ws ih=>change w.c+d3 (ws++l2)=(w.c+d3 ws)+d3 l2;omega
lemma Rm {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c7 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,k8,k7]
 have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma M3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List J} (hwf:∀ w ∈ ws,c7 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r) :
  (b2 d ws).testBit r=false:=by
 rw [p8]
 simp only [List.any_eq_false]
 intro w hw
 have h1:=Rm (hwf w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(hwf w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma Y4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (hwf:∀ w ∈ ws,c7 M pairs lanes w) (h:b2 false ws=2^pairs.length - 1) :
  b2 true ws=2^pairs.length - 1:=by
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
   rw [M3 hwf r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma X8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List J} (hsub:l2.Sublist ws)
  (hwf1:∀ w ∈ l1,c7 M pairs lanes w) (hwfw:∀ w ∈ ws,c7 M pairs lanes w)
  (hfull:b2 true (l1++l2)=2^pairs.length - 1) :
  Nat.lor (b2 true l1) (b2 true ws)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 change ((b2 true l1)|||(b2 true ws)).testBit r=_
 rw [Nat.testBit_lor]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) hfull
   rw [hm,H3,Nat.testBit_lor,Bool.or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [p8,List.any_eq_true] at h2
     obtain ⟨w,hw,hwr⟩:=h2
     have hws:(b2 true ws).testBit r=true:=by
      rw [p8,List.any_eq_true]
      exact ⟨w,hsub.subset hw,hwr⟩
     rw [hws,Bool.or_true]
 . have hge:pairs.length ≤ r:=by omega
   rw [M3 hwf1 r hge,M3 hwfw r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma Pq {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K)
  {p q:List J} (hwf_p:∀ w ∈ p,c7 M pairs lanes w) (hwf_q:∀ w ∈ q,c7 M pairs lanes w)
  (hlen:(p++q).length ≤ K+1)
  (hg:(f9 K lanes - d3 (p++q))&&&f6 lanes.length=f6 lanes.length) :
  (f9 K lanes - d3 p)&&&f6 lanes.length=f6 lanes.length:=by
 have hbi:=G7 K lanes (by omega)
  (fun r hr=>⟨(hL_bnd r hr).1,by have:=(hL_bnd r hr).2;omega⟩)
 have hwf_pq:∀ w ∈ p++q,c7 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact hwf_p w hp
  . exact hwf_q w hq
 have hsc_pq:=C2 hwf_pq (by omega)
 have hsc_p:=C2 hwf_p (by simp at hlen;omega)
 have hsub_pq:=h8 lanes.length (f9 K lanes) (d3 (p++q)) hbi.1 hsc_pq.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_pq.2 idx hidx).1];have:=(hsc_pq.2 idx hidx).2;omega)
 have hsub_p:=h8 lanes.length (f9 K lanes) (d3 p) hbi.1 hsc_p.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_p.2 idx hidx).1];have:=(hsc_p.2 idx hidx).2;simp at hlen;omega)
 rw [r4 lanes.length _ hsub_pq.1] at hg
 rw [r4 lanes.length _ hsub_p.1]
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
lemma X9 {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K) :
  ∀ (ws acc l2:List J),
   l2.Sublist ws ->
   ((acc.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,c7 M pairs lanes w) ->
   C5 M req (acc.reverse++l2)=true ->
   p3 (2^pairs.length - 1) (f6 lanes.length) (f9 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,f9 K lanes - d3 (acc.reverse++l2),acc.reverse++l2⟩:e7) ∈
    x0 (2^pairs.length - 1) (f6 lanes.length) K req M ws (x8 true ws)
     acc.length (f9 K lanes - d3 acc.reverse) (b2 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 hsub _ hwf _ hok
  cases hsub
  simp only [List.append_nil] at hwf hok ⊢
  unfold p3 at hok
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,f1] at hok
  obtain ⟨⟨⟨⟨hne,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=hok
  have hacc_ne:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at hne
   | cons _ _=>rfl
  have hcut1:b2 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Y4 hwf hnc
  unfold x0
  have hcond1:(!acc.isEmpty&&Nat.beq (b2 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [hacc_ne,hcut1]
  have hcond2:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (q2 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
    (Nat.beq (b2 false acc.reverse) (2^pairs.length - 1))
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
  change (⟨0,f9 K lanes - d3 acc.reverse,acc.reverse⟩:e7) ∈
   Bool.rec (motive:=fun _=>List e7) [] [⟨0,f9 K lanes - d3 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (q2 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
     (Nat.beq (b2 false acc.reverse) (2^pairs.length - 1))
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
  unfold p3 at hok_u
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,f1] at hok_u
  have hcut_full:b2 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Y4 hwf_l hnc
  rw [Ra true (w::ws)]
  unfold x0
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
   have hsuf_ok:Nat.lor (b2 true acc.reverse) (b2 true ws)=2^pairs.length - 1 :=
    X8 hsub' hwf_acc hwf_ws hcut_full
   simp only [hnot_req,hsuf_ok,Nat.beq_refl,e1,Bool.false_eq_true,↓reduceIte]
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
    rw [List.reverse_cons,Rc];change d3 acc.reverse+(w.c+0)=_;omega
   have hpz_eq:Nat.sub (f9 K lanes - d3 acc.reverse) w.c =
     f9 K lanes - d3 (w::acc).reverse:=by
    rw [hsum_w];exact Nat.sub_sub _ _ _
   have hwf_wacc:∀ x ∈ (w::acc).reverse,c7 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact hwf_acc x ha
    . exact hwf_w
   have hwf_l2':∀ x ∈ l2',c7 M pairs lanes x:=fun x hx=>hwf_ws x (hsub'.subset hx)
   have hgd_pref:(f9 K lanes - d3 (w::acc).reverse)&&&f6 lanes.length =
     f6 lanes.length:=by
    apply Pq hK15 hL_bnd hwf_wacc hwf_l2'
    . rw [happ];exact hok_u.1.1.1.2
    . rw [happ];exact hok_u.1.1.2
   have hcut1_eq:Nat.lor (b2 true acc.reverse) w.s1=b2 true (w::acc).reverse:=by
    rw [List.reverse_cons,H3]
    change (b2 true acc.reverse)|||w.s1=(b2 true acc.reverse)|||(w.s1|||0)
    simp
   have hsuf_ok:Nat.lor (b2 true (w::acc).reverse) (b2 true ws)=2^pairs.length - 1:=by
    apply X8 hsub' hwf_wacc hwf_ws
    rw [happ];exact hcut_full
   simp only [hlen_succ,e1,↓reduceIte,t4,hpz_eq,f1,hgd_pref,Nat.beq_refl,hcut1_eq,hsuf_ok]
   have hnd':(((w::acc).reverse++ws).map J.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using hnd
   have hwf':∀ x ∈ (w::acc).reverse++ws,c7 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using hwf
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [happ];exact hreq) (by rw [happ];exact hok)
   simpa [happ] using hres
theorem Qi {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A req:List ℕ}
  (hchk:p9 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (hRoots:(l3 m60 guard binit K req M inpw).all
   (fun s=>!f5 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a1 M A K req:=by
 have hchk0:=hchk
 unfold p9 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f1,n3,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=n1 M target (List.range e6)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=N4 M target (List.range e6)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f4 (c8 p.1) (d7 p.1) (target&&&p.1) (p.2 - 1) 1 (f8 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e4&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=fun p hp=>⟨(hL_chk p hp).1.2,(hL_chk p hp).2⟩
 have hwf_all:∀ w ∈ inpw,c7 M pairs lanes w:=fun w hw=>H7 (hwf_inpw w hw)
 apply Aj hchk0 hL
 intro l hl zs hzs_le hpor'
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist inpw:=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,binit - d3 l,l⟩:e7) ∈ l3 m60 guard binit K req M inpw:=by
  unfold l3
  rw [hm60,hguard,hbinit]
  have h1:=X9 hK15 hL_bnd inpw [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,hguard,hbinit] using hok_l)
  simpa [d3,b2] using h1
 have hwf_l:∀ w ∈ l,c7 M pairs lanes w:=fun w hw=>hwf_all w (hl_sub.subset hw)
 have hl_nd:(l.map J.tt).Nodup:=hnd_inpw.sublist (hl_sub.map J.tt)
 have htr':=i2 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=k3 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=G7 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=C2 hwf_l (by omega)
 have hsub_bi:=h8 lanes.length (f9 K lanes) (d3 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:j9 (fun M'=>f8 M' A) lanes K 1 (binit - d3 l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,f8 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
 have h1:=Ac (avM_fn:=fun M'=>f8 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - d3 l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨0,binit - d3 l,l⟩ hmem_gen
 change !f5 M target ngoal m60 guard K true 0 (binit - d3 l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem b4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (hRoots:(l3 m60 guard binit K req M (g3 M target lanes A)).all
   (fun s=>!f5 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a1 M A K req :=
 Qi (N2 hchk) hL hRoots
theorem d0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (hRoots:(l3 m60 guard binit K [] M (g3 M target lanes A)).all
   (fun s=>!f5 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  X M A K :=
 M2 (b4 hchk hL hRoots)
theorem h9 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,a5 p.1 (p.2 - 1))
  (hRoots:(l3 m60 guard binit K [] M (g3 M target lanes V)).all
   (fun s=>!f5 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a5 M K :=
 Z7 (d0 hchk (fun p hp=>Pv (hL p hp)) hRoots)
abbrev u9 (cell target ngoal m60 guard k:ℕ) (s:e7):Bool :=
 !f5 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev I3 (cell target ngoal m60 guard k:ℕ) (q:Bool×e7):Bool :=
 !f5 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a6 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (l3 M60 GD BI K req M (g3 M T L A)).all (u9 M T NG M60 GD K)
theorem Qy {K m60 ngoal:ℕ} {masks:List ℕ}
  (hchk:a3 a9 e4 ngoal m60 0 0 K []=true)
  (hprop:V.all (fun x=>(Nat.land x a9==x)&&(x != 0)&&(x != a9))=true)
  (hcov:(l3 m60 0 0 K [] a9 (g3 a9 e4 [] V)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀ m ∈ masks,a1 a9 (B m) K (B m)) :
  a5 a9 K:=by
 have hchkA:=N2 (A:=V) hchk
 have hchk0:=hchkA
 unfold p9 at hchkA
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f1,n3,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=n1 a9 e4 (List.range e6)
 have hwf_all:∀ w ∈ g3 a9 e4 [] V,c7 a9 pairs [] w :=
  fun w hw=>H7 (hwf_inpw w hw)
 apply Z7
 apply M2
 apply Aj hchk0 a4
 intro l hl zs hz hp
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist (g3 a9 e4 [] V):=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,0 - d3 l,l⟩:e7) ∈
   l3 m60 0 0 K [] a9 (g3 a9 e4 [] V):=by
  unfold l3
  have h1:=X9 (lanes:=[]) hK15 (fun _ h=>by cases h)
   (g3 a9 e4 [] V) [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,f6,f9] using hok_l)
  rw [hm60]
  simpa [d3,b2,f6,f9] using h1
 have h:=List.all_eq_true.mp hcov ⟨0,0 - d3 l,l⟩ hmem_gen
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Pj hprop (every m hm) zs hz hp
abbrev ac:=[(46903593664,10),(732695275,10),(49085156205,11),(50478189551,11),(11998593024,7),(14180155405,8),(255590415,8),(16357785615,8),(14176747533,6),(40349204517,6),(11995709451,6),(42540468672,9),(42530245095,10),(664537575,9),(42540466215,10),(3222012096,5),(14180155392,6),(51118272,5),(46182173419,9),(46892321515,9),(698613760,5),(587204800,5),(3221225667,5),(50331843,5),(5370019845,5),(42540466176,8),(16361718735,11),(46903590955,10),(16361717775,11)]
abbrev ad:=[(42540466215,10),(42530245095,10)]
abbrev ae:=[(38168168675,9),(38177343680,9)]
abbrev af:=[(53435636800,8)]
abbrev ag:=[(654313959,9)]
abbrev ah:=B 3967
abbrev ai:=B 4031
abbrev aj:=B 4093
abbrev ak:=B 4091
abbrev al:=B 2047
abbrev an:=B 3071
abbrev ao:=B 4079
abbrev ap:=B 3839
abbrev aq:=B 4087
abbrev ar:=B 4063
abbrev au:=B 3039
abbrev aw:=B 3583
abbrev ax:=B 2031
abbrev ay:=B 4094
abbrev az:=B 3835
abbrev aF:=B 2039
abbrev aN:=B 3963
abbrev bc:=B 3965
abbrev bd:=B 3567
abbrev be:=B 3951
abbrev bf:=B 3551
abbrev bg:=B 4027
abbrev bh:=B 3579
abbrev bi:=B 3935
abbrev bj:=B 3959
abbrev bk:=B 3067
abbrev bl:=B 4029
abbrev bn:=B 4023
abbrev bo:=B 4015
abbrev bp:=B 3999
abbrev bq:=B 3966
abbrev br:=B 3070
abbrev bs:=B 3069
abbrev bt:=B 3063
abbrev bu:=B 3055
abbrev bv:=0xffffffffffffffffffffffff
abbrev bw:=1056964608
abbrev bx:=1090785345
abbrev bz:=34905131040
abbrev bL:=16515072
abbrev bR:=2181570690
abbrev ca:=67645734912
abbrev cb:=0x7fffffffffffffff
abbrev cc:=4363141380
abbrev cd:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ce:=0xffffffffffffffffffffffffffffffffff
abbrev cf:=0xfffffffffffffffffffff
abbrev cg:=46903593664
abbrev ch:=0x20820820820820820820820820820
abbrev ci:=20719861779
abbrev cj:=17452565520
abbrev ck:=59978550775
abbrev cl:=0xfffffffffffffff
abbrev cm:=46903593707
abbrev cn:=42540468711
abbrev co:=20719862995
abbrev cp:=19327354002
abbrev cq:=58888031670
abbrev cr:=51266718656
abbrev cs:=8726282760
abbrev ct:=937393655
abbrev cu:=11998593035
abbrev cv:=258048
abbrev cw:=0xffffffffffffffff
abbrev cx:=0x20820820820820820820820
abbrev cy:=255651855
abbrev cz:=0x820820820820820820
abbrev da:=0x20820820820820
abbrev db:=920350134
abbrev dc:=920350080
abbrev dd:=27924103194
abbrev de:=16361717775
abbrev df:=318767123
abbrev dg:=732695275
abbrev dh:=0x20820820820820820820
abbrev di:=0x35f34742240a31e3063e13c946344b3a0388
abbrev dj:=0x7ffffffffffffffffffffff
abbrev dk:=0x7ffffffff
abbrev dl:=0x20820820820820820820820820820820820820820820820820
abbrev dm:=596379840
abbrev dn:=49404370990
abbrev dp:=937393600
abbrev dq:=0x20820820820820820820820820
abbrev dr:=55616474355
abbrev ds:=29451091995
abbrev dt:=52697237510
abbrev du:=44042815490
abbrev dv:=35517892614
abbrev dw:=11998593728
abbrev dx:=0x820820820820820
abbrev dy:=0xc02463cc6d255885e08120738d69351981f716757
abbrev dz:=0x8181f20738d51969359c0c085e2463cc5586d25dd
abbrev ea:=0x820820820820
abbrev eb:=732871403
abbrev ec:=44109924352
abbrev ed:=44042815488
abbrev ee:=7281313265
abbrev ef:=7022576097
abbrev eg:=2860778217
abbrev eh:=852911601
abbrev ei:=855850227
abbrev ej:=7156794304
abbrev ek:=2860778176
abbrev el:=53687094450
abbrev em:=45108166698
abbrev en:=45097328682
abbrev eo:=40349206848
abbrev ep:=38168166435
abbrev er:=27924104858
abbrev es:=20401094675
abbrev et:=11998593024
abbrev eu:=0x820820820820820820820820820
abbrev ev:=374956032
abbrev ew:=102260736
abbrev ex:=0x218a19279e79e78e39e69e28e28e69a69249258618a2
abbrev ey:=0x20820820820820820820820820820820820820820820
abbrev ez:=84482054
abbrev fa:=55616679987
abbrev fb:=51266718703
abbrev fc:=49404185518
abbrev fd:=19327426578
abbrev fe:=0x7fffffffffffff
abbrev ff:=0x64d1448e22ca75045c5d60c085e2466cc3d85521438e12c944f75b5d568e
abbrev fg:=0x2c145f1478cd7595d328442218031e1438e12c944f75b5d52c54632023a0
abbrev fh:=54525955250
abbrev fj:=42530245095
abbrev fk:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev fl:=0x3fffffffffffffffffffffffffffffffffffff
abbrev fm:=53687299250
abbrev fo:=11998593739
abbrev fp:=0xffffffffffff
abbrev fq:=0x34764d40a7101408de44674c2d85d21438e17492cf45b5d538868e
abbrev fr:=119304199
abbrev fs:=0xfffff
abbrev ft:=0xc486224a3d06dc5560c085e2463cc6d8552
abbrev fu:=0x820820820820820820820
abbrev fv:=0x20820820
abbrev fw:=1863680
abbrev fx:=52630198272
abbrev fy:=23991420310
abbrev fz:=0x2c11df28718d2592131442e214a0100dc0965c021e08648c5585128c31612c920f15b8154450a35cb51121d3972023a051a
abbrev ga:=0x20820820820
abbrev gb:=906194358
abbrev gc:=852649392
abbrev gf:=698616384
abbrev gg:=255651840
abbrev gh:=0x68181f38750d2190936047a230a49019c0167408de4465cc2d815220382150908f39b69544544b7515dd38238868e51a
abbrev gi:=0x64070674c6d269869e4c15875cd5535196df54210814e0d455a0e05c340944f45515b7615842d02d62dc2e28d1757
abbrev gj:=0x2c121f18718d2992531440a200a2d015c0d68c081e80620c0988524433a120980f2db8157456a308b691097520388
abbrev gk:=620759397
abbrev gl:=64356331579
abbrev gm:=37580966115
abbrev gn:=0x20820820820820820
abbrev gp:=169107465
abbrev gq:=12483
abbrev gr:=62292467770
abbrev gu:=55616683251
abbrev gv:=51606718470
abbrev gw:=45108169344
abbrev gx:=41439723558
abbrev gy:=28360310810
abbrev gz:=23628087318
abbrev ia:=19629342738
abbrev ib:=11995710155
abbrev ic:=11814043659
abbrev ie:=10737418890
abbrev ig:=0xfffffffff
abbrev ii:=0x820820820
abbrev ij:=0x2c121f28718d2992537446a270a6106d614009e74614c2d80d28c382168908f21b8154453a3097520
abbrev ik:=7429580793
abbrev il:=67700742
abbrev im:=0x820820
abbrev io:=0x4c165f4c74cd5046a208a21081c39648061e48648c38382150908f69b2152056a338b51181d097
abbrev ip:=852911552
abbrev iq:=698613760
abbrev ir:=687868480
abbrev it:=604129536
abbrev iu:=587204800
abbrev iv:=562300992
abbrev iw:=0x18125f28720d2992d36046e270a6907560de60608c1526c980f8d508582368b39121d39750e
abbrev ix:=9683075074
abbrev iy:=7281313200
abbrev iz:=61289895942
abbrev ja:=49085156160
abbrev jb:=46903590955
abbrev jc:=44722031168
abbrev jd:=40349204480
abbrev je:=37590141120
abbrev jf:=36507361314
abbrev jg:=15445690
abbrev jh:=11995709451
abbrev ji:=0xffffffff
abbrev jj:=0x88111f28740d71959380009e20638c69851208382120938f69b5158050a320b39169d517
abbrev jk:=0x78101f18730d4996138040a220a39051c69608382120938f69b5158050a320b39151d697
abbrev jl:=0x64764d70a71060660c6c96cf74b75168868e
abbrev jm:=0x64764d1448e274a2d045c5d61408de44674c2d85d21438e12c944f75b5d574b75168868e
abbrev jn:=0x60149f78718d0193136c456284a2500dc3d631e4863e15497455e35cb5d168252050850e
abbrev jo:=0x2c145f1478cd5d975328442259c2403de0c684c5586d21438e12c944f75b5d52023a051a
abbrev jp:=0x1448e22ca45075c5d61438e12c944f75b5d5
abbrev jq:=6922266
abbrev jr:=681576960
abbrev js:=647498112
abbrev jt:=637536678
abbrev ju:=570427554
abbrev jv:=187432971
abbrev jw:=0xffffffffffffff
abbrev jx:=0x1f8a28a28a28e38e38e38e3
abbrev jy:=86544390
abbrev jz:=84482048
abbrev ka:=10750528
abbrev kb:=0x60149f18700d3197933047a218a61001c49649e6c35616cf7455e375168252068e
abbrev kc:=872631552
abbrev kd:=852649344
abbrev ke:=587204835
abbrev kf:=579340416
abbrev kg:=55616683200
abbrev kh:=53687296050
abbrev kk:=53435636849
abbrev kl:=52630128642
abbrev km:=42952327174
abbrev kn:=38168168675
abbrev ko:=37077647394
abbrev kp:=25772425218
abbrev kq:=25087967232
abbrev kr:=23991418902
abbrev ks:=18270388226
abbrev kt:=15036055566
abbrev ku:=11814043648
abbrev kv:=0x5005865cc4d855e68170774d6df10814e0e014340944f5d575b4612d02e28d1
abbrev kw:=1863687
abbrev kx:=0x64d0047a218a61031c4966cf75168e
abbrev ky:=905973174
abbrev kz:=7635468288
abbrev la:=713433833
abbrev lc:=6452043816
abbrev ld:=306782208
abbrev lf:=302063634
abbrev lg:=2986345713
abbrev lh:=5857280
abbrev li:=67700736
abbrev lj:=53700403200
abbrev lk:=53687091250
abbrev ll:=53435636800
abbrev lm:=45108166656
abbrev ln:=42540468672
abbrev lp:=41449685030
abbrev lq:=40812150822
abbrev lr:=40349206885
abbrev lu:=38177341440
abbrev lv:=35987130432
abbrev lw:=23628087296
abbrev lx:=20724842496
abbrev ly:=20401095891
abbrev lz:=15441978
abbrev ma:=11012778
abbrev mb:=10905190410
abbrev md:=10385895
abbrev me:=0x4c14c74cd58458a59048048648c54354954f5c55cb5d150250850e
abbrev mf:=0xc486224a3d06dc556
abbrev mg:=2928651
abbrev mh:=0x289679a58e58a28e38e38e38e38e49259659659659669a69a6
abbrev mi:=855850176
abbrev mj:=620910912
abbrev ml:=318768339
abbrev mm:=187478027
abbrev mo:=153354249
abbrev mq:=3222011907
abbrev mr:=13315200
abbrev ms:=11184768
abbrev mt:=0x64770a1408de74644c2d85d21438e12c944f75b5d574b688
abbrev mu:=0x47a218a31061c496
abbrev mv:=0xc024684c6d25583de08120780d69351939f8907168d1757
abbrev mw:=9177280
abbrev mx:=60132261890
abbrev my:=55834578228
abbrev mz:=53687299200
abbrev nc:=52630196226
abbrev nd:=51266715648
abbrev nf:=4793472
abbrev ng:=46892321515
abbrev nh:=46182173419
abbrev ni:=45812812416
abbrev nj:=45108169386
abbrev nl:=42952296454
abbrev nm:=42530242599
abbrev nn:=41886157287
abbrev np:=40812150784
abbrev nq:=32723435550
abbrev nr:=27924103168
abbrev ns:=26862944258
abbrev nt:=19332071442
abbrev nv:=0x3403c639241845e0c709311915f54859a5e029b2e1762
abbrev nx:=0x2da1a02421ce2946236c56517178407cc89204f115413
abbrev ny:=0x20820
abbrev nz:=835132480
abbrev oa:=822287424
abbrev ob:=732868651
abbrev oc:=664694784
abbrev od:=630610240
abbrev oe:=587202595
abbrev og:=50331843
abbrev oh:=425984000
abbrev oi:=374956054
abbrev oj:=323826880
abbrev ol:=323825664
abbrev oo:=323747840
abbrev oq:=19437570
abbrev os:=12061614
abbrev ot:=119304640
abbrev ou:=119275527
abbrev ov:=0x3fffffffffffff
abbrev ow:=0x238e28a28618a2
abbrev ox:=9054336
abbrev oy:=7635468295
abbrev oz:=7633633287
abbrev o0:=6451889064
abbrev o1:=3222012096
abbrev o5:=2986483761
abbrev o8:=2588147737
abbrev pa:=2315517961
abbrev pb:=141474
abbrev pc:=63265546298
abbrev pd:=62292467712
abbrev pe:=62292233914
abbrev pf:=60144451584
abbrev pg:=57996217782
abbrev ph:=56706993408
abbrev pi:=54526160050
abbrev pj:=50175934464
abbrev pk:=46182173376
abbrev pl:=45108341418
abbrev pm:=45097331370
abbrev pn:=45097159338
abbrev po:=42960161280
abbrev pp:=42540628455
abbrev pt:=42540466215
abbrev pu:=42540466176
abbrev pv:=42530245056
abbrev pw:=40349204517
abbrev px:=39728447525
abbrev py:=38177343680
abbrev qa:=37581107235
abbrev qb:=27269529600
abbrev qc:=16361717760
abbrev qd:=10488360
abbrev qe:=0x7cd80e84f8908d178c
abbrev qf:=0x35f64742270a31e6063e16c946374b3a0688
abbrev qg:=0x35f42231e3e14633a0
abbrev qh:=0x1448e22ca45075c5d61408de2c644c7585d2
abbrev qi:=0x1448e22ca45075c5d6
abbrev qj:=0x10028640c59271889e10328940f59571b8a1
abbrev qk:=9963904
abbrev ql:=9320640
abbrev qm:=732692523
abbrev qn:=664537575
abbrev qo:=391999511
abbrev qp:=340869120
abbrev qq:=238608398
abbrev qr:=234938382
abbrev qs:=221564941
abbrev qt:=221564928
abbrev qu:=218157069
abbrev qv:=117440519
abbrev qw:=0x3ffff
abbrev qx:=0x7fffffffffffffffffffffffffffffffff
abbrev qy:=0x9a69a18a28e29249a69a69a69a69a6866
abbrev qz:=0x820820820820820820820820820820820
abbrev ra:=7518027783
abbrev rb:=6544687104
abbrev rc:=3221225667
abbrev rd:=208050
abbrev re:=0x209a18a28e29249a69a69a69a69a6866
abbrev rf:=0x20820820820820820820820820820820
abbrev rg:=51118272
abbrev rh:=16777218
abbrev ri:=0x7cd80e84f8d04622ca14475c5d678c
abbrev rj:=0x218a28e29249a69a69a69a69a6866
abbrev rk:=0x218629249669a69a69a69a69a6864
abbrev rl:=0x218628a49249249249249218648a4
abbrev rm:=0x208628a49249249249249218648a4
abbrev rn:=971480640
abbrev ro:=922975735
abbrev rp:=721599211
abbrev rq:=721423083
abbrev rr:=698784320
abbrev rt:=671255040
abbrev ru:=654313959
abbrev rv:=596377600
abbrev rx:=374865920
abbrev ry:=369190272
abbrev rz:=318844947
abbrev sc:=201375756
abbrev sd:=187478720
abbrev se:=187433675
abbrev sf:=153354816
abbrev sg:=66537902141
abbrev sh:=64440487740
abbrev si:=61222785026
abbrev sj:=58888031616
abbrev sk:=55630049280
abbrev sl:=54526156850
abbrev sn:=53700201600
abbrev so:=52630198274
abbrev sp:=51539675138
abbrev sq:=50175937408
abbrev sr:=49404182574
abbrev ss:=46182346795
abbrev su:=45801971754
abbrev sv:=44109924358
abbrev sw:=41439725952
abbrev sx:=39258685476
abbrev sy:=38654708004
abbrev s2:=38168309795
abbrev s3:=35517368320
abbrev s4:=27917287450
abbrev s5:=21480079380
abbrev s6:=20724842515
abbrev s7:=19634061312
abbrev s8:=19332072576
abbrev s9:=18253611010
abbrev ta:=17246978054
abbrev tb:=17179869186
abbrev tc:=16361718720
abbrev td:=16357785615
abbrev te:=16110059535
abbrev tf:=15270993920
abbrev tg:=15270936590
abbrev th:=14180155405
abbrev ti:=11814044363
abbrev tj:=11811160075
abbrev tk:=0x8e38e48a28a28a28e38e38e38e3
abbrev tm:=0x8628a49249249249249218648a4
abbrev tn:=0x8618a28a38e59659659658a5964
abbrev tp:=0x229249259638e38e5965965925
abbrev tq:=0x218618618618e38e38e38e18e0
abbrev tr:=9750183942
abbrev ts:=74898
abbrev tu:=7156794345
abbrev tv:=3133546553
abbrev tw:=2986484977
abbrev tx:=2986484928
abbrev ty:=28679
abbrev tz:=2449474769
abbrev ua:=2449473553
abbrev ub:=2315518665
abbrev uc:=2160205880
abbrev ud:=2151679640
abbrev ue:=2151677976
abbrev uf:=2147484816
abbrev ug:=13110400
abbrev uh:=11451072
abbrev ui:=11184810
abbrev uj:=10918464
abbrev uk:=10652160
abbrev ul:=0x8618618e38e38e38618618e3
abbrev um:=0x820820820820820820820820
abbrev uo:=0x21861860
abbrev uq:=0x269a28a69a69a59659658a1
abbrev ur:=0x249238618619248a28a28a2
abbrev ut:=0x248a59629249248a49638e3
abbrev uu:=0x228a28a28a28e38e38e38e3
abbrev uv:=0x218e39629249248e4924922
abbrev uw:=937390080
abbrev ux:=922750455
abbrev uy:=886259712
abbrev uz:=855846963
abbrev uA:=839001329
abbrev uB:=805438577
abbrev uC:=805438528
abbrev uD:=766771245
abbrev uE:=713294569
abbrev uF:=698616425
abbrev uG:=664697319
abbrev uH:=620757029
abbrev uI:=587348160
abbrev uJ:=460173339
abbrev uK:=452984859
abbrev uL:=335627520
abbrev uM:=318846163
abbrev uN:=251719695
abbrev uO:=238551054
abbrev uQ:=234938368
abbrev uR:=184594443
abbrev uS:=0x924862924924924924924
abbrev uT:=0x8a4862924924924924924
abbrev uU:=0x8a28a28a28e38e38e38e3
abbrev uV:=0x7ffffff
abbrev uW:=9963942
abbrev uX:=8788032
abbrev uY:=199728
abbrev uZ:=0x259629249248a49638e3
abbrev va:=0x248a28628a28a5967967
abbrev vb:=0x248618a28a29249228a4
abbrev vc:=0x238a18a4924924924924
abbrev vd:=0x238228a28e38618a28a2
abbrev ve:=0x208618619248a28a28a2
lemma d6:V.all (fun x=>(Nat.land x a9==x)&&(x != 0)&&(x != a9))=true:=by decide +kernel
lemma d9:V.Nodup:=by decide +kernel
abbrev Oi:List (ℕ×ℕ):=[]
abbrev Oj:List (ℕ×ℕ):=[]
abbrev Ok:List (ℕ×ℕ):=[]
abbrev Ol:List (ℕ×ℕ):=[]
abbrev Mn:List (ℕ×ℕ):=[]
abbrev Mo:=[(df,5),(es,5),(ia,5)]
abbrev Na:List (ℕ×ℕ):=[]
abbrev Nb:=[(208000,4)]
abbrev Mp:=[(cp,5),(pb,5),(jf,5),(204850,5),(3250,5),(ts,5),(kh,7),(el,7),(mz,6)]
abbrev Mq:List (ℕ×ℕ):=[]
abbrev Mr:=[(s4,5),(nt,4)]
abbrev Ms:List (ℕ×ℕ):=[]
abbrev Mt:List (ℕ×ℕ):=[]
abbrev Mu:=[(em,7),(lm,5),(ma,6),(ox,5),(pm,9)]
abbrev Mv:=[(nd,10)]
abbrev Mw:=[(nd,10)]
abbrev Mx:List (ℕ×ℕ):=[]
abbrev My:List (ℕ×ℕ):=[]
abbrev Mz:=[(es,4)]
abbrev Nc:=[(sw,5),(38168168640,6)]
abbrev Gc:=[(gw,6),(kf,5),(ka,5),(mw,5),(ir,5),(iu,5),(jr,5),(iv,5),(po,5),(dw,8),(py,9)]
abbrev Gd:=[(gw,6),(kf,5),(ka,5),(mw,5),(ir,5),(iu,5),(jr,5),(iv,5),(po,5),(dw,8)]
abbrev Nd:=[(cg,10),(ja,10)]
abbrev Nf:=[(rb,5),(rx,5),(lw,5),(s7,5),(7518027776,5),(oo,5),(kz,7),(lx,7)]
abbrev Ng:=[(pj,9)]
abbrev Nh:=[(dd,7),(ie,5),(s8,5)]
abbrev Du:=[(ku,5),(ka,5),(je,7),(mw,5),(o1,5)]
abbrev Gg:=[(iv,5),(iq,5),(rv,5),(ir,5),(iu,5),(sf,5),(ku,5),(rg,5),(o1,5),(et,7),(dw,8),(pk,9)]
abbrev Hc:=[(iv,5),(iq,5),(rv,5),(ir,5),(iu,5),(sf,5),(ku,5),(rg,5),(o1,5),(et,7),(dw,8),(ka,5)]
abbrev Bk:List (ℕ×ℕ):=[]
abbrev Bn:=[(gf,6)]
abbrev Hd:=[(iv,5),(iq,5),(rv,5),(ir,5),(iu,5),(sf,5),(ku,5),(rg,5),(o1,5),(et,7),(dw,8),(jc,7),(lu,6)]
abbrev Ni:=[(cg,10)]
abbrev Nj:=[(ja,10)]
abbrev Nk:=[(cg,10)]
abbrev Nl:=[(py,9)]
abbrev Nm:=[(ci,6)]
abbrev Bw:=[(jq,7)]
abbrev Gs:=[(ms,6),(ma,6),(14913024,6),(jq,6),(14913080,7),(15208122,7),(13110450,5),(233016,5),(mr,6),(174762,6),(rd,6),(lz,8),(nf,5)]
abbrev Bm:=[(dd,6)]
abbrev Gt:=[(ms,6),(ma,6),(14913024,6),(jq,6),(14913080,7),(15208122,7),(13110450,5),(233016,5),(mr,6),(174762,6),(rd,6),(lz,7)]
abbrev Bl:=[(jv,6),(jh,6),(et,6),(ic,6)]
abbrev Gp:=[(dm,6),(et,6),(lu,6),(gw,6),(je,6),(gf,6),(ni,7),(dw,7),(jc,7),(iu,5),(po,5),(dw,8)]
abbrev Hk:=[(dm,6),(et,6),(lu,6),(gw,6),(je,6),(gf,6),(ni,7),(dw,7),(jc,7),(dw,8)]
abbrev Ho:=[(dm,6),(et,6),(lu,6),(gw,6),(je,6),(gf,6),(ni,7),(dw,7),(jc,7),(py,9)]
abbrev Hp:=[(dm,6),(et,6),(lu,6),(gw,6),(je,6),(gf,6),(ni,7),(dw,7),(jc,7)]
abbrev Ex:=[(mm,8),(721596459,7),(732868608,7),(qm,7),(11448363,7)]
abbrev Bo:=[(sq,9),(ln,9),(qc,8),(cg,9),(gw,6),(eo,6),(js,6),(ja,9),(tc,9)]
abbrev Gl:=[(el,6),(ci,6),(fh,7),(co,7),(ke,6),(ep,6),(gm,6),(kn,9)]
abbrev He:=[(el,6),(ci,6),(fh,7),(co,7),(ke,6),(ep,6),(gm,6),(lv,5),(df,5)]
abbrev Cg:List (ℕ×ℕ):=[]
abbrev Hl:=[(el,6),(ci,6),(fh,7),(co,7),(ke,6),(ep,6),(gm,6),(iu,5),(lv,5)]
abbrev Hm:=[(el,6),(ci,6),(fh,7),(co,7),(ke,6),(ep,6),(gm,6)]
abbrev Bp:=[(ci,7),(cp,5),(og,5),(rc,5)]
abbrev Gh:=[(ju,5),(pb,5),(204850,5),(og,5),(lf,5),(ts,5),(143395,5),(2275,5),(gq,5),(oe,5),(rz,7),(uM,8),(uI,5),(iu,5)]
abbrev Gi:=[(ju,5),(pb,5),(204850,5),(og,5),(lf,5),(ts,5),(143395,5),(2275,5),(gq,5),(oe,5),(rz,7),(uM,8),(uI,5),(mi,7)]
abbrev Bq:=[(oa,7)]
abbrev Br:=af
abbrev Bs:=[(ll,8),(822287473,8)]
abbrev Bt:=[(ew,5),(rb,5)]
abbrev Cj:List (ℕ×ℕ):=[]
abbrev Gq:=[(jf,5),(ko,5),(uz,7),(s2,7),(ep,7)]
abbrev Gr:=[(jf,5),(ko,5),(uz,7),(s2,7)]
abbrev Bu:=[(dr,9),(el,6),(ep,6),(jf,5),(ei,10),(kg,9),(kk,9),(fa,9)]
abbrev Bv:=[(lp,9),(cr,11),(gu,11),(48330365805,11)]
abbrev Bx:=[(s5,5),(lw,5)]
abbrev By:=[(oh,4)]
abbrev Bz:=[(53435436096,6)]
abbrev Ca:=af
abbrev Cb:=af
abbrev Cc:=[(qk,5),(2730,5),(ma,6),(uW,6)]
abbrev Cd:=[(ia,5),(kg,9),(kk,9),(fm,8),(dr,9),(kh,6),(fd,4)]
abbrev Ce:=[(gy,8),(22906404885,8),(gz,8),(sh,11),(65447120640,11),(gu,11),(s5,5),(ia,5),(qb,6)]
abbrev Cf:List (ℕ×ℕ):=[]
abbrev Ch:=[(lv,5),(jd,5)]
abbrev Ci:=[(fw,5),(ty,5)]
abbrev Ck:=[(9817030656,5),(jv,7),(jh,7)]
abbrev Cl:=[(798723,5),(45067,5),(ew,5),(uQ,5),(mg,8),(gg,9),(qq,9),(fr,8),(uN,8)]
abbrev Cm:=[(mb,5),(ic,7),(et,6)]
abbrev Cn:=[(sc,5),(57358,5),(qt,7),(qr,8),(gg,9),(mm,9),(3993615,8)]
abbrev Co:=[(798723,5),(kw,8),(gg,9),(qs,9),(ty,5),(uR,6),(mm,8),(uN,8)]
abbrev Cp:=[(sc,5),(qu,8),(fr,9),(gg,9),(53261,5),(fw,5),(ew,5),(3993615,8),(qq,8)]
abbrev Cq:=[(fw,5),(uR,6),(sc,5),(uQ,5),(798723,5),(83906565,5),(2662410,5),(kw,7),(qr,7),(qu,7),(mg,7),(167813130,5),(1331205,5),(3461133,6),(187478016,6),(qt,6),(gg,8)]
abbrev Cr:List (ℕ×ℕ):=[]
abbrev Cs:=[(dm,8),(ke,8),(gf,8),(oe,5),(ju,5),(jr,5),(715655850,8),(iq,5)]
abbrev Ct:=[(og,5)]
abbrev Cu:=[(184549387,5)]
abbrev Cv:=[(ev,8),(kc,8),(ry,6),(uy,6),(it,5),(ew,5),(647653760,8),(14380416,8)]
abbrev Cw:List (ℕ×ℕ):=[]
abbrev Cx:=[(uH,4),(iq,5)]
abbrev Cy:=[(mw,5),(11012736,5),(ma,7),(qd,5),(iq,5),(kf,5),(qm,8),(dm,8),(gf,8),(ka,5),(jr,5)]
abbrev Fz:=[(jr,5),(dg,10),(ir,5),(ka,5),(iv,5),(uk,5),(uX,5),(ox,5),(rt,5),(166440,5),(pb,5),(2730,5),(uj,7),(ms,7),(uh,9),(sd,8),(rr,9),(ui,9),(rp,10),(gq,5),(rg,5),(798912,5)]
abbrev Ha:=[(jr,5),(dg,10),(ir,5),(ka,5),(iv,5),(uk,5),(uX,5),(ox,5),(rt,5),(166440,5),(pb,5),(2730,5),(uj,7),(ms,7),(uh,9),(sd,8),(rr,9),(ui,9),(rp,10),(gq,5),(dg,11)]
abbrev Hb:=[(jr,5),(dg,10),(ir,5),(ka,5),(iv,5),(uk,5),(uX,5),(ox,5),(rt,5),(166440,5),(pb,5),(2730,5),(uj,7),(ms,7),(uh,9),(sd,8),(rr,9),(ui,9),(rp,10)]
abbrev Cz:=[(dc,11)]
abbrev Da:=[(dc,11)]
abbrev Db:=[(gf,8)]
abbrev Dc:=[(920128896,9)]
abbrev Dd:=[(ev,8)]
abbrev De:=[(js,8)]
abbrev Df:=[(ox,5),(rx,5),(qk,5),(ug,5),(13312000,5),(kf,5),(ld,5),(nf,5),(lh,5),(647495680,5),(102236544,5),(ew,5)]
abbrev Dg:=[(df,5)]
abbrev Dh:=[(23991418880,5),(ia,5)]
abbrev Di:=[(kr,8)]
abbrev Dj:=[(dc,10),(oi,9),(ry,6),(13844532,6),(13847808,6),(839065650,6),(302064786,6),(uY,5),(qp,5),(nf,5),(ld,5),(369190294,9),(5858710,9),(83220,5),(uL,5)]
abbrev Dk:=[(gb,11)]
abbrev Dl:=[(gb,11)]
abbrev Dm:=[(ky,7),(dc,10),(uL,5),(83220,5),(12782592,5),(805506048,5),(ld,5),(nf,5),(lf,5),(ts,5),(uY,5),(5324820,5),(qp,5),(374865942,6),(5857302,7),(369188886,7),(oi,9),(14380470,10),(gb,10)]
abbrev Dn:=[(uG,12)]
abbrev Do:=[(dg,10),(cg,10)]
abbrev Dp:=[(cg,10),(dg,10)]
abbrev Dq:=ae
abbrev Dr:=[(em,8)]
abbrev Ds:=[(sr,9)]
abbrev Dt:=[(2730,5),(nj,8),(em,7),(ug,5),(lk,5),(sn,7),(el,7),(dd,7)]
abbrev Dv:=[(45108338730,9)]
abbrev Dw:=[(em,7),(lm,5),(jf,5),(kt,6),(172074,5),(en,7)]
abbrev Dx:=[(nh,10)]
abbrev Dy:=[(dg,10)]
abbrev Dz:=[(dg,10)]
abbrev Ea:=[(pb,5),(lf,5),(ts,5),(ju,5)]
abbrev Gn:=[(cu,8),(ng,9),(mb,5),(mo,5),(ie,5),(qd,5),(dg,9),(nj,8),(cg,9),(cu,9)]
abbrev Go:=[(cu,8),(ng,9),(mb,5),(mo,5),(ie,5),(qd,5),(dg,9),(nj,8),(cg,9)]
abbrev Eb:=[(kn,9)]
abbrev Ec:=[(cu,8),(dd,6),(nt,4),(ci,6),(lx,6),(460062747,7),(gy,7)]
abbrev Ed:=[(cu,8),(nj,8),(cg,9),(jc,7),(ng,9),(gf,6),(ma,6),(ke,6),(gm,6),(jv,6),(jb,9),(nh,9)]
abbrev Ee:=[(tg,8),(uO,6),(kt,6),(rx,5),(lw,5),(s4,5),(rb,5),(ia,5),(s7,5),(dd,7),(gy,8),(gz,6)]
abbrev Ef:=[(fj,10),(57797512565,10)]
abbrev Eg:=[(fm,9),(ia,5),(ju,5),(ko,5),(lf,5),(sl,8),(fh,8)]
abbrev Eh:=[(ux,10)]
abbrev Gk:=[(kt,6),(qk,5),(np,5),(2730,5),(ie,5),(em,7),(lm,5),(pn,7),(os,8),(em,8)]
abbrev Hh:=[(kt,6),(qk,5),(np,5),(2730,5),(ie,5),(em,7),(lm,5),(pn,7),(os,8),(sr,9)]
abbrev Hi:=[(kt,6),(qk,5),(np,5),(2730,5),(ie,5),(em,7),(lm,5),(pn,7),(os,8),(lq,6),(gw,6)]
abbrev Ei:=[(lx,7),(ci,7),(nt,4)]
abbrev Ej:=[(el,7),(qk,5),(np,5),(3250,5),(cp,5),(lq,6),(ug,5),(53700198400,5),(lk,5),(s8,5),(sn,7),(2470,4),(gz,6),(uW,6),(53700201650,8)]
abbrev Ek:=[(fj,10),(cq,10)]
abbrev El:=[(kn,9),(cq,10)]
abbrev Em:=[(fj,10)]
abbrev En:=[(fj,10)]
abbrev Eo:=[(jh,7)]
abbrev Ep:=[(fh,8),(ky,8),(fy,8),(gx,7)]
abbrev Eq:=[(ju,5),(cp,5),(2470,4),(el,7),(637536640,5),(jt,7)]
abbrev Er:=[(ju,5),(ko,5),(cp,5),(fh,8),(el,7)]
abbrev Es:=[(cq,10)]
abbrev Et:=[(cq,10)]
abbrev Eu:=ag
abbrev Gu:=[(jt,6),(gx,6),(kr,6),(my,6),(el,6),(ph,6),(sy,4),(sx,4),(fh,7),(sj,7),(ky,7),(fy,7),(fh,8)]
abbrev Gv:=[(jt,6),(gx,6),(kr,6),(my,6),(el,6),(ph,6),(sy,4),(sx,4),(fh,7),(sj,7),(ky,7),(fy,7),(sw,5),(2470,4),(lk,4)]
abbrev Ev:=[(nm,8),(cq,9),(dr,9),(ph,6),(jt,6),(my,6),(gm,6),(lr,8),(25081937943,8)]
abbrev Ew:=[(et,6),(ic,6),(qc,8),(te,8),(td,8),(cu,8),(14180155392,6),(oz,6),(14176747533,6),(kt,6),(ou,6),(uO,6),(th,8),(255590415,8),(oy,8),(tg,8)]
abbrev Gw:=[(cu,8),(dw,7),(ib,7),(se,7),(ti,7),(dw,8)]
abbrev Gx:=[(cu,8),(dw,7),(ib,7),(se,7),(ti,7)]
abbrev Ey:=[(de,10),(ib,7),(fo,9),(se,7),(15267267470,7),(7518028231,7),(13962052429,7),(221512525,7),(7635468736,7),(15270937472,7),(15270937486,9),(14180156237,9),(7635468743,9),(16357786575,9),(16110060495,9),(255591375,9),(tc,9)]
abbrev Ge:=[(ic,6),(jh,6),(ci,6),(es,4),(ku,5),(et,7),(mo,5),(oh,5),(oo,5),(df,5),(jv,7),(mq,4),(tj,4),(ic,7),(mq,5)]
abbrev Gf:=[(ic,6),(jh,6),(ci,6),(es,4),(ku,5),(et,7),(mo,5),(oh,5),(oo,5),(df,5),(jv,7),(mq,4),(tj,4)]
abbrev Ga:=ac
abbrev Gb:=ac
abbrev Ez:=[(em,7),(en,7),(kh,7),(jq,7),(dd,7),(lj,7)]
abbrev Fa:=[(gr,10),(gy,8),(443129882,8),(su,8),(54539264000,8)]
abbrev Fb:=[(qa,7),(rz,7),(ci,7),(sl,8),(77843,5),(ep,7)]
abbrev Gy:=[(77843,5),(dd,7),(5058560,5),(qa,7),(mg,7),(jb,10),(uJ,10),(ds,10),(ss,10),(pc,11),(fa,10),(sk,10),(mg,8)]
abbrev Gz:=[(77843,5),(dd,7),(5058560,5),(qa,7),(mg,7),(jb,10),(uJ,10),(ds,10),(ss,10),(pc,11),(fa,10),(sk,10)]
abbrev Fc:=[(db,12)]
abbrev Fd:List (ℕ×ℕ):=[]
abbrev Fe:=[(lj,6),(pf,4)]
abbrev Ff:=[(fd,4),(jq,6),(dd,6),(nt,4),(4792338,4),(19332145152,4),(lj,6),(kh,6),(en,6),(em,6),(lz,7),(pd,7),(pf,4)]
abbrev Fg:=ad
abbrev Fh:=[(ru,9),(lp,9)]
abbrev Fi:=ad
abbrev Fj:=ae
abbrev Fk:=[(pu,9)]
abbrev Fl:=ag
abbrev Fm:=[(lp,9)]
abbrev Gj:=[(ou,6),(oy,8),(gm,6),(ln,9),(nn,9),(oz,6),(gx,6),(jt,6),(kz,6),(dm,6),(pw,6),(gk,6),(eo,6),(ra,6),(lq,6),(lr,8),(nm,8),(qn,9),(kn,9)]
abbrev Hf:=[(ou,6),(oy,8),(gm,6),(ln,9),(nn,9),(oz,6),(gx,6),(jt,6),(kz,6),(dm,6),(pw,6),(gk,6),(eo,6),(ra,6),(lq,6),(lr,8),(nm,8),(qn,9),(fj,10)]
abbrev Hg:=[(ou,6),(oy,8),(gm,6),(ln,9),(nn,9),(oz,6),(gx,6),(jt,6),(kz,6),(dm,6),(pw,6),(gk,6),(eo,6),(ra,6),(lq,6),(lr,8),(nm,8),(qn,9)]
abbrev Fn:=[(uw,10)]
abbrev Fo:=[(dc,10)]
abbrev Fp:=[(qo,10),(db,11)]
abbrev Fq:=[(oi,9),(md,10)]
abbrev Fr:=[(ux,10)]
abbrev Fs:=[(ei,10),(qo,10)]
abbrev Ft:=ag
abbrev Fu:=[(md,10)]
abbrev Fv:=[(dp,11)]
abbrev Fw:=[(dc,10)]
abbrev Gm:=[(ev,6),(js,6),(mj,6),(dm,6),(ql,6),(mr,6),(ol,6),(kc,6),(oj,7),(mi,7),(nz,7),(oc,7),(ot,7),(od,7),(dc,10)]
abbrev Hj:=[(ev,6),(js,6),(mj,6),(dm,6),(ql,6),(mr,6),(ol,6),(kc,6),(oj,7),(mi,7),(nz,7),(oc,7),(ot,7),(od,7),(uw,10)]
abbrev Hn:=[(ev,6),(js,6),(mj,6),(dm,6),(ql,6),(mr,6),(ol,6),(kc,6),(oj,7),(mi,7),(nz,7),(oc,7),(ot,7),(od,7),(fw,5),(ry,6),(uy,6),(13847808,6)]
abbrev Hq:=[(ev,6),(js,6),(mj,6),(dm,6),(ql,6),(mr,6),(ol,6),(kc,6),(oj,7),(mi,7),(nz,7),(oc,7),(ot,7),(od,7),(oa,7)]
abbrev Hr:=[(ev,6),(js,6),(mj,6),(dm,6),(ql,6),(mr,6),(ol,6),(kc,6),(oj,7),(mi,7),(nz,7),(oc,7),(ot,7),(od,7)]
abbrev Fx:=[(ky,7),(rd,6),(oa,6),(qn,9),(gk,6),(uW,6),(ou,6),(ql,6),(352407573,6),(mj,6),(ev,6),(fr,8),(385970199,8),(889412981,9),(654473703,9),(922972215,9),(dp,10),(db,10)]
abbrev Fy:=[(qs,8),(mm,8),(td,8),(te,8),(qc,8),(50163878830,9),(nn,9),(ln,9),(sq,9),(57797726261,9),(gr,9),(ng,9),(rn,9),(cy,10),(de,10),(cn,11),(50175937454,11),(50176122926,11),(51254397935,11),(50478189551,11),(42540625959,11),(cm,11),(49085156205,11),(cr,11),(1056698302,12),(ct,12),(48330181485,9),(ck,11),(ds,9),(th,8),(60144455168,7),(50176122880,9),(my,6)]
lemma b3:((((((((((N (O 0x6403464cc0521d87de68138750d09321981f38238868e6946c33c954f6d570440a59071674544b5d1757) ew gq ah ai)&&(N (O 0x6474c144e8e07485c22da15444f8e12c914375b5d54508e274a5c42dc156606480) pb ew ah ah))&&(N (O 0x3471448e244a2d075c5d61408de2c644c7585d21438e14492cf75b5d5388) jf cp ah ah))&&(N (O 0x401c64cc3526587de10128758d41371989f50e10328958f41571b8a15d1) lh fw ah ai))&&((((N (O 0x6414d944e8e02c87425da15444f8e12c95c315b75570459c600498) 204850 lh ah ah)&&(N (O fq) 3250 df ah ah))&&(N (O qg) ts cp ah ah))&&(N (O jl) ia cp ah ah)))&&((((N (O ff) en ci ah ah)&&(N (O 0x40f8a128910371b595) kh en ah ah))&&(N (O 0x1cd20e2cf8e144914375b5d54508e22ca14475c5d62d118c) el en ah ah))&&(N (O 0x2c129f18d25921344442218a3103dc39614045e2c614c0d80928c31612c944f15b8157454636976823a068e) 208000 cp V V)))&&((((N (O ft) pm fm ah ah)&&(N (O 0x74d15f5c78c14592d36ce0e05488423da25471012258a60c01e486) lp pm al ah))&&(N (O 0xc085e2463cc6d8552) s4 es ah ah))&&(N (O 0x88111f28758d41971371059c78048c49884354f55b8c55d15dd80250e51a) nt fd V V)))&&(((((((N (O di) jq dd ah ah)&&(N (O ri) em jq ah ah))&&(N (O qh) lm nr ah ah))&&(N (O 0x2c175f8c744d1595d318462278a31001c49620069e80638c0985128c316174944f2db5d568522308b39181d517802688) gk ci V V))&&((((N (O 0x1c84da6600427ce3545dd5e35d12465586de0c084c3d21c935b4e104364f7d559c5a2590) ma gk V V)&&(N (O 0x4764144e8e01487422da5d444f8e17492c315b5d54508e22ca14475c5d614b745006600) ox ew ah ah))&&(N (O 0x5cd49f5074c159955344e3204485c241a3d48cf7a130948389b7952d01a244a8c445c31675162330519701e) nd pl aq ah))&&(N (O 0x74d6df64768171961344e3e074844241a3148cf6c98c389b7952d070a7441965d17a360b30519d497606480) nd pl ao ah)))&&((((N (O 0x2c15df14744d7598d31448e22ca45075c5d62c05de14644c7588d2243561202520) gw dd V V)&&(N (O 0x1802062cc1d225829e1c15075cd55959f24268874e5546da7206c314f1212c474a4505d615c46274574b8d1) kf fw aj ai))&&(N (O 0x2c125f18718d2992135c456248a21059c5161400de1462cc5d80928c38c98cf55b81544521d39720238851a) ka cp aj ah))&&(N (O 0x1c02cc21225829e4c12075cd51355959f50214e0da1205c32c944f15545b4211442ca7505d645c4625c58d1) mw gq aj ai)))&&((((N (O 0x68121f38708d8195137442e244a1508dc5d680039e08668c2185128c346114974f2db5d52050a368b81139d51768222038868e) it cp ap ah)&&(N (O 0x1882da1a01c224e29460b6236456d17177867c084c8927c965b1e104304f11534141388a404) ir it aj ap))&&(N (O 0x1882da1a02421ce29460b6236c56517177868407cc89284904f1157c741388a) iu it aj ap))&&(N (O 0x1801c62cc25221829e2414c75cd55351959f20250874e6d472054314f1212c45ca45015675c4625c55cb8d1) jr fw aj ai))))&&(((((((N (O 0x1c02062cc21225829e64168774d2536d971f2425085ce55a5a06c314f1217445ca4502d615c4628d1) iv fw aj ai)&&(N (O 0x2401cc2122d829e5412074cd5135d959f84228858e8148da8a054f85515b12189045c5d18d7) po qv aj ai))&&(N (O 0x11f0c700d15909384a7908dc8160c085e24624c2d82123c945b39544b697388) es fd V V))&&(N (O 0x68175f64770d6196d38048e274a8d079c8562002de60674c25208316168980f21b095385463817502) sw ly V V))&&((((N (O kx) 38168168640 mz ah ah)&&(N (O 0x8007c688c8d279885e20128d2d37d925f68224870e75485a6e084310f15570445689c7458dd) dw pv aj ah))&&(N (O 0x4c164d4d94847a218a61001c3163004985436cf55b5c57515dd50268e51a) py fm ah ah))&&(bc.all (fun a=>aj.contains a))))&&((((bc.all (fun a=>ah.contains a))&&(aj.all (fun a=>a==bR||bc.contains a)))&&([bR].all (fun r=>(bR::[]).contains r)))&&(N (O dy) ja cg aj aj)))&&((((N (O qe) rb ew ah ah)&&(N (O 0x64d65f64764170e42088828211a5946cf6e16c96c311072210a70475176374b74560c61e606600) rx lh ah ah))&&(N (O qe) lw lh ah ah))&&(N (O 0x4c16474cd58470a59048060648c5436c954f5c574b5d150268850e) s7 cp ah ah))))&&(((((((N (O 0x4c14df4d95040a220a39081c69648049e49868352120938f09b8158056a320b39151d097) 7518027776 df ah ah)&&(N (O 0x401c64cc6523587de64d65310228858e71441a8a010328970f41559b8a15d1757) oo fw ah ai))&&(N (O io) kz ci ah ah))&&(N (O me) lx ci ah ah))&&((((N (O 0x8181f20738d5196931448e22ca4505dc7560c085e2463cc5586d21438e12c944f75b5d5) pj kq ap ah)&&(N (O 0x18861a7a000248e3145d154f4cd590) iv it ai ap))&&(N (O 0x60c0c12476cd5533d985f1422c874e5d445a8e01442ca4505d675c8e2751) iq fw ai ai))&&(N (O 0x60c64d1422c874e5d445a8e01432c944f5d575b8e11442ca7505d645c8e2) rv fw ai ai)))&&((((N (O 0x60101f78730d1994936c40e284a3d025c55674015e8c644c2d85d28c32e174944f15b5d574576374b6826a0688) ir df ai ah)&&(N (O 0x60101f78730d19949318462200a31079c49674015e8c644c2d85d21438e12c944f75b5d574576374b6826a0688) iu df ai ah))&&(N (O 0x48060c5412476cd0d33d985f0c22483ce5546da8605436cf5847105c5751) sf gq ai ai))&&(N (O 0x149f18730d6197930047a218a31061c49649e5615e3520) ku nr ai ah)))&&((((N (O 0x48060c4c164d50268e5436cf5847105c5751) rg gq ai ai)&&(N (O 0x48078c7984c17cd7d950280e81a54384f85b58489089c5c58d18dd) o1 gq ai ai))&&(N (O 0x48d31f18760101979350e52068254f5616c37904a218a00461c3163117a318b60501d49748c49e) et jq ai ah))&&(N (O ft) ie cp ah ah))))=true:=by decide +kernel
lemma a8:((((((((((N (O 0x4c14cd4d958459059c48048c49854354f55b5c55d15dd50250e51a) s8 cp ah ah)&&(N (O kb) dw er ai ah))&&(N (O 0x5c855a5204c248e59425d5e31c51912972466d855e6406cc71228985b5a17c354f8957d94df4cd11389c590) ka it aq ap))&&(N (O 0x48d5df5074c155959330e4603084823da41478f8e14495c38db89501016248a5845dc1912e330b00519d49760c19e) je en aq ah))&&((((N (O 0x4c15df48758d5595134842e218a19025c21650015e50648c0d80925c38e11492cf8db81520546308b51109d39780238851a) mw cp aq ah)&&(bn.all (fun a=>ai.contains a)))&&(bn.all (fun a=>aq.contains a)))&&(bl.all (fun a=>ai.contains a))))&&((((bl.all (fun a=>aj.contains a))&&(N (O 0x40111f70758d89929358442240a59c30031e60648c4983c33e16c954f55b3850a368b51181d2175023a038851a) ev rd V V))&&(N (O 0x403461cc4d26587de0c13c724d5536d985f0c23c824e5546da86014444a2d05d675c8e2) gf ev V V))&&(N (O 0x4c14c74cd5c48e214a2d075c45648048648c4438e15c914f75b2d52c544b5d150250850e) lu ci V V)))&&((((ai.all (fun a=>a==4032||bl.contains a))&&([4032,bL].all (fun r=>(4032::[bL]).contains r)))&&(ai.all (fun a=>a==bL||bn.contains a)))&&([bL].all (fun r=>(bL::[]).contains r))))&&(((((((N (O 0x64770a1408de74644c2d85d26c9688) cg cg al ai)&&(N (O 0x8181f20738d51969308482220a39069c5160c085e2463cc5586d25dd51a) ja cg aw ai))&&(N (O 0x2c15df1478cd4597531447622ca5d08dc45624055e0c684c3d86d22c346114974f5db8d52c55e35d15dd20252050e51a) ms ci V V))&&(N (O jo) 14913024 ci V V))&&((((N (O di) jq dd V V)&&(N (O jo) 14913080 co V V))&&(N (O fz) 15208122 co V V))&&(N (O fz) 13110450 ly V V)))&&((((N (O 0x2c145f1478cd7595d32844222403de0c684c6d85521438e12c944f75b5d52023a0) 233016 ly V V)&&(N (O 0x4764144e8e01487422da5d444f8e17492c315b5d510a704006600) mr ev V V))&&(N (O ft) 174762 rd V V))&&(N (O 0x4c135f4cd4d958442259059c48031e48c4985433e154f55b5c54635d15dd5023a050e51a) nf cp ah ah)))&&((((N (O 0x40135f44730d3993d342214a01009c0d631e8c68188523e15c951b46321d3a0) lz er V V)&&(V.all (fun a=>a==bR||ah.contains a)))&&(N (O 0x2c115f7475cd4598d37442e244a8d05dc15644075e5c614c8d82d22432616c954f55b2050a368b51139d81780252050868e51a) sq jg V V))&&(N (O 0x2c115f5c774d4598d32040a250a69039c81650021e80638c69809280352108968f39b2155c52e3) ln jg V V))))&&(((((((N (O jn) jv ci V V)&&(N (O mf) jh ci V V))&&(N (O 0x60149f00718d3197933047a260a01019c49618049e30660c6c35616c96cf7455e374b75168252068868e) et dd V V))&&(N (O mu) ic dd V V))&&((((N (O 0x6816df70774d6130840e208a15069c01650055e5065cc8038098cf20582308b09169d517382) qc cu V V)&&(N (O 0x8038620c51269881e3473c914444a2d05d675c8e2) dm ev V V))&&(N (O 0x4c14c74d94847a200a31019c6165c08de14644c2d87522c38e174944f5db15550250851a) je ci V V))&&(N (O 0x2c15df74714d4598d37448e244a2d015c5d64405de14674c2d88d22435616c96cf20252068868e) ni er V V)))&&((((N (O kb) dw er V V)&&([4032,bx,bR].all (fun r=>(bR::[4032,bx]).contains r)))&&(V.all (fun a=>a==bx||ai.contains a)))&&([4032,bx].all (fun r=>(bx::[4032]).contains r))))&&((((V.all (fun a=>a==4032||aj.contains a))&&([4032].all (fun r=>(4032::[]).contains r)))&&(N (O 0x2c175f14744d5d98d32046a208a39051c8161405de2c644c8d87522c38e114944f75b5d508552320b39181d697) eo dd V V))&&(N (O 0x3063473883c914444a2d05d675c8e2) js ev V V))))&&(((((((N (O dy) ja cg V V)&&(N (O di) mm cu V V))&&(N (O 0x1f14710d0d90930c462274a7106dc6960c031e4466cc3d83926e18c98154637512173a068e) 721596459 co V V))&&(N (O 0x4c149f5c758d51955350462274a71069c6d654055e14650c0980d26c352144968f39b6953856a368b09181d5175023a0688) 732868608 er V V))&&((((N (O 0x60165f74770d6d969300462214a0100dc09648069e5c608c5585126836e18c954f8155c57635d12176a050e) qm co V V)&&(N (O 0x30135f44740d3993d300432214a01009c0d67808c68188528433e15c951b8c546321d8023a0) 11448363 er V V))&&(N (O 0x68171f7476cd6130840a214a0d069c01650051e5c654c8030a18c908f69b515205223211382) tc ob V V))&&([4032,bL,bw,bx,bR,cc,cs,bz].all (fun r=>(bR::[4032,bL,bw,bx,cc,cs,bz]).contains r))))&&(((([4032,bL,bw,bx,cc,cs,bz].all (fun r=>(bx::[4032,bL,bw,cc,cs,bz]).contains r))&&(V.all (fun a=>a==cs||aw.contains a)))&&([4032,bL,bw,cc,cs,bz].all (fun r=>(cs::[4032,bL,bw,cc,bz]).contains r)))&&(V.all (fun a=>a==bz||al.contains a))))&&(((([4032,bL,bw,cc,bz].all (fun r=>(bz::[4032,bL,bw,cc]).contains r))&&(V.all (fun a=>a==cc||ap.contains a)))&&([4032,bL,bw,cc].all (fun r=>(cc::[4032,bL,bw]).contains r)))&&([4032,bL,bw].all (fun r=>(4032::[bL,bw]).contains r)))))=true:=by decide +kernel
lemma b5:((((((((((V.all (fun a=>a==bw||ao.contains a))&&([bL,bw].all (fun r=>(bw::[bL]).contains r)))&&(V.all (fun a=>a==bL||aq.contains a)))&&(N (O fq) el ci V V))&&((((N (O mt) fh co V V)&&(N (O kx) ke rd V V))&&(N (O jp) ep ci V V))&&(N (O 0x1488da7602c244e5d404b7dd6631c53514d70067980497db6611c334f4d510a89c) gm gk V V)))&&((((N (O 0x8805a1600c210e0140cb1dd0e324529119710635829e3c040c4127db0e188f29504705f70d71388a122590) kn pj ay ap)&&(N (O 0x74064668c6d271e2c120d25329f8c228880e85471a8a01432c98cf15575b1214448908d65c5) lv qv ao ai))&&(N (O 0x64070660c6926d875e10764d0930d915f10228870e29425a2e04096cf71546158a5e25cb751) df gq ao ai))&&(N (O nx) lv jd aj ap)))&&(((([63,4032,bw].all (fun r=>(4032::[63,bw]).contains r))&&([63,bw].all (fun r=>(bw::[63]).contains r)))&&(V.all (fun a=>a==63||ay.contains a)))&&([63].all (fun r=>(63::[]).contains r))))&&(((((((N (O 0x8c115f4472cd7595d31448e22ca45075c5d68c015e4462cc7585d21438e12c944f75b5d58c544b802388) jf cp al ah)&&(N (O 0x1df64764d1442e274a8d045c5d614075e4462cc8d85d21434618c974f2db5d522068868e) ju cp ah ah))&&(N (O 0x65f64d00462218a79031c49631e60c6e16cf7637516a068e) og cp ah ah))&&(N (O qf) lf cp ah ah))&&((((N (O 0x64d1448e22ca75045c5d660c1438e12c944f75b5d575168e) 143395 df ah ah)&&(N (O 0x34764d0047a230a61019c4961408de44674c2d85d21438e12c944f75b5d544b75138868e) 2275 df ah ah))&&(N (O 0x35f00432218a79061c4963e14633a0) gq cp ah ah))&&(N (O jp) oe df ah ah)))&&((((N (O di) rz ci ah ah)&&(N (O mu) rc cp ah ah))&&(N (O qg) uM co ah ah))&&(N (O 0x2c119f28d2592134443223dc39674061e2463cc6d86921437612c944f15b0958c58178026a0) uI ly V V)))&&((((N (O 0x2c119f24d2992137446226d069644031e2463cc6d83921434612c914f75b0958c58178023a0) mi co V V)&&(ah.all (fun a=>a==4032||bc.contains a)))&&(N (O 0x2c18df14744d7595d3284180243202) ei ei al ah))&&(N (O fg) oa ci al ah))))&&(((((((N (O fg) 822287473 co al ah)&&(N (O 0x1488da2e044274e5d404b7dd1e33456514d764605835e7c01cc4d27c935b6611c304f4d510a89c122404) ko it al ap))&&(N (O 0x1f1470cd11909362274a6d06960c031e4463cc6d83923e18c98154632173a0) uz co V V))&&(N (O 0x2c145f5c774d1598d328442258a71059c2403de5466cc0d88525436e16c954f2053a350b69109d81780238851a) s2 tf al ah))&&((((ax.all (fun a=>al.contains a))&&(al.all (fun a=>a==bw||ax.contains a)))&&([bw].all (fun r=>(bw::[]).contains r)))&&(N (O 0x8181f20738d5196930047a218a31049c6160c085e2463cc5586d208382120938f69b5155dd51a) 48330365805 gu al al)))&&(((((B 2015).all (fun a=>al.contains a))&&(N (O 0x7cd81f8c788179985380e44840231a3d484f5c958349b89014a01c79132374b00561d497606) gy lz ar ah))&&(N (O 0x88184780d8d97930ca09015c0160c085e24620c2d82521438e16c968f75b2d55115dd68851a) 22906404885 lz ar ah))&&(N (O 0x7807c688c8128588de8c18c710d0930d915f80280858e55a5e01438c928f5d58db2e188488a89c4622c58dd) s5 fw ar ai)))&&((((N (O 0x58d41f28710171989350e52054f5618905a25d15e348c49e) lw lh an ah)&&(au.all (fun a=>ar.contains a)))&&(au.all (fun a=>an.contains a)))&&(N (O 0x88179f8478cd7998137046226ca75079c6967800c614c0926c36e12cf2157457633976826a0) ia df ar ah))))&&(((((((N (O 0x6016df70764d75969348456258a6905dc5160de48660c1580925496cf8db81508582350b5d151d21768850e) oh cp V V)&&(N (O 0x3474cd4d940a59059c1408de4465cc2d87521438e15c974f45b2d574b7515dd38850e51a) 53435436096 qb au au))&&(N (O 0x1cd1df20e22024f2612d04628ca14475c5d68d12e318c19e) qk lh ah ah))&&(N (O 0x34764d0c48623ca6d025c5561408de44674c2d85d26c96cf74b75138868e) 2730 df ah ah))&&((((N (O 0x2c115f8c744d5d97532040a280a39051c6968c02de14644c7585d280322108938f69b5155dd51a) uW ci V V)&&(N (O 0x88179f78784d8198d370462280a6d069c75674049e8c654c5185d28038e15c95cf21b2d568576350b81109d69720252068e) fm os ar ah))&&(N (O 0x64d1448e22ca75045c5d61408de2c644c7585d21438e12c974f45b5d568e) kh ci V V))&&(N (O 0x8181f20738d51969359c0c085e2463cc5586d208382120938f69b5155dd) sh gu au au)))&&((((N (O 0x6006416826c3704745) 65447120640 sh au au)&&(N (O 0x18861a02030278e49418b61d3237850114971c665805e3407cc4d21c965b0613437cf4d535f341122404) ty px ai ap))&&(N (O 0x3403863d241845e0870d311915f0c25083ce55459a5e054929b2e158a7625cb) 798723 ty ak ai))&&(N (O 0x3401c604c4d26587de3c22480ce5546da860404445) 45067 ty ah ai)))&&((((N (O 0x3803463cc3d241845e6816476cd41371975f6880ce0d411a16010370970f6d529b2e140a7165e274b751757) uQ gq ak ai)&&(N (O 0x2c88da76014244e5d479885b7d989c) jd jd al ap))&&(ax.all (fun a=>ao.contains a)))&&(N (O 0x2400c66cc8523d855e20108768d81339951f0c22483ce5546da86028310970f89541b5a12c414a7508d645c5e2) mg eo aN ax))))=true:=by decide +kernel
lemma b6:((((((((((N (O 0x6c064668c71275e5414c750d5937195df8425c880e89475a8e054984f11516158a5d02e28d1) 9817030656 qv ao ai)&&(N (O 0x64068660c6d271875e4c15076cd5535995df54254858e0d411a16054910f29b2e128458a7104625c55cb751) jv kw ao ai))&&(N (O 0x1438e12c944f75b5d5) jh ep bd ax))&&(bd.all (fun a=>ao.contains a)))&&((((N (O kv) gg cu aN bd)&&(N (O 0x6c024684c0d23d855e68120780d09339951f3c224854e6d485a0e05436cf85585b70489071689c7458d17578dd) qq cu aN bd))&&(N (O 0x30101f78718d49961340442240a59c18031e3830a180920f51b6952053a308b81169d51780222038851a) fr cu V V))&&(N (O 0x10604c0d209815e4073d339945f7086d476010328940f29571b2e158a5e25cb) uN fr V V)))&&((((aN.all (fun a=>ak.contains a))&&(aN.all (fun a=>ah.contains a)))&&(N (O 0x3803063cc35241845e0813870cd09311915f6824086ce11471a7604033c96d529b2e140a7165e274544b757) sc ty ak ai))&&(N (O 0xc02463cc5526d885e) 57358 ty aw ai)))&&((((N (O 0x6cd85f2475410d93d30ce8602483c255a6d460f7a118948301b3153107a218a00461c4966117a318b48501d31700c498) qt jq aw ah)&&(N (O 0x48c61279808120750d69381939f68e81410328958f71589b4217108965d17578dd) qr gz bh au))&&(N (O 0x78080684c7d28988de8c10870cd8d311915f8826886ce11471a76074370970f89529b2e12c47107564628d7) mb fw ar ai))&&(N (O 0x7818878cd8198530047a200a15009c0d61802cc2182522435cf51b2c539d202) ic dd ar ah)))&&(((((((bf.all (fun a=>ar.contains a))&&(N (O kv) gg cu bh bf))&&(N (O 0x78c7cd80e84f8908d1) mm cu bh bf))&&(N (O 0xc010608c0d205815e3c140738d09339945f54258850e0d455a5e024328958f11541b2e140470a7622c574b5d1757) 3993615 fr V V))&&((((bh.all (fun a=>ak.contains a))&&(bh.all (fun a=>aw.contains a)))&&(N (O 0xc02466cc5528583de64d7d968e81a10328970f59589b4217518dd) kw gz bg au))&&(N (O gi) gg cu bg bf)))&&((((N (O mv) qs cu bg bf)&&(N (O 0x831a1a060278e49404b35d1e36457d14d70c63d825e6c084c5523c93db3e13c36477d905f34110a41c122404) uR gk V V))&&(bg.all (fun a=>ak.contains a)))&&(bg.all (fun a=>ai.contains a))))&&((((N (O 0x18048c7927981c14cd7d37d92420c854e8543da6e028310958f89541b7212c414a5d08d645c762) qu eo az ax)&&(N (O 0x48078c7984c17cd7d954224884e0d43da6e06cf85b58489089c5c58d18dd) fr cu az bd))&&(N (O gi) gg cu az bd))&&(N (O 0x3a018b61d3230057914972466d83de0c084c5523e135f422) 53261 px ap ap))))&&(((((((N (O 0x3403863d241845e4c15073cd5535995df5425483ce0d411a16054929b2e158458a7625c55cb) fw gq ak ai)&&(N (O 0x5085205024cb65d1e37c53510570466584de1c034c7d27c965b0614c334f1d558a5a2584) ew it ap ap))&&(N (O dy) qq fr V V))&&(az.all (fun a=>ak.contains a)))&&((((az.all (fun a=>ap.contains a))&&(N (O 0x44831a3a03c234e41414b01d3e30c505111700631e6c064c7120c90611cf29535f89310a422) 83906565 jd ak ap))&&(N (O 0x40135f30744d3993d342200a15009c0d614045e4468cc8188523e13c95cf51b44b21d3a0388) 2662410 nr ak ah))&&(N (O nv) kw kw ak ai)))&&((((N (O 0x39f4073c14593138888428da79410915b0152dc196617) qr en ak ah)&&(N (O 0x38d39f4073c145931380e8888428da7948cf4617096c375b6154508e210a74415c0168d174b19778c006600) qu jq ak ah))&&(N (O 0x39f4073014593d38887828da8545894835db3107a210a00415c4963117a300b18501d497600) mg jq ak ah))&&(N (O 0x39f4074413193d330e6a070874261a6d430f6218898c379b61545076210a14401c8d602314b19d197006498) 167813130 lh ak ah)))&&((((N (O nv) 1331205 fw ak ai)&&(N (O 0xc83da2605426ce85454b6dd0e38453d125700631801e4808493db56154304735905f4c110a41c122584) 3461133 gk V V))&&(N (O 0x60149f00778d19931318432260a49001c7966c35616c954f7455e374b5d168252068850e) 187478016 dd V V))&&(N (O 0x5083a050254b6dd3e32458510d748631e4800c95434c735f4c158a422584) qt eo V V))))&&(((((((N (O 0x4805864cc5125585de54170764d6936d975f6824086ce6d43da4606c310954f1615847107162e25c5751757) gg fr V V)&&(ak.all (fun a=>a==cc||az.contains a)))&&([bx,bR,cc,cs].all (fun r=>(cc::[bx,bR,cs]).contains r)))&&(ak.all (fun a=>a==bx||bg.contains a)))&&(((([bx,bR,cs].all (fun r=>(bx::[bR,cs]).contains r))&&(ak.all (fun a=>a==cs||bh.contains a)))&&([bR,cs].all (fun r=>(cs::[bR]).contains r)))&&(ak.all (fun a=>a==bR||aN.contains a))))&&((((N (O qe) de cy ar ak)&&(d5 de 10 14 bf))&&(d5 de 10 14 (B 3807)))&&((B 3807).all (fun a=>ar.contains a))))&&((((d5 de 10 14 bi)&&(bi.all (fun a=>ar.contains a)))&&(d5 de 10 14 bp))&&(bp.all (fun a=>ar.contains a)))))=true:=by decide +kernel
lemma c6:((((((((((d5 de 10 14 ar)&&(N (O 0x179f18730d49961359c55b5dd51a) dm dm ax aF))&&(N (O 0x78131f18748d01961388442259059c30049e60c4988433e154f55b8c54635d15dd8023a050e51a) ke dm ax aF))&&(N (O 0x179f18730d4996130047a218a31061c4960c085e2463cc5586d25dd51a) gf dm ax aF))&&((((N (O 0x60165f74770d6d969300462214a0100dc0967806de8c660c8588128c37612c914f2db21574544b3978026a038868e) oe cp ao ah)&&(N (O 0x2c115f7478cd4595d37442e244a1508dc5d644075e8c62cc1585d28c346114974f2db5d520222068868e) ju cp al ah))&&(N (O 0x5c82da8e014274e45454b25d8630c56d13d76c63d885e0c054c2524c74d94cd58a59c590) jr it al ap))&&(N (O 0x2c15df7478cd1594532445626ca8500dc3d674045e1465cc2d88d26c33e16c954f20252068850e) 715655850 co al ah)))&&((((N (O 0x6c074660c65269871e5415c764d51959f0c21486ce5540da1202432c974f5d515b2a174444a2d05d615c2e24458cb) iq gq ao ai)&&(d5 dg 10 14 ax))&&(N (O 0x10189f70728d5994130047a260a19049c31630648c4986c96cf55b08582368b21151d39750868e) ev dm az aF))&&(N (O 0x10189f70758d2994131408de7465cc2d84521438e12c944f75b5d508582368b51121d397) kc dm az aF)))&&((((N (O 0x40131f3473cd3994532841a23ca25021c2d620061e3866cc6987523c322109b1553856a308b21181d69751a) ry ml ak ah)&&(N (O 0x40135f44730d3993d35843e25ca49051c55650039e74660c6986d25436e114950f09b5056a368b39181d0973a0688) uy ml ak ah))&&(N (O 0x60165f6c770d7596930046220ca01015c09678075e84660c8d88128436e16cf2db2158c57513978026a068e) 184549387 cp ao ah))&&(N (O 0x2c129f18d2192531441622ca01009c0d674009e20660c6986d244376120968f39b6955c546320b39151d6973826a0) 647653760 rq az bd)))&&(((((((N (O 0x2c115f5c78cd45975318402248a79031c61648019e60648c2030a150980f39b6955c52e374b5d150222068850e) 14380416 rq az bd)&&(N (O 0x64d08482220a69039c51660c6cf751) dc dc bu az))&&(d5 dc 10 14 bu))&&(N (O 0x24885a3e05426ce0d48dd4635c579831e4803db3e17d935f4c189c422584) de cy ao ak))&&((((d5 de 10 14 bd)&&(d5 de 10 14 (B 3823)))&&((B 3823).all (fun a=>ao.contains a)))&&(d5 de 10 14 be)))&&((((be.all (fun a=>ao.contains a))&&(d5 de 10 14 bo))&&(bo.all (fun a=>ao.contains a)))&&(d5 de 10 14 ao)))&&((((N (O 0x1404462cc5d27588de3471422c844e5d475a8e01434492cf5d575b8e11442ca4505d675c8e244b) mw fw al ai)&&(N (O 0x5c01462cc4527588de4c14c74cd5420c824e3d46da8604435c914f2d575b8e11442ca4505d675c8e25c55cb5d1) 11012736 ty al ai))&&(N (O 0x14d5df4472c18d975308e52008851a2cf7611494435db8d51105a210a59c00c49e006498) ma en al ah))&&(N (O 0x5c01462cc4527588de5410c724d3d36d985f4425c814e2d475a8e03c35492c444a5d015675c8e2) qd gq al ai))))&&(((((((N (O 0x54149f5c74cd5995136c462274a5906960c00de14654c6d80928438c908f8158c55d121750e) iq cp aq ah)&&(N (O 0x4c159f48754d5d95135c472260a6d075c69648061e24c2d82125035e120950f15b0956857635d18176a050e) kf df aq ah))&&(N (O dy) qm uD aF ax))&&(N (O 0xc185f2473cd6d95530c486224a3d06dc556) gf dm aF aF))&&((((aF.all (fun a=>al.contains a))&&(aF.all (fun a=>aq.contains a)))&&(d5 dg 10 14 aF))&&(N (O 0x8181f20750d39969308482220a69051c39648c49854f55b5d15dd) dc dc bt az)))&&((((d5 dc 10 14 bt)&&(N (O 0x60119f30748d0197937042a240a59031e4866c32613c954f7452e344b5d168222038850e) de cy aq ak))&&(d5 de 10 14 (B 3575)))&&((B 3575).all (fun a=>aq.contains a))))&&((((d5 de 10 14 (B 3831))&&((B 3831).all (fun a=>aq.contains a)))&&(d5 de 10 14 bj))&&(bj.all (fun a=>aq.contains a)))))&&(((((((d5 de 10 14 bn)&&(d5 de 10 14 aq))&&(N (O 0x2c129f18718d25921314416200a2d00dc0965c009e48620c5585128c31610895cf15b81574580b09169750e) dg ei aj ah))&&(N (O 0x2c125f28d1992134443e231c3965c055e20638c4985121431612c944f5db0958c509d81751a) uk es aj ah))&&((((N (O 0x2c11df28724d1992135c422258a55049c51644025e5463cc3d83921432e15c914f45b0958c552320b2115dd81780238851a) uX df aj ah)&&(N (O 0x2c129f18724d19921344442230a3d025c3965c039e48654c2185121434615c914f2db0958c538b09d81751a) ox df aj ah))&&(N (O 0x2c11df28718d25921374426270a6106dc69644019e6063d83921432e174944f15b0958c574b817802220688) rt df aj ah))&&(N (O 0x2c11df28718d2592131442e214a0100dc09644019e4463d83928c31612c944f15b8157452e3697682220688) 166440 df aj ah)))&&((((N (O 0x2c129f18724d19921344442230a3d025c39614045e1460cc2d80928c33e14498db8157454636976823a0688) pb df aj ah)&&(N (O 0x1c02462cc25221829e0c714d0d309911f1423c844e2d445a4205495cf2db5a11442ca7505d645c4625cb8d1) 2730 gq aj ai))&&(N (O 0x2c125f28d1992135c456220a59049c5164403de20650c5183921431612c95cf45b0958c50915dd81780251a) uj ci aj ah))&&(N (O 0x2c125f28718d2992134443e240a31019c3965c055e38648c2185121431614495cf2db0958c55cb09109d81738851a) ms ci aj ah)))&&((((N (O 0x2c125f18d2992134443e218a31031c3961400de2c614c4580928c38cf8db8155c582320b09139d51738251a) uh fm aj ah)&&(N (O 0x28125f2cd1992130e215001c0961403de2c644c4583928cf8db81508582320b5d139d51751a) sd pv aj ah))&&(N (O 0x1c119f28720d2592d324462270a6906dc75620031e68638c3d84526c322108f1556853a308b81121d39750e) rr kq aj ah))&&(N (O 0x2811df18720d2592d32a200a0900dc1561402de48650c5585d21435e12c980f5db8d52e36915dd22050851a) ui kq aj ah))))=true:=by decide +kernel
lemma c2:((((((((((N (O 0x2c129f18d25921374472224a6106dc69644061e3d83928c36e18157630976a0) rp ei aj ah)&&(N (O 0x4804c15025435845c5) 798912 gq ai ai))&&(N (O 0x6c074668c65271e5415c750d59f3c24484201491218ca) dg dg bc aF))&&([bx,bR].all (fun r=>(bR::[bx]).contains r)))&&((((aj.all (fun a=>a==bx||bl.contains a))&&([bx].all (fun r=>(bx::[]).contains r)))&&(N (O 0xdf14700d1190930c48628ca79085c8163de4463d83926e17496957632176a0) ro eb al aj))&&(d5 ro 11 14 (B 2043))))&&(((((B 2043).all (fun a=>al.contains a))&&(N (O 0x10101f0870cd1591138847a280a8508dc01680019e20624c2d80928030a150954f5db2158c52e368b5d1697520388) 920128896 uF be aF))&&(N (O 0x10189f58728d7194130047a248a19061c31608081e50620c69839254954f08582350b21169d39738850e) ev dm aN aF))&&(N (O 0x1418df5c744d7592d358a08081e50638c69821208382120938f69b515508) js dm bc aF)))&&((((N (O 0x1cd1df28e42088810271a59488f2a140910371b5952d04628ca14475c5d62d12e318c19e) ug lh ah ah)&&(N (O 0x44e8e02c814275a5d444f8e12c914375b5d5) 13312000 lh ah ah))&&(N (O 0x64d65f64774e4608c81422da5d42cf7614491438db5d58d02e274a14445c5d660c61e606) kf ew ah ah))&&(N (O 0x64d70e8a028810241a59440f8a128910371b59571075160c) ld ew ah ah)))&&(((((((N (O 0x4c14df4c74cd5c41628ca2d075c45650009e80620c6983924435e11498cf75b2d538552308b81169d217) 647495680 df ah ah)&&(N (O 0x1cd1df20e22024f2612902a22d12e318c19e) 102236544 ew ah ah))&&([4032,cv,bw].all (fun r=>(4032::[cv,bw]).contains r)))&&(ah.all (fun a=>a==cv||aN.contains a)))&&(((([cv,bw].all (fun r=>(cv::[bw]).contains r))&&(ah.all (fun a=>a==bw||be.contains a)))&&(N (O 0x48c10128758d41371989f50e54f5d1) dc dc an ah))&&(N (O 0x30139f3c744d4594136046a26ca75045c45609e0c614c1581520838218098cf39b69508522380b81121d397520688) oi kq ak ah)))&&((((N (O 0x40135f44730d3993d35843e25ca49051c55654049e14654c0980d23c35618c981b5c54635d121d5023a050e) 13844532 ml ak ah)&&(N (O 0x40135f38730d4593d35843e250a4905dc55650039e20620c2d825254326108950f15b50522380b39121d0973a0688) 13847808 ml ak ah))&&(N (O 0x40131f4473cd3d939370462274a6d03dc6963c03de1460cc6d80926c33e18c98157457637512176826a068e) 839065650 ml ak ah))&&(N (O 0x40131f3c744d4593932841a224a2d03dc21624025e0c614c2d80923c32e16c974f45b69574546381720222068868e) 302064786 uK ak ah)))&&((((N (O 0x40135f3073cd45939342200a0d015c09631e24c2d82123e18db8154636973a0) uY df ak ah)&&(N (O 0x40135f3073cd39945358446248a55051c5d650039e6066cc6987525c35615095cf09b1554455e338b81d80268850e) qp df ak ah))&&(N (O 0x40131f3c744d4593932841a224a2d03dc21620049e5465cc39851224322114f2db09508552320b5115dd8173a051a) nf df ak ah))&&(N (O 0x40131f3c744d4593937046226ca75045c69668049e5465cc3985124436a144914f75b09538552368b5115dd81780250868e) ld df ak ah))))&&(((((((N (O 0x7cd85f8c778181989380e6e074860271484f4493034158d04622ca18475c2d679132314b00561d19778c480) 23991418880 ew ar ah)&&(N (O qg) 369190294 fy bk au))&&(N (O 0x8139f20780d51969342259c31e4983e155b4635dd) 5858710 fy bk au))&&(N (O 0x10028640c59271889e08120738d51369981f10228840e59471a8a010328940f59571b8a1) 83220 gq an ai))&&((((N (O 0x28d89f10758171941320e08850210f8a158940371b29559058a5842d114b5c518c006480) uL ew an ah)&&(bk.all (fun a=>an.contains a)))&&(bk.all (fun a=>ak.contains a)))&&(N (O gh) gb dg bs ax)))&&((((N (O gh) gb dg br aF)&&(N (O ij) ky co V V))&&(N (O 0x28058640c11271889e2c15c744d1537598df58210840e29471a8a05c314944f2d575b8e1) 12782592 gq an ai))&&(N (O 0x28841a8a010270e59445d28671889e10040c59228941b8a110370f59528771989f10140d59341c) 805506048 it an ap)))&&((((N (O 0x58070640c11229889e4c164710228840e59471a8a058370940f11529b8a15c574b) ld gq an ai)&&(N (O 0x40159f28710d89971372259c30049e4983c356155b4455e35dd38252051a) nf cp an ah))&&(N (O 0x40111f70788d29959388442230031e6063c33e16c944546374b3823a0688) lf cp an ah))&&(N (O 0x40111f28788d71959388442230031e3c33e14454633823a0) ts cp an ah))))&&(((((((N (O 0x28010640c59271889e2c114744d5d37598df10228840e59471a8a01432c944f5d575b8e12842c5) uY gq an ai)&&(N (O 0x58d89f28770111941350e68240f8a128910371b5955907045d174548c600) 5324820 ew an ah))&&(N (O 0x58d89f28710171941350e40f8a128910371b5955905d148c) qp ew an ah))&&(N (O 0x88111f70758d29941378060648c8436c954f8050a368b51121d397) 374865942 mz an ah))&&((((N (O qj) 5857302 kw an ai)&&(N (O 0x10028640c71259889e08120738d69351981f10328940f59571b8a1716757) 369188886 kw an ai))&&(N (O 0x70d11f5874018992936ce0e05483c285a25484f6c37501625ca4448dc2d61517635cb74560c01e486600) oi pm an ah))&&(N (O 0x30179f18700d49961338482220a09051c69608382120938f69b5154455dd38251a) md ei ai ah)))&&((((N (O qj) 14380470 md an ai)&&(N (O 0x40189f28710d71959338081e20608c69851208382120938f69b515445382) gb ei an ah))&&(an.all (fun a=>a==63||br.contains a)))&&([63,4032,cv,bL,bw].all (fun r=>(63::[4032,cv,bL,bw]).contains r))))&&((((an.all (fun a=>a==4032||bs.contains a))&&([4032,cv,bL,bw].all (fun r=>(4032::[cv,bL,bw]).contains r)))&&(an.all (fun a=>a==cv||bk.contains a)))&&([cv,bL,bw].all (fun r=>(cv::[bL,bw]).contains r)))))=true:=by decide +kernel
lemma c4:((((((((((an.all (fun a=>a==bw||bu.contains a))&&(an.all (fun a=>a==bL||bt.contains a)))&&(d5 db 11 14 bk))&&(d5 cy 10 14 bh))&&((((d5 cy 10 14 az)&&(d5 cy 10 14 aN))&&(d5 cy 10 14 bg))&&(d5 cy 10 14 ak)))&&((((d5 eb 11 14 (B 2045))&&((B 2045).all (fun a=>aj.contains a)))&&(d5 gb 10 14 bs))&&(d5 eb 11 14 (B 3581))))&&(((((B 3581).all (fun a=>aj.contains a))&&(N (O 0x30179f18700d49961340459c38382120908f51b6954455dd) uG eb aj aj))&&(d5 uG 11 14 (B 3837)))&&((B 3837).all (fun a=>aj.contains a))))&&(((((((d5 eb 11 14 bc)&&(d5 eb 11 14 bl))&&(d5 pp 12 14 aj))&&(d5 ro 11 14 (B 2046)))&&(((((B 2046).all (fun a=>al.contains a))&&(d5 gb 10 14 br))&&(N (O 0x48060c4c164d5422486ce0d43da8605847105c5751) dg md ai ai))&&(N (O 0x5c07462cc1524588de4c164764d5426c824e0d43da8603c96cf58470a71044b751) dg md al ai)))&&((((N (O kx) kn fm ah ah)&&(N (O 0x2400c63cc6d285855e0c12473cd8535596df2c214844e7548da5e01432c944f8d55db76128471689c2c58d78dd) em eo bi ax))&&(N (O 0x14014610c0d209805e8c18c788d8538192c214828e25415a8e05c35c958f5db44444a45c745) sr cu bj bf))&&(N (O 0x34764d40a7101408de44674c2d85d23c96cf74b75138868e) nj cu V V)))&&((((N (O 0x1408de2c644c7585d21438e12c944f75b5d5) lk es ah ah)&&(N (O 0x1cd4c14d920e50251a2cf8e14495c315b7554508e22ca7445dc1562d118c480498) sn en ah ah))&&(N (O 0x10d0df14708101909328e2602c82c219a15458f5615c914349b2d55a244a44431c4562e35c579d49e486480) dn pe ay ah))&&(bq.all (fun a=>ay.contains a)))))&&(((((((N (O 0x8d0df14710101911320e2602c828219a15414f5615c958349b1151904a274a70461c0165d162360b48579d01760c49e006) 45108338730 pk aN bn)&&(N (O 0x8410df2473cd6d95538040a220a39069c51608081e20638c6985128050a320b39169d517) kt dd V V))&&(N (O ff) 172074 df ah ah))&&([63,cv,bL,ca].all (fun r=>(cv::[63,bL,ca]).contains r)))&&((((ah.all (fun a=>a==63||bq.contains a))&&([63,bL,ca].all (fun r=>(63::[bL,ca]).contains r)))&&(ah.all (fun a=>a==bL||bj.contains a)))&&([bL,ca].all (fun r=>(bL::[ca]).contains r))))&&((((ah.all (fun a=>a==ca||bi.contains a))&&([ca].all (fun r=>(ca::[]).contains r)))&&(N (O 0x48d5df5074c159955300e16008854211a0d478f8e11495c389b8d531046200a48431c7961912e35c501d60c01e486) nh dn aq ah))&&(N (O 0x64074660c6d269871e4c15c76cd55351959f54214850e0d455a1206c344954f4215848ca7107165c5751757) dg md ao ai)))&&((((N (O mf) ng dr V V)&&(N (O 0x8410df6c724d3d95530c48623ca6d025c5568400de2463cc6d85526c96cf8c574b75180268868e) mb cp aw ah))&&(N (O 0xcd3df8472416d955300e32078818261a49424f0e119002230a78461c4967911a300b30561d497) mo ew aw ah))&&(N (O 0x8410df2473cd6d95530c486224a3d06dc5568400de2463cc6d85528c5802) ie cp aw ah))))&&(((((((N (O 0x2400c654c3d26d885e2c11475cd4537598df0c22483ce5546da8601432c944f5d575b8e12c414a5d045675c8e2) qd gq aw ai)&&(N (O 0x54185f2476cd0d93d34847a218a61001c31630049850382120968f09b3955c57515dd68250e51a) dg gb aw ah))&&(bf.all (fun a=>aw.contains a)))&&(aw.all (fun a=>a==ca||bf.contains a)))&&(((([4032,bL,bw,ca,bx,bR,bz].all (fun r=>(ca::[4032,bL,bw,bx,bR,bz]).contains r))&&(N (O me) lx ci V V))&&(N (O 0x60165f70774d6d969300462200a1500dc09648069e0865cc5585126836e15498cf8150856a350b51181d21720250e) 460062747 co V V))&&(N (O jl) gy er V V)))&&((((N (O qi) jb ds V V)&&(N (O 0x34764d0047a230a61019c4961408de44674c2d85d23c96cf38868e) nh ds V V))&&([63,4032,bL,bw,bx,bR,cs,bz].all (fun r=>(63::[4032,bL,bw,bx,bR,cs,bz]).contains r)))&&([4032,bL,bw,bx,bR,cs,bz].all (fun r=>(cs::[4032,bL,bw,bx,bR,bz]).contains r))))&&(((([4032,bL,bw,bx,bR,bz].all (fun r=>(4032::[bL,bw,bx,bR,bz]).contains r))&&([bL,bw,bx,bR,bz].all (fun r=>(bw::[bL,bx,bR,bz]).contains r)))&&([bL,bx,bR,bz].all (fun r=>(bL::[bx,bR,bz]).contains r)))&&([bx,bR,bz].all (fun r=>(bR::[bx,bz]).contains r)))))=true:=by decide +kernel
lemma c0:(((((((((([bx,bz].all (fun r=>(bx::[bz]).contains r))&&([bz].all (fun r=>(bz::[]).contains r)))&&(N (O dy) 49085156205 cm V V))&&(N (O mv) tg fr V V))&&((((N (O 0x68151f80720d3990936c456284a2503dc0d63c00de54684c2586d23830a150980f21b69550522338b69109d817) uO dd V V)&&(N (O jl) gy er ah ah))&&(N (O 0x88111f28740d5997138040a220a39051c69680009e20638c51869208382120938f69b5158050a320b39151d697) gz ci V V))&&(N (O 0x68175f7076cd6132042e225019638045e2463cc6d83d28038e12c98cf75b4555055e352050e) fj nq ao ah)))&&((((N (O 0x68175f64770d6d961338446270a3dc3165005de6065588038e174944f8db5d52052e3220688) 57797512565 dn ao ah)&&(N (O jm) ko cp ah ah))&&(N (O jm) sl co ah ah))&&(N (O mt) fh co ah ah)))&&((((N (O gj) ux pi aj ah)&&(N (O ri) np lh ah ah))&&(N (O 0x1cd20e2cf8e144914375b5d529018c) pn en ah ah))&&(bi.all (fun a=>ah.contains a))))&&(((((((bj.all (fun a=>ah.contains a))&&(N (O 0x7c805a1e04c264e3548cb15d5c55d11c64d87de34004c6527c935b1e16434cf05588a11c584590) lq gk V V))&&(N (O 0x8c181f80788d8597934443a238a3dc3165c051e5065587436a16890a308b220) fj fc ar ah))&&(N (O 0x4c14c74cd4d958458a59059c5c08de1462cc4587527438e15c914f2db45544574b5d15dd50250850e51a) 53700198400 es ah ah))&&((((N (O 0x2c11df28720d1992531442e214a09001c0d68c015e2c680c15885244322108938f81b3957452e369181780268850e) 2470 fd V V)&&(N (O fq) 53700201650 s6 ah ah))&&(N (O 0x8c181f80778d8598937446a284a6106dc6d644039e3863d83d25c352168955b0a308b5dd220) cq pg ar ah))&&(N (O 0x8115f10700d0d90932042e219025c21638045e3d83925035e120938f55b0958055dd817682) cq pg ay ah)))&&((((N (O dz) fj fc ap ah)&&(N (O 0x8181f20738d5196931448e22ca4505dc7561408de2c644c7585d21438e12c944f5db755) pt nq ap ah))&&(N (O 0x30861a02078248e19434b65d0637c54d11d748648c3c90e154f4c74cd40a122590) fj pt ai ap))&&(N (O 0x2c121f28718d2992538c482280a79021c85614009e8c614c2d80d27436a12092cf81b8154453a308b39d097520688) ky ib be bd)))&&((((N (O 0x88111f28740d71959378402218a31061c49680009e20638c69851208382120938f69b5158050a320b39169d517) fy ib be bd)&&(N (O 0x8c115f2c744d7595d388480009e20638c69851208382120938f69b515802) gx ep be ax))&&(be.all (fun a=>ah.contains a)))&&(N (O nx) 637536640 it aj ap))))&&(((((((N (O ij) jt ci aj ah)&&([63,4032,bw,ca].all (fun r=>(63::[4032,bw,ca]).contains r)))&&([4032,bw,ca].all (fun r=>(ca::[4032,bw]).contains r)))&&([4032,bw].all (fun r=>(4032::[bw]).contains r)))&&((((N (O 0x88111f70740d2995937806068436c98050a368b39121d517) cq cq an ah)&&(N (O 0x8c115f4475cd7592d31448e25ca2d075c45680009e38650c6982128c31612c944f75b5d544b5d150850e) ru kq al ah))&&(N (O 0x1f1070cd1590931a22502dc21684c8d88121438e12c96cf75b69575139768e) nm cu V V))&&(N (O 0x9a15d1c60587de64034c4d21c965b7e104334f4d505911c) jt gk V V)))&&((((N (O 0x80809a8cb15d7c60581de64034c4d21c965b7e104334f4d57c705988a11c) gx gk V V)&&(N (O jj) kr ci V V))&&(N (O 0x8181f38768d21951340a7101408de44674c2d85d208382168920f39b51574b751) my ci V V))&&(N (O 0x68181f08738d21951370470a7408de14644c2d85d220382168938f09b5152c574b) ph ci V V)))&&((((N (O 0x8181f38720d6995131448e244a2d075c5d608081e20638c6985121438e12c944f75b5d508582338b21169d517) sy fd V V)&&(N (O 0x8c115f2c774d4595d38040a220a69039c5161408de2c644c7585d208382120938f69b5158c575180268e) sx fd V V))&&(N (O 0x68175f64760d7196d32042e270a1902568008de7468cc2d885208316168980f21b095385463817502) sj co V V))&&(N (O jj) fy co V V))))&&(((((((N (O 0x3c135f40738d3194530c43e20ca09001c15684039e3c680c3988d22430a120f21b2d520582308b69139d3976a050e) 57358 fd V V)&&(N (O 0x10d41f28788171959314e4602c88c275a5d488f12128940371b5958d01622ca44475c5d68d116300c01e) lk 57358 V V))&&(N (O 0x8181f38750d21969308482250a69039c2161408de4465cc2d87521438e15c974f45b2d508582368b21151d39750868e) lr cu V V))&&(N (O 0x1f0c714d1190930c41a224a2d025c2168468cc8588126c974f69574b397688) 25081937943 cu V V))&&(((([63,4032,bw,ca,bx,bR,cc,cj,bz].all (fun r=>(bz::[63,4032,bw,ca,bx,bR,cc,cj]).contains r))&&([63,4032,bw,ca,bx,bR,cc,cj].all (fun r=>(bR::[63,4032,bw,ca,bx,cc,cj]).contains r)))&&(V.all (fun a=>a==cj||an.contains a)))&&([63,4032,bw,ca,bx,cc,cj].all (fun r=>(cj::[63,4032,bw,ca,bx,cc]).contains r))))&&(((([63,4032,bw,ca,bx,cc].all (fun r=>(bx::[63,4032,bw,ca,cc]).contains r))&&([63,4032,bw,ca,cc].all (fun r=>(cc::[63,4032,bw,ca]).contains r)))&&(V.all (fun a=>a==ca||ar.contains a)))&&(N (O 0x8181f20738d5196930047a218a31049c6160c085e2463cc5586d255b5dd) 50478189551 ck V V)))&&((((N (O 0x50850e54b6dd8630c52513d748648c3c954f4c74cd58a590) th lr V V)&&(N (O 0x50058654c4d85de6817076cd75f1080ce16010328928f59571b2e140a46244b) 255590415 fr V V))&&(N (O 0x1f10714d0d90931a22d025c2168cc85881274f695397) td cu V V))&&(N (O 0xc885a6e02423ce55424b6dd8630c53d15570067980c985b0477d910a89c) 14176747533 eo V V))))=true:=by decide +kernel
lemma c1:((((((((((N (O 0x1488da7602c244e5d40067980c985b0477d910a89c) pw eo V V)&&(N (O 0x4c164d4847a218a61031c01650382120968f39b0955c5751) qn jg V V))&&(N (O 0x48861a02078218e3144cb65d0637c51d135730648c5490e154f3474cd58a122590) pt fj ai ap))&&(N (O 0x50850250e54b6dd8632450d13d748648048c3c95434c74c14cd58a584590) 14180155392 eo V V))&&((((N (O 0x78101f18730d6194930047a218a31061c4967808438c5802) rc cp ai ah)&&(N (O 0x60c61264d65368e6946cf6d5710716751757) og gq ai ai))&&(N (O 0x48678c79808150780d21339969f68e81a54984f85b58a89089c5cb8d18dd) 5370019845 gq ai ai))&&(N (O 0x78101f48718d31961388458a59059c8400de54624c3d86d28030a150920f39b69508582320b39169d51780250850e51a) pu os ai ah)))&&((((N (O 0x810df10714d0190932042622d019c21680085e2468cc8580d25035612095cf51b0953855e35dd397682520) te cu V V)&&(N (O 0x78101f18730d4996130047a218a31061c4967804988030a120938f51b69508582320b39169d51780251a) oz dd V V))&&(N (O 0x4c165f64764d48462278a19031c01631e6065036a180920f39b0950853a368b81121d51750222038868e) ou dd V V))&&(N (O 0x78c7cd80e84f8908d1) oy fr V V)))&&((((N (O mf) ib co V V)&&(N (O 0x60149f18778d0193136c456224a8500dc3d631e48c3e154f7455e35d168252050e) se co V V))&&(N (O mu) ti er V V))&&(N (O 0x8410df2473cd6d95530c486224a3d06dc55680009e20638c69851284308582320b39169d517802) 15267267470 co V V)))&&(((((((N (O jk) 7518028231 co V V)&&(N (O 0x8181f20738d5196930047a218a31049c6160c085e2463cc5586d208382120938f69b51508582320b39151d697) 13962052429 co V V))&&(N (O 0x5416df24784d0d93d348462218a79001c31650069e20680c0983923c33e16cf55b80552320b09139d6976823a050e51a) 221512525 co V V))&&(N (O 0x4c165f4cd5046a220a09081c39648061e48c38382120950f69b0950856a320b39181d51750250e) 7635468736 co V V))&&((((N (O 0x68151f20708d8193938043a220a69051c0966c055e2460cc8583d25030a120980f39b69508582320b39169d51768252068e51a) 15270937472 co V V)&&(N (O 0x8410df2473cd6d955388480009e20638c69851208582320b39169d517802) 15270937486 fo V V))&&(N (O 0x8181f20738d51969308482220a39069c5160c085e2463cc5586d208582320b39151d697) 14180156237 fo V V))&&(N (O 0x78101f18730d49961388459c8030a120938f51b69508582320b39169d51780251a) 7635468743 fo V V)))&&((((N (O 0x11f14700d0d909300442244a3103dc39631e8c68588123e17496954632173a0) 16357786575 ob V V)&&(N (O 0x8111f1470cd01909338442244a3d031c0d68003de8c684c3d83925035215c954f39b0952054635d15dd217682520) 16110060495 ob V V))&&(N (O 0x60171f74764d6d96937848ca71085c81648081e5c668c55851250382114954f51b0955c57515dd21768250e) 255591375 ob V V))&&(N (O 0x48048660c5410c76cd2533d985f2425483ce0d46da8606cf58458a7105c55cb751) mo gq ai ai)))&&((((N (O 0x60101f78718d49931370472270a71059c6c00de84624c5583d23c35616c974576374b7515dd6826a068868e51a) oh df ai ah)&&(N (O 0x60c64d10228870e59441a8a010328940f59571b8a1710751) oo fw ai ai))&&(N (O 0x60179f18730d0194937046c3745682) df df ai ah))&&(N (O jn) jv ci ai ah))))&&(((((((N (O 0x78101f18748d3196130047a218a61049c31678084354f55b8c55d15dd80250e51a) mq fd V V)&&(N (O 0x1f1070cd1590930047a278a8508dc81619e24c2d821226145b3952e3697220) tj fd V V))&&(N (O 0x78188784d8d98130047a200a0d015c09648081e08654c5d851208382150950f2db21520582308b51151d39738251a) mq es ar ah))&&(bp.all (fun a=>ai.contains a)))&&((((ai.all (fun a=>a==ca||bp.contains a))&&(N (O qi) jb ds ai ai))&&(bo.all (fun a=>ai.contains a)))&&(N (O 0x7c088678c8128588de1077cd0930d915f58880e55a5e070984f7618902e28d1) de cy ai ak)))&&((((ai.all (fun a=>a==bw||bo.contains a))&&(N (O dz) fb fb aw ai))&&(d5 fb 12 14 (B 3582)))&&((B 3582).all (fun a=>aw.contains a))))&&((((N (O di) 77843 es ah ah)&&(N (O 0x4c135f4c74d958442258a59c48031e4864985433e154955b5c54635cb5dd5023a050851a) 5058560 es ah ah))&&(N (O 0x30f7a118900361b4953107a218a00461c496) qa en ah ah))&&(N (O 0x3107a218a00461c4963117a318b00561d497) mg jq ah ah))))&&(((((((N (O 0x6476886c970a3117a360b00519d497) ds pe ah ah)&&(N (O qi) jb ds ah ah))&&(N (O di) uJ ds ah ah))&&(N (O 0x4c14d950251a40f8a128958311b71570459c5c55dd480498) lj en ah ah))&&((((N (O mu) ss gr ah ah)&&(N (O qf) 443129882 er ah ah))&&(N (O 0x64764d1448e274a2d045c5d60c085e6c624c3d85521438e144974f2db5d574b75168868e) su co ah ah))&&(N (O 0x4c150240f8a128958371b1155c5480) 54539264000 su ah ah)))&&((((N (O jp) ep ci ah ah)&&(N (O 0x4c14c758458a4804865435495c55cb502508) sk fa ah ah))&&([cv].all (fun r=>(cv::[]).contains r)))&&(N (O dz) sg gl ap ah)))&&((((d5 sg 12 14 (B 3838))&&((B 3838).all (fun a=>ap.contains a)))&&(d5 gl 12 14 bq))&&(bq.all (fun a=>ah.contains a)))))=true:=by decide +kernel
lemma c9:((((((((((d5 fb 12 14 (B 4030))&&((B 4030).all (fun a=>ai.contains a)))&&(N (O 0xcd85f2473c16d955300e7a018830261a494110151) cy cy ay ak))&&(d5 cy 10 14 ay))&&((((d5 ro 11 14 al)&&(d5 ct 12 14 an))&&(d5 fb 12 14 aw))&&(d5 sg 12 14 ap)))&&((((d5 gl 12 14 ah)&&(d5 fb 12 14 ai))&&(N (O 0x38020608c51269881e3c12470cd5536d985f404445) qs fr V V))&&(N (O ft) 50163878830 cq V V)))&&((((N (O 0x8181f20738d5196930047a218a31049c61655b5dd) nn cq V V)&&(N (O 0x40111f88758d29971358442258a71030031e30648c4983c33e13c954f55b44546344b5d15dd3823a038850e51a) 4792338 fd V V))&&(N (O 0x4c14c74d958458a59c48048649854354955b5c55cb5dd50250851a) 19332145152 fd V V))&&(N (O 0x4c14c74cd4d95c48e214a2d045c7567408de5c614c2d84524438e17495cf15b2d52c544b7515dd50250850e51a) lj ci V V)))&&(((((((N (O ff) en ci V V)&&(N (O qh) em dd V V))&&(N (O 0x38d81f20708151969330f7a118900349b61559c5dd) 57797726261 gr V V))&&(N (O 0x2c145f74714d5d98d328442270a71059c2403de6c60cc5588527431615c92cf8db4558c576344b5d12023a068868e51a) rn dr V V))&&((((N (O di) cy de V V)&&(N (O 0x4c149f5075cd5995534847a280a8d079c85654055e08614c4980d25030a12092cf81b21508552368b75121d81780238851a) pu fm aq ah))&&(N (O gj) ru fm aj ah))&&(N (O 0x7888da84288e7d460b6c571165724028c1d210f05558d) lp pj ar ap)))&&((((N (O io) kz ci V V)&&(N (O jk) ra ci V V))&&([63,4032,bL,bw,ca,bx,bR,cc,bz].all (fun r=>(bw::[63,4032,bL,ca,bx,bR,cc,bz]).contains r)))&&([63,4032,bL,ca,bx,bR,cc,bz].all (fun r=>(63::[4032,bL,ca,bx,bR,cc,bz]).contains r))))&&(((([4032,bL,ca,bx,bR,cc,bz].all (fun r=>(ca::[4032,bL,bx,bR,cc,bz]).contains r))&&([4032,bL,bx,bR,cc,bz].all (fun r=>(4032::[bL,bx,bR,cc,bz]).contains r)))&&([bL,bx,bR,cc,bz].all (fun r=>(bL::[bx,bR,cc,bz]).contains r)))&&([bx,bR,cc,bz].all (fun r=>(bR::[bx,cc,bz]).contains r)))))&&((((((([bx,cc,bz].all (fun r=>(bx::[cc,bz]).contains r))&&([cc,bz].all (fun r=>(bz::[cc]).contains r)))&&([cc].all (fun r=>(cc::[]).contains r)))&&(N (O dz) 50175937454 cn V V))&&((((N (O 0x6816df74770d6133843e244a31650055e5c62032612c944f75b5d58052e3220) 50176122926 ck V V)&&(N (O mf) 51254397935 ck V V))&&(N (O 0x4c149f5c758d51955358432244a39c3d650061e74638c6986d25c37612c944f21b2d52056a368b39181d817682520) 42540625959 ck V V))&&(N (O 0x4c149f50758d5d955358432238a45c3d654055e0863cc1580d25618098db5c55e368b502520) uw pi aq ah)))&&((((N (O 0x60165f6c774d7196934846a254a5d059c51678051e8468cc6988125036a150914f81b09568582350b51109d21780268850e) qo nq ao ah)&&(N (O iw) db dp ao an))&&(N (O 0x30141f4473993d34845a25ca3d051c55649e1460980d25618c981b5e321d520) md ei ak ah))&&(N (O 0xdf14700d1190936e274a6106963de4463928c9815217) ei ei ay ah)))&&((((N (O 0x1f1070cd1590930047a278a8508dc81619e24c2d82121432e18c96cf75b69575139722068e) qo fc ay ah)&&(N (O fg) oa ci V V))&&(N (O 0x8068620c39251881e08150768d21339981f38850e6946c96cf6d514474a2d04565dc8e25cb751) ql ev V V))&&(N (O 0x8139f80720d51969342240a59c08021e38680c69851208382120938f51b6950853a380b21169d51722038851a) 352407573 dd V V))))&&(((((((N (O 0x18861a7a030200e4944453c3341404) mj gk V V)&&(N (O 0xc604c11209815e3c741339945f6c87147602952e15e2) 385970199 fr V V))&&(N (O 0x8181f20738d51969359c08081e20638c69851208382120938f51b6955dd) 889412981 jg V V))&&(N (O 0x30179f18700d4996130047a218a31061c49630049838382120908f51b6954455dd) 654473703 jg V V))&&((((N (O 0x1f1470cd1190930047a28ca85079c8160c031e4463cc8583927496cf6954637512173a068e) 922972215 fo V V)&&(N (O 0x4c135f4c758442258a48031e4865433e15495c54635cb5023a0508) ol ci V V))&&(N (O 0x38d81f08750121969344e8e01485c22da75444f8e17492c35db15510a58459c006480498) kc ev V V))&&(N (O 0x4c135f4cd58442259048031e48c5433e154f5c54635d15023a050e) oj co V V)))&&((((N (O 0x2c145f5c714d7598d328442258a59018031e48648c5c31618c92cf75b4558c52e344b5d12023a050850e) nz co V V)&&(N (O 0x4c149f5c758d51955358432244a39c3d650061e74638c6986d254352114909b0856a368b39181d517502688) oc co V V))&&(N (O 0x4c165f4cd4d95046a220a09039c81648061e48c4988033a120950f09b6956850a320b81151d39738252068e51a) ot co V V))&&(N (O 0x2c175f5c714d4598d32046a250a09039c81618061e48648c4985c34618c92cf15b7555053a380b21109d69738252038868e51a) od co V V)))&&(((([cv,bL,cj,bz].all (fun r=>(bz::[cv,bL,cj]).contains r))&&(V.all (fun a=>a==cv||ak.contains a)))&&([cv,bL,cj].all (fun r=>(cv::[bL,cj]).contains r)))&&([bL,cj].all (fun r=>(bL::[cj]).contains r)))))=true:=by decide +kernel
lemma o3:((((([cj].all (fun r=>(cj::[]).contains r))&&(N (O iw) db dp V V))&&(([63,4032,cv,bL,bw,bx,bR,cj,bz].all (fun r=>(bR::[63,4032,cv,bL,bw,bx,cj,bz]).contains r))&&(([63,4032,cv,bL,bw,bx,cj,bz].all (fun r=>(cj::[63,4032,cv,bL,bw,bx,bz]).contains r))&&([63,4032,cv,bL,bw,bx,bz].all (fun r=>(bx::[63,4032,cv,bL,bw,bz]).contains r)))))&&(([63,4032,cv,bL,bw,bz].all (fun r=>(bz::[63,4032,cv,bL,bw]).contains r))&&((N (O dz) 1056698302 ct V V)&&(N (O 0x3c00c684c2525586de3413477cd7d37d940210888e29459a7204431498cf2d55db7617448ca5d045615c2e22c55cb5d17578dd) 48330181485 rn V V))))&&((N (O 0x28d25f2011992d310e0e001a15488f79b8d531c45649d) 60144455168 pd V V)&&((N (O 0x3c00c684c2525586de8413c76cd0d325955f6c284854e3d40da2604431498cf2d55db76140440a89089689c2c55cb5d17578dd) 64440241980 rn V V)&&(N (O 0x28d25f2011992d370e6e018868261a75488f6c379b8d570431c45674549d600) 50176122880 64440241980 V V))))=true:=by decide +kernel
lemma i8:(((((((a3 cp uf tb 255 0 0 4 Oi)&&(a3 gq 8385 4098 255 0 0 4 Oj))&&(a3 fw 1335296 528384 255 0 0 4 Ok))&&(a3 df 301989905 rh 255 0 0 4 Ol))&&((((a3 es 2147483665 s9 511 0 0 4 Mn)&&(a3 ci ua ks fs ny 0x21861 6 Mo))&&(a3 cp uf tb 255 0 0 3 Na))&&(a3 mz 2147624064 51539675136 fs 32 33 5 Nb)))&&((((a3 fm 2147624112 sp dk da 0x228618e38e38e3 8 Mp)&&(a3 fd 2147491856 17179934722 511 0 0 3 Mq))&&(a3 dd ue kp fs 2080 2209 6 Mr))&&(a3 nr 2151677952 25772425216 255 0 0 4 Ms)))&&((((a3 ci ua ks fs 0 0 5 Mt)&&(a3 pl 2156012200 42952329218 jw fv 0x20923922 9 Mu))&&(a3 cr ej ec bv 32 32 10 Mv))&&(a3 cr ej ec bv 32 32 10 Mw)))=true:=by decide +kernel
lemma i9:(((((((a3 dd ue kp fs 0 0 5 Mx)&&(a3 qv 33554433 83886086 255 0 0 4 My))&&(a3 ly 2147484881 s9 qw 32 32 4 Mz))&&(a3 pv 7012876736 s3 dk 2080 2146 7 Nc))&&((((a3 cg ek ed cb gn 0x20864924924924923 9 Gc)&&(a3 cg ek ed cb dx 0x864924924924923 9 Gd))&&(a3 cr ej ec bv 2080 2080 10 Nd))&&(a3 kq 6749945856 18338021376 dk ea 0x8618e38e38e3 8 Nf)))&&((((a3 cr ej ec bv 32 33 10 Ng)&&(a3 er ud kp dk ny 0x228a0 7 Nh))&&(a3 pk 2156135104 44026038272 ig fv 0x238e18e3 8 Du))&&(a3 cg ek ed cb cz 0x8218a4924924924924 9 Gg)))&&((((a3 cg ek ed cb cz 0x9218a4924924924924 9 Hc)&&(a3 rd 140464 67586 qw 0 0 5 Bk))&&(a3 jc 679739968 44042291200 ig 32 32 6 Bn))&&(a3 cg ek ed cb dh vc 9 Hd)))=true:=by decide +kernel
lemma j0:(((((((a3 cr ej ec bv 32 32 10 Ni)&&(a3 cr ej ec bv 32 32 10 Nj))&&(a3 cr ej ec bv 32 32 10 Nk))&&(a3 cr ej ec bv 32 33 10 Nl))&&((((a3 co tz ks ji 32 32 6 Nm)&&(a3 lz 12722232 2719746 dk 32 32 7 Bw))&&(a3 jg 12723896 2721794 cl dh vd 8 Gs))&&(a3 er ud kp dk 32 32 6 Bm)))&&((((a3 jg 12723896 2721794 cl cz 0x8628a28e38618a28a2 8 Gt)&&(a3 cu pa ix ig im 0x861861 7 Bl))&&(a3 cg ek ed cb cz 0x8238e18618a28a28a2 8 Gp))&&(a3 cg ek ed cb dx 0x8218618a28a28a2 8 Hk)))&&((((a3 cg ek ed cb dx 0x7e18618a28a28a2 8 Ho)&&(a3 cg ek ed cb da 0x218618a28a28a2 8 Hp))&&(a3 ob 713433129 19435522 cl fv uo 8 Ex))&&(a3 cr ej ec bv da 0x21864924862861 10 Bo)))=true:=by decide +kernel
lemma j1:(((((((a3 dr lg kl cl ea 0x7e28a28618a2 8 Gl)&&(a3 dr lg kl cl da ow 8 He))&&(a3 jd 4831838208 35517366272 255 0 0 4 Cg))&&(a3 dr lg kl cl da ow 8 Hl))&&((((a3 dr lg kl cl ga 0x228a28618a2 8 Hm)&&(a3 co tz ks ji im 0x8a28a0 7 Bp))&&(a3 ei uA 16848898 fe fu uS 9 Gh))&&(a3 ei uA 16848898 fe fu uT 9 Gi)))&&((((a3 ll uC fx dk 32 32 7 Bq)&&(a3 kg tx fx cb 32 32 8 Br))&&(a3 kk uB fx jw 2080 2080 8 Bs))&&(a3 tf 6611296256 8659697664 dk 2080 2145 6 Bt)))&&((((a3 ep 2717909025 35450257410 fs 0 0 6 Cj)&&(a3 fa o5 nc cb fv 0x218618e3 8 Gq))&&(a3 fa o5 nc cb im 0x8618e3 8 Gr))&&(a3 gu tw so bv ea 0x861860964921 10 Bu)))=true:=by decide +kernel
lemma j2:(((((((a3 a9 ik iz cd im 0x8e38e5 14 Bv)&&(a3 gz 6447693840 17180393478 fs 2080 2210 7 Bx))&&(a3 qb 407109632 26862419968 fs 32 33 5 By))&&(a3 ll uC fx dk 32 33 7 Bz))&&((((a3 kg tx fx cb 32 32 8 Ca)&&(a3 kk uB fx jw 32 32 8 Cb))&&(a3 os 9438120 2623494 dk im 0x8618a2 7 Cc))&&(a3 gu tw so bv ga 0x269218a1865 10 Cd)))&&((((a3 a9 ik iz cd da 0x28a698e38e69a6 14 Ce)&&(a3 px 4294967329 35433480196 511 0 0 4 Cf))&&(a3 eo 4831838528 s3 fs 2080 2210 7 Ch))&&(a3 kw 1335297 528390 fs 2080 2145 6 Ci)))&&((((a3 cu pa ix ig ny 0x21863 8 Ck)&&(a3 cy gp jy cw da 0x228a1862965965 10 Cl))&&(a3 cu pa ix ig ny 0x22863 8 Cm))&&(a3 cy gp jy cw ga 0x228618a3965 10 Cn)))=true:=by decide +kernel
lemma j3:(((((((a3 cy gp jy cw ea 0x8a29258618a5 10 Co)&&(a3 cy gp jy cw da 0x228a59658618a5 10 Cp))&&(a3 cy gp jy cw dq tp 10 Cq))&&(a3 dm 579076288 17303552 qw 0 0 7 Cr))&&((((a3 dg uE 19400706 fe ea 0x9629659628a2 10 Cs)&&(a3 ml 301991121 rh 16383 32 32 5 Ct))&&(a3 rq 704643817 16779266 uV 32 34 7 Cu))&&(a3 dc kd li fp ea 0x8a29659248a2 10 Cv)))&&((((a3 uH 536870945 83886084 511 0 0 3 Cw)&&(a3 uD 680788009 85983236 ji 2080 2211 7 Cx))&&(a3 dg uE 19400706 fe gn 0x259628a2965963965 10 Cy))&&(a3 eb la oq dj qz qy 11 Fz)))&&((((a3 eb la oq dj rf re 11 Ha)&&(a3 eb la oq dj ch rj 11 Hb))&&(a3 db gc il cf 32 32 11 Cz))&&(a3 db gc il cf 32 32 11 Da)))=true:=by decide +kernel
lemma j4:(((((((a3 uF 679740009 18876416 uV 32 32 8 Db)&&(a3 dc kd li fp 32 32 9 Dc))&&(a3 dc kd li fp 32 33 9 Dd))&&(a3 dc kd li fp 32 33 9 De))&&((((a3 dc kd li fp cz 0x924924924924924924 9 Df)&&(a3 uK 436207641 rh 4095 32 32 5 Dg))&&(a3 kr 6744440848 ta fs 2080 2210 7 Dh))&&(a3 fy 6744442256 ta ji 32 32 8 Di)))&&((((a3 db gc il cf cx uq 11 Dj)&&(a3 db gc il cf 32 32 11 Dk))&&(a3 db gc il cf 32 32 11 Dl))&&(a3 db gc il cf ch rk 11 Dm)))&&((((a3 pp 7022731745 35517896710 qx 32 32 12 Dn)&&(a3 cm eg du bv 2080 2080 10 Do))&&(a3 cm eg du bv 2080 2080 10 Dp))&&(a3 cm eg du bv 2080 2145 10 Dq)))=true:=by decide +kernel
lemma j5:(((((((a3 dn lc km cb 32 33 9 Dr)&&(a3 dn lc km cb 32 32 9 Ds))&&(a3 pe 2160068280 60132165634 cb ea 0x8a28a4922864 9 Dt))&&(a3 dn lc km cb 32 32 9 Dv))&&((((a3 dn lc km cb ii 0x8a48e4922 9 Dw)&&(a3 cm eg du bv 32 32 10 Dx))&&(a3 cm eg du bv 32 32 10 Dy))&&(a3 cm eg du bv 32 32 10 Dz)))&&((((a3 gb 839017904 67176454 fe im 0x8e38e3 8 Ea)&&(a3 cm eg du bv dx 0x8618a1965965862 10 Gn))&&(a3 cm eg du bv da 0x218a1965965862 10 Go))&&(a3 cm eg du bv 32 33 10 Eb)))&&((((a3 ds o8 ns cb ga 0x218628a48a0 8 Ec)&&(a3 cm eg du bv cz 0x8619249249218e18a2 10 Ed))&&(a3 nq 6883901464 25839534086 cb cz 0x8e18a49249249238e1 9 Ee))&&(a3 ck ee dt bv 2080 2080 10 Ef)))=true:=by decide +kernel
lemma j6:(((((((a3 pi 2986484912 sp 0x3ffffffffffff ga 0x21864924920 9 Eg)&&(a3 ck ee dt bv 32 32 10 Eh))&&(a3 fc o0 nl cb dx 0x8618a48a4924923 9 Gk))&&(a3 fc o0 nl cb dx 0x8218a48a4924923 9 Hh))&&((((a3 fc o0 nl cb gn 0x238e18a48a4924923 9 Hi)&&(a3 s6 2453930001 18270912514 dk ny 0x23820 7 Ei))&&(a3 pg 6456083888 51540133894 cl cx uv 9 Ej))&&(a3 ck ee dt bv 2080 2080 10 Ek)))&&((((a3 ck ee dt bv 2080 2081 10 El)&&(a3 ck ee dt bv 32 32 10 Em))&&(a3 ck ee dt bv 32 32 10 En))&&(a3 ib 2315256521 9680453634 ji 32 32 7 Eo)))&&((((a3 cq iy gv cl im 0x8a1861 9 Ep)&&(a3 cq iy gv cl ii 0x8a48a5924 9 Eq))&&(a3 cq iy gv cl fv 0x22864924 9 Er))&&(a3 ck ee dt bv 32 32 10 Es)))=true:=by decide +kernel
lemma j7:(((((((a3 ck ee dt bv 32 32 10 Et)&&(a3 ck ee dt bv 32 33 10 Eu))&&(a3 cq iy gv cl dh ve 8 Gu))&&(a3 cq iy gv cl cx ur 8 Gv))&&((((a3 ck ee dt bv da 0x228a4924921862 10 Ev)&&(a3 de 6611533833 tr cw um ul 9 Ew))&&(a3 fo ub ix ov ii 0x821861860 8 Gw))&&(a3 fo ub ix ov fv uo 8 Gx)))&&((((a3 16361718735 6611534793 tr bv dq tq 10 Ey)&&(a3 ds o8 ns cb cx ut 9 Ge))&&(a3 ds o8 ns cb dh uZ 9 Gf))&&(a3 fb tu sv fl ey ex 12 Ga)))&&((((a3 fb tu sv fl ey ex 12 Gb)&&(a3 gr uc mx cw ii 0x8a28a28a2 9 Ez))&&(a3 pc 3133284408 mx bv fv 0x228a28a0 10 Fa))&&(a3 fa o5 nc cb ii 0x8a48628a2 9 Fb)))=true:=by decide +kernel
lemma i5:(((((((a3 gl tv si fk dh va 12 Gy)&&(a3 gl tv si fk cz 0x8a28628a28a5967967 12 Gz))&&(a3 ct eh ez ce 32 32 12 Fc))&&(a3 pf 12713984 60131737600 qw 0 0 3 Fd))&&((((a3 pd 2160205824 60132261888 dk 2080 2208 6 Fe)&&(a3 gr uc mx cw dh vb 8 Ff))&&(a3 cn ef dv bv 2080 2080 10 Fg))&&(a3 cn ef dv bv 2080 2145 10 Fh)))&&((((a3 cn ef dv bv 2080 2080 10 Fi)&&(a3 cn ef dv bv 2080 2145 10 Fj))&&(a3 cn ef dv bv 32 33 10 Fk))&&(a3 cn ef dv bv 32 33 10 Fl)))&&((((a3 cn ef dv bv 32 33 10 Fm)&&(a3 cn ef dv bv ch rl 10 Gj))&&(a3 cn ef dv bv ch rm 10 Hf))&&(a3 cn ef dv bv eu tm 10 Hg)))=true:=by decide +kernel
lemma i6:(((((((a3 ct eh ez ce 32 33 11 Fn)&&(a3 dp ip jz cf 32 32 10 Fo))&&(a3 ct eh ez ce 2080 2081 11 Fp))&&(a3 ct eh ez ce 2080 2146 11 Fq))&&((((a3 ct eh ez ce 32 33 11 Fr)&&(a3 ct eh ez ce 2080 2145 11 Fs))&&(a3 ct eh ez ce 32 34 11 Ft))&&(a3 ct eh ez ce 32 33 11 Fu)))&&((((a3 ct eh ez ce 32 32 11 Fv)&&(a3 ct eh ez ce 32 33 11 Fw))&&(a3 dp ip jz cf cx jx 9 Gm))&&(a3 dp ip jz cf cx jx 9 Hj)))&&((((a3 dp ip jz cf eu tk 9 Hn)&&(a3 dp ip jz cf cx uu 9 Hq))&&(a3 dp ip jz cf fu uU 9 Hr))&&(a3 ct eh ez ce eu tn 11 Fx)))=true:=by decide +kernel
lemma Uh:(a3 a9 ik iz cd dl mh 14 Fy)=true:=by decide +kernel
lemma tW:a6 cp uf tb 255 0 0 4 [] Oi ah=true:=by decide +kernel
lemma s0:X cp ah 4:=d0 (G (G i8)) a4 tW
lemma tX:a6 gq 8385 4098 255 0 0 4 [] Oj ai=true:=by decide +kernel
lemma s1:X gq ai 4:=d0 (H (G i8)) a4 tX
lemma e3:X ew ah 4:=U (G (G (G b3))) s1
lemma M1:X pb ah 4:=U (H (G (G b3))) e3
lemma Om:X jf ah 4:=U (F (G (G b3))) s0
lemma tY:a6 fw 1335296 528384 255 0 0 4 [] Ok ai=true:=by decide +kernel
lemma m4:X fw ai 4:=d0 (F (G i8)) a4 tY
lemma p6:X lh ah 4:=U (I (G (G b3))) m4
lemma X7:X 204850 ah 4:=U (G (H (G b3))) p6
lemma tZ:a6 df 301989905 rh 255 0 0 4 [] Ol ah=true:=by decide +kernel
lemma g1:X df ah 4:=d0 (I (G i8)) a4 tZ
lemma On:X 3250 ah 4:=U (H (H (G b3))) g1
lemma L2:X ts ah 4:=U (F (H (G b3))) s0
lemma sG:a6 es 2147483665 s9 511 0 0 4 [] Mn ah=true:=by decide +kernel
lemma t6:X es ah 4:=d0 (G (H i8)) a4 sG
lemma W1:X ia ah 4:=U (I (H (G b3))) s0
lemma sH:a6 ci ua ks fs ny 0x21861 6 [] Mo ah=true:=by decide +kernel
lemma m1:X ci ah 6:=d0 (H (H i8)) (E g1 (E t6 (E W1 a4))) sH
lemma o7:X en ah 6:=U (G (F (G b3))) m1
lemma Nn:X kh ah 6:=U (H (F (G b3))) o7
lemma F3:X el ah 6:=U (F (F (G b3))) o7
lemma sT:a6 cp uf tb 255 0 0 3 [] Na V=true:=by decide +kernel
lemma Nv:a5 cp 3:=h9 (F (H i8)) a4 sT
lemma tJ:a5 208000 3:=a7 (U (I (F (G b3))) (Z Nv))
lemma sU:a6 mz 2147624064 51539675136 fs 32 33 5 [] Nb ah=true:=by decide +kernel
lemma W7:X mz ah 5:=d0 (I (H i8)) (E (Y 3967 tJ) a4) sU
lemma sI:a6 fm 2147624112 sp dk da 0x228618e38e38e3 8 [] Mp ah=true:=by decide +kernel
lemma w3:X fm ah 8:=d0 (G (F i8)) (E s0 (E M1 (E Om (E X7 (E On (E L2 (E Nn (E F3 (E W7 a4))))))))) sI
lemma W2:X pm ah 8:=U (G (I (G b3))) w3
lemma No:X lp al 8:=U (H (I (G b3))) W2
lemma Np:X s4 ah 4:=U (F (I (G b3))) t6
lemma sJ:a6 fd 2147491856 17179934722 511 0 0 3 [] Mq V=true:=by decide +kernel
lemma n6:a5 fd 3:=h9 (H (F i8)) a4 sJ
lemma L3:a5 nt 3:=a7 (U (I (I (G b3))) (Z n6))
lemma sK:a6 dd ue kp fs 2080 2209 6 [] Mr ah=true:=by decide +kernel
lemma t7:X dd ah 6:=d0 (F (F i8)) (E Np (E (Y 3967 L3) a4)) sK
lemma t8:X jq ah 6:=U (G (G (H b3))) t7
lemma w4:X em ah 6:=U (H (G (H b3))) t8
lemma sL:a6 nr 2151677952 25772425216 255 0 0 4 [] Ms ah=true:=by decide +kernel
lemma W3:X nr ah 4:=d0 (I (F i8)) a4 sL
lemma F4:X lm ah 4:=U (F (G (H b3))) W3
lemma sM:a6 ci ua ks fs 0 0 5 [] Mt V=true:=by decide +kernel
lemma f3:a5 ci 5:=h9 (G (I i8)) a4 sM
lemma n7:a5 gk 5:=a7 (U (I (G (H b3))) (Z f3))
lemma F5:a5 ma 5:=a7 (U (G (H (H b3))) (Z n7))
lemma Nq:X ox ah 4:=U (H (H (H b3))) e3
lemma sN:a6 pl 2156012200 42952329218 jw fv 0x20923922 9 [] Mu ah=true:=by decide +kernel
lemma Nr:X pl ah 9:=d0 (H (I i8)) (E w4 (E F4 (E (Y 3967 F5) (E Nq (E W2 a4))))) sN
lemma tF:X nd aq 9:=U (F (H (H b3))) Nr
lemma sO:a6 cr ej ec bv 32 32 10 [] Mv aq=true:=by decide +kernel
lemma tG:a1 cr aq 10 []:=b4 (F (I i8)) (E tF a4) sO
lemma tH:X nd ao 9:=U (I (H (H b3))) Nr
lemma sP:a6 cr ej ec bv 32 32 10 [bL] Mw ao=true:=by decide +kernel
lemma tI:a1 cr ao 10 [bL]:=b4 (I (I i8)) (E tH a4) sP
lemma sQ:a6 dd ue kp fs 0 0 5 [] Mx V=true:=by decide +kernel
lemma k0:a5 dd 5:=h9 (G (G i9)) a4 sQ
lemma t9:a5 gw 5:=a7 (U (G (F (H b3))) (Z k0))
lemma Ns:X kf aj 4:=U (H (F (H b3))) m4
lemma A7:X ka aj 4:=U (F (F (H b3))) s0
lemma Nt:X mw aj 4:=U (I (F (H b3))) s1
lemma p5:X it ap 4:=U (G (I (H b3))) s0
lemma F6:X ir aj 4:=U (H (I (H b3))) p5
lemma F7:X iu aj 4:=U (F (I (H b3))) p5
lemma F8:X jr aj 4:=U (I (I (H b3))) m4
lemma F9:X iv aj 4:=U (G (G (F b3))) m4
lemma sR:a6 qv 33554433 83886086 255 0 0 4 [] My ai=true:=by decide +kernel
lemma W4:X qv ai 4:=d0 (H (G i9)) a4 sR
lemma W5:X po aj 4:=U (H (G (F b3))) W4
lemma W6:a5 es 3:=a7 (U (F (G (F b3))) (Z n6))
lemma sS:a6 ly 2147484881 s9 qw 32 32 4 [] Mz V=true:=by decide +kernel
lemma L4:a5 ly 4:=h9 (F (G i9)) (E W6 a4) sS
lemma Nu:a5 sw 4:=a7 (U (I (G (F b3))) (Z L4))
lemma tK:X 38168168640 ah 5:=U (G (H (F b3))) W7
lemma sV:a6 pv 7012876736 s3 dk 2080 2146 7 [] Nc ah=true:=by decide +kernel
lemma Nw:X pv ah 7:=d0 (I (G i9)) (E (Y 3967 Nu) (E tK a4)) sV
lemma L6:X dw aj 7:=U (H (H (F b3))) Nw
lemma G3:X py ah 8:=U (F (H (F b3))) w3
lemma Za:a6 cg ek ed cb gn 0x20864924924924923 9 [] Gc bc=true:=by decide +kernel
lemma pD:a1 cg bc 9 []:=b4 (G (H i9)) (E (Y 3965 t9) (E (a2 (I (H (F b3))) Ns) (E (a2 (I (H (F b3))) A7) (E (a2 (I (H (F b3))) Nt) (E (a2 (I (H (F b3))) F6) (E (a2 (I (H (F b3))) F7) (E (a2 (I (H (F b3))) F8) (E (a2 (I (H (F b3))) F9) (E (a2 (I (H (F b3))) W5) (E (a2 (I (H (F b3))) L6) (E (a2 (G (F (F b3))) G3) a4))))))))))) Za
set_option maxHeartbeats 0 in
lemma Zb:a6 cg ek ed cb dx 0x864924924924923 9 [bR] Gd aj=true:=by decide +kernel
lemma pE:a1 cg aj 9 [bR]:=b4 (H (H i9)) (E (Y 4093 t9) (E Ns (E A7 (E Nt (E F6 (E F7 (E F8 (E F9 (E W5 (E L6 a4)))))))))) Zb
lemma pF:a1 cg aj 9 []:=b9 bR (H (F (F b3))) pD (b8 (F (F (F b3))) pE)
lemma Nx:X cg aj 9:=g0 pF
lemma tL:X ja aj 9:=U (I (F (F b3))) Nx
lemma sW:a6 cr ej ec bv 2080 2080 10 [bL,bw] Nd aj=true:=by decide +kernel
lemma tM:a1 cr aj 10 [bL,bw]:=b4 (F (H i9)) (E Nx (E tL a4)) sW
lemma W8:X rb ah 4:=U (G (I (F b3))) e3
lemma W9:X rx ah 4:=U (H (I (F b3))) p6
lemma Ny:X lw ah 4:=U (F (I (F b3))) p6
lemma Nz:X s7 ah 4:=U (I (I (F b3))) s0
lemma tN:X 7518027776 ah 4:=U (G (G (I b3))) g1
lemma tO:X oo ah 4:=U (H (G (I b3))) m4
lemma tP:X kz ah 6:=U (F (G (I b3))) m1
lemma Oa:X lx ah 6:=U (I (G (I b3))) m1
lemma sX:a6 kq 6749945856 18338021376 dk ea 0x8618e38e38e3 8 [] Nf ah=true:=by decide +kernel
lemma G0:X kq ah 8:=d0 (I (H i9)) (E W8 (E W9 (E Ny (E Nz (E tN (E tO (E tP (E Oa a4)))))))) sX
lemma X0:X pj ap 8:=U (G (H (I b3))) G0
lemma sY:a6 cr ej ec bv 32 33 10 [4032,bL,bw] Ng ap=true:=by decide +kernel
lemma tQ:a1 cr ap 10 [4032,bL,bw]:=b4 (G (F i9)) (E X0 a4) sY
lemma X1:X iv ai 4:=U (H (H (I b3))) p5
lemma G1:X iq ai 4:=U (F (H (I b3))) m4
lemma X2:X rv ai 4:=U (I (H (I b3))) m4
lemma X3:X ir ai 4:=U (G (F (I b3))) g1
lemma G2:X iu ai 4:=U (H (F (I b3))) g1
lemma X4:X sf ai 4:=U (F (F (I b3))) s1
lemma A8:X ku ai 4:=U (I (F (I b3))) W3
lemma A9:X rg ai 4:=U (G (I (I b3))) s1
lemma B0:X o1 ai 4:=U (H (I (I b3))) s1
lemma w5:X et ai 6:=U (F (I (I b3))) t8
lemma L7:X ie ah 4:=U (I (I (I b3))) s0
lemma Ob:X s8 ah 4:=U (G (G (G a8))) s0
lemma sZ:a6 er ud kp dk ny 0x228a0 7 [] Nh ah=true:=by decide +kernel
lemma X5:X er ah 7:=d0 (H (F i9)) (E t7 (E L7 (E Ob a4))) sZ
lemma L9:X dw ai 7:=U (H (G (G a8))) X5
lemma Jw:X ka aq 4:=U (F (G (G a8))) p5
lemma iM:X je aq 6:=U (I (G (G a8))) o7
lemma rW:X mw aq 4:=U (G (H (G a8))) s0
lemma Ws:a6 pk 2156135104 44026038272 ig fv 0x238e18e3 8 [] Du bn=true:=by decide +kernel
lemma Jx:X pk bn 8:=d0 (F (F i9)) (E (a2 (H (H (G a8))) A8) (E (a2 (F (H (G a8))) Jw) (E (a2 (F (H (G a8))) iM) (E (a2 (F (H (G a8))) rW) (E (a2 (H (H (G a8))) B0) a4))))) Ws
lemma Ze:a6 cg ek ed cb cz 0x8218a4924924924924 9 [] Gg bn=true:=by decide +kernel
lemma pJ:a1 cg bn 9 []:=b4 (I (F i9)) (E (a2 (H (H (G a8))) X1) (E (a2 (H (H (G a8))) G1) (E (a2 (H (H (G a8))) X2) (E (a2 (H (H (G a8))) X3) (E (a2 (H (H (G a8))) G2) (E (a2 (H (H (G a8))) X4) (E (a2 (H (H (G a8))) A8) (E (a2 (H (H (G a8))) A9) (E (a2 (H (H (G a8))) B0) (E (a2 (H (H (G a8))) w5) (E (a2 (H (H (G a8))) L9) (E Jx a4)))))))))))) Ze
lemma aA:a6 cg ek ed cb cz 0x9218a4924924924924 9 [bL] Hc bl=true:=by decide +kernel
lemma qW:a1 cg bl 9 [bL]:=b4 (G (I i9)) (E (a2 (I (H (G a8))) X1) (E (a2 (I (H (G a8))) G1) (E (a2 (I (H (G a8))) X2) (E (a2 (I (H (G a8))) X3) (E (a2 (I (H (G a8))) G2) (E (a2 (I (H (G a8))) X4) (E (a2 (I (H (G a8))) A8) (E (a2 (I (H (G a8))) A9) (E (a2 (I (H (G a8))) B0) (E (a2 (I (H (G a8))) w5) (E (a2 (I (H (G a8))) L9) (E (a2 (G (F (G a8))) A7) a4)))))))))))) aA
lemma Ui:a6 rd 140464 67586 qw 0 0 5 [] Bk V=true:=by decide +kernel
lemma y2:a5 rd 5:=h9 (H (I i9)) a4 Ui
lemma n4:a5 ev 5:=a7 (U (H (F (G a8))) (Z y2))
lemma y3:a5 gf 5:=a7 (U (F (F (G a8))) (Z n4))
lemma Ul:a6 jc 679739968 44042291200 ig 32 32 6 [] Bn V=true:=by decide +kernel
lemma y5:a5 jc 6:=h9 (F (I i9)) (E y3 a4) Ul
lemma C8:a5 lu 5:=a7 (U (I (F (G a8))) (Z f3))
set_option maxHeartbeats 0 in
lemma aB:a6 cg ek ed cb dh vc 9 [4032,bL] Hd ai=true:=by decide +kernel
lemma qX:a1 cg ai 9 [4032,bL]:=b4 (I (I i9)) (E X1 (E G1 (E X2 (E X3 (E G2 (E X4 (E A8 (E A9 (E B0 (E w5 (E L9 (E (Y 4031 y5) (E (Y 4031 C8) a4))))))))))))) aB
lemma pK:a1 cg ai 9 [bL]:=b9 4032 (G (I (G a8))) qW (b8 (H (I (G a8))) qX)
lemma pL:a1 cg ai 9 []:=b9 bL (F (I (G a8))) pJ (b8 (I (I (G a8))) pK)
lemma B1:X cg ai 9:=g0 pL
lemma Oc:X cg al 9:=U (G (G (H a8))) B1
lemma tA:a6 cr ej ec bv 32 32 10 [4032,bL,bw,cc] Ni al=true:=by decide +kernel
lemma tR:a1 cr al 10 [4032,bL,bw,cc]:=b4 (G (G j0)) (E Oc a4) tA
lemma tS:X ja aw 9:=U (H (G (H a8))) B1
lemma tB:a6 cr ej ec bv 32 32 10 [4032,bL,bw,cc,bz] Nj aw=true:=by decide +kernel
lemma tT:a1 cr aw 10 [4032,bL,bw,cc,bz]:=b4 (H (G j0)) (E tS a4) tB
lemma tC:a6 cr ej ec bv 32 32 10 [4032,bL,bw,cc,cs,bz] Nk ai=true:=by decide +kernel
lemma tU:a1 cr ai 10 [4032,bL,bw,cc,cs,bz]:=b4 (F (G j0)) (E B1 a4) tC
lemma tD:a6 cr ej ec bv 32 33 10 [4032,bL,bw,bx,cc,cs,bz] Nl ah=true:=by decide +kernel
lemma tV:a1 cr ah 10 [4032,bL,bw,bx,cc,cs,bz]:=b4 (I (G j0)) (E G3 a4) tD
lemma Od:a5 ms 5:=a7 (U (F (G (H a8))) (Z f3))
lemma Oe:a5 14913024 5:=a7 (U (I (G (H a8))) (Z f3))
lemma X6:a5 jq 5:=a7 (U (G (H (H a8))) (Z k0))
lemma tE:a6 co tz ks ji 32 32 6 [] Nm V=true:=by decide +kernel
lemma f7:a5 co 6:=h9 (G (H j0)) (E f3 a4) tE
lemma Of:a5 14913080 6:=a7 (U (H (H (H a8))) (Z f7))
lemma Og:a5 15208122 6:=a7 (U (F (H (H a8))) (Z f7))
lemma Hs:a5 13110450 4:=a7 (U (I (H (H a8))) (Z L4))
lemma Ht:a5 233016 4:=a7 (U (G (F (H a8))) (Z L4))
lemma v4:a5 mr 5:=a7 (U (H (F (H a8))) (Z n4))
lemma Hu:a5 174762 5:=a7 (U (F (F (H a8))) (Z y2))
lemma Uu:a6 lz 12722232 2719746 dk 32 32 7 [] Bw ah=true:=by decide +kernel
lemma Q3:X lz ah 7:=d0 (H (H j0)) (E t8 a4) Uu
lemma Jf:X nf ah 4:=U (I (F (H a8))) s0
lemma Zq:a6 jg 12723896 2721794 cl dh vd 8 [] Gs ah=true:=by decide +kernel
lemma qI:a1 jg ah 8 []:=b4 (F (H j0)) (E (Y 3967 Od) (E (Y 3967 F5) (E (Y 3967 Oe) (E (Y 3967 X6) (E (Y 3967 Of) (E (Y 3967 Og) (E (Y 3967 Hs) (E (Y 3967 Ht) (E (Y 3967 v4) (E (Y 3967 Hu) (E (Y 3967 y2) (E Q3 (E Jf a4))))))))))))) Zq
lemma Uk:a6 er ud kp dk 32 32 6 [] Bm V=true:=by decide +kernel
lemma v7:a5 er 6:=h9 (I (H j0)) (E k0 a4) Uk
lemma Mc:a5 lz 6:=a7 (U (G (I (H a8))) (Z v7))
lemma Zr:a6 jg 12723896 2721794 cl cz 0x8628a28e38618a28a2 8 [bR] Gt V=true:=by decide +kernel
lemma qJ:a1 jg V 8 [bR]:=b4 (G (F j0)) (E (Z Od) (E (Z F5) (E (Z Oe) (E (Z X6) (E (Z Of) (E (Z Og) (E (Z Hs) (E (Z Ht) (E (Z v4) (E (Z Hu) (E (Z y2) (E (Z Mc) a4)))))))))))) Zr
lemma qK:a1 jg V 8 []:=b9 bR (H (I (H a8))) qI (b8 (F (F (F b3))) qJ)
lemma C6:a5 jg 8:=a7 (g0 qK)
lemma Hv:a5 sq 8:=a7 (U (F (I (H a8))) (Z C6))
lemma v5:a5 ln 8:=a7 (U (I (I (H a8))) (Z C6))
lemma Hw:a5 jv 5:=a7 (U (G (G (F a8))) (Z f3))
lemma C7:a5 jh 5:=a7 (U (H (G (F a8))) (Z f3))
lemma v6:a5 et 5:=a7 (U (F (G (F a8))) (Z k0))
lemma I6:a5 ic 5:=a7 (U (I (G (F a8))) (Z k0))
lemma Uj:a6 cu pa ix ig im 0x861861 7 [] Bl V=true:=by decide +kernel
lemma i7:a5 cu 7:=h9 (H (F j0)) (E Hw (E C7 (E v6 (E I6 a4)))) Uj
lemma P9:a5 qc 7:=a7 (U (G (H (F a8))) (Z i7))
lemma n5:a5 dm 5:=a7 (U (H (H (F a8))) (Z n4))
lemma I7:a5 je 5:=a7 (U (F (H (F a8))) (Z f3))
lemma I8:a5 ni 6:=a7 (U (I (H (F a8))) (Z v7))
lemma y4:a5 dw 6:=a7 (U (G (F (F a8))) (Z v7))
lemma Zn:a6 cg ek ed cb cz 0x8238e18618a28a28a2 8 [] Gp aj=true:=by decide +kernel
lemma qC:a1 cg aj 8 []:=b4 (F (F j0)) (E (Y 4093 n5) (E (Y 4093 v6) (E (Y 4093 C8) (E (Y 4093 t9) (E (Y 4093 I7) (E (Y 4093 y3) (E (Y 4093 I8) (E (Y 4093 y4) (E (Y 4093 y5) (E F7 (E W5 (E L6 a4)))))))))))) Zn
lemma aJ:a6 cg ek ed cb dx 0x8218618a28a28a2 8 [4032] Hk ai=true:=by decide +kernel
lemma rG:a1 cg ai 8 [4032]:=b4 (I (F j0)) (E (Y 4031 n5) (E (Y 4031 v6) (E (Y 4031 C8) (E (Y 4031 t9) (E (Y 4031 I7) (E (Y 4031 y3) (E (Y 4031 I8) (E (Y 4031 y4) (E (Y 4031 y5) (E L9 a4)))))))))) aJ
lemma aO:a6 cg ek ed cb dx 0x7e18618a28a28a2 8 [4032,bx] Ho ah=true:=by decide +kernel
lemma rM:a1 cg ah 8 [4032,bx]:=b4 (G (I j0)) (E (Y 3967 n5) (E (Y 3967 v6) (E (Y 3967 C8) (E (Y 3967 t9) (E (Y 3967 I7) (E (Y 3967 y3) (E (Y 3967 I8) (E (Y 3967 y4) (E (Y 3967 y5) (E G3 a4)))))))))) aO
lemma aP:a6 cg ek ed cb da 0x218618a28a28a2 8 [4032,bx,bR] Hp V=true:=by decide +kernel
lemma rN:a1 cg V 8 [4032,bx,bR]:=b4 (H (I j0)) (E (Z n5) (E (Z v6) (E (Z C8) (E (Z t9) (E (Z I7) (E (Z y3) (E (Z I8) (E (Z y4) (E (Z y5) a4))))))))) aP
lemma rH:a1 cg V 8 [4032,bx]:=b9 bR (H (I (H a8))) rM (b8 (H (F (F a8))) rN)
lemma qD:a1 cg V 8 [4032]:=b9 bx (F (F (F a8))) rG (b8 (I (F (F a8))) rH)
lemma qE:a1 cg V 8 []:=b9 4032 (G (I (F a8))) qC (b8 (H (I (F a8))) qD)
lemma C9:a5 cg 8:=a7 (g0 qE)
lemma t5:a5 eo 5:=a7 (U (F (I (F a8))) (Z k0))
lemma y6:a5 js 5:=a7 (U (I (I (F a8))) (Z n4))
lemma aU:a5 ja 8:=a7 (U (G (G (I a8))) (Z C9))
lemma V1:a5 mm 7:=a7 (U (H (G (I a8))) (Z i7))
lemma lN:a5 721596459 6:=a7 (U (F (G (I a8))) (Z f7))
lemma lO:a5 732868608 6:=a7 (U (I (G (I a8))) (Z v7))
lemma lP:a5 qm 6:=a7 (U (G (H (I a8))) (Z f7))
lemma lQ:a5 11448363 6:=a7 (U (H (H (I a8))) (Z v7))
lemma Xv:a6 ob 713433129 19435522 cl fv uo 8 [] Ex V=true:=by decide +kernel
lemma K7:a5 ob 8:=h9 (F (I j0)) (E V1 (E lN (E lO (E lP (E lQ a4))))) Xv
lemma Le:a5 tc 8:=a7 (U (F (H (I a8))) (Z K7))
set_option maxHeartbeats 0 in
lemma Um:a6 cr ej ec bv da 0x21864924862861 10 [4032,bL,bw,bx,bR,cc,cs,bz] Bo V=true:=by decide +kernel
lemma aV:a1 cr V 10 [4032,bL,bw,bx,bR,cc,cs,bz]:=b4 (I (I j0)) (E (Z Hv) (E (Z v5) (E (Z P9) (E (Z C9) (E (Z t9) (E (Z t5) (E (Z y6) (E (Z aU) (E (Z Le) a4))))))))) Um
lemma aW:a1 cr V 10 [4032,bL,bw,bx,cc,cs,bz]:=b9 bR (H (I (H a8))) tV (b8 (I (H (I a8))) aV)
lemma aX:a1 cr V 10 [4032,bL,bw,cc,cs,bz]:=b9 bx (F (F (F a8))) tU (b8 (G (F (I a8))) aW)
lemma aY:a1 cr V 10 [4032,bL,bw,cc,bz]:=b9 cs (H (F (I a8))) tT (b8 (F (F (I a8))) aX)
lemma aZ:a1 cr V 10 [4032,bL,bw,cc]:=b9 bz (I (F (I a8))) tR (b8 (G (I (I a8))) aY)
lemma bA:a1 cr V 10 [4032,bL,bw]:=b9 cc (H (I (I a8))) tQ (b8 (F (I (I a8))) aZ)
lemma bB:a1 cr V 10 [bL,bw]:=b9 4032 (G (I (F a8))) tM (b8 (I (I (I a8))) bA)
lemma bC:a1 cr V 10 [bL]:=b9 bw (G (G (G b5))) tI (b8 (H (G (G b5))) bB)
lemma bD:a1 cr V 10 []:=b9 bL (F (G (G b5))) tG (b8 (I (I (G a8))) bC)
lemma Hx:a5 cr 10:=a7 (g0 bD)
lemma v8:a5 el 5:=a7 (U (I (G (G b5))) (Z f3))
lemma y7:a5 fh 6:=a7 (U (G (H (G b5))) (Z f7))
lemma D0:a5 ke 5:=a7 (U (H (H (G b5))) (Z y2))
lemma D1:a5 ep 5:=a7 (U (F (H (G b5))) (Z f3))
lemma q8:a5 gm 5:=a7 (U (I (H (G b5))) (Z n7))
lemma J7:X kn ay 8:=U (G (F (G b5))) X0
lemma Zj:a6 dr lg kl cl ea 0x7e28a28618a2 8 [] Gl ay=true:=by decide +kernel
lemma pU:a1 dr ay 8 []:=b4 (G (G j1)) (E (Y 4094 v8) (E (Y 4094 f3) (E (Y 4094 y7) (E (Y 4094 f7) (E (Y 4094 D0) (E (Y 4094 D1) (E (Y 4094 q8) (E J7 a4)))))))) Zj
lemma Iq:X lv ao 4:=U (H (F (G b5))) W4
lemma sB:X df ao 4:=U (F (F (G b5))) s1
lemma aC:a6 dr lg kl cl da ow 8 [63] He ao=true:=by decide +kernel
lemma qY:a1 dr ao 8 [63]:=b4 (H (G j1)) (E (Y 4079 v8) (E (Y 4079 f3) (E (Y 4079 y7) (E (Y 4079 f7) (E (Y 4079 D0) (E (Y 4079 D1) (E (Y 4079 q8) (E Iq (E sB a4))))))))) aC
lemma Ve:a6 jd 4831838208 35517366272 255 0 0 4 [] Cg ap=true:=by decide +kernel
lemma Q8:X jd ap 4:=d0 (F (G j1)) a4 Ve
lemma rZ:X lv aj 4:=U (I (F (G b5))) Q8
lemma aK:a6 dr lg kl cl da ow 8 [63,bw] Hl aj=true:=by decide +kernel
lemma rI:a1 dr aj 8 [63,bw]:=b4 (I (G j1)) (E (Y 4093 v8) (E (Y 4093 f3) (E (Y 4093 y7) (E (Y 4093 f7) (E (Y 4093 D0) (E (Y 4093 D1) (E (Y 4093 q8) (E F7 (E rZ a4))))))))) aK
lemma aL:a6 dr lg kl cl ga 0x228a28618a2 8 [63,4032,bw] Hm V=true:=by decide +kernel
lemma rJ:a1 dr V 8 [63,4032,bw]:=b4 (G (H j1)) (E (Z v8) (E (Z f3) (E (Z y7) (E (Z f7) (E (Z D0) (E (Z D1) (E (Z q8) a4))))))) aL
lemma qZ:a1 dr V 8 [63,bw]:=b9 4032 (G (I (F a8))) rI (b8 (G (I (G b5))) rJ)
lemma pV:a1 dr V 8 [63]:=b9 bw (G (G (G b5))) qY (b8 (H (I (G b5))) qZ)
lemma pW:a1 dr V 8 []:=b9 63 (F (I (G b5))) pU (b8 (I (I (G b5))) pV)
lemma D2:a5 dr 8:=a7 (g0 pW)
lemma Q0:X jf al 4:=U (G (G (H b5))) s0
lemma y8:X ju ah 4:=U (H (G (H b5))) s0
lemma I9:X og ah 4:=U (F (G (H b5))) s0
lemma J0:X lf ah 4:=U (I (G (H b5))) s0
lemma Hy:X 143395 ah 4:=U (G (H (H b5))) g1
lemma Hz:X 2275 ah 4:=U (H (H (H b5))) g1
lemma Q1:X gq ah 4:=U (F (H (H b5))) s0
lemma Ia:X oe ah 4:=U (I (H (H b5))) g1
lemma Q2:X rz ah 6:=U (G (F (H b5))) m1
lemma bE:X rc ah 4:=U (H (F (H b5))) s0
lemma Un:a6 co tz ks ji im 0x8a28a0 7 [] Bp ah=true:=by decide +kernel
lemma y9:X co ah 7:=d0 (H (H j1)) (E m1 (E s0 (E I9 (E bE a4)))) Un
lemma Ib:X uM ah 7:=U (F (F (H b5))) y9
lemma Ic:a5 uI 4:=a7 (U (I (F (H b5))) (Z L4))
lemma Zf:a6 ei uA 16848898 fe fu uS 9 [] Gh bc=true:=by decide +kernel
lemma pM:a1 ei bc 9 []:=b4 (F (H j1)) (E (a2 (G (F (F b3))) y8) (E (a2 (G (F (F b3))) M1) (E (a2 (G (F (F b3))) X7) (E (a2 (G (F (F b3))) I9) (E (a2 (G (F (F b3))) J0) (E (a2 (G (F (F b3))) L2) (E (a2 (G (F (F b3))) Hy) (E (a2 (G (F (F b3))) Hz) (E (a2 (G (F (F b3))) Q1) (E (a2 (G (F (F b3))) Ia) (E (a2 (G (F (F b3))) Q2) (E (a2 (G (F (F b3))) Ib) (E (Y 3965 Ic) (E (a2 (I (H (F b3))) F7) a4)))))))))))))) Zf
lemma A5:a5 mi 6:=a7 (U (G (I (H b5))) (Z f7))
set_option maxHeartbeats 0 in
lemma Zg:a6 ei uA 16848898 fe fu uT 9 [4032] Gi ah=true:=by decide +kernel
lemma pN:a1 ei ah 9 [4032]:=b4 (I (H j1)) (E y8 (E M1 (E X7 (E I9 (E J0 (E L2 (E Hy (E Hz (E Q1 (E Ia (E Q2 (E Ib (E (Y 3967 Ic) (E (Y 3967 A5) a4)))))))))))))) Zg
lemma pO:a1 ei ah 9 []:=b9 4032 (H (I (H b5))) pM (b8 (H (I (F a8))) pN)
lemma v9:X ei ah 9:=g0 pO
lemma bF:X ei al 9:=U (F (I (H b5))) v9
lemma Id:X oa al 6:=U (I (I (H b5))) m1
lemma Uo:a6 ll uC fx dk 32 32 7 [] Bq al=true:=by decide +kernel
lemma Ie:X ll al 7:=d0 (G (F j1)) (E Id a4) Uo
lemma Up:a6 kg tx fx cb 32 32 8 [] Br al=true:=by decide +kernel
lemma bG:X kg al 8:=d0 (H (F j1)) (E Ie a4) Up
lemma bH:X 822287473 al 7:=U (G (G (F b5))) y9
lemma Uq:a6 kk uB fx jw 2080 2080 8 [] Bs al=true:=by decide +kernel
lemma bI:X kk al 8:=d0 (F (F j1)) (E Ie (E bH a4)) Uq
lemma If:X ko al 4:=U (H (G (F b5))) p5
lemma Ig:a5 uz 6:=a7 (U (F (G (F b5))) (Z f7))
lemma Ur:a6 tf 6611296256 8659697664 dk 2080 2145 6 [] Bt ah=true:=by decide +kernel
lemma bJ:X tf ah 6:=d0 (I (F j1)) (E e3 (E W8 a4)) Ur
lemma Ih:X s2 al 6:=U (I (G (F b5))) bJ
lemma Vh:a6 ep 2717909025 35450257410 fs 0 0 6 [] Cj ax=true:=by decide +kernel
lemma R0:X ep ax 6:=d0 (G (I j1)) a4 Vh
lemma Zo:a6 fa o5 nc cb fv 0x218618e3 8 [] Gq ax=true:=by decide +kernel
lemma qF:a1 fa ax 8 []:=b4 (H (I j1)) (E (a2 (G (H (F b5))) Q0) (E (a2 (G (H (F b5))) If) (E (Y 2031 Ig) (E (a2 (G (H (F b5))) Ih) (E R0 a4))))) Zo
lemma Zp:a6 fa o5 nc cb im 0x8618e3 8 [bw] Gr al=true:=by decide +kernel
lemma qG:a1 fa al 8 [bw]:=b4 (F (I j1)) (E Q0 (E If (E (Y 2047 Ig) (E Ih a4)))) Zp
lemma qH:a1 fa al 8 []:=b9 bw (H (H (F b5))) qF (b8 (F (H (F b5))) qG)
lemma bK:X fa al 8:=g0 qH
lemma Us:a6 gu tw so bv ea 0x861860964921 10 [] Bu al=true:=by decide +kernel
lemma Ii:X gu al 10:=d0 (I (I j1)) (E (Y 2047 D2) (E (Y 2047 v8) (E (Y 2047 D1) (E Q0 (E bF (E bG (E bI (E bK a4)))))))) Us
lemma bM:X 48330365805 al 10:=U (I (H (F b5))) Ii
abbrev Bh:=g3 a9 ik Bv (B 2015)
abbrev Ub:=u9 a9 ik iz cd im
abbrev aS:List e7:=[⟨0,Nat.sub 0x8e38e5 (d3 Bh),Bh⟩]
lemma Ut:aS.all (Ub 14)=true:=by decide +kernel
lemma bN:a1 a9 (B 2015) 14 (B 2015):=M5 (G (G j2)) (E (a2 (G (F (F b5))) No) (E (Y 2015 Hx) (E (a2 (G (F (F b5))) Ii) (E (a2 (G (F (F b5))) bM) a4)))) Ut
lemma bO:X gy ar 7:=U (H (F (F b5))) Q3
lemma bP:X 22906404885 ar 7:=U (F (F (F b5))) Q3
lemma Ij:X s5 ar 4:=U (I (F (F b5))) m4
lemma bQ:X lw an 4:=U (G (I (F b5))) p6
lemma Uv:a6 gz 6447693840 17180393478 fs 2080 2210 7 [] Bx au=true:=by decide +kernel
lemma Q4:X gz au 7:=d0 (H (G j2)) (E (a2 (H (I (F b5))) Ij) (E (a2 (F (I (F b5))) bQ) a4)) Uv
lemma Q5:X ia ar 4:=U (I (I (F b5))) g1
lemma bS:a5 oh 3:=a7 (U (G (G (I b5))) (Z Nv))
lemma Uw:a6 qb 407109632 26862419968 fs 32 33 5 [] By au=true:=by decide +kernel
lemma Ik:X qb au 5:=d0 (F (G j2)) (E (Y 3039 bS) a4) Uw
lemma bT:X 53435436096 au 5:=U (H (G (I b5))) Ik
lemma Ux:a6 ll uC fx dk 32 33 7 [] Bz au=true:=by decide +kernel
lemma Il:X ll au 7:=d0 (I (G j2)) (E bT a4) Ux
lemma Uy:a6 kg tx fx cb 32 32 8 [] Ca au=true:=by decide +kernel
lemma bU:X kg au 8:=d0 (G (H j2)) (E Il a4) Uy
lemma Uz:a6 kk uB fx jw 32 32 8 [] Cb au=true:=by decide +kernel
lemma bV:X kk au 8:=d0 (H (H j2)) (E Il a4) Uz
lemma z3:X qk ah 4:=U (F (G (I b5))) p6
lemma D3:X 2730 ah 4:=U (I (G (I b5))) g1
lemma Q6:a5 uW 5:=a7 (U (G (H (I b5))) (Z f3))
lemma Va:a6 os 9438120 2623494 dk im 0x8618a2 7 [] Cc ah=true:=by decide +kernel
lemma D4:X os ah 7:=d0 (F (H j2)) (E z3 (E D3 (E (Y 3967 F5) (E (Y 3967 Q6) a4)))) Va
lemma bW:X fm ar 7:=U (H (H (I b5))) D4
lemma Mb:a5 kh 5:=a7 (U (F (H (I b5))) (Z f3))
lemma Vb:a6 gu tw so bv ga 0x269218a1865 10 [] Cd au=true:=by decide +kernel
lemma Im:X gu au 10:=d0 (I (H j2)) (E (a2 (H (I (F b5))) Q5) (E bU (E bV (E (a2 (H (I (F b5))) bW) (E (Y 3039 D2) (E (Y 3039 Mb) (E (Y 3039 n6) a4))))))) Vb
lemma In:X sh au 10:=U (I (H (I b5))) Im
lemma bX:X 65447120640 au 10:=U (G (F (I b5))) In
abbrev Bi:=g3 a9 ik Ce au
abbrev Uc:=u9 a9 ik iz cd da
abbrev aT:List e7:=[⟨0,Nat.sub 0x28a698e38e69a6 (d3 Bi),Bi⟩]
set_option maxHeartbeats 0 in
lemma Vc:aT.all (Uc 14)=true:=by decide +kernel
lemma bY:a1 a9 au 14 au:=M5 (G (F j2)) (E (a2 (H (I (F b5))) bO) (E (a2 (H (I (F b5))) bP) (E Q4 (E In (E bX (E Im (E (a2 (H (I (F b5))) Ij) (E (a2 (H (I (F b5))) Q5) (E Ik a4))))))))) Vc
lemma Vd:a6 px 4294967329 35433480196 511 0 0 4 [] Cf ap=true:=by decide +kernel
lemma Io:X px ap 4:=d0 (H (F j2)) a4 Vd
lemma w1:X ty ai 4:=U (H (F (I b5))) Io
lemma Q7:X 798723 ak 4:=U (F (F (I b5))) w1
lemma bZ:X 45067 ah 4:=U (I (F (I b5))) w1
lemma Ip:X uQ ak 4:=U (G (I (I b5))) s1
lemma cA:X jd al 4:=U (H (I (I b5))) Q8
lemma Vf:a6 eo 4831838528 s3 fs 2080 2210 7 [] Ch ax=true:=by decide +kernel
lemma Q9:X eo ax 7:=d0 (F (F j2)) (E (a2 (F (I (I b5))) Iq) (E (a2 (G (H (F b5))) cA) a4)) Vf
lemma Ir:X mg aN 7:=U (I (I (I b5))) Q9
lemma cB:X 9817030656 ao 4:=U (G (G (G b6))) W4
lemma Vg:a6 kw 1335297 528390 fs 2080 2145 6 [] Ci ai=true:=by decide +kernel
lemma J1:X kw ai 6:=d0 (I (F j2)) (E m4 (E w1 a4)) Vg
lemma cC:X jv ao 6:=U (H (G (G b6))) J1
lemma Is:X jh bd 6:=U (F (G (G b6))) R0
lemma Vi:a6 cu pa ix ig ny 0x21863 8 [] Ck bd=true:=by decide +kernel
lemma J2:X cu bd 8:=d0 (G (I j2)) (E (a2 (I (G (G b6))) cB) (E (a2 (I (G (G b6))) cC) (E Is a4))) Vi
lemma cD:X gg aN 8:=U (G (H (G b6))) J2
lemma cE:X qq aN 8:=U (H (H (G b6))) J2
lemma o6:a5 fr 7:=a7 (U (F (H (G b6))) (Z i7))
lemma Mm:a5 uN 7:=a7 (U (I (H (G b6))) (Z o6))
lemma Vj:a6 cy gp jy cw da 0x228a1862965965 10 [] Cl aN=true:=by decide +kernel
lemma cF:a1 cy aN 10 []:=b4 (H (I j2)) (E (a2 (G (F (G b6))) Q7) (E (a2 (H (F (G b6))) bZ) (E (a2 (H (F (G b6))) e3) (E (a2 (G (F (G b6))) Ip) (E Ir (E cD (E cE (E (Y 3963 o6) (E (Y 3963 Mm) a4))))))))) Vj
lemma R1:X sc ak 4:=U (F (F (G b6))) w1
lemma cG:X 57358 aw 4:=U (I (F (G b6))) w1
lemma cH:X qt aw 6:=U (G (I (G b6))) t8
lemma cI:X qr bh 7:=U (H (I (G b6))) Q4
lemma cJ:X mb ar 4:=U (F (I (G b6))) m4
lemma It:X ic ar 6:=U (I (I (G b6))) t7
lemma Vk:a6 cu pa ix ig ny 0x22863 8 [] Cm bf=true:=by decide +kernel
lemma z4:X cu bf 8:=d0 (F (I j2)) (E (a2 (G (G (H b6))) cJ) (E (a2 (G (G (H b6))) It) (E (Y 3551 v6) a4))) Vk
lemma cK:X gg bh 8:=U (H (G (H b6))) z4
lemma cL:X mm bh 8:=U (F (G (H b6))) z4
lemma Ml:a5 3993615 7:=a7 (U (I (G (H b6))) (Z o6))
lemma Vl:a6 cy gp jy cw ga 0x228618a3965 10 [bR] Cn bh=true:=by decide +kernel
lemma cM:a1 cy bh 10 [bR]:=b4 (I (I j2)) (E (a2 (G (H (H b6))) R1) (E (a2 (H (H (H b6))) cG) (E (a2 (H (H (H b6))) cH) (E cI (E cK (E cL (E (Y 3579 Ml) a4))))))) Vl
lemma cN:X kw bg 7:=U (F (H (H b6))) Q4
lemma cO:X gg bg 8:=U (I (H (H b6))) z4
lemma cP:X qs bg 8:=U (G (F (H b6))) z4
lemma Iu:a5 uR 5:=a7 (U (H (F (H b6))) (Z n7))
lemma Vm:a6 cy gp jy cw ea 0x8a29258618a5 10 [bR,cs] Co bg=true:=by decide +kernel
lemma cQ:a1 cy bg 10 [bR,cs]:=b4 (G (G j3)) (E (a2 (F (F (H b6))) Q7) (E cN (E cO (E cP (E (a2 (I (F (H b6))) w1) (E (Y 4027 Iu) (E (Y 4027 V1) (E (Y 4027 Mm) a4)))))))) Vm
lemma cR:X qu az 7:=U (G (I (H b6))) Q9
lemma cS:X fr az 8:=U (H (I (H b6))) J2
lemma cT:X gg az 8:=U (F (I (H b6))) J2
lemma cU:X 53261 ap 4:=U (I (I (H b6))) Io
lemma R2:X fw ak 4:=U (G (G (F b6))) s1
lemma Iv:X ew ap 4:=U (H (G (F b6))) p5
lemma sE:a5 qq 7:=a7 (U (F (G (F b6))) (Z o6))
lemma Vn:a6 cy gp jy cw da 0x228a59658618a5 10 [bx,bR,cs] Cp az=true:=by decide +kernel
lemma cV:a1 cy az 10 [bx,bR,cs]:=b4 (H (G j3)) (E (a2 (I (G (F b6))) R1) (E cR (E cS (E cT (E (a2 (G (H (F b6))) cU) (E (a2 (I (G (F b6))) R2) (E (a2 (G (H (F b6))) Iv) (E (Y 3835 Ml) (E (Y 3835 sE) a4))))))))) Vn
lemma cW:X 83906565 ak 4:=U (H (H (F b6))) Q8
lemma cX:X 2662410 ak 4:=U (F (H (F b6))) W3
lemma cY:X kw ak 6:=U (I (H (F b6))) J1
lemma cZ:X qr ak 6:=U (G (F (F b6))) o7
lemma dA:X qu ak 6:=U (H (F (F b6))) t8
lemma dB:X mg ak 6:=U (F (F (F b6))) t8
lemma dC:X 167813130 ak 4:=U (I (F (F b6))) p6
lemma dD:X 1331205 ak 4:=U (G (I (F b6))) m4
lemma dE:a5 3461133 5:=a7 (U (H (I (F b6))) (Z n7))
lemma dF:a5 187478016 5:=a7 (U (F (I (F b6))) (Z k0))
lemma dG:a5 qt 5:=a7 (U (I (I (F b6))) (Z t5))
lemma rU:a5 gg 7:=a7 (U (G (G (I b6))) (Z o6))
abbrev Ty:=g3 cy gp Cq ak
abbrev Ud:=u9 cy gp jy cw dq
abbrev P4:=l3 cw dq tp 10 [bx,bR,cc,cs] cy Ty
abbrev y1:=P4.flatMap (fun s=>l4 cy cw dq 9 (true,s))
abbrev y0:=I3 cy gp jy cw dq 9
set_option maxHeartbeats 0 in
lemma Ss:(y1.take 6).all (y0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Su:((y1.drop 6).take 10).all (y0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sv:((y1.drop 16).take 8).all (y0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sw:((y1.drop 24).take 22).all (y0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sx:(y1.drop 46).all (y0)=true:=by decide +kernel
lemma Tu:y1.all (y0)=true:=M0 Ss (i1 Su (i1 Sv (i1 Sw Sx)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vo:P4.all (Ud 10)=true:=G5 cy gp jy cw dq 7 P4 (by decide +kernel) Tu
lemma dH:a1 cy ak 10 [bx,bR,cc,cs]:=b4 (F (G j3)) (E R2 (E (Y 4091 Iu) (E R1 (E Ip (E Q7 (E cW (E cX (E cY (E cZ (E dA (E dB (E dC (E dD (E (Y 4091 dE) (E (Y 4091 dF) (E (Y 4091 dG) (E (Y 4091 rU) a4))))))))))))))))) Vo
lemma dI:a1 cy ak 10 [bx,bR,cs]:=b9 cc (H (G (I b6))) cV (b8 (F (G (I b6))) dH)
lemma dJ:a1 cy ak 10 [bR,cs]:=b9 bx (I (G (I b6))) cQ (b8 (G (H (I b6))) dI)
lemma dK:a1 cy ak 10 [bR]:=b9 cs (H (H (I b6))) cM (b8 (F (H (I b6))) dJ)
lemma dL:a1 cy ak 10 []:=b9 bR (I (H (I b6))) cF (b8 (F (F (F b3))) dK)
lemma p4:X cy ak 10:=g0 dL
lemma D5:X de ar 10:=U (G (F (I b6))) p4
lemma dM:a1 a9 bf 14 bf:=d8 d6 d9 (H (F (I b6))) (a2 (G (G (H b6))) D5)
lemma dN:a1 a9 (B 3807) 14 (B 3807):=d8 d6 d9 (F (F (I b6))) (a2 (I (F (I b6))) D5)
lemma dO:a1 a9 bi 14 bi:=d8 d6 d9 (G (I (I b6))) (a2 (H (I (I b6))) D5)
lemma dP:a1 a9 bp 14 bp:=d8 d6 d9 (F (I (I b6))) (a2 (I (I (I b6))) D5)
lemma dQ:a1 a9 ar 14 ar:=d8 d6 d9 (G (G (G c6))) D5
lemma Vp:a6 dm 579076288 17303552 qw 0 0 7 [] Cr aF=true:=by decide +kernel
lemma q9:X dm aF 7:=d0 (I (G j3)) a4 Vp
lemma dR:X dm ax 7:=U (H (G (G c6))) q9
lemma dS:X ke ax 7:=U (F (G (G c6))) q9
lemma dT:X gf ax 7:=U (I (G (G c6))) q9
lemma dU:X oe ao 4:=U (G (H (G c6))) s0
lemma dV:X ju al 4:=U (H (H (G c6))) s0
lemma Iw:X jr al 4:=U (F (H (G c6))) p5
lemma dW:X 715655850 al 7:=U (I (H (G c6))) y9
lemma Jc:X iq ao 4:=U (G (F (G c6))) s1
lemma Vq:a6 dg uE 19400706 fe ea 0x9629659628a2 10 [] Cs ax=true:=by decide +kernel
lemma Ix:X dg ax 10:=d0 (G (H j3)) (E dR (E dS (E dT (E (a2 (F (I (I b5))) dU) (E (a2 (G (H (F b5))) dV) (E (a2 (G (H (F b5))) Iw) (E (a2 (G (H (F b5))) dW) (E (a2 (F (I (I b5))) Jc) a4)))))))) Vq
lemma dX:a1 a9 ax 14 ax:=d8 d6 d9 (H (F (G c6))) Ix
lemma dY:X ev az 7:=U (F (F (G c6))) q9
lemma dZ:X kc az 7:=U (I (F (G c6))) q9
lemma Vr:a6 ml 301991121 rh 16383 32 32 5 [] Ct ah=true:=by decide +kernel
lemma D6:X ml ah 5:=d0 (H (H j3)) (E I9 a4) Vr
lemma R3:X ry ak 5:=U (G (I (G c6))) D6
lemma Iy:X uy ak 5:=U (H (I (G c6))) D6
lemma eA:X 184549387 ao 4:=U (F (I (G c6))) s0
lemma Vs:a6 rq 704643817 16779266 uV 32 34 7 [] Cu bd=true:=by decide +kernel
lemma Iz:X rq bd 7:=d0 (F (H j3)) (E (a2 (I (G (G b6))) eA) a4) Vs
lemma eB:X 647653760 az 7:=U (I (I (G c6))) Iz
lemma eC:X 14380416 az 7:=U (G (G (H c6))) Iz
set_option maxHeartbeats 0 in
lemma Vt:a6 dc kd li fp ea 0x8a29659248a2 10 [] Cv az=true:=by decide +kernel
lemma Ja:X dc az 10:=d0 (I (H j3)) (E dY (E dZ (E (a2 (I (G (F b6))) R3) (E (a2 (I (G (F b6))) Iy) (E (a2 (G (H (F b6))) p5) (E (a2 (G (H (F b6))) Iv) (E eB (E eC a4)))))))) Vt
lemma Jb:X dc bu 10:=U (H (G (H c6))) Ja
lemma eD:a1 a9 bu 14 bu:=d8 d6 d9 (F (G (H c6))) Jb
lemma z5:X de ao 10:=U (I (G (H c6))) p4
lemma eE:a1 a9 bd 14 bd:=d8 d6 d9 (G (H (H c6))) (a2 (I (G (G b6))) z5)
lemma eF:a1 a9 (B 3823) 14 (B 3823):=d8 d6 d9 (H (H (H c6))) (a2 (F (H (H c6))) z5)
lemma eG:a1 a9 be 14 be:=d8 d6 d9 (I (H (H c6))) (a2 (G (F (H c6))) z5)
lemma eH:a1 a9 bo 14 bo:=d8 d6 d9 (H (F (H c6))) (a2 (F (F (H c6))) z5)
lemma eI:a1 a9 ao 14 ao:=d8 d6 d9 (I (F (H c6))) z5
lemma eJ:X mw al 4:=U (G (I (H c6))) m4
lemma eK:X 11012736 al 4:=U (H (I (H c6))) w1
lemma eL:X ma al 6:=U (F (I (H c6))) o7
lemma eM:X qd al 4:=U (I (I (H c6))) s1
lemma eN:X iq aq 4:=U (G (G (F c6))) s0
lemma eO:X kf aq 4:=U (H (G (F c6))) g1
lemma Vu:a6 uH 536870945 83886084 511 0 0 3 [] Cw ax=true:=by decide +kernel
lemma eP:X uH ax 3:=d0 (G (F j3)) a4 Vu
lemma Vv:a6 uD 680788009 85983236 ji 2080 2211 7 [] Cx ax=true:=by decide +kernel
lemma eQ:X uD ax 7:=d0 (H (F j3)) (E eP (E (a2 (F (I (I b5))) Jc) a4)) Vv
lemma eR:X qm aF 7:=U (F (G (F c6))) eQ
lemma Jd:X gf aF 7:=U (I (G (F c6))) q9
set_option maxHeartbeats 0 in
lemma Vw:a6 dg uE 19400706 fe gn 0x259628a2965963965 10 [] Cy aF=true:=by decide +kernel
lemma R4:X dg aF 10:=d0 (F (F j3)) (E (a2 (G (H (F c6))) eJ) (E (a2 (G (H (F c6))) eK) (E (a2 (G (H (F c6))) eL) (E (a2 (G (H (F c6))) eM) (E (a2 (H (H (F c6))) eN) (E (a2 (H (H (F c6))) eO) (E eR (E q9 (E Jd (E (a2 (H (H (F c6))) Jw) (E (a2 (G (H (F c6))) Iw) a4))))))))))) Vw
lemma eS:a1 a9 aF 14 aF:=d8 d6 d9 (F (H (F c6))) R4
lemma Je:X dc bt 10:=U (I (H (F c6))) Ja
lemma eT:a1 a9 bt 14 bt:=d8 d6 d9 (G (F (F c6))) Je
lemma D7:X de aq 10:=U (H (F (F c6))) p4
lemma eU:a1 a9 (B 3575) 14 (B 3575):=d8 d6 d9 (F (F (F c6))) (a2 (I (F (F c6))) D7)
lemma eV:a1 a9 (B 3831) 14 (B 3831):=d8 d6 d9 (G (I (F c6))) (a2 (H (I (F c6))) D7)
lemma eW:a1 a9 bj 14 bj:=d8 d6 d9 (F (I (F c6))) (a2 (I (I (F c6))) D7)
lemma eX:a1 a9 bn 14 bn:=d8 d6 d9 (G (G (I c6))) (a2 (F (H (G a8))) D7)
lemma eY:a1 a9 aq 14 aq:=d8 d6 d9 (H (G (I c6))) D7
lemma J3:X dg aj 9:=U (F (G (I c6))) v9
lemma R5:X uk aj 4:=U (I (G (I c6))) t6
lemma R6:X uX aj 4:=U (G (H (I c6))) g1
lemma R7:X ox aj 4:=U (H (H (I c6))) g1
lemma R8:X rt aj 4:=U (F (H (I c6))) g1
lemma R9:X 166440 aj 4:=U (I (H (I c6))) g1
lemma S0:X pb aj 4:=U (G (F (I c6))) g1
lemma S1:X 2730 aj 4:=U (H (F (I c6))) s1
lemma S2:X uj aj 6:=U (F (F (I c6))) m1
lemma S3:X ms aj 6:=U (I (F (I c6))) m1
lemma S4:X uh aj 8:=U (G (I (I c6))) w3
lemma S5:X sd aj 7:=U (H (I (I c6))) Nw
lemma S6:X rr aj 8:=U (F (I (I c6))) G0
lemma S7:X ui aj 8:=U (I (I (I c6))) G0
lemma S8:X rp aj 9:=U (G (G (G c2))) v9
lemma sF:X 798912 ai 4:=U (H (G (G c2))) s1
lemma Yx:a6 eb la oq dj qz qy 11 [] Fz bl=true:=by decide +kernel
lemma oX:a1 eb bl 11 []:=b4 (I (F j3)) (E (a2 (G (F (G a8))) F8) (E (a2 (G (F (G a8))) J3) (E (a2 (G (F (G a8))) F6) (E (a2 (G (F (G a8))) A7) (E (a2 (G (F (G a8))) F9) (E (a2 (G (F (G a8))) R5) (E (a2 (G (F (G a8))) R6) (E (a2 (G (F (G a8))) R7) (E (a2 (G (F (G a8))) R8) (E (a2 (G (F (G a8))) R9) (E (a2 (G (F (G a8))) S0) (E (a2 (G (F (G a8))) S1) (E (a2 (G (F (G a8))) S2) (E (a2 (G (F (G a8))) S3) (E (a2 (G (F (G a8))) S4) (E (a2 (G (F (G a8))) S5) (E (a2 (G (F (G a8))) S6) (E (a2 (G (F (G a8))) S7) (E (a2 (G (F (G a8))) S8) (E (a2 (I (H (G a8))) s1) (E (a2 (I (H (G a8))) A9) (E (a2 (I (H (G a8))) sF) a4)))))))))))))))))))))) Yx
lemma sD:X dg bc 10:=U (F (G (G c2))) R4
lemma Zy:a6 eb la oq dj rf re 11 [bx] Ha bc=true:=by decide +kernel
lemma qU:a1 eb bc 11 [bx]:=b4 (G (I j3)) (E (a2 (I (H (F b3))) F8) (E (a2 (I (H (F b3))) J3) (E (a2 (I (H (F b3))) F6) (E (a2 (I (H (F b3))) A7) (E (a2 (I (H (F b3))) F9) (E (a2 (I (H (F b3))) R5) (E (a2 (I (H (F b3))) R6) (E (a2 (I (H (F b3))) R7) (E (a2 (I (H (F b3))) R8) (E (a2 (I (H (F b3))) R9) (E (a2 (I (H (F b3))) S0) (E (a2 (I (H (F b3))) S1) (E (a2 (I (H (F b3))) S2) (E (a2 (I (H (F b3))) S3) (E (a2 (I (H (F b3))) S4) (E (a2 (I (H (F b3))) S5) (E (a2 (I (H (F b3))) S6) (E (a2 (I (H (F b3))) S7) (E (a2 (I (H (F b3))) S8) (E (a2 (G (F (F b3))) Q1) (E sD a4))))))))))))))))))))) Zy
abbrev Ua:=g3 eb la Hb aj
abbrev Ug:=u9 eb la oq dj ch
abbrev P7:=l3 dj ch rj 11 [bx,bR] eb Ua
abbrev P2:=P7.flatMap (fun s=>l4 eb dj ch 10 (true,s))
abbrev P0:=I3 eb la oq dj ch 10
set_option maxHeartbeats 0 in
lemma To:(P2.take 18).all (P0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tp:(P2.drop 18).all (P0)=true:=by decide +kernel
lemma Tx:P2.all (P0)=true:=M0 To Tp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zz:P7.all (Ug 11)=true:=G5 eb la oq dj ch 8 P7 (by decide +kernel) Tx
lemma qV:a1 eb aj 11 [bx,bR]:=b4 (H (I j3)) (E F8 (E J3 (E F6 (E A7 (E F9 (E R5 (E R6 (E R7 (E R8 (E R9 (E S0 (E S1 (E S2 (E S3 (E S4 (E S5 (E S6 (E S7 (E S8 a4))))))))))))))))))) Zz
lemma oY:a1 eb aj 11 [bx]:=b9 bR (H (F (F b3))) qU (b8 (I (G (G c2))) qV)
lemma oZ:a1 eb aj 11 []:=b9 bx (G (H (G c2))) oX (b8 (H (H (G c2))) oY)
lemma z6:X eb aj 11:=g0 oZ
lemma S9:X ro al 11:=U (F (H (G c2))) z6
lemma eZ:a1 a9 (B 2043) 14 (B 2043):=d8 d6 d9 (I (H (G c2))) (a2 (G (F (G c2))) S9)
lemma Vx:a6 db gc il cf 32 32 11 [] Cz bt=true:=by decide +kernel
lemma fA:a1 db bt 11 []:=b4 (F (I j3)) (E Je a4) Vx
lemma Vy:a6 db gc il cf 32 32 11 [bL] Da bu=true:=by decide +kernel
lemma fB:a1 db bu 11 [bL]:=b4 (I (I j3)) (E Jb a4) Vy
lemma Vz:a6 uF 679740009 18876416 uV 32 32 8 [] Db aF=true:=by decide +kernel
lemma fC:X uF aF 8:=d0 (G (G j4)) (E Jd a4) Vz
lemma fD:X 920128896 be 8:=U (H (F (G c2))) fC
lemma Wa:a6 dc kd li fp 32 32 9 [] Dc be=true:=by decide +kernel
lemma fE:a1 dc be 9 []:=b4 (H (G j4)) (E fD a4) Wa
lemma fF:X ev aN 7:=U (F (F (G c2))) q9
lemma Wb:a6 dc kd li fp 32 33 9 [bw] Dd aN=true:=by decide +kernel
lemma fG:a1 dc aN 9 [bw]:=b4 (F (G j4)) (E fF a4) Wb
lemma fH:X js bc 7:=U (I (F (G c2))) q9
lemma Wc:a6 dc kd li fp 32 33 9 [cv,bw] De bc=true:=by decide +kernel
lemma fI:a1 dc bc 9 [cv,bw]:=b4 (I (G j4)) (E fH a4) Wc
lemma T0:X ug ah 4:=U (G (I (G c2))) p6
lemma fJ:X 13312000 ah 4:=U (H (I (G c2))) p6
lemma fK:X kf ah 4:=U (F (I (G c2))) e3
lemma fL:X ld ah 4:=U (I (I (G c2))) e3
lemma fM:X 647495680 ah 4:=U (G (G (H c2))) g1
lemma fN:X 102236544 ah 4:=U (H (G (H c2))) e3
set_option maxHeartbeats 0 in
lemma Wd:a6 dc kd li fp cz 0x924924924924924924 9 [4032,cv,bw] Df ah=true:=by decide +kernel
lemma fO:a1 dc ah 9 [4032,cv,bw]:=b4 (G (H j4)) (E Nq (E W9 (E z3 (E T0 (E fJ (E fK (E fL (E Jf (E p6 (E fM (E fN (E e3 a4)))))))))))) Wd
lemma fP:a1 dc ah 9 [cv,bw]:=b9 4032 (H (I (H b5))) fI (b8 (F (G (H c2))) fO)
lemma fQ:a1 dc ah 9 [bw]:=b9 cv (I (G (H c2))) fG (b8 (G (H (H c2))) fP)
lemma fR:a1 dc ah 9 []:=b9 bw (H (H (H c2))) fE (b8 (F (H (F b5))) fQ)
lemma Jg:X dc ah 9:=g0 fR
lemma J4:X dc an 9:=U (F (H (H c2))) Jg
lemma Jh:X oi ak 8:=U (I (H (H c2))) G0
lemma fS:X 13844532 ak 5:=U (G (F (H c2))) D6
lemma Ji:X 13847808 ak 5:=U (H (F (H c2))) D6
lemma fT:X 839065650 ak 5:=U (F (F (H c2))) D6
lemma We:a6 uK 436207641 rh 4095 32 32 5 [] Dg ah=true:=by decide +kernel
lemma fU:X uK ah 5:=d0 (H (H j4)) (E g1 a4) We
lemma fV:X 302064786 ak 5:=U (I (F (H c2))) fU
lemma fW:X uY ak 4:=U (G (I (H c2))) g1
lemma fX:X qp ak 4:=U (H (I (H c2))) g1
lemma fY:X nf ak 4:=U (F (I (H c2))) g1
lemma fZ:X ld ak 4:=U (I (I (H c2))) g1
lemma gA:X 23991418880 ar 4:=U (G (G (F c2))) e3
lemma Wf:a6 kr 6744440848 ta fs 2080 2210 7 [] Dh au=true:=by decide +kernel
lemma gB:X kr au 7:=d0 (F (H j4)) (E (a2 (H (I (F b5))) gA) (E (a2 (H (I (F b5))) Q5) a4)) Wf
lemma Wg:a6 fy 6744442256 ta ji 32 32 8 [] Di au=true:=by decide +kernel
lemma Jj:X fy au 8:=d0 (I (H j4)) (E gB a4) Wg
lemma gC:X 369190294 bk 8:=U (H (G (F c2))) Jj
lemma gD:X 5858710 bk 8:=U (F (G (F c2))) Jj
lemma Jn:X 83220 an 4:=U (I (G (F c2))) s1
lemma Jm:X uL an 4:=U (G (H (F c2))) e3
set_option maxHeartbeats 0 in
lemma Wh:a6 db gc il cf cx uq 11 [bL,bw] Dj bk=true:=by decide +kernel
lemma gE:a1 db bk 11 [bL,bw]:=b4 (G (F j4)) (E (a2 (H (H (F c2))) J4) (E (a2 (F (H (F c2))) Jh) (E (a2 (F (H (F c2))) R3) (E (a2 (F (H (F c2))) fS) (E (a2 (F (H (F c2))) Ji) (E (a2 (F (H (F c2))) fT) (E (a2 (F (H (F c2))) fV) (E (a2 (F (H (F c2))) fW) (E (a2 (F (H (F c2))) fX) (E (a2 (F (H (F c2))) fY) (E (a2 (F (H (F c2))) fZ) (E gC (E gD (E (a2 (H (H (F c2))) Jn) (E (a2 (H (H (F c2))) Jm) a4))))))))))))))) Wh
lemma Jk:X gb bs 10:=U (I (H (F c2))) Ix
lemma Wi:a6 db gc il cf 32 32 11 [cv,bL,bw] Dk bs=true:=by decide +kernel
lemma gF:a1 db bs 11 [cv,bL,bw]:=b4 (H (F j4)) (E Jk a4) Wi
lemma Jl:X gb br 10:=U (G (F (F c2))) R4
lemma Wj:a6 db gc il cf 32 32 11 [4032,cv,bL,bw] Dl br=true:=by decide +kernel
lemma gG:a1 db br 11 [4032,cv,bL,bw]:=b4 (F (F j4)) (E Jl a4) Wj
lemma J5:a5 ky 6:=a7 (U (H (F (F c2))) (Z f7))
lemma gH:X 12782592 an 4:=U (F (F (F c2))) s1
lemma gI:X 805506048 an 4:=U (I (F (F c2))) p5
lemma gJ:X ld an 4:=U (G (I (F c2))) s1
lemma gK:X nf an 4:=U (H (I (F c2))) s0
lemma gL:X lf an 4:=U (F (I (F c2))) s0
lemma gM:X ts an 4:=U (I (I (F c2))) s0
lemma gN:X uY an 4:=U (G (G (I c2))) s1
lemma gO:X 5324820 an 4:=U (H (G (I c2))) e3
lemma gP:X qp an 4:=U (F (G (I c2))) e3
lemma gQ:X 374865942 an 5:=U (I (G (I c2))) W7
lemma gR:X 5857302 an 6:=U (G (H (I c2))) J1
lemma gS:X 369188886 an 6:=U (H (H (I c2))) J1
lemma gT:X oi an 8:=U (F (H (I c2))) W2
lemma D8:X md ai 9:=U (I (H (I c2))) v9
lemma gU:X 14380470 an 9:=U (G (F (I c2))) D8
lemma gV:X gb an 9:=U (H (F (I c2))) v9
abbrev Tz:=g3 db gc Dm an
abbrev Ue:=u9 db gc il cf ch
abbrev P5:=l3 cf ch rk 11 [63,4032,cv,bL,bw] db Tz
abbrev v3:=P5.flatMap (fun s=>l4 db cf ch 10 (true,s))
abbrev v2:=I3 db gc il cf ch 10
set_option maxHeartbeats 0 in
lemma Sy:(v3.take 4).all (v2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sz:((v3.drop 4).take 2).all (v2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ta:((v3.drop 6).take 3).all (v2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tb:((v3.drop 9).take 8).all (v2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tc:((v3.drop 17).take 12).all (v2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Td:(v3.drop 29).all (v2)=true:=by decide +kernel
lemma Tv:v3.all (v2)=true:=M0 Sy (i1 Sz (i1 Ta (i1 Tb (i1 Tc Td))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wk:P5.all (Ue 11)=true:=G5 db gc il cf ch 8 P5 (by decide +kernel) Tv
lemma gW:a1 db an 11 [63,4032,cv,bL,bw]:=b4 (I (F j4)) (E (Y 3071 J5) (E J4 (E Jm (E Jn (E gH (E gI (E gJ (E gK (E gL (E gM (E gN (E gO (E gP (E gQ (E gR (E gS (E gT (E gU (E gV a4))))))))))))))))))) Wk
lemma gX:a1 db an 11 [4032,cv,bL,bw]:=b9 63 (F (F (I c2))) gG (b8 (I (F (I c2))) gW)
lemma gY:a1 db an 11 [cv,bL,bw]:=b9 4032 (G (I (I c2))) gF (b8 (H (I (I c2))) gX)
lemma gZ:a1 db an 11 [bL,bw]:=b9 cv (F (I (I c2))) gE (b8 (I (I (I c2))) gY)
lemma hB:a1 db an 11 [bL]:=b9 bw (G (G (G c4))) fB (b8 (H (G (G b5))) gZ)
lemma hC:a1 db an 11 []:=b9 bL (H (G (G c4))) fA (b8 (I (I (G a8))) hB)
lemma Jo:X db an 11:=g0 hC
lemma hE:a1 a9 bk 14 bk:=d8 d6 d9 (F (G (G c4))) (a2 (H (H (F c2))) Jo)
lemma hG:a1 a9 bh 14 bh:=d8 d6 d9 (I (G (G c4))) (a2 (G (H (H b6))) p4)
lemma hH:a1 a9 az 14 az:=d8 d6 d9 (G (H (G c4))) (a2 (I (G (F b6))) p4)
lemma hI:a1 a9 aN 14 aN:=d8 d6 d9 (H (H (G c4))) (a2 (G (F (G b6))) p4)
lemma hJ:a1 a9 bg 14 bg:=d8 d6 d9 (F (H (G c4))) (a2 (F (F (H b6))) p4)
lemma hO:a1 a9 ak 14 ak:=d8 d6 d9 (I (H (G c4))) p4
lemma hQ:a1 a9 (B 2045) 14 (B 2045):=d8 d6 d9 (G (F (G c4))) (a2 (H (F (G c4))) z6)
lemma hU:a1 a9 bs 14 bs:=d8 d6 d9 (F (F (G c4))) Jk
lemma hV:a1 a9 (B 3581) 14 (B 3581):=d8 d6 d9 (I (F (G c4))) (a2 (G (I (G c4))) z6)
lemma Jp:X uG aj 11:=U (H (I (G c4))) z6
lemma hW:a1 a9 (B 3837) 14 (B 3837):=d8 d6 d9 (F (I (G c4))) (a2 (I (I (G c4))) Jp)
lemma hX:a1 a9 bc 14 bc:=d8 d6 d9 (G (G (H c4))) (a2 (I (H (F b3))) z6)
lemma hY:a1 a9 bl 14 bl:=d8 d6 d9 (H (G (H c4))) (a2 (G (F (G a8))) z6)
lemma Wl:a6 pp 7022731745 35517896710 qx 32 32 12 [] Dn aj=true:=by decide +kernel
lemma hZ:a1 pp aj 12 []:=b4 (G (I j4)) (E Jp a4) Wl
lemma iA:X pp aj 12:=g0 hZ
lemma iB:a1 a9 aj 14 aj:=d8 d6 d9 (F (G (H c4))) iA
lemma iC:a1 a9 (B 2046) 14 (B 2046):=d8 d6 d9 (I (G (H c4))) (a2 (G (H (H c4))) S9)
lemma iD:a1 a9 br 14 br:=d8 d6 d9 (H (H (H c4))) Jl
lemma T1:X dg ai 9:=U (F (H (H c4))) D8
lemma iE:X dg al 9:=U (I (H (H c4))) D8
lemma Wm:a6 cm eg du bv 2080 2080 10 [] Do al=true:=by decide +kernel
lemma iF:a1 cm al 10 []:=b4 (H (I j4)) (E iE (E Oc a4)) Wm
lemma Wn:a6 cm eg du bv 2080 2080 10 [bz] Dp ai=true:=by decide +kernel
lemma iG:a1 cm ai 10 [bz]:=b4 (F (I j4)) (E B1 (E T1 a4)) Wn
lemma Jq:X kn ah 8:=U (G (F (H c4))) w3
lemma Wo:a6 cm eg du bv 2080 2145 10 [bx,bz] Dq ah=true:=by decide +kernel
lemma iH:a1 cm ah 10 [bx,bz]:=b4 (I (I j4)) (E Jq (E G3 a4)) Wo
lemma Jr:X em bi 7:=U (H (F (H c4))) Q9
lemma Wp:a6 dn lc km cb 32 33 9 [] Dr bi=true:=by decide +kernel
lemma iI:a1 dn bi 9 []:=b4 (G (G j5)) (E Jr a4) Wp
lemma Js:X sr bj 8:=U (F (F (H c4))) z4
lemma Wq:a6 dn lc km cb 32 32 9 [ca] Ds bj=true:=by decide +kernel
lemma iJ:a1 dn bj 9 [ca]:=b4 (H (G j5)) (E Js a4) Wq
lemma J6:a5 nj 7:=a7 (U (I (F (H c4))) (Z i7))
lemma Jt:X lk ah 4:=U (G (I (H c4))) t6
lemma Ju:X sn ah 6:=U (H (I (H c4))) o7
lemma Wr:a6 pe 2160068280 60132165634 cb ea 0x8a28a4922864 9 [] Dt ah=true:=by decide +kernel
lemma Jv:X pe ah 9:=d0 (F (G j5)) (E D3 (E (Y 3967 J6) (E w4 (E T0 (E Jt (E Ju (E F3 (E t7 a4)))))))) Wr
lemma iK:X dn ay 9:=U (F (I (H c4))) Jv
lemma iL:a1 dn bq 9 [bL,ca]:=P8 [bL,ca] (a2 (I (I (H c4))) iK)
lemma iN:X 45108338730 aN 8:=U (G (G (F c4))) Jx
lemma Wt:a6 dn lc km cb 32 32 9 [63,bL,ca] Dv aN=true:=by decide +kernel
lemma iO:a1 dn aN 9 [63,bL,ca]:=b4 (I (G j5)) (E iN a4) Wt
lemma z7:a5 kt 5:=a7 (U (H (G (F c4))) (Z k0))
lemma iP:X 172074 ah 4:=U (F (G (F c4))) g1
lemma Wu:a6 dn lc km cb ii 0x8a48e4922 9 [63,cv,bL,ca] Dw ah=true:=by decide +kernel
lemma iQ:a1 dn ah 9 [63,cv,bL,ca]:=b4 (G (H j5)) (E w4 (E F4 (E Om (E (Y 3967 z7) (E iP (E o7 a4)))))) Wu
lemma iR:a1 dn ah 9 [63,bL,ca]:=b9 cv (I (G (H c2))) iO (b8 (I (G (F c4))) iQ)
lemma iS:a1 dn ah 9 [bL,ca]:=b9 63 (G (H (F c4))) iL (b8 (H (H (F c4))) iR)
lemma iT:a1 dn ah 9 [ca]:=b9 bL (F (H (F c4))) iJ (b8 (I (H (F c4))) iS)
lemma iU:a1 dn ah 9 []:=b9 ca (G (F (F c4))) iI (b8 (H (F (F c4))) iT)
lemma Jy:X dn ah 9:=g0 iU
lemma iV:X nh aq 9:=U (F (F (F c4))) Jy
lemma Wv:a6 cm eg du bv 32 32 10 [bx,bR,bz] Dx aq=true:=by decide +kernel
lemma iW:a1 cm aq 10 [bx,bR,bz]:=b4 (H (H j5)) (E iV a4) Wv
lemma iX:X dg ao 9:=U (I (F (F c4))) D8
lemma Ww:a6 cm eg du bv 32 32 10 [bL,bx,bR,bz] Dy ao=true:=by decide +kernel
lemma iY:a1 cm ao 10 [bL,bx,bR,bz]:=b4 (F (H j5)) (E iX a4) Ww
lemma Wx:a6 cm eg du bv 32 32 10 [bL,bw,bx,bR,bz] Dz aj=true:=by decide +kernel
lemma iZ:a1 cm aj 10 [bL,bw,bx,bR,bz]:=b4 (I (H j5)) (E J3 a4) Wx
lemma z8:a5 ng 8:=a7 (U (G (I (F c4))) (Z D2))
lemma Jz:X mb aw 4:=U (H (I (F c4))) s0
lemma Ka:X mo aw 4:=U (F (I (F c4))) e3
lemma Kb:X ie aw 4:=U (I (I (F c4))) s0
lemma Kc:X qd aw 4:=U (G (G (I c4))) s1
lemma Wy:a6 gb 839017904 67176454 fe im 0x8e38e3 8 [] Ea ah=true:=by decide +kernel
lemma jA:X gb ah 8:=d0 (G (F j5)) (E M1 (E J0 (E L2 (E y8 a4)))) Wy
lemma Kd:X dg aw 8:=U (H (G (I c4))) jA
lemma Zl:a6 cm eg du bv dx 0x8618a1965965862 10 [4032,bL,bw,bx,bR,bz] Gn bf=true:=by decide +kernel
lemma qA:a1 cm bf 10 [4032,bL,bw,bx,bR,bz]:=b4 (H (F j5)) (E (Y 3551 i7) (E (Y 3551 z8) (E (a2 (F (G (I c4))) Jz) (E (a2 (F (G (I c4))) Ka) (E (a2 (F (G (I c4))) Kb) (E (a2 (F (G (I c4))) Kc) (E (a2 (F (G (I c4))) Kd) (E (Y 3551 J6) (E (Y 3551 C9) (E z4 a4)))))))))) Zl
lemma Zm:a6 cm eg du bv da 0x218a1965965862 10 [4032,bL,bw,ca,bx,bR,bz] Go aw=true:=by decide +kernel
lemma qB:a1 cm aw 10 [4032,bL,bw,ca,bx,bR,bz]:=b4 (F (F j5)) (E (Y 3583 i7) (E (Y 3583 z8) (E Jz (E Ka (E Kb (E Kc (E Kd (E (Y 3583 J6) (E (Y 3583 C9) a4))))))))) Zm
lemma jB:a1 cm aw 10 [4032,bL,bw,bx,bR,bz]:=b9 ca (I (G (I c4))) qA (b8 (G (H (I c4))) qB)
lemma Wz:a6 cm eg du bv 32 33 10 [4032,bL,bw,bx,bR,cs,bz] Eb ay=true:=by decide +kernel
lemma jC:a1 cm ay 10 [4032,bL,bw,bx,bR,cs,bz]:=b4 (I (F j5)) (E J7 a4) Wz
lemma jD:a5 lx 5:=a7 (U (H (H (I c4))) (Z f3))
lemma jE:a5 460062747 6:=a7 (U (F (H (I c4))) (Z f7))
lemma jF:a5 gy 6:=a7 (U (I (H (I c4))) (Z v7))
lemma Xa:a6 ds o8 ns cb ga 0x218628a48a0 8 [] Ec V=true:=by decide +kernel
lemma T2:a5 ds 8:=h9 (G (I j5)) (E i7 (E k0 (E L3 (E f3 (E jD (E jE (E jF a4))))))) Xa
lemma jG:a5 jb 8:=a7 (U (G (F (I c4))) (Z T2))
lemma T3:a5 nh 8:=a7 (U (H (F (I c4))) (Z T2))
set_option maxHeartbeats 0 in
lemma Xb:a6 cm eg du bv cz 0x8619249249218e18a2 10 [63,4032,bL,bw,bx,bR,cs,bz] Ed V=true:=by decide +kernel
lemma jH:a1 cm V 10 [63,4032,bL,bw,bx,bR,cs,bz]:=b4 (H (I j5)) (E (Z i7) (E (Z J6) (E (Z C9) (E (Z y5) (E (Z z8) (E (Z y3) (E (Z F5) (E (Z D0) (E (Z q8) (E (Z Hw) (E (Z jG) (E (Z T3) a4)))))))))))) Xb
lemma jI:a1 cm V 10 [4032,bL,bw,bx,bR,cs,bz]:=b9 63 (F (I (G b5))) jC (b8 (F (F (I c4))) jH)
lemma jJ:a1 cm V 10 [4032,bL,bw,bx,bR,bz]:=b9 cs (H (F (I a8))) jB (b8 (I (F (I c4))) jI)
lemma jK:a1 cm V 10 [bL,bw,bx,bR,bz]:=b9 4032 (G (I (F a8))) iZ (b8 (G (I (I c4))) jJ)
lemma jL:a1 cm V 10 [bL,bx,bR,bz]:=b9 bw (G (G (G b5))) iY (b8 (H (I (I c4))) jK)
lemma jM:a1 cm V 10 [bx,bR,bz]:=b9 bL (F (G (G b5))) iW (b8 (F (I (I c4))) jL)
lemma jN:a1 cm V 10 [bx,bz]:=b9 bR (H (I (H a8))) iH (b8 (I (I (I c4))) jM)
lemma jO:a1 cm V 10 [bz]:=b9 bx (F (F (F a8))) iG (b8 (G (G (G c0))) jN)
lemma jP:a1 cm V 10 []:=b9 bz (I (F (I a8))) iF (b8 (H (G (G c0))) jO)
lemma Ke:a5 cm 10:=a7 (g0 jP)
lemma T4:a5 49085156205 10:=a7 (U (F (G (G c0))) (Z Ke))
lemma Kf:a5 tg 7:=a7 (U (I (G (G c0))) (Z o6))
lemma Kg:a5 uO 5:=a7 (U (G (H (G c0))) (Z k0))
lemma Lv:X gy ah 7:=U (H (H (G c0))) X5
lemma Km:a5 gz 5:=a7 (U (F (H (G c0))) (Z f3))
set_option maxHeartbeats 0 in
lemma Xc:a6 nq 6883901464 25839534086 cb cz 0x8e18a49249249238e1 9 [] Ee ah=true:=by decide +kernel
lemma T5:X nq ah 9:=d0 (F (I j5)) (E (Y 3967 Kf) (E (Y 3967 Kg) (E (Y 3967 z7) (E W9 (E Ny (E Np (E W8 (E W1 (E Nz (E t7 (E Lv (E (Y 3967 Km) a4)))))))))))) Xc
lemma Kh:X fj ao 9:=U (I (H (G c0))) T5
lemma jQ:X 57797512565 ao 9:=U (G (F (G c0))) Jy
lemma Xd:a6 ck ee dt bv 2080 2080 10 [] Ef ao=true:=by decide +kernel
lemma jR:a1 ck ao 10 []:=b4 (I (I j5)) (E Kh (E jQ a4)) Xd
lemma Ki:X ko ah 4:=U (H (F (G c0))) s0
lemma Kj:X sl ah 7:=U (F (F (G c0))) y9
lemma J8:X fh ah 7:=U (I (F (G c0))) y9
lemma Xe:a6 pi 2986484912 sp 0x3ffffffffffff ga 0x21864924920 9 [] Eg ah=true:=by decide +kernel
lemma Kk:X pi ah 9:=d0 (G (G j6)) (E w3 (E W1 (E y8 (E Ki (E J0 (E Kj (E J8 a4))))))) Xe
lemma Kl:X ux aj 9:=U (G (I (G c0))) Kk
lemma Xf:a6 ck ee dt bv 32 32 10 [bw] Eh aj=true:=by decide +kernel
lemma jS:a1 ck aj 10 [bw]:=b4 (H (G j6)) (E Kl a4) Xf
lemma J9:X np ah 4:=U (H (I (G c0))) p6
lemma T6:X pn ah 6:=U (F (I (G c0))) o7
lemma Zi:a6 fc o0 nl cb dx 0x8618a48a4924923 9 [] Gk bi=true:=by decide +kernel
lemma pR:a1 fc bi 9 []:=b4 (F (G j6)) (E (Y 3935 z7) (E (a2 (I (I (G c0))) z3) (E (a2 (I (I (G c0))) J9) (E (a2 (I (I (G c0))) D3) (E (a2 (I (I (G c0))) L7) (E (a2 (I (I (G c0))) w4) (E (a2 (I (I (G c0))) F4) (E (a2 (I (I (G c0))) T6) (E (a2 (I (I (G c0))) D4) (E Jr a4)))))))))) Zi
lemma aG:a6 fc o0 nl cb dx 0x8218a48a4924923 9 [ca] Hh bj=true:=by decide +kernel
lemma rC:a1 fc bj 9 [ca]:=b4 (I (G j6)) (E (Y 3959 z7) (E (a2 (G (G (H c0))) z3) (E (a2 (G (G (H c0))) J9) (E (a2 (G (G (H c0))) D3) (E (a2 (G (G (H c0))) L7) (E (a2 (G (G (H c0))) w4) (E (a2 (G (G (H c0))) F4) (E (a2 (G (G (H c0))) T6) (E (a2 (G (G (H c0))) D4) (E Js a4)))))))))) aG
lemma D9:a5 lq 5:=a7 (U (H (G (H c0))) (Z n7))
set_option maxHeartbeats 0 in
lemma aH:a6 fc o0 nl cb gn 0x238e18a48a4924923 9 [bL,ca] Hi ah=true:=by decide +kernel
lemma rD:a1 fc ah 9 [bL,ca]:=b4 (G (H j6)) (E (Y 3967 z7) (E z3 (E J9 (E D3 (E L7 (E w4 (E F4 (E T6 (E D4 (E (Y 3967 D9) (E (Y 3967 t9) a4))))))))))) aH
lemma pS:a1 fc ah 9 [ca]:=b9 bL (F (H (F c4))) rC (b8 (I (H (F c4))) rD)
lemma pT:a1 fc ah 9 []:=b9 ca (G (F (F c4))) pR (b8 (H (F (F c4))) pS)
lemma T7:X fc ah 9:=g0 pT
lemma jT:X fj ar 9:=U (F (G (H c0))) T7
lemma jU:X 53700198400 ah 4:=U (I (G (H c0))) t6
lemma T8:a5 2470 3:=a7 (U (G (H (H c0))) (Z n6))
lemma Xg:a6 s6 2453930001 18270912514 dk ny 0x23820 7 [] Ei ah=true:=by decide +kernel
lemma jV:X s6 ah 7:=d0 (H (H j6)) (E Oa (E m1 (E (Y 3967 L3) a4))) Xg
lemma jW:X 53700201650 ah 7:=U (H (H (H c0))) jV
set_option maxHeartbeats 0 in
lemma Xh:a6 pg 6456083888 51540133894 cl cx uv 9 [] Ej ah=true:=by decide +kernel
lemma Kn:X pg ah 9:=d0 (F (H j6)) (E F3 (E z3 (E J9 (E On (E s0 (E (Y 3967 D9) (E T0 (E jU (E Jt (E Ob (E Ju (E (Y 3967 T8) (E (Y 3967 Km) (E (Y 3967 Q6) (E jW a4))))))))))))))) Xh
lemma Ko:X cq ar 9:=U (F (H (H c0))) Kn
lemma Xi:a6 ck ee dt bv 2080 2080 10 [4032,bw] Ek ar=true:=by decide +kernel
lemma jX:a1 ck ar 10 [4032,bw]:=b4 (I (H j6)) (E jT (E Ko a4)) Xi
lemma Kp:X cq ay 9:=U (I (H (H c0))) Kn
lemma Xj:a6 ck ee dt bv 2080 2081 10 [4032,bw,ca] El ay=true:=by decide +kernel
lemma jY:a1 ck ay 10 [4032,bw,ca]:=b4 (G (F j6)) (E J7 (E Kp a4)) Xj
lemma T9:X fj ap 9:=U (G (F (H c0))) T7
lemma Xk:a6 ck ee dt bv 32 32 10 [63,4032,bw,ca] Em ap=true:=by decide +kernel
lemma jZ:a1 ck ap 10 [63,4032,bw,ca]:=b4 (H (F j6)) (E T9 a4) Xk
lemma Kq:X pt ap 9:=U (H (F (H c0))) T5
lemma K0:X fj ai 9:=U (F (F (H c0))) Kq
lemma Xl:a6 ck ee dt bv 32 32 10 [63,4032,bw,ca,cc] En ai=true:=by decide +kernel
lemma kA:a1 ck ai 10 [63,4032,bw,ca,cc]:=b4 (F (F j6)) (E K0 a4) Xl
lemma Xm:a6 ib 2315256521 9680453634 ji 32 32 7 [] Eo bd=true:=by decide +kernel
lemma Kr:X ib bd 7:=d0 (I (F j6)) (E Is a4) Xm
lemma kB:X ky be 7:=U (I (F (H c0))) Kr
lemma kC:X fy be 7:=U (G (I (H c0))) Kr
lemma kD:X gx be 6:=U (H (I (H c0))) R0
lemma Xn:a6 cq iy gv cl im 0x8a1861 9 [] Ep be=true:=by decide +kernel
lemma kE:a1 cq be 9 []:=b4 (G (I j6)) (E (a2 (F (I (H c0))) J8) (E kB (E kC (E kD a4)))) Xn
lemma kF:X 637536640 aj 4:=U (I (I (H c0))) p5
lemma kG:X jt aj 6:=U (G (G (F c0))) m1
lemma Xo:a6 cq iy gv cl ii 0x8a48a5924 9 [bw] Eq bc=true:=by decide +kernel
lemma kH:a1 cq bc 9 [bw]:=b4 (H (I j6)) (E (a2 (G (F (F b3))) y8) (E (a2 (G (F (F b3))) s0) (E (Y 3965 T8) (E (a2 (G (F (F b3))) F3) (E (a2 (I (H (F b3))) kF) (E (a2 (I (H (F b3))) kG) a4)))))) Xo
lemma kI:a1 cq bi 9 [4032,bw]:=P8 [4032,bw] (a2 (H (I (I b6))) Ko)
lemma kJ:a1 cq bq 9 [4032,bw,ca]:=P8 [4032,bw,ca] (a2 (I (I (H c4))) Kp)
set_option maxHeartbeats 0 in
lemma Xp:a6 cq iy gv cl fv 0x22864924 9 [63,4032,bw,ca] Er ah=true:=by decide +kernel
lemma kK:a1 cq ah 9 [63,4032,bw,ca]:=b4 (F (I j6)) (E y8 (E Ki (E s0 (E J8 (E F3 a4))))) Xp
lemma kL:a1 cq ah 9 [4032,bw,ca]:=b9 63 (G (H (F c4))) kJ (b8 (H (G (F c0))) kK)
lemma kM:a1 cq ah 9 [4032,bw]:=b9 ca (G (F (F c4))) kI (b8 (F (G (F c0))) kL)
lemma kN:a1 cq ah 9 [bw]:=b9 4032 (H (I (H b5))) kH (b8 (I (G (F c0))) kM)
lemma kO:a1 cq ah 9 []:=b9 bw (H (H (H c2))) kE (b8 (F (H (F b5))) kN)
lemma Ks:X cq ah 9:=g0 kO
lemma kP:X cq an 9:=U (G (H (F c0))) Ks
lemma Xq:a6 ck ee dt bv 32 32 10 [63,4032,bw,ca,bx,cc] Es an=true:=by decide +kernel
lemma kQ:a1 ck an 10 [63,4032,bw,ca,bx,cc]:=b4 (I (I j6)) (E kP a4) Xq
lemma Xr:a6 ck ee dt bv 32 32 10 [63,4032,bw,ca,bx,cc,cj] Et ah=true:=by decide +kernel
lemma kR:a1 ck ah 10 [63,4032,bw,ca,bx,cc,cj]:=b4 (G (G j7)) (E Ks a4) Xr
lemma U0:X ru al 8:=U (H (H (F c0))) G0
lemma Xs:a6 ck ee dt bv 32 33 10 [63,4032,bw,ca,bx,bR,cc,cj] Eu al=true:=by decide +kernel
lemma kS:a1 ck al 10 [63,4032,bw,ca,bx,bR,cc,cj]:=b4 (H (G j7)) (E U0 a4) Xs
lemma K1:a5 nm 7:=a7 (U (F (H (F c0))) (Z i7))
lemma z9:a5 jt 5:=a7 (U (I (H (F c0))) (Z n7))
lemma E0:a5 gx 5:=a7 (U (G (F (F c0))) (Z n7))
lemma Kt:a5 kr 5:=a7 (U (H (F (F c0))) (Z f3))
lemma K2:a5 my 5:=a7 (U (F (F (F c0))) (Z f3))
lemma U1:a5 ph 5:=a7 (U (I (F (F c0))) (Z f3))
lemma Ku:a5 sy 3:=a7 (U (G (I (F c0))) (Z n6))
lemma Kv:a5 sx 3:=a7 (U (H (I (F c0))) (Z n6))
lemma Kw:a5 sj 6:=a7 (U (F (I (F c0))) (Z f7))
lemma Kx:a5 fy 6:=a7 (U (I (I (F c0))) (Z f7))
lemma Zs:a6 cq iy gv cl dh ve 8 [] Gu ah=true:=by decide +kernel
lemma qL:a1 cq ah 8 []:=b4 (F (G j7)) (E (Y 3967 z9) (E (Y 3967 E0) (E (Y 3967 Kt) (E (Y 3967 K2) (E (Y 3967 v8) (E (Y 3967 U1) (E (Y 3967 Ku) (E (Y 3967 Kv) (E (Y 3967 y7) (E (Y 3967 Kw) (E (Y 3967 J5) (E (Y 3967 Kx) (E J8 a4))))))))))))) Zs
lemma rX:a5 57358 3:=a7 (U (G (G (I c0))) (Z n6))
lemma rY:a5 lk 3:=a7 (U (H (G (I c0))) (Z rX))
lemma Zt:a6 cq iy gv cl cx ur 8 [bR] Gv V=true:=by decide +kernel
lemma qM:a1 cq V 8 [bR]:=b4 (I (G j7)) (E (Z z9) (E (Z E0) (E (Z Kt) (E (Z K2) (E (Z v8) (E (Z U1) (E (Z Ku) (E (Z Kv) (E (Z y7) (E (Z Kw) (E (Z J5) (E (Z Kx) (E (Z Nu) (E (Z T8) (E (Z rY) a4))))))))))))))) Zt
lemma qN:a1 cq V 8 []:=b9 bR (H (I (H a8))) qL (b8 (F (F (F b3))) qM)
lemma U2:a5 cq 8:=a7 (g0 qN)
lemma E1:a5 lr 7:=a7 (U (F (G (I c0))) (Z i7))
lemma kT:a5 25081937943 7:=a7 (U (I (G (I c0))) (Z i7))
set_option maxHeartbeats 0 in
lemma Xt:a6 ck ee dt bv da 0x228a4924921862 10 [63,4032,bw,ca,bx,bR,cc,cj,bz] Ev V=true:=by decide +kernel
lemma kU:a1 ck V 10 [63,4032,bw,ca,bx,bR,cc,cj,bz]:=b4 (G (H j7)) (E (Z K1) (E (Z U2) (E (Z D2) (E (Z U1) (E (Z z9) (E (Z K2) (E (Z q8) (E (Z E1) (E (Z kT) a4))))))))) Xt
lemma kV:a1 ck V 10 [63,4032,bw,ca,bx,bR,cc,cj]:=b9 bz (I (F (I a8))) kS (b8 (G (H (I c0))) kU)
lemma kW:a1 ck V 10 [63,4032,bw,ca,bx,cc,cj]:=b9 bR (H (I (H a8))) kR (b8 (H (H (I c0))) kV)
lemma kX:a1 ck V 10 [63,4032,bw,ca,bx,cc]:=b9 cj (F (H (I c0))) kQ (b8 (I (H (I c0))) kW)
lemma kY:a1 ck V 10 [63,4032,bw,ca,cc]:=b9 bx (F (F (F a8))) kA (b8 (G (F (I c0))) kX)
lemma kZ:a1 ck V 10 [63,4032,bw,ca]:=b9 cc (H (I (I a8))) jZ (b8 (H (F (I c0))) kY)
lemma lA:a1 ck V 10 [4032,bw,ca]:=b9 63 (F (I (G b5))) jY (b8 (H (G (F c0))) kZ)
lemma lB:a1 ck V 10 [4032,bw]:=b9 ca (F (F (I c0))) jX (b8 (F (G (F c0))) lA)
lemma lC:a1 ck V 10 [bw]:=b9 4032 (G (I (F a8))) jS (b8 (I (G (F c0))) lB)
lemma lD:a1 ck V 10 []:=b9 bw (G (G (G b5))) jR (b8 (F (H (F b5))) lC)
lemma E2:a5 ck 10:=a7 (g0 lD)
lemma U3:a5 50478189551 10:=a7 (U (I (F (I c0))) (Z E2))
lemma K3:a5 th 7:=a7 (U (G (I (I c0))) (Z E1))
lemma U4:a5 255590415 7:=a7 (U (H (I (I c0))) (Z o6))
lemma K4:a5 td 7:=a7 (U (F (I (I c0))) (Z i7))
lemma U5:a5 14176747533 5:=a7 (U (I (I (I c0))) (Z t5))
lemma E3:a5 pw 5:=a7 (U (G (G (G c1))) (Z t5))
lemma A0:a5 qn 8:=a7 (U (H (G (G c1))) (Z C6))
lemma U6:X pt ai 9:=U (F (G (G c1))) T9
lemma U7:a5 14180155392 5:=a7 (U (I (G (G c1))) (Z t5))
lemma Ky:X rc ai 4:=U (G (H (G c1))) s0
lemma Kz:X og ai 4:=U (H (H (G c1))) s1
lemma La:X 5370019845 ai 4:=U (F (H (G c1))) s1
lemma Lb:X pu ai 7:=U (I (H (G c1))) D4
lemma Lc:a5 te 7:=a7 (U (G (F (G c1))) (Z i7))
lemma K5:a5 oz 5:=a7 (U (H (F (G c1))) (Z k0))
lemma E4:a5 ou 5:=a7 (U (F (F (G c1))) (Z k0))
lemma K6:a5 oy 7:=a7 (U (I (F (G c1))) (Z o6))
lemma Xu:a6 de 6611533833 tr cw um ul 9 [] Ew V=true:=by decide +kernel
lemma U8:a5 de 9:=h9 (H (H j7)) (E v6 (E I6 (E P9 (E Lc (E K4 (E i7 (E U7 (E K5 (E U5 (E z7 (E E4 (E Kg (E K3 (E U4 (E K6 (E Kf a4)))))))))))))))) Xu
lemma U9:a5 ib 6:=a7 (U (G (I (G c1))) (Z f7))
lemma V0:a5 se 6:=a7 (U (H (I (G c1))) (Z f7))
lemma Ld:a5 ti 6:=a7 (U (F (I (G c1))) (Z v7))
lemma Zu:a6 fo ub ix ov ii 0x821861860 8 [] Gw aj=true:=by decide +kernel
lemma qO:a1 fo aj 8 []:=b4 (F (H j7)) (E (Y 4093 i7) (E (Y 4093 y4) (E (Y 4093 U9) (E (Y 4093 V0) (E (Y 4093 Ld) (E L6 a4)))))) Zu
lemma Zv:a6 fo ub ix ov fv uo 8 [4032] Gx V=true:=by decide +kernel
lemma qP:a1 fo V 8 [4032]:=b4 (I (H j7)) (E (Z i7) (E (Z y4) (E (Z U9) (E (Z V0) (E (Z Ld) a4))))) Zv
lemma qQ:a1 fo V 8 []:=b9 4032 (G (I (F a8))) qO (b8 (H (I (F a8))) qP)
lemma E5:a5 fo 8:=a7 (g0 qQ)
lemma lE:a5 15267267470 6:=a7 (U (I (I (G c1))) (Z f7))
lemma lF:a5 7518028231 6:=a7 (U (G (G (H c1))) (Z f7))
lemma lG:a5 13962052429 6:=a7 (U (H (G (H c1))) (Z f7))
lemma lH:a5 221512525 6:=a7 (U (F (G (H c1))) (Z f7))
lemma lI:a5 7635468736 6:=a7 (U (I (G (H c1))) (Z f7))
lemma lJ:a5 15270937472 6:=a7 (U (G (H (H c1))) (Z f7))
lemma lK:a5 15270937486 8:=a7 (U (H (H (H c1))) (Z E5))
lemma lL:a5 14180156237 8:=a7 (U (F (H (H c1))) (Z E5))
lemma lM:a5 7635468743 8:=a7 (U (I (H (H c1))) (Z E5))
lemma lR:a5 16357786575 8:=a7 (U (G (F (H c1))) (Z K7))
lemma lS:a5 16110060495 8:=a7 (U (H (F (H c1))) (Z K7))
lemma lT:a5 255591375 8:=a7 (U (F (F (H c1))) (Z K7))
lemma Xw:a6 16361718735 6611534793 tr bv dq tq 10 [] Ey V=true:=by decide +kernel
lemma Lf:a5 16361718735 10:=h9 (G (F j7)) (E U8 (E U9 (E E5 (E V0 (E lE (E lF (E lG (E lH (E lI (E lJ (E lK (E lL (E lM (E lR (E lS (E lT (E Le a4))))))))))))))))) Xw
lemma Lg:X mo ai 4:=U (I (F (H c1))) s1
lemma Lh:X oh ai 4:=U (G (I (H c1))) g1
lemma Li:X oo ai 4:=U (H (I (H c1))) m4
lemma Lj:X df ai 4:=U (F (I (H c1))) g1
lemma Lk:X jv ai 6:=U (I (I (H c1))) m1
lemma Ll:a5 mq 3:=a7 (U (G (G (F c1))) (Z n6))
lemma Lm:a5 tj 3:=a7 (U (H (G (F c1))) (Z n6))
lemma sC:X mq ar 4:=U (F (G (F c1))) t6
lemma Zc:a6 ds o8 ns cb cx ut 9 [] Ge bp=true:=by decide +kernel
lemma pG:a1 ds bp 9 []:=b4 (H (F j7)) (E (Y 3999 I6) (E (Y 3999 C7) (E (Y 3999 f3) (E (Y 3999 W6) (E (a2 (I (G (F c1))) A8) (E (a2 (I (G (F c1))) w5) (E (a2 (I (G (F c1))) Lg) (E (a2 (I (G (F c1))) Lh) (E (a2 (I (G (F c1))) Li) (E (a2 (I (G (F c1))) Lj) (E (a2 (I (G (F c1))) Lk) (E (Y 3999 Ll) (E (Y 3999 Lm) (E (a2 (I (I (I b6))) It) (E (a2 (I (I (I b6))) sC) a4))))))))))))))) Zc
set_option maxHeartbeats 0 in
lemma Zd:a6 ds o8 ns cb dh uZ 9 [ca] Gf ai=true:=by decide +kernel
lemma pH:a1 ds ai 9 [ca]:=b4 (F (F j7)) (E (Y 4031 I6) (E (Y 4031 C7) (E (Y 4031 f3) (E (Y 4031 W6) (E A8 (E w5 (E Lg (E Lh (E Li (E Lj (E Lk (E (Y 4031 Ll) (E (Y 4031 Lm) a4))))))))))))) Zd
lemma pI:a1 ds ai 9 []:=b9 ca (G (H (F c1))) pG (b8 (H (F (F c4))) pH)
lemma lU:X ds ai 9:=g0 pI
lemma Ln:X jb ai 9:=U (H (H (F c1))) lU
lemma Yy:a6 fb tu sv fl ey ex 12 [] Ga bo=true:=by decide +kernel
lemma pA:a1 fb bo 12 []:=b4 (I (F j7)) (E (a2 (F (H (F c1))) B1) (E (a2 (F (H (F c1))) T1) (E (Y 4015 T4) (E (Y 4015 U3) (E (a2 (F (H (F c1))) w5) (E (Y 4015 K3) (E (Y 4015 U4) (E (Y 4015 K4) (E (Y 4015 U5) (E (Y 4015 E3) (E (Y 4015 C7) (E (Y 4015 v5) (E (a2 (F (H (F c1))) K0) (E (Y 4015 A0) (E (a2 (F (H (F c1))) U6) (E (a2 (F (H (F c1))) B0) (E (Y 4015 U7) (E (a2 (F (H (F c1))) A9) (E (Y 4015 T3) (E (Y 4015 z8) (E (a2 (F (H (F c1))) G1) (E (a2 (F (H (F c1))) G2) (E (a2 (F (H (F c1))) Ky) (E (a2 (F (H (F c1))) Kz) (E (a2 (F (H (F c1))) La) (E (a2 (F (H (F c1))) Lb) (E (Y 4015 Lf) (E (a2 (F (H (F c1))) Ln) (E (a2 (F (F (H c6))) z5) a4))))))))))))))))))))))))))))) Yy
lemma rV:X de ai 10:=U (I (H (F c1))) p4
lemma Yz:a6 fb tu sv fl ey ex 12 [bw] Gb ai=true:=by decide +kernel
lemma pB:a1 fb ai 12 [bw]:=b4 (G (I j7)) (E B1 (E T1 (E (Y 4031 T4) (E (Y 4031 U3) (E w5 (E (Y 4031 K3) (E (Y 4031 U4) (E (Y 4031 K4) (E (Y 4031 U5) (E (Y 4031 E3) (E (Y 4031 C7) (E (Y 4031 v5) (E K0 (E (Y 4031 A0) (E U6 (E B0 (E (Y 4031 U7) (E A9 (E (Y 4031 T3) (E (Y 4031 z8) (E G1 (E G2 (E Ky (E Kz (E La (E Lb (E (Y 4031 Lf) (E Ln (E rV a4))))))))))))))))))))))))))))) Yz
lemma pC:a1 fb ai 12 []:=b9 bw (G (F (F c1))) pA (b8 (F (H (F b5))) pB)
lemma V2:X fb ai 12:=g0 pC
lemma Lo:X fb aw 12:=U (H (F (F c1))) V2
lemma lV:a1 a9 (B 3582) 14 (B 3582):=d8 d6 d9 (F (F (F c1))) (a2 (I (F (F c1))) Lo)
lemma V3:X 77843 ah 4:=U (G (I (F c1))) t6
lemma Lp:X 5058560 ah 4:=U (H (I (F c1))) t6
lemma V4:X qa ah 6:=U (F (I (F c1))) o7
lemma Lq:X mg ah 6:=U (I (I (F c1))) t8
lemma K8:X ds ah 9:=U (G (G (I c1))) Jv
lemma Lr:X jb ah 9:=U (H (G (I c1))) K8
lemma Ls:X uJ ah 9:=U (F (G (I c1))) K8
lemma lW:X lj ah 6:=U (I (G (I c1))) o7
lemma Xx:a6 gr uc mx cw ii 0x8a28a28a2 9 [] Ez ah=true:=by decide +kernel
lemma Lt:X gr ah 9:=d0 (H (I j7)) (E w4 (E o7 (E Nn (E t8 (E t7 (E lW a4)))))) Xx
lemma Lu:X ss ah 9:=U (G (H (I c1))) Lt
lemma lX:X 443129882 ah 7:=U (H (H (I c1))) X5
lemma Lw:X su ah 7:=U (F (H (I c1))) y9
lemma lY:X 54539264000 ah 7:=U (I (H (I c1))) Lw
lemma Xy:a6 pc 3133284408 mx bv fv 0x228a28a0 10 [] Fa ah=true:=by decide +kernel
lemma Lx:X pc ah 10:=d0 (F (I j7)) (E Lt (E Lv (E lX (E Lw (E lY a4))))) Xy
lemma lZ:X ep ah 6:=U (G (F (I c1))) m1
lemma Xz:a6 fa o5 nc cb ii 0x8a48628a2 9 [] Fb ah=true:=by decide +kernel
lemma V5:X fa ah 9:=d0 (I (I j7)) (E V4 (E Q2 (E m1 (E Kj (E V3 (E lZ a4)))))) Xz
lemma Ly:X sk ah 9:=U (H (F (I c1))) V5
lemma Zw:a6 gl tv si fk dh va 12 [] Gy aN=true:=by decide +kernel
lemma qR:a1 gl aN 12 []:=b4 (G (G i5)) (E (a2 (H (F (G b6))) V3) (E (a2 (H (F (G b6))) t7) (E (a2 (H (F (G b6))) Lp) (E (a2 (H (F (G b6))) V4) (E (a2 (H (F (G b6))) Lq) (E (a2 (H (F (G b6))) Lr) (E (a2 (H (F (G b6))) Ls) (E (a2 (H (F (G b6))) K8) (E (a2 (H (F (G b6))) Lu) (E (a2 (H (F (G b6))) Lx) (E (a2 (H (F (G b6))) V5) (E (a2 (H (F (G b6))) Ly) (E Ir a4))))))))))))) Zw
lemma Zx:a6 gl tv si fk cz 0x8a28628a28a5967967 12 [cv] Gz ah=true:=by decide +kernel
lemma qS:a1 gl ah 12 [cv]:=b4 (H (G i5)) (E V3 (E t7 (E Lp (E V4 (E Lq (E Lr (E Ls (E K8 (E Lu (E Lx (E V5 (E Ly a4)))))))))))) Zx
lemma qT:a1 gl ah 12 []:=b9 cv (I (G (H c2))) qR (b8 (F (F (I c1))) qS)
lemma V6:X gl ah 12:=g0 qT
lemma Lz:X sg ap 12:=U (I (F (I c1))) V6
lemma mA:a1 a9 (B 3838) 14 (B 3838):=d8 d6 d9 (G (I (I c1))) (a2 (H (I (I c1))) Lz)
lemma mB:a1 a9 bq 14 bq:=d8 d6 d9 (F (I (I c1))) (a2 (I (I (I c1))) V6)
lemma mC:a1 a9 (B 4030) 14 (B 4030):=d8 d6 d9 (G (G (G c9))) (a2 (H (G (G c9))) V2)
lemma mD:X cy ay 10:=U (F (G (G c9))) p4
lemma mE:a1 a9 ay 14 ay:=d8 d6 d9 (I (G (G c9))) mD
lemma mF:a1 a9 al 14 al:=d8 d6 d9 (G (H (G c9))) S9
lemma Ya:a6 ct eh ez ce 32 32 12 [] Fc an=true:=by decide +kernel
lemma mG:X ct an 12:=d0 (F (G i5)) (E Jo a4) Ya
lemma mH:a1 a9 an 14 an:=d8 d6 d9 (H (H (G c9))) mG
lemma mI:a1 a9 aw 14 aw:=d8 d6 d9 (F (H (G c9))) Lo
lemma mJ:a1 a9 ap 14 ap:=d8 d6 d9 (I (H (G c9))) Lz
lemma mK:a1 a9 ah 14 ah:=d8 d6 d9 (G (F (G c9))) V6
lemma mL:a1 a9 ai 14 ai:=d8 d6 d9 (H (F (G c9))) V2
lemma mM:a5 qs 7:=a7 (U (F (F (G c9))) (Z o6))
lemma mN:a5 50163878830 8:=a7 (U (I (F (G c9))) (Z U2))
lemma K9:a5 nn 8:=a7 (U (G (I (G c9))) (Z U2))
lemma mO:a5 4792338 3:=a7 (U (H (I (G c9))) (Z n6))
lemma mP:a5 19332145152 3:=a7 (U (F (I (G c9))) (Z n6))
lemma Ma:a5 lj 5:=a7 (U (I (I (G c9))) (Z f3))
lemma mQ:a5 en 5:=a7 (U (G (G (H c9))) (Z f3))
lemma mR:a5 em 5:=a7 (U (H (G (H c9))) (Z k0))
lemma Yb:a6 pf 12713984 60131737600 qw 0 0 3 [] Fd V=true:=by decide +kernel
lemma Md:a5 pf 3:=h9 (I (G i5)) a4 Yb
lemma Yc:a6 pd 2160205824 60132261888 dk 2080 2208 6 [] Fe V=true:=by decide +kernel
lemma Me:a5 pd 6:=h9 (G (H i5)) (E Ma (E Md a4)) Yc
set_option maxHeartbeats 0 in
lemma Yd:a6 gr uc mx cw dh vb 8 [] Ff V=true:=by decide +kernel
lemma Mf:a5 gr 8:=h9 (H (H i5)) (E n6 (E X6 (E k0 (E L3 (E mO (E mP (E Ma (E Mb (E mQ (E mR (E Mc (E Me (E Md a4))))))))))))) Yd
lemma mS:a5 57797726261 8:=a7 (U (F (G (H c9))) (Z Mf))
lemma V7:a5 rn 8:=a7 (U (I (G (H c9))) (Z D2))
lemma mT:a5 cy 9:=a7 (U (G (H (H c9))) (Z U8))
lemma Ye:a6 cn ef dv bv 2080 2080 10 [] Fg ap=true:=by decide +kernel
lemma mU:a1 cn ap 10 []:=b4 (F (H i5)) (E Kq (E T9 a4)) Ye
lemma Yf:a6 cn ef dv bv 2080 2145 10 [cc] Fh al=true:=by decide +kernel
lemma mV:a1 cn al 10 [cc]:=b4 (I (H i5)) (E U0 (E No a4)) Yf
lemma Yg:a6 cn ef dv bv 2080 2080 10 [cc,bz] Fi ai=true:=by decide +kernel
lemma mW:a1 cn ai 10 [cc,bz]:=b4 (G (F i5)) (E U6 (E K0 a4)) Yg
lemma Yh:a6 cn ef dv bv 2080 2145 10 [bx,cc,bz] Fj ah=true:=by decide +kernel
lemma mX:a1 cn ah 10 [bx,cc,bz]:=b4 (H (F i5)) (E Jq (E G3 a4)) Yh
lemma mY:X pu aq 8:=U (H (H (H c9))) w3
lemma Yi:a6 cn ef dv bv 32 33 10 [bx,bR,cc,bz] Fk aq=true:=by decide +kernel
lemma mZ:a1 cn aq 10 [bx,bR,cc,bz]:=b4 (F (F i5)) (E mY a4) Yi
lemma nA:X ru aj 8:=U (F (H (H c9))) w3
lemma Yj:a6 cn ef dv bv 32 33 10 [bL,bx,bR,cc,bz] Fl aj=true:=by decide +kernel
lemma nB:a1 cn aj 10 [bL,bx,bR,cc,bz]:=b4 (I (F i5)) (E nA a4) Yj
lemma nC:X lp ar 8:=U (I (H (H c9))) X0
lemma Yk:a6 cn ef dv bv 32 33 10 [4032,bL,bx,bR,cc,bz] Fm ar=true:=by decide +kernel
lemma nD:a1 cn ar 10 [4032,bL,bx,bR,cc,bz]:=b4 (G (I i5)) (E nC a4) Yk
lemma V8:a5 kz 5:=a7 (U (G (F (H c9))) (Z f3))
lemma V9:a5 ra 5:=a7 (U (H (F (H c9))) (Z f3))
lemma Zh:a6 cn ef dv bv ch rl 10 [4032,bL,ca,bx,bR,cc,bz] Gj ay=true:=by decide +kernel
lemma pP:a1 cn ay 10 [4032,bL,ca,bx,bR,cc,bz]:=b4 (H (I i5)) (E (Y 4094 E4) (E (Y 4094 K6) (E (Y 4094 q8) (E (Y 4094 v5) (E (Y 4094 K9) (E (Y 4094 K5) (E (Y 4094 E0) (E (Y 4094 z9) (E (Y 4094 V8) (E (Y 4094 n5) (E (Y 4094 E3) (E (Y 4094 n7) (E (Y 4094 t5) (E (Y 4094 V9) (E (Y 4094 D9) (E (Y 4094 E1) (E (Y 4094 K1) (E (Y 4094 A0) (E J7 a4))))))))))))))))))) Zh
lemma aD:a6 cn ef dv bv ch rm 10 [63,4032,bL,ca,bx,bR,cc,bz] Hf ao=true:=by decide +kernel
lemma rA:a1 cn ao 10 [63,4032,bL,ca,bx,bR,cc,bz]:=b4 (F (I i5)) (E (Y 4079 E4) (E (Y 4079 K6) (E (Y 4079 q8) (E (Y 4079 v5) (E (Y 4079 K9) (E (Y 4079 K5) (E (Y 4079 E0) (E (Y 4079 z9) (E (Y 4079 V8) (E (Y 4079 n5) (E (Y 4079 E3) (E (Y 4079 n7) (E (Y 4079 t5) (E (Y 4079 V9) (E (Y 4079 D9) (E (Y 4079 E1) (E (Y 4079 K1) (E (Y 4079 A0) (E Kh a4))))))))))))))))))) aD
set_option maxHeartbeats 0 in
lemma aE:a6 cn ef dv bv eu tm 10 [63,4032,bL,bw,ca,bx,bR,cc,bz] Hg V=true:=by decide +kernel
lemma rB:a1 cn V 10 [63,4032,bL,bw,ca,bx,bR,cc,bz]:=b4 (I (I i5)) (E (Z E4) (E (Z K6) (E (Z q8) (E (Z v5) (E (Z K9) (E (Z K5) (E (Z E0) (E (Z z9) (E (Z V8) (E (Z n5) (E (Z E3) (E (Z n7) (E (Z t5) (E (Z V9) (E (Z D9) (E (Z E1) (E (Z K1) (E (Z A0) a4)))))))))))))))))) aE
lemma pQ:a1 cn V 10 [63,4032,bL,ca,bx,bR,cc,bz]:=b9 bw (G (G (G b5))) rA (b8 (F (F (H c9))) rB)
lemma nE:a1 cn V 10 [4032,bL,ca,bx,bR,cc,bz]:=b9 63 (F (I (G b5))) pP (b8 (I (F (H c9))) pQ)
lemma nF:a1 cn V 10 [4032,bL,bx,bR,cc,bz]:=b9 ca (F (F (I c0))) nD (b8 (G (I (H c9))) nE)
lemma nG:a1 cn V 10 [bL,bx,bR,cc,bz]:=b9 4032 (G (I (F a8))) nB (b8 (H (I (H c9))) nF)
lemma nH:a1 cn V 10 [bx,bR,cc,bz]:=b9 bL (F (G (G b5))) mZ (b8 (F (I (H c9))) nG)
lemma nI:a1 cn V 10 [bx,cc,bz]:=b9 bR (H (I (H a8))) mX (b8 (I (I (H c9))) nH)
lemma nJ:a1 cn V 10 [cc,bz]:=b9 bx (F (F (F a8))) mW (b8 (G (G (F c9))) nI)
lemma nK:a1 cn V 10 [cc]:=b9 bz (I (F (I a8))) mV (b8 (H (G (F c9))) nJ)
lemma nL:a1 cn V 10 []:=b9 cc (H (I (I a8))) mU (b8 (F (G (F c9))) nK)
lemma Mg:a5 cn 10:=a7 (g0 nL)
lemma nM:a5 50175937454 10:=a7 (U (I (G (F c9))) (Z Mg))
lemma nN:a5 50176122926 10:=a7 (U (G (H (F c9))) (Z E2))
lemma nO:a5 51254397935 10:=a7 (U (H (H (F c9))) (Z E2))
lemma nP:a5 42540625959 10:=a7 (U (F (H (F c9))) (Z E2))
lemma Mh:X uw aq 9:=U (I (H (F c9))) Kk
lemma Yl:a6 ct eh ez ce 32 33 11 [] Fn aq=true:=by decide +kernel
lemma nQ:a1 ct aq 11 []:=b4 (G (G i6)) (E Mh a4) Yl
lemma nR:X qo ao 9:=U (G (F (F c9))) T5
lemma Ym:a6 dp ip jz cf 32 32 10 [] Fo an=true:=by decide +kernel
lemma Mi:X dp an 10:=d0 (H (G i6)) (E J4 a4) Ym
lemma nS:X db ao 10:=U (H (F (F c9))) Mi
lemma Yn:a6 ct eh ez ce 2080 2081 11 [bL] Fp ao=true:=by decide +kernel
lemma nT:a1 ct ao 11 [bL]:=b4 (F (G i6)) (E nR (E nS a4)) Yn
lemma nU:X md ak 9:=U (F (F (F c9))) v9
lemma Yo:a6 ct eh ez ce 2080 2146 11 [bL,bw] Fq ak=true:=by decide +kernel
lemma nV:a1 ct ak 11 [bL,bw]:=b4 (I (G i6)) (E Jh (E nU a4)) Yo
lemma Yp:a6 ct eh ez ce 32 33 11 [cv,bL,bw] Fr aj=true:=by decide +kernel
lemma nW:a1 ct aj 11 [cv,bL,bw]:=b4 (G (H i6)) (E Kl a4) Yp
lemma nX:X ei ay 9:=U (I (F (F c9))) v9
lemma nY:X qo ay 9:=U (G (I (F c9))) T7
lemma Yq:a6 ct eh ez ce 2080 2145 11 [4032,cv,bL,bw] Fs ay=true:=by decide +kernel
lemma nZ:a1 ct ay 11 [4032,cv,bL,bw]:=b4 (H (H i6)) (E nX (E nY a4)) Yq
lemma Yr:a6 ct eh ez ce 32 34 11 [63,4032,cv,bL,bw] Ft al=true:=by decide +kernel
lemma oA:a1 ct al 11 [63,4032,cv,bL,bw]:=b4 (F (H i6)) (E U0 a4) Yr
lemma Ys:a6 ct eh ez ce 32 33 11 [63,4032,cv,bL,bw,bz] Fu ai=true:=by decide +kernel
lemma oB:a1 ct ai 11 [63,4032,cv,bL,bw,bz]:=b4 (I (H i6)) (E D8 a4) Ys
lemma Yt:a6 ct eh ez ce 32 32 11 [63,4032,cv,bL,bw,bx,bz] Fv an=true:=by decide +kernel
lemma oC:a1 ct an 11 [63,4032,cv,bL,bw,bx,bz]:=b4 (G (F i6)) (E Mi a4) Yt
lemma Yu:a6 ct eh ez ce 32 33 11 [63,4032,cv,bL,bw,bx,cj,bz] Fw ah=true:=by decide +kernel
lemma oD:a1 ct ah 11 [63,4032,cv,bL,bw,bx,cj,bz]:=b4 (H (F i6)) (E Jg a4) Yu
lemma oE:a5 oa 5:=a7 (U (H (I (F c9))) (Z f3))
lemma A3:a5 ql 5:=a7 (U (F (I (F c9))) (Z n4))
lemma oF:a5 352407573 5:=a7 (U (I (I (F c9))) (Z k0))
lemma A4:a5 mj 5:=a7 (U (G (G (I c9))) (Z n7))
lemma oG:a5 385970199 7:=a7 (U (H (G (I c9))) (Z o6))
lemma oH:a5 889412981 8:=a7 (U (F (G (I c9))) (Z C6))
lemma oI:a5 654473703 8:=a7 (U (I (G (I c9))) (Z C6))
lemma oJ:a5 922972215 8:=a7 (U (G (H (I c9))) (Z E5))
lemma E6:a5 ol 5:=a7 (U (H (H (I c9))) (Z f3))
lemma E7:a5 kc 5:=a7 (U (F (H (I c9))) (Z n4))
lemma E8:a5 oj 6:=a7 (U (I (H (I c9))) (Z f7))
lemma E9:a5 nz 6:=a7 (U (G (F (I c9))) (Z f7))
lemma F0:a5 oc 6:=a7 (U (H (F (I c9))) (Z f7))
lemma F1:a5 ot 6:=a7 (U (F (F (I c9))) (Z f7))
lemma F2:a5 od 6:=a7 (U (I (F (I c9))) (Z f7))
lemma Zk:a6 dp ip jz cf cx jx 9 [] Gm an=true:=by decide +kernel
lemma pX:a1 dp an 9 []:=b4 (F (F i6)) (E (Y 3071 n4) (E (Y 3071 y6) (E (Y 3071 A4) (E (Y 3071 n5) (E (Y 3071 A3) (E (Y 3071 v4) (E (Y 3071 E6) (E (Y 3071 E7) (E (Y 3071 E8) (E (Y 3071 A5) (E (Y 3071 E9) (E (Y 3071 F0) (E (Y 3071 F1) (E (Y 3071 F2) (E J4 a4))))))))))))))) Zk
lemma aI:a6 dp ip jz cf cx jx 9 [cj] Hj aq=true:=by decide +kernel
lemma rE:a1 dp aq 9 [cj]:=b4 (I (F i6)) (E (Y 4087 n4) (E (Y 4087 y6) (E (Y 4087 A4) (E (Y 4087 n5) (E (Y 4087 A3) (E (Y 4087 v4) (E (Y 4087 E6) (E (Y 4087 E7) (E (Y 4087 E8) (E (Y 4087 A5) (E (Y 4087 E9) (E (Y 4087 F0) (E (Y 4087 F1) (E (Y 4087 F2) (E Mh a4))))))))))))))) aI
lemma aM:a6 dp ip jz cf eu tk 9 [bL,cj] Hn ak=true:=by decide +kernel
lemma rK:a1 dp ak 9 [bL,cj]:=b4 (G (I i6)) (E (Y 4091 n4) (E (Y 4091 y6) (E (Y 4091 A4) (E (Y 4091 n5) (E (Y 4091 A3) (E (Y 4091 v4) (E (Y 4091 E6) (E (Y 4091 E7) (E (Y 4091 E8) (E (Y 4091 A5) (E (Y 4091 E9) (E (Y 4091 F0) (E (Y 4091 F1) (E (Y 4091 F2) (E R2 (E R3 (E Iy (E Ji a4)))))))))))))))))) aM
lemma aQ:a6 dp ip jz cf cx uu 9 [cv,bL,cj] Hq al=true:=by decide +kernel
lemma rO:a1 dp al 9 [cv,bL,cj]:=b4 (H (I i6)) (E (Y 2047 n4) (E (Y 2047 y6) (E (Y 2047 A4) (E (Y 2047 n5) (E (Y 2047 A3) (E (Y 2047 v4) (E (Y 2047 E6) (E (Y 2047 E7) (E (Y 2047 E8) (E (Y 2047 A5) (E (Y 2047 E9) (E (Y 2047 F0) (E (Y 2047 F1) (E (Y 2047 F2) (E Id a4))))))))))))))) aQ
lemma aR:a6 dp ip jz cf fu uU 9 [cv,bL,cj,bz] Hr V=true:=by decide +kernel
lemma rP:a1 dp V 9 [cv,bL,cj,bz]:=b4 (F (I i6)) (E (Z n4) (E (Z y6) (E (Z A4) (E (Z n5) (E (Z A3) (E (Z v4) (E (Z E6) (E (Z E7) (E (Z E8) (E (Z A5) (E (Z E9) (E (Z F0) (E (Z F1) (E (Z F2) a4)))))))))))))) aR
lemma rL:a1 dp V 9 [cv,bL,cj]:=b9 bz (I (F (I a8))) rO (b8 (G (I (I c9))) rP)
lemma rF:a1 dp V 9 [bL,cj]:=b9 cv (H (I (I c9))) rK (b8 (F (I (I c9))) rL)
lemma pY:a1 dp V 9 [cj]:=b9 bL (F (G (G b5))) rE (b8 (I (I (I c9))) rF)
lemma pZ:a1 dp V 9 []:=b9 cj (F (H (I c0))) pX (b8 (m2 (G o3)) pY)
lemma Mj:a5 dp 9:=a7 (g0 pZ)
lemma oK:a5 db 9:=a7 (U (m3 (G o3)) (Z Mj))
set_option maxHeartbeats 0 in
lemma Yv:a6 ct eh ez ce eu tn 11 [63,4032,cv,bL,bw,bx,bR,cj,bz] Fx V=true:=by decide +kernel
lemma oL:a1 ct V 11 [63,4032,cv,bL,bw,bx,bR,cj,bz]:=b4 (I (I i6)) (E (Z J5) (E (Z y2) (E (Z oE) (E (Z A0) (E (Z n7) (E (Z Q6) (E (Z E4) (E (Z A3) (E (Z oF) (E (Z A4) (E (Z n4) (E (Z o6) (E (Z oG) (E (Z oH) (E (Z oI) (E (Z oJ) (E (Z Mj) (E (Z oK) a4)))))))))))))))))) Yv
lemma oM:a1 ct V 11 [63,4032,cv,bL,bw,bx,cj,bz]:=b9 bR (H (I (H a8))) oD (b8 (m2 (H o3)) oL)
lemma oN:a1 ct V 11 [63,4032,cv,bL,bw,bx,bz]:=b9 cj (F (H (I c0))) oC (b8 (m2 (m3 (H o3))) oM)
lemma oO:a1 ct V 11 [63,4032,cv,bL,bw,bz]:=b9 bx (F (F (F a8))) oB (b8 (m3 (m3 (H o3))) oN)
lemma oP:a1 ct V 11 [63,4032,cv,bL,bw]:=b9 bz (I (F (I a8))) oA (b8 (m2 (F o3)) oO)
lemma oQ:a1 ct V 11 [4032,cv,bL,bw]:=b9 63 (F (I (G b5))) nZ (b8 (I (F (I c2))) oP)
lemma oR:a1 ct V 11 [cv,bL,bw]:=b9 4032 (G (I (F a8))) nW (b8 (H (I (I c2))) oQ)
lemma oS:a1 ct V 11 [bL,bw]:=b9 cv (H (I (I c9))) nV (b8 (I (I (I c2))) oR)
lemma oT:a1 ct V 11 [bL]:=b9 bw (G (G (G b5))) nT (b8 (H (G (G b5))) oS)
lemma oU:a1 ct V 11 []:=b9 bL (F (G (G b5))) nQ (b8 (I (I (G a8))) oT)
lemma Mk:a5 ct 11:=a7 (g0 oU)
lemma oV:a5 1056698302 11:=a7 (U (m2 (m3 (F o3))) (Z Mk))
lemma rQ:a5 48330181485 8:=a7 (U (m3 (m3 (F o3))) (Z V7))
lemma rR:a5 60144455168 6:=a7 (U (m2 (I o3)) (Z Me))
lemma rS:a5 64440241980 8:=a7 (U (m2 (m3 (I o3))) (Z V7))
lemma rT:a5 50176122880 8:=a7 (U (m3 (m3 (I o3))) (Z rS))
abbrev Bj:=g3 a9 ik Fy (B 4095)
abbrev Uf:=u9 a9 ik iz cd dl
abbrev P6:List e7:=[⟨0,Nat.sub mh (d3 Bj),Bj⟩]
abbrev l9:=P6.flatMap (fun s=>l4 a9 cd dl 13 (true,s))
abbrev l7:=I3 a9 ik iz cd dl 13
set_option maxHeartbeats 0 in
lemma Te:(l9.take 1).all (l7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tf:((l9.drop 1).take 4).all (l7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tg:((l9.drop 5).take 2).all (l7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Th:((l9.drop 7).take 1).all (l7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ti:((l9.drop 8).take 4).all (l7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tj:((l9.drop 12).take 2).all (l7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tk:((l9.drop 14).take 4).all (l7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tl:((l9.drop 18).take 1).all (l7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tm:((l9.drop 19).take 3).all (l7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tn:((l9.drop 22).take 3).all (l7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sl:((l9.drop 25).take 2).all (l7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sm:(l9.drop 27).all (l7)=true:=by decide +kernel
lemma Tw:l9.all (l7)=true:=M0 Te (i1 Tf (i1 Tg (i1 Th (i1 Ti (i1 Tj (i1 Tk (i1 Tl (i1 Tm (i1 Tn (i1 Sl Sm))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yw:P6.all (Uf 14)=true:=G5 a9 ik iz cd dl 11 P6 (by decide +kernel) Tw
lemma oW:a1 a9 (B 4095) 14 (B 4095):=M5 Uh (E (Y 4095 mM) (E (Y 4095 V1) (E (Y 4095 K4) (E (Y 4095 Lc) (E (Y 4095 P9) (E (Y 4095 mN) (E (Y 4095 K9) (E (Y 4095 v5) (E (Y 4095 Hv) (E (Y 4095 mS) (E (Y 4095 Mf) (E (Y 4095 z8) (E (Y 4095 V7) (E (Y 4095 mT) (E (Y 4095 U8) (E (Y 4095 Mg) (E (Y 4095 nM) (E (Y 4095 nN) (E (Y 4095 nO) (E (Y 4095 U3) (E (Y 4095 nP) (E (Y 4095 Ke) (E (Y 4095 T4) (E (Y 4095 Hx) (E (Y 4095 oV) (E (Y 4095 Mk) (E (Y 4095 rQ) (E (Y 4095 E2) (E (Y 4095 T2) (E (Y 4095 K3) (E (Y 4095 rR) (E (Y 4095 rT) (E (Y 4095 K2) a4))))))))))))))))))))))))))))))))) Yw
abbrev Ru:List ℕ:=[2015,3039,3551,3807,3935,3999,4063,2031,3055,3567,3823,3951,4015,4079,2039,3063,3575,3831,3959,4023,4087,2043,3067,3579,3835,3963,4027,4091,2045,3069,3581,3837,3965,4029,4093,2046,3070,3582,3838,3966,4030,4094,2047,3071,3583,3839,3967,4031,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ry:a3 a9 e4 iz cd 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qw:(l3 cd 0 0 14 [] a9 (g3 a9 e4 [] V)).all (fun s=>Ru.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qz:a5 a9 14:=Qy Ry d6 Qw (E bN (E bY (E dM (E dN (E dO (E dP (E dQ (E dX (E eD (E eE (E eF (E eG (E eH (E eI (E eS (E eT (E eU (E eV (E eW (E eX (E eY (E eZ (E hE (E hG (E hH (E hI (E hJ (E hO (E hQ (E hU (E hV (E hW (E hX (E hY (E iB (E iC (E iD (E lV (E mA (E mB (E mC (E mE (E mF (E mH (E mI (E mJ (E mK (E mL (E oW a4)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,O7 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(7429580793:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,f2 a9 (W0 a9) (e2 q6 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Sa i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:e2 q6 i=0
      . exact Or.inl hx0
      . by_cases hx1:e2 q6 i=a9
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Rd Bc (Nat.le_of_not_lt h))
 have hfin:e2 (C4 C.gates q6) C.output=e4:=by
  rw [← Rz,e2,Rj,List.map_map]
  congr 1;unfold q6;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=H4 (nu2:=1) (Rk C.gates hF B6.1 B6.2.1 12 q6 (W0 a9) Bc Sr hinv C.output hfin) hs (by rw [Ot];exact hN)
 rw [← B6.2.2] at hb
 exact Qz hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Tt (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (7429580793:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124837__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def O8:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[4,7]⟩,⟨.or,[3,8]⟩,⟨.or,[1,12]⟩,⟨.or,[13,14]⟩,⟨.or,[9,12]⟩,⟨.or,[6,13]⟩,⟨.and,[16,17]⟩,⟨.or,[1,2]⟩,⟨.and,[11,19]⟩,⟨.or,[0,20]⟩,⟨.or,[18,21]⟩,⟨.and,[15,22]⟩,⟨.or,[15,22]⟩,⟨.not,[23]⟩,⟨.and,[24,25]⟩],26⟩
theorem Ts:PEqualNP.MetaComplexity.FanInTwo O8:=by
 intro g hg
 simp only [O8,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124837__k15_aux
open PEqualNP.Outside.V_meta_124837__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124837__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7429580793 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7429580793 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨O8, Ts, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Tt C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
