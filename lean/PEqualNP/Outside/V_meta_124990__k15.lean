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
namespace PEqualNP.Outside.V_meta_124990__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def g1:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>g1 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,g1 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,g1 k (nu - 1) (insert z av))
def i0:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>i0 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,i0 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,i0 u (un - 1) (insert z av0) av)
def Ei (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def l6 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Ei bop uop isU A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def f3:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (l6 bop uop false s z s'/\f3 nu zs s') \/
   (0 < nu/\l6 bop uop true s z s'/\f3 (nu - 1) zs s')
variable {bop uop goal}
theorem w8 {k nu1 nu2:ℕ} {av:Finset α} (h:g1 bop uop goal k nu1 av) (hle:nu1 ≤ nu2) :
  g1 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hle)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail hle⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem E8 {k n nu1 nu2:ℕ} {av:Finset α} (h:g1 bop uop goal k nu1 av)
  (hle:k ≤ n) (hnu:nu1 ≤ nu2):g1 bop uop goal n nu2 av:=by
 have h1:g1 bop uop goal k nu2 av:=w8 h hnu
 induction hle with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem z7 {k nu:ℕ} {av1 av2:Finset α} (h:g1 bop uop goal k nu av1) (hsub:av1 ⊆ av2) :
  g1 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem R7 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:i0 bop uop u un av0 av1) (hsub:av2 ⊆ av1):i0 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,ha,z,hz,ih tail⟩)
theorem Dh {u un m mn:ℕ} {av0 av:Finset α}
  (hr:i0 bop uop u un av0 av) (hb:g1 bop uop goal m mn av) :
  g1 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using w8 (z7 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
  . have hsub:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,hsub ▸ ih tail⟩)
theorem Cu {u un:ℕ} {av0 av:Finset α} (h:i0 bop uop u un av0 av) :
 i0 bop uop (u+1) un av0 av:=Or.inl h
theorem Cw {u un:ℕ} {av0 av:Finset α} (h:i0 bop uop u un av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  i0 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,x,hx,w,hw,ih tail⟩)
theorem Cx {u un:ℕ} {av0 av:Finset α} (h:i0 bop uop u un av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  i0 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . have heq:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [heq] using ih tail⟩)
theorem Cs {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:i0 bop uop u un av0 s) (hs:l6 bop uop isU s z s') :
  i0 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases hok with ⟨a,b,hab,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using R7 (Cw hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 | true =>
  rcases hok with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using R7 (Cx hr ha hz) (Finset.insert_subset_insert z hsub)
theorem Ct {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:f3 bop uop goal nu1 zs s) (hle:nu1 ≤ nu2) :
  f3 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
  . exact ⟨s',Or.inl ⟨hst,ih htl hle⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,hst,ih htl (by omega)⟩⟩
theorem De {k nu:ℕ} {av:Finset α} (h:g1 bop uop goal k nu av) :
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
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,Ct htr (by omega)⟩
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
theorem Cm {nu:ℕ} {zs:List α} {s:Finset α} (h:f3 bop uop goal nu zs s) :
  g1 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hseq,rfl⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hseq,rfl⟩,htl⟩⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,z7 hb hsub⟩)
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,rfl,hz⟩
    exact Or.inr (Or.inr ⟨hpos,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,z7 hb hsub⟩)
theorem l8 {nu:ℕ} {zs:List α} {s:Finset α} (h:f3 bop uop goal nu zs s) :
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
theorem Wq (D:α->Prop) (hd:D goal)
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
theorem Wr (D:α->Prop) (hd:D goal)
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
theorem R9 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:f3 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,hout,rfl,rfl⟩,htl⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,hout,rfl,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
    have ht:=l8 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
    have ht:=l8 htl;rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le ({a}:Finset α) rest
    simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def E6 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,Ei bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i2:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (E6 bop uop false ls s z s'/\i2 nu z zs s') \/
   (0 < nu/\E6 bop uop true ls s z s'/\i2 (nu - 1) z zs s')
variable {bop uop goal}
theorem j1 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:i2 bop uop goal nu ls zs s) :
  f3 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
  . exact ⟨s',Or.inr ⟨hpos,⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
theorem Wy {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:i2 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  i2 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,hpc,hout,hs,rfl⟩,htl⟩ | ⟨_,⟨A,rest,hok,_,hout,hs,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=l8 (j1 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest
    have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];rw [hs] at hc;simp only [List.length_cons] at hc;omega
    exact ⟨insert z rest,Or.inl ⟨⟨{a,b},rest,⟨a,b,hab,rfl,hz⟩,hpc,hout,hs,rfl⟩,ih htl hcard'⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=l8 (j1 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,rfl,_⟩
    have hu:=Finset.card_union_le ({a}:Finset ℕ) rest
    rw [hs] at hc;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
lemma Xx {isU1 isU2:Bool} {s0 s1 e8:Finset ℕ} {z1 z2:ℕ}
  (h1:l6 bop uop isU1 s0 z1 s1) (h2:l6 bop uop isU2 s1 z2 e8)
  (hnot:¬ E6 bop uop isU2 z1 s1 z2 e8) :
  (∃ s' ⊆ s0,l6 bop uop isU1 s' z1 e8) \/
  (z2 < z1/\∃ sm,l6 bop uop isU2 s0 z2 sm/\l6 bop uop isU1 sm z1 e8):=by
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
def A8:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\A8 xs ys)
 | _,_=>False
lemma Wx (pfx:List ℕ) {xs ys:List ℕ} (h:A8 xs ys) :
  A8 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Yh:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ A8 ys xs:=by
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
def m2 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (l6 bop uop false s0 z sm/\m2 bop uop un zs sm s) \/
   (0 < un/\l6 bop uop true s0 z sm/\m2 bop uop (un - 1) zs sm s)
lemma Xh {u1 u2:ℕ} {p q:List ℕ} {s0 s1 e8:Finset ℕ}
  (h1:m2 bop uop u1 p s0 s1) (h2:m2 bop uop u2 q s1 e8) :
  m2 bop uop (u1+u2) (p++q) s0 e8:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Xy {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 e8:Finset ℕ} {z:ℕ}
  (h1:m2 bop uop un p s0 s1) (h2:l6 bop uop isU s1 z e8) :
  m2 bop uop (un+isU.toNat) (p++[z]) s0 e8:=by
 apply Xh h1
 cases isU with
 | false=>exact ⟨e8,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨e8,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Wk {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:m2 bop uop u1 p s0 s1) (h2:f3 bop uop goal u2 q s1) :
  f3 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Wu {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:m2 bop uop un p s0 s) :
  i0 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 e8:Finset ℕ),
   i0 bop uop u un0 av0 s1->m2 bop uop un1 p s1 e8 ->
   i0 bop uop (u+p.length) (un0+un1) av0 e8:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 e8 hr htr
   rcases htr with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 e8 hr htr
   rcases htr with ⟨sm,⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
   . have hr':=Cs hr hst
     have res:=ih (u+1) un0 un1 sm e8 (by simpa using hr') htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Cs hr hst
     have res:=ih (u+1) (un0+1) (un1 - 1) sm e8 (by simpa using hr') htl
     have heq:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [heq] at res
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s hsub h
lemma Wm:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  m2 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\m2 bop uop u_prev L s_cur s_prev/\l6 bop uop isU1 s_prev z1 s:=by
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
lemma Xf {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ f3 bop uop goal nu_tot zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,f3 bop uop goal nu_tot ys s')->¬ A8 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx ≤ nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   m2 bop uop un_pfx pfx s0 s ->
   f3 bop uop goal nu_sfx sfx s ->
   i2 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum heq_full hlen hreach htr
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl ≤ nu_sfx ->
    l6 bop uop isU2 s z2 s_next ->
    f3 bop uop goal nu_tl sfx s_next ->
    E6 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    i2 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 hst2 htr_tl
   have hpor2:E6 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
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
      Wm prev_rev.reverse un_pfx z1 s0 s (hp ▸ hreach)
     rcases Xx hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:i0 bop uop prev_rev.reverse.length u_prev av0 s' :=
        R7 (Wu hs0 hr_prev) hs'sub
       have htr_short:f3 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨hst_short,by simpa using htr_tl⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_short,by simpa using htr_tl⟩⟩
       have hb_tl:g1 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using Cm htr_short
       have hb_all:g1 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        w8 (Dh hr_av hb_tl) (by omega)
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=De hb_all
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
        Ct (Wk hr_prev htr_tail) (by omega)
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:A8 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Wx prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':m2 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Xy hreach hst2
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
theorem Ya {k nu:ℕ} {av0:Finset ℕ} (h:g1 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length ≤ k/\∃ s ⊆ av0,i2 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=De h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,f3 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t ≤ k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,f3 bop uop goal nu zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ f3 bop uop goal nu zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Yh t (fun xs=>∃ s ⊆ av0,f3 bop uop goal nu xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Xf hs hmin_len hlex_min zs [] 0 nu s (by omega) rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end Por
section Lists
theorem Zo {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem Zv {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem z4 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Zo L f c h1 h2
theorem n7 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Zv L f s c h1 h2
theorem a3 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Zq {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem J7 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Dy {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma e4 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma o6 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem e7 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def c3 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma K5 (x l:ℕ):c3 x l=(x/64^l) % 64:=by
 unfold c3
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma m0 (x:ℕ):c3 x 0=x % 64:=by rw [K5];simp
lemma l9 (x l:ℕ):c3 x (l+1)=c3 (x/64) l:=by
 rw [K5,K5,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma u3 (x y l:ℕ):c3 (x&&&y) l=c3 x l&&&c3 y l:=by
 unfold c3
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma E9 (x y l:ℕ):c3 (x|||y) l=c3 x l|||c3 y l:=by
 unfold c3
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Cr:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c3 x l+c3 y l < 64) ->
  x+y < 64^L/\∀ l < L,c3 (x+y) l=c3 x l+c3 y l:=by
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
  have h0:x % 64+y % 64 < 64:=by simpa [m0] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,c3 (x/64) l+c3 (y/64) l < 64:=fun l hl=>by
   simpa [l9] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [m0,m0,m0,hmod]
    | succ l=>rw [l9,l9,l9,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma j0:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c3 y l ≤ c3 x l) ->
  x - y < 64^L/\∀ l < L,c3 (x - y) l=c3 x l - c3 y l:=by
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
  have h0:y % 64 ≤ x % 64:=by simpa [m0] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,c3 (y/64) l ≤ c3 (x/64) l:=fun l hl=>by
   simpa [l9] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64 ≤ x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c3 b l ≤ c3 a l)->b ≤ a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64 ≤ a % 64:=by simpa [m0] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [l9] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [m0,m0,m0,hmod]
  | succ l=>rw [l9,l9,l9,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def g5:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g5 L
def h5 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*h5 K rest
lemma t9:∀ (L x:ℕ),x < 64^L ->
  (x&&&g5 L=g5 L<->∀ l < L,32 ≤ c3 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [g5]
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
  unfold g5
  have hm:(32+64*g5 L) % 64=32:=by omega
  have hd:(32+64*g5 L)/64=g5 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32 ≤ v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [m0];exact h0
    | succ l=>rw [l9];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [m0] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [l9] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma J8 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K ≤ 30) (hLb:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 19+K) :
  h5 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,c3 (h5 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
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
    | zero=>rw [m0];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [l9]
     have hdiv:((32+K - p.2)+64*h5 K rest)/64=h5 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma E0 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma T6 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u|||v) ≤ 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma T0 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u&&&v) ≤ 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Yn {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Xq {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Xz {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Yo {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u|||x)|||(v&&&y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Yq {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u&&&x)|||(v|||y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma w9 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def d2 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d5 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f9 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Dw (M a b:ℕ):d2 M a b=d2 M b a:=by
 simp [d2,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma m1 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma m8 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma E7 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma u4 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Cy {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:f9 M' av (a&&&M')) (hb:f9 M' av (b&&&M'))
  (hz:z ∈ d2 M a b) :
  f9 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ d2 M' a' b'):=by
 simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [m1] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,m1];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [m8] at h0 h1 ⊢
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
lemma Cz {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:f9 M' av (a&&&M')) (hz:z ∈ d5 M a) :
  f9 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d5 M' a'):=by
 simp only [d5,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [E7 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def d4 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma n9 (M' w:ℕ):d4 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold d4;simp
theorem Cl {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   f3 (d2 M) (d5 M) target nu zs s ->
   (∀ w ∈ s,f9 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>d4 M' w=true)).card ≤ zs.length /\
    g1 (d2 M') (d5 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av htr hinv
  change s={target} at htr;subst htr
  have hnf:d4 M' target=false:=by
   cases h:d4 M' target
   . rfl
   . rcases (n9 M' target).mp h with h0 | h1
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
    have hinv_rest:∀ w ∈ rest,f9 M' av (w&&&M'):=fun w hw =>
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
     rw [n9] at hfa hfb ⊢
     simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [m1]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [m8]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:d4 M' a=true\/d4 M' b=true\/d4 M' z=true
    . have hz_in:f9 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (n9 M' a).mp hfa with h0 | h1
         . simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [m1,h0];left;simp
           . rw [m8,h0,Nat.zero_or];exact hb_inv
         . simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [m1,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [m8,h1,Nat.or_comm,u4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (n9 M' b).mp hfb with h0 | h1
         . simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [m1,h0];left;simp
           . rw [m8,h0,Nat.or_zero];exact ha_inv
         . simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [m1,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [m8,h1,u4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (n9 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,f9 M' av (w&&&M'):=fun w hw =>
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
      rcases Cy av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,f9 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,f9 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have hinv_rest:∀ w ∈ rest,f9 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:d4 M' z=d4 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,n9,n9,E7 hsub]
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
    . have hz_in:f9 M' av (z&&&M'):=by
       rcases (n9 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,f9 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,w8 hb' (by omega)⟩
    . rcases Cz hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,f9 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,w8 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z rest,f9 M' (insert (z&&&M') av) (w&&&M'):=by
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
def t6:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*t6 l
theorem S7 (l:List Bool) (i:ℕ):(t6 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [t6]
 | cons b l ih =>
  cases i with
  | zero=>simp only [t6,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [t6];cases b
   . simp
   . simp;omega
def n4 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=t6 (pairs.map fun pq=>w.testBit pq.1)
def n3 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=t6 (pairs.map fun pq=>w.testBit pq.2)
lemma Di {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma m7 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (n4 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [n4,S7,Di]
lemma m6 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (n3 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [n3,S7,Di]
lemma aD (pairs:List (ℕ×ℕ)) (a b:ℕ):n4 pairs (a&&&b)=n4 pairs a&&&n4 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,m7,m7,m7]
 split_ifs <;> simp
lemma bE (pairs:List (ℕ×ℕ)) (a b:ℕ):n4 pairs (a|||b)=n4 pairs a|||n4 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,m7,m7,m7]
 split_ifs <;> simp
lemma aB (pairs:List (ℕ×ℕ)) (a b:ℕ):n3 pairs (a&&&b)=n3 pairs a&&&n3 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,m6,m6,m6]
 split_ifs <;> simp
lemma aS (pairs:List (ℕ×ℕ)) (a b:ℕ):n3 pairs (a|||b)=n3 pairs a|||n3 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,m6,m6,m6]
 split_ifs <;> simp
lemma aE {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  n4 pairs (M^^^a)=(2^pairs.length - 1)^^^n4 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,m7,m7]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma aC {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  n3 pairs (M^^^a)=(2^pairs.length - 1)^^^n3 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,m6,m6]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def F0 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def T1 (pq:ℕ×ℕ):Bool :=
 Nat.beq (pq.1/6) (pq.2/6)||Nat.beq (pq.1 % 6) (pq.2 % 6)
def o2 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>T1 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!T1 (p,q)).map fun q=>(p,q))
lemma S2 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ o2 M target cells<->pq ∈ F0 M target cells:=by
 simp only [o2,F0,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter]
 constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:T1 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma S5 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ o2 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 rw [S2] at hpq
 simp only [F0,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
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
structure d7 where
 ls:ℕ
 pz:ℕ
 ws:List J
 deriving DecidableEq
section FastEval
def a8 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def z3 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem g8 (n:ℕ) (f:ℕ->Bool):a8 n f=f n:=by cases n <;> rfl
theorem Ek {α:Type} (n:ℕ) (f:ℕ->α):z3 n f=f n:=by cases n <;> rfl
def e2 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem i4 (x y:Bool):e2 x y=(x||y):=by cases x <;> rfl
def g0 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  true
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Nat.beq ls 0)
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  (Nat.ble s ls)
def n1 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  true
  (Bool.rec (motive:=fun _=>Bool)
   (Nat.beq ls 0)
   true (Nat.beq a ls))
  (Nat.ble s ls)
theorem x2 (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):g0 ls a b s=true:=by
 unfold g0;simp only [e7]
 rcases h with rfl | h | h | hlt
 . cases Nat.ble s 0 <;> cases Nat.beq a 0 <;> cases Nat.beq b 0 <;> simp
 . subst h;cases Nat.ble s ls <;> simp
 . subst h;cases Nat.ble s ls <;> cases Nat.beq a ls <;> simp
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_gt hlt)
   simp [hble]
theorem Zt (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):n1 ls a s=true:=by
 unfold n1;simp only [e7]
 rcases h with rfl | h | hlt
 . cases Nat.ble s 0 <;> cases Nat.beq a 0 <;> simp
 . subst h;cases Nat.ble s ls <;> simp
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_gt hlt)
   simp [hble]
lemma h8 {x y:ℕ} (h:x≠y):Nat.beq x y=false:=by
 cases hx:Nat.beq x y
 . rfl
 . exact absurd (Nat.beq_eq.mp hx) h
lemma t1 {x y:ℕ} (h:y < x):Nat.ble x y=false:=by
 cases hx:Nat.ble x y
 . rfl
 . exact absurd (Nat.le_of_ble_eq_true hx) (Nat.not_le_of_gt h)
lemma S6 {x y:ℕ} (h:Nat.ble x y=false):y < x:=by
 cases Nat.lt_or_ge y x with
 | inl hlt=>exact hlt
 | inr hle=>exfalso;have:=Nat.ble_eq_true_of_le hle;simp [this] at h
lemma u7 {ls a b s:ℕ} (h:ls=0\/a=ls):g0 ls a b s=true:=by
 rcases h with rfl | h
 . exact x2 0 a b s (Or.inl rfl)
 . exact x2 ls a b s (Or.inr (Or.inl h.symm))
lemma Yu {ls a b:ℕ} (hls:ls≠0) (ha:a≠ls) (hale:a ≤ ls) (hb:b≠ls) :
  g0 ls a b (Nat.land a b)=false:=by
 unfold g0;simp only [e7]
 have hle:Nat.ble (Nat.land a b) ls=true:=Nat.ble_eq_true_of_le (Nat.le_trans (f2 a b ▸ Nat.and_le_left) hale)
 rw [hle,h8 ha,h8 hb,h8 hls];rfl
lemma Dr {ls a b:ℕ} (hls:ls≠0) (ha:a≠ls) (hb:b≠ls) :
  g0 ls a b (Nat.lor a b)=!(Nat.ble (Nat.lor a b) ls):=by
 unfold g0;simp only [e7]
 rw [h8 ha,h8 hb,h8 hls];cases Nat.ble (Nat.lor a b) ls <;> rfl
lemma Zc {ls a b:ℕ} (halt:ls < a):g0 ls a b (Nat.lor a b)=true :=
 x2 ls a b (Nat.lor a b) (Or.inr (Or.inr (Or.inr (Nat.lt_of_lt_of_le halt (e4 a b ▸ Nat.left_le_or)))))
lemma Yd {ls a b:ℕ} (hls:ls≠0) (ha:a≠ls) (hb:b≠ls) (hble:b ≤ ls) :
  g0 ls a b (Nat.land a b)=false:=by
 unfold g0;simp only [e7]
 have hle:Nat.ble (Nat.land a b) ls=true:=Nat.ble_eq_true_of_le (Nat.le_trans (f2 a b ▸ Nat.and_le_right) hble)
 rw [hle,h8 ha,h8 hb,h8 hls];rfl
lemma Dg {ls a b:ℕ} (hls:ls≠0) (ha:a≠ls) (hb:b≠ls) :
  g0 ls a b (Nat.land a b)=!(Nat.ble (Nat.land a b) ls):=by
 unfold g0;simp only [e7]
 rw [h8 ha,h8 hb,h8 hls];cases Nat.ble (Nat.land a b) ls <;> rfl
lemma r5 (a b:Bool):(if a=true then true else b)=(a||b):=by cases a <;> rfl
lemma x1 (a b c:Bool):(if a=true then true else if b=true then true else c)=(a||b||c):=by
 cases a <;> cases b <;> rfl
lemma K7 {ls:ℕ} {a b:J} {f0 f1 k0 k1 r:Bool}
  (hls:ls≠0) (ha:a.tt≠ls) (hale:a.tt ≤ ls)
  (h0:g0 ls a.tt b.tt (Nat.land a.tt b.tt)=true->f0=k0)
  (h1:g0 ls a.tt b.tt (Nat.lor a.tt b.tt)=true->f1=k1)
  (hk0:g0 ls a.tt b.tt (Nat.land a.tt b.tt)=false->k0=false)
  (hk1:g0 ls a.tt b.tt (Nat.lor a.tt b.tt)=false->k1=false) :
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) r true (Bool.rec (motive:=fun _=>Bool) f1 false (Nat.ble (Nat.lor a.tt b.tt) ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) r true f1) true f0)
   (Nat.beq b.tt ls)=(k0||k1||r):=by
 simp only [e7]
 by_cases hbl:b.tt=ls
 . rw [Nat.beq_eq.mpr hbl,h0 (x2 _ _ _ _ (Or.inr (Or.inr (Or.inl hbl.symm)))),
     h1 (x2 _ _ _ _ (Or.inr (Or.inr (Or.inl hbl.symm))))]
   simp only [↓reduceIte];exact x1 k0 k1 r
 . rw [h8 hbl,hk0 (Yu hls ha hale hbl)]
   simp only [Bool.false_eq_true,↓reduceIte,Bool.false_or]
   cases hble:Nat.ble (Nat.lor a.tt b.tt) ls
   . rw [h1 (by rw [Dr hls ha hbl,hble];rfl)];simp only [Bool.false_eq_true,↓reduceIte];exact r5 k1 r
   . rw [hk1 (by rw [Dr hls ha hbl,hble];rfl)];simp
lemma K6 {ls:ℕ} {a b:J} {f0 f1 k0 k1 r:Bool}
  (hls:ls≠0) (halt:ls < a.tt)
  (h0:g0 ls a.tt b.tt (Nat.land a.tt b.tt)=true->f0=k0)
  (h1:g0 ls a.tt b.tt (Nat.lor a.tt b.tt)=true->f1=k1)
  (hk0:g0 ls a.tt b.tt (Nat.land a.tt b.tt)=false->k0=false) :
  Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) r true f1) true
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) f0 false (Nat.ble (Nat.land a.tt b.tt) ls))
    (Bool.rec (motive:=fun _=>Bool) false f0 (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=(k0||k1||r):=by
 have hane:a.tt≠ls:=by omega
 simp only [e7];rw [h1 (Zc halt)]
 have hc:(if Nat.ble b.tt ls=true then if Nat.beq b.tt ls=true then f0 else false
   else if Nat.ble (Nat.land a.tt b.tt) ls=true then false else f0)=k0:=by
  cases hbleb:Nat.ble b.tt ls
  . have hbne:b.tt≠ls:=by have:=S6 hbleb;omega
    simp only [Bool.false_eq_true,↓reduceIte]
    cases hbleab:Nat.ble (Nat.land a.tt b.tt) ls
    . simp only [Bool.false_eq_true,↓reduceIte];exact h0 (by rw [Dg hls hane hbne,hbleab];rfl)
    . simp only [↓reduceIte];exact (hk0 (by rw [Dg hls hane hbne,hbleab];rfl)).symm
  . simp only [↓reduceIte]
    by_cases hbl:b.tt=ls
    . rw [Nat.beq_eq.mpr hbl];simp only [↓reduceIte];exact h0 (x2 _ _ _ _ (Or.inr (Or.inr (Or.inl hbl.symm))))
    . rw [h8 hbl];simp only [Bool.false_eq_true,↓reduceIte];exact (hk0 (Yd hls hane hbl (Nat.le_of_ble_eq_true hbleb))).symm
 rw [hc];exact x1 k0 k1 r
lemma K1 {ls:ℕ} {a:J} {gG gL gF k r:Bool}
  (hG:ls < a.tt->gG=k) (hF:a.tt=ls->gF=k) (hL:a.tt≠ls->a.tt ≤ ls->gL=k) :
  Bool.rec (motive:=fun _=>Bool) r true
   (Bool.rec (motive:=fun _=>Bool) gG
    (Bool.rec (motive:=fun _=>Bool) gL gF (Nat.beq a.tt ls))
    (Nat.ble a.tt ls))=(k||r):=by
 simp only [e7]
 have hi:(if Nat.ble a.tt ls=true then if Nat.beq a.tt ls=true then gF else gL else gG)=k:=by
  cases hble:Nat.ble a.tt ls
  . simp only [Bool.false_eq_true,↓reduceIte];exact hG (S6 hble)
  . simp only [↓reduceIte]
    by_cases he:a.tt=ls
    . rw [Nat.beq_eq.mpr he];simp only [↓reduceIte];exact hF he
    . rw [h8 he];simp only [Bool.false_eq_true,↓reduceIte];exact hL he (Nat.le_of_ble_eq_true hble)
 rw [hi];exact r5 k r
def d1 (d:Bool) (w:J):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b8 (d:Bool) (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (d1 d w) ih) ws
theorem u8 (d:Bool):b8 d []=0:=rfl
theorem i1 (d:Bool) (w:J) (ws:List J):b8 d (w::ws)=(d1 d w)|||b8 d ws:=rfl
theorem x0 (d:Bool) (l1 l2:List J):b8 d (l1++l2)=b8 d l1|||b8 d l2:=by
 induction l1 with
 | nil=>simp [u8]
 | cons x xs ih=>simp [i1,ih,Nat.or_assoc]
theorem r3 (d:Bool) (ws:List J) (r:ℕ) :
  (b8 d ws).testBit r=ws.any (fun w=>(d1 d w).testBit r):=by
 induction ws with
 | nil=>simp [u8]
 | cons w ws ih=>simp [i1,ih]
theorem Dk (d:Bool) (l:List J):b8 d l.reverse=b8 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih =>
  rw [List.reverse_cons,x0,ih,i1,i1,u8,Nat.or_zero,Nat.or_comm]
def e1 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def x5 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
theorem p3 (ws:List J):e1 ws=b8 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (e1 ws)=w.s0|||b8 false ws;rw [ih,e4]
theorem K9 (ws:List J):x5 ws=b8 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (x5 ws)=w.s1|||b8 true ws;rw [ih,e4]
def z8 (m60:ℕ) (ws:List J):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun r0 sA=>Nat.beq (Nat.lor r0 sA) m60)
  (fun w tl ih =>
   z3 (Nat.land w.hi w.s1) (fun wA =>
   z3 (x5 tl) (fun suf =>
   fun r0 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (a8 (Nat.lor r0 w.s0) (fun r1 =>
      a8 (Nat.lor sA wA) (fun s1 =>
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
def p5 (m60:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool) (z8 m60 ws 0 0) true (Nat.beq (e1 ws) m60)
def V1 (z:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem bF (z:ℕ) (ws:List J):V1 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (V1 z xs) true (Nat.beq z x.tt)=_
  rw [e7,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def g7 (cell z:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (V1 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem Dj {cell z:ℕ} {ws:List J} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map J.tt) :
  g7 cell z ws=true:=by
 unfold g7;simp only [e7,bF]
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
theorem x4 (xs:List J):∀ acc k,i3 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change i3 xs (x::acc) k=_;rw [ih];simp
def n0 (target:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem Ds (target:ℕ) (ws:List J):n0 target ws=(ws.map J.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [n0];rfl
  | cons _ _=>simp [n0]
def o3 (nb:Bool) (target ngoal:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e2 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (e2 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def r9 (nb:Bool) (cell target ngoal:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e2 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (a8 (Nat.land a.tt b.tt) fun ab =>
     a8 (Nat.lor a.tt b.tt) fun aob =>
      e2 (Nat.beq a.tt target)
      (e2 (Nat.beq b.tt target)
      (e2 (Nat.beq ab target)
      (e2 (Nat.beq aob target)
       (Bool.rec (motive:=fun _=>Bool) false
        (e2 (Nat.beq ab ngoal)
        (e2 (Nat.beq aob ngoal)
         (a8 (Nat.xor cell a.tt) fun na =>
         a8 (Nat.xor cell b.tt) fun nbw =>
          e2 (Nat.beq (Nat.land na b.tt) target)
          (e2 (Nat.beq (Nat.lor na b.tt) target)
          (e2 (Nat.beq (Nat.land a.tt nbw) target)
             (Nat.beq (Nat.lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (a8 (Nat.land a.tt b.tt) fun ab =>
      a8 (Nat.lor a.tt b.tt) fun aob =>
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
def x6 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem bD (ws:List J):x6 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change x6 _+1=_+1;rw [ih]
def B0 (d:Bool):List J->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=B0 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,e8::_=>Nat.lor (d1 d w2) e8::rest
  | _,[]=>[0]
def Oo (m60:ℕ) (next:ℕ->ℕ->List J->Bool)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 a8 (Nat.xor zlo zhi) fun zs1 =>
 a8 (Nat.land zlo zs1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (i3 mid post fun m=>i3 pre m fun r =>
     next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
   (Nat.beq (Nat.lor (Nat.lor pmCut (e1 post)) zs0) m60)
def i9 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt:ℕ):Bool :=
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 a8 (Nat.lor x y) fun zc =>
 a8 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Oo m60 next a b pmCut pre mid post isOr tt x y zc pz0)
    (g7 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def v5 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (a8 (Nat.lor a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (a8 (Nat.land a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post false tt))
  rem mid pmCut
def B4 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (a8 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i9 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
      (a8 (Nat.lor a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post true tt))
     true
     (a8 (Nat.land a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post false tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def F9 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (a8 (Nat.lor a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (a8 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i9 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
     (Bool.rec (motive:=fun _=>Bool) false
      (a8 (Nat.land a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post false tt)
      (Nat.beq b.tt ls))
     (Nat.ble b.tt ls)))
  rem mid pmCut
def P8 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
     (Bool.rec (motive:=fun _=>Bool)
      (F9 cell m60 guard ls pz next ws a pre rest [] preCut)
      (Bool.rec (motive:=fun _=>Bool)
       (B4 cell m60 guard ls pz next ws a pre rest [] preCut)
       (v5 cell m60 guard pz next ws a pre rest [] preCut)
       (Nat.beq a.tt ls))
      (Nat.ble a.tt ls)))
   rem pre preCut)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
     (v5 cell m60 guard pz next ws a pre rest [] preCut))
   rem pre preCut)
  (Nat.beq ls 0)
def Om (m60 guard:ℕ) (next:ℕ->ℕ->List J->Bool)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 a8 (Nat.xor zlo zhi) fun zs1 =>
 a8 (Nat.lor (Nat.lor pmCut (x5 post)) zs1) fun baseZ =>
  e2
   (Bool.rec (motive:=fun _=>Bool) false
    (a8 (Nat.land zlo zs1) fun zs0 =>
     i3 mid post fun m=>i3 pre m fun r =>
      Bool.rec (motive:=fun _=>Bool) false (next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
       (p5 m60 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r)))
    (Nat.beq baseZ m60))
  (e2
   (a8 (Nat.sub pz0 a.c) fun pza =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (a8 (Nat.land zlo zs1) fun zs0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (i3 mid post fun m=>i3 pre m fun r=>next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
        (Nat.beq (Nat.lor (Nat.lor (Nat.lor (e1 pre) (e1 mid)) (e1 post)) (Nat.lor zs0 a.s0)) m60))
      (Nat.beq (Nat.lor baseZ a.s1) m60))
     (Nat.beq (Nat.land pza guard) guard))
   (a8 (Nat.sub pz0 b.c) fun pzb =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (a8 (Nat.land zlo zs1) fun zs0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (i3 mid post fun m=>i3 pre m fun r=>next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
        (Nat.beq (Nat.lor (Nat.lor (Nat.lor (e1 pre) (e1 mid)) (e1 post)) (Nat.lor zs0 b.s0)) m60))
      (Nat.beq (Nat.lor baseZ b.s1) m60))
     (Nat.beq (Nat.land pzb guard) guard)))
def i7 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt:ℕ):Bool :=
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 a8 (Nat.lor x y) fun zc =>
 a8 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Om m60 guard next a b pmCut pre mid post isOr tt x y zc pz0)
    (g7 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def v3 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a8 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (a8 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post false tt))
  rem mid pmCut
def B2 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a8 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i7 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
      (a8 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post true tt))
     true
     (a8 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post false tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def F7 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a8 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (a8 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i7 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
     (Bool.rec (motive:=fun _=>Bool) false
      (a8 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post false tt)
      (Nat.beq b.tt ls))
     (Nat.ble b.tt ls)))
  rem mid pmCut
def By (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool)
      (F7 cell m60 guard ls pz next ws a pre rest [] preCut)
      (Bool.rec (motive:=fun _=>Bool)
       (B2 cell m60 guard ls pz next ws a pre rest [] preCut)
       (v3 cell m60 guard pz next ws a pre rest [] preCut)
       (Nat.beq a.tt ls))
      (Nat.ble a.tt ls)))
   rem pre preCut)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (v3 cell m60 guard pz next ws a pre rest [] preCut))
   rem pre preCut)
  (Nat.beq ls 0)
def Ol (m60 guard:ℕ) (next:ℕ->ℕ->List J->Bool)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 a8 (Nat.xor zlo zhi) fun zs1 =>
 a8 (Nat.lor (Nat.lor pmCut (x5 post)) zs1) fun baseZ =>
  let mk:=fun (k:J->List J->Bool) =>
   a8 (Nat.land zlo zs1) fun zs0 =>
    i3 mid post fun m=>i3 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ r
  e2
   (Bool.rec (motive:=fun _=>Bool) false
    (mk fun nw r=>next tt pz0 (nw::r))
    (Nat.beq baseZ m60))
  (e2
   (a8 (Nat.sub pz0 a.c) fun pza =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>Bool.rec (motive:=fun _=>Bool) false (next tt pza (nw::a::r)) (p5 m60 (nw::a::r)))
      (Nat.beq (Nat.lor baseZ a.s1) m60))
     (Nat.beq (Nat.land pza guard) guard))
  (e2
   (a8 (Nat.sub pz0 b.c) fun pzb =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>Bool.rec (motive:=fun _=>Bool) false (next tt pzb (nw::b::r)) (p5 m60 (nw::b::r)))
      (Nat.beq (Nat.lor baseZ b.s1) m60))
     (Nat.beq (Nat.land pzb guard) guard))
   (a8 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
    Bool.rec (motive:=fun _=>Bool) false
     (a8 (Nat.land zlo zs1) fun zs0 =>
      Bool.rec (motive:=fun _=>Bool) false
       (i3 mid post fun m=>i3 pre m fun r=>next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
       (Nat.beq (Nat.lor (Nat.lor (Nat.lor (e1 pre) (e1 mid)) (e1 post)) (Nat.lor zs0 (Nat.lor a.s0 b.s0))) m60))
     (Nat.beq (Nat.land pzab guard) guard))))
def i6 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt:ℕ):Bool :=
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 a8 (Nat.lor x y) fun zc =>
 a8 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Ol m60 guard next a b pmCut pre mid post isOr tt x y zc pz0)
    (g7 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def v2 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a8 (Nat.lor a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (a8 (Nat.land a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post false tt))
  rem mid pmCut
def B1 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a8 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i6 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
      (a8 (Nat.lor a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post true tt))
     true
     (a8 (Nat.land a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post false tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def F6 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a8 (Nat.lor a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (a8 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i6 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
     (Bool.rec (motive:=fun _=>Bool) false
      (a8 (Nat.land a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post false tt)
      (Nat.beq b.tt ls))
     (Nat.ble b.tt ls)))
  rem mid pmCut
def Bx (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool)
      (F6 cell m60 guard ls pz next ws a pre rest [] preCut)
      (Bool.rec (motive:=fun _=>Bool)
       (B1 cell m60 guard ls pz next ws a pre rest [] preCut)
       (v2 cell m60 guard pz next ws a pre rest [] preCut)
       (Nat.beq a.tt ls))
      (Nat.ble a.tt ls)))
   rem pre preCut)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (v2 cell m60 guard pz next ws a pre rest [] preCut))
   rem pre preCut)
  (Nat.beq ls 0)
def On (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 a8 (Nat.xor zlo zhi) fun zs1 =>
 a8 (Nat.lor (Nat.lor pmCut (x5 post)) zs1) fun baseZ =>
  let mk:=fun (k:J->List J->Bool) =>
   a8 (Nat.land zlo zs1) fun zs0 =>
    i3 mid post fun m=>i3 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ r
  e2
   (Bool.rec (motive:=fun _=>Bool) false
    (mk fun nw r=>next tt pz0 (nw::r))
    (Nat.beq baseZ m60))
  (e2
   (a8 (Nat.sub pz0 a.c) fun pza =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>next tt pza (nw::a::r))
      (Nat.beq (Nat.lor baseZ a.s1) m60))
     (Nat.beq (Nat.land pza guard) guard))
  (e2
   (a8 (Nat.sub pz0 b.c) fun pzb =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>next tt pzb (nw::b::r))
      (Nat.beq (Nat.lor baseZ b.s1) m60))
     (Nat.beq (Nat.land pzb guard) guard))
   (a8 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
    Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>Bool.rec (motive:=fun _=>Bool) (next tt pzab (nw::a::b::r))
      (Bool.rec (motive:=fun _=>Bool) false (next tt pzab (nw::a::b::r)) (p5 m60 (nw::a::b::r)))
      (Nat.beq (Nat.succ (Nat.succ sz)) maxNext))
     (Nat.beq (Nat.land pzab guard) guard))))
def i8 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt:ℕ):Bool :=
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 a8 (Nat.lor x y) fun zc =>
 a8 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (On m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (g7 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def v4 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a8 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt))
    true
    (a8 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt))
  rem mid pmCut
def B3 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a8 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
      (a8 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt))
     true
     (a8 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def F8 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a8 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (a8 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
     (Bool.rec (motive:=fun _=>Bool) false
      (a8 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt)
      (Nat.beq b.tt ls))
     (Nat.ble b.tt ls)))
  rem mid pmCut
def Bz (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool)
      (F8 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)
      (Bool.rec (motive:=fun _=>Bool)
       (B3 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)
       (v4 cell m60 guard maxNext sz pz next ws a pre rest [] preCut)
       (Nat.beq a.tt ls))
      (Nat.ble a.tt ls)))
   rem pre preCut)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (v4 cell m60 guard maxNext sz pz next ws a pre rest [] preCut))
   rem pre preCut)
  (Nat.beq ls 0)
def Du (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 a8 (Nat.xor zlo zhi) fun zs1 =>
 a8 (Nat.land zlo zs1) fun zs0 =>
 a8 (Nat.lor (Nat.lor pmCut (e1 post)) zs0) fun baseZ =>
  let mk:=fun (k:J->List J->Bool) =>
   i3 mid post fun m=>i3 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ r
  e2
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble (Nat.sub sz 1) maxNext))
  (e2
   (Bool.rec (motive:=fun _=>Bool) false
    (a8 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>next tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ a.s0) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble sz maxNext))
  (e2
   (Bool.rec (motive:=fun _=>Bool) false
    (a8 (Nat.sub pz0 b.c) fun pzb =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>next tt pzb (nw::b::r))
       (Nat.beq (Nat.lor baseZ b.s0) m60))
      (Nat.beq (Nat.land pzb guard) guard))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (a8 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>next tt pzab (nw::a::b::r))
      (Nat.beq (Nat.land pzab guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))))
def Dv (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt:ℕ):Bool :=
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 a8 (Nat.lor x y) fun zc =>
 a8 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Du m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (g7 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def A0 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool):Bool :=
 a8 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Dv cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (g0 ls a.tt b.tt tt)
def K3 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (A0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (A0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def S8 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (K3 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def h6 (pre mid post:List J):List J:=pre.reverse++(mid.reverse++post)
lemma Dq (pre mid post:List J) :
  b8 false (h6 pre mid post)=Nat.lor (Nat.lor (e1 pre) (e1 mid)) (e1 post):=by
 unfold h6
 rw [x0,x0,Dk,Dk,← p3,← p3,← p3,e4,e4,Nat.or_assoc]
lemma Da (nw a:J) (pre mid post:List J) :
  b8 false (nw::a::h6 pre mid post) =
   Nat.lor (Nat.lor (Nat.lor (e1 pre) (e1 mid)) (e1 post)) (Nat.lor nw.s0 a.s0):=by
 rw [i1,i1,Dq]
 change (nw.s0|||(a.s0|||((e1 pre|||e1 mid)|||e1 post))) =
  (((e1 pre|||e1 mid)|||e1 post)|||(nw.s0|||a.s0))
 rw [← Nat.or_assoc,Nat.or_comm]
lemma Cv (nw a b:J) (pre mid post:List J) :
  b8 false (nw::a::b::h6 pre mid post) =
   Nat.lor (Nat.lor (Nat.lor (e1 pre) (e1 mid)) (e1 post)) (Nat.lor nw.s0 (Nat.lor a.s0 b.s0)):=by
 rw [i1,i1,i1,Dq]
 change (nw.s0|||(a.s0|||(b.s0|||((e1 pre|||e1 mid)|||e1 post)))) =
  (((e1 pre|||e1 mid)|||e1 post)|||(nw.s0|||(a.s0|||b.s0)))
 rw [← Nat.or_assoc,← Nat.or_assoc,Nat.or_comm];simp only [Nat.or_assoc]
def p6 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J):List d7 :=
 if chkT then (if Nat.beq (b8 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if p5 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def h7 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb pmCut:ℕ) (r post:List J) (isOr:Bool):List d7 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !g0 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !g7 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let nw:J:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (b8 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then p6 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then p6 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then p6 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then p6 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def f6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J) (a:J) (sa:ℕ) (pre:List J) :
  List J->List J->ℕ->List d7
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=d1 d b
  let r:=h6 pre mid post
  h7 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  h7 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  f6 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def g6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List d7
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=d1 d a
  f6 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  g6 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma q3 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma n8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb pmCut:ℕ) (r post:List J) (isOr:Bool)
  (hpf:g0 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=false)
  (f:d7->Bool) :
  (h7 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post isOr).any f=false:=by
 unfold h7;simp only [hpf,Bool.not_false,↓reduceIte,List.any_nil]
lemma Yb (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb pmCut:ℕ) (r post:List J) (isOr:Bool) (hgt:maxNext+1 < sz) :
  h7 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post isOr=[]:=by
 unfold h7
 have h0:Nat.ble (Nat.sub sz 1) maxNext=false:=t1 (show maxNext < sz - 1 by omega)
 have h1:Nat.ble sz maxNext=false:=t1 (by omega)
 have h2:Nat.ble (Nat.succ sz) maxNext=false:=t1 (show maxNext < sz+1 by omega)
 cases isOr <;> simp only [h0,h1,h2,Bool.false_and,Bool.false_eq_true,↓reduceIte,List.append_nil] <;>
 . split
   . rfl
   . split
     . rfl
     . split <;> rfl
lemma Xj (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J)
  (a:J) (sa:ℕ) (pre:List J) (hgt:maxNext+1 < sz) :
  ∀ rem mid pmCut,f6 cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut=[]:=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih=>intro mid pmCut;simp [f6,Yb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgt,ih]
lemma Xk (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J)
  (hgt:maxNext+1 < sz) :
  ∀ rem pre preCut,g6 cell m60 guard d maxNext sz ls pz ws rem pre preCut=[]:=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih=>intro pre preCut;simp [g6,Xj _ _ _ _ _ _ _ _ _ _ _ _ hgt,ih]
theorem A7 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool)
  (hp:g0 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true) :
  i9 cell m60 guard pz next ws a b pmCut pre mid post isOr (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) =
   (h7 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (h6 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold i9 Oo h7 h6
 simp only [g8,e7,x4,p3,p6,Bool.false_and,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte]
 have hble0:Nat.ble (Nat.sub (Nat.succ maxNext) 1) maxNext=true:=Nat.ble_eq_true_of_le (show maxNext+1 - 1 ≤ maxNext by omega)
 have hble1:Nat.ble (Nat.succ maxNext) maxNext=false:=t1 (show maxNext < maxNext+1 by omega)
 have hble2:Nat.ble (Nat.succ (Nat.succ maxNext)) maxNext=false:=t1 (show maxNext < maxNext+2 by omega)
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,hble0,hble1,hble2,Bool.true_and,Bool.false_and,List.append_nil]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g7 cell (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases Nat.beq (Nat.lor (Nat.lor pmCut (b8 false post)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) m60 <;> simp
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g7 cell (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases Nat.beq (Nat.lor (Nat.lor pmCut (b8 false post)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) m60 <;> simp
theorem Ef (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hf:ls=0\/a.tt=ls) :
  ∀ rem mid pmCut,v5 cell m60 guard pz next ws a pre rem mid pmCut =
   (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  have h0:=A7 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false (u7 hf)
  have h1:=A7 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true (u7 hf)
  simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (v5 cell m60 guard pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
   (a8 (Nat.lor a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (a8 (Nat.land a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post false tt)=_
  simp only [f6,d1,List.any_append,e7,g8,ih,h0,h1]
  exact x1 _ _ _
theorem aR (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hls:ls≠0) (ha:a.tt≠ls) (hale:a.tt ≤ ls) :
  ∀ rem mid pmCut,B4 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (B4 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
   (a8 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i9 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (B4 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (a8 (Nat.lor a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
    (a8 (Nat.land a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post false tt)) (Nat.beq b.tt ls)=_
  simp only [f6,d1,List.any_append,g8,ih]
  exact K7 hls ha hale
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using A7 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false hp)
   (fun hp=>by simpa only [↓reduceIte] using A7 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true hp)
   (fun hp=>n8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
   (fun hp=>n8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true hp _)
theorem aM (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hls:ls≠0) (halt:ls < a.tt) :
  ∀ rem mid pmCut,F9 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (F9 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
   (a8 (Nat.lor a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (Bool.rec (motive:=fun _=>Bool) (a8 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i9 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) false (a8 (Nat.land a.tt b.tt) fun tt=>i9 cell m60 guard pz next ws a b pmCut pre mid post false tt) (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=_
  simp only [f6,d1,List.any_append,g8,ih]
  exact K6 hls halt
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using A7 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false hp)
   (fun hp=>by simpa only [↓reduceIte] using A7 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true hp)
   (fun hp=>n8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
theorem Ej (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) :
  ∀ rem pre preCut,P8 cell m60 guard ls pz next ws rem pre preCut =
   (g6 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;unfold P8
 by_cases hls0:ls=0
 . rw [Nat.beq_eq.mpr hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true (v5 cell m60 guard pz next ws a pre rest [] preCut)) rest (a::pre) (Nat.lor preCut a.s0)) true (v5 cell m60 guard pz next ws a pre rest [] preCut)=_
    rw [ih,e7,Ef cell m60 guard maxNext ls pz next ws a pre (Or.inl hls0)]
    simp only [g6,d1,List.any_append]
    exact r5 _ _
 . rw [h8 hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
     (Bool.rec (motive:=fun _=>Bool) (F9 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (B4 cell m60 guard ls pz next ws a pre rest [] preCut) (v5 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))) rest (a::pre) (Nat.lor preCut a.s0)) true
     (Bool.rec (motive:=fun _=>Bool) (F9 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (B4 cell m60 guard ls pz next ws a pre rest [] preCut) (v5 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))=_
    simp only [g6,d1,List.any_append,ih]
    exact K1
     (fun h=>aM cell m60 guard maxNext ls pz next ws a pre hls0 h rest [] preCut)
     (fun h=>Ef cell m60 guard maxNext ls pz next ws a pre (Or.inr h) rest [] preCut)
     (fun h1 h2=>aR cell m60 guard maxNext ls pz next ws a pre hls0 h1 h2 rest [] preCut)
theorem A5 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool)
  (hp:g0 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true) :
  i7 cell m60 guard pz next ws a b pmCut pre mid post isOr (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) =
   (h7 cell m60 guard true maxNext maxNext ls pz ws a b a.s1 b.s1 pmCut (h6 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold i7 Om h7
 have hble0:Nat.ble (Nat.sub maxNext 1) maxNext=true:=Nat.ble_eq_true_of_le (show maxNext - 1 ≤ maxNext by omega)
 have hble1:Nat.ble maxNext maxNext=true:=Nat.ble_eq_true_of_le (Nat.le_refl _)
 have hble2:Nat.ble (Nat.succ maxNext) maxNext=false:=t1 (show maxNext < maxNext+1 by omega)
 have hbeq0:Nat.beq maxNext maxNext=true:=Nat.beq_eq.mpr rfl
 have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
 simp only [g8,e7,x4,i4,K9,p6,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte,
  hble0,hble1,hble2,hbeq0,Bool.true_and,Bool.false_and,List.append_nil]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g7 cell (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        q3,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       have hr:pre.reverse++(mid.reverse++post)=h6 pre mid post:=rfl
       simp only [hr,Da]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g7 cell (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        q3,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       have hr:pre.reverse++(mid.reverse++post)=h6 pre mid post:=rfl
       simp only [hr,Da]
theorem Ed (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hf:ls=0\/a.tt=ls) :
  ∀ rem mid pmCut,v3 cell m60 guard pz next ws a pre rem mid pmCut =
   (f6 cell m60 guard true maxNext maxNext ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  have h0:=A5 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false (u7 hf)
  have h1:=A5 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true (u7 hf)
  simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (v3 cell m60 guard pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a8 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (a8 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post false tt)=_
  simp only [f6,d1,List.any_append,e7,g8,ih,h0,h1]
  exact x1 _ _ _
theorem aP (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hls:ls≠0) (ha:a.tt≠ls) (hale:a.tt ≤ ls) :
  ∀ rem mid pmCut,B2 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f6 cell m60 guard true maxNext maxNext ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (B2 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a8 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i7 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (B2 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (a8 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
    (a8 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post false tt)) (Nat.beq b.tt ls)=_
  simp only [f6,d1,List.any_append,g8,ih]
  exact K7 hls ha hale
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using A5 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false hp)
   (fun hp=>by simpa only [↓reduceIte] using A5 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true hp)
   (fun hp=>n8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
   (fun hp=>n8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true hp _)
theorem aK (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hls:ls≠0) (halt:ls < a.tt) :
  ∀ rem mid pmCut,F7 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f6 cell m60 guard true maxNext maxNext ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (F7 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a8 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (Bool.rec (motive:=fun _=>Bool) (a8 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i7 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) false (a8 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard pz next ws a b pmCut pre mid post false tt) (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=_
  simp only [f6,d1,List.any_append,g8,ih]
  exact K6 hls halt
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using A5 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false hp)
   (fun hp=>by simpa only [↓reduceIte] using A5 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true hp)
   (fun hp=>n8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
theorem bI (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) :
  ∀ rem pre preCut,By cell m60 guard ls pz next ws rem pre preCut =
   (g6 cell m60 guard true maxNext maxNext ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;unfold By
 by_cases hls0:ls=0
 . rw [Nat.beq_eq.mpr hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true (v3 cell m60 guard pz next ws a pre rest [] preCut)) rest (a::pre) (Nat.lor preCut a.s1)) true (v3 cell m60 guard pz next ws a pre rest [] preCut)=_
    rw [ih,e7,Ed cell m60 guard maxNext ls pz next ws a pre (Or.inl hls0)]
    simp only [g6,d1,List.any_append]
    exact r5 _ _
 . rw [h8 hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (F7 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (B2 cell m60 guard ls pz next ws a pre rest [] preCut) (v3 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))) rest (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (F7 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (B2 cell m60 guard ls pz next ws a pre rest [] preCut) (v3 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))=_
    simp only [g6,d1,List.any_append,ih]
    exact K1
     (fun h=>aK cell m60 guard maxNext ls pz next ws a pre hls0 h rest [] preCut)
     (fun h=>Ed cell m60 guard maxNext ls pz next ws a pre (Or.inr h) rest [] preCut)
     (fun h1 h2=>aP cell m60 guard maxNext ls pz next ws a pre hls0 h1 h2 rest [] preCut)
theorem A4 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool)
  (sz:ℕ) (hsz:Nat.succ sz=maxNext)
  (hp:g0 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true) :
  i6 cell m60 guard pz next ws a b pmCut pre mid post isOr (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) =
   (h7 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (h6 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold i6 Ol h7
 have hble0:Nat.ble (Nat.sub sz 1) maxNext=true:=Nat.ble_eq_true_of_le (show sz - 1 ≤ maxNext by omega)
 have hble1:Nat.ble sz maxNext=true:=Nat.ble_eq_true_of_le (by omega)
 have hble2:Nat.ble (Nat.succ sz) maxNext=true:=Nat.ble_eq_true_of_le (show sz+1 ≤ maxNext by omega)
 have hbeq0:Nat.beq sz maxNext=false:=h8 (by omega)
 have hbeq1:Nat.beq (Nat.succ sz) maxNext=true:=Nat.beq_eq.mpr hsz
 have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
 simp only [g8,e7,x4,i4,K9,p6,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte,
  hble0,hble1,hble2,hbeq0,hbeq1,Bool.true_and]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g7 cell (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        q3,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       have hr:pre.reverse++(mid.reverse++post)=h6 pre mid post:=rfl
       simp only [hr,Cv]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g7 cell (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        q3,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       have hr:pre.reverse++(mid.reverse++post)=h6 pre mid post:=rfl
       simp only [hr,Cv]
theorem Ec (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (sz:ℕ) (hsz:Nat.succ sz=maxNext) (hf:ls=0\/a.tt=ls) :
  ∀ rem mid pmCut,v2 cell m60 guard pz next ws a pre rem mid pmCut =
   (f6 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  have h0:=A4 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false sz hsz (u7 hf)
  have h1:=A4 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true sz hsz (u7 hf)
  simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (v2 cell m60 guard pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a8 (Nat.lor a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (a8 (Nat.land a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post false tt)=_
  simp only [f6,d1,List.any_append,e7,g8,ih,h0,h1]
  exact x1 _ _ _
theorem aO (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (sz:ℕ) (hsz:Nat.succ sz=maxNext) (hls:ls≠0) (ha:a.tt≠ls) (hale:a.tt ≤ ls) :
  ∀ rem mid pmCut,B1 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f6 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (B1 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a8 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i6 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (B1 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (a8 (Nat.lor a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
    (a8 (Nat.land a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post false tt)) (Nat.beq b.tt ls)=_
  simp only [f6,d1,List.any_append,g8,ih]
  exact K7 hls ha hale
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using A4 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false sz hsz hp)
   (fun hp=>by simpa only [↓reduceIte] using A4 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true sz hsz hp)
   (fun hp=>n8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
   (fun hp=>n8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true hp _)
theorem aJ (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (sz:ℕ) (hsz:Nat.succ sz=maxNext) (hls:ls≠0) (halt:ls < a.tt) :
  ∀ rem mid pmCut,F6 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f6 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (F6 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a8 (Nat.lor a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (Bool.rec (motive:=fun _=>Bool) (a8 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i6 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) false (a8 (Nat.land a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post false tt) (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=_
  simp only [f6,d1,List.any_append,g8,ih]
  exact K6 hls halt
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using A4 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false sz hsz hp)
   (fun hp=>by simpa only [↓reduceIte] using A4 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true sz hsz hp)
   (fun hp=>n8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
theorem bH (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) (sz:ℕ) (hsz:Nat.succ sz=maxNext) :
  ∀ rem pre preCut,Bx cell m60 guard ls pz next ws rem pre preCut =
   (g6 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;unfold Bx
 by_cases hls0:ls=0
 . rw [Nat.beq_eq.mpr hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true (v2 cell m60 guard pz next ws a pre rest [] preCut)) rest (a::pre) (Nat.lor preCut a.s1)) true (v2 cell m60 guard pz next ws a pre rest [] preCut)=_
    rw [ih,e7,Ec cell m60 guard maxNext ls pz next ws a pre sz hsz (Or.inl hls0)]
    simp only [g6,d1,List.any_append]
    exact r5 _ _
 . rw [h8 hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (F6 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (B1 cell m60 guard ls pz next ws a pre rest [] preCut) (v2 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))) rest (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (F6 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (B1 cell m60 guard ls pz next ws a pre rest [] preCut) (v2 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))=_
    simp only [g6,d1,List.any_append,ih]
    exact K1
     (fun h=>aJ cell m60 guard maxNext ls pz next ws a pre sz hsz hls0 h rest [] preCut)
     (fun h=>Ec cell m60 guard maxNext ls pz next ws a pre sz hsz (Or.inr h) rest [] preCut)
     (fun h1 h2=>aO cell m60 guard maxNext ls pz next ws a pre sz hsz hls0 h1 h2 rest [] preCut)
theorem A6 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool)
  (hlt:sz+2 ≤ maxNext)
  (hp:g0 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true) :
  i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) =
   (h7 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (h6 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold i8 On h7 h6
 have hble0:Nat.ble (Nat.sub sz 1) maxNext=true:=Nat.ble_eq_true_of_le (show sz - 1 ≤ maxNext by omega)
 have hble1:Nat.ble sz maxNext=true:=Nat.ble_eq_true_of_le (by omega)
 have hble2:Nat.ble (Nat.succ sz) maxNext=true:=Nat.ble_eq_true_of_le (show sz+1 ≤ maxNext by omega)
 have hbeq0:Nat.beq sz maxNext=false:=h8 (by omega)
 have hbeq1:Nat.beq (Nat.succ sz) maxNext=false:=h8 (show sz+1≠maxNext by omega)
 have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
 simp only [g8,e7,x4,i4,K9,p6,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte,
  hble0,hble1,hble2,hbeq0,hbeq1,Bool.true_and,Bool.false_and]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g7 cell (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        q3,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       cases Nat.beq (Nat.succ (Nat.succ sz)) maxNext <;> simp [q3]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g7 cell (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        q3,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       cases Nat.beq (Nat.succ (Nat.succ sz)) maxNext <;> simp [q3]
theorem Ee (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hlt:sz+2 ≤ maxNext) (hf:ls=0\/a.tt=ls) :
  ∀ rem mid pmCut,v4 cell m60 guard maxNext sz pz next ws a pre rem mid pmCut =
   (f6 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  have h0:=A6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false hlt (u7 hf)
  have h1:=A6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true hlt (u7 hf)
  simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (v4 cell m60 guard maxNext sz pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a8 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt)) true
   (a8 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt)=_
  simp only [f6,d1,List.any_append,e7,g8,ih,h0,h1]
  exact x1 _ _ _
theorem aQ (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hlt:sz+2 ≤ maxNext) (hls:ls≠0) (ha:a.tt≠ls) (hale:a.tt ≤ ls) :
  ∀ rem mid pmCut,B3 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
   (f6 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (B3 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a8 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (B3 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (a8 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt)) true
    (a8 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt)) (Nat.beq b.tt ls)=_
  simp only [f6,d1,List.any_append,g8,ih]
  exact K7 hls ha hale
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using A6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false hlt hp)
   (fun hp=>by simpa only [↓reduceIte] using A6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true hlt hp)
   (fun hp=>n8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
   (fun hp=>n8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true hp _)
theorem aL (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hlt:sz+2 ≤ maxNext) (hls:ls≠0) (halt:ls < a.tt) :
  ∀ rem mid pmCut,F8 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
   (f6 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (F8 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a8 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt)) true
   (Bool.rec (motive:=fun _=>Bool) (a8 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) false (a8 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt) (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=_
  simp only [f6,d1,List.any_append,g8,ih]
  exact K6 hls halt
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using A6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false hlt hp)
   (fun hp=>by simpa only [↓reduceIte] using A6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true hlt hp)
   (fun hp=>n8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
theorem bJ (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) (hlt:sz+2 ≤ maxNext) :
  ∀ rem pre preCut,Bz cell m60 guard maxNext sz ls pz next ws rem pre preCut =
   (g6 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;unfold Bz
 by_cases hls0:ls=0
 . rw [Nat.beq_eq.mpr hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true (v4 cell m60 guard maxNext sz pz next ws a pre rest [] preCut)) rest (a::pre) (Nat.lor preCut a.s1)) true (v4 cell m60 guard maxNext sz pz next ws a pre rest [] preCut)=_
    rw [ih,e7,Ee cell m60 guard maxNext sz ls pz next ws a pre hlt (Or.inl hls0)]
    simp only [g6,d1,List.any_append]
    exact r5 _ _
 . rw [h8 hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (F8 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (B3 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut) (v4 cell m60 guard maxNext sz pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))) rest (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (F8 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (B3 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut) (v4 cell m60 guard maxNext sz pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))=_
    simp only [g6,d1,List.any_append,ih]
    exact K1
     (fun h=>aL cell m60 guard maxNext sz ls pz next ws a pre hlt hls0 h rest [] preCut)
     (fun h=>Ee cell m60 guard maxNext sz ls pz next ws a pre hlt (Or.inr h) rest [] preCut)
     (fun h1 h2=>aQ cell m60 guard maxNext sz ls pz next ws a pre hlt hls0 h1 h2 rest [] preCut)
theorem Yw (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) :
  A0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (h7 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (h6 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold A0 Dv Du h7 h6
 simp only [g8,e7,x4,i4,p6,p3,Bool.false_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases g0 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g7 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          q3,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
 . cases g0 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g7 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          q3,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem Yl (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) :
  ∀ rem mid pmCut,
   K3 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (f6 cell m60 guard false maxNext sz ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (K3 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
   (A0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true)) true
   (A0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  simp only [f6,d1,List.any_append,e7,ih,Yw]
  exact x1 _ _ _
theorem Ym (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) :
  ∀ rem pre preCut,
   S8 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (g6 cell m60 guard false maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool) (S8 cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (K3 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  simp only [g6,d1,List.any_append,e7,ih,Yl]
  exact r5 _ _
theorem Zb (d:Bool):∀ ws:List J,
  B0 d ws=match ws with | []=>[] | _::tl=>b8 d tl::B0 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold B0
   simp only [ih];rfl
def Wf (m60:ℕ) (next0:ℕ->ℕ->List J->Bool)
  (a:J) (preCut0:ℕ) (pre post:List J) (tt pz0:ℕ):Bool :=
 a8 (Nat.land a.hi a.s1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (a8 (Nat.xor m60 a.lo) fun zlo =>
    a8 (Nat.xor m60 a.hi) fun zhi =>
     i3 pre post fun r=>next0 tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
   (Nat.beq (Nat.lor (Nat.lor preCut0 (e1 post)) zs0) m60)
def R3 (cell m60 guard pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (preCut0:ℕ) (pre post:List J) (tt:ℕ):Bool :=
 a8 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Wf m60 next0 a preCut0 pre post tt pz0)
    (g7 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def Cg (cell m60 guard ls pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (a8 (Nat.xor cell a.tt) fun tt =>
     Bool.rec (motive:=fun _=>Bool) false
      (R3 cell m60 guard pz next0 ws a preCut0 pre post tt)
      (n1 ls a.tt tt)))
  rem pre preCut0
def We (m60 guard:ℕ) (next0:ℕ->ℕ->List J->Bool)
  (a:J) (preCut0:ℕ) (pre post:List J) (tt pz0:ℕ):Bool :=
 a8 (Nat.land a.hi a.s1) fun zs0 =>
 a8 (Nat.lor (Nat.lor preCut0 (e1 post)) zs0) fun baseZ0 =>
  let mk:=fun (k:J->List J->Bool) =>
   a8 (Nat.xor m60 a.lo) fun zlo =>
   a8 (Nat.xor m60 a.hi) fun zhi =>
    i3 pre post fun r=>k ⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩ r
  e2
   (Bool.rec (motive:=fun _=>Bool) false
    (mk fun nw r=>next0 tt pz0 (nw::r))
    (Nat.beq baseZ0 m60))
   (a8 (Nat.sub pz0 a.c) fun pza =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>next0 tt pza (nw::a::r))
      (Nat.beq (Nat.lor baseZ0 a.s0) m60))
     (Nat.beq (Nat.land pza guard) guard))
def R2 (cell m60 guard pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (preCut0:ℕ) (pre post:List J) (tt:ℕ):Bool :=
 a8 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (We m60 guard next0 a preCut0 pre post tt pz0)
    (g7 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def R1 (cell m60 guard ls pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (a8 (Nat.xor cell a.tt) fun tt =>
     Bool.rec (motive:=fun _=>Bool) false
      (R2 cell m60 guard pz next0 ws a preCut0 pre post tt)
      (n1 ls a.tt tt)))
  rem pre preCut0
def q4 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List J) (a:J) (preCut0:ℕ) (r post:List J):List d7 :=
 let tt:=Nat.xor cell a.tt
 if !n1 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !g7 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:J:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (b8 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def m3 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List d7
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  q4 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  m3 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
lemma Xr (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List J)
  (a:J) (preCut0:ℕ) (r post:List J) (hgt:maxNext < sz) :
  q4 cell m60 guard maxNext sz ls pz ws a preCut0 r post=[]:=by
 unfold q4
 have h1:Nat.ble sz maxNext=false:=t1 (by omega)
 have h2:Nat.ble (Nat.succ sz) maxNext=false:=t1 (show maxNext < sz+1 by omega)
 simp only [h1,h2,Bool.false_and,Bool.false_eq_true,↓reduceIte,List.append_nil]
 split
 . rfl
 . split
   . rfl
   . split <;> rfl
lemma Yp (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List J) (hgt:maxNext < sz) :
  ∀ rem pre preCut0,m3 cell m60 guard maxNext sz ls pz ws rem pre preCut0=[]:=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih=>intro pre preCut0;simp [m3,Xr _ _ _ _ _ _ _ _ _ _ _ _ hgt,ih]
theorem cF (cell m60 guard maxNext ls pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J) :
  ∀ rem pre preCut0,Cg cell m60 guard ls pz next0 ws rem pre preCut0 =
   (m3 cell m60 guard maxNext maxNext ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 have hble1:Nat.ble maxNext maxNext=true:=Nat.ble_eq_true_of_le (Nat.le_refl _)
 have hble2:Nat.ble (Nat.succ maxNext) maxNext=false:=t1 (show maxNext < maxNext+1 by omega)
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool) (Cg cell m60 guard ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (a8 (Nat.xor cell a.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (R3 cell m60 guard pz next0 ws a preCut0 pre post tt) (n1 ls a.tt tt))=_
  rw [e7,ih]
  have hone:(a8 (Nat.xor cell a.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (R3 cell m60 guard pz next0 ws a preCut0 pre post tt) (n1 ls a.tt tt)) =
   (q4 cell m60 guard maxNext maxNext ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws):=by
   unfold R3 Wf q4
   simp only [g8,e7,x4,p3,hble1,hble2,Bool.true_and,Bool.false_and]
   cases n1 ls a.tt (Nat.xor cell a.tt)
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
     cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
     . simp
     . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
       cases g7 cell (Nat.xor cell a.tt) ws
       . simp
       . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
         cases Nat.beq (Nat.lor (Nat.lor preCut0 (b8 false post)) (Nat.land a.hi a.s1)) m60 <;> simp
  rw [hone];simp only [m3,List.any_append];exact r5 _ _
theorem El (cell m60 guard maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J) (hlt:sz < maxNext) :
  ∀ rem pre preCut0,R1 cell m60 guard ls pz next0 ws rem pre preCut0 =
   (m3 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 have hble1:Nat.ble sz maxNext=true:=Nat.ble_eq_true_of_le (by omega)
 have hble2:Nat.ble (Nat.succ sz) maxNext=true:=Nat.ble_eq_true_of_le (show sz+1 ≤ maxNext by omega)
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool) (R1 cell m60 guard ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (a8 (Nat.xor cell a.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (R2 cell m60 guard pz next0 ws a preCut0 pre post tt) (n1 ls a.tt tt))=_
  rw [e7,ih]
  have hone:(a8 (Nat.xor cell a.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (R2 cell m60 guard pz next0 ws a preCut0 pre post tt) (n1 ls a.tt tt)) =
   (q4 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws):=by
   unfold R2 We q4
   simp only [g8,e7,x4,i4,p3,hble1,hble2,Bool.true_and]
   cases n1 ls a.tt (Nat.xor cell a.tt)
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
     cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
     . simp
     . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
       cases g7 cell (Nat.xor cell a.tt) ws
       . simp
       . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append]
         congr 1
         . cases Nat.beq (Nat.lor (Nat.lor preCut0 (b8 false post)) (Nat.land a.hi a.s1)) m60 <;> simp
         . cases Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) guard) guard <;>
           cases Nat.beq (Nat.lor (Nat.lor (Nat.lor preCut0 (b8 false post)) (Nat.land a.hi a.s1)) a.s0) m60 <;> simp
  rw [hone];simp only [m3,List.any_append];exact r5 _ _
def S9 (cell target m60 guard:ℕ) (nk:ℕ)
  (next0:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 a8 (x6 ws) fun sz =>
  a8 (Nat.succ nk) fun maxNext =>
   e2 (n0 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (S8 cell m60 guard maxNext sz ls pz next0 ws ws [] 0)
      (P8 cell m60 guard ls pz next0 ws ws [] 0)
      (Nat.beq sz (Nat.succ maxNext)))
     (Nat.beq (e1 ws) m60))
def T5 (cell target m60 guard:ℕ) (nk:ℕ)
  (next0 next1:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 a8 (x6 ws) fun sz =>
  a8 (Nat.succ nk) fun maxNext =>
   e2 (n0 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) false
        (e2 (Bz cell m60 guard maxNext sz ls pz next1 ws ws [] 0)
           (R1 cell m60 guard ls pz next0 ws ws [] 0))
        (Nat.ble sz maxNext))
       (e2 (Bx cell m60 guard ls pz next1 ws ws [] 0)
          (R1 cell m60 guard ls pz next0 ws ws [] 0))
       (Nat.beq (Nat.succ sz) maxNext))
      (e2 (By cell m60 guard ls pz next1 ws ws [] 0)
         (Cg cell m60 guard ls pz next0 ws ws [] 0))
      (Nat.beq sz maxNext))
     (Bool.rec (motive:=fun _=>Bool) false
      (P8 cell m60 guard ls pz next0 ws ws [] 0)
      (Nat.beq (e1 ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def m9 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool) :=
 Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
  (fun _ _ ws=>n0 target ws,fun _ _ ws=>n0 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
    (fun _ _ ws=>o3 false target ngoal ws,fun _ _ ws=>o3 true target ngoal ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
      (fun _ _ ws=>r9 false cell target ngoal ws,fun _ _ ws=>r9 true cell target ngoal ws)
      (fun k2 _ =>
       Prod.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
        (fun ih0 ih1 =>
         (S9 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0,
          T5 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0 ih1))
        ih)
      k1)
    k)
def g2 (cell target ngoal m60 guard:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List J):Bool :=
 if nb then (m9 cell target ngoal m60 guard k).2 ls pz ws
 else (m9 cell target ngoal m60 guard k).1 ls pz ws
theorem Db (cell target ngoal m60 guard k:ℕ) :
  m9 cell target ngoal m60 guard (k+3) =
   (S9 cell target m60 guard (k+2)
    (m9 cell target ngoal m60 guard (k+2)).1,
    T5 cell target m60 guard (k+2)
    (m9 cell target ngoal m60 guard (k+2)).1
    (m9 cell target ngoal m60 guard (k+2)).2):=rfl
def j3 (cell m60 guard nk:ℕ) (p:Bool×d7):List (Bool×d7) :=
 let sz:=x6 p.2.ws
 let maxNext:=Nat.succ nk
 if !p.1||Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (b8 false p.2.ws) m60 then
   (g6 cell m60 guard false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (g6 cell m60 guard true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (m3 cell m60 guard maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
theorem Dz (cell target ngoal m60 guard k2:ℕ) (p:Bool×d7) :
  g2 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws =
   (n0 target p.2.ws||(j3 cell m60 guard (Nat.succ (Nat.succ k2)) p).any
    (fun q=>g2 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)):=by
 cases hnb:p.1
 . unfold g2 j3
   simp only [hnb,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,Db]
   unfold S9
   simp only [g8,i4,e7,p3,Ym]
   congr 1
   cases hc:Nat.beq (b8 false p.2.ws) m60
   . simp
   . simp only [↓reduceIte,List.any_map,Function.comp_def]
     cases hsz:Nat.beq (x6 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . simp
     . simp only [↓reduceIte];rw [Nat.beq_eq.mp hsz]
       exact Ej cell m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz
        (m9 cell target ngoal m60 guard (Nat.succ (Nat.succ k2))).1 p.2.ws p.2.ws [] 0
 . unfold g2 j3
   simp only [hnb,↓reduceIte,Bool.not_true,Bool.false_or,Db]
   unfold T5
   simp only [g8,i4,e7,p3]
   congr 1
   generalize x6 p.2.ws=sz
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
           have hgt:maxNext+1 < sz:=by have:=S6 hble;omega
           rw [Xk _ _ _ _ _ _ _ _ _ hgt,Yp _ _ _ _ _ _ _ _ (by omega)];rfl
         . simp only [↓reduceIte]
           have hle:sz ≤ maxNext:=Nat.le_of_ble_eq_true hble
           rw [bJ cell m60 guard maxNext sz p.2.ls p.2.pz _ p.2.ws (by omega),
             El cell m60 guard maxNext sz p.2.ls p.2.pz _ p.2.ws (by omega)]
       . simp only [↓reduceIte]
         have h1:Nat.succ sz=maxNext:=Nat.beq_eq.mp hsz1
         rw [bH cell m60 guard maxNext p.2.ls p.2.pz _ p.2.ws sz h1,
           El cell m60 guard maxNext sz p.2.ls p.2.pz _ p.2.ws (by omega)]
     . simp only [↓reduceIte]
       rw [Nat.beq_eq.mp hszEq]
       rw [bI cell m60 guard maxNext p.2.ls p.2.pz _ p.2.ws,
         cF cell m60 guard maxNext p.2.ls p.2.pz _ p.2.ws]
   . simp only [↓reduceIte]
     cases hc:Nat.beq (b8 false p.2.ws) m60
     . simp
     . simp only [↓reduceIte,List.any_map,Function.comp_def]
       rw [Nat.beq_eq.mp hszT]
       exact Ej cell m60 guard maxNext p.2.ls p.2.pz
        (m9 cell target ngoal m60 guard (Nat.succ (Nat.succ k2))).1 p.2.ws p.2.ws [] 0
theorem Zk (cell target ngoal m60 guard k2:ℕ) (p:Bool×d7) :
  g2 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (n0 target p.2.ws||(j3 cell m60 guard (Nat.succ (Nat.succ k2)) p).any
    (fun q=>g2 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 rw [Dz];exact id
theorem Yk (cell target ngoal m60 guard k:ℕ) (nb:Bool) (st0:d7) :
  (n0 target st0.ws||(j3 cell m60 guard (k+2) (nb,st0)).any
   (fun q=>g2 cell target ngoal m60 guard (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   g2 cell target ngoal m60 guard (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have:=Dz cell target ngoal m60 guard k (nb,st0)
 dsimp only at this;rw [this];exact id
theorem Co (cell target ngoal m60 guard k2:ℕ) (ps:List (Bool×d7))
  (hgoal:ps.all (fun p=>!n0 target p.2.ws)=true)
  (hkids:(ps.flatMap (j3 cell m60 guard (Nat.succ (Nat.succ k2)))).all
   (fun q=>!g2 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!g2 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at hgoal hkids ⊢
 intro p hp
 have hg:n0 target p.2.ws=false:=by simpa using hgoal p hp
 rw [Bool.not_eq_true']
 cases h:g2 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso
   have himp:=Zk cell target ngoal m60 guard k2 p h
   rw [hg,Bool.false_or,List.any_eq_true] at himp
   obtain ⟨q,hq,hnq⟩:=himp
   have hm:q ∈ ps.flatMap (j3 cell m60 guard (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩
   have:=hkids q hm
   simp [hnq] at this
theorem z5 (cell target ngoal m60 guard k2:ℕ) (rs:List d7)
  (hgoal:rs.all (fun s=>!n0 target s.ws)=true)
  (hkids:(rs.flatMap (fun s=>j3 cell m60 guard (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!g2 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!g2 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Co cell target ngoal m60 guard k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using hgoal)
  (by simpa [List.flatMap_map,Function.comp] using hkids)
 simpa [List.all_map,Function.comp] using h1
def d3 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def o4 (m60 guard binit k:ℕ) (l:List J):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (d3 l)) guard) guard &&
 Nat.beq (b8 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then p5 m60 l else true)
end FastEval
section Soundness
def F2 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,c3 x l ≤ 1/\(c3 x l=1->P l)
structure d0 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=n4 pairs w.tt
 hhi:w.hi=n3 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:F2 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:F2 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma q9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) :
  F2 w.c lanes.length (fun l=>d4 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ w9 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,E9]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=T6 ha1 hb1
 refine ⟨h1,fun he=>(n9 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma u0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,m7,m6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma J9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,m7,m6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma E3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,m7,m6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma aH {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d0 M pairs lanes a) (hb:d0 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  d0 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [m1,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,aD]
 . rw [ha.hhi,hb.hhi,aB]
 . refine ⟨w9 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [E9]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=T6 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [m1]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨E0 ha.hb.1,fun l hl=>?_⟩
   rw [u3]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=T0 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [m1,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma bG {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d0 M pairs lanes a) (hb:d0 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  d0 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [m8,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,bE]
 . rw [ha.hhi,hb.hhi,aS]
 . refine ⟨E0 ha.ha.1,fun l hl=>?_⟩
   rw [u3]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=T0 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [m8,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨w9 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [E9]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=T6 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [m8]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,u4 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,u4 (by rw [Nat.and_assoc,Nat.and_self])]
lemma aI {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:J}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:d0 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  d0 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,aE (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,aC (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,m7,m6]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [E7 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [E7 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Xa {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d0 M pairs lanes a) (hb:d0 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c3 (a.c&&&b.c) l ≤ c3 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,u3,E9]
 . exact Xq h1 h2 h3 h4
 . exact Xz h1 h2 h3 h4
lemma Zx (M p q a b z:ℕ) (hz:z ∈ d2 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma aG (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d5 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d5,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma A3 (M p q a b z:ℕ) (hz:z ∈ d2 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Zr (M p q a b z:ℕ) (hz:z ∈ d2 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma z6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List J} (hwf:∀ w ∈ ws,d0 M pairs lanes w)
  (h:f3 (d2 M) (d5 M) target nu zs (ws.map J.tt).toFinset) :
  b8 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [r3,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Wq (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Zx M pairs[r].1 pairs[r].2) (aG M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [E3 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d1 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [E3 (hwf w hw)] at hwr;simp [hr] at hwr
lemma S0 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List J} (hwf:∀ w ∈ ws,d0 M pairs lanes w)
  (h:f3 (d2 M) (d5 M) target 0 zs (ws.map J.tt).toFinset) :
  b8 false ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [r3,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Wr (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (A3 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [u0 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d1 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [u0 (hwf w hw)] at hwr;simp [hr] at hwr
lemma E2 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (hnd:(ws.map J.tt).Nodup)
  (hwf:∀ w ∈ ws,d0 M pairs lanes w)
  (h:f3 (d2 M) (d5 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k+1) :
  b8 false ws=2^pairs.length - 1:=by
 have hcard_le:=l8 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [r3,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=R9 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (A3 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [u0 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d1 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [u0 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Wl {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),f3 (d2 M) (d5 M) target nu zs s->s.card=zs.length ->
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
    have htcard:=l8 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w,hw,hd⟩:=R9 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (A3 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases A3 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases A3 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Zr M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
        . have hRrest:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
          have hSrest:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
          exact ⟨R',S',hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),hdisj,hcov⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=l8 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
    obtain ⟨w,hw,hd⟩:=R9 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (A3 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma K8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List J) (hwf:∀ w ∈ rest,d0 M pairs lanes w)
  (R S:Finset ℕ) (r0 sA:ℕ)
  (hR:R ⊆ (rest.map J.tt).toFinset) (hS:S ⊆ (rest.map J.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor r0 sA) (b8 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,e4,e4]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,r3,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [E3 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [E3 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(d1 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(d1 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [E3 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Wv {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List J),(ws.map J.tt).Nodup->(∀ w ∈ ws,d0 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (r0 sA:ℕ),
   R ⊆ (ws.map J.tt).toFinset->S ⊆ (ws.map J.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) ->
   z8 (2^pairs.length - 1) ws r0 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S r0 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,e4];apply Nat.eq_of_testBit_eq;intro r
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
  have hwf_r:∀ x ∈ rest,d0 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (z3 (Nat.land w.hi w.s1) (fun wA=>z3 (x5 rest) (fun suf =>
   fun r0 sA=>Bool.rec (a8 (Nat.lor r0 w.s0) (fun r1=>a8 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (e2
     (Bool.rec false (z8 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (z8 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (z8 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (z8 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 r0))))
    true (Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1))))) r0 sA=true
  simp only [Ek,g8,e7,K9]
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
     rw [e4,Nat.testBit_lor,u0 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length ≤ r->r0.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [e4,Nat.testBit_lor,f2,J9 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor r0 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [e4,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [e4,Nat.testBit_lor,u0 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),r0.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [e4,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [e4,Nat.testBit_lor,f2,J9 hwf_w];simp [hr,hu1,hu2]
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
       . right;left;rw [e4,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,e4,Nat.testBit_lor,u0 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [e4,Nat.testBit_lor,f2,J9 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=K8 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
         . left;rw [e4,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [e4,Nat.testBit_lor,u0 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,e4,Nat.testBit_lor,f2,J9 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=K8 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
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
          have hsuf:=K8 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map J.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=K8 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma R8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (hnd:(ws.map J.tt).Nodup)
  (hwf:∀ w ∈ ws,d0 M pairs lanes w)
  (h:f3 (d2 M) (d5 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k) :
  p5 (2^pairs.length - 1) ws=true:=by
 unfold p5;rw [e7,p3]
 by_cases h0:Nat.beq (b8 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=l8 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=E2 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Wl hp zs nu (ws.map J.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Wv ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma S1 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (hnd:(ws.map J.tt).Nodup)
  (h:f3 (d2 M) (d5 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length ≤ 1) :
  o3 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=J7 hnd h
  simp [o3,i4,ha]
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
     simp only [d2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [o3,i4,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [o3,i4,Bool.or_eq_true,Nat.beq_eq,f2];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [o3,i4,Bool.or_eq_true,Nat.beq_eq,e4];right;rw [h1,h2,Nat.or_comm,← he]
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
     obtain ⟨x,rfl,hx⟩:=J7 hnd hs'
     simp only [d5,Finset.mem_filter,Finset.mem_singleton] at hz
     have hae:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
     simp [o3,i4,hx,hae]
lemma Dc {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (hnd:(ws.map J.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:f3 (d2 M) (d5 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length ≤ 2) :
  r9 nb M target (M^^^target) ws=true:=by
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
 . have hr1:=S1 hnd h h1
   cases ws with
   | nil=>simp [o3] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [r9,o3] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [o3,i4,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [r9,g8,i4,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [o3] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=l8 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    have hex2:∃ isU1 isU2 s1 e8,
      isU1.toNat+isU2.toNat ≤ nb.toNat /\
      l6 (d2 M) (d5 M) isU1 (ws.map J.tt).toFinset z1 s1 /\
      l6 (d2 M) (d5 M) isU2 s1 z2 e8/\e8={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨e8,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩ | ⟨hp1,hs1,⟨e8,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩⟩
     . exact ⟨false,false,s1,e8,by simp,hs1,hs2,htl⟩
     . exact ⟨false,true,s1,e8,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,false,s1,e8,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,true,s1,e8,by cases nb <;> simp at hp1 hp2,hs1,hs2,htl⟩
    obtain ⟨isU1,isU2,s1,e8,hnu12,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩:=hex2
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
       simp only [r9,g8,i4,Bool.or_eq_true,Nat.beq_eq,f2,e4]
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
        simp only [r9,g8,i4,Bool.or_eq_true,Nat.beq_eq,f2,e4,o6]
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
        simp only [r9,g8,i4,Bool.or_eq_true,Nat.beq_eq,f2,e4,o6]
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
       simp only [r9,g8,i4,Bool.or_eq_true,Nat.beq_eq,f2,e4]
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
def d9 (ws:List J) (l:ℕ):ℕ:=(ws.map fun w=>c3 w.c l).sum
lemma Xg {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (hnd:(ws.map J.tt).Nodup) (hwf:∀ w ∈ ws,d0 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d9 ws l ≤ ((ws.map J.tt).toFinset.filter (fun t=>d4 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d9]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,d0 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(q9 hwf_w).2 l hl
  simp only [d9,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map J.tt).toFinset.filter (fun t=>d4 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:d4 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d9 at iht;omega
  . have hc0:c3 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
def l7 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List J):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  c3 pz l ≤ 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu ≤ 1 /\
   i0 (d2 M_l) (d5 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,f9 M_l av (w.tt&&&M_l)) /\
   c3 pz l+lb_l+d9 ws l=32+u+k
lemma Xs {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List J}
  (h:l7 avM_fn lanes k nu2 pz ws) (hle:nu1 ≤ nu2) :
  l7 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩
 obtain ⟨h62,u,un,av,hun,hr,hav,heq⟩:=h.2 l hl
 exact ⟨h62,u,un,av,by omega,hr,hav,heq⟩
lemma E5 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ g1 (d2 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List J}
  (hnd:(ws.map J.tt).Nodup) (hwf:∀ w ∈ ws,d0 M pairs lanes w)
  (hinv:l7 avM_fn lanes k nu pz ws)
  (htr:f3 (d2 M) (d5 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length ≤ k) :
  pz&&&g5 lanes.length=g5 lanes.length:=by
 rw [t9 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map J.tt).toFinset,f9 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Cl hsub_l ht0_l ht1_l zs nu (ws.map J.tt).toFinset av htr hav_fs
 have hb_all:=Dh hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2 ≤ u+m:=by
  by_contra hlt
  exact hno (E8 hb_all (by omega) hun)
 have hfc:=Xg hnd hwf hl
 omega
lemma Xc {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List J} {a b:J} :
  ∀ (l1 acc:List J) (accCut:ℕ) (post:List J) (c:d7),
   (c ∈ h7 cell m60 guard d maxNext sz ls pz ws a b (d1 d a) (d1 d b)
      (Nat.lor accCut (b8 d l1)) (h6 pre (l1.reverse++acc) post) post false \/
    c ∈ h7 cell m60 guard d maxNext sz ls pz ws a b (d1 d a) (d1 d b)
      (Nat.lor accCut (b8 d l1)) (h6 pre (l1.reverse++acc) post) post true) ->
   c ∈ f6 cell m60 guard d maxNext sz ls pz ws a (d1 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,f6,List.mem_append,List.reverse_nil,u8,e4,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,f6,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d1 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,i1,e4,Nat.or_assoc] using hc
lemma Xd {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List J} {a b:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (l1 post:List J) (c:d7),
   (c ∈ h7 cell m60 guard d maxNext sz ls pz ws a b (d1 d a) (d1 d b)
      (Nat.lor (Nat.lor accCut (b8 d l0)) (b8 d l1)) (h6 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ h7 cell m60 guard d maxNext sz ls pz ws a b (d1 d a) (d1 d b)
      (Nat.lor (Nat.lor accCut (b8 d l0)) (b8 d l1)) (h6 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ g6 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,g6,List.mem_append,List.reverse_nil,u8,e4,Nat.or_zero] at hc ⊢
  left;exact Xc l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,g6,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d1 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,i1,e4,Nat.or_assoc] using hc
lemma Yi {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List J} {a:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (post:List J) (c:d7),
   c ∈ q4 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut (b8 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ m3 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,m3,List.mem_append,List.reverse_nil,u8,e4,Nat.or_zero] at hc ⊢
  left;exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,m3,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut y.s0) post c
  simpa [List.reverse_cons,List.append_assoc,i1,d1,e4,Nat.or_assoc] using hc
lemma Dl {l1 l2:List J} (hp:l1.Perm l2) (l:ℕ):d9 l1 l=d9 l2 l :=
 (hp.map _).sum_eq
lemma Wp {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List J} {a b nw:J} (isOr:Bool)
  (hwf_a:d0 M pairs lanes a) (hwf_b:d0 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ d2 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:l7 avM_fn lanes (k+1) nu pz ws)
  (hge32:∀ l < lanes.length,32 ≤ c3 pz l)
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
  l7 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,c3 pz0 l ≤ 62 /\
   c3 pz0 l+c3 nw.c l=c3 pz l+c3 (a.c&&&b.c) l):=by
 have hac_bl:=q9 hwf_a
 have hbc_bl:=q9 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=E0 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact w9 (w9 hwf_a.ha.1 hwf_b.ha.1) (E0 hwf_a.hb.1)
  . exact w9 (E0 hwf_a.ha.1) (w9 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,c3 nw.c l ≤ 1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,u3,E9]
  . exact Yo h1 h2 h3 h4
  . exact Yq h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,c3 (a.c&&&b.c) l ≤ 1:=by
  intro l hl;rw [u3]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (T0 h1 h2).1
 have hadd:=Cr lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=j0 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Xa hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,c3 ((pz+(a.c&&&b.c)) - nw.c) l ≤ 62 /\
   31 ≤ c3 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c3 ((pz+(a.c&&&b.c)) - nw.c) l+c3 nw.c l=c3 pz l+c3 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1
  have h32:=hge32 l hl
  have hcz:=hzc_le1 l hl
  have hle_cz:c3 (a.c&&&b.c) l ≤ c3 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu ≤ 1 /\
    i0 (d2 M_l) (d5 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),f9 M_l av' (w.tt&&&M_l)) /\
    c3 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d9 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d9 ws l=c3 a.c l+c3 b.c l+d9 r l:=by
   rw [Dl hperm l];simp only [d9,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d9 (nw::r) l=c3 nw.c l+d9 r l:=by
   simp only [d9,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:c3 a.c l=0/\c3 b.c l=0
  . rcases Cy av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,hun,Cu hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:c3 (a.c&&&b.c) l=0:=by rw [u3,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,hun,Cw hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:c3 (a.c&&&b.c) l=0:=by rw [u3,hboth0.1,hboth0.2];rfl
        omega
  . have hone:c3 a.c l=1\/c3 b.c l=1:=by omega
    have hz_in:f9 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (n9 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [m1,h0];left;simp
         . rw [m8,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [m1,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [m8,h1,Nat.or_comm,u4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (n9 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [m1,h0];left;simp
         . rw [m8,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [m1,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [m8,h1,u4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,hun,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Yn hca1 hcb1).2 hone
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
   have hsc:d9 (nw::b::r) l=c3 b.c l+d9 (nw::r) l:=by
    simp only [d9,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=j0 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d9 (nw::a::r) l=c3 a.c l+d9 (nw::r) l:=by
    simp only [d9,List.map_cons,List.sum_cons];omega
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
   have hsc:d9 (nw::a::b::r) l=c3 a.c l+c3 b.c l+d9 (nw::r) l:=by
    simp only [d9,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Ww {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List J} {a nw:J}
  (hwf_a:d0 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d5 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:l7 avM_fn lanes (k+1) 1 pz ws)
  (hge32:∀ l < lanes.length,32 ≤ c3 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  l7 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,c3 pz0 l ≤ 62/\c3 pz0 l=c3 pz l - c3 a.c l):=by
 have hac_bl:=q9 hwf_a
 have hsub0:=j0 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 ≤ 1 /\
    i0 (d2 M_l) (d5 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),f9 M_l av' (w.tt&&&M_l)) /\
    c3 (pz - a.c) l+lb_l+d9 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d9 ws l=c3 a.c l+d9 r l:=by
   rw [Dl hperm l];simp only [d9,List.map_cons,List.sum_cons]
  have hsum_nwr:d9 (nw::r) l=c3 a.c l+d9 r l:=by
   simp only [d9,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:c3 a.c l=0
  . rcases Cz (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Cu hr_av,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Cx hr_av ha' hz',?_,by omega⟩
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
  . have hca1':c3 a.c l=1:=by omega
    have hz_in:f9 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,E7 (hL_sub _ hmem)]
     rcases (n9 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
   have hsc:d9 (nw::a::r) l=c3 a.c l+d9 (nw::r) l:=by
    simp only [d9,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Zd {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ g1 (d2 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (hnd:(ws.map J.tt).Nodup) (hwf:∀ w ∈ ws,d0 M pairs lanes w)
  (hinv:l7 avM_fn lanes (k+3) nb.toNat pz ws)
  (hpor:i2 (d2 M) (d5 M) target nb.toNat ls zs (ws.map J.tt).toFinset)
  (hle:zs.length ≤ k+3) (hng:ws.map J.tt≠[target]) :
  ∃ (c:d7) (nb':Bool),
   (if !nb||Nat.beq ws.length (k+4) then
     b8 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ g6 M (2^pairs.length - 1) (g5 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ g6 M (2^pairs.length - 1) (g5 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ m3 M (2^pairs.length - 1) (g5 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length ≤ k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d0 M pairs lanes w) /\
    l7 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    i2 (d2 M) (d5 M) target nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have htr:=j1 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=J7 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=g5 lanes.length
  have hge32:∀ l < lanes.length,32 ≤ c3 pz l :=
   (t9 lanes.length pz hinv.1).mp (E5 hL_ok hnd hwf hinv htr hle)
  have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at hle;omega
  have hmem_chk:∀ (nu_c:ℕ) (rest:Finset ℕ) (htl_tr:f3 (d2 M) (d5 M) target nu_c zs' (insert z rest))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List J),
    (cws.map J.tt).Nodup->(∀ w ∈ cws,d0 M pairs lanes w) ->
    (cws.map J.tt).toFinset=insert z rest ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ p6 m60 chkT chkS cls cpz cws:=by
   intro nu_c rest htl_tr chkT chkS cls cpz cws hnc hwfc hfc hT hS
   unfold p6;cases chkT
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=R8 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=E2 hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases hpor with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
            ⟨hpos,⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩⟩
  . have htl_tr:=j1 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htr_card:=l8 htl_tr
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
      z ∈ d2 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      i2 (d2 M) (d5 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List J,(cws.map J.tt).Nodup->(∀ w ∈ cws,d0 M pairs lanes w) ->
       (cws.map J.tt).toFinset=insert z rest->b8 d cws=m60) ->
      ∃ c ∈ g6 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length ≤ k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d0 M pairs lanes w) /\
        l7 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        i2 (d2 M) (d5 M) target nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 post hnu_le hws hset hz' hpor_ab htl_por_out hcut_c
     have htl_tr_out:=j1 htl_por_out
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
     have hwf_a:d0 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:d0 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:g7 M z ws=true :=
      Dj hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:g0 ls a.tt b.tt z=true:=x2 ls a.tt b.tt z hpor_ab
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
     have hwf_nw:d0 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact aH hwf_a hwf_b
      . subst hz_eq;exact bG hwf_a hwf_b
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
     have hli:=Wp (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm (Xs hinv hnu_le) hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map J.tt).Nodup/\(∀ w ∈ cws,d0 M pairs lanes w) /\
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
     have hstep_inv':l7 avM_fn lanes (k+2) nu_out cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=E5 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr_out) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [t9 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(t9 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hsub_le:c3 cpz l ≤ c3 pz0 l:=by
       rw [hcpz_eq]
       have hac_bl:=q9 hwf_a;have hbc_bl:=q9 hwf_b
       have h31:∀ j < lanes.length,31 ≤ c3 pz0 j:=by
        intro j hj
        have hq:c3 pz0 j+c3 nw.c j=c3 pz j+c3 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=hge32 j hj
        have:=(q9 hwf_nw).2 j hj |>.1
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
     have hcut:b8 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (b8 d l0)) (b8 d l1)) (b8 d post)=b8 d r:=by
      simp [r,x0,Nat.or_assoc]
     have hbin:⟨z,cpz,cws⟩ ∈ h7 M m60 gd d (k+3) ws.length ls pz ws a b (d1 d a) (d1 d b)
       (Nat.lor (Nat.lor 0 (b8 d l0)) (b8 d l1)) r post isOr:=by
      unfold h7
      have hpor':g0 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [f2,e4,← hz_eq] using hpor_b
      have hfr':g7 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [f2,e4,← hz_eq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
      have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b8 d l0)) (b8 d l1)) (b8 d post)) (if d then zs1 else zs0) =
        d1 d nw|||b8 d r:=by
       rw [hbase_cut,e4,Nat.or_comm];cases d <;> rfl
      have hnw_eq:(⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
        if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
        if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
        Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
        Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
        if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
        if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
        Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩:J)=nw:=by
       cases isOr <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,za,zb,zc,f2,e4,o6]
      have hz_if:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       cases isOr <;> simp [hz_eq]
      have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))=pz0:=by
       cases isOr <;> rfl
      simp only [hpz0_if,hcond_pz0,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b8 d l0)) (b8 d l1)) (b8 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        d1 d nw|||b8 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,f2,e4,o6] using hbase_eq
      rw [hnw_eq,hz_if,hbase_if]
      simp only [List.mem_append]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
      . subst hcws_eq;subst hcpz_eq
        left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (d1 d nw|||b8 d r) m60=true:=by simpa [Nat.beq_eq,i1] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d1 d nw|||b8 d r) (d1 d b)) m60=true:=by
         rw [Nat.beq_eq,e4,← hcut,i1,i1]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d1 d nw).testBit i <;> cases (b8 d r).testBit i <;> cases (d1 d b).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d1 d nw|||b8 d r) (d1 d a)) m60=true:=by
         rw [Nat.beq_eq,e4,← hcut,i1,i1]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d1 d nw).testBit i <;> cases (b8 d r).testBit i <;> cases (d1 d a).testBit i <;> rfl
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
     have hmem_out:⟨z,cpz,cws⟩ ∈ g6 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ g6 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Xd l0 [] 0 l1 post ⟨z,cpz,cws⟩
       have hrEq:h6 (l0.reverse++[]) l1.reverse post=r:=by simp [h6,r]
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
         | false=>exact S0 hp hwf htr
         | true=>simp at hnb0
       . exact E2 hp hnd hwf htr hle (Nat.beq_eq.mp htight)
      have htl_por0:i2 (d2 M) (d5 M) target 0 z zs' (insert z rest):=by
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
         exact Wy htl_por hclen
      have hcut_child:∀ (cws:List J),(cws.map J.tt).Nodup->(∀ w ∈ cws,d0 M pairs lanes w) ->
        (cws.map J.tt).toFinset=insert z rest->b8 false cws=m60:=fun cws _ hwfc hfc =>
       S0 hp hwfc (hfc ▸ j1 htl_por0)
      obtain ⟨l0,l1,post,hws | hws⟩:=Dy hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws hs hz hpor_pair htl_por0 hcut_child
        exact ⟨c,false,by simp [hmono,hcut_ws,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws (by rw [hs,Finset.pair_comm]) (Dw M wa.tt wb.tt ▸ hz) (by tauto) htl_por0 hcut_child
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
      obtain ⟨l0,l1,post,hws | hws⟩:=Dy hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws hs hz hpor_pair htl_por (fun _ _ hwfc hfc=>z6 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws (by rw [hs,Finset.pair_comm]) (Dw M wa.tt wb.tt ▸ hz) (by tauto) htl_por (fun _ _ hwfc hfc=>z6 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at hpos
    | true =>
     have htl_por0:i2 (d2 M) (d5 M) target 0 z zs' (insert z rest):=by simpa using htl_por
     have htl_tr0:=j1 htl_por0
     have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
     have htr_card:=l8 htl_tr0
     rw [Finset.card_insert_of_notMem hzr] at htr_card
     have ha_mem:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
     have hz_props:=Finset.mem_filter.mp hz
     have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
     have hws_le:ws.length ≤ k+3:=by
      rw [← List.length_map J.tt,← List.toFinset_card_of_nodup hnd,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have hfr:g7 M z ws=true :=
      Dj hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_u:n1 ls a.tt z=true:=Zt ls a.tt z (by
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
     have hwf_a:d0 M pairs lanes a:=hwf a ha_in
     have hwf_r:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     let nw:J:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
     have hwf_nw:d0 M pairs lanes nw:=by
      subst hzeq
      exact aI (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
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
     have hli:=Ww (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
     have hwfc:∀ w ∈ cws,d0 M pairs lanes w:=by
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
     have hcpz_gd:cpz&&&gd=gd:=E5 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr0) hle'
     have hpz0_gd:(pz - a.c)&&&gd=gd:=by
      rw [t9 lanes.length (pz - a.c) hpz0_lt]
      intro l hl
      have h32c:=(t9 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
      cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=q9 hwf_a
        have hsa:=j0 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have hcut0:b8 false cws=m60:=S0 hp hwfc (hfc ▸ htl_tr0)
     have hbase_cut:Nat.lor (Nat.lor 0 (b8 false l0)) (b8 false post)=b8 false r:=by
      simp [r,x0]
     have hun:⟨z,cpz,cws⟩ ∈ q4 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (b8 false l0)) r post:=by
      unfold q4
      have hpor':n1 ls a.tt (Nat.xor M a.tt)=true:=by simpa [o6,← hzeq] using hpor_u
      have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hfr':g7 M (Nat.xor M a.tt) ws=true:=by simpa [o6,← hzeq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
      have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,
        a.b,a.a,a.c⟩:J)=nw:=by
       simp [nw,hzeq,f2,o6]
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (b8 false l0)) (b8 false post)) (Nat.land a.hi a.s1) =
        d1 false nw|||b8 false r:=by
       rw [hbase_cut,e4,Nat.or_comm];rfl
      rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
      cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
      . left
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
        have hcut_b:Nat.beq (d1 false nw|||b8 false r) m60=true:=by simpa [Nat.beq_eq,i1] using hcut0
        simp [hle_b,hcut_b]
      . right
        have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d1 false nw|||b8 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,e4,← hcut0,i1,i1]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         change ((d1 false nw).testBit i||(b8 false r).testBit i||(d1 false a).testBit i) =
             ((d1 false nw).testBit i||((d1 false a).testBit i||(b8 false r).testBit i))
         cases (d1 false nw).testBit i <;> cases (b8 false r).testBit i <;> cases (d1 false a).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have hmem_un:⟨z,cpz,cws⟩ ∈ m3 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ m3 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply Yi l0 [] 0 post ⟨z,cpz,cws⟩
       simpa [r] using hun
      rwa [← hws] at htmp
     have hne_cap:Nat.beq ws.length (k+4)=false:=by
      cases hb:Nat.beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [hne_cap,hmem_un,m60,gd],zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por0⟩
theorem Df {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ g1 (d2 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d0 M pairs lanes w) ->
   l7 avM_fn lanes k nb.toNat pz ws ->
   i2 (d2 M) (d5 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length ≤ k ->
   g2 M target (M^^^target) (2^pairs.length - 1) (g5 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=J7 hnd hpor
  cases nb <;> simp [g2,m9,Ds,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . unfold g2 m9;simp only [Bool.false_eq_true,↓reduceIte];exact S1 hnd (j1 hpor) hle
   . unfold g2 m9;simp only [↓reduceIte];exact S1 hnd (j1 hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . unfold g2 m9;simp only [Bool.false_eq_true,↓reduceIte];exact Dc hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (j1 hpor) hle
    . unfold g2 m9;simp only [↓reduceIte];exact Dc hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (j1 hpor) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    apply Yk M target (M^^^target) (2^pairs.length - 1) (g5 lanes.length) k nb ⟨ls,pz,ws⟩
    rw [Bool.or_eq_true]
    by_cases hg:ws.map J.tt=[target]
    . left;simp [Ds,hg]
    . right
      obtain ⟨c,nb',hmem,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Zd hp hL_ok hnd hwf hinv hpor hle hg
      unfold j3
      simp only [bD]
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
def r6 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*r6 tt rest
def r7 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*r7 tt rest
lemma Xl (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  F2 (r6 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [r6],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold r6
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m0];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*r6 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,f2] using he
    | succ l =>
     rw [l9]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*r6 tt rest)/64 =
       r6 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Xm (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  F2 (r7 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [r7],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold r7
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m0];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*r7 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,f2] using he
    | succ l =>
     rw [l9]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*r7 tt rest)/64 =
       r7 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma F1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (hwf:∀ w ∈ ws,d0 M pairs lanes w) (hlen:ws.length ≤ 63) :
  d3 ws < 64^lanes.length /\
  ∀ l < lanes.length,c3 (d3 ws) l=d9 ws l/\d9 ws l ≤ ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [d3,d9,K5],by simp [d9]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,d0 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=q9 hwf_w
  have hadd:=Cr lanes.length w.c (d3 rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change c3 (w.c+d3 rest) l=c3 w.c l+d9 rest l /\
   c3 w.c l+d9 rest l ≤ rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def e9:ℕ:=36
def a7:ℕ:=68719476735
def d8:ℕ:=11026188092
lemma Zs:a7=2^e9 - 1:=by decide +kernel
lemma u6 (r:ℕ):a7.testBit r=decide (r < e9):=by
 rw [Zs,Nat.testBit_two_pow_sub_one]
def Ea:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def cE (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def t0:List (List Bool):=Ea.map cE
def X:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Bw (M:ℕ):Finset ℕ:=(X.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def a6 (M k:ℕ):Prop:=¬ g1 (d2 M) (d5 M) (d8&&&M) k 1 (Bw M)
def A9 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (n4 pairs w.tt)&&Nat.beq w.hi (n3 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (r6 w.tt lanes)&&Nat.beq w.b (r7 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def D2 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=n4 pairs w
 let hi:=n3 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=r6 w lanes
 let b:=r7 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def o1:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then o1 xs acc else o1 xs (x::acc)
lemma K4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (h:A9 M pairs lanes w=true):d0 M pairs lanes w:=by
 unfold A9 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,f2,e4,o6] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Xl w.tt lanes
 . rw [hb];exact Xm w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def d6 (J:List (List Bool)) (i:ℕ):ℕ:=t6 (J.map fun w=>w.getD i false)
theorem Yr (J:List (List Bool)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases J[r]? <;> simp
theorem p0 (J:List (List Bool)) (i r:ℕ) :
  (d6 J i).testBit r=(J.getD r []).getD i false:=by
 rw [d6,S7,Yr]
theorem T4 {J:List (List Bool)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem T3 {J:List (List Bool)} {r:ℕ} (h:J.length ≤ r):J.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Yt {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Ys {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Do (J:List (List Bool)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < J.length
 . simp [h]
 . simp [h]
theorem T8 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):d6 (J.map (fun w=>step w g)) i=d6 J i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [p0,p0,Do]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];rw [Yt (by rw [hl _ (T4 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [T3 (Nat.le_of_not_lt h)]
theorem Zf {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L ≤ i):d6 J i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [p0,Nat.zero_testBit]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (T4 h)];exact hi)
 . rw [T3 (Nat.le_of_not_lt h)];rfl
theorem Zw {J:List (List Bool)} (hN:J.length=e9) (i r:ℕ) (hr:e9 ≤ r) :
  (d6 J i).testBit r=false:=by
 rw [p0,T3 (by omega)];rfl
lemma Dx {x:ℕ} (hx:∀ r,e9 ≤ r->x.testBit r=false):x&&&a7=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,u6]
 by_cases h:r < e9 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Eb {x:ℕ} (hx:∀ r,e9 ≤ r->x.testBit r=false):x|||a7=a7:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,u6]
 by_cases h:r < e9 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def T9 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2
theorem r8 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=e9) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < e9->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (e9 ≤ r->z.testBit r=false)) :
  d6 (J.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [p0,Do]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte]
   have:=Ys (w:=J.getD r []) (g:=g)
   rw [hl _ (T4 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Eh:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def p4 (gs:List Gate):ℕ :=
 (gs.filter fun g=>Eh g.op).length
lemma Wn (C:Circuit):p4 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold p4 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 cases g.op <;> rfl
theorem Zh {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=e9) (av:Finset ℕ) (hinv:∀ i,f9 a7 av (d6 J i))
  (g:Gate) (hg:T9 g) :
  ∃ z,(f9 a7 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ d2 a7 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ d5 a7 a)) /\
   d6 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Zw hN
 have hmk:∀ r,e9 ≤ r->a7.testBit r=false:=fun r hr=>by rw [u6];simp;omega
 have hmk':∀ r,r < e9->a7.testBit r=true:=fun r hr=>by rw [u6];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨a7,Or.inl (Or.inr (Or.inl rfl)),r8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),r8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨a7,Or.inl (Or.inr (Or.inl rfl)),r8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d6 J i,Or.inl (hinv i),r8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [p0,GateOp.eval],hi i r⟩
  . refine ⟨d6 J i,Or.inl (hinv i),r8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [p0,GateOp.eval],hi i r⟩
  . refine ⟨a7^^^d6 J i,?_,r8 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:a7^^^d6 J i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:a7^^^d6 J i=a7
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,d6 J i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,p0,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d6 J i&&&d6 J j,?_,r8 hl hN _ _ ?_⟩
    . by_cases hz0:d6 J i&&&d6 J j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d6 J i&&&d6 J j=a7
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,Dx (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,Dx (hi i)];exact hinv i
            . by_cases he:d6 J i=d6 J j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [p0,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨d6 J i|||d6 J j,?_,r8 hl hN _ _ ?_⟩
    . by_cases hz0:d6 J i|||d6 J j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d6 J i|||d6 J j=a7
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,Eb (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,Eb (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:d6 J i=d6 J j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [p0,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨a7^^^d6 J i,?_,r8 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:a7^^^d6 J i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:a7^^^d6 J i=a7
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,d6 J i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,p0,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def F3 (gs:List Gate) (J:List (List Bool)):List (List Bool) :=
 gs.foldl (fun J g=>J.map (fun w=>step w g)) J
theorem Zl (gs:List Gate) :
  ∀ J,F3 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp [F3]
 | cons g gs ih=>intro J;show F3 gs (J.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Zm (gs:List Gate) (hg:∀ g ∈ gs,T9 g)
  (ht0:d8≠0) (ht1:d8≠a7) :
  ∀ (L:ℕ) (J:List (List Bool)) (av:Finset ℕ),(∀ w ∈ J,w.length=L)->J.length=e9 ->
   (∀ i,f9 a7 av (d6 J i))->∀ o,d6 (F3 gs J) o=d8 ->
   g1 (d2 a7) (d5 a7) d8 gs.length (p4 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Zh hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 hw0]
  have hN':(J.map (fun w=>step w g)).length=e9:=by simp [hN]
  have hnc_le:p4 gs ≤ p4 (g::gs):=by
   unfold p4;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hnot,a,ha,hz⟩
  . have hinv':∀ i,f9 a7 av (d6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [T8 hl g hi];exact hinv i
    exact Or.inl (w8 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) hnc_le)
  . have hinv':∀ i,f9 a7 (insert z av) (d6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [T8 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     w8 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) hnc_le⟩)
  . have hinv':∀ i,f9 a7 (insert z av) (d6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [T8 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:p4 (g::gs)=p4 gs+1:=by
     unfold p4;rw [List.filter_cons,if_pos (by simp [Eh,hnot])];simp
    have hsub:p4 (g::gs) - 1=p4 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     hsub.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma bK:t0.length=e9:=by decide +kernel
lemma Eg:∀ w ∈ t0,w.length=12:=by decide +kernel
lemma E4:d8≠0/\d8≠a7/\d8&&&a7=d8:=by decide +kernel
lemma aA:(List.range 12).all (fun i =>
 let x:=d6 t0 i
 Nat.beq x 0||Nat.beq x a7||(X.map (fun u=>Nat.land u a7)).contains x)=true:=by decide +kernel
lemma Zz:t6 (Ea.map (fun p=>(11026188092:ℕ).testBit (6*p.1.val+p.2.val)))=d8:=by decide +kernel
def u5 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Xw (i j w k:Nat) :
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
def S4:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (S4 xs)
theorem E1 (xs:List (Nat×Nat)) (w k:Nat) :
  (h9 xs w).testBit k=w.testBit (S4 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Xw i j _ k).trans (ih _)
theorem Xu (xs:List (Nat×Nat)):Function.Injective (h9 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(S4 xs).surjective k
 simpa only [E1] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Xt (xs:List (Nat×Nat)) (a b:Nat) :
  h9 xs (a&&&b)=h9 xs a&&&h9 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [E1,Nat.testBit_land]
theorem Yc (xs:List (Nat×Nat)) (a b:Nat) :
  h9 xs (a|||b)=h9 xs a|||h9 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [E1,Nat.testBit_lor]
theorem Xv (xs:List (Nat×Nat)) (a b:Nat) :
  h9 xs (a^^^b)=h9 xs a^^^h9 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [E1,Nat.testBit_xor]
theorem Xn (xs:List (Nat×Nat)):h9 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [E1]
theorem Wz (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  g1 (d2 m) (d5 m) g k nu s ->
  g1 (d2 (h9 xs m)) (d5 (h9 xs m))
   (h9 xs g) k nu (s.image (h9 xs)):=by
 let f:=h9 xs
 have fi:Function.Injective f:=Xu xs
 have z0:f 0=0:=Xn xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Xt xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Yc xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hpos,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Xv xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def g9 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def N (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ g1 (d2 M) (d5 M) (d8&&&M) k 1 (g9 M A)
def u9:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::u9 xs (am/2) else u9 xs (am/2)
def B (am:ℕ):List ℕ:=u9 X am
theorem Xp {M k:ℕ} (h:a6 M k):N M X k:=h
theorem Dd {M k:ℕ} (h:N M X k):a6 M k:=h
theorem Zp {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):g9 M A ⊆ g9 M A':=by
 intro x hx
 simp only [g9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem Cq {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':N M A' k):N M A k :=
 fun hb=>h' (z7 hb (Zp h))
theorem Xe {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':N M A' k):N M A k :=
 Cq (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem K2 (L:List ℕ):∀ (am a:ℕ),a ∈ u9 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [u9] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [u9] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Wo (am:ℕ) {M k:ℕ} (h:a6 M k):N M (B am) k :=
 Cq (fun a ha=>K2 X am a ha) h
def Y (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K->S ⊆ g9 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ i2 (d2 M) (d5 M) (d8&&&M) 1 0 zs S
theorem R5 {M K:ℕ} {A:List ℕ} (h:Y M A K []) :
  N M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Ya hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem Yj (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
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
def F4 (M:ℕ) (req:List ℕ) (l:List J):Bool :=
 req.all (fun r=>(l.map J.tt).contains (Nat.land r M))
def f8 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List J :=
 let pairs:=o2 M target (List.range e9)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (o1 raw []).map (D2 pairs lanes)
def r4 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List J)
  (A:List ℕ):Bool :=
 let pairs:=o2 M target (List.range e9)
 Nat.beq (Nat.land M a7) M &&
 Nat.beq target (Nat.land d8 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g5 lanes.length) &&
 Nat.beq binit (h5 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land d8 p.1) 0&&!Nat.beq (Nat.land d8 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K)) &&
 decide (inpw.map J.tt).Nodup &&
 inpw.all (A9 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map J.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def a2 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=o2 M target (List.range e9)
 Nat.beq (Nat.land M a7) M &&
 Nat.beq target (Nat.land d8 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g5 lanes.length) &&
 Nat.beq binit (h5 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land d8 p.1) 0&&!Nat.beq (Nat.land d8 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K))
theorem Yf (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List J)
  (A:List ℕ) :
  r4 M target ngoal m60 guard binit K lanes inpw A =
   (a2 M target ngoal m60 guard binit K lanes &&
   decide (inpw.map J.tt).Nodup &&
   inpw.all (A9 M (o2 M target (List.range e9)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map J.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem Dn:∀ (xs acc:List ℕ) (y:ℕ),y ∈ o1 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [o1]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [o1,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [o1,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Yg:∀ (xs acc:List ℕ),acc.Nodup->(o1 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [o1];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [o1,if_pos hc];exact ih acc h
  . rw [o1,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem cC (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(D2 pairs lanes w).tt=w:=rfl
theorem Zj (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (D2 pairs lanes)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,cC]
theorem Dt (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (f8 M target lanes A).map J.tt =
   o1 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Zj _ _ _
theorem Zg {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  A9 M pairs lanes (D2 pairs lanes y)=true:=by
 unfold A9 D2
 simp only [hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem Dp {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:J}
  (hw:w ∈ f8 M target lanes A) :
  ∃ x ∈ A,w=D2 (o2 M target (List.range e9)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [f8,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(Dn _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem K0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a2 M target ngoal m60 guard binit K lanes=true) :
  r4 M target ngoal m60 guard binit K lanes (f8 M target lanes A) A=true:=by
 rw [Yf,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Dt];exact Yg _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=Dp hw
   exact Zg (by rw [f2,f2,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((f8 M target lanes A).map J.tt).contains (Nat.land x M))=true
   rw [Dt]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (Dn _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=Dp hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Zq ha hl
theorem Wt {M k1 k2:ℕ} {A:List ℕ} (hle:k1 ≤ k2)
  (h:N M A k2):N M A k1 :=
 fun hb=>h (E8 hb hle (le_refl 1))
theorem Xo {M K:ℕ} {A req req':List ℕ}
  (hsub:req'.all (fun r=>req.contains r)=true) (h:Y M A K req'):Y M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp hsub r hr))) hpor
theorem Wj {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K) :
  Y M A K req:=by
 intro zs S hle hS _ hpor
 exact h (z7 (E8 (Cm (j1 hpor)) hle (le_refl 1)) hS)
theorem Dm {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A req:List ℕ}
  (hchk:r4 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>F4 M req l&&o4 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length ≤ K->¬ i2 (d2 M) (d5 M) target 1 0 zs (l.map J.tt).toFinset) :
  Y M A K req:=by
 unfold r4 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f2,o6,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=o2 M target (List.range e9)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=S5 M target (List.range e9)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ g1 (d2 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (g9 p.1 A):=by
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
 have hl_nd:(l.map J.tt).Nodup:=by
  have hsubl:(l.map J.tt).Sublist (inpw.map J.tt):=List.Sublist.map J.tt List.filter_sublist
  exact hnd_inpw.sublist hsubl
 have hwf_l:∀ w ∈ l,d0 M pairs lanes w:=fun w hw =>
  K4 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map J.tt).toFinset=S:=by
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
 have hpor':i2 (d2 M) (d5 M) target 1 0 zs (l.map J.tt).toFinset:=hl_fs ▸ hpor
 have htr':=j1 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=l8 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=J8 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=F1 hwf_l (by omega)
 have hsub_bi:=j0 lanes.length (h5 K lanes) (d3 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:l7 (fun M'=>g9 M' A) lanes K 1 (binit - d3 l) l:=by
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
 have hgd_l:(binit - d3 l)&&&guard=guard:=by
  rw [hguard]
  exact E5 (avM_fn:=fun M'=>g9 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=z6 hpairs hwf_l htr'
    rw [hl,u8] at h1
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
         rw [Nat.testBit_land,u6] at this;simp [hb'] at this;exact this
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
         rw [Nat.testBit_land,u6] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,S2,F0,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:o4 m60 guard binit K l=true:=by
  unfold o4
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,f2]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact z6 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact E2 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact R8 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:F4 M req l=true:=by
  simp only [F4,List.all_eq_true,f2,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>F4 M req l&&o4 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
theorem Cp {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A:List ℕ}
  (hchk:r4 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hSingle:o4 m60 guard binit K inpw=true ->
   !g2 M target ngoal m60 guard K true 0 (Nat.sub binit (d3 inpw)) inpw=true) :
  Y M A K A:=by
 unfold r4 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f2,o6,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=o2 M target (List.range e9)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=S5 M target (List.range e9)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ g1 (d2 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (g9 p.1 A):=by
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
 have hwf_l:∀ w ∈ inpw,d0 M pairs lanes w:=fun w hw=>K4 (hwf_inpw w hw)
 have hl_fs:(inpw.map J.tt).toFinset=S:=by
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
 have hpor':i2 (d2 M) (d5 M) target 1 0 zs (inpw.map J.tt).toFinset:=hl_fs ▸ hpor
 have htr':=j1 hpor'
 have hcard_l:inpw.length ≤ K+1:=by
  have:=l8 htr'
  rw [List.toFinset_card_of_nodup hnd_inpw,List.length_map] at this;omega
 have hbi:=J8 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=F1 hwf_l (by omega)
 have hsub_bi:=j0 lanes.length (h5 K lanes) (d3 inpw) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:l7 (fun M'=>g9 M' A) lanes K 1 (binit - d3 inpw) inpw:=by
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
 have hgd_l:(binit - d3 inpw)&&&guard=guard:=by
  rw [hguard]
  exact E5 (avM_fn:=fun M'=>g9 M' A) hL_props hnd_inpw hwf_l hinv_l htr' hzs_le
 have hne:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=z6 hpairs hwf_l htr'
    rw [hl,u8] at h1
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
         rw [Nat.testBit_land,u6] at this;simp [hb'] at this;exact this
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
         rw [Nat.testBit_land,u6] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,S2,F0,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:o4 m60 guard binit K inpw=true:=by
  unfold o4
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,f2]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq inpw.length (K+1)
    . simp only [Bool.not_false];exact z6 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact E2 hpairs hnd_inpw hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact R8 hpairs hnd_inpw hwf_l htr' hzs_le h
    . rfl
 have h1:=Df (avM_fn:=fun M'=>g9 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - d3 inpw) zs inpw hnd_inpw hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=hSingle hok
 change !g2 M target ngoal m60 guard K true 0 (binit - d3 inpw) inpw=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem Ws {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a2 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hKill:!o4 m60 guard binit K (f8 M target lanes A)=true) :
  Y M A K A :=
 Cp (K0 hchk) hL (fun h=>by rw [h] at hKill;exact Bool.noConfusion hKill)
theorem t8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a2 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hRoot:([⟨0,Nat.sub binit (d3 (f8 M target lanes A)),f8 M target lanes A⟩]:List d7).all
   (fun s=>!g2 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K A :=
 Cp (K0 hchk) hL (fun _=>by simpa using hRoot)
theorem Xb {K m:ℕ}
  (hprop:X.all (fun x=>(Nat.land x a7==x)&&(x != 0)&&(x != a7))=true)
  (h:Y a7 (B m) K (B m)) (zs:List ℕ) (hk:zs.length ≤ K) :
  ¬ i2 (d2 a7) (d5 a7) d8 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a7=x/\x≠0/\x≠a7:=by
  have hp:=List.all_eq_true.mp hprop x (K2 X m x hx)
  simpa [Bool.and_eq_true,f2,and_assoc] using hp
 have ht:d8&&&a7=d8:=E4.2.2
 rw [← ht]
 apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
theorem a1 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':N M A' k):N M A k:=Xe h h'
theorem Z (am:ℕ) {M k:ℕ} (h:a6 M k):N M (B am) k:=Wo am h
theorem Cf {M k1 k2:ℕ} {A:List ℕ} (hle:k1 ≤ k2) (h:N M A k2):N M A k1:=Wt hle h
theorem a5 {M k:ℕ} (h:a6 M k):N M X k:=h
theorem b2 {M k:ℕ} (h:N M X k):a6 M k:=h
theorem b5 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:Y M A' K req) (h2:Y M A K (w::req)):Y M A K req:=Yj w hA h1 h2
theorem b4 {M K:ℕ} {A req req':List ℕ} (hsub:req'.all (fun r=>req.contains r)=true) (h:Y M A K req'):Y M A K req:=Xo hsub h
theorem f7 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K):Y M A K req:=Wj req h
theorem f5 {M K:ℕ} {A:List ℕ} (h:Y M A K []):N M A K:=R5 h
theorem g3 {a b:Bool} (h:(a&&b)=true):a=true:=(Bool.and_eq_true a b ▸ h).1
theorem g4 {a b:Bool} (h:(a&&b)=true):b=true:=(Bool.and_eq_true a b ▸ h).2
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=g3 (g3 (g3 h))
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=g4 (g3 (g3 h))
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=g4 (g3 h)
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=g4 h
def L1 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>Nat.land a M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
lemma Ck {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ L1 M A<->x ∈ g9 M A:=by
 simp only [L1,g9,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,f2]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def U (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::U (n/4096)
def O (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (h9 xs M) M' &&
 Nat.beq (h9 xs (Nat.land d8 M)) (Nat.land d8 M') &&
 (L1 M A).all (fun x=>(L1 M' A').contains (h9 xs x))
theorem V {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (hchk:O xs M M' A A'=true)
  (h:N M' A' k):N M A k:=by
 unfold O at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,f2,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12⟩:=hchk
 intro hb
 have hb':=Wz xs M (d8&&&M) k 1 (g9 M A) hb
 rw [hM,hT] at hb'
 apply h
 apply z7 hb'
 intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
 exact Ck.mp (h12 x (Ck.mpr hx))
lemma S3:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(u9 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,hnd=>by
  rw [List.nodup_cons] at hnd
  unfold u9
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun hmem=>hnd.1 (K2 xs (m/2) x hmem),S3 xs (m/2) hnd.2⟩
  . exact S3 xs (m/2) hnd.2
def e0 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 Nat.beq (Nat.land M_sub a7) M_sub &&
 !Nat.beq (Nat.land d8 M_sub) 0 &&
 !Nat.beq (Nat.land d8 M_sub) M_sub &&
 Nat.ble K ((A.filter (fun u=>d4 M_sub u)).length+K_sub)
theorem e5 {M_sub K_sub K m:ℕ}
  (hprop:X.all (fun x=>(Nat.land x a7==x)&&(x != 0)&&(x != a7))=true)
  (hnd:X.Nodup)
  (hKill:e0 M_sub K_sub K (B m)=true)
  (hL:N M_sub (B m) K_sub) :
  Y a7 (B m) K (B m):=by
 unfold e0 at hKill
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f2] at hKill
 obtain ⟨⟨⟨hM_sub,ht0_b⟩,ht1_b⟩,hlen_ge⟩:=hKill
 have ht0:d8&&&M_sub≠0:=fun h=>by simp [h] at ht0_b
 have ht1:d8&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:d8&&&a7=d8:=E4.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a7=x/\x≠0/\x≠a7:=by
  have hp:=List.all_eq_true.mp hprop x (K2 X m x hx)
  simpa [Bool.and_eq_true,f2,and_assoc] using hp
 intro zs S hzs_le hS_sub hreq hpor
 rw [ht] at hpor
 have hS_eq:S=(B m).toFinset:=by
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
 have htr:=j1 hpor
 have hav_fs:∀ t ∈ (B m).toFinset,f9 M_sub (g9 M_sub (B m)) (t&&&M_sub):=by
  intro t ht_in
  have hu:=List.mem_toFinset.mp ht_in
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,hbm⟩:=Cl hM_sub ht0 ht1 zs 1 (B m).toFinset (g9 M_sub (B m)) htr hav_fs
 have hnd_m:(B m).Nodup:=S3 X m hnd
 have hflt_eq:((B m).toFinset.filter (fun w=>d4 M_sub w=true)) =
   ((B m).filter (fun w=>d4 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>d4 M_sub w=true)).card =
   ((B m).filter (fun w=>d4 M_sub w)).length:=by
  rw [hflt_eq,List.toFinset_card_of_nodup (hnd_m.filter _)]
 have hmc_le_k:mc ≤ K_sub:=by omega
 exact hL (E8 hbm hmc_le_k (le_refl 1))
def z9 (m60 guard K:ℕ) (req:List ℕ) (M:ℕ) :
  List J->List ℕ->ℕ->ℕ->ℕ->List J->List d7
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List d7) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List d7) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (p5 m60 l) (Nat.beq len K))
       (Nat.beq (e1 l) m60)
       (Nat.beq len (K+1))))
    (!acc.isEmpty&&Nat.beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List d7) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List d7)
       (Bool.rec (motive:=fun _=>List d7) []
        (z9 m60 guard K req M ws sufsTl len pz cut1 acc)
        (Nat.beq (Nat.lor cut1 suf) m60))
       []
       (req.any (fun r=>Nat.beq (Nat.land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List d7) []
       (z3 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List d7) []
         (z3 (Nat.lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List d7) []
           (z9 m60 guard K req M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (Nat.beq (Nat.lor cut1' suf) m60))
         (Nat.beq (Nat.land pz' guard) guard))
       (Nat.ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def j2 (m60 guard binit K:ℕ) (req:List ℕ) (M:ℕ) (inpw:List J):List d7 :=
 z9 m60 guard K req M inpw (B0 true inpw) 0 binit 0 []
lemma Ze (l1 l2:List J):d3 (l1++l2)=d3 l1+d3 l2:=by
 induction l1 with
 | nil=>simp [d3]
 | cons w ws ih=>change w.c+d3 (ws++l2)=(w.c+d3 ws)+d3 l2;omega
lemma Zn {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,m7,m6]
 have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma R6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List J} (hwf:∀ w ∈ ws,d0 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r) :
  (b8 d ws).testBit r=false:=by
 rw [r3]
 simp only [List.any_eq_false]
 intro w hw
 have h1:=Zn (hwf w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(hwf w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma Cn {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (hwf:∀ w ∈ ws,d0 M pairs lanes w) (h:b8 false ws=2^pairs.length - 1) :
  b8 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) h
   rw [hm,r3,List.any_eq_true] at hf
   obtain ⟨w,hw,hws0⟩:=hf
   rw [r3,List.any_eq_true]
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true at hws0
   rw [(hwf w hw).hs0,Nat.testBit_land,Bool.and_eq_true] at hws0
   exact hws0.2
 . have hge:pairs.length ≤ r:=by omega
   rw [R6 hwf r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma Ci {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List J} (hsub:l2.Sublist ws)
  (hwf1:∀ w ∈ l1,d0 M pairs lanes w) (hwfw:∀ w ∈ ws,d0 M pairs lanes w)
  (hfull:b8 true (l1++l2)=2^pairs.length - 1) :
  Nat.lor (b8 true l1) (b8 true ws)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 change ((b8 true l1)|||(b8 true ws)).testBit r=_
 rw [Nat.testBit_lor]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) hfull
   rw [hm,x0,Nat.testBit_lor,Bool.or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [r3,List.any_eq_true] at h2
     obtain ⟨w,hw,hwr⟩:=h2
     have hws:(b8 true ws).testBit r=true:=by
      rw [r3,List.any_eq_true]
      exact ⟨w,hsub.subset hw,hwr⟩
     rw [hws,Bool.or_true]
 . have hge:pairs.length ≤ r:=by omega
   rw [R6 hwf1 r hge,R6 hwfw r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma Xi {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K)
  {p q:List J} (hwf_p:∀ w ∈ p,d0 M pairs lanes w) (hwf_q:∀ w ∈ q,d0 M pairs lanes w)
  (hlen:(p++q).length ≤ K+1)
  (hg:(h5 K lanes - d3 (p++q))&&&g5 lanes.length=g5 lanes.length) :
  (h5 K lanes - d3 p)&&&g5 lanes.length=g5 lanes.length:=by
 have hbi:=J8 K lanes (by omega)
  (fun r hr=>⟨(hL_bnd r hr).1,by have:=(hL_bnd r hr).2;omega⟩)
 have hwf_pq:∀ w ∈ p++q,d0 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact hwf_p w hp
  . exact hwf_q w hq
 have hsc_pq:=F1 hwf_pq (by omega)
 have hsc_p:=F1 hwf_p (by simp at hlen;omega)
 have hsub_pq:=j0 lanes.length (h5 K lanes) (d3 (p++q)) hbi.1 hsc_pq.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_pq.2 idx hidx).1];have:=(hsc_pq.2 idx hidx).2;omega)
 have hsub_p:=j0 lanes.length (h5 K lanes) (d3 p) hbi.1 hsc_p.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_p.2 idx hidx).1];have:=(hsc_p.2 idx hidx).2;simp at hlen;omega)
 rw [t9 lanes.length _ hsub_pq.1] at hg
 rw [t9 lanes.length _ hsub_p.1]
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
lemma Cj {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K) :
  ∀ (ws acc l2:List J),
   l2.Sublist ws ->
   ((acc.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,d0 M pairs lanes w) ->
   F4 M req (acc.reverse++l2)=true ->
   o4 (2^pairs.length - 1) (g5 lanes.length) (h5 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,h5 K lanes - d3 (acc.reverse++l2),acc.reverse++l2⟩:d7) ∈
    z9 (2^pairs.length - 1) (g5 lanes.length) K req M ws (B0 true ws)
     acc.length (h5 K lanes - d3 acc.reverse) (b8 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 hsub _ hwf _ hok
  cases hsub
  simp only [List.append_nil] at hwf hok ⊢
  unfold o4 at hok
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,f2] at hok
  obtain ⟨⟨⟨⟨hne,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=hok
  have hacc_ne:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at hne
   | cons _ _=>rfl
  have hcut1:b8 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Cn hwf hnc
  unfold z9
  have hcond1:(!acc.isEmpty&&Nat.beq (b8 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [hacc_ne,hcut1]
  have hcond2:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (p5 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
    (Nat.beq (e1 acc.reverse) (2^pairs.length - 1))
    (Nat.beq acc.length (K+1))=true:=by
   rw [p3]
   cases h1:acc.length.beq (K+1)
   . simp only [e7,Bool.false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [e7,↓reduceIte]
       have hKeq:acc.length=K:=Nat.beq_eq.mp h2
       simp [hKeq] at hdj;exact hdj
   . simp only [e7,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [hcond1]
  change (⟨0,h5 K lanes - d3 acc.reverse,acc.reverse⟩:d7) ∈
   Bool.rec (motive:=fun _=>List d7) [] [⟨0,h5 K lanes - d3 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (p5 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
     (Nat.beq (e1 acc.reverse) (2^pairs.length - 1))
     (Nat.beq acc.length (K+1)))
  rw [hcond2]
  exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 hsub hnd hwf hreq hok
  have hwf_acc:∀ x ∈ acc.reverse,d0 M pairs lanes x:=fun x hx=>hwf x (List.mem_append_left _ hx)
  have hwf_w:d0 M pairs lanes w:=hwf w (List.mem_append_right _ (List.mem_cons_self))
  have hwf_ws:∀ x ∈ ws,d0 M pairs lanes x:=fun x hx=>hwf x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hwf_l:∀ x ∈ acc.reverse++l2,d0 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact hwf_acc x ha
   . exact hwf x (List.mem_append_right _ (hsub.subset hl))
  have hok_u:=hok
  unfold o4 at hok_u
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,f2] at hok_u
  have hcut_full:b8 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Cn hwf_l hnc
  rw [Zb true (w::ws)]
  unfold z9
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
    Ci hsub' hwf_acc hwf_ws hcut_full
   simp only [hnot_req,hsuf_ok,Nat.beq_refl,e7,Bool.false_eq_true,↓reduceIte]
   have hnd':((acc.reverse++ws).map J.tt).Nodup:=by
    have hsub_all:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact hnd.sublist (hsub_all.map J.tt)
   have hwf':∀ x ∈ acc.reverse++ws,d0 M pairs lanes x:=fun x hx=>by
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
    rw [List.reverse_cons,Ze];change d3 acc.reverse+(w.c+0)=_;omega
   have hpz_eq:Nat.sub (h5 K lanes - d3 acc.reverse) w.c =
     h5 K lanes - d3 (w::acc).reverse:=by
    rw [hsum_w];exact Nat.sub_sub _ _ _
   have hwf_wacc:∀ x ∈ (w::acc).reverse,d0 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact hwf_acc x ha
    . exact hwf_w
   have hwf_l2':∀ x ∈ l2',d0 M pairs lanes x:=fun x hx=>hwf_ws x (hsub'.subset hx)
   have hgd_pref:(h5 K lanes - d3 (w::acc).reverse)&&&g5 lanes.length =
     g5 lanes.length:=by
    apply Xi hK15 hL_bnd hwf_wacc hwf_l2'
    . rw [happ];exact hok_u.1.1.1.2
    . rw [happ];exact hok_u.1.1.2
   have hcut1_eq:Nat.lor (b8 true acc.reverse) w.s1=b8 true (w::acc).reverse:=by
    rw [List.reverse_cons,x0]
    change (b8 true acc.reverse)|||w.s1=(b8 true acc.reverse)|||(w.s1|||0)
    simp
   have hsuf_ok:Nat.lor (b8 true (w::acc).reverse) (b8 true ws)=2^pairs.length - 1:=by
    apply Ci hsub' hwf_wacc hwf_ws
    rw [happ];exact hcut_full
   simp only [hlen_succ,e7,↓reduceIte,Ek,hpz_eq,f2,hgd_pref,Nat.beq_refl,hcut1_eq,hsuf_ok]
   have hnd':(((w::acc).reverse++ws).map J.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using hnd
   have hwf':∀ x ∈ (w::acc).reverse++ws,d0 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using hwf
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [happ];exact hreq) (by rw [happ];exact hok)
   simpa [happ] using hres
theorem Ye {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A req:List ℕ}
  (hchk:r4 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hRoots:(j2 m60 guard binit K req M inpw).all
   (fun s=>!g2 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K req:=by
 have hchk0:=hchk
 unfold r4 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f2,o6,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=o2 M target (List.range e9)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=S5 M target (List.range e9)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ g1 (d2 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (g9 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=d8&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=fun p hp=>⟨(hL_chk p hp).1.2,(hL_chk p hp).2⟩
 have hwf_all:∀ w ∈ inpw,d0 M pairs lanes w:=fun w hw=>K4 (hwf_inpw w hw)
 apply Dm hchk0 hL
 intro l hl zs hzs_le hpor'
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist inpw:=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,binit - d3 l,l⟩:d7) ∈ j2 m60 guard binit K req M inpw:=by
  unfold j2
  rw [hm60,hguard,hbinit]
  have h1:=Cj hK15 hL_bnd inpw [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,hguard,hbinit] using hok_l)
  simpa [d3,b8] using h1
 have hwf_l:∀ w ∈ l,d0 M pairs lanes w:=fun w hw=>hwf_all w (hl_sub.subset hw)
 have hl_nd:(l.map J.tt).Nodup:=hnd_inpw.sublist (hl_sub.map J.tt)
 have htr':=j1 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=l8 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=J8 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=F1 hwf_l (by omega)
 have hsub_bi:=j0 lanes.length (h5 K lanes) (d3 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:l7 (fun M'=>g9 M' A) lanes K 1 (binit - d3 l) l:=by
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
 have h1:=Df (avM_fn:=fun M'=>g9 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - d3 l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨0,binit - d3 l,l⟩ hmem_gen
 change !g2 M target ngoal m60 guard K true 0 (binit - d3 l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem a9 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (hchk:a2 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hRoots:(j2 m60 guard binit K req M (f8 M target lanes A)).all
   (fun s=>!g2 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K req :=
 Ye (K0 hchk) hL hRoots
theorem c1 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a2 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (hRoots:(j2 m60 guard binit K [] M (f8 M target lanes A)).all
   (fun s=>!g2 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  N M A K :=
 R5 (a9 hchk hL hRoots)
theorem i5 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (hchk:a2 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,a6 p.1 (p.2 - 1))
  (hRoots:(j2 m60 guard binit K [] M (f8 M target lanes X)).all
   (fun s=>!g2 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a6 M K :=
 Dd (c1 hchk (fun p hp=>Xp (hL p hp)) hRoots)
abbrev m4 (cell target ngoal m60 guard k:ℕ) (s:d7):Bool :=
 !g2 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev x3 (cell target ngoal m60 guard k:ℕ) (q:Bool×d7):Bool :=
 !g2 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a4 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (j2 M60 GD BI K req M (f8 M T L A)).all (m4 M T NG M60 GD K)
theorem Yx {K m60 ngoal:ℕ} {masks:List ℕ}
  (hchk:a2 a7 d8 ngoal m60 0 0 K []=true)
  (hprop:X.all (fun x=>(Nat.land x a7==x)&&(x != 0)&&(x != a7))=true)
  (hcov:(j2 m60 0 0 K [] a7 (f8 a7 d8 [] X)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀ m ∈ masks,Y a7 (B m) K (B m)) :
  a6 a7 K:=by
 have hchkA:=K0 (A:=X) hchk
 have hchk0:=hchkA
 unfold r4 at hchkA
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,f2,o6,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=o2 a7 d8 (List.range e9)
 have hwf_all:∀ w ∈ f8 a7 d8 [] X,d0 a7 pairs [] w :=
  fun w hw=>K4 (hwf_inpw w hw)
 apply Dd
 apply R5
 apply Dm hchk0 a3
 intro l hl zs hz hp
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist (f8 a7 d8 [] X):=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,0 - d3 l,l⟩:d7) ∈
   j2 m60 0 0 K [] a7 (f8 a7 d8 [] X):=by
  unfold j2
  have h1:=Cj (lanes:=[]) hK15 (fun _ h=>by cases h)
   (f8 a7 d8 [] X) [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,g5,h5] using hok_l)
  rw [hm60]
  simpa [d3,b8,g5,h5] using h1
 have h:=List.all_eq_true.mp hcov ⟨0,0 - d3 l,l⟩ hmem_gen
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Xb hprop (every m hm) zs hz hp
abbrev ac:=[(32715694110,10),(32715696000,10)]
abbrev ad:=[(31146235712,10)]
abbrev ae:=[(37590282240,8)]
abbrev af:=[(37590138915,8)]
abbrev ag:=[(30541987840,9)]
abbrev ah:=[(14180208640,9)]
abbrev ai:=[(56922430784,9),(13897077,8)]
abbrev aj:=[(357827904,8)]
abbrev ak:=B 4087
abbrev al:=B 4063
abbrev an:=B 4094
abbrev ao:=B 4091
abbrev ap:=B 3839
abbrev aq:=B 3967
abbrev ar:=B 4079
abbrev au:=B 3071
abbrev aw:=B 4093
abbrev ax:=B 2047
abbrev ay:=B 3583
abbrev az:=B 3579
abbrev aF:=B 4031
abbrev aN:=B 4023
abbrev bc:=B 3831
abbrev bd:=B 2043
abbrev be:=B 3551
abbrev bf:=B 2039
abbrev bg:=B 3581
abbrev bh:=B 3575
abbrev bi:=B 3069
abbrev bj:=B 2046
abbrev bk:=B 3959
abbrev bl:=B 3063
abbrev bn:=B 3835
abbrev bo:=B 3067
abbrev bp:=B 3837
abbrev bq:=B 3838
abbrev br:=B 3807
abbrev bs:=B 3951
abbrev bt:=B 4027
abbrev bu:=B 3823
abbrev bv:=B 3582
abbrev bw:=B 3966
abbrev bx:=B 3965
abbrev bz:=B 3963
abbrev bL:=B 4029
abbrev bR:=B 4030
abbrev ca:=B 3039
abbrev cb:=34905131040
abbrev cc:=8726282760
abbrev cd:=17452565520
abbrev ce:=1090785345
abbrev cf:=0x7ffffffffffffffffffffffff
abbrev cg:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ch:=4363141380
abbrev ci:=67645734912
abbrev cj:=2181570690
abbrev ck:=0x7fffffffffffffff
abbrev cl:=16515072
abbrev cm:=0xffffffffffffffff
abbrev cn:=1056964608
abbrev co:=33294251968
abbrev cp:=0xfffffffffffffffffffffffffffffffffffffff
abbrev cq:=0x3fffffffffffffffffffffffffffffffffffff
abbrev cr:=31146235712
abbrev cs:=29451093696
abbrev ct:=0x7ffffffffffffffffffffff
abbrev cu:=258048
abbrev cv:=46182346795
abbrev cw:=0x20820820820820820820820820820820820820820820820820820820820820820
abbrev cx:=67612438462
abbrev cy:=67628691328
abbrev cz:=0x820820820820820
abbrev da:=0x20820820820820820
abbrev db:=0x7ffffffff
abbrev dc:=0xfffffffffffffffffffffffffffffffffff
abbrev dd:=0xfffffffffffffff
abbrev de:=0x820820820820820820
abbrev df:=56922430837
abbrev dg:=903089525
abbrev dh:=10740844288
abbrev di:=766955565
abbrev dj:=0x20820820820820
abbrev dk:=44722196521
abbrev dl:=22553407680
abbrev dm:=0x55435f3e03a142231e4632480c26da
abbrev dn:=31632656192
abbrev dp:=11026188092
abbrev dq:=0x820820820
abbrev dr:=32715696000
abbrev ds:=0x1d32142551962922d77a231000461c
abbrev dt:=0xffffffffffffff
abbrev du:=67628687360
abbrev dv:=54774205683
abbrev dw:=0x20820820
abbrev dx:=0x20820820820
abbrev dy:=67662512064
abbrev dz:=12884951808
abbrev ea:=0x8931142957124170601e165e3630c86c63cb14e74c680
abbrev eb:=32723560320
abbrev ec:=971477049
abbrev ed:=31632773120
abbrev ee:=0xfffffffff
abbrev ef:=32723558400
abbrev eg:=12888096768
abbrev eh:=57693288643
abbrev ei:=56619542656
abbrev ej:=56606435458
abbrev ek:=42540628416
abbrev el:=11009148672
abbrev em:=11006003004
abbrev en:=0x20820820820820820820820820
abbrev eo:=15032443776
abbrev ep:=0x820820820820
abbrev er:=0x20820820820820820820
abbrev es:=903306613
abbrev et:=35442438147
abbrev eu:=22552875072
abbrev ev:=10739908648
abbrev ew:=10915881
abbrev ex:=30541987840
abbrev ey:=30541873152
abbrev ez:=28998219456
abbrev fa:=0x20820820820820820820820
abbrev fb:=8593360640
abbrev fc:=23628088704
abbrev fd:=23622411648
abbrev fe:=903303221
abbrev ff:=66572251008
abbrev fg:=56922430784
abbrev fh:=32220241920
abbrev fj:=15036112896
abbrev fk:=13045809
abbrev fl:=0x820820
abbrev fm:=56920971329
abbrev fo:=27917289088
abbrev fp:=18258068544
abbrev fq:=11814043648
abbrev fr:=425984000
abbrev fs:=57982283136
abbrev ft:=45108338688
abbrev fu:=32220243840
abbrev fv:=32220120960
abbrev fw:=31146233856
abbrev fx:=24702092736
abbrev fy:=22554170688
abbrev fz:=12848241
abbrev ga:=11024991744
abbrev gb:=0x7fffffffffffff
abbrev gc:=0xfffff
abbrev gf:=63250341946
abbrev gg:=31632774976
abbrev gh:=31632654365
abbrev gi:=24702186944
abbrev gj:=18426101952
abbrev gk:=10747945
abbrev gl:=10649640
abbrev gm:=357827904
abbrev gn:=85196805
abbrev gp:=45097328682
abbrev gq:=28360310784
abbrev gr:=15032386432
abbrev gu:=746622977
abbrev gv:=681738240
abbrev gw:=616564801
abbrev gx:=409042944
abbrev gy:=286524724
abbrev gz:=0x820820820820820820820
abbrev ia:=0x20820
abbrev ib:=56619540480
abbrev ic:=53687299250
abbrev ie:=49404370944
abbrev ig:=49392315264
abbrev ii:=47256354816
abbrev ij:=44034330624
abbrev ik:=37077647394
abbrev il:=31146116928
abbrev im:=15036055552
abbrev io:=14180208640
abbrev ip:=14180156224
abbrev iq:=11009146880
abbrev ir:=835129344
abbrev it:=698781737
abbrev iu:=477216768
abbrev iv:=5506368
abbrev iw:=0x69321509639281771f0a02a112241e12360738818900a30640b64d68e60f05064c7116c168264364460060575961c
abbrev ix:=954433536
abbrev iy:=425985600
abbrev iz:=66588503936
abbrev ja:=65431392000
abbrev jb:=58902183990
abbrev jc:=42949836840
abbrev jd:=40812306432
abbrev je:=35442130977
abbrev jf:=32212379520
abbrev jg:=23628087296
abbrev jh:=20332588
abbrev ji:=13962104832
abbrev jj:=13897077
abbrev jk:=10740975360
abbrev jl:=7635468736
abbrev jm:=0x81609721421539269384a0cb2483c66c77a20233e03a131e61f31c11d39a3db4183190040c24404413ce34c
abbrev jn:=8785953
abbrev jo:=0x3ffff
abbrev jp:=954437120
abbrev jq:=954433592
abbrev jr:=903306560
abbrev js:=903086133
abbrev jt:=0x5155d369b7593a13e031e42245f3632092c7083141
abbrev ju:=56921536704
abbrev jv:=52626458819
abbrev jw:=44034330665
abbrev jx:=40812150822
abbrev jy:=40802191782
abbrev jz:=40374909120
abbrev ka:=36112994305
abbrev kb:=33814216704
abbrev kc:=32715694110
abbrev kd:=31632773149
abbrev ke:=28353495040
abbrev kf:=27262977600
abbrev kg:=22754201600
abbrev kh:=22554084672
abbrev kk:=21714542592
abbrev kl:=11814088704
abbrev km:=11009015808
abbrev kn:=6444048384
abbrev ko:=5505045
abbrev kp:=683773953
abbrev kq:=616634433
abbrev kr:=352322880
abbrev ks:=340788480
abbrev kt:=287703096
abbrev ku:=286672180
abbrev kv:=7722816
abbrev kw:=1459508
abbrev kx:=0xfffffffffffffffffffffffff
abbrev ky:=0x69321581639209771f2a141e1236c73c60cb64d68e6cf71064c0516016826c3704640645759
abbrev kz:=8878571520
abbrev la:=8609202216
abbrev lc:=62292471482
abbrev ld:=58902183936
abbrev lf:=53687094450
abbrev lg:=36507361314
abbrev lh:=3222012096
abbrev li:=2165719296
abbrev lj:=2147746864
abbrev lk:=20724843712
abbrev ll:=19327427712
abbrev lm:=14176748352
abbrev ln:=13958697792
abbrev lp:=11998593024
abbrev lq:=11448363
abbrev lr:=835132529
abbrev lu:=834928689
abbrev lv:=630456357
abbrev lw:=419430425
abbrev lx:=289669137
abbrev ly:=14913024
abbrev lz:=13048945
abbrev ma:=0x1932142951d62522d761f6a07216626de76324718a30d40f3100011030046d961c
abbrev mb:=0x29a68a28a28a28a28a259659679a59679659669668a48e38a28a4924925965966
abbrev md:=7518028224
abbrev me:=988520506
abbrev mf:=61069299200
abbrev mg:=61069295672
abbrev mh:=59070221815
abbrev mi:=50478379008
abbrev mj:=47244823296
abbrev ml:=46171074603
abbrev mm:=36516274176
abbrev mo:=357826560
abbrev mq:=35442266112
abbrev mr:=352408896
abbrev ms:=33806092224
abbrev mt:=31138633536
abbrev mu:=27269529600
abbrev mv:=23997186070
abbrev mw:=23628087318
abbrev mx:=22906406208
abbrev my:=22754099264
abbrev mz:=21815623680
abbrev nc:=21714542720
abbrev nd:=20724842496
abbrev nf:=14176800768
abbrev ng:=13086277632
abbrev nh:=11009017600
abbrev ni:=0x8932941157124171e006165e3630472480c910a6c63cb3ce14f74c0c26806da
abbrev nj:=9699365
abbrev nl:=85217280
abbrev nm:=6657600
abbrev nn:=11714560
abbrev np:=0x7156d675761265369428940f1038a1
abbrev nq:=0x6536127148a059a28810240e7576d5
abbrev nr:=0x61c2142d71962921d325520e2d129018c1cd24f2022c51842801c12437a2
abbrev ns:=0x5d68e23473883c944a30640b14475c
abbrev nt:=0x4935545d231f3e03a142245e3631872482c644d44c0010c21406196da758
abbrev nv:=0x3533943d54164523178de2c6140758
abbrev nx:=988520448
abbrev ny:=8878556928
abbrev nz:=7633633280
abbrev oa:=7516193216
abbrev ob:=698781696
abbrev oc:=6444024192
abbrev od:=357913920
abbrev oe:=340787220
abbrev og:=3272343552
abbrev oh:=0xffffffff
abbrev oi:=9850880
abbrev oj:=66521915261
abbrev ol:=65514495808
abbrev oo:=55848419328
abbrev oq:=49404370990
abbrev os:=44722196480
abbrev ot:=42540625920
abbrev ou:=30541874944
abbrev ov:=30072225792
abbrev ow:=27917395584
abbrev ox:=27917287450
abbrev oy:=24702091287
abbrev oz:=23997186048
abbrev o0:=22548665664
abbrev o5:=20406076608
abbrev pa:=15270993920
abbrev pb:=13045760
abbrev pc:=12884951052
abbrev pd:=0x8228a4924924924923
abbrev pe:=0xc22483ce5546da860
abbrev pf:=0x4710a0060880c914b
abbrev pg:=4457553
abbrev ph:=822284337
abbrev pi:=805503024
abbrev pj:=630607872
abbrev pk:=616632321
abbrev pl:=408946176
abbrev pm:=335627520
abbrev pn:=286670900
abbrev po:=7635468288
abbrev pp:=15179328
abbrev pt:=14114112
abbrev pu:=0x149f4de5a25e35205614c748658a5cb50854930d493619
abbrev pv:=65447116800
abbrev pw:=60129775104
abbrev px:=60129771576
abbrev py:=59070447040
abbrev ra:=58902405174
abbrev rb:=58888252800
abbrev rc:=55834791168
abbrev rd:=54525952050
abbrev re:=53687296050
abbrev rf:=49392315310
abbrev rg:=45097156650
abbrev rh:=44722028544
abbrev ri:=41886316992
abbrev rj:=41886314496
abbrev rk:=36516134946
abbrev rl:=28998108864
abbrev rm:=26172458496
abbrev rn:=23622410240
abbrev ro:=21810462720
abbrev rp:=21680455680
abbrev rq:=21479555200
abbrev rr:=13958696960
abbrev rt:=11995710144
abbrev ru:=0x8cd14e5d074c2cf0604e265e1e111471229568020319b
abbrev rv:=0x89729411571241380b08968638716175e45f01b3193c1
abbrev rx:=0x81669721539209384a6cb3c60c772341e11f458159340
abbrev ry:=954207744
abbrev rz:=903303168
abbrev sc:=869216256
abbrev sd:=528347167
abbrev se:=494260253
abbrev sf:=419432000
abbrev sg:=357912597
abbrev sh:=352321557
abbrev si:=340869120
abbrev sj:=11983680
abbrev sk:=0x6cf71175068c60e64d10508059751228b2068a381e
abbrev sl:=0x5d355445f3e03a142231e3632c72481410c27596da
abbrev sn:=0x49359561f6a07216e265e76318728930d40f001103
abbrev so:=0x44e3108e07a20531540970161120d575a61c2c818a
abbrev sp:=0x20921922924924
abbrev sq:=0x1cb2487d18cd89078c84e80f65d6da0450c24d7554
abbrev sr:=8593358848
abbrev ss:=7518027776
abbrev su:=6553625
abbrev sv:=85197120
abbrev sw:=65447120640
abbrev sx:=64440487680
abbrev sy:=62292467770
abbrev s2:=62277267072
abbrev s3:=62277263360
abbrev s4:=62174761017
abbrev s5:=61069069880
abbrev s6:=59070443575
abbrev s7:=51266911168
abbrev s8:=45097328640
abbrev s9:=44722028585
abbrev ta:=37077649570
abbrev tb:=30072112896
abbrev tc:=30072111104
abbrev td:=29451091995
abbrev te:=29451091968
abbrev tf:=29444014107
abbrev tg:=28353496704
abbrev th:=24696156160
abbrev ti:=23991510400
abbrev tj:=23622321536
abbrev tk:=22554169344
abbrev tm:=14180155392
abbrev tn:=13962105664
abbrev tp:=11814044352
abbrev tq:=0x2021802842c52431c1
abbrev tr:=0x1d32142552961922d7
abbrev ts:=971476992
abbrev tu:=839065650
abbrev tv:=822287424
abbrev tw:=766955520
abbrev tx:=688033833
abbrev ty:=494262080
abbrev tz:=460064448
abbrev ua:=408944664
abbrev ub:=285605888
abbrev uc:=270663736
abbrev ud:=218157069
abbrev ue:=119275968
abbrev uf:=0x8618a49249269a69a69a68a69a69a28a6
abbrev ug:=0x820820820820820820820820820820820
abbrev uh:=7635496960
abbrev ui:=4526097
abbrev uj:=18087940
abbrev uk:=15978240
abbrev ul:=0x9a69a69669669a59638a28a28a28e6
abbrev um:=0x820820820820820820820820820820
abbrev uo:=0x69d3912432052c21c1180284517823
abbrev uq:=0x51569b3a13e031e42235f463209083
abbrev ur:=0x4cd50e4915905cc54f7a300561d18b
abbrev ut:=0x49425b19a21829c1d92dd7a030e002
abbrev uu:=0x40f1037157576d66126946532898a1
abbrev uv:=0x30f6a076372265f6216de495189003
abbrev uw:=0x25521440c10029289e7185862d71d3
abbrev ux:=0x2552142921961d32d771889e40c100
abbrev uy:=0x1d951281e21868608038c29c2dd25b
abbrev uz:=0x1448e234730644a40b3883c95d675c
abbrev va:=0x10328940f6126536947156d67578a1
abbrev vb:=835129393
abbrev vc:=749912064
abbrev vd:=477218560
abbrev ve:=477216796
abbrev vf:=419534400
abbrev vg:=369190272
abbrev vh:=357826581
abbrev vi:=289670208
abbrev vj:=221565760
abbrev vk:=221564941
abbrev vl:=221564928
abbrev vm:=208050
abbrev vn:=119304192
abbrev vo:=119275527
abbrev vp:=63366479552
abbrev vq:=63250345600
abbrev vr:=62277029562
abbrev vs:=62159822400
abbrev vt:=62159818809
abbrev vu:=61069066296
abbrev vv:=60129775160
abbrev vw:=59978776000
abbrev vx:=57996438912
abbrev vy:=57996217782
abbrev vz:=56485216258
abbrev wc:=55848422656
abbrev wd:=55848209664
abbrev we:=55834683520
abbrev wf:=54761045184
abbrev wg:=53700406450
abbrev wh:=53448478720
abbrev wi:=53435636800
abbrev wj:=51552823426
abbrev wk:=50478382016
abbrev wl:=50466061248
abbrev wm:=49073544000
abbrev wn:=46903590955
abbrev wo:=45108338730
abbrev wp:=45097331328
abbrev wq:=44711448576
abbrev wr:=43620761640
abbrev wt:=42960322560
abbrev wu:=42540466215
abbrev wv:=37590282240
abbrev ww:=37590138915
abbrev wx:=36507224226
abbrev wy:=33806090271
abbrev wz:=32723435520
abbrev xc:=31625170973
abbrev xd:=31146233885
abbrev xe:=30541989632
abbrev xf:=30072227584
abbrev xg:=30064885760
abbrev xh:=27924211328
abbrev xi:=27269531200
abbrev xj:=26850203200
abbrev xk:=26172555264
abbrev xl:=22554169365
abbrev xm:=22552875008
abbrev xn:=21709824128
abbrev xo:=21479661696
abbrev xp:=21479030784
abbrev xq:=21474943104
abbrev xr:=20406154432
abbrev xt:=19332072576
abbrev xu:=19332071442
abbrev xv:=18258440384
abbrev xw:=16357847055
abbrev xx:=16110060480
abbrev xy:=16106189760
abbrev xz:=15036056448
abbrev ya:=11814089408
abbrev yb:=11005871872
abbrev yc:=10740582144
abbrev yd:=10740580352
abbrev ye:=10740565760
abbrev yf:=10739779072
abbrev yg:=10739648056
abbrev yh:=10737567488
abbrev yi:=10737566464
abbrev yj:=10737436416
abbrev yk:=0x8a69669669a59669a28e28a28a5
abbrev yl:=0x820820820820820820820820820
abbrev ym:=0x299249a69238e28a69a38e68e4
abbrev yn:=0x218e59649248a59659648e3924
abbrev yo:=8652897
abbrev yp:=0x228a2
abbrev yq:=8861532160
abbrev yr:=6543138816
abbrev yu:=5570072576
abbrev yv:=5368745984
abbrev yw:=3222024192
abbrev yx:=2416967732
abbrev yy:=15175737
abbrev yz:=14909496
abbrev zd:=0xffffffffffffffffffffffff
abbrev ze:=0x238e38e1
abbrev zf:=0x228e38e3
abbrev zg:=0x218629249249e78a19249e2
abbrev zh:=0x218618a29249269a69a69a6
abbrev zi:=973316154
abbrev zj:=971243577
abbrev zk:=939757112
abbrev zl:=939757056
abbrev zm:=886259764
abbrev zn:=886050100
abbrev zo:=886046772
abbrev zp:=738380544
abbrev zq:=717856770
abbrev zr:=664694784
abbrev zt:=562298913
abbrev zu:=443025024
abbrev zv:=426086400
abbrev zw:=425984025
abbrev zx:=352407573
abbrev zy:=287571968
abbrev zz:=286524672
abbrev L0:=285344768
abbrev L5:=255652800
abbrev St:=187433664
abbrev aa0:=0x8e79e78629249219249e2
abbrev aa1:=0x8e79e78619249278a4922
abbrev aa2:=0x8e38a28a29a68e3965962
abbrev aa3:=5592384
abbrev aa4:=2929344
abbrev aa5:=0x289249e49638a58e4925
abbrev aa6:=0x269639249a6962965924
abbrev aa7:=0x238e38e38618a28a4922
abbrev aa8:=0x238e38638649248a28a2
abbrev aa9:=0x228e2924924924924921
abbrev ab0:=(dz,5)
abbrev ab1:=(gk,5)
abbrev ab2:=(gl,5)
abbrev ab3:=(ey,6)
abbrev ab4:=(ew,7)
abbrev ab5:=(iv,5)
abbrev ab6:=(iu,6)
abbrev ab7:=(fo,5)
abbrev ab8:=(jr,10)
abbrev ab9:=(cr,10)
abbrev ac0:=(gv,5)
abbrev ac1:=(gr,5)
abbrev ac2:=(eg,5)
abbrev ac3:=(kl,5)
abbrev ac4:=(ke,4)
abbrev ac5:=(jn,5)
abbrev ac6:=(fr,5)
abbrev ac7:=(fk,7)
abbrev ac8:=(fj,6)
abbrev ac9:=(fd,6)
abbrev ad0:=(eo,7)
abbrev ad1:=(cs,10)
abbrev ad2:=(nm,5)
abbrev ad3:=(nj,5)
abbrev ad4:=(kv,8)
abbrev ad5:=(je,5)
abbrev ad6:=(gq,6)
abbrev ad7:=(ft,6)
lemma e3:X.all (fun x=>(Nat.land x a7==x)&&(x != 0)&&(x != a7))=true:=by decide +kernel
lemma e6:X.Nodup:=by decide +kernel
abbrev Wg:List (ℕ×ℕ):=[]
abbrev Wh:List (ℕ×ℕ):=[]
abbrev Uy:=[(553785408,5)]
abbrev Uz:=[ac5,(ui,5)]
abbrev Va:=[ac7,(fz,7),(yo,5),(ui,5),(8788032,5),(4527168,5),(fk,8)]
abbrev Vb:=[ac7,(fz,7),(yo,5),(ui,5),(8788032,5),(4527168,5)]
abbrev Vc:=[(gx,5),ac0]
abbrev Vd:=[(ik,5),(rk,5),(rd,7),(jx,7),(mv,9),(ld,7)]
abbrev Ve:List (ℕ×ℕ):=[]
abbrev Vf:=[(rr,5)]
abbrev Vg:=af
abbrev Vh:=af
abbrev Vi:=[(o5,8)]
abbrev Vj:=[(fz,8)]
abbrev Vk:=[(yo,5),ad5,(pg,5),(fp,5),(fz,7),(18258067473,5),(54774205632,7)]
abbrev Vl:=[(lf,7),(tj,5),(jy,7),(jx,7),(mw,7),(fc,7)]
abbrev Vm:=[(jg,5),(tj,5),(oa,5),(20401095872,5),(40802191744,5),(40802189350,5),(23622320150,5),(fc,7),(mw,7),(jy,7),(fx,9),(oy,9),(41886157287,10),(dv,10),(vy,10)]
abbrev Vn:List (ℕ×ℕ):=[]
abbrev Vo:List (ℕ×ℕ):=[]
abbrev Vp:=[(oz,8),ac4,(gq,7),(og,4),(11995709440,4),(nz,5),(20719861760,5),(lp,6),(po,7),(nd,7),(23991418880,5)]
abbrev Vq:List (ℕ×ℕ):=[]
abbrev Fs:List (ℕ×ℕ):=[]
abbrev Ft:=[ab2,(ob,7),(tx,6),ac0]
abbrev Fu:List (ℕ×ℕ):=[]
abbrev Fv:=[(ft,7),(jc,5),ab2,(wt,5),(11182080,5)]
abbrev Fw:=[(it,9),ac0,(jc,5),(wq,8),(jw,9)]
abbrev Fx:=[(md,7),(po,7),(nz,5),(og,4),(oa,5),(oc,4)]
abbrev Fy:=[(rn,5)]
abbrev Fz:=[(ik,5)]
abbrev Ga:=[(tv,7)]
abbrev Gb:=[(ir,7)]
abbrev Gc:=[(818085888,5),(pb,5)]
abbrev Gd:=[(ir,8)]
abbrev Ge:=[(pp,9),(51552390144,6),(35442268224,6),(36516276352,6),(15445632,8),(11451072,8),(9318400,5),(208000,5),(62292467712,9),(61218459648,9),(46171077312,9),(61203521088,9),(ly,8),(10918464,8)]
abbrev Gf:List (ℕ×ℕ):=[]
abbrev Gg:=[(eg,4)]
abbrev Gh:=[(vu,6),(jc,5),(pi,5)]
abbrev Gi:=ah
abbrev Gj:=ah
abbrev Gk:=ag
abbrev Gl:=ah
abbrev Gm:=[(ji,6),(vl,6),(tm,6)]
abbrev Gn:=[ab6,ab3]
abbrev Go:=[(mo,5),ac6,(ji,6),(vl,6),(tm,6),(io,8),(ex,8)]
abbrev Gp:=[ab2,ab1]
abbrev Gq:=[(822083633,5),(sh,5),(lx,5),(gn,5),ad3,(ko,5),(lu,7),(lv,7),(zo,6)]
abbrev Gr:=[ad0,ab0,ac1,ab7,(xg,5)]
abbrev Gs:=[(pi,5),(vt,10),(ph,7),(zj,9),(jq,9),(jw,9)]
abbrev Gt:=[(fk,8)]
abbrev Gu:=[(ir,6),ac0,ac6,(gx,5),(ua,5),(lx,5),ab1,ab2,(su,5),ac7,ab4,(yy,9)]
abbrev Gv:=[(kr,5)]
abbrev Gw:=[(174720,5),(mj,7),ad0]
abbrev Gx:=[(ir,6),ac0,ac6,(gx,5),(ua,5),(lx,5),ab1,ab2,(su,5),ac7,ab4,(it,9)]
abbrev Gy:=[(ir,6),ac0,ac6,(gx,5),(ua,5),(lx,5),ab1,ab2,(su,5),ac7,ab4,(ix,8)]
abbrev Gz:=[(ix,8)]
abbrev Ha:=[(jq,9)]
abbrev Hb:=[ab2,ab4,ac0,ab1,(su,5),ac6,ac7,(ir,6)]
abbrev Hc:=[(zj,9)]
abbrev Hd:=[(lk,9)]
abbrev He:=[(kr,5),(mo,5),(nl,5),(sv,5),(pm,5),(ks,5),(mr,7),(357912576,7)]
abbrev Hf:=[(rt,7),(gq,7),(lk,8),(xi,9)]
abbrev Hg:=[(ii,6),ac8,ad7,(jd,6)]
abbrev Hh:List (ℕ×ℕ):=[]
abbrev Hi:=[(gm,6)]
abbrev Hj:=[(te,8),(6555200,5),(fq,5),ac6,(nd,6),(vi,5),(fp,5),(tz,7)]
abbrev Hk:=[ab7,(fq,5),(tg,7),(lp,7),(lk,9)]
abbrev Hl:List (ℕ×ℕ):=[]
abbrev Hm:=[(te,8),(nd,6),(tz,7),ac6,(o5,6),(6555200,5),(fq,5),(vi,5)]
abbrev Hn:List (ℕ×ℕ):=[]
abbrev Ho:=[(gn,4)]
abbrev Hp:=[(29444015808,8),(kf,6),(mu,6),ad6,(te,8),(rt,6),(nd,6),(iy,6),(323749056,5),(St,5),(zu,5),(tz,7)]
abbrev Hq:=[(tw,9)]
abbrev Hr:=[(fz,7),ad3,ab5]
abbrev Hs:=[(ie,8),(pc,5),(jc,5),(jd,7),(15032442894,7),(gp,7),(49404182574,8)]
abbrev Ht:=[(it,9)]
abbrev Hu:=[(tw,9)]
abbrev Hv:=[(ob,7),(oi,5),(nl,5),ac0,(pj,7),(tx,6)]
abbrev Hw:=af
abbrev Hx:=[(46182170667,9)]
abbrev Hy:=ae
abbrev Hz:List (ℕ×ℕ):=[]
abbrev Ia:List (ℕ×ℕ):=[]
abbrev Ib:=[ab1,(wr,4),(35987128353,5),ad5,(zt,5),(698613801,7)]
abbrev Ic:=[(jw,9)]
abbrev Id:=[ab4,(ij,6),ab1,ac5,(mq,5),(fq,5),ad7]
abbrev Ie:=[(dr,10),(ex,9)]
abbrev If:=[(30534647808,8)]
abbrev Ig:=ag
abbrev Ih:=[(dr,10)]
abbrev Ii:=[(mf,9),(jp,9)]
abbrev Ij:List (ℕ×ℕ):=[]
abbrev Ik:=[ac8,(ov,5),(27924209664,4)]
abbrev Il:=[ab4]
abbrev Im:=[ab3,ac8,ad6,ab6,(kn,4),(si,4),ac4,(pa,7),(fh,8)]
abbrev In:=[ab3,ac8,ad6,ab6,(kn,4),(si,4),ac4,(pa,7),(ex,9)]
abbrev Io:=[ab3,ac8,ad6,ab6,(kn,4),(si,4),ac4,(pa,7),ac2,(fh,7),(yr,5),(ng,5),(ro,5)]
abbrev Ip:=[ab3,ac8,ad6,ab6,(kn,4),(si,4),ac4,(pa,7),(im,5),(ex,8)]
abbrev Iq:=[ab3,ac8,ad6,ab6,(kn,4),(si,4),ac4,(pa,7)]
abbrev Ir:=[(kh,5),(tk,4),(o0,4)]
abbrev Is:=[(pw,6),(wd,4),(ii,6),(wc,7),(rc,5),ab0,(64440483840,7),(mj,6)]
abbrev It:=[ad7,(jn,4),(lg,4),(gp,6),(ij,6),(ew,6),(ml,7),(lq,7),ac3,(lq,8)]
abbrev Iu:=[ad7,(jn,4),(lg,4),(gp,6),(ij,6),(ew,6),(ml,7),(lq,7),ac3,(fq,5),(gp,7)]
abbrev Iv:=[ad7,(jn,4),(lg,4),(gp,6),(ij,6),(ew,6),(ml,7),(lq,7),ac3,(ft,7)]
abbrev Iw:=[ad7,(jn,4),(lg,4),(gp,6),(ij,6),(ew,6),(ml,7),(lq,7),ac3,(rg,5),ad5,(rk,5),ab1]
abbrev Ix:=[ad7,(jn,4),(lg,4),(gp,6),(ij,6),(ew,6),(ml,7),(lq,7),ac3]
abbrev Iy:=[(ef,9),ab6,ab0,(yr,5),(ng,5),(pm,5),ac9,(28353603200,7),(fu,9),(dr,9)]
abbrev Iz:=[(199728,5)]
abbrev Ja:=[(ua,5),(nx,7),ab2]
abbrev Jb:=[(fz,6),ad3,(216372,6),(fg,9)]
abbrev Jc:=[(md,7)]
abbrev Jd:=ai
abbrev Je:=[(ji,6),(ov,5)]
abbrev Jf:=[(443023386,5),(tu,5),(zi,7),(15441978,7),(jq,8)]
abbrev Jg:=[(oc,4)]
abbrev Jh:=[(tm,6),(221512512,5)]
abbrev Ji:=ai
abbrev Jj:=[(ic,8)]
abbrev Jk:=[(52626398321,9)]
abbrev Jl:=[(fg,9)]
abbrev Jm:List (ℕ×ℕ):=[]
abbrev Jn:=[(ow,5),ac3,ad2,(xh,7),(ya,7),(aa4,4)]
abbrev Jo:=[ac3,ad2,(ow,5)]
abbrev Jp:=[(fg,8)]
abbrev Jq:=[(wd,4),(rc,5),(fz,6),(203889,5),(39738149221,7),(wc,7),(xl,7),(oo,4),(o0,4),(39728449893,4)]
abbrev Jr:=[(fc,6)]
abbrev Js:=[(203889,5),(fk,6),(jj,7),(fg,8)]
abbrev Jt:=[(mf,9),(ec,10),ab8,(oq,10),(jp,9),(698784320,9),(pp,9),(rf,10),(51266715695,11),(df,10),ad1,(td,10)]
abbrev Ju:=[ab7,(tg,7),ad0,ac4,ac1,ab0,(xk,5),(ng,5),(ti,9),(jf,9)]
abbrev Jv:=[ab7,(tg,7),ad0,ac4,ac1,ab0,(xk,5),(ng,5),(ti,9)]
abbrev Jw:=[(pm,5),(od,9),(ex,9),(sv,5),(nl,5),(mo,5),(kr,5),(xi,9),(ks,5),(sf,5),ac6,(151032384,5),(9817030656,5),(gx,5),(rm,5),(218157888,7),(lm,7),(iu,7),(ey,7),(14176801600,9),(31625172800,10),(ed,10)]
abbrev Jx:=[(lw,5),(153354249,5),(su,5)]
abbrev Jy:List (ℕ×ℕ):=[]
abbrev Jz:=[ab7,ac1,(tc,4),(im,5)]
abbrev Ka:=[(gm,8),(kf,7),ab5,(fp,5),(kr,5),(iy,8),(ou,9),(pl,5)]
abbrev Kb:=[(sg,9)]
abbrev Kc:=[(rz,9)]
abbrev Fg:=[ac7,ad3,(lu,6),(ko,5),(oe,5),(mo,5),(ui,5),(rz,8),(ir,6),ac5,(js,9)]
abbrev Fh:=[ac7,ad3,(lu,6),(ko,5),(oe,5),(mo,5),(ui,5),(rz,8),(ir,6),ac5]
abbrev Kd:=[(gf,10),(mf,9)]
abbrev Ke:=ac
abbrev Kf:=[(nn,5),(wt,5),ac2]
abbrev Kg:=[(ew,8)]
abbrev Kh:=[(it,9)]
abbrev Ki:=[ab4,ad3,(oi,5),(nn,5)]
abbrev Kj:=[(lv,7),(pj,7),(11980845,8),(vk,8)]
abbrev Kk:=[ab4,(vk,8),ab1,(oi,5),(nn,5),ac0,(ob,6)]
abbrev Kl:=[(ja,10),(rf,10)]
abbrev Km:=ac
abbrev Kn:=[(gf,10)]
abbrev Ko:=[(63250345658,11)]
abbrev Kp:=[(dr,10)]
abbrev Kq:=[(54526156850,9)]
abbrev Kr:=[(s2,9)]
abbrev Ks:=[(fs,9)]
abbrev Kt:=[ac9,(kc,9),(gf,9),(dr,9),(ja,9),(ig,8),(rb,9),(vg,5),(61069069824,5),(mj,6),(zl,6),(174762,5),(rc,5),(jy,6),(zp,5),(lf,6),(vm,5),(vq,9)]
abbrev Ku:=[(lh,5)]
abbrev Kv:=[(xg,5),(ji,6),(tc,4)]
abbrev Kw:=[(vu,6)]
abbrev Kx:=[ab0,ac2,(fy,7),(fw,8),(mt,8),ad4]
abbrev Ky:=[(sf,5)]
abbrev Kz:List (ℕ×ℕ):=[]
abbrev La:=[ad4,(ln,6),(30064887552,6),ab5,(xf,8),(7456512,5),ab0]
abbrev Lb:List (ℕ×ℕ):=[]
abbrev Lc:=[(fr,4)]
abbrev Ld:=[(nm,6)]
abbrev Le:=[(nm,6)]
abbrev Lf:=[ab0,ac2,(31138631680,6),(il,7),(fy,8)]
abbrev Lg:=[(tn,8),ac2,ab5,ad4,(3461952,5)]
abbrev Lh:=[ac2,ad4,ab0,(aa3,6)]
abbrev Li:=[(lh,5),(im,5),(gi,10),ab9,(ez,8)]
abbrev Lj:=[(yw,5),ab5,(fp,5),(lh,5),(fc,6)]
abbrev Lk:=[(lh,5),(im,5),(gi,9),ab9,(ez,8)]
abbrev Ll:=[ad0,(xt,5),ab7,ab0,(kn,5),(oc,5),ac1,(fd,7),(fv,8),(fh,8),(fv,9)]
abbrev Lm:=[ad0,(xt,5),ab7,ab0,(kn,5),(oc,5),ac1,(fd,7),(fv,8),(fh,8)]
abbrev Ln:=[(fx,9),(fu,10)]
abbrev Lo:=[(kh,5)]
abbrev Lp:=[ab0,(o0,4),(il,6),ac2,(fy,7),(fw,8)]
abbrev Lq:=[ab0,(o0,4),(il,6),ac2,(fy,7),(tk,4)]
abbrev Lr:=[(fu,9),ac9,(fh,7),(ez,9),(cr,9),(xr,7)]
abbrev Ls:=[(fh,7),(ez,9),(cr,9),ac9,(fc,6),ab5,(4981952,5)]
abbrev Lt:=ad
abbrev Lu:=[(cr,9),(ez,9),ac9,(fh,7),(fu,9),(xr,7)]
abbrev Lv:=[(gi,10)]
abbrev Lw:=ad
abbrev Lx:List (ℕ×ℕ):=[]
abbrev Ly:=[ab0,ad2,(fu,9),ac2,(xh,7),(ya,7),(16110121920,9),(aa4,4),(cr,9),(kv,6),(6923904,4)]
abbrev Lz:=ad
abbrev Ma:=[(gi,10)]
abbrev Mb:=[(ez,9),(4981952,5),ac9,(fc,6),(fh,7),(cr,9),ab5]
abbrev Mc:=[(ln,5)]
abbrev Md:=[ad2,(kh,5),(ln,5),(ov,5),(mt,6),(xf,8)]
abbrev Me:=[ad2,(kh,5),(ln,5),(ov,5),(mt,6)]
abbrev Mf:=[ac8,(fc,6),(fh,7),(fv,7),ac9,(kh,5),(ow,5),ac3,ad2,(ez,8),(7518056448,6),(eo,6),(md,6),(ln,5),(ov,5),(xy,7),(cr,9)]
abbrev Mg:=[ac1,ab7,(ll,5),(tj,5),(fd,7)]
abbrev Mh:=[(630458725,9)]
abbrev Mi:=aj
abbrev Mj:=aj
abbrev Mk:=[(js,9)]
abbrev Ml:=[(oe,5),(kr,5),(gn,5),(sv,5),(620759397,6),(ks,5),(jj,8)]
abbrev Mm:=[(js,9)]
abbrev Mn:=aj
abbrev Mo:=[(jj,8),(mo,5),(lx,5),(vi,5),(oe,5),(ks,5),ad3,(yo,5),(ko,5),ab5,(fz,7),(lu,6),(903089472,7)]
abbrev Mp:=[(1022607360,9),(fe,10),ab8,(oj,12),(ol,11),ad1,(ec,10),(kc,10),(wz,9),(dg,10),(se,10)]
abbrev Mq:=[(ex,8)]
abbrev Mr:=[(sg,9),(xd,10),(ve,8),(30534647836,9),(5452595205,5),(oe,5),(335626260,5),(14180208653,9),(gh,10),(zx,7),(pc,5)]
abbrev Ms:=[(sw,11)]
abbrev Mt:=[(eb,11)]
abbrev Mu:=[(zo,6),(jx,6),(ik,5),(mv,8)]
abbrev Mv:=[ab1,ad5,ab2,(mq,5),ab4,ac5,(os,8),(rh,5),(it,9)]
abbrev Mw:=[ab1,ad5,ab2,(mq,5),ab4,ac5,(os,8),(rh,5),(ew,8)]
abbrev Fe:=[ab1,ad5,ab2,(mq,5),ab4,ac5,(os,8),(rh,5),(jw,9)]
abbrev Ff:=[ab1,ad5,ab2,(mq,5),ab4,ac5,(os,8),(rh,5)]
abbrev Mx:=[(jg,5),(fj,7),(jd,6),(uk,8),(vx,9),(ff,10)]
abbrev My:=[(ja,10),(iz,11)]
abbrev Mz:=[(dr,10),(iz,11)]
abbrev Na:=[(eb,11)]
abbrev Nb:=ag
abbrev Nc:=[(ja,10)]
abbrev Nd:=[(ix,8)]
abbrev Nf:=[(oz,8)]
abbrev Ng:=[(wz,9)]
abbrev Nh:=[(ig,9)]
abbrev Ni:=[(66588499968,10)]
abbrev Nj:=[(ie,9)]
abbrev Nk:=[(ie,8),(ex,8),(nn,5),(im,5),ab6,ab3,ad6,(886259712,6),(nx,7),(ld,7)]
abbrev Nl:=[(du,11)]
abbrev Nm:=[(s2,9)]
abbrev Nn:=[(fs,9)]
abbrev No:=[(rc,5),(ie,8),(ja,9),(pv,9),(vq,9),(rb,9),(dr,9),(ef,9),(ig,8),ab6,ab3,(vc,5),(zu,5),(fc,6),(ow,5),(ly,6),(886050048,5),(ry,5),(374867328,5),(15270936576,5)]
abbrev Np:=[(s8,4)]
abbrev Nq:=[ab0,(s3,5),ab7,ad0,(pw,6),(fs,9),(s8,4),ac1,(wp,6),(64424759040,9)]
abbrev Nr:=[ab0,(s3,5),ab7,ad0,(pw,6),(fs,9),(s8,4),ac1,(wp,6)]
abbrev Ns:=[(lr,10)]
abbrev Nt:=[(lr,10)]
abbrev Nu:=[ab8,(fe,10)]
abbrev Nv:=[(od,9),(sg,9)]
abbrev Nw:=[(mu,6),(lm,6),(kf,6),ab3,(il,6),(gm,6),(iy,6),(ip,7),(mx,7),(kr,5),(fp,5),(ou,8)]
abbrev Nx:=[(mu,6),(lm,6),(kf,6),ab3,(il,6),(gm,6),(iy,6),(ip,7),(mx,7),ab5,(ip,8),(mz,5)]
abbrev Ny:=[(mu,6),(lm,6),(kf,6),ab3,(il,6),(gm,6),(iy,6),(ip,7),(mx,7)]
abbrev Nz:=[(jj,7),(zm,7),(fk,6),(ph,6),(lu,6),(vh,6),(lv,6),(vb,8),(dg,9),ab8,(js,9)]
abbrev Oa:=[(jj,7),(zm,7),(fk,6),(ph,6),(lu,6),(vh,6),(lv,6),(vb,8),(dg,9),ab8]
abbrev Ob:=[(St,5),(255651840,7),(vj,8),(ue,5),(vn,5)]
abbrev Oc:=[(ox,5),(px,6),(re,6),(rg,5),(15441978,7)]
abbrev Od:=[(re,6),(xu,5),(rg,5),(wx,5),(ox,5),(px,6),(ic,8),(vv,8),(15445690,9),(sy,9),(lf,7),(ic,9)]
abbrev Oe:=[(re,6),(xu,5),(rg,5),(wx,5),(ox,5),(px,6),(ic,8),(vv,8),(15445690,9),(sy,9)]
abbrev Of:=[ab9,(s7,12),(cx,12),(1039650877,11),ad1,(27269529625,9),(64340623419,10),(wn,10),(cv,10),(67628433470,11)]
abbrev Og:=[(fs,8),(fx,8),(fg,9),(vx,9),(rj,8),(aa3,6),(13847808,6),(9853248,6),(pt,8),(gi,9),(ri,9)]
abbrev Oh:=[ab9,(jg,5),(uk,8),ad4,(iz,11),(fx,8),(rj,8),(sj,8),(mi,10),(py,11),ab5,(nn,5),(oi,5),(pt,9)]
abbrev Oi:=[ab9,(uk,8),ad4,(ff,10),(oa,5),(fx,8),(fs,8),(sj,8),(wk,11),(py,11),ab5,(183040,5),(216320,5),(pt,9)]
abbrev Oj:=[ab9,(rj,8),(mi,10),(fx,9),(fs,9)]
abbrev Ok:=[ab9,(jg,5),(uk,8),ad4,(iz,11),(ff,10),(rn,5),(oa,5),(fx,8),(fs,8),(rj,8),(sj,8),(mi,10),(wk,11),(py,11)]
abbrev Er:=[(se,10)]
abbrev Es:=[(ol,11),(js,9),(688036457,9),(42530245095,10),(sd,11),(cv,9),(51254397935,12)]
abbrev Et:=ae
abbrev Eu:=[(630610240,9)]
abbrev Ev:=[(pw,6),(zl,6),(kf,7),(vf,6),(203840,5),(mf,8),(956538432,8),(51539807232,5),(rm,5)]
abbrev Ew:=[(ot,10)]
abbrev Ex:=ae
abbrev Ey:=[(jd,6),(zr,7),(oi,5),(mq,5),(yw,5),(lh,5),(md,6),(uh,8),(jl,8),(ri,9),(630458688,5)]
abbrev Ez:=[(du,11),ab8,(di,10),(dn,10),(td,10),ad1,ab9,(fe,10),(ty,10),(42540468711,11)]
abbrev Fa:=[(ts,9),ab8,(di,10),(co,11),(s2,9),(oj,12),(ol,11),(jp,9),(df,10),(wf,7),(63265546240,10),(46892497600,10),ac9]
abbrev Fb:=[ad1,(ol,11),(ig,8),(es,11),(co,11),(ou,8),(vd,8),(oj,12),(s7,12),(64340868800,11),(vw,11),(dr,10),(23997187456,8),(jp,8),(ty,10),(dn,10),(183040,5)]
abbrev Fc:=[(td,10),(gf,10),(me,9),(cv,9),(oj,12),(js,9),(954207800,8),(ve,8),(dk,10),(xd,10),(55616683251,11),(jb,9),(zn,8)]
abbrev Fd:=[(it,8),(gh,9),(se,9),(wu,9),(cv,9),(1056694334,10),(df,10),ab8,ad1,(oj,12),(s7,12),(cy,12),(33294250015,11),(ol,11),(ec,10),(cx,12),(ez,8),(dg,9),(ie,8),(dn,9),(xw,9),(ot,9),(tz,7),(wm,9),(55616679987,9),(vb,8),(vr,7),(xc,9),(gf,9),(pv,9),(rb,9),ab6,ab3,(gp,6),(jy,6),(vh,6),(lm,6),(jx,6),(fz,6),(23991418902,6),(ud,6),(vm,5),ad2]
lemma b6:((((((((((O (U 0x4954d64974d279b7dc85d8988d981a8898ca78b7c68478087cf8508918cc78d80e8c37847c5840881802) lh gx ak ak)&&(O (U 0x3533943d54164523178de3473883c940a30644b44c140758) mm lh ao ak))&&(O (U 0x80d51109068c20f4e306265e1e10530945971167122951057402c371d19b28b) jg mm ap ao))&&(O (U 0x424e07d41c865a34e5615a249e5e3) jg jg aq ap))&&((((O (U ns) jn pg ak ak)&&(O (U 0x1521160170d50530948de45841c31d3db35939a00c1101510cf04d08e2c6) zt jn an ak))&&(O (U 0x1c03424c36447c530848960a78b48c4cd3ce54f6d08515546968176da89d860) tj zt aq an))&&(O (U 0x40d40e41171f6606a376261e6e17537146576966126d56817427056446006c328728828b) ro mm ao ao)))&&((((O (U 0x7ce8118908cd84f78c8e07e31da21d29c2d925b1982d41d7296213255192042045) ll ro al ao)&&(O (U 0x66235e1e00614e31cd69038c20e08f51160a20600948b69811b59d080545512) nz ll aq al))&&(O (U uy) oa nz aq aq))&&(O (U 0x1e235e6600614e319060e00f49170810958b09b51d545) 20401095872 ll aq al)))&&((((O (U 0x1d951281e21868608038c5d48e02da74814244e5d68e22dc74a14445025b) 40802191744 nz aq aq)&&(O (U 0x1d43550567d265735f2603e10e23de6e338908a38668b04d08e40f1100cc7116416827031446c074571b758) 40802189350 pg aq ak))&&(O (U 0x1d43550567d265735f2603e10e23de6e338908a38668b30f01061100370561b) 23622320150 pg aq ak))&&(O (U 0x4553d641731235339441b45c3dd31835939a2c92ca1431448e18e2) gv gx ao ak)))&&(((((((O (U 0x30f3100030046157576d671269465319b2dd25c29821a1d97a17a2) 553785408 gv ao ao)&&(O (U 0x40c03103cc49c55859b51a4d95dd7a285e54a5864895084c75cb) ob tv ao ao))&&(O (U 0x5cf49155058c50e4cd4835855c45405024c15955974962db19d25c29821a1d918928b8e17a37a2) fz ob ak ao))&&(O (U 0x1d33540551d67d265725f3e00e10620de6e320738808934a3c668b40e10f04c71110110200360569971a61b) po fz aq ak))&&((((O (U 0x5305904709281e51868620038c1148a059a70828240e71629c10a15715d14b0d50db0c9) mw po aq aq)&&(O (U 0x2022431c12841802c5) fc mw aq aq))&&(O (U 0x2142551d31448e22d65ca75c4501408de5d22c675844c2d7) jy mw aq aq))&&(O (U ns) fk fz ak ak)))&&((((O (U 0x59359449671f6606e162269e7636077086c968a64674b68d60e6cf65070c7516416826c370460074571971a61c) mz lh ak ak)&&(O (U ut) fp mz ak ak))&&(O (U 0x5d614a10b0880c90060471221630a00e101e05f15c11d09a0db018059450) yo fp ak ak))&&(O (U 0x49549701b11c0dd15805909a14910a00b0c604708830f3117a17a3) ui gx ak ak)))&&((((O (U 0x4955d649731b45c3dd41835939a4093ca30b44634738844f3103110031440057a18e27a3) 8788032 gx ak ak)&&(O (U 0x49425b19a21829c1d92dd3e132039e42235f463002) 4527168 mz ak ak))&&(aN.all (fun a=>ak.contains a)))&&(ak.all (fun a=>a==ce||aN.contains a)))))&&((((((([ce].all (fun r=>(ce::[]).contains r))&&(O (U 0x6551d47d24d635305725a85865c3d90dd0e12e08de06245f1630c918814644a30700b44e04c350111142044) oy lz aq ak))&&(O (U 0x5022145432554c11d34847a219600a61c3101801925c52d7) fx oy aq aq))&&(O (U 0x8cd80e7d189078c84f15f0a006312201e0e17536946577166126d51412c7) ik mm al ao))&&((((O (U 0x5dd4d951a49859c55b5cb4c750848658a549) rk ik al al)&&(O (U 0x8968d78148557d279370a74b6886c964660704034c) rd fz al ak))&&(O (U 0x7a089e0021005dd4d949a59851c55b5cb4c758850648a54930e40c) jx rd al al))&&(O (U 0x601140c801a14e1e129519b2cf8937998cd49c5d074c) mv oy al aq)))&&((((O (U 0x5d63db45c41d31835939a2ca1448e2) gv gx ak ak)&&(O (U 0x2552d61972921d32143db45c31d41835939a18a18b3103111440058e27a3) 721599168 nx aw ak))&&(O (U 0x34b30738a4063c84497d178d81088c84e8cf89d8198dc8587da79b82385f86281e0450010840800c24d7493516512554) wf 721599168 ao aw))&&(O (U 0x4004334c34f89c7d879b81a8598dd5a24de4a152055f5e358a4865495084c75cb4d24d5) nx wf ao ao)))&&((((O (U 0x54e5115905cd4cf48c4e05635a251f5e149e6da6dd6d95d44d755324824b2470c20c50c1) ld nx ak ao)&&(O (U 0x7928968d78558137d469938d081207) ld ld al ak))&&(O (U ni) gi jb aq al))&&(O (U 0x473410063000883825d68e275c14a4442d044b4450c93c3) 41886157287 gi aq aq))))&&(((((((az.all (fun a=>ay.contains a))&&(O (U 0x7556146526d66937178db79a7d885c81989d16102005e0e209f1232c91881c62ca14f00e04c0d008d111103042040144) ww nf bf az))&&(O (U 0x85544e1428d45e075a2c840c10089259e7182864501445d68e275c2ca7d3) ix nf az az))&&(O (U 0x58d40128789311971f49130518b79701d62379048418a61631c02200f60318931579b4a150e50281481a) ww ix bk az))&&((((O (U 0x7156146526d669375789b79a7d885c8198dd2a11a01de26221f2e34093083463ca38744b40f34e34c103002040) o5 nf bl az)&&(O (U 0x6dd61c6d86d93943d731645241335580e8517908cc88d7cf8028858447c08c178380878b7ca8868478c9) ij fk bd aN))&&(O (U 0x1150d415209605301771b71a7582a12602de2221df1a320928808f10e00c0d004d151140) fz ij aN bd))&&(O (U 0x5d614a10b0880c90060478e211c15d09a0db018059144450) je fp ak ak)))&&((((O (U 0x10a14b0880c900604711c15d09a0db018059) 18258067473 fp ak ak)&&(O (U ut) 54774205632 ld ak ak))&&([ce,cj,cd,cb].all (fun r=>(ce::[cj,cd,cb]).contains r)))&&(ak.all (fun a=>a==cd||bl.contains a))))&&(((([cj,cd,cb].all (fun r=>(cd::[cj,cb]).contains r))&&(ak.all (fun a=>a==cj||bk.contains a)))&&([cj,cb].all (fun r=>(cj::[cb]).contains r)))&&(ak.all (fun a=>a==cb||bf.contains a)))))=true:=by decide +kernel
lemma c2:(((((((((([cb].all (fun r=>(cb::[]).contains r))&&(O (U 0x3546550567d21d73206210221a344874914a68f090703) dv dv aq ak))&&(O (U 0x1e36604de0623612857025804032dd1d92da5d829c45b20b506389517315391) lf rd aq al))&&(O (U 0x1448e25d62ca75c4501408de5d22c675844c) jx mw aq aq))&&((((O (U 0x8937998c780184d7127466806cc1141480ce4168626dc44a0c43d03d78636dd3cb0c55513c9) ra mh al aq)&&(e0 ra 11 14 (B 2015)))&&((B 2015).all (fun a=>al.contains a)))&&(O (U 0x79279878c7807867d54db64f3430491e181651c69038408a22221781d51168538b0a31d37d91cd7c109421a80e) oz ix bs az)))&&((((O (U 0x8527968d78158937d46de6227636a171f66065869c69b6993cc3d038f38d0c00c408308124624a209207) ke ss X X)&&(O (U 0x36345f3a031e3e24214453413823004043c34dd5d951a49855c59b34b4473883063ca409) ft rd ao al))&&(O (U 0x64d68e71175060c6cf8a35976416827457046006c371d28b) gq ft ar ao))&&(O (U 0x7934941953166120177a01e136265e06364760860938a68608b64d68e60f6106cc0d16416c268360470060571a758) og ss X X)))&&((((O (U 0x8067d28c085888c68765374185f6d970d6942c225a28e6d55c358f757111716) 11995709440 og X X)&&(O (U 0x1d43556567d20571df2203a16a221e0a364728840970a68610b40e6d06cc0d16416826c360470070561a75c) 20719861760 pg aq ak))&&(O (U 0x4944967a07a218818a64d60e6cf69070c7516417026c3604680745) lp fj X X))&&(O (U nq) nd po aq aq)))&&(((((((O (U 0x59289e71828610040c) 23991418880 nz aq aq)&&(bs.all (fun a=>ar.contains a)))&&(bs.all (fun a=>aq.contains a)))&&(O (U 0x5d355445f3e03a142231e3633473883c940a30644b44d3ce1410c27596da) 1039650816 kb (B 2031) bs))&&((((e0 1039650816 10 14 (B 2031))&&(O (U 0x5024884da58e5e05545c07867d888c8de8525445ca05c5501620d68458cb1dd5d12574c37c965b04f1e16554c1359) im gn ak ap))&&(O (U 0x4944967a07a218818a30e31000200461a61c) fq im ak ak))&&(O (U 0x4523164173953d335441e46232336139f3e031841c45d3db35939a44c45038f38d1401440830812c62ca209207) nn fq ao ak)))&&((((O (U 0x30f7a161b495189003) oi nn ao ao)&&(O (U ru) pi oi ax ao))&&(O (U 0x5516d70c53dd24b8636d03d60c455c24a86248c6124cd65350e694) gl pi ay ax))&&(O (U ds) md fc X X)))&&((((O (U 0x2c61525c08de75844c0530942c95d51438e175b44f157116) jy md X X)&&(O (U 0x8a010228859471a40e) lf jy X X))&&(O (U uz) re lf X X))&&(O (U 0x30d00118761379949f7578dd71689c30f00318979549b62169481a) fk re X X))))&&(((((((O (U uu) tx fk X X)&&(az.all (fun a=>ao.contains a)))&&(O (U 0x7d38148558967928d7) jc gl al ak))&&(O (U 0x3e342246135f31e3a00c524b6dd557) jc jc ao al))&&((((O (U 0x44e1425d48e075a2c84501445d68e275c2ca) wq nf az az)&&(O (U 0x3953144523d641335769b61a75875c7592211a02de26229f1e330944834638a3c740b08f00e14c0d010d051103102100044141) wt pg ao ak))&&(O (U 0x30f0037954a161b18944e1428d45e075a2c840c10089259e7182868967d3) pb rr aF ay))&&(O (U 0x5526d83cc0c024685e4d665c3500441ca7e2) 11182080 pb ay aF)))&&((((O (U 0x7937d48558168928d789f7a018718818a30d30e31000100200461961a61c) jw wo az az)&&(O (U 0x2530d46d68523d719f0206223232871086c970a60640b40d14e750101684719) mi dk bf az))&&(e0 mi 10 14 bf))&&(O (U uy) md po aq aq)))&&((((O (U 0x8621268081e51838c0470536416880940c90d56c314b15774510a116704) oc og X X)&&(O (U 0x8137998878c184d51281e5185865c054c2148a059a2882c224e29c7446d02d72dd0d125525b) fx jl al aq))&&(O (U nv) fs fx al al))&&(O (U 0x4233e236145f39e3203c53444434013003827116d064f74d68c60e58b54a4c95c75064885574d6) ts fs ao al))))&&(((((((O (U 0x30f7a121a2dd29c1d919b258495003) pp ts ao ao)&&(O (U 0x3621de6600614e328c70e10f59164770a20668808950b69801b49d080545512) rn ll aq al))&&(O (U 0x35345f3193873c140d4125de41850654058c3942e039a24228e4568e25dc2ca8448d04577636c53d56e13db) 51552390144 th ao aq))&&(O (U 0x32345f36039e4223e14855c14c250058454339d31945a35841c3db18b18718851749335138d30e) 35442268224 ta ao al))&&((((O (U 0x31345f3994073c15de5185865405d48e08da88884244e2e22dc2447636c56e1) 36516276352 th ao aq)&&(O (U 0x40b70758688810974d5cc8ce14f15d6d911c55885a0db1630df1224de0e00615c55415844804c2483553512) 15445632 wi ax ao))&&(O (U 0x431061c7a248a5865495084c75cb) ir tv ao ao))&&(O (U 0x8cd14e2d05cc74f0601e24de66101419661520468325c) 11451072 wh ax ao)))&&((((O (U 0x4527585cc1402c68de3d535665c4d00441ca7e2394) 9318400 pb ax aF)&&(O (U 0x5d345f2d98c774114d59241e29888670010c5d41608da4482c274e12211c40a40476345d14b4453e125b3c93c3) 208000 nz ax aq))&&(O (U uu) 818085888 gv ao ao))&&(O (U 0x5cc8de2c675845214059050e4cd54f) pb pb ax aF)))&&((((bd.all (fun a=>ao.contains a))&&(bd.all (fun a=>ax.contains a)))&&(O (U 0x59371f89928710140d5526de8582460c03cc5548606da2480c23ce7636e1) 62292467712 sc bd bd))&&(O (U 0x89371f59928710140d8526de5582460c03cc7145a089a28810240e6d656285c24a0c43d08d77636d56e1) 61218459648 sc bd bd))))=true:=by decide +kernel
lemma c5:((((((((((O (U 0x19349f79960700130d25255e8586c60c03cc21422021a8566e225c54a0c43d02d72e32dd) 46171077312 sc bd bd)&&(O (U 0x79349f19960700130d85255e2586c60c03cc85456025a6c80c23ce89629c8d72dd) 61203521088 sc bd bd))&&(O (U 0x6dd6d86d93943d74164523133553513cc2022452842c01811c31cb24686385e85f) ly fk bd aN))&&(O (U 0x26122019e2a21df2e3) 10918464 ij bd bd))&&((((e0 vp 11 14 bd)&&(O (U 0x6536947156d66127571df2202a126219e2e340f103) lr dk bo az))&&(O (U 0x45f1628de2e05e176330d01074c18e48f61118708a2c650968b4990dc5d851a55b55d0011405835855535d2) wy lr bR bo))&&(O (U 0x1c12021802c5284243) ms wy bL bR)))&&((((O (U 0x1028a059428841a70e3db3591408de5d22c645874c) ff ms (B 2045) bL)&&(e0 ff 10 14 (B 2045)))&&(O (U uv) vl ji ak ak))&&(O (U 0x5da51d49c5584d959b1540970160d205311544e3103cc1422c818a2468e07a285e) yz vl an ak)))&&((((O (U 0x7927d38148558968d77987d981a85b89c8dd) px yz an an)&&(O (U 0x8a31057117506cf64d60c68e74b70a6c964760668871d597) vu px an an))&&(O (U 0x8dd8cb3d05560c485c6ca26225b8497987867d97c781a808) jc pi ax ax))&&(bj.all (fun a=>an.contains a))))&&(((((((bj.all (fun a=>ax.contains a))&&(O (U so) io mg bc bj))&&(O (U 0x40e29159070d88f10c7201e34e265f66105e11a19d49c61905b018594217113495092288187189146102003) rl mg bg bj))&&(O (U 0x2548526d63d30d729a89841911d26122021e2a239f0a318830700b30e051002) io rl aN bg))&&((((O (U ky) ex fx au al)&&(bl.all (fun a=>au.contains a)))&&(O (U 0x51521439281669309781b29a41889c89911d3a11a031e32241f0232093c638a3c70cb38f34c051083040044) io rl bh bg))&&(O (U 0x55148559d4cb5236d060464a6a23033493a104609e21f) fr pi ak ax)))&&((((O (U 0x51569b82120938f083) mo fr ak ak)&&(O (U 0x64d60e75171068c6cf7a04946416827457046006c361a188) tm ji ak ak))&&(O (U 0x69d39108520b517823) ud tx X X))&&(O (U 0x54350240c58011289e7182865c54c1) iu ud X X)))&&((((O (U 0x80f5033950a169b20908e81488c58041211e7182861108968d15c58d77cd4c17d3) ey ud X X)&&(ak.all (fun a=>a==cc||bh.contains a)))&&([ce,ch,cc,cd].all (fun r=>(cc::[ce,ch,cd]).contains r)))&&([ce,ch,cd].all (fun r=>(cd::[ce,ch]).contains r)))))&&((((((([ce,ch].all (fun r=>(ce::[ch]).contains r))&&(ak.all (fun a=>a==ch||bc.contains a)))&&([ch].all (fun r=>(ch::[]).contains r)))&&(O (U 0xd501605711209315461c65d6990c910a08b00614704831035138d0047a27e381f) vt ed an ak))&&((((O (U 0x4d08e11115000c0cf05f0a016312201e0e159710571d28b) ko oi an ao)&&(O (U 0x5c04c15425034845852c62482ca44c3ce4505925d67586da75c8de8608e2) gk ko ak an))&&(O (U 0x8937948558d67d28178df8e08e28de1070080c914a04608b40d30e45044c14114214414071961a75c758) eo ew al ak))&&(O (U 0x61f6626de6a072176330d3103cc18718a2466d961c0010040c0493496552) mr eo ar al)))&&((((O (U 0x9c21d39881b51910a10b40688958708801001178f48d1448c35c18e255f5d6) zx mr ap ar)&&(O (U 0x1422c875a44e8e05d4) ph zx ax ap))&&(O (U 0x10210328828940e40f6126537146956d67576da71b8a08a1) lw ko an an))&&(O (U 0x7046c06036826417453cc85e246552) lw lw ar an)))&&((((O (U 0x1b0dd09a05915811c30f31114300518918b4954977a17a3) 822083633 lw an ar)&&(O (U 0x8338f69b821209515) sh lw an an))&&(O (U 0x530d40951161520178608de2482c664d6ce68f71074c611) gn gl an ak))&&(O (U 0x3c03013823434044453463c738830940a44b55255385879981a7db89c8dd7de85f) eg gn ao an))))&&(((((((O (U 0x60e75171064d68f6cc6e076372265f62169e494495188189002003) nl eg ar ao)&&(O (U 0x59a51d5dc4984d955b5d459710e09115000c04d0cf14210528828b8a08a3) lx nl ak ar))&&(O (U 0x1120161570d505309489e71840c286) lx lx an ak))&&(O (U 0x1442ca4505d675c8e2) nj ko an an))&&((((O (U 0x81e64d71068c60e6cf7514c758a5064885495cb4c15844805025435c5512) lp eo al al)&&(O (U 0x3de45f3a13203624230c01410831442462c72092ca5525d35155d639841931b3da45c35d) ii lp ao al))&&(O (U uv) pj ii ao ao))&&(O (U 0xcf15109000c10e04d6d575769661271465320a822) lu pj an ao)))&&((((O (U 0x8482220a3906536126967577146d5) lv lu an an)&&(O (U 0xc21442482ca60c64d6ce68f7507115545d68608e2) zo yz an an))&&(O (U 0x5548602483ce0c26da) zj js an an))&&(O (U 0x4df5205e35a249e561) jq mg bj bj)))&&((((O (U 0x2142d72961d3255192) dz eg ao ao)&&(O (U 0x8d17cd80f84e78c89069b209083515) dz dz al ao))&&(O (U 0x5804c15025434845c54864c750854958a5cb40c59271889e) iv ko ak an))&&(O (U 0x8968d78548157d27932481c66da6580c20403ce34c) fo iv al ak))))=true:=by decide +kernel
lemma b3:((((((((((O (U 0x82281e39038c20a20669c698084080516512) gr fo al al)&&(O (U 0x40c10059289e718286) xg rr ay ay))&&(be.all (fun a=>al.contains a)))&&(be.all (fun a=>ay.contains a)))&&((((O (U 0x5d45d28e08de0471480c910a08600b44e44c00214075a758) 62277263418 jf be be)&&(O (U 0xf49179060c18e60d5458446c02426c185559789671229479325b29d81c69821a19978b7ca1c88a37de7e0) jw 62277263418 bj be))&&(e0 s4 11 14 bj))&&(O (U 0x5cf7502cc14e8cd4832c56041801827816d625225485329829a89920680781e) jp ts ax ao)))&&((((O (U 0x7577458dd3d06d654485c24a0e28556c36126007986536417d969468281a) mf jp ax ax)&&(O (U 0x48f5515905cc50e4cd1832452842c02021c15d54972db19d29c25821a1d97a17a3) ly fk X X))&&(O (U 0x49519b29c2dd2581d921a30f0037a1) ir ly X X))&&(O (U 0x4965d27a28de3473883c930a44640b64d68e6cf61074c7116416826c370460074561c758) pl gl ak ak)))&&((((O (U 0xc910a14b0060470880cf11015100c04d08e) ua pl ak ak)&&(O (U 0x5804c15425034845c528624840c3ce7186da89e860) su ko ak an))&&(O (U 0x2546d23d68530d70db2da75845c8d915d1e08de3620632c638a08b0cf08e14c15004d011144) 174720 mz ay ak))&&(O (U 0x24e8516d054d0cc2e07625df15e29a5991182142d72962132550921c8046042) mj ii ay ao)))&&(((((((O (U 0x531140d50960121578a00470880c910a00614b04d10e0cf09000c15171a) ox im an ak)&&(O (U 0x2c11c028418524220345f35e4223233e03a11872c630d44c5d35d25547597586da) 216320 ox aw an))&&(O (U 0x18b18720a61174d69064c70e6cf65d6197a379f822005001084497493516) kr 216320 aw aw))&&(bi.all (fun a=>aw.contains a)))&&((((O (U 0x79981a7d88dd85c89b30d3d00010c418724a493556) eo mr bg bi)&&(bg.all (fun a=>ay.contains a)))&&(O (U 0x74d5cf14e8cc2d061f4a10201a24db05a1dc5cb4c75490c848654a503504595) it ig bh bg))&&(bh.all (fun a=>ak.contains a))))&&((((O (U 0x5513d70c56dd24b86359048c4cd50e) ix ix bf az)&&(bf.all (fun a=>ak.contains a)))&&(O (U 0x6537573d00c424a6d655c862612694) ix ix bo az))&&(O (U 0x4163d739445531235324b8636dd0c5) jq jq bl bo)))&&(((([ce,cc,cd,cb].all (fun r=>(cd::[ce,cc,cb]).contains r))&&([ce,cc,cb].all (fun r=>(cb::[ce,cc]).contains r)))&&([ce,cc].all (fun r=>(cc::[ce]).contains r)))&&(O (U 0x31301449519661279739f0a002122269e0a34471486892ca74608b04e30f45064c0516410c26036846c06c575b61c) cs ec aF ak))))&&(((((((O (U 0x58629210089e71840c4c75085495cb) cs cs au aF)&&(O (U 0x7d11cf04e64c4d02e116075e5e219b01a49c14b04720908800650a083544515) cs ec ay an))&&(O (U nq) lk jl aq aq))&&(O (U 0x6957146126d675365771b71a3a142031e3e245f3632092882c708f10e00c0d014d051141) rt fz ar ak))&&((((O (U 0x5534954966df6a062166271e76324718918a3cd30f3100c100300461971b) uh ex ak ak)&&(O (U 0x1cd20e2d129018c24f1c12022c5284180243) jl uh ak ak))&&(O (U 0x7566977146d56126532ca20b8e282369c69d144085450391) lk jl ar ak))&&(O (U 0x2432c52021c1180284) sf lw ar ar)))&&((((O (U 0x69b69920920738f38d08308182181f515513) kr sf ar ar)&&(O (U 0x7027486ce6606145805c654c4de14a0d00622511e3361) mo gn ar ap))&&(O (U 0x20e2d129018c1cd24f2022c52841801c1243) sv nl ar ar))&&(O (U 0x65f6226de6a07217633103cc18a2466dc6d80040c0496552) pm dz ar al)))&&((((O (U nr) ks nl ar ar)&&(O (U sk) 357912576 pj ar ao))&&(O (U dm) xi od ar ar))&&(bk.all (fun a=>aq.contains a)))))&&(((((((aN.all (fun a=>aF.contains a))&&(bh.all (fun a=>ay.contains a)))&&(O (U 0x6de71f6216606a27630c010110224628728855259359469971a3cc40d40e) mu lp X X))&&(O (U 0x2d62971942552121d38e27a045c41d31a3db3983594044453823c330034145030e) mj mu X X))&&((((O (U 0x5cb4c754950848658a5c54c1543502480584) ii mj X X)&&(O (U 0x4d64d265c6588497ca8cb88678780835034c8437848c57c0881802) ft ly X X))&&(O (U 0x5d65d28e28de3473883c944a40630b31044c14414075c758) jd fc X X))&&(O (U tr) ig ie X X)))&&((((O (U 0x8228de64d69074c70e6cf61104708a1461080c900b5165d2) tf ig X X)&&(O (U 0x5025434c14847a201618a61c3105c5) te tf X X))&&(O (U 0x5542488606da0c23ce) 6555200 iv ak ak))&&(O (U 0x49449570a74b6086896c66477a07a16da61b00200330e30f) nd fc X X)))&&((((O (U 0x1802842c52431c1202) vi lx ak ak)&&(O (U 0x8532543d56d63d20d71e036166235e06364728840970a6c610b64d70e70f69068c0911021037447406da61c) tz mx X X))&&([ce,cj,cc,cd].all (fun r=>(cc::[ce,cj,cd]).contains r)))&&([ce,cj,cd].all (fun r=>(ce::[cj,cd]).contains r)))))=true:=by decide +kernel
lemma b7:(((((((((([cj,cd].all (fun r=>(cd::[cj]).contains r))&&([cj].all (fun r=>(cj::[]).contains r)))&&(O (U ds) cs cs aw ak))&&(O (U 0x7d28968d785579381465834c0401c6) fq fq al ak))&&((((O (U 0x7a281e64d61068c70e6cf75118a20669c698004080496512) tg eo al al)&&(O (U 0x8537948d58167d28978df8e08a17a23c730844938a34640b6cd60e74f69064c7117016c268364474060569975a61b61c) ti lz al ak))&&(O (U 0x81e4cd59050c48e54f5d164770a6866086c974b4c15844805025435c5512) lk ti al al))&&(O (U 0x1801c12022432842c5) 29444015808 tf X X)))&&((((O (U ux) kf mu X X)&&(O (U 0x8557d48128967938d765a6587a07de1c81c634e34c042040) gq ey X X))&&(O (U 0x8847807c38428018c529018c1cf24e20d2d165b65a8217e02091c84d54d4) rt ud X X))&&(O (U 0x5548602483ce0c26da) iy gm X X)))&&((((O (U 0x3003063413473823883c33c940440a44544b) vn vo X X)&&(O (U 0x75a61c1540970161120530d544e3102c818a8e07a2) tu vn X X))&&(O (U 0x69d71824f2112ce1cd28c1905435055c24c158048482389e) ue tu X X))&&(O (U 0x6126532887141028a059a40e2895951038a171b40f28b7171058a359d411) 323749056 ue X X)))&&(((((((O (U 0x2485540c28606da3ce) St ue X X)&&(O (U 0x25b2dd21a1d919829c) vm tu X X))&&(O (U 0x5cd2c17474531598df5512456cb3d70dd86359028470a54f48c18060650e202688) ry vm X X))&&(O (U 0x4d74d265d6581cb1c635134c0450407e37de) zu ry X X))&&((((X.all (fun a=>a==cl||ak.contains a))&&([4032,cl,cn,ci,ce,cj,cc,cd].all (fun r=>(cl::[4032,cn,ci,ce,cj,cc,cd]).contains r)))&&(X.all (fun a=>a==ci||al.contains a)))&&([4032,cn,ci,ce,cj,cc,cd].all (fun r=>(ci::[4032,cn,ce,cj,cc,cd]).contains r))))&&((((X.all (fun a=>a==4032||aw.contains a))&&([4032,cn,ce,cj,cc,cd].all (fun r=>(4032::[cn,ce,cj,cc,cd]).contains r)))&&(X.all (fun a=>a==cn||ar.contains a)))&&([cn,ce,cj,cc,cd].all (fun r=>(cn::[ce,cj,cc,cd]).contains r))))&&((((X.all (fun a=>a==cj||aq.contains a))&&([ce,cj,cc,cd].all (fun r=>(cj::[ce,cc,cd]).contains r)))&&(X.all (fun a=>a==cc||ay.contains a)))&&([ce,cc,cd].all (fun r=>(cc::[ce,cd]).contains r)))))&&(((((((X.all (fun a=>a==cd||au.contains a))&&([ce,cd].all (fun r=>(cd::[ce]).contains r)))&&(X.all (fun a=>a==ce||aF.contains a)))&&(O (U jt) jr cs X X))&&((((O (U 0xc801a14e0601146c674c65e71254a5d04e23cb3631e1) ec jr X X)&&(O (U 0x9b01d05a1191580dc04f15110e0cd00c0905034854c25815c054420918b1c82878217a37e089f) tw yy bd aN))&&(O (U 0x8d17cd80f84e78c89069b14b0470890c800610a515) pc dz al ao))&&(O (U 0x88e7d18508cd80f78c86086271a65d6dc5944d75562881cb24a1020450c4) jd ft al ao)))&&((((O (U 0x4710a0060880c914b05911c01809a0db15d) 15032442894 eo al al)&&(O (U 0x8e044e04710a0061480c908b05911c01809a0db15d1425d4) gp eo al al))&&(O (U 0x5c04c15025434845852c62ca44c4505925d675875c8de8e2) nj ko ak an))&&(O (U 0x8938547958167d28d729f2601a12221de2e324724828918a40d3ce30f3101010c20030047196da61b61c) 49404182574 jj al ak)))&&((((O (U 0x6d30d48562523d761f0202617a219e3236470486c960a64634b74d14e31074c681004680719) di oq aF al)&&(bt.all (fun a=>aF.contains a)))&&(O (U 0x8d37948158567d289745f3203a13e235e4233c744834930a40638b74d60e68f6d064c7116016c2703744680645) tw jf bn be))&&(O (U 0x31a45d41c3983593db4940021887a0) nl nl ao ar))))&&(((((((ao.all (fun a=>a==ch||bn.contains a))&&([ce,ch,cc,cb].all (fun r=>(ch::[ce,cc,cb]).contains r)))&&(ao.all (fun a=>a==cc||az.contains a)))&&([ce,cc,cb].all (fun r=>(cc::[ce,cb]).contains r)))&&((((ao.all (fun a=>a==ce||bt.contains a))&&([ce,cb].all (fun r=>(ce::[cb]).contains r)))&&(ao.all (fun a=>a==cb||bd.contains a)))&&(O (U 0x32361f0201a24a138568120450335d1dc4db40b5893d7) oq di ax ao)))&&((((O (U 0x8ce2d014d74f5cc22209f6a151e25c0d9558196013107) 698784320 ts ax ao)&&(O (U 0x8d31547552d64520606611e235e10870940600e60f6410c26c37046007456da) pp lz ax ak))&&(O (U 0x40b70758a88610858974d5d08cc14e5cf4dc7d805a4db4a20204a1504503556) rf di ax ao))&&(O (U 0x5c61522c08de75844c4c70535080945490d558b1172858a371d411) 46182170667 rl bh bg)))&&((((O (U 0x8d67978947d58128532ca18b1881c976262372066169e6df45c31d41a35b3983d9144005002043) wv ix bf bo)&&(O (U 0x69309f51980720138d61201e0062200887561625dc8ca2c44506d70e355d84b2453d16d5) sh fq ap aq))&&(O (U 0x1422c85da74e4608d449848c49e0c424a55c6d03e28568dd5d185b54f4d94cd4df) gk sh ax ap))&&(O (U 0x161170940d515205360a70b6886c97466477a27a315c01d09a0db118059004005310311) 35987128353 fp an ak))))=true:=by decide +kernel
lemma c4:((((((((((O (U 0xd04e15109010c0cf49f4e05e352259e56159349410100261961a61c18718818a) je mm an ao)&&(O (U pe) 698613801 lv an an))&&(O (U 0x1521160170d50530948de45841c31d3db35939a2c6) jw s9 aN bj))&&(O (U 0x8d78cb31079600461c48a1a28558491927867d37c7814808) ij ly X X))&&((((O (U 0x5d644a40b3883c93063478e241c45d39a3db3183594444053823c3300341) mq fp ak ak)&&([ce,cj,cc,cb].all (fun r=>(ce::[cj,cc,cb]).contains r)))&&([cj,cc,cb].all (fun r=>(cb::[cj,cc]).contains r)))&&([cj,cc].all (fun r=>(cc::[cj]).contains r))))&&((((O (U 0x7535d41552d64528d771f2e01212a241e2a368728808938664d74e04f69064c7116c11421446c061971a75c) gf cv ax ak)&&(O (U 0x39108520b51769d82338c08020651269881e) kc gf ap ax))&&(O (U 0x2828a011458841a70e2432553db1c11d33595842961801923182c52d745d) dr kc au ap))&&(bo.all (fun a=>au.contains a))))&&((((O (U 0x40c89e28671859210039182320b69d517085) 30534647808 wq az az)&&(O (U iw) dr cv ap ak))&&(bn.all (fun a=>ap.contains a)))&&(O (U nt) eb sw aq ax)))&&(((((((bz.all (fun a=>aq.contains a))&&(O (U 0x35934734151281e39868620008c09a38841c40a40445d44b4453db3c93c3) kn og X X))&&(O (U 0x59371f41988728110d51269e39880620008c59442011a70888228e2a229c10a40476345d44b4456e13db3c93c3) si og X X))&&(O (U 0x3c00c624c5528586de40110728d59389971f38238881a2433c928440a44544b8dd) ov vo X X))&&((((O (U 0x84e7d189080d8cf78c8e085f6da65d6d95544d75532481cb2470c20450c1) 27924209664 oo X X)&&(O (U 0x3d38546d62520d739f6a221e0a34076886c970a70610b65064c0516416826c360470070575c) pa fh X X))&&(O (U 0x8937948558d67d281729f1a02612e21de2231070080c914a04608b40d30e45044c00114200414071961a75c758) fh lq al ak))&&(O (U 0x5425a04c849a5ce12104901b14f00171f49364761974d70a79c8d01408de5d274631844c44b) ex oy ar aq)))&&((((O (U 0x3506a076366271f6e161e4d61ca044) yr ro ao ao)&&(O (U 0x3d03cd6a07636e271f66161e65c6d955655324a2470c40c1) ng ro ao ao))&&([cu,cl,cn,ci].all (fun r=>(cl::[cu,cn,ci]).contains r)))&&(X.all (fun a=>a==cu||ao.contains a))))&&(((([cu,cn,ci].all (fun r=>(cu::[cn,ci]).contains r))&&([cn,ci].all (fun r=>(cn::[ci]).contains r)))&&([ci].all (fun r=>(ci::[]).contains r)))&&(O (U 0x39c45d3183db35941a20a084822516) pm pm ao ar))))&&(((((((O (U 0x3533943d5416312457) fd fc X X)&&(O (U ds) xy fh X X))&&(O (U 0x71f12241e1202a15a364d05064c70e1cf4d16c70ca6c60c854b61901c05a49d084505493516) 28353603200 xy X X))&&(O (U 0x8558968d77927d381485b89c8dd7987d981a8438848c57807c1802) pw ly X X))&&((((O (U 0x20e2912d01cd24f18c8a321a2dd29c1d925b19859728b105) wd oo X X)&&(O (U 0x7116d760568b6633d630438a3624835094e108605e38d51308169920721f808) vc ry X X))&&(O (U 0x20e2912d01cd18f24c2202e32a21df26119e21a29d2dc1d919b258597495105003) kh vc X X))&&(O (U ur) tk oo X X)))&&((((O (U 0x1d31d929289e59870610040c21421a71629c2d72dd25525b) o0 tk X X)&&(O (U nv) wc fy al al))&&(O (U nv) rc kh X X))&&(O (U so) ml fh X X)))&&((((O (U pu) lq ml X X)&&(O (U 0x5c04c15425035844854864c750854958a5cb74c64d6ce68f7106116126536946d57167577586da8de860) zr lq X X))&&(O (U 0x81a8dd79c8588997db4965525533103cc3cd8028c58447c07818838088cb7ca886847789) 64440483840 zr X X))&&(O (U nt) fu sx ao al))))&&(((((((O (U 0x8d34545d52d61527573608e11e205e66334738844938a08668b64d3ce74f4500cc6d16416c268374474070571b758) lg ss X X)&&(O (U 0x30d00118761379949f7578dd31000418a79649c62230f00318949561b7a161279869481a) jn lg X X))&&(O (U 0x44e8e00531540971160120d575a2c8) gp fj X X))&&(O (U pu) ew gp X X))&&((((O (U 0x2958964178927131141db7dc35d7d805a84a3cb8460c88d08cc14e8437848c58807c1882822) ow ry X X)&&(O (U 0x7a23104c748a5865085495cb4d959c49851a55b5dd4c14845805025435c5) kl ow X X))&&(O (U 0x1448e22ca4505d675c) rg ox an an))&&(O (U 0x4d08e15111000c0cf) rk mm an ao)))&&((((O (U 0xc21442482ca3ce4505545d66da75c8608e2) gk ko an an)&&(X.all (fun a=>a==63||an.contains a)))&&([63,cu,cl,ci].all (fun r=>(63::[cu,cl,ci]).contains r)))&&([cu,cl,ci].all (fun r=>(cu::[cl,ci]).contains r))))&&(((([cl,ci].all (fun r=>(ci::[cl]).contains r))&&([cl].all (fun r=>(cl::[]).contains r)))&&(O (U iw) dr cv X X))&&(ao.all (fun a=>a==cj||bz.contains a)))))=true:=by decide +kernel
lemma c6:(((((((((([cj,ch,cc,cd].all (fun r=>(cj::[ch,cc,cd]).contains r))&&([ch,cc,cd].all (fun r=>(ch::[cc,cd]).contains r)))&&([cc,cd].all (fun r=>(cc::[cd]).contains r)))&&(ao.all (fun a=>a==cd||bo.contains a)))&&(((([cd].all (fun r=>(cd::[]).contains r))&&(O (U 0x69309409581621239761f0202217a219e3236c70c80890ca0863cb74d14e14f31014c70110200371a71b61c) 51266715695 eb ax ao))&&(O (U 0x4de49f5615a05225e30401021c628865871a34c40e) fz jy X X))&&(O (U 0x38f51508369b20982138d51308169920781f) nj gk ax ax)))&&((((O (U 0x2dd29c25b1981d921a) 199728 pi ax ax)&&(O (U 0x7930144953166121970607a136265e1e36470c86093ca6c660b10e30f70c711003680685758) fg me aF ak))&&(O (U 0x54f50e5cc1404528de7582c65904cd) fg fg ax aF))&&(O (U 0x1349f79918760130d1525de8d82c674044c1145a089a28870240e8d676215c2ca5c44500d756385d24b6c53d16d50e1) jj xx aF aq)))&&((((O (U 0x4cd6475510c56cb3d725d86359070a48c60650e688) 443023386 vm X X)&&(O (U 0x931141550560d201739f4204613623de32310704800908a1460cb68d70e74f6506cc6116416826c3704600745) zi fw an ak))&&(O (U 0x5dd4d955c49859b51a3d05e34df5a249e5615200c45cb4c754a486589508) 15441978 zi an an))&&(O (U 0x44e3104df5e05234a259e5610531540970161120d514200475a61c2c818a) jq io an ak)))&&(((((((O (U 0x1a31d79919b49c3858012035043631e14e22cf5d054a) fg me ap an)&&(O (U jm) 221512512 xz X X))&&(O (U dm) vj ip ak ak))&&(O (U 0xc910a14b006047088) vk vj ak ak))&&((((O (U 0x3107a20530941570161120d561c18a) ve vk an ak)&&(O (U 0x2432c52841802021c1) vd ve aw an))&&(O (U 0x49c61d31819b79901a50a00b3862098070885d031100f8cd14e5440838414e27a3821497515) jj vd ap aw))&&(O (U 0x4cd50e5d149058c54f7a20530941570161120d500461c18a) mv uh an ak)))&&((((O (U 0x82308521d1d92da19829c25b3973534543124163d5) ic mv an an)&&(O (U 0x7937d48158968528d785f7a018718818930d30e30f00100200361961a61b) 52626398321 wg an an))&&(O (U uw) fg fg au aF))&&(O (U dm) nm kh X X)))&&((((O (U 0x2132541951d62922d739f3e032136241e4633c730840938a34644b40d40e40f3100810c20030046996da61b61c) xh fy ao al)&&(O (U 0x51355459539f3e042136231e4633c740834938a30644b40d40e40f0810c21036996da71b) ya fy ao al))&&([cu].all (fun r=>(cu::[]).contains r)))&&(O (U jt) fg ez X X))))&&(((((((O (U 0x179f18730d493619) 203889 vm X X)&&(O (U 0x470880c910a00614b) xl fy al al))&&(O (U uz) 39738149221 xl al al))&&(O (U 0x8e28e11cd2d018c20e28f25104714a0060881090cb05911c01809a0db15d1441435d65d5) 39728449893 o0 X X))&&((((O (U 0x1962972542151d22d31ca18b3224233e03a135e45f35c31d39a3db4584194443453c2383400301) sj fv X X)&&(O (U 0x6004816021837843056c65476c884a3cb74c5cd74e8d07125937948558968d765889971a85b7dc8dd7de8a0) zk sj X X))&&(O (U 0xc43c02436c254184555034c1cf64e4cd7d185c7d82db75a5d98dd1e24de1a17e049f4e324a54654858758b5d24d4) vr zk X X))&&(O (U 0x10c249f4de5a25e35605211872484cd48c5905d150e54f4935546196da) jj vr X X)))&&(((([63,cu,ci,ce,ch,cd,cb].all (fun r=>(ci::[63,cu,ce,ch,cd,cb]).contains r))&&([63,cu,ce,ch,cd,cb].all (fun r=>(cu::[63,ce,ch,cd,cb]).contains r)))&&([63,ce,ch,cd,cb].all (fun r=>(cd::[63,ce,ch,cb]).contains r)))&&([63,ce,ch,cb].all (fun r=>(63::[ce,ch,cb]).contains r))))&&((((X.all (fun a=>a==ch||ap.contains a))&&([ce,ch,cb].all (fun r=>(ch::[ce,cb]).contains r)))&&(X.all (fun a=>a==cb||ax.contains a)))&&(O (U pf) td cs X X))))&&(((((((e0 ra 11 14 ca)&&(ca.all (fun a=>al.contains a)))&&(O (U np) fr fr ar ak))&&(O (U 0x6d671775469561265324a24b2483e24234603a131e35f69c6dd3843c54024433003414503913ce) 151032384 fp ar ak))&&((((O (U 0x75164d6cf60e68c7107a05cb4c754948850658a5c54c1543502480584494) 9817030656 dz ar ao)&&(O (U np) gx gx ar ak))&&(O (U 0x7156946126d665375789b81a79885c7d98dd8a128940f103) rm pl ar ak))&&(O (U 0x6537147556966126d765f6a06e172261e76334740844938a3063cb64d70e74f69060c6d16417027436846006c5) 218157888 fz ar ak)))&&((((O (U 0x7156d669761275365465d69988984a80b7868c77c840f39138d8438847c57808018c28a1) lm fz ar ak)&&(O (U sk) iu ob ar ao))&&(O (U 0x5425a04c849a5ce12104901b14f00171f49364761974d70a79c8d06062cc74b) ey mw ar aq))&&(O (U 0x2422e02941da18e16111505b00f00145f41318735930d5e241c49075e31845d) jp oy ao aq)))&&((((O (U 0x6cf61169074c70e64d0050848557978168d28947d318b20a) 14176801600 jp ar ao)&&(O (U 0x88c8c68188527c071182374b69d6d764570a39c3d63446882541c23cd85f6c72595535410d5) xk pb al aF))&&(O (U 0x7928168978d57d385461e6a272376165f6e031839c41d45b3593da08408508320a20b209) ng mz al ak))&&(al.all (fun a=>a==cc||be.contains a)))))=true:=by decide +kernel
lemma c0:(((((((((([cc].all (fun r=>(cc::[]).contains r))&&(O (U sn) 31625172800 dr ar al))&&(O (U 0x2932141952561d22d771f6a06216e265e76324718a40d30f3101010030046d961c) ed dr ar al))&&(e0 gg 11 14 (B 3055)))&&(((((B 3055).all (fun a=>ar.contains a))&&(O (U 0x89e1005864c754950848a5cb71840c) kb ms bl bL))&&(e0 kb 10 14 bl))&&(e0 lr 10 14 bo)))&&((((O (U pe) 153354249 gn an an)&&(O (U pe) su ko an an))&&(bv.all (fun a=>an.contains a)))&&(O (U 0x1802432842c51c1202) iy zw bg bv)))&&((((O (U 0x7156d461269665375769b71a8a18a028928840f40e103102) gm iy bi bg)&&(O (U 0x2488d17cd89078c84e80f6da0c2554) kf mr bi bi))&&(O (U 0x51569b82120938f083) ks pl ak ak))&&(O (U 0x89729471511241380b68908638776115e45f11c15d09a61b0183190033c130f) iv ks au ak)))&&(((((((O (U 0x1a329f2e01de2222614855815c24c05045431dd21919a2982dc25b4cb5074885865ca54931140d30e40c) fp ik aw al)&&(O (U 0x8600c26da2485543ce) iy gm bi bi))&&(O (U 0x8137d48558967928d720738d081699) im im al ak))&&(O (U ky) ou fv bi be))&&((((O (U 0x71589429241311785a2583d90dd21e39f0a330700b051) pl fr au ak)&&(bi.all (fun a=>au.contains a)))&&(e0 dn 10 14 bi))&&(O (U 0x1c11802842c5202243) gh dn (B 3070) bi)))&&((((e0 gh 10 14 (B 3070))&&(O (U 0x58f71110c28e88d4836051827816d72548532da8d9807) 1022607360 jp au ao))&&(O (U ea) sg js ap an))&&(bc.all (fun a=>ap.contains a))))&&((((O (U 0x5cf5034954a159b4c914e01402011a04874c10061259e7186468d07227ca75776334b65365f) rz it bf az)&&(O (U va) ph ew X X))&&(O (U 0xdb01d09a05915811c54f49150e4cd5cc5905495cb5084c748658a4977a3) lu ph X X))&&(O (U 0x5804c15025434845c528640c71889e) ko ko ak an))))&&(((((((O (U 0x10a14b0880c90060471221630a00e101e05f) oe ks ak ak)&&(O (U 0x35030f6a076366271f6216de4d64951ca189044003) rz ie X X))&&(O (U 0x29541771289311419b31d79901a20910a38b00680708838f8cd14e083841821) js od aF ar))&&([ce,ch,cb].all (fun r=>(ce::[ch,cb]).contains r)))&&(((([ch,cb].all (fun r=>(cb::[ch]).contains r))&&(O (U ea) fe fe au ak))&&(O (U ea) jr ec au ak))&&(O (U 0x11559471229641389701b71a19c31979d0a12a019e22239f2a31492ca44704f40e450102144) kc cv au ak)))&&((((O (U 0x5563d70d42558526d384a30b0081897866077a242312071f6dc35d05a61b0c43850033d030f) ja cv ay ak)&&(O (U 0x61d01778549132318b61b79530300f4a118961a31448278e0201880537c17cd116884890) ew ii bf az))&&(O (U 0x65174d68f60e6cc71006315f0a10200de12261b61a4cb5c750948854658a003002495494) lv eo bc bg))&&(O (U 0x60e71169064d6cf74c7a08a37a275a61c1942972161d32552d22c818a002105004) pj mr bc bi)))&&((((O (U ur) oi oi ak ao)&&(O (U 0x5cf55159048c50e4cd14375b2c98e1) nn nn ak ao))&&(bc.all (fun a=>ak.contains a)))&&(O (U 0x6156d675771265369419b25c2dd2981d921a30f3100030047a17a2) ob ly X X))))&&((((((([ce,cc,cb].all (fun r=>(ce::[cc,cb]).contains r))&&([cc,cb].all (fun r=>(cc::[cb]).contains r)))&&(O (U 0x32361f0204a21a138568150420335d4dc1db40b4c750848658a5893d75563d0) rf di ay ak))&&(O (U 0x74f7116d064c60e68d1431050400425d55974d24d48db89d85c7d879a8192c928b1c61c8) gf vt an an))&&((((O (U 0x8e28e064d75060c70e6cf69104714a0061080c908b69c75a4c15c4480582543505) 63250345658 eb ar ao)&&(O (U uo) dr gf aw an))&&(O (U 0x36265e0604e11e370c10e58f2917461485c901a49b503) ic fs aq al))&&(O (U 0x64765374b75770a7166c96d5606612688694) 54526156850 ic aq aq)))&&((((O (U 0x1411440c245f31e3624233e03a140730644a34b3883c93ce5d35d655475975c6da) s2 fs ao al)&&(O (U pf) kc dr X X))&&(O (U 0x8e044e04710a0061480c908b75a5d4) gf dr X X))&&(O (U 0x6a010372159528989b40f00161f49318779930d763) xc kc X X)))&&((((O (U 0x28210841a70e8a05942c014645874c8de5d22433db1c1359) ja xc X X)&&(O (U 0x5d35545d245f3e03a142235e3232c72482c630d44c1410c21407596da758) pv ef X X))&&(O (U 0xf30349562179b18908e6a00503444d66627dc1ca151763) wu pv X X))&&(O (U 0x4453413823004043c344b34738830640a3c9) ot wu X X))))=true:=by decide +kernel
lemma b9:((((((((((O (U 0x3107a21d32142d71962922551c12022c528418024361c18a) rb ot X X)&&(O (U uo) vg tu X X))&&(O (U sq) 61069069824 vg X X))&&(O (U np) zl ly X X))&&((((O (U 0x3d00c424a5566dc862) 174762 vm X X)&&(O (U 0x2142d72961d3255192) zp vc X X))&&(O (U sq) vq rb X X))&&([63,4032,cu,cn,ci,cj,ch,cc,cd,cb].all (fun r=>(ci::[63,4032,cu,cn,cj,ch,cc,cd,cb]).contains r))))&&(((([63,4032,cu,cn,cj,ch,cc,cd,cb].all (fun r=>(cu::[63,4032,cn,cj,ch,cc,cd,cb]).contains r))&&([63,4032,cn,cj,ch,cc,cd,cb].all (fun r=>(cj::[63,4032,cn,ch,cc,cd,cb]).contains r)))&&([63,4032,cn,ch,cc,cd,cb].all (fun r=>(4032::[63,cn,ch,cc,cd,cb]).contains r)))&&([63,cn,ch,cc,cd,cb].all (fun r=>(cn::[63,ch,cc,cd,cb]).contains r))))&&(((([63,ch,cc,cd,cb].all (fun r=>(63::[ch,cc,cd,cb]).contains r))&&([ch,cc,cd,cb].all (fun r=>(ch::[cc,cd,cb]).contains r)))&&([cc,cd,cb].all (fun r=>(cc::[cd,cb]).contains r)))&&([cd,cb].all (fun r=>(cd::[cb]).contains r))))&&(((((((O (U sn) oj cx X X)&&(O (U 0x8480038368220150569088c68f70e28d59185869b25955d82282119f4a320a2094cb516515) pc lw ap an))&&(O (U 0x5025434c15844805c5) eg pc ap ap))&&(O (U 0x9321581639269711f2a141e72304708804910a34664b00d00f6110c16c56d9) fy fw ap ak))&&((((O (U 0x3d32540d68526d739f2202610a221e6a330718800a60b30e05065100270561a) ji tp ay ak)&&(O (U dm) fw fw bn be))&&(O (U 0x1d32542151962922d735f3e03a132241e4630c20046da61c) mt fw bn be))&&(O (U 0x79d8d985c7d881b89a7d178d8108cc88f84e4855c15444c050358218b18724a2094d7493516515) tn s5 ak an)))&&((((O (U rx) kv tn ap ak)&&(bn.all (fun a=>ao.contains a)))&&(O (U 0x2551962d72921d321461c3100047a2) sf fr aw ak))&&(O (U 0x68b08720a80650838961100d81078c48e78f6dd0d949c85855a79b7a315f5625e00c50840c04c2497516552) ln vf ap aw)))&&((((O (U 0x81321509639269785f2202610e23de6e30c708828910a40670b10d08e0cf05010c6510c10046056d971b61c) 30064887552 tp ap ak)&&(O (U 0x1962d72142552921d37a261c004310) iv iv aw ak))&&(O (U ds) xf tn aw ak))&&(O (U uq) 7456512 tb bp bg))))&&(((((((O (U 0x39f82269e0a022152339064c04e1cf4d120a6c60c854b05909c09811a0db59d080485516512) dz fo ap al)&&(bp.all (fun a=>ap.contains a)))&&(bp.all (fun a=>aw.contains a)))&&(O (U 0x82339f0a069e2225215053c10c26c024454369d3196da19c49b20b4072485895574533913ce) 31138631680 ta ap al))&&((((O (U 0x1d955285e2586c60c03cc21a29c2dd) nm zv az bt)&&(O (U dm) il kv br az))&&(O (U uq) fy xj br az))&&(br.all (fun a=>al.contains a))))&&((((br.all (fun a=>ap.contains a))&&(O (U 0x2152542921961d32d769b7183a13e041e32235f463083100) 3461952 tb bc bg))&&(O (U 0x58f11170c28e88d50308528468020280149569771661219479361b19d25a85920b8c77a1823) 5591061 yz ap an))&&(O (U 0x1801c12022432842c5) aa3 5591061 ap ap)))&&((((ap.all (fun a=>a==cl||bc.contains a))&&([4032,cu,cl,ci].all (fun r=>(cl::[4032,cu,ci]).contains r)))&&(ap.all (fun a=>a==ci||br.contains a)))&&([4032,cu,ci].all (fun r=>(ci::[4032,cu]).contains r)))))&&(((((((ap.all (fun a=>a==4032||bp.contains a))&&([4032,cu].all (fun r=>(4032::[cu]).contains r)))&&(ap.all (fun a=>a==cu||bn.contains a)))&&(O (U 0x9321581639269711f2a141e7230c73c66cb00d611645) cr cr ak ap))&&((((bk.all (fun a=>ak.contains a))&&(O (U 0x3473883c940a30644b) yw lh ak ak))&&(O (U ds) co co aw ak))&&(O (U 0x8968d78148557d27931c665804034c) xt fp al ak)))&&((((O (U 0x8538947958167d28d725f2a01a12221de2e32880cd10e00f09004c1510010036d971a61b) kn pg al ak)&&(O (U 0x8538947958167d28d73df4203213a235e4633474083c938a30644b0cd10e00f09004c1510011020036d971a61b) oc pg al ak))&&(O (U 0x8537948d58167d28978df8e08a17a23c730844938a34640b0cd00e14f09004c1111010c21406d961a75b61c758) fd fz al ak))&&(O (U 0x7938548d58167d289731f3e04613a235e42330740838944a3463cb00d0ce14f09004c1110010c21431446196da75b75c) fv jj al ak)))&&((((O (U 0x41311429571289739f0a022112269e0a34471482c910a74608b04e44f64c0510c26c06da75b) ez me au ak)&&(O (U 0x84e8d18907cd80f78c6da5542480c2) eg eg al ao))&&(O (U 0x61f3221a04a102370d28e58f11168750908b4db05d5c3) cr cr aF al))&&(O (U 0x1d329289e71858610040c2142d7255) cr cr au aF))))=true:=by decide +kernel
lemma c7:((((((((((O (U 0x71529411289341761b19a01811c79931d7a11e005e3630090080c610a0473cb0cf00e08c11004d011083140) xr ld au ak)&&(bo.all (fun a=>ao.contains a)))&&(bl.all (fun a=>ak.contains a)))&&(O (U 0x5a329f8a011e7224214851811026043034dd1d929a1981dc35b5cb5c75884864ca44951759339539138d40e) 4981952 ik au al))&&((((au.all (fun a=>a==cl||bl.contains a))&&(au.all (fun a=>a==ci||ca.contains a)))&&(au.all (fun a=>a==4032||bi.contains a)))&&(au.all (fun a=>a==cu||bo.contains a))))&&((((O (U ds) co co aF au)&&(O (U dm) cr cr ay ap))&&(O (U 0x2932542151962d21d741f3e03a132245e3631872ca30d4501010c20041407196da61c758) 16110121920 sx ao al))&&(O (U dm) cr cr ao al)))&&((((O (U dm) kv il X X)&&([4032,cl,ci,ce,cj,ch,cc,cd].all (fun r=>(ch::[4032,cl,ci,ce,cj,cc,cd]).contains r)))&&([4032,cl,ci,ce,cj,cc,cd].all (fun r=>(cj::[4032,cl,ci,ce,cc,cd]).contains r)))&&([4032,cl,ci,ce,cc,cd].all (fun r=>(cd::[4032,cl,ci,ce,cc]).contains r))))&&((((((([4032,cl,ci,ce,cc].all (fun r=>(cc::[4032,cl,ci,ce]).contains r))&&(O (U 0x3533943d53164124577a23473883c940a30644b31000461c) 7518056448 fc X X))&&(O (U tr) eo fj X X))&&(O (U 0x8516cd24e0cc55075f2e015e5e215d6190db19a01849c18708650a0014c4493) ln zp X X))&&(((([4032,cu,cl,ci,ce,ch,cc,cd].all (fun r=>(4032::[cu,cl,ci,ce,ch,cc,cd]).contains r))&&([cu,cl,ci,ce,ch,cc,cd].all (fun r=>(cd::[cu,cl,ci,ce,ch,cc]).contains r)))&&([cu,cl,ci,ce,ch,cc].all (fun r=>(cu::[cl,ci,ce,ch,cc]).contains r)))&&([cl,ci,ce,ch,cc].all (fun r=>(ci::[cl,ce,ch,cc]).contains r))))&&(((([cl,ce,ch,cc].all (fun r=>(cl::[ce,ch,cc]).contains r))&&([ce,ch,cc].all (fun r=>(ce::[ch,cc]).contains r)))&&([ch,cc].all (fun r=>(ch::[cc]).contains r)))&&([4032,cu,cl,ci,ce,cj,ch,cc,cd].all (fun r=>(cd::[4032,cu,cl,ci,ce,cj,ch,cc]).contains r))))&&(((([4032,cu,cl,ci,ce,cj,ch,cc].all (fun r=>(cj::[4032,cu,cl,ci,ce,ch,cc]).contains r))&&([4032,cu,cl,ci,ce,ch,cc].all (fun r=>(ch::[4032,cu,cl,ci,ce,cc]).contains r)))&&([4032,cu,cl,ci,ce,cc].all (fun r=>(cc::[4032,cu,cl,ci,ce]).contains r)))&&([4032,cu,cl,ci,ce].all (fun r=>(cu::[4032,cl,ci,ce]).contains r)))))&&((((((([4032,cl,ci,ce].all (fun r=>(ce::[4032,cl,ci]).contains r))&&([4032,cl,ci].all (fun r=>(cl::[4032,ci]).contains r)))&&([4032,ci].all (fun r=>(ci::[4032]).contains r)))&&([4032].all (fun r=>(4032::[]).contains r)))&&((((O (U sl) ol co X X)&&(O (U rv) wz lz au ak))&&(O (U 0x7ce3516504cd1cf04c7e36a251f22109e51a4dd4dc5d92db1582141d72d65532550d21cb24a1060450440c1) gr eg aq ao))&&(O (U 0x1d31d929289e59870610040c7148a029a58810240e2d72dd25525b) fo fq aq aq)))&&((((O (U 0x29f1e219e2202612e340d719101593) ll ll aw al)&&(O (U 0x36265e1e00614e370c28e10f59168608950b01b49d545) fd fd aq al))&&(bx.all (fun a=>aq.contains a)))&&(bx.all (fun a=>aw.contains a))))&&((((O (U 0x14e2d074d5cf8cc0201a261f4a111a2dd29c29959b1980542d71d629329519208814b08a1070490060c2044) 630458725 jf bu bx)&&(O (U 0x2485540c28606da3ce) gm iy bp bg))&&(O (U 0x2152542921961d32d769b71882189e38f40c083100) gm iy bc bg))&&(bq.all (fun a=>an.contains a)))))&&(((((((O (U 0x50258028671840c89e1125c55434c1) oe gn ap ap)&&(O (U tq) kr sh ap ap))&&(O (U tq) sv gn ap ap))&&(O (U 0x75b69d2cf21124e1cd18c29014308520920b5d55178e1823) 620759397 tx X X))&&((((O (U 0x50250858010671840c89e29228458a5c55cb5435494c14c7) ks gn ap ap)&&(ap.all (fun a=>a==63||bq.contains a)))&&([63,4032,cl,cn].all (fun r=>(63::[4032,cl,cn]).contains r)))&&([4032,cl,cn].all (fun r=>(cl::[4032,cn]).contains r))))&&(((([4032,cn].all (fun r=>(4032::[cn]).contains r))&&(ap.all (fun a=>a==cn||bu.contains a)))&&([cn].all (fun r=>(cn::[]).contains r)))&&(O (U nq) dg dg au ap)))&&((((O (U 0x64e3514d07cd04f1cc7607e35e21612de65d51c09b2184d71152921cb009045) 903089472 mx X X)&&([ce,ch].all (fun r=>(ch::[ce]).contains r)))&&(O (U ea) se dg au ak))&&(O (U 0x7d189784579d80b4d054449c50a04f01b08964c686387) 64356089915 s4 be bj))))=true:=by decide +kernel
lemma c9:((((((((((e0 64356089915 11 14 be)&&(e0 gg 11 14 (B 3567)))&&((B 3567).all (fun a=>ar.contains a)))&&(O (U 0x6d361f68774170d8528068c088c0d48e075a08814210e3d610a44425714b0c9) xd cr an ap))&&((((O (U 0x44e8e075a5d42c8142) 30534647836 mg bq bj)&&(O (U 0xd509411201605315771889e0c908800610a04714b0cf08e10c01004d151) 5452595205 mz an ak))&&(O (U 0x38280e52040028671888c59e1128845904458d15e33c384f5613417cd4df) 335626260 gn ap ap))&&(O (U 0x530940d50161121577a20470880c910a00614b31000461c) 14180208653 xe an ak)))&&((((O (U 0x1305f1190870c114d61211e7186866c074c7146e059a7085425ce56229c2442d02570e355d6cb8450d13c3) dn dg ak ap)&&(O (U 0x530940d50161121577a20470880c910a00614b04d08e0cf01010c15161c) gh dn an ak))&&(bq.all (fun a=>ap.contains a)))&&(O (U 0x1d32542151962922d735f3e03a132241e4630470c808900a10614b0c20046da61c) gg kd bh bq)))&&((((e0 gg 11 14 bh)&&(e0 dk 10 14 az))&&(O (U 0x55435f3e03a142231e4630470c808910a00614b6da) gg kd bg bq))&&(e0 gg 11 14 bg)))&&(((((((O (U dm) kd kd bv bq)&&(e0 kd 11 14 bv))&&(O (U 0x81e39f5210a02226a308030148318460520640758970b5123d36d73983593db31a41c35d44d) fj lp ap al))&&(O (U 0x89170d58f28e10c7e365f4e11e005e72265d5db2da1581cb5090860454834d7) uk vd ap aw))&&((((O (U 0x4d08e15111000c0cf) jx jd X X)&&(O (U 0x6315f0a001e1220e165d1cb4d7351) ik ik an al))&&(O (U 0x20408068338280150519038c60f78d49129c21829b19a89959d1e281e1e14e324a54b556512) vx jb ap an))&&(O (U 0x5155d369b7593a13e031e42245f3633c938830640a34744b38f44d083141) os jl ak ak)))&&((((O (U 0x7867808c75d32c115f75944d8485542420e06da3ce1495d58c32e175b44f8cb8c588a884) rh ue X X)&&([cc,cb].all (fun r=>(cb::[cc]).contains r)))&&(O (U 0x2153926960938172db81a45875c1598dd2a141e8e211f18938830644a00740b00f08e34c15004d111043144) ff dk ap ak))&&(O (U sl) iz iz ay ap)))&&((((O (U 0x5e216145f2de7605443c12406c24d01cc64e5cb58a5494c75867085dd49c55b4d959859a516) cv gf ay an)&&(O (U 0x5c02c674c1524588de4c164d50268e5436cf584710) wn cv ay ay))&&(O (U 0x81385f8d984788178d3923de4583c64005605da5485820e215c0ca6e36cb261) ja wn aw ay))&&(O (U 0x1d52142922561932d765b71865c7e189e7e23493884063ca30744b40f34c350043100044) oz nf bk az))))&&(((((((O (U 0x2d32542151962921d745f3e03a132241e3631410c20047596da61c) 66588499968 wl bc bg)&&(O (U tr) ie ig bh bg))&&(O (U 0x40d71f6a076366261e6e15936416827457046006c3719287) 886259712 jd X X))&&([cj,ch,cc,cd,cb].all (fun r=>(cc::[cj,ch,cd,cb]).contains r)))&&(((([cj,ch,cd,cb].all (fun r=>(ch::[cj,cd,cb]).contains r))&&(O (U 0x1cb4d15cd59048c50e54f65d5e34df5a249e5205614c55c1584480502543) 886050048 vg X X))&&(O (U nr) 374867328 vn X X))&&(O (U 0x8168978548d57d279384a80b8c88897867c76a27236e076165e61f0840850c20403903913ce34c) 15270936576 kh X X)))&&(((([4032,cu,cl,cn,ci,cj,ch,cc,cd,cb].all (fun r=>(ci::[4032,cu,cl,cn,cj,ch,cc,cd,cb]).contains r))&&([4032,cu,cl,cn,cj,ch,cc,cd,cb].all (fun r=>(cu::[4032,cl,cn,cj,ch,cc,cd,cb]).contains r)))&&([4032,cl,cn,cj,ch,cc,cd,cb].all (fun r=>(cl::[4032,cn,cj,ch,cc,cd,cb]).contains r)))&&([4032,cn,cj,ch,cc,cd,cb].all (fun r=>(4032::[cn,cj,ch,cc,cd,cb]).contains r))))&&(((([cn,cj,ch,cc,cd,cb].all (fun r=>(cn::[cj,ch,cc,cd,cb]).contains r))&&([cj,ch,cc,cd,cb].all (fun r=>(cj::[ch,cc,cd,cb]).contains r)))&&(O (U ds) s7 cy X X))&&(O (U 0x3c140731339945f84588b79781d3d00c40ca01609c86224319521b180518202) s8 lg X X))))&&(((((((O (U 0x8c17808447c588280345f31e3e23634203a12c724a24844d5d35565547596dc6da) wp lf X X)&&(O (U 0x4cd04e7d16504cc1cf59f1208a372265e2a15130941176960522152010c22856c41c02436d929a71d2982db207246) 64424759040 s9 be bj))&&(O (U 0x546551d67d23570206211a232310870940b14e74f683) lr ff aF al))&&(O (U 0x68250e7402c61585cc8de4527045906c354f6414cd) lr lr ax aF))&&((((O (U tq) od sg ap ap)&&(O (U 0x8414314269060c74f6ce64d71151c4985db55a4d959d8228e18e05ca4865095884c754b) zm zk X X))&&(O (U pf) vh gm X X))&&(O (U 0x5c04c15425035844852c624874c64d6ce68f7106118de860) lv ew X X)))&&((((O (U 0x6c064668c71275e3c134738d41369945f2423882942e03c911516140a5e244b) it tf X X)&&(O (U va) vb it X X))&&(O (U ux) lm ey X X))&&(O (U jm) ip fv X X)))&&((((O (U ds) ou ip aw ak)&&([4032,cl].all (fun r=>(cl::[4032]).contains r)))&&(O (U rv) dg dn X X))&&([63,ce,ch,cd,cb].all (fun r=>(63::[ce,ch,cd,cb]).contains r)))))=true:=by decide +kernel
lemma c8:(((((((((([ce,ch,cd,cb].all (fun r=>(ch::[ce,cd,cb]).contains r))&&([ce,cd,cb].all (fun r=>(cd::[ce,cb]).contains r)))&&(O (U ea) 1039650877 es X X))&&(O (U 0x78c7cd0c224884e5546da3e08908d1) 27269529625 sg ay ap))&&((((O (U 0x530940d51161520178de2c664d68e6cf71074c611) dk dk an ak)&&(O (U 0x75e2df1615e04626c02415423c468620754950838a5cb7123933d559441645769971a31c40d) 64340623419 dk ay an))&&(O (U 0x4d08e11115000c0cf8a359771d28b) xu mm an ao))&&(O (U 0x6315f0a001e1220e11dd2d921a19829c25b4d7351) wx ik an al)))&&((((O (U 0x531140d50961520178a08de2882c604d08e0cf11000c1516417026c3684740605) vv ip an ak)&&(O (U 0x59349571f6a06216626de7636476886c970a60674b40d30f7016826036446c0745) 255651840 fw ak ak))&&(O (U 0x530d41150961520178608a18de2482892c604d10e08f0d000c1516416c27036847406056da71b) 15445690 L5 an ak))&&(bw.all (fun a=>an.contains a))))&&((((bw.all (fun a=>aq.contains a))&&(an.all (fun a=>a==cj||bw.contains a)))&&(O (U 0x7532d41555d64528d771f2a01218e241e6870892ca38664d68e04f75064c7116c11446c0619) 67628433470 lc ay an))&&(O (U 0x39321581609269741f2a111e7233c70c66cb30d08e0cf11000c6116016826c3704140745759) fx ex ap ak)))&&(((((((O (U 0x80108050438520268381e4e23631e066120648a30b60938c5d074f512715698) rj ic ap an)&&(O (U 0x2156960973928132db75c15d4588d909a2ca0cb3c684745001178d1448818e2) sj vj ap ak))&&(O (U 0x21309409569639281719f0203a162231e32328710868970a40660b70d04e10f65070c6516810c26c46c068561975c) mi dk ap ak))&&(O (U 0x51669721409539281320a70b10940688782266306135e69c15b4580843c0390) fs jl ap ak))&&((((O (U 0x20250e2c01467585cc8de45228459024354f1c14cd) 13847808 5591061 ap ap)&&(O (U 0x3473063885d68e275c44a1442d03c9) 9853248 aa3 ap ap))&&(O (U rx) pt io ap ak))&&(O (U ni) gi jb ap an)))&&((((O (U 0x808015026833842056868475486c93ca6cb38c88d58e70f7115127936156978d975b81e8e1) ri jb ap an)&&(O (U 0x75815a5dd8d92db45c14050580120338445e3a05a389f2a14225cc50e49148d18f5d05865084cb5c75c948a4d2557) pt mg bc bj))&&(O (U 0x2142551d30047a219648a61c3102d7) oa jg ap ap))&&(O (U ds) wk iz ap ap)))&&((((O (U 0x24a2463d03cc6dc6d886285e0c40c0556552) 183040 216320 aw aw)&&(O (U jt) pt rl bp bg))&&(O (U 0x39438839a3d53c93db35334735941640a41c31230631845744b45d) rn jg ap ap))&&([4032,cl,ci].all (fun r=>(ci::[4032,cl]).contains r)))))&&((((((([4032,cl].all (fun r=>(4032::[cl]).contains r))&&(e0 dy 12 14 br))&&(e0 gg 11 14 bu))&&(bu.all (fun a=>ar.contains a)))&&((((e0 dy 12 14 bc)&&(e0 dy 12 14 bn))&&(e0 dy 12 14 bp))&&(e0 kd 11 14 bq)))&&((((e0 dy 12 14 ap)&&(e0 mh 11 14 (B 3935)))&&((B 3935).all (fun a=>aq.contains a)))&&(e0 kb 10 14 bs)))&&((((e0 mh 11 14 bk)&&(O (U ru) s6 ra aq al))&&(e0 s6 11 14 bz))&&(e0 mh 11 14 bx))))&&(((((((e0 mh 11 14 bw)&&(e0 s6 11 14 aq))&&(O (U ma) ms kb (B 3999) bs))&&(e0 ms 10 14 (B 3999)))&&((((e0 gg 11 14 (B 4015))&&((B 4015).all (fun a=>ar.contains a)))&&(O (U 0x89e2c51c12022801842437185cb4c750858648a54959240c) gh dn aN bi))&&(e0 gh 10 14 aN)))&&((((O (U 0x3d38540d56d60d225745f8e016176225e2e334744804964a3c634b38d08f69014c6817421037046c064561c) dk kb bt bs)&&(e0 dk 10 14 bt))&&(e0 ms 10 14 bL))&&(e0 wy 10 14 bR)))&&((((O (U 0x30d00118749379961f8dd3d00c424a55685c6e230f00318949561b7a181a) 688036457 ic aF aq)&&(O (U 0x7934943150166121977a036106265e1e318844914a74630e0d06cc6416026c360468074561c) 42530245095 dv aF ak))&&(O (U 0x15731001648461c18a7a20d5053094) sd sd aF au))&&(O (U 0x51d8170852116a338b59b89510328f72140989a71410240e5a02884d87d20401cc65e3467d97d359c896) 51254397935 s6 aF aq))))=true:=by decide +kernel
lemma f4:((((((((e0 ra 11 14 al)&&(e0 gg 11 14 ar))&&((O (U dm) ty dn ak ak)&&(O (U 0x6533546551d67d205761f3206211a202368738834938a30608b74d44e04f09000c1516c16c26437446006457196da) 630610240 jf aN be)))&&((O (U 0x40c89e70659829210074b5dd58a59c68851a6474d96c955b) 203840 pb au aF)&&(O (U 0x2921962d72551d321489e71840c1802842c52431c1202286) mf os aw ak)))&&((O (U 0x2e35e22e145f15e7602455442c33c12c06c22915905cf58d54c70e18b48a54760855d4dc49b5995d859a516) pp ic ay an)&&(O (U 0x40f1037155a189b2896946a061261e89672275776365365f) 956538432 pp au ay)))&&(((((O (U 0x2cf29125018c20e1cd1431052952572d61922141d38db89d85c79881a7d98a18a3) 51539807232 gv aw ao)&&(O (U 0x28488070328240158519078c60f88e78d49125c85825a85955d22281e2612a021f5231ca2064cb4d65124d4) rm lw au an))&&((O (U 0x2532941952162d21d76df7206216a275e6631872c960d68e74f71064c6d10c110200314075971a75b758) ot vs bc bi)&&(O (U 0x3534543953163d24178e08e17a28de2c82c918a2c604d14e08f0100cc1116417426836046c07056da61b75c758) wv oz bk bs)))&&((O (U ns) ri gi ak ak)&&(O (U 0x6156967576d271365419b21c2dd2582991da18930f39038d0030840817a182281f) 630458688 ry X X)))&&(([ce,cj,ch,cb].all (fun r=>(cj::[ce,ch,cb]).contains r))&&((O (U 0x4d08e0cf11000c151) 42540468711 ek ak ak)&&(O (U 0x41345f3193473c138d71275e3066c068c2942e03882428968e275c44a8442d08d75458553c9) 63265546240 dv ao aq)))))&&(((((O (U 0xc21600140480da10e5435e14954c901b58f58145f31334711940d5c48e279644a15c8d075e6125c614c2e3) 46892497600 dv ao aq)&&(O (U ma) vw du aw ak))&&((O (U 0x36345f3e031e4223a10450c265d6da1cb2484d7554) 64340868800 vw aw aw)&&(O (U 0x2c51c1202180284243) 23997187456 mv aw an)))&&((O (U 0x2152542921962d31d769b7187593a13e041e32245f363083100141) jp jl aw ak)&&(O (U 0x2c51c1202180284243) dn gh aw an)))&&((O (U 0x35f42231e3e03a14632486da0c2554) ty dn aw aw)&&((O (U 0x69b38f5e34df5a249e521560083209) zn s5 an an)&&(O (U pe) 954207800 zn an an)))))&&(((((O (U 0x64d70e61169074c6cf8a07a30531140170961520d528818b) 55616683251 ek an ak)&&(O (U pf) gh dn X X))&&((O (U 0x51531e4224633a135f3e069b083209) se gh X X)&&(O (U ea) 1056694334 df X X)))&&((O (U 0x470880c910a00614b) 33294250015 co X X)&&(O (U uw) wm pv X X)))&&((O (U 0x69b65d80f7d184e8cd78c8902031c52422c11802845154d7) xw wm X X)&&((O (U 0x7d88da81d79989b85c04014210334c44e40f1c62c82894d25d4595) 55616679987 xw X X)&&(O (U 0x4d10e09115000c0cf8a08a36537146977566126d514210575a71d28828b) 23991418902 jd X X)))))=true:=by decide +kernel
lemma k3:(((((((a2 gx 270532608 138510336 255 0 0 4 Wg)&&(a2 pg 263184 4194369 511 0 0 4 Wh))&&(a2 tv L0 536942656 gc 32 33 6 Uy))&&(a2 fk 393264 12652545 gc 2080 2210 7 Uz))&&((((a2 lz 394288 12654657 db dx 0x208e38e3861 8 Va)&&(a2 lz 394288 12654657 db dq 0x8e38e3861 8 Vb))&&(a2 nx 270663680 717856768 0x7ffffff 2080 2145 6 Vc))&&(a2 jb yx vz dd dq 0x8a08a2924 9 Vd)))&&((((a2 rr 8589950976 yv 255 0 0 4 Ve)&&(a2 nf 8606728192 yu jo 32 34 7 Vf))&&(a2 dv lj jv gb 32 33 9 Vg))&&(a2 dv lj jv gb 32 33 9 Vh)))&&((((a2 dv lj jv gb 32 33 9 Vi)&&(a2 dv lj jv gb 32 33 9 Vj))&&(a2 dv lj jv gb dx 0x22922924924 9 Vk))&&(a2 vy 2148533556 55847684226 ck dq 0x8a28a2922 9 Vl)))=true:=by decide +kernel
lemma k4:(((((((a2 mh 2148795700 56921426115 zd fa zh 11 Vm)&&(a2 ss 2148794368 5369233408 511 0 0 3 Vn))&&(a2 fj yd 4295532544 gc 0 0 5 Vo))&&(a2 kb 11026038784 22788177920 dt da 0x258e39259669a39a2 10 Vp))&&((((a2 gn uj 67108865 255 0 0 4 Vq)&&(a2 fc 2148533504 rq gc 0 0 5 Fs))&&(a2 it 19267624 679514113 ee fl 0x8e2863 8 Ft))&&(a2 gl 2228264 8421376 255 0 0 4 Fu)))&&((((a2 wo 10739646504 34368692226 ee dw ze 8 Fv)&&(a2 dk la ka dt dw 0x218a5961 10 Fw))&&(a2 jl 2165571840 5469896896 db dq 0x923923861 8 Fx))&&(a2 th 2147500032 22548656128 4095 32 32 5 Fy)))&&((((a2 ta 2147483680 34930165890 4095 32 32 5 Fz)&&(a2 wi L0 53150292032 oh 32 32 7 Ga))&&(a2 wh ub 53162872832 oh 32 32 7 Gb))&&(a2 ir ub 549523456 gc 2080 2210 7 Gc)))=true:=by decide +kernel
lemma k5:(((((((a2 sc ub 583610368 oh 32 32 8 Gd)&&(a2 vp 10739910144 52626569408 ct gz aa2 11 Ge))&&(a2 eg 8593096704 4295000064 255 0 0 3 Gf))&&(a2 ji sr yv gc 32 33 5 Gg))&&((((a2 mg 8858501176 52210794496 ee ia 0x238e2 8 Gh)&&(a2 ed kz kg ck 32 32 9 Gi))&&(a2 ed kz kg ck 32 32 9 Gj))&&(a2 ed kz kg ck 32 32 9 Gk)))&&((((a2 ed kz kg ck 32 32 9 Gl)&&(a2 io 8610136064 yu ee ia 0x21861 7 Gm))&&(a2 ex yq rp db 2080 2145 7 Gn))&&(a2 ed kz kg ck dx 0x218638e3924 9 Go)))&&((((a2 ew 2490408 8425473 gc 2080 2145 6 Gp)&&(a2 js 286523444 616562689 db dj 0x228618e38e38e3 8 Gq))&&(a2 jf yj xq ee dw ze 8 Gr))&&(a2 s4 8877637688 53297123329 cf dq 0x8a28a4866 11 Gs)))=true:=by decide +kernel
lemma k6:(((((((a2 yy 2490424 12685313 ee 32 32 8 Gt)&&(a2 ec kt kp cm de pd 9 Gu))&&(a2 mr 285230336 67178560 gc 32 33 6 Gv))&&(a2 ig yi 38654748800 ee ia 0x21863 8 Gw))&&((((a2 ec kt kp cm de pd 9 Gx)&&(a2 ec kt kp cm de 0x8628a4924924924923 9 Gy))&&(a2 jq uc 683769856 ee 32 32 8 Gz))&&(a2 ec kt kp cm 32 32 9 Ha)))&&((((a2 ec kt kp cm ep 0x8e29249248a4 9 Hb)&&(a2 ec kt kp cm 32 32 9 Hc))&&(a2 cs ga gj cm 32 32 9 Hd))&&(a2 od 286541056 71372864 db ep 0x8618e38e38e3 8 He)))&&((((a2 cs ga gj cm fl 0x8218a2 9 Hf)&&(a2 ie 10740711424 38663659520 ee fl 0x861861 7 Hg))&&(a2 gm zz 71303232 jo 0 0 5 Hh))&&(a2 mx zz 22619881536 ee 32 32 6 Hi)))=true:=by decide +kernel
lemma k7:(((((((a2 cs ga gj cm ep 0x8a4923924921 9 Hj)&&(a2 cs ga gj cm dw 0x208a2924 9 Hk))&&(a2 o5 2147746816 18258329792 jo 0 0 5 Hl))&&(a2 cs ga gj cm ep 0x9249239228e1 9 Hm))&&((((a2 gn uj 67108865 255 0 0 3 Hn)&&(a2 vo uj 101187587 gc 32 32 4 Ho))&&(a2 cs ga gj cm de 0x8a49248e38e18e38e1 9 Hp))&&(a2 di jh gu ck 32 32 9 Hq)))&&((((a2 jj 1312052 12585025 db ia 0x228a0 7 Hr)&&(a2 oq 10740711468 38663659522 ck dx 0x218a28a4921 9 Hs))&&(a2 di jh gu ck 32 32 9 Ht))&&(a2 di jh gu ck 32 32 9 Hu)))&&((((a2 di jh gu ck dq 0x8e2924922 9 Hv)&&(a2 cv ev et ck 32 33 9 Hw))&&(a2 cv ev et ck 32 32 9 Hx))&&(a2 cv ev et ck 32 33 9 Hy)))=true:=by decide +kernel
lemma k8:(((((((a2 fq 10739777536 1074266112 255 0 0 4 Hz)&&(a2 wr 8589934632 35030827008 511 0 0 3 Ia))&&(a2 s9 8609071144 36112957441 ee dq 0x8638e3923 8 Ib))&&(a2 cv ev et ck 32 32 9 Ic))&&((((a2 cv ev et ck dx 0x239249248e2 9 Id)&&(a2 eb nh nc cf 2080 2144 10 Ie))&&(a2 ex yq rp db 32 32 8 If))&&(a2 eb nh nc cf 32 33 10 Ig)))&&((((a2 eb nh nc cf 32 32 10 Ih)&&(a2 sw 8861665024 56585455616 cf 2080 2145 10 Ii))&&(a2 oo 1196032 55847223296 jo 0 0 3 Ij))&&(a2 fh yd 21479661568 db ia 0x22860 6 Ik)))&&((((a2 lq 2490408 8957955 db 32 32 7 Il)&&(a2 ef km kk dd dj 0x208649248a28a2 8 Im))&&(a2 ef km kk dd dj 0x1f8649248a28a2 8 In))&&(a2 ef km kk dd er aa8 8 Io)))=true:=by decide +kernel
lemma k9:(((((((a2 ef km kk dd cz 0x8238649248a28a2 8 Ip)&&(a2 ef km kk dd ep 0x8649248a28a2 8 Iq))&&(a2 fy 1328384 22552842304 db ia 0x228a1 6 Ir))&&(a2 sx 8593229568 55847258112 cm ep 0x8a18e3862922 8 Is))&&((((a2 cv ev et ck cz 0x8238618a28a4922 8 It)&&(a2 cv ev et ck da 0x218e38618a28a4922 8 Iu))&&(a2 cv ev et ck cz 0x8638618a28a4922 8 Iv))&&(a2 cv ev et ck er aa7 8 Iw)))&&((((a2 cv ev et ck dj 0x238618a28a4922 8 Ix)&&(a2 eb nh nc cf cz 0x8618e4965965921 10 Iy))&&(a2 216372 148788 67584 16383 32 32 5 Iz))&&(a2 me uc zq dd ia 0x23863 8 Ja)))&&((((a2 df kw fm cf fl 0x823923 9 Jb)&&(a2 xx 10740826880 5369233600 db 32 32 7 Jc))&&(a2 df kw fm cf 2080 2144 9 Jd))&&(a2 fw sr xm db 2080 2144 6 Je)))=true:=by decide +kernel
lemma l3:(((((((a2 me uc zq dd dw 0x208618e3 8 Jf)&&(a2 xz 10740564736 4295491712 jo 32 32 4 Jg))&&(a2 ip 8610120448 5570035776 db 2080 2209 7 Jh))&&(a2 df kw fm cf 2080 2144 9 Ji))&&((((a2 wg 2147615792 51552790658 0x3ffffffffffff 32 32 8 Jj)&&(a2 df kw fm cf 32 32 9 Jk))&&(a2 df kw fm cf 32 32 9 Jl))&&(a2 aa4 2359808 569536 jo 0 0 3 Jm)))&&((((a2 ez yf xv dd dq 0x8e08228a2 7 Jn)&&(a2 ez yf xv dd ia yp 7 Jo))&&(a2 df kw fm cf 32 33 9 Jp))&&(a2 df kw fm cf cz 0x9659628a2923925 9 Jq)))&&((((a2 fv ye rq db 32 32 6 Jr)&&(a2 df kw fm cf fl 0x8628e4 9 Js))&&(a2 a7 dp eh cg de 0x924923925965924925 14 Jt))&&(a2 dr yb xn ck cz 0x8209249249628a4 9 Ju)))=true:=by decide +kernel
lemma l4:(((((((a2 dr yb xn ck dj 0x209249249628a4 9 Jv)&&(a2 gg 8878573312 22754201664 kx ug uf 11 Jw))&&(a2 zw 287571992 138412033 jo ia yp 7 Jx))&&(a2 tc 8593080320 xp 511 0 0 3 Jy))&&((((a2 fv ye rq db fl 0x8e48e3 8 Jz)&&(a2 dn ny my ck ep 0x9618a59658e2 10 Ka))&&(a2 fe pn pk ck 32 32 9 Kb))&&(a2 fe pn pk ck 32 32 9 Kc)))&&((((a2 fe pn pk ck da 0x20923864924923922 9 Fg)&&(a2 fe pn pk ck cz 0x923864924923922 9 Fh))&&(a2 cx em ej cp 2080 2209 11 Kd))&&(a2 cx em ej cp 2080 2145 11 Ke)))&&((((a2 ii 8593227776 38663127040 gc ia yp 7 Kf)&&(a2 di jh gu ck 32 33 9 Kg))&&(a2 di jh gu ck 32 32 9 Kh))&&(a2 11980845 3555372 8425473 oh fl 0x8a28a0 7 Ki)))=true:=by decide +kernel
lemma l5:(((((((a2 di jh gu ck fl 0x8618a2 9 Kj)&&(a2 di jh gu ck dx 0x23924924862 9 Kk))&&(a2 cx em ej cp 2080 2145 11 Kl))&&(a2 cx em ej cp 2080 2145 11 Km))&&((((a2 cx em ej cp 32 33 11 Kn)&&(a2 cx em ej cp 32 32 11 Ko))&&(a2 cx em ej cp 32 33 11 Kp))&&(a2 cx em ej cp 32 34 11 Kq)))&&((((a2 cx em ej cp 32 34 11 Kr)&&(a2 cx em ej cp 32 34 11 Ks))&&(a2 cx em ej cp yl yk 11 Kt))&&(a2 tp 10739778048 1074266304 gc 32 32 5 Ku)))&&((((a2 fw sr xm db ia 0x23862 7 Kv)&&(a2 s5 8858371640 52210698240 db 32 33 7 Kw))&&(a2 cr fb eu cm dq 0x861862924 9 Kx))&&(a2 vf 285214208 134320192 gc 32 32 5 Ky)))=true:=by decide +kernel
lemma j4:(((((((a2 tb 8593082112 xp jo 0 0 4 Kz)&&(a2 cr fb eu cm dx 0x249219238e1 9 La))&&(a2 fr zy 138412032 255 0 0 3 Lb))&&(a2 zv zy 138514432 gc 32 33 5 Lc))&&((((a2 kv 3426048 4296768 db 32 32 6 Ld)&&(a2 xj 8592295424 18257907776 db 32 33 7 Le))&&(a2 cr fb eu cm dw 0x218a3924 9 Lf))&&(a2 cr fb eu cm dw 0x24864921 9 Lg)))&&((((a2 cr fb eu cm fl 0x8e4864 9 Lh)&&(a2 co dh dl cf dw 0x22820965 10 Li))&&(a2 gi 2148812032 22553374912 dd dw zf 8 Lj))&&(a2 co dh dl cf dw 0x22821965 10 Lk)))&&((((a2 fu yc xo cm da 0x208618a4924924922 9 Ll)&&(a2 fu yc xo cm cz 0x8618a4924924922 9 Lm))&&(a2 co dh dl cf 2080 2081 10 Ln))&&(a2 il 8593344256 22552772672 db 32 32 5 Lo)))=true:=by decide +kernel
lemma j5:(((((((a2 cr fb eu cm dq 0x8218e2923 8 Lp)&&(a2 cr fb eu cm dq 0x9218e2923 8 Lq))&&(a2 co dh dl cf dq 0x8e1863921 10 Lr))&&(a2 co dh dl cf dx 0x25964921863 10 Ls))&&((((a2 co dh dl cf 32 32 10 Lt)&&(a2 co dh dl cf dq 0x8e18e4861 10 Lu))&&(a2 co dh dl cf 32 32 10 Lv))&&(a2 co dh dl cf 32 32 10 Lw)))&&((((a2 6923904 2098688 4825216 jo 0 0 3 Lx)&&(a2 co dh dl cf da 0x269219a18e3961965 10 Ly))&&(a2 co dh dl cf 32 32 10 Lz))&&(a2 co dh dl cf 32 32 10 Ma)))&&((((a2 co dh dl cf dx 0x25863924961 10 Mb)&&(a2 mt 8589952768 22548680768 db 32 32 5 Mc))&&(a2 cr fb eu cm dq 0x8228e38e3 8 Md))&&(a2 cr fb eu cm dw zf 8 Me)))=true:=by decide +kernel
lemma j6:(((((((a2 co dh dl cf en yn 10 Mf)&&(a2 jf yj xq ee dw 0x218e38e3 8 Mg))&&(a2 dg gy gw ck 32 32 9 Mh))&&(a2 dg gy gw ck 32 33 9 Mi))&&((((a2 dg gy gw ck 32 33 9 Mj)&&(a2 dg gy gw ck 32 32 9 Mk))&&(a2 dg gy gw ck dx 0x21923924924 9 Ml))&&(a2 dg gy gw ck 32 32 9 Mm)))&&((((a2 dg gy gw ck 32 33 9 Mn)&&(a2 dg gy gw ck er aa9 9 Mo))&&(a2 a7 dp eh cg da 0x249259249238a4925 14 Mp))&&(a2 xe 8861533952 rp dt 32 32 8 Mq)))&&((((a2 kd 8878571548 22754201601 kx da 0x269218a69a68a3862 11 Mr)&&(a2 cy el ei cq 32 32 11 Ms))&&(a2 cy el ei cq 32 32 11 Mt))&&(a2 jb yx vz dd fl 0x8238a2 8 Mu)))=true:=by decide +kernel
lemma j7:(((((((a2 dk la ka dt dj sp 9 Mv)&&(a2 dk la ka dt dj 0x21921922924924 9 Mw))&&(a2 dk la ka dt dj sp 9 Fe))&&(a2 dk la ka dt ep 0x921922924924 9 Ff))&&((((a2 iz 10740713216 55847790720 cf dq 0x8218a48e5 10 Mx)&&(a2 cy el ei cq 2080 2081 11 My))&&(a2 cy el ei cq 2080 2081 11 Mz))&&(a2 cy el ei cq 32 32 11 Na)))&&((((a2 cy el ei cq 32 34 11 Nb)&&(a2 cy el ei cq 32 33 11 Nc))&&(a2 du iq ib ct 32 34 10 Nd))&&(a2 du iq ib ct 32 34 10 Nf)))&&((((a2 du iq ib ct 32 33 10 Ng)&&(a2 wl yi 39728494784 0x3fffffffffffff 32 32 9 Nh))&&(a2 du iq ib ct 32 32 10 Ni))&&(a2 du iq ib ct 32 33 10 Nj)))=true:=by decide +kernel
lemma j8:(((((((a2 du iq ib ct cz 0x8e39249249658a2 10 Nk)&&(a2 cy el ei cq 32 32 11 Nl))&&(a2 cy el ei cq 32 34 11 Nm))&&(a2 cy el ei cq 32 34 11 Nn))&&((((a2 cy el ei cq um ul 11 No)&&(a2 s3 10737549312 51539714048 32767 32 32 4 Np))&&(a2 ff yh we dt cz 0x8239258238a4924 9 Nq))&&(a2 ff yh we dt dj 0x239258238a4924 9 Nr)))&&((((a2 es ku kq cf 32 32 10 Ns)&&(a2 es ku kq cf 32 32 10 Nt))&&(a2 es ku kq cf 2080 2080 10 Nu))&&(a2 es ku kq cf 2080 2145 10 Nv)))&&((((a2 dn ny my ck de 0x8238e18628a28a28a2 8 Nw)&&(a2 dn ny my ck de 0x8e08e18628a28a28a2 8 Nx))&&(a2 dn ny my ck dj 0x218628a28a28a2 8 Ny))&&(a2 es ku kq cf da 0x218218a49249248e3 10 Nz)))=true:=by decide +kernel
lemma j9:(((((((a2 es ku kq cf cz 0x8218a49249248e3 10 Oa)&&(a2 L5 20202240 235450560 ck dw 0x238e0863 8 Ob))&&(a2 sy 10739646520 51552821250 ck dw 0x218e28a3 8 Oc))&&(a2 lc yg wj cf de 0x8638618a2925965964 10 Od))&&((((a2 lc yg wj cf cz 0x8618a2925965964 10 Oe)&&(a2 a7 dp eh cg cz 0x8e49249648e28a4 14 Of))&&(a2 py 2148943104 56921503936 ct da 0x218629249228618a2 10 Og))&&(a2 dy jk ju dc gz aa0 12 Oh)))&&((((a2 dy jk ju dc gz aa1 12 Oi)&&(a2 dy jk ju dc dw 0x238e2922 12 Oj))&&(a2 dy jk ju dc fa zg 12 Ok))&&(a2 sd 288636956 239710211 cf 32 32 10 Er)))&&((((a2 a7 dp eh cg dx 0x22963925963 14 Es)&&(a2 ek li jz ct 32 34 10 Et))&&(a2 ek li jz ct 32 33 10 Eu))&&(a2 vs 8875279872 53284542528 dd dj 0x249218648e28e3 9 Ev)))=true:=by decide +kernel
lemma v7:(((((a2 ek li jz ct 32 32 10 Ew)&&(a2 ek li jz ct 32 34 10 Ex))&&((a2 ek li jz ct da 0x258628a49659658e4 10 Ey)&&(a2 a7 dp eh cg cz 0x8e4924924924923 14 Ez)))&&((a2 a7 dp eh cg er aa5 14 Fa)&&(a2 a7 dp eh cg en ym 14 Fb)))&&((a2 a7 dp eh cg er aa6 14 Fc)&&(a2 a7 dp eh cg cw mb 14 Fd)))=true:=by decide +kernel
lemma q55:(!o4 cg dx 0x22963925963 14 (f8 a7 dp Es aF))=true:=by decide +kernel
lemma q63:a4 gx 270532608 138510336 255 0 0 4 [] Wg ak=true:=by decide +kernel
lemma s0:N gx ak 4:=c1 (F (F k3)) a3 q63
lemma s1:N lh ak 4:=V (F (F (F b6))) s0
lemma e8:N mm ao 4:=V (I (F (F b6))) s1
lemma D9:N jg ap 4:=V (G (F (F b6))) e8
lemma q65:N jg aq 4:=V (H (F (F b6))) D9
lemma q64:a4 pg 263184 4194369 511 0 0 4 [] Wh ak=true:=by decide +kernel
lemma w7:N pg ak 4:=c1 (I (F k3)) a3 q64
lemma t7:N jn ak 4:=V (F (I (F b6))) w7
lemma Wi:N zt an 4:=V (I (I (F b6))) t7
lemma Ch:N tj aq 4:=V (G (I (F b6))) Wi
lemma R4:N ro ao 4:=V (H (I (F b6))) e8
lemma P9:N ll al 4:=V (F (G (F b6))) R4
lemma D3:N nz aq 4:=V (I (G (F b6))) P9
lemma Vr:N oa aq 4:=V (G (G (F b6))) D3
lemma q5p:N 20401095872 aq 4:=V (H (G (F b6))) P9
lemma q5q:N 40802191744 aq 4:=V (F (H (F b6))) D3
lemma q5r:N 40802189350 aq 4:=V (I (H (F b6))) w7
lemma q5s:N 23622320150 aq 4:=V (G (H (F b6))) w7
lemma D4:N gv ao 4:=V (H (H (F b6))) s0
lemma q5t:N 553785408 ao 4:=V (F (F (I b6))) D4
lemma q56:a4 tv L0 536942656 gc 32 33 6 [] Uy ao=true:=by decide +kernel
lemma Ca:N tv ao 6:=c1 (G (F k3)) (E q5t a3) q56
lemma Q0:N ob ao 6:=V (I (F (I b6))) Ca
lemma o9:N fz ak 6:=V (G (F (I b6))) Q0
lemma J1:N po aq 6:=V (H (F (I b6))) o9
lemma D5:N mw aq 6:=V (F (I (I b6))) J1
lemma Vs:N fc aq 6:=V (I (I (I b6))) D5
lemma Vt:N jy aq 6:=V (G (I (I b6))) D5
lemma w5:N fk ak 6:=V (H (I (I b6))) o9
lemma D6:N mz ak 4:=V (F (G (I b6))) s1
lemma q8:N fp ak 4:=V (I (G (I b6))) D6
lemma Q1:N yo ak 4:=V (G (G (I b6))) q8
lemma J2:N ui ak 4:=V (H (G (I b6))) s0
lemma Vu:N 8788032 ak 4:=V (F (H (I b6))) s0
lemma Vv:N 4527168 ak 4:=V (I (H (I b6))) D6
lemma q57:a4 fk 393264 12652545 gc 2080 2210 7 [] Uz aN=true:=by decide +kernel
lemma Q2:N fk aN 7:=c1 (H (F k3)) (E (a1 (G (H (I b6))) t7) (E (a1 (G (H (I b6))) J2) a3)) q57
lemma q58:a4 lz 394288 12654657 db dx 0x208e38e3861 8 [] Va aN=true:=by decide +kernel
lemma q5u:Y lz aN 8 []:=a9 (F (I k3)) (E (a1 (G (H (I b6))) w5) (E (a1 (G (H (I b6))) o9) (E (a1 (G (H (I b6))) Q1) (E (a1 (G (H (I b6))) J2) (E (a1 (G (H (I b6))) Vu) (E (a1 (G (H (I b6))) Vv) (E Q2 a3))))))) q58
lemma q59:a4 lz 394288 12654657 db dq 0x8e38e3861 8 [ce] Vb ak=true:=by decide +kernel
lemma q5v:Y lz ak 8 [ce]:=a9 (I (I k3)) (E w5 (E o9 (E Q1 (E J2 (E Vu (E Vv a3)))))) q59
lemma q5w:Y lz ak 8 []:=b5 ce (H (H (I b6))) q5u (b4 (F (F (G b6))) q5v)
lemma Q3:N lz ak 8:=f5 q5w
lemma J3:N oy aq 8:=V (I (F (G b6))) Q3
lemma q5x:N fx aq 8:=V (G (F (G b6))) J3
lemma y7:N ik al 4:=V (H (F (G b6))) e8
lemma q5y:N rk al 4:=V (F (I (G b6))) y7
lemma Q4:N rd al 6:=V (I (I (G b6))) o9
lemma q5z:N jx al 6:=V (G (I (G b6))) Q4
lemma q5A:N mv al 8:=V (H (I (G b6))) J3
lemma D7:N gv ak 4:=V (F (G (G b6))) s0
lemma q5a:a4 nx 270663680 717856768 0x7ffffff 2080 2145 6 [] Vc ak=true:=by decide +kernel
lemma Cb:N nx ak 6:=c1 (G (I k3)) (E s0 (E D7 a3)) q5a
lemma q5B:N 721599168 aw 6:=V (I (G (G b6))) Cb
lemma Vw:N wf ao 6:=V (G (G (G b6))) q5B
lemma q5C:N nx ao 6:=V (H (G (G b6))) Vw
lemma Q5:N ld ak 6:=V (F (H (G b6))) q5C
lemma q5D:N ld al 6:=V (I (H (G b6))) Q5
lemma q5b:a4 jb yx vz dd dq 0x8a08a2924 9 [] Vd al=true:=by decide +kernel
lemma q5E:N jb al 9:=c1 (H (I k3)) (E y7 (E q5y (E Q4 (E q5z (E q5A (E q5D a3)))))) q5b
lemma Q6:N gi aq 9:=V (G (H (G b6))) q5E
lemma q5F:N 41886157287 aq 9:=V (H (H (G b6))) Q6
lemma q5c:a4 rr 8589950976 yv 255 0 0 4 [] Ve ay=true:=by decide +kernel
lemma Cc:N rr ay 4:=c1 (F (G k3)) a3 q5c
lemma q5d:a4 nf 8606728192 yu jo 32 34 7 [] Vf az=true:=by decide +kernel
lemma J4:N nf az 7:=c1 (I (G k3)) (E (a1 (F (F (H b6))) Cc) a3) q5d
lemma q5G:N ww bf 7:=V (I (F (H b6))) J4
lemma q5e:a4 dv lj jv gb 32 33 9 [] Vg bf=true:=by decide +kernel
lemma q5H:Y dv bf 9 []:=a9 (G (G k3)) (E q5G a3) q5e
lemma Q7:N ix az 7:=V (G (F (H b6))) J4
lemma Vx:N ww bk 7:=V (H (F (H b6))) Q7
lemma q5f:a4 dv lj jv gb 32 33 9 [cb] Vh bk=true:=by decide +kernel
lemma q5I:Y dv bk 9 [cb]:=a9 (H (G k3)) (E Vx a3) q5f
lemma q5J:N o5 bl 7:=V (F (I (H b6))) J4
lemma q5g:a4 dv lj jv gb 32 33 9 [cj,cb] Vi bl=true:=by decide +kernel
lemma q5K:Y dv bl 9 [cj,cb]:=a9 (F (H k3)) (E q5J a3) q5g
lemma Vy:N ij bd 7:=V (I (I (H b6))) Q2
lemma q5L:N fz aN 7:=V (G (I (H b6))) Vy
lemma q5h:a4 dv lj jv gb 32 33 9 [cj,cd,cb] Vj aN=true:=by decide +kernel
lemma q5M:Y dv aN 9 [cj,cd,cb]:=a9 (I (H k3)) (E q5L a3) q5h
lemma J5:N je ak 4:=V (H (I (H b6))) q8
lemma q5N:N 18258067473 ak 4:=V (F (G (H b6))) q8
lemma q5O:N 54774205632 ak 6:=V (I (G (H b6))) Q5
lemma q5i:a4 dv lj jv gb dx 0x22922924924 9 [ce,cj,cd,cb] Vk ak=true:=by decide +kernel
lemma q5P:Y dv ak 9 [ce,cj,cd,cb]:=a9 (G (H k3)) (E Q1 (E J5 (E w7 (E q8 (E o9 (E q5N (E q5O a3))))))) q5i
lemma q5Q:Y dv ak 9 [cj,cd,cb]:=b5 ce (H (H (I b6))) q5M (b4 (G (G (H b6))) q5P)
lemma q5R:Y dv ak 9 [cj,cb]:=b5 cd (H (G (H b6))) q5K (b4 (F (H (H b6))) q5Q)
lemma q5S:Y dv ak 9 [cb]:=b5 cj (I (H (H b6))) q5I (b4 (G (H (H b6))) q5R)
lemma q5T:Y dv ak 9 []:=b5 cb (H (H (H b6))) q5H (b4 (F (F (F c2))) q5S)
lemma Vz:N dv ak 9:=f5 q5T
lemma Cd:N dv aq 9:=V (I (F (F c2))) Vz
lemma Wa:N lf aq 6:=V (G (F (F c2))) Q4
lemma q5U:N jx aq 6:=V (H (F (F c2))) D5
lemma q5j:a4 vy 2148533556 55847684226 ck dq 0x8a28a2922 9 [] Vl aq=true:=by decide +kernel
lemma q5V:N vy aq 9:=c1 (H (H k3)) (E Wa (E Ch (E Vt (E q5U (E D5 (E Vs a3)))))) q5j
set_option maxHeartbeats 0 in
lemma q5k:a4 mh 2148795700 56921426115 zd fa zh 11 [] Vm aq=true:=by decide +kernel
lemma J6:N mh aq 11:=c1 (F (F k4)) (E q65 (E Ch (E Vr (E q5p (E q5q (E q5r (E q5s (E Vs (E D5 (E Vt (E q5x (E J3 (E q5F (E Cd (E q5V a3))))))))))))))) q5k
lemma Q8:N ra al 11:=V (F (I (F c2))) J6
lemma q5W:Y a7 (B 2015) 14 (B 2015):=e5 e3 e6 (I (I (F c2))) (a1 (G (I (F c2))) Q8)
lemma Wb:N oz bs 7:=V (H (I (F c2))) Q7
lemma q5l:a4 ss 2148794368 5369233408 511 0 0 3 [] Vn X=true:=by decide +kernel
lemma Ce:a6 ss 3:=i5 (I (F k4)) a3 q5l
lemma w6:a6 ke 3:=b2 (V (F (G (F c2))) (a5 Ce))
lemma Q9:N ft ao 6:=V (I (G (F c2))) Q4
lemma Wc:N gq ar 6:=V (G (G (F c2))) Q9
lemma D8:a6 og 3:=b2 (V (H (G (F c2))) (a5 Ce))
lemma q5X:a6 11995709440 3:=b2 (V (F (H (F c2))) (a5 D8))
lemma q5Y:N 20719861760 aq 4:=V (I (H (F c2))) w7
lemma q5m:a4 fj yd 4295532544 gc 0 0 5 [] Vo X=true:=by decide +kernel
lemma q2:a6 fj 5:=i5 (G (F k4)) a3 q5m
lemma Wd:a6 lp 5:=b2 (V (G (H (F c2))) (a5 q2))
lemma q5Z:N nd aq 6:=V (H (H (F c2))) J1
lemma q60:N 23991418880 aq 4:=V (F (F (I c2))) D3
set_option maxHeartbeats 0 in
lemma q5n:a4 kb 11026038784 22788177920 dt da 0x258e39259669a39a2 10 [] Vp bs=true:=by decide +kernel
lemma R0:N kb bs 10:=c1 (H (F k4)) (E Wb (E (Z 3951 w6) (E (a1 (I (F (I c2))) Wc) (E (Z 3951 D8) (E (Z 3951 q5X) (E (a1 (G (F (I c2))) D3) (E (a1 (G (F (I c2))) q5Y) (E (Z 3951 Wd) (E (a1 (G (F (I c2))) J1) (E (a1 (G (F (I c2))) q5Z) (E (a1 (G (F (I c2))) q60) a3))))))))))) q5n
lemma q61:N 1039650816 (B 2031) 10:=V (H (F (I c2))) R0
lemma q62:Y a7 (B 2031) 14 (B 2031):=e5 e3 e6 (F (I (I c2))) q61
lemma q5o:a4 gn uj 67108865 255 0 0 4 [] Vq ap=true:=by decide +kernel
lemma y8:N gn ap 4:=c1 (F (I k4)) a3 q5o
lemma y9:N im ak 4:=V (I (I (I c2))) y8
lemma G0:N fq ak 4:=V (G (I (I c2))) y9
lemma V7:N nn ao 4:=V (H (I (I c2))) G0
lemma L2:N oi ao 4:=V (F (G (I c2))) V7
lemma B5:N pi ax 4:=V (I (G (I c2))) L2
lemma Op:N gl ay 4:=V (G (G (I c2))) B5
lemma hI:a4 fc 2148533504 rq gc 0 0 5 [] Fs X=true:=by decide +kernel
lemma p8:a6 fc 5:=i5 (I (I k4)) a3 hI
lemma V8:a6 md 5:=b2 (V (H (G (I c2))) (a5 p8))
lemma L3:a6 jy 5:=b2 (V (F (H (I c2))) (a5 V8))
lemma V9:a6 lf 5:=b2 (V (I (H (I c2))) (a5 L3))
lemma L4:a6 re 5:=b2 (V (G (H (I c2))) (a5 V9))
lemma G1:a6 fk 5:=b2 (V (H (H (I c2))) (a5 L4))
lemma L6:a6 tx 5:=b2 (V (F (F (G c2))) (a5 G1))
lemma hJ:a4 it 19267624 679514113 ee fl 0x8e2863 8 [] Ft az=true:=by decide +kernel
lemma W0:N it az 8:=c1 (G (I k4)) (E (a1 (F (F (H b6))) Op) (E (a1 (I (F (G c2))) Q0) (E (Z 3579 L6) (E (a1 (I (F (G c2))) D4) a3)))) hJ
lemma hO:a4 gl 2228264 8421376 255 0 0 4 [] Fu ak=true:=by decide +kernel
lemma n5:N gl ak 4:=c1 (H (I k4)) a3 hO
lemma Oq:N jc al 4:=V (G (F (G c2))) n5
lemma Os:N jc ao 4:=V (H (F (G c2))) Oq
lemma Ot:N wq az 7:=V (F (I (G c2))) J4
lemma Ou:N wt ao 4:=V (I (I (G c2))) w7
lemma G2:N pb aF 4:=V (G (I (G c2))) Cc
lemma qL:N 11182080 ay 4:=V (H (I (G c2))) G2
lemma hQ:a4 wo 10739646504 34368692226 ee dw ze 8 [] Fv az=true:=by decide +kernel
lemma qM:N wo az 8:=c1 (F (G k4)) (E (a1 (I (F (G c2))) Q9) (E (a1 (I (F (G c2))) Os) (E (a1 (F (F (H b6))) Op) (E (a1 (I (F (G c2))) Ou) (E (a1 (F (F (H b6))) qL) a3))))) hQ
lemma qN:N jw az 8:=V (F (G (G c2))) qM
lemma hU:a4 dk la ka dt dw 0x218a5961 10 [] Fw az=true:=by decide +kernel
lemma W1:N dk az 10:=c1 (I (G k4)) (E W0 (E (a1 (I (F (G c2))) D4) (E (a1 (I (F (G c2))) Os) (E Ot (E qN a3))))) hU
lemma qO:N mi bf 10:=V (I (G (G c2))) W1
lemma qP:Y a7 bf 14 bf:=e5 e3 e6 (G (G (G c2))) qO
lemma Ov:N md aq 6:=V (H (G (G c2))) J1
lemma Ow:a6 oc 3:=b2 (V (F (H (G c2))) (a5 D8))
set_option maxHeartbeats 0 in
lemma hV:a4 jl 2165571840 5469896896 db dq 0x923923861 8 [] Fx aq=true:=by decide +kernel
lemma Ox:N jl aq 8:=c1 (G (G k4)) (E Ov (E J1 (E D3 (E (Z 3967 D8) (E Vr (E (Z 3967 Ow) a3)))))) hV
lemma L7:N fx al 8:=V (I (H (G c2))) Ox
lemma v8:N fs al 8:=V (G (H (G c2))) L7
lemma L8:N ts ao 8:=V (H (H (G c2))) v8
lemma qQ:N pp ao 8:=V (F (F (H c2))) L8
lemma qR:N rn aq 4:=V (I (F (H c2))) P9
lemma hW:a4 th 2147500032 22548656128 4095 32 32 5 [] Fy aq=true:=by decide +kernel
lemma Oy:N th aq 5:=c1 (H (G k4)) (E qR a3) hW
lemma qS:N 51552390144 ao 5:=V (G (F (H c2))) Oy
lemma hX:a4 ta 2147483680 34930165890 4095 32 32 5 [] Fz al=true:=by decide +kernel
lemma Oz:N ta al 5:=c1 (F (H k4)) (E y7 a3) hX
lemma qT:N 35442268224 ao 5:=V (H (F (H c2))) Oz
lemma qU:N 36516276352 ao 5:=V (F (I (H c2))) Oy
lemma hY:a4 wi L0 53150292032 oh 32 32 7 [] Ga ao=true:=by decide +kernel
lemma qV:N wi ao 7:=c1 (I (H k4)) (E Ca a3) hY
lemma qW:N 15445632 ax 7:=V (I (I (H c2))) qV
lemma qX:N ir ao 6:=V (G (I (H c2))) Ca
lemma hZ:a4 wh ub 53162872832 oh 32 32 7 [] Gb ao=true:=by decide +kernel
lemma qY:N wh ao 7:=c1 (G (H k4)) (E qX a3) hZ
lemma qZ:N 11451072 ax 7:=V (H (I (H c2))) qY
lemma rA:N 9318400 ax 4:=V (F (G (H c2))) G2
lemma rB:N 208000 ax 4:=V (I (G (H c2))) D3
lemma rC:N 818085888 ao 4:=V (G (G (H c2))) D4
lemma rD:N pb ax 4:=V (H (G (H c2))) G2
lemma iA:a4 ir ub 549523456 gc 2080 2210 7 [] Gc bd=true:=by decide +kernel
lemma rE:N ir bd 7:=c1 (H (H k4)) (E (a1 (F (H (H c2))) rC) (E (a1 (I (H (H c2))) rD) a3)) iA
lemma iB:a4 sc ub 583610368 oh 32 32 8 [] Gd bd=true:=by decide +kernel
lemma L9:N sc bd 8:=c1 (F (F k5)) (E rE a3) iB
lemma rF:N 62292467712 bd 8:=V (G (H (H c2))) L9
lemma rG:N 61218459648 bd 8:=V (H (H (H c2))) L9
lemma rH:N 46171077312 bd 8:=V (F (F (F c5))) L9
lemma rI:N 61203521088 bd 8:=V (I (F (F c5))) L9
lemma rJ:N ly bd 7:=V (G (F (F c5))) Q2
lemma rK:N 10918464 bd 7:=V (H (F (F c5))) Vy
lemma iC:a4 vp 10739910144 52626569408 ct gz aa2 11 [] Ge bd=true:=by decide +kernel
lemma rL:N vp bd 11:=c1 (I (F k5)) (E (a1 (F (H (H c2))) qQ) (E (a1 (F (H (H c2))) qS) (E (a1 (F (H (H c2))) qT) (E (a1 (F (H (H c2))) qU) (E (a1 (I (H (H c2))) qW) (E (a1 (I (H (H c2))) qZ) (E (a1 (I (H (H c2))) rA) (E (a1 (I (H (H c2))) rB) (E rF (E rG (E rH (E rI (E rJ (E rK a3)))))))))))))) iC
lemma rM:Y a7 bd 14 bd:=e5 e3 e6 (F (I (F c5))) rL
lemma Pa:N lr bo 10:=V (I (I (F c5))) W1
lemma Pb:N wy bR 10:=V (G (I (F c5))) Pa
lemma W2:N ms bL 10:=V (H (I (F c5))) Pb
lemma rN:N ff (B 2045) 10:=V (F (G (F c5))) W2
lemma rO:Y a7 (B 2045) 14 (B 2045):=e5 e3 e6 (I (G (F c5))) rN
lemma iD:a4 eg 8593096704 4295000064 255 0 0 3 [] Gf X=true:=by decide +kernel
lemma rP:a6 eg 3:=i5 (G (F k5)) a3 iD
lemma iE:a4 ji sr yv gc 32 33 5 [] Gg ak=true:=by decide +kernel
lemma G3:N ji ak 5:=c1 (H (F k5)) (E (Z 4087 rP) a3) iE
lemma W3:N vl ak 5:=V (G (G (F c5))) G3
lemma W4:N yz an 5:=V (H (G (F c5))) W3
lemma M0:N px an 5:=V (F (H (F c5))) W4
lemma Pc:N vu an 5:=V (I (H (F c5))) M0
lemma rQ:N jc ax 4:=V (G (H (F c5))) B5
lemma iF:a4 mg 8858501176 52210794496 ee ia 0x238e2 8 [] Gh bj=true:=by decide +kernel
lemma G4:N mg bj 8:=c1 (F (I k5)) (E (a1 (H (H (F c5))) Pc) (E (a1 (F (F (I c5))) rQ) (E (a1 (F (F (I c5))) B5) a3))) iF
lemma rR:N io bc 8:=V (I (F (I c5))) G4
lemma iG:a4 ed kz kg ck 32 32 9 [] Gi bc=true:=by decide +kernel
lemma rS:Y ed bc 9 []:=a9 (I (I k5)) (E rR a3) iG
lemma M1:N rl bg 8:=V (G (F (I c5))) G4
lemma rT:N io aN 8:=V (H (F (I c5))) M1
lemma iH:a4 ed kz kg ck 32 32 9 [ch] Gj aN=true:=by decide +kernel
lemma rU:Y ed aN 9 [ch]:=a9 (G (I k5)) (E rT a3) iH
lemma Pd:N ex au 8:=V (F (I (I c5))) L7
lemma iI:a4 ed kz kg ck 32 32 9 [ce,ch] Gk bl=true:=by decide +kernel
lemma rV:Y ed bl 9 [ce,ch]:=a9 (H (I k5)) (E (a1 (I (I (I c5))) Pd) a3) iI
lemma rW:N io bh 8:=V (G (I (I c5))) M1
lemma iJ:a4 ed kz kg ck 32 32 9 [ce,ch,cd] Gl bh=true:=by decide +kernel
lemma rX:Y ed bh 9 [ce,ch,cd]:=a9 (F (G k5)) (E rW a3) iJ
lemma p9:N fr ak 4:=V (H (I (I c5))) B5
lemma M2:N mo ak 4:=V (F (G (I c5))) p9
lemma W5:N tm ak 5:=V (I (G (I c5))) G3
lemma iK:a4 io 8610136064 yu ee ia 0x21861 7 [] Gm ak=true:=by decide +kernel
lemma W6:N io ak 7:=c1 (I (G k5)) (E G3 (E W3 (E W5 a3))) iK
lemma M3:a6 ud 5:=b2 (V (G (G (I c5))) (a5 L6))
lemma q5:a6 iu 5:=b2 (V (H (G (I c5))) (a5 M3))
lemma m5:a6 ey 5:=b2 (V (F (H (I c5))) (a5 M3))
lemma iL:a4 ex yq rp db 2080 2145 7 [] Gn ak=true:=by decide +kernel
lemma B6:N ex ak 7:=c1 (G (G k5)) (E (Z 4087 q5) (E (Z 4087 m5) a3)) iL
set_option maxHeartbeats 0 in
lemma iM:a4 ed kz kg ck dx 0x218638e3924 9 [ce,ch,cc,cd] Go ak=true:=by decide +kernel
lemma rY:Y ed ak 9 [ce,ch,cc,cd]:=a9 (H (G k5)) (E M2 (E p9 (E G3 (E W3 (E W5 (E W6 (E B6 a3))))))) iM
lemma rZ:Y ed ak 9 [ce,ch,cd]:=b5 cc (I (H (I c5))) rX (b4 (G (H (I c5))) rY)
lemma sB:Y ed ak 9 [ce,ch]:=b5 cd (H (G (H b6))) rV (b4 (H (H (I c5))) rZ)
lemma sC:Y ed ak 9 [ch]:=b5 ce (H (H (I b6))) rU (b4 (F (F (G c5))) sB)
lemma sD:Y ed ak 9 []:=b5 ch (I (F (G c5))) rS (b4 (G (F (G c5))) sC)
lemma sE:N ed ak 9:=f5 sD
lemma Pe:N vt an 9:=V (H (F (G c5))) sE
lemma q6:N ko an 4:=V (F (I (G c5))) L2
lemma q0:N gk ak 4:=V (I (I (G c5))) q6
lemma iN:a4 ew 2490408 8425473 gc 2080 2145 6 [] Gp ak=true:=by decide +kernel
lemma n6:N ew ak 6:=c1 (F (H k5)) (E n5 (E q0 a3)) iN
lemma o7:N eo al 6:=V (G (I (G c5))) n6
lemma Pf:N mr ar 6:=V (H (I (G c5))) o7
lemma Pg:N zx ap 6:=V (F (G (G c5))) Pf
lemma sF:N ph ax 6:=V (I (G (G c5))) Pg
lemma G5:N lw an 4:=V (G (G (G c5))) q6
lemma Ph:N lw ar 4:=V (H (G (G c5))) G5
lemma sG:N 822083633 an 4:=V (F (H (G c5))) Ph
lemma sH:N sh an 4:=V (I (H (G c5))) G5
lemma W7:N gn an 4:=V (G (H (G c5))) n5
lemma x7:N eg ao 4:=V (H (H (G c5))) W7
lemma B7:N nl ar 4:=V (F (F (H c5))) x7
lemma B8:N lx ak 4:=V (I (F (H c5))) B7
lemma sI:N lx an 4:=V (G (F (H c5))) B8
lemma sJ:N nj an 4:=V (H (F (H c5))) q6
lemma W8:N lp al 6:=V (F (I (H c5))) o7
lemma Pi:N ii ao 6:=V (I (I (H c5))) W8
lemma W9:N pj ao 6:=V (G (I (H c5))) Pi
lemma Pj:N lu an 6:=V (H (I (H c5))) W9
lemma Pk:N lv an 6:=V (F (G (H c5))) Pj
lemma Pl:N zo an 5:=V (I (G (H c5))) W4
lemma iO:a4 js 286523444 616562689 db dj 0x228618e38e38e3 8 [] Gq an=true:=by decide +kernel
lemma G6:N js an 8:=c1 (I (H k5)) (E sG (E sH (E sI (E W7 (E sJ (E q6 (E Pj (E Pk (E Pl a3))))))))) iO
lemma Pm:N zj an 8:=V (G (G (H c5))) G6
lemma sK:N jq bj 8:=V (H (G (H c5))) G4
lemma B9:N dz ao 4:=V (F (H (H c5))) x7
lemma o8:N dz al 4:=V (I (H (H c5))) B9
lemma t4:N iv ak 4:=V (G (H (H c5))) q6
lemma q1:N fo al 4:=V (H (H (H c5))) t4
lemma v9:N gr al 4:=V (F (F (F b3))) q1
lemma Pn:N xg ay 4:=V (I (F (F b3))) Cc
lemma iP:a4 jf yj xq ee dw ze 8 [] Gr be=true:=by decide +kernel
lemma M4:N jf be 8:=c1 (G (H k5)) (E (a1 (G (F (F b3))) o7) (E (a1 (G (F (F b3))) o8) (E (a1 (G (F (F b3))) v9) (E (a1 (G (F (F b3))) q1) (E (a1 (H (F (F b3))) Pn) a3))))) iP
lemma sL:N 62277263418 be 8:=V (F (I (F b3))) M4
lemma sM:N jw bj 8:=V (I (I (F b3))) sL
lemma iQ:a4 s4 8877637688 53297123329 cf dq 0x8a28a4866 11 [] Gs bj=true:=by decide +kernel
lemma Po:N s4 bj 11:=c1 (H (H k5)) (E (a1 (F (F (I c5))) B5) (E (a1 (H (H (F c5))) Pe) (E (a1 (F (F (I c5))) sF) (E (a1 (H (H (F c5))) Pm) (E sK (E sM a3)))))) iQ
lemma sN:Y a7 bj 14 bj:=e5 e3 e6 (G (I (F b3))) Po
lemma X0:N jp ax 8:=V (H (I (F b3))) L8
lemma X1:N mf ax 8:=V (F (G (F b3))) X0
lemma x8:a6 ly 5:=b2 (V (I (G (F b3))) (a5 G1))
lemma C0:a6 ir 5:=b2 (V (G (G (F b3))) (a5 x8))
lemma X2:N pl ak 4:=V (H (G (F b3))) n5
lemma M5:N ua ak 4:=V (F (H (F b3))) X2
lemma M6:N su ak 4:=V (I (H (F b3))) q6
lemma iR:a4 yy 2490424 12685313 ee 32 32 8 [] Gt aN=true:=by decide +kernel
lemma Pp:N yy aN 8:=c1 (F (F k6)) (E Q2 a3) iR
lemma iS:a4 ec kt kp cm de pd 9 [] Gu aN=true:=by decide +kernel
lemma sO:Y ec aN 9 []:=a9 (I (F k6)) (E (Z 4023 C0) (E (a1 (G (H (I b6))) D7) (E (a1 (G (H (I b6))) p9) (E (a1 (G (H (I b6))) s0) (E (a1 (G (H (I b6))) M5) (E (a1 (G (H (I b6))) B8) (E (a1 (G (H (I b6))) q0) (E (a1 (G (H (I b6))) n5) (E (a1 (G (H (I b6))) M6) (E (a1 (G (H (I b6))) w5) (E (a1 (G (H (I b6))) n6) (E Pp a3)))))))))))) iS
lemma sP:N 174720 ay 4:=V (G (H (F b3))) D6
lemma sQ:N mj ay 6:=V (H (H (F b3))) Pi
lemma G7:N ox an 4:=V (F (F (I b3))) y9
lemma X3:N 216320 aw 4:=V (I (F (I b3))) G7
lemma X4:N kr aw 4:=V (G (F (I b3))) X3
lemma iT:a4 mr 285230336 67178560 gc 32 33 6 [] Gv bi=true:=by decide +kernel
lemma X5:N mr bi 6:=c1 (G (F k6)) (E (a1 (H (F (I b3))) X4) a3) iT
lemma Pq:N eo bg 6:=V (F (I (I b3))) X5
lemma iU:a4 ig yi 38654748800 ee ia 0x21863 8 [] Gw bg=true:=by decide +kernel
lemma X6:N ig bg 8:=c1 (H (F k6)) (E (a1 (I (I (I b3))) sP) (E (a1 (I (I (I b3))) sQ) (E Pq a3))) iU
lemma X7:N it bh 8:=V (G (I (I b3))) X6
lemma iV:a4 ec kt kp cm de pd 9 [ce] Gx bh=true:=by decide +kernel
lemma sR:Y ec bh 9 [ce]:=a9 (F (I k6)) (E (Z 3575 C0) (E (a1 (H (I (I b3))) D7) (E (a1 (H (I (I b3))) p9) (E (a1 (H (I (I b3))) s0) (E (a1 (H (I (I b3))) M5) (E (a1 (H (I (I b3))) B8) (E (a1 (H (I (I b3))) q0) (E (a1 (H (I (I b3))) n5) (E (a1 (H (I (I b3))) M6) (E (a1 (H (I (I b3))) w5) (E (a1 (H (I (I b3))) n6) (E X7 a3)))))))))))) iV
lemma Pr:N ix bf 7:=V (F (G (I b3))) Q7
lemma iW:a4 ec kt kp cm de 0x8628a4924924924923 9 [ce,cc] Gy bf=true:=by decide +kernel
lemma sS:Y ec bf 9 [ce,cc]:=a9 (I (I k6)) (E (Z 2039 C0) (E (a1 (I (G (I b3))) D7) (E (a1 (I (G (I b3))) p9) (E (a1 (I (G (I b3))) s0) (E (a1 (I (G (I b3))) M5) (E (a1 (I (G (I b3))) B8) (E (a1 (I (G (I b3))) q0) (E (a1 (I (G (I b3))) n5) (E (a1 (I (G (I b3))) M6) (E (a1 (I (G (I b3))) w5) (E (a1 (I (G (I b3))) n6) (E Pr a3)))))))))))) iW
lemma Ps:N ix bo 7:=V (G (G (I b3))) Q7
lemma iX:a4 jq uc 683769856 ee 32 32 8 [] Gz bo=true:=by decide +kernel
lemma sT:N jq bo 8:=c1 (G (I k6)) (E Ps a3) iX
lemma sU:N jq bl 8:=V (H (G (I b3))) sT
lemma iY:a4 ec kt kp cm 32 32 9 [ce,cc,cb] Ha bl=true:=by decide +kernel
lemma sV:Y ec bl 9 [ce,cc,cb]:=a9 (H (I k6)) (E sU a3) iY
lemma iZ:a4 ec kt kp cm ep 0x8e29249248a4 9 [ce,cc,cd,cb] Hb ak=true:=by decide +kernel
lemma sW:Y ec ak 9 [ce,cc,cd,cb]:=a9 (F (G k6)) (E n5 (E n6 (E D7 (E q0 (E M6 (E p9 (E w5 (E (Z 4087 C0) a3)))))))) iZ
lemma sX:Y ec ak 9 [ce,cc,cb]:=b5 cd (H (G (H b6))) sV (b4 (F (H (I b3))) sW)
lemma sY:Y ec ak 9 [ce,cc]:=b5 cb (H (H (H b6))) sS (b4 (I (H (I b3))) sX)
lemma sZ:Y ec ak 9 [ce]:=b5 cc (I (H (I c5))) sR (b4 (G (H (I b3))) sY)
lemma tA:Y ec ak 9 []:=b5 ce (H (H (I b6))) sO (b4 (F (F (G b6))) sZ)
lemma Pt:N ec ak 9:=f5 tA
lemma X8:N cs aF 9:=V (H (H (I b3))) Pt
lemma tB:Y cs aF 9 []:=f7 [] X8
lemma X9:N cs au 9:=V (F (F (G b3))) X8
lemma tC:Y cs au 9 [ce]:=f7 [ce] X9
lemma jA:a4 ec kt kp cm 32 32 9 [] Hc an=true:=by decide +kernel
lemma tD:N ec an 9:=c1 (I (G k6)) (E Pm a3) jA
lemma Pu:N cs ay 9:=V (I (F (G b3))) tD
lemma tE:Y cs ay 9 [ce,cd]:=f7 [ce,cd] Pu
lemma tF:N lk aq 8:=V (G (F (G b3))) Ox
lemma jB:a4 cs ga gj cm 32 32 9 [] Hd aq=true:=by decide +kernel
lemma Pv:N cs aq 9:=c1 (G (G k6)) (E tF a3) jB
lemma tG:Y cs aq 9 [ce,cc,cd]:=f7 [ce,cc,cd] Pv
lemma tH:N rt ar 6:=V (H (F (G b3))) o9
lemma Y0:N uh ak 7:=V (F (I (G b3))) B6
lemma G8:N jl ak 7:=V (I (I (G b3))) Y0
lemma tI:N lk ar 7:=V (G (I (G b3))) G8
lemma Pw:N sf ar 4:=V (H (I (G b3))) Ph
lemma Px:N kr ar 4:=V (F (G (G b3))) Pw
lemma Py:N mo ar 4:=V (I (G (G b3))) y8
lemma Pz:N sv ar 4:=V (G (G (G b3))) B7
lemma Y1:N pm ar 4:=V (H (G (G b3))) o8
lemma Qa:N ks ar 4:=V (F (H (G b3))) B7
lemma tJ:N 357912576 ar 6:=V (I (H (G b3))) W9
lemma jC:a4 od 286541056 71372864 db ep 0x8618e38e38e3 8 [] He ar=true:=by decide +kernel
lemma Y2:N od ar 8:=c1 (H (G k6)) (E Px (E Py (E B7 (E Pz (E Y1 (E Qa (E Pf (E tJ a3)))))))) jC
lemma Qb:N xi ar 8:=V (G (H (G b3))) Y2
lemma jD:a4 cs ga gj cm fl 0x8218a2 9 [] Hf ar=true:=by decide +kernel
lemma tK:N cs ar 9:=c1 (F (H k6)) (E tH (E Wc (E tI (E Qb a3)))) jD
lemma tL:Y cs ar 9 [ce,cj,cc,cd]:=f7 [ce,cj,cc,cd] tK
lemma tM:Y cs bk 9 []:=f7 [] (a1 (H (H (G b3))) Pv)
lemma tN:Y cs bl 9 [cj]:=f7 [cj] (a1 (I (I (I c5))) X9)
lemma tO:Y cs aN 9 [cj,cd]:=f7 [cj,cd] (a1 (F (F (H b3))) X8)
lemma tP:Y cs bh 9 [ce,cj,cd]:=f7 [ce,cj,cd] (a1 (I (F (H b3))) Pu)
lemma C1:a6 mu 5:=b2 (V (G (F (H b3))) (a5 Wd))
lemma Y3:a6 mj 5:=b2 (V (H (F (H b3))) (a5 C1))
lemma Qc:a6 ii 5:=b2 (V (F (I (H b3))) (a5 Y3))
lemma x9:a6 ft 5:=b2 (V (I (I (H b3))) (a5 x8))
lemma C2:a6 jd 5:=b2 (V (G (I (H b3))) (a5 p8))
lemma jE:a4 ie 10740711424 38663659520 ee fl 0x861861 7 [] Hg X=true:=by decide +kernel
lemma C3:a6 ie 7:=i5 (I (H k6)) (E Qc (E q2 (E x9 (E C2 a3)))) jE
lemma M7:a6 ig 7:=b2 (V (H (I (H b3))) (a5 C3))
lemma Y4:a6 tf 7:=b2 (V (F (G (H b3))) (a5 M7))
lemma Y5:a6 te 7:=b2 (V (I (G (H b3))) (a5 Y4))
lemma Qd:N 6555200 ak 4:=V (G (G (H b3))) t4
lemma Y6:a6 nd 5:=b2 (V (H (G (H b3))) (a5 p8))
lemma Y7:N vi ak 4:=V (F (H (H b3))) B8
lemma jF:a4 gm zz 71303232 jo 0 0 5 [] Hh X=true:=by decide +kernel
lemma C4:a6 gm 5:=i5 (G (H k6)) a3 jF
lemma jG:a4 mx zz 22619881536 ee 32 32 6 [] Hi X=true:=by decide +kernel
lemma G9:a6 mx 6:=i5 (H (H k6)) (E C4 a3) jG
lemma M8:a6 tz 6:=b2 (V (I (H (H b3))) (a5 G9))
set_option maxHeartbeats 0 in
lemma jH:a4 cs ga gj cm ep 0x8a4923924921 9 [ce,cj,cc,cd] Hj ak=true:=by decide +kernel
lemma tQ:Y cs ak 9 [ce,cj,cc,cd]:=a9 (F (F k7)) (E (Z 4087 Y5) (E Qd (E G0 (E p9 (E (Z 4087 Y6) (E Y7 (E q8 (E (Z 4087 M8) a3)))))))) jH
lemma tR:Y cs ak 9 [ce,cj,cd]:=b5 cc (I (H (I c5))) tP (b4 (G (H (H b3))) tQ)
lemma tS:Y cs ak 9 [cj,cd]:=b5 ce (H (H (I b6))) tO (b4 (H (H (H b3))) tR)
lemma tT:Y cs ak 9 [cj]:=b5 cd (H (G (H b6))) tN (b4 (F (F (F b7))) tS)
lemma tU:Y cs ak 9 []:=b5 cj (I (H (H b6))) tM (b4 (I (F (F b7))) tT)
lemma Qe:N cs ak 9:=f5 tU
lemma Qf:N cs aw 9:=V (G (F (F b7))) Qe
lemma tV:Y cs aw 9 [cn,ce,cj,cc,cd]:=f7 [cn,ce,cj,cc,cd] Qf
lemma Qg:N fq al 4:=V (H (F (F b7))) G0
lemma Y8:N tg al 6:=V (F (I (F b7))) o7
lemma Y9:N ti al 8:=V (I (I (F b7))) Q3
lemma tW:N lk al 8:=V (G (I (F b7))) Y9
lemma jI:a4 cs ga gj cm dw 0x208a2924 9 [] Hk al=true:=by decide +kernel
lemma tX:N cs al 9:=c1 (I (F k7)) (E q1 (E Qg (E Y8 (E W8 (E tW a3))))) jI
lemma tY:Y cs al 9 [4032,cn,ce,cj,cc,cd]:=f7 [4032,cn,ce,cj,cc,cd] tX
lemma jJ:a4 o5 2147746816 18258329792 jo 0 0 5 [] Hl ak=true:=by decide +kernel
lemma tZ:N o5 ak 5:=c1 (G (F k7)) a3 jJ
set_option maxHeartbeats 0 in
lemma jK:a4 cs ga gj cm ep 0x9249239228e1 9 [4032,cn,ci,ce,cj,cc,cd] Hm ak=true:=by decide +kernel
lemma uA:Y cs ak 9 [4032,cn,ci,ce,cj,cc,cd]:=a9 (H (F k7)) (E (Z 4087 Y5) (E (Z 4087 Y6) (E (Z 4087 M8) (E p9 (E tZ (E Qd (E G0 (E Y7 a3)))))))) jK
lemma uB:a6 29444015808 7:=b2 (V (H (I (F b7))) (a5 Y4))
lemma M9:a6 kf 5:=b2 (V (F (G (F b7))) (a5 C1))
lemma y0:a6 gq 5:=b2 (V (I (G (F b7))) (a5 m5))
lemma uC:a6 rt 5:=b2 (V (G (G (F b7))) (a5 M3))
lemma N0:a6 iy 5:=b2 (V (H (G (F b7))) (a5 C4))
lemma jL:a4 gn uj 67108865 255 0 0 3 [] Hn X=true:=by decide +kernel
lemma uD:a6 gn 3:=i5 (F (I k7)) a3 jL
lemma jM:a4 vo uj 101187587 gc 32 32 4 [] Ho X=true:=by decide +kernel
lemma Qh:a6 vo 4:=i5 (I (I k7)) (E uD a3) jM
lemma Z0:a6 vn 4:=b2 (V (F (H (F b7))) (a5 Qh))
lemma N1:a6 tu 4:=b2 (V (I (H (F b7))) (a5 Z0))
lemma N2:a6 ue 4:=b2 (V (G (H (F b7))) (a5 N1))
lemma uE:a6 323749056 4:=b2 (V (H (H (F b7))) (a5 N2))
lemma Qi:a6 St 4:=b2 (V (F (F (I b7))) (a5 N2))
lemma C5:a6 vm 4:=b2 (V (I (F (I b7))) (a5 N1))
lemma H0:a6 ry 4:=b2 (V (G (F (I b7))) (a5 C5))
lemma Qj:a6 zu 4:=b2 (V (H (F (I b7))) (a5 H0))
abbrev gR:=f8 cs ga Hp X
abbrev gW:=m4 cs ga gj cm de
abbrev V2:=j2 cm de 0x8a49248e38e18e38e1 9 [4032,cl,cn,ci,ce,cj,cc,cd] cs gR
abbrev U7:=V2.flatMap (fun s=>j3 cs cm de 8 (true,s))
abbrev U1:=x3 cs ga gj cm de 8
set_option maxHeartbeats 0 in
lemma bM:(U7.take 53).all (U1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bN:(U7.drop 53).all (U1)=true:=by decide +kernel
lemma dD:U7.all (U1)=true:=z4 bM bN
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jN:V2.all (gW 9)=true:=z5 cs ga gj cm de 6 V2 (by decide +kernel) dD
lemma uF:Y cs X 9 [4032,cl,cn,ci,ce,cj,cc,cd]:=a9 (G (I k7)) (E (a5 uB) (E (a5 M9) (E (a5 C1) (E (a5 y0) (E (a5 Y5) (E (a5 uC) (E (a5 Y6) (E (a5 N0) (E (a5 uE) (E (a5 Qi) (E (a5 Qj) (E (a5 M8) a3)))))))))))) jN
lemma uG:Y cs X 9 [4032,cn,ci,ce,cj,cc,cd]:=b5 cl (F (I (I b7))) uA (b4 (I (I (I b7))) uF)
lemma uH:Y cs X 9 [4032,cn,ce,cj,cc,cd]:=b5 ci (G (I (I b7))) tY (b4 (H (I (I b7))) uG)
lemma uI:Y cs X 9 [cn,ce,cj,cc,cd]:=b5 4032 (F (G (I b7))) tV (b4 (I (G (I b7))) uH)
lemma uJ:Y cs X 9 [ce,cj,cc,cd]:=b5 cn (G (G (I b7))) tL (b4 (H (G (I b7))) uI)
lemma uK:Y cs X 9 [ce,cc,cd]:=b5 cj (F (H (I b7))) tG (b4 (I (H (I b7))) uJ)
lemma uL:Y cs X 9 [ce,cd]:=b5 cc (G (H (I b7))) tE (b4 (H (H (I b7))) uK)
lemma uM:Y cs X 9 [ce]:=b5 cd (F (F (G b7))) tC (b4 (I (F (G b7))) uL)
lemma uN:Y cs X 9 []:=b5 ce (G (F (G b7))) tB (b4 (F (F (G b6))) uM)
lemma H1:a6 cs 9:=b2 (f5 uN)
lemma y1:a6 jr 9:=b2 (V (H (F (G b7))) (a5 H1))
lemma Z1:a6 ec 9:=b2 (V (F (I (G b7))) (a5 y1))
lemma uO:N tw bd 8:=V (I (I (G b7))) Pp
lemma jO:a4 di jh gu ck 32 32 9 [] Hq bd=true:=by decide +kernel
lemma uQ:Y di bd 9 []:=a9 (H (I k7)) (E uO a3) jO
lemma uR:N pc al 4:=V (G (I (G b7))) B9
lemma uS:N jd al 6:=V (H (I (G b7))) Q9
lemma uT:N 15032442894 al 6:=V (F (G (G b7))) o7
lemma Qk:N gp al 6:=V (I (G (G b7))) o7
lemma H2:N nj ak 4:=V (G (G (G b7))) q6
lemma jP:a4 jj 1312052 12585025 db ia 0x228a0 7 [] Hr ak=true:=by decide +kernel
lemma Z2:N jj ak 7:=c1 (F (G k7)) (E o9 (E H2 (E t4 a3))) jP
lemma uU:N 49404182574 al 7:=V (H (G (G b7))) Z2
lemma jQ:a4 oq 10740711468 38663659522 ck dx 0x218a28a4921 9 [] Hs al=true:=by decide +kernel
lemma uV:N oq al 9:=c1 (I (G k7)) (E (Z 4063 C3) (E uR (E Oq (E uS (E uT (E Qk (E uU a3))))))) jQ
lemma Ql:N di aF 9:=V (F (H (G b7))) uV
lemma uW:Y di bt 9 [cb]:=f7 [cb] (a1 (I (H (G b7))) Ql)
lemma jR:a4 di jh gu ck 32 32 9 [ce,cb] Ht az=true:=by decide +kernel
lemma uX:Y di az 9 [ce,cb]:=a9 (G (G k7)) (E W0 a3) jR
lemma uY:N tw bn 8:=V (G (H (G b7))) M4
lemma jS:a4 di jh gu ck 32 32 9 [ce,cc,cb] Hu bn=true:=by decide +kernel
lemma uZ:Y di bn 9 [ce,cc,cb]:=a9 (H (G k7)) (E uY a3) jS
lemma vA:N nl ao 4:=V (H (H (G b7))) B7
set_option maxHeartbeats 0 in
lemma jT:a4 di jh gu ck dq 0x8e2924922 9 [ce,ch,cc,cb] Hv ao=true:=by decide +kernel
lemma vB:Y di ao 9 [ce,ch,cc,cb]:=a9 (F (H k7)) (E Q0 (E L2 (E vA (E D4 (E W9 (E (Z 4091 L6) a3)))))) jT
lemma vC:Y di ao 9 [ce,cc,cb]:=b5 ch (F (F (H b7))) uZ (b4 (I (F (H b7))) vB)
lemma vD:Y di ao 9 [ce,cb]:=b5 cc (G (F (H b7))) uX (b4 (H (F (H b7))) vC)
lemma vE:Y di ao 9 [cb]:=b5 ce (F (I (H b7))) uW (b4 (I (I (H b7))) vD)
lemma vF:Y di ao 9 []:=b5 cb (G (I (H b7))) uQ (b4 (F (F (F c2))) vE)
lemma Z3:N di ao 9:=f5 vF
lemma vG:N oq ax 9:=V (H (I (H b7))) Z3
lemma vH:N 698784320 ax 8:=V (F (G (H b7))) L8
lemma vI:N pp ax 8:=V (I (G (H b7))) Q3
lemma vJ:N rf ax 9:=V (G (G (H b7))) Z3
lemma jU:a4 cv ev et ck 32 33 9 [] Hw bk=true:=by decide +kernel
lemma vK:Y cv bk 9 []:=a9 (I (H k7)) (E Vx a3) jU
lemma vL:N 46182170667 bh 8:=V (H (G (H b7))) M1
lemma jV:a4 cv ev et ck 32 32 9 [cj] Hx bh=true:=by decide +kernel
lemma vM:Y cv bh 9 [cj]:=a9 (G (H k7)) (E vL a3) jV
lemma Qm:N wv bf 7:=V (F (H (H b7))) Ps
lemma jW:a4 cv ev et ck 32 33 9 [cj,cc] Hy bf=true:=by decide +kernel
lemma vN:Y cv bf 9 [cj,cc]:=a9 (H (H k7)) (E Qm a3) jW
lemma jX:a4 fq 10739777536 1074266112 255 0 0 4 [] Hz aq=true:=by decide +kernel
lemma Qn:N fq aq 4:=c1 (F (F k8)) a3 jX
lemma Qo:N sh ap 4:=V (I (H (H b7))) Qn
lemma Qp:N gk ax 4:=V (G (H (H b7))) Qo
lemma jY:a4 wr 8589934632 35030827008 511 0 0 3 [] Ia bj=true:=by decide +kernel
lemma vO:N wr bj 3:=c1 (I (F k8)) a3 jY
lemma vQ:N 35987128353 an 4:=V (H (H (H b7))) q8
lemma Qq:N je an 4:=V (F (F (F c4))) e8
lemma vR:N 698613801 an 6:=V (I (F (F c4))) Pk
lemma jZ:a4 s9 8609071144 36112957441 ee dq 0x8638e3923 8 [] Ib bj=true:=by decide +kernel
lemma Qr:N s9 bj 8:=c1 (G (F k8)) (E (a1 (F (F (I c5))) Qp) (E vO (E (a1 (H (H (F c5))) vQ) (E (a1 (H (H (F c5))) Qq) (E (a1 (H (H (F c5))) Wi) (E (a1 (H (H (F c5))) vR) a3)))))) jZ
lemma Qs:N jw aN 8:=V (G (F (F c4))) Qr
lemma kA:a4 cv ev et ck 32 32 9 [cj,cc,cb] Ic aN=true:=by decide +kernel
lemma vS:Y cv aN 9 [cj,cc,cb]:=a9 (H (F k8)) (E Qs a3) kA
lemma C6:a6 ij 5:=b2 (V (H (F (F c4))) (a5 x8))
lemma C7:N mq ak 4:=V (F (I (F c4))) q8
set_option maxHeartbeats 0 in
lemma kB:a4 cv ev et ck dx 0x239249248e2 9 [ce,cj,cc,cb] Id ak=true:=by decide +kernel
lemma vT:Y cv ak 9 [ce,cj,cc,cb]:=a9 (F (I k8)) (E n6 (E (Z 4087 C6) (E q0 (E t7 (E C7 (E G0 (E (Z 4087 x9) a3))))))) kB
lemma vU:Y cv ak 9 [cj,cc,cb]:=b5 ce (H (H (I b6))) vS (b4 (I (I (F c4))) vT)
lemma vV:Y cv ak 9 [cj,cc]:=b5 cb (H (H (H b6))) vN (b4 (G (I (F c4))) vU)
lemma vW:Y cv ak 9 [cj]:=b5 cc (I (H (I c5))) vM (b4 (H (I (F c4))) vV)
lemma vX:Y cv ak 9 []:=b5 cj (I (H (H b6))) vK (b4 (I (F (F b7))) vW)
lemma N3:N cv ak 9:=f5 vX
lemma Qt:N gf ax 9:=V (F (G (F c4))) N3
lemma Qu:N kc ap 9:=V (I (G (F c4))) Qt
lemma Qv:N dr au 9:=V (G (G (F c4))) Qu
lemma kC:a4 eb nh nc cf 2080 2144 10 [] Ie au=true:=by decide +kernel
lemma Qw:N eb au 10:=c1 (I (I k8)) (E Qv (E Pd a3)) kC
lemma vY:Y eb bo 10 []:=f7 [] (a1 (H (G (F c4))) Qw)
lemma vZ:N 30534647808 az 7:=V (F (H (F c4))) Ot
lemma kD:a4 ex yq rp db 32 32 8 [] If az=true:=by decide +kernel
lemma wB:N ex az 8:=c1 (G (I k8)) (E vZ a3) kD
lemma kE:a4 eb nh nc cf 32 33 10 [cd] Ig az=true:=by decide +kernel
lemma wC:Y eb az 10 [cd]:=a9 (H (I k8)) (E wB a3) kE
lemma Z4:N dr ap 9:=V (I (H (F c4))) N3
lemma kF:a4 eb nh nc cf 32 32 10 [cc,cd] Ih bn=true:=by decide +kernel
lemma wD:Y eb bn 10 [cc,cd]:=a9 (F (G k8)) (E (a1 (G (H (F c4))) Z4) a3) kF
lemma kG:a4 sw 8861665024 56585455616 cf 2080 2145 10 [] Ii ax=true:=by decide +kernel
lemma Qx:N sw ax 10:=c1 (I (G k8)) (E X1 (E X0 a3)) kG
lemma Qy:N eb aq 10:=V (H (H (F c4))) Qx
lemma wE:Y eb bz 10 [ch,cc,cd]:=f7 [ch,cc,cd] (a1 (F (F (I c4))) Qy)
lemma H3:a6 kn 3:=b2 (V (I (F (I c4))) (a5 D8))
lemma H4:a6 si 3:=b2 (V (G (F (I c4))) (a5 D8))
lemma H5:a6 ov 4:=b2 (V (H (F (I c4))) (a5 Qh))
lemma kH:a4 oo 1196032 55847223296 jo 0 0 3 [] Ij X=true:=by decide +kernel
lemma N4:a6 oo 3:=i5 (G (G k8)) a3 kH
lemma wF:a6 27924209664 3:=b2 (V (F (I (I c4))) (a5 N4))
lemma kI:a4 fh yd 21479661568 db ia 0x22860 6 [] Ik X=true:=by decide +kernel
lemma t5:a6 fh 6:=i5 (H (G k8)) (E q2 (E H5 (E wF a3))) kI
lemma H6:a6 pa 6:=b2 (V (I (I (I c4))) (a5 t5))
lemma kJ:a4 lq 2490408 8957955 db 32 32 7 [] Il ak=true:=by decide +kernel
lemma Qz:N lq ak 7:=c1 (F (H k8)) (E n6 a3) kJ
lemma Z5:N fh al 7:=V (G (I (I c4))) Qz
lemma kK:a4 ef km kk dd dj 0x208649248a28a2 8 [] Im al=true:=by decide +kernel
lemma wG:Y ef al 8 []:=a9 (I (H k8)) (E (Z 4063 m5) (E (Z 4063 q2) (E (Z 4063 y0) (E (Z 4063 q5) (E (Z 4063 H3) (E (Z 4063 H4) (E (Z 4063 w6) (E (Z 4063 H6) (E Z5 a3))))))))) kK
lemma Z6:N ex ar 8:=V (H (I (I c4))) J3
lemma kL:a4 ef km kk dd dj 0x1f8649248a28a2 8 [ci] In ar=true:=by decide +kernel
lemma wH:Y ef ar 8 [ci]:=a9 (G (H k8)) (E (Z 4079 m5) (E (Z 4079 q2) (E (Z 4079 y0) (E (Z 4079 q5) (E (Z 4079 H3) (E (Z 4079 H4) (E (Z 4079 w6) (E (Z 4079 H6) (E Z6 a3))))))))) kL
lemma Ra:N yr ao 4:=V (F (G (I c4))) R4
lemma Rb:N ng ao 4:=V (I (G (I c4))) R4
lemma kM:a4 ef km kk dd er aa8 8 [cn,ci] Io ao=true:=by decide +kernel
lemma wI:Y ef ao 8 [cn,ci]:=a9 (H (H k8)) (E (Z 4091 m5) (E (Z 4091 q2) (E (Z 4091 y0) (E (Z 4091 q5) (E (Z 4091 H3) (E (Z 4091 H4) (E (Z 4091 w6) (E (Z 4091 H6) (E x7 (E (Z 4091 t5) (E Ra (E Rb (E R4 a3))))))))))))) kM
lemma kN:a4 ef km kk dd cz 0x8238649248a28a2 8 [cu,cn,ci] Ip ak=true:=by decide +kernel
lemma wJ:Y ef ak 8 [cu,cn,ci]:=a9 (F (F k9)) (E (Z 4087 m5) (E (Z 4087 q2) (E (Z 4087 y0) (E (Z 4087 q5) (E (Z 4087 H3) (E (Z 4087 H4) (E (Z 4087 w6) (E (Z 4087 H6) (E y9 (E B6 a3)))))))))) kN
lemma kO:a4 ef km kk dd ep 0x8649248a28a2 8 [cu,cl,cn,ci] Iq X=true:=by decide +kernel
lemma wK:Y ef X 8 [cu,cl,cn,ci]:=a9 (I (F k9)) (E (a5 m5) (E (a5 q2) (E (a5 y0) (E (a5 q5) (E (a5 H3) (E (a5 H4) (E (a5 w6) (E (a5 H6) a3)))))))) kO
lemma wL:Y ef X 8 [cu,cn,ci]:=b5 cl (F (I (I b7))) wJ (b4 (G (G (I c4))) wK)
lemma wM:Y ef X 8 [cn,ci]:=b5 cu (H (G (I c4))) wI (b4 (F (H (I c4))) wL)
lemma wN:Y ef X 8 [ci]:=b5 cn (G (G (I b7))) wH (b4 (I (H (I c4))) wM)
lemma wO:Y ef X 8 []:=b5 ci (G (I (I b7))) wG (b4 (G (H (I c4))) wN)
lemma Z7:a6 ef 8:=b2 (f5 wO)
lemma wP:N pm ao 4:=V (H (H (I c4))) Y1
lemma w1:a6 fd 5:=b2 (V (F (F (G c4))) (a5 p8))
lemma Rc:a6 xy 6:=b2 (V (I (F (G c4))) (a5 t5))
lemma wQ:a6 28353603200 6:=b2 (V (G (F (G c4))) (a5 Rc))
lemma N5:a6 pw 5:=b2 (V (H (F (G c4))) (a5 x8))
lemma Rd:a6 wd 3:=b2 (V (F (I (G c4))) (a5 N4))
lemma Z8:a6 vc 4:=b2 (V (I (I (G c4))) (a5 H0))
lemma w3:a6 kh 4:=b2 (V (G (I (G c4))) (a5 Z8))
lemma Z9:a6 tk 3:=b2 (V (H (I (G c4))) (a5 N4))
lemma H7:a6 o0 3:=b2 (V (F (G (G c4))) (a5 Z9))
lemma kP:a4 fy 1328384 22552842304 db ia 0x228a1 6 [] Ir al=true:=by decide +kernel
lemma C8:N fy al 6:=c1 (G (F k9)) (E (Z 4063 w3) (E (Z 4063 Z9) (E (Z 4063 H7) a3))) kP
lemma Re:N wc al 6:=V (I (G (G c4))) C8
lemma N6:a6 rc 4:=b2 (V (G (G (G c4))) (a5 w3))
lemma C9:a6 ml 6:=b2 (V (H (G (G c4))) (a5 t5))
lemma D0:a6 lq 6:=b2 (V (F (H (G c4))) (a5 C9))
lemma Rf:a6 zr 6:=b2 (V (I (H (G c4))) (a5 D0))
lemma wR:a6 64440483840 6:=b2 (V (G (H (G c4))) (a5 Rf))
lemma kQ:a4 sx 8593229568 55847258112 cm ep 0x8a18e3862922 8 [] Is al=true:=by decide +kernel
lemma Rg:N sx al 8:=c1 (H (F k9)) (E (Z 4063 N5) (E (Z 4063 Rd) (E (Z 4063 Qc) (E Re (E (Z 4063 N6) (E o8 (E (Z 4063 wR) (E (Z 4063 Y3) a3)))))))) kQ
lemma N7:N fu ao 8:=V (H (H (G c4))) Rg
lemma y2:a6 lg 3:=b2 (V (F (F (H c4))) (a5 Ce))
lemma H8:a6 jn 3:=b2 (V (I (F (H c4))) (a5 y2))
lemma y3:a6 gp 5:=b2 (V (G (F (H c4))) (a5 q2))
lemma y4:a6 ew 5:=b2 (V (H (F (H c4))) (a5 y3))
lemma H9:a6 ow 4:=b2 (V (F (I (H c4))) (a5 H0))
lemma w4:a6 kl 4:=b2 (V (I (I (H c4))) (a5 H9))
lemma kR:a4 cv ev et ck cz 0x8238618a28a4922 8 [] It ak=true:=by decide +kernel
lemma wS:Y cv ak 8 []:=a9 (F (I k9)) (E (Z 4087 x9) (E (Z 4087 H8) (E (Z 4087 y2) (E (Z 4087 y3) (E (Z 4087 C6) (E (Z 4087 y4) (E (Z 4087 C9) (E (Z 4087 D0) (E (Z 4087 w4) (E Qz a3)))))))))) kR
lemma kS:a4 cv ev et ck da 0x218e38618a28a4922 8 [cl] Iu al=true:=by decide +kernel
lemma wT:Y cv al 8 [cl]:=a9 (I (I k9)) (E (Z 4063 x9) (E (Z 4063 H8) (E (Z 4063 y2) (E (Z 4063 y3) (E (Z 4063 C6) (E (Z 4063 y4) (E (Z 4063 C9) (E (Z 4063 D0) (E (Z 4063 w4) (E Qg (E Qk a3))))))))))) kS
lemma kT:a4 cv ev et ck cz 0x8638618a28a4922 8 [cl,ci] Iv ao=true:=by decide +kernel
lemma wU:Y cv ao 8 [cl,ci]:=a9 (G (I k9)) (E (Z 4091 x9) (E (Z 4091 H8) (E (Z 4091 y2) (E (Z 4091 y3) (E (Z 4091 C6) (E (Z 4091 y4) (E (Z 4091 C9) (E (Z 4091 D0) (E (Z 4091 w4) (E Q9 a3)))))))))) kT
lemma N8:N rg an 4:=V (G (I (H c4))) G7
lemma wV:N rk an 4:=V (H (I (H c4))) e8
lemma wW:N gk an 4:=V (F (G (H c4))) q6
lemma kU:a4 cv ev et ck er aa7 8 [cu,cl,ci] Iw an=true:=by decide +kernel
lemma wX:Y cv an 8 [cu,cl,ci]:=a9 (H (I k9)) (E (Z 4094 x9) (E (Z 4094 H8) (E (Z 4094 y2) (E (Z 4094 y3) (E (Z 4094 C6) (E (Z 4094 y4) (E (Z 4094 C9) (E (Z 4094 D0) (E (Z 4094 w4) (E N8 (E Qq (E wV (E wW a3))))))))))))) kU
lemma kV:a4 cv ev et ck dj 0x238618a28a4922 8 [63,cu,cl,ci] Ix X=true:=by decide +kernel
lemma wY:Y cv X 8 [63,cu,cl,ci]:=a9 (F (G k9)) (E (a5 x9) (E (a5 H8) (E (a5 y2) (E (a5 y3) (E (a5 C6) (E (a5 y4) (E (a5 C9) (E (a5 D0) (E (a5 w4) a3))))))))) kV
lemma wZ:Y cv X 8 [cu,cl,ci]:=b5 63 (I (G (H c4))) wX (b4 (G (G (H c4))) wY)
lemma xA:Y cv X 8 [cl,ci]:=b5 cu (H (G (I c4))) wU (b4 (H (G (H c4))) wZ)
lemma xB:Y cv X 8 [cl]:=b5 ci (G (I (I b7))) wT (b4 (F (H (H c4))) xA)
lemma xC:Y cv X 8 []:=b5 cl (F (I (I b7))) wS (b4 (I (H (H c4))) xB)
lemma N9:a6 cv 8:=b2 (f5 xC)
lemma I0:a6 dr 8:=b2 (V (G (H (H c4))) (a5 N9))
set_option maxHeartbeats 0 in
lemma kW:a4 eb nh nc cf cz 0x8618e4965965921 10 [cj,ch,cc,cd] Iy ao=true:=by decide +kernel
lemma xD:Y eb ao 10 [cj,ch,cc,cd]:=a9 (I (G k9)) (E (Z 4091 Z7) (E (Z 4091 q5) (E B9 (E Ra (E Rb (E wP (E (Z 4091 w1) (E (Z 4091 wQ) (E N7 (E (Z 4091 I0) a3)))))))))) kW
lemma xE:Y eb ao 10 [ch,cc,cd]:=b5 cj (H (H (H c4))) wE (b4 (F (F (F c6))) xD)
lemma xF:Y eb ao 10 [cc,cd]:=b5 ch (F (F (H b7))) wD (b4 (I (F (F c6))) xE)
lemma xG:Y eb ao 10 [cd]:=b5 cc (G (F (H b7))) wC (b4 (G (F (F c6))) xF)
lemma xH:Y eb ao 10 []:=b5 cd (H (F (F c6))) vY (b4 (F (I (F c6))) xG)
lemma Rh:N eb ao 10:=f5 xH
lemma xI:N 51266715695 ax 10:=V (I (I (F c6))) Rh
lemma Aa:a6 fz 5:=b2 (V (G (I (F c6))) (a5 L3))
lemma xJ:N nj ax 4:=V (H (I (F c6))) Qp
lemma xK:N 199728 ax 4:=V (F (G (F c6))) B5
lemma kX:a4 216372 148788 67584 16383 32 32 5 [] Iz ax=true:=by decide +kernel
lemma xL:N 216372 ax 5:=c1 (G (G k9)) (E xK a3) kX
lemma kY:a4 me uc zq dd ia 0x23863 8 [] Ja ak=true:=by decide +kernel
lemma Ri:N me ak 8:=c1 (H (G k9)) (E M5 (E Cb (E n5 a3))) kY
lemma Ab:N fg aF 8:=V (I (G (F c6))) Ri
lemma xM:N fg ax 8:=V (G (G (F c6))) Ab
lemma kZ:a4 df kw fm cf fl 0x823923 9 [] Jb ax=true:=by decide +kernel
lemma xN:Y df ax 9 []:=a9 (F (H k9)) (E (Z 2047 Aa) (E xJ (E xL (E xM a3)))) kZ
lemma lA:a4 xx 10740826880 5369233600 db 32 32 7 [] Jc aq=true:=by decide +kernel
lemma xO:N xx aq 7:=c1 (I (H k9)) (E Ov a3) lA
lemma xP:N jj aF 7:=V (H (G (F c6))) xO
lemma lB:a4 df kw fm cf 2080 2144 9 [cb] Jd aF=true:=by decide +kernel
lemma xQ:Y df aF 9 [cb]:=a9 (G (H k9)) (E Ab (E xP a3)) lB
lemma xR:a6 443023386 4:=b2 (V (F (H (F c6))) (a5 C5))
lemma lC:a4 fw sr xm db 2080 2144 6 [] Je ak=true:=by decide +kernel
lemma Ac:N fw ak 6:=c1 (H (H k9)) (E G3 (E (Z 4087 H5) a3)) lC
lemma Rj:N zi an 6:=V (I (H (F c6))) Ac
lemma Rk:N 15441978 an 6:=V (G (H (F c6))) Rj
lemma xS:N jq an 7:=V (H (H (F c6))) W6
lemma lD:a4 me uc zq dd dw 0x208618e3 8 [] Jf an=true:=by decide +kernel
lemma Rl:N me an 8:=c1 (F (F l3)) (E (Z 4094 xR) (E (Z 4094 N1) (E Rj (E Rk (E xS a3))))) lD
lemma Rm:N fg ap 8:=V (F (F (I c6))) Rl
lemma lE:a4 xz 10740564736 4295491712 jo 32 32 4 [] Jg X=true:=by decide +kernel
lemma xT:a6 xz 4:=i5 (I (F l3)) (E Ow a3) lE
lemma xU:a6 221512512 4:=b2 (V (I (F (I c6))) (a5 xT))
lemma lF:a4 ip 8610120448 5570035776 db 2080 2209 7 [] Jh ak=true:=by decide +kernel
lemma O0:N ip ak 7:=c1 (G (F l3)) (E W5 (E (Z 4087 xU) a3)) lF
lemma Ad:N vj ak 7:=V (G (F (I c6))) O0
lemma Ae:N vk ak 7:=V (H (F (I c6))) Ad
lemma Af:N ve an 7:=V (F (I (I c6))) Ae
lemma Ag:N vd aw 7:=V (I (I (I c6))) Af
lemma Rn:N jj ap 7:=V (G (I (I c6))) Ag
lemma lG:a4 df kw fm cf 2080 2144 9 [ce,cb] Ji ap=true:=by decide +kernel
lemma xV:Y df ap 9 [ce,cb]:=a9 (H (F l3)) (E Rm (E Rn a3)) lG
lemma Ah:N mv an 7:=V (H (I (I c6))) Y0
lemma I1:N ic an 7:=V (F (G (I c6))) Ah
lemma lH:a4 wg 2147615792 51552790658 0x3ffffffffffff 32 32 8 [] Jj an=true:=by decide +kernel
lemma xW:N wg an 8:=c1 (F (I l3)) (E I1 a3) lH
lemma xX:N 52626398321 an 8:=V (I (G (I c6))) xW
lemma lI:a4 df kw fm cf 32 32 9 [ce,ch,cb] Jk an=true:=by decide +kernel
lemma xY:Y df an 9 [ce,ch,cb]:=a9 (I (I l3)) (E xX a3) lI
lemma xZ:N fg au 8:=V (G (G (I c6))) Ab
lemma lJ:a4 df kw fm cf 32 32 9 [63,ce,ch,cb] Jl au=true:=by decide +kernel
lemma yA:Y df au 9 [63,ce,ch,cb]:=a9 (G (I l3)) (E xZ a3) lJ
lemma y5:a6 nm 4:=b2 (V (H (G (I c6))) (a5 w3))
lemma Ro:N xh ao 6:=V (F (H (I c6))) C8
lemma Rp:N ya ao 6:=V (I (H (I c6))) C8
lemma lK:a4 aa4 2359808 569536 jo 0 0 3 [] Jm X=true:=by decide +kernel
lemma Rq:a6 aa4 3:=i5 (H (I l3)) a3 lK
lemma lL:a4 ez yf xv dd dq 0x8e08228a2 7 [] Jn ao=true:=by decide +kernel
lemma yB:Y ez ao 7 []:=a9 (F (G l3)) (E (Z 4091 H9) (E (Z 4091 w4) (E (Z 4091 y5) (E Ro (E Rp (E (Z 4091 Rq) a3)))))) lL
lemma lM:a4 ez yf xv dd ia yp 7 [cu] Jo X=true:=by decide +kernel
lemma yC:Y ez X 7 [cu]:=a9 (I (G l3)) (E (a5 w4) (E (a5 y5) (E (a5 H9) a3))) lM
lemma yD:Y ez X 7 []:=b5 cu (H (G (I c4))) yB (b4 (G (H (I c6))) yC)
lemma I2:a6 ez 7:=b2 (f5 yD)
lemma Rr:a6 fg 7:=b2 (V (H (H (I c6))) (a5 I2))
lemma lN:a4 df kw fm cf 32 33 9 [63,ce,ch,cd,cb] Jp ao=true:=by decide +kernel
lemma yE:Y df ao 9 [63,ce,ch,cd,cb]:=a9 (G (G l3)) (E (Z 4091 Rr) a3) lN
lemma Rs:a6 203889 4:=b2 (V (F (F (G c6))) (a5 C5))
lemma Rt:N xl al 6:=V (I (F (G c6))) C8
lemma yF:N 39738149221 al 6:=V (G (F (G c6))) Rt
lemma gK:a6 39728449893 3:=b2 (V (H (F (G c6))) (a5 H7))
lemma lO:a4 df kw fm cf cz 0x9659628a2923925 9 [63,cu,ce,ch,cd,cb] Jq al=true:=by decide +kernel
lemma yG:Y df al 9 [63,cu,ce,ch,cd,cb]:=a9 (H (G l3)) (E (Z 4063 Rd) (E (Z 4063 N6) (E (Z 4063 Aa) (E (Z 4063 Rs) (E yF (E Re (E Rt (E (Z 4063 N4) (E (Z 4063 H7) (E (Z 4063 gK) a3)))))))))) lO
lemma lP:a4 fv ye rq db 32 32 6 [] Jr X=true:=by decide +kernel
lemma Ai:a6 fv 6:=i5 (F (H l3)) (E p8 a3) lP
lemma yH:a6 sj 6:=b2 (V (F (I (G c6))) (a5 Ai))
lemma Ru:a6 zk 6:=b2 (V (I (I (G c6))) (a5 yH))
lemma Rv:a6 vr 6:=b2 (V (G (I (G c6))) (a5 Ru))
lemma Aj:a6 jj 6:=b2 (V (H (I (G c6))) (a5 Rv))
lemma lQ:a4 df kw fm cf fl 0x8628e4 9 [63,cu,ci,ce,ch,cd,cb] Js X=true:=by decide +kernel
lemma yI:Y df X 9 [63,cu,ci,ce,ch,cd,cb]:=a9 (I (H l3)) (E (a5 Rs) (E (a5 G1) (E (a5 Aj) (E (a5 Rr) a3)))) lQ
lemma yJ:Y df X 9 [63,cu,ce,ch,cd,cb]:=b5 ci (G (I (I b7))) yG (b4 (F (G (G c6))) yI)
lemma yK:Y df X 9 [63,ce,ch,cd,cb]:=b5 cu (H (G (I c4))) yE (b4 (I (G (G c6))) yJ)
lemma yL:Y df X 9 [63,ce,ch,cb]:=b5 cd (F (F (G b7))) yA (b4 (G (G (G c6))) yK)
lemma yM:Y df X 9 [ce,ch,cb]:=b5 63 (I (G (H c4))) xY (b4 (H (G (G c6))) yL)
lemma yN:Y df X 9 [ce,cb]:=b5 ch (F (H (G c6))) xV (b4 (I (H (G c6))) yM)
lemma yO:Y df X 9 [cb]:=b5 ce (G (F (G b7))) xQ (b4 (I (I (H b7))) yN)
lemma yP:Y df X 9 []:=b5 cb (G (H (G c6))) xN (b4 (F (F (F c2))) yO)
lemma O1:a6 df 9:=b2 (f5 yP)
lemma Ak:a6 td 9:=b2 (V (H (H (G c6))) (a5 H1))
abbrev Fp:=f8 a7 dp Jt ax
abbrev gX:=m4 a7 dp eh cg de
abbrev qI:List d7:=[⟨0,Nat.sub 0x924923925965924925 (d3 Fp),Fp⟩]
lemma lR:qI.all (gX 14)=true:=by decide +kernel
lemma yQ:Y a7 ax 14 ax:=t8 (G (H l3)) (E X1 (E (Z 2047 Z1) (E (Z 2047 y1) (E vG (E X0 (E vH (E vI (E vJ (E xI (E (Z 2047 O1) (E (Z 2047 H1) (E (Z 2047 Ak) a3)))))))))))) lR
lemma yR:Y a7 ca 14 ca:=e5 e3 e6 (F (F (H c6))) (a1 (I (F (H c6))) Q8)
lemma yS:N fr ar 4:=V (G (F (H c6))) p9
lemma yT:N 151032384 ar 4:=V (H (F (H c6))) q8
lemma yU:N 9817030656 ar 4:=V (F (I (H c6))) B9
lemma yV:N gx ar 4:=V (I (I (H c6))) s0
lemma yW:N rm ar 4:=V (G (I (H c6))) X2
lemma yX:N 218157888 ar 6:=V (H (I (H c6))) o9
lemma yY:N lm ar 6:=V (F (G (H c6))) o9
lemma yZ:N iu ar 6:=V (I (G (H c6))) Q0
lemma zA:N ey ar 6:=V (G (G (H c6))) D5
lemma Al:N jp ao 8:=V (H (G (H c6))) J3
lemma zB:N 14176801600 ar 8:=V (F (H (H c6))) Al
lemma Rw:N xk al 4:=V (I (H (H c6))) G2
lemma Rx:N ng al 4:=V (G (H (H c6))) D6
lemma lS:a4 dr yb xn ck cz 0x8209249249628a4 9 [] Ju be=true:=by decide +kernel
lemma zC:Y dr be 9 []:=a9 (H (H l3)) (E (a1 (G (F (F b3))) q1) (E (a1 (G (F (F b3))) Y8) (E (a1 (G (F (F b3))) o7) (E (Z 3551 w6) (E (a1 (G (F (F b3))) v9) (E (a1 (G (F (F b3))) o8) (E (a1 (G (F (F b3))) Rw) (E (a1 (G (F (F b3))) Rx) (E (a1 (G (F (F b3))) Y9) (E M4 a3)))))))))) lS
lemma lT:a4 dr yb xn ck dj 0x209249249628a4 9 [cc] Jv al=true:=by decide +kernel
lemma zD:Y dr al 9 [cc]:=a9 (F (F l4)) (E q1 (E Y8 (E o7 (E (Z 4063 w6) (E v9 (E o8 (E Rw (E Rx (E Y9 a3))))))))) lT
lemma zE:Y dr al 9 []:=b5 cc (H (H (H c6))) zC (b4 (F (F (F c0))) zD)
lemma Ry:N dr al 9:=f5 zE
lemma zF:N 31625172800 ar 9:=V (I (F (F c0))) Ry
lemma zG:N ed ar 9:=V (G (F (F c0))) Ry
set_option maxHeartbeats 0 in
lemma lU:a4 gg 8878573312 22754201664 kx ug uf 11 [] Jw ar=true:=by decide +kernel
lemma I3:N gg ar 11:=c1 (I (F l4)) (E Y1 (E Y2 (E Z6 (E Pz (E B7 (E Py (E Px (E Qb (E Qa (E Pw (E yS (E yT (E yU (E yV (E yW (E yX (E yY (E yZ (E zA (E zB (E zF (E zG a3)))))))))))))))))))))) lU
lemma zH:Y a7 (B 3055) 14 (B 3055):=e5 e3 e6 (H (F (F c0))) (a1 (F (I (F c0))) I3)
lemma zI:N kb bl 10:=V (I (I (F c0))) W2
lemma zJ:Y a7 bl 14 bl:=e5 e3 e6 (G (I (F c0))) zI
lemma zK:Y a7 bo 14 bo:=e5 e3 e6 (H (I (F c0))) Pa
lemma zL:N 153354249 an 4:=V (F (G (F c0))) W7
lemma zM:N su an 4:=V (I (G (F c0))) q6
lemma lV:a4 zw 287571992 138412033 jo ia yp 7 [] Jx bv=true:=by decide +kernel
lemma zN:N zw bv 7:=c1 (G (F l4)) (E (a1 (G (G (F c0))) G5) (E (a1 (G (G (F c0))) zL) (E (a1 (G (G (F c0))) zM) a3))) lV
lemma Am:N iy bg 7:=V (H (G (F c0))) zN
lemma Rz:N gm bi 7:=V (F (H (F c0))) Am
lemma Sa:N kf bi 6:=V (I (H (F c0))) X5
lemma An:N ks ak 4:=V (G (H (F c0))) X2
lemma Ao:N iv au 4:=V (H (H (F c0))) An
lemma Sb:N fp aw 4:=V (F (F (I c0))) y7
lemma zO:N iy bi 7:=V (I (F (I c0))) Rz
lemma lW:a4 tc 8593080320 xp 511 0 0 3 [] Jy be=true:=by decide +kernel
lemma Sc:N tc be 3:=c1 (H (F l4)) a3 lW
lemma zP:N im al 4:=V (G (F (I c0))) y9
lemma lX:a4 fv ye rq db fl 0x8e48e3 8 [] Jz be=true:=by decide +kernel
lemma Sd:N fv be 8:=c1 (F (I l4)) (E (a1 (G (F (F b3))) q1) (E (a1 (G (F (F b3))) v9) (E Sc (E (a1 (G (F (F b3))) zP) a3)))) lX
lemma zQ:N ou bi 8:=V (H (F (I c0))) Sd
lemma zR:N pl au 4:=V (F (I (I c0))) p9
lemma lY:a4 dn ny my ck ep 0x9618a59658e2 10 [] Ka bi=true:=by decide +kernel
lemma Ap:N dn bi 10:=c1 (I (I l4)) (E Rz (E Sa (E (a1 (I (I (I c0))) Ao) (E (a1 (H (F (I b3))) Sb) (E (a1 (H (F (I b3))) X4) (E zO (E zQ (E (a1 (I (I (I c0))) zR) a3)))))))) lY
lemma zS:Y a7 bi 14 bi:=e5 e3 e6 (G (I (I c0))) Ap
lemma zT:N gh (B 3070) 10:=V (H (I (I c0))) Ap
lemma zU:Y a7 (B 3070) 14 (B 3070):=e5 e3 e6 (F (G (I c0))) zT
lemma zV:N 1022607360 au 8:=V (I (G (I c0))) Al
lemma I4:N sg ap 8:=V (G (G (I c0))) G6
lemma lZ:a4 fe pn pk ck 32 32 9 [] Kb bc=true:=by decide +kernel
lemma zW:Y fe bc 9 []:=a9 (G (I l4)) (E (a1 (H (G (I c0))) I4) a3) lZ
lemma zX:N rz bf 8:=V (F (H (I c0))) W0
lemma mA:a4 fe pn pk ck 32 32 9 [ch] Kc bf=true:=by decide +kernel
lemma zY:Y fe bf 9 [ch]:=a9 (H (I l4)) (E zX a3) mA
lemma Aq:a6 ph 5:=b2 (V (I (H (I c0))) (a5 y4))
lemma I5:a6 lu 5:=b2 (V (G (H (I c0))) (a5 Aq))
lemma Ar:N ko ak 4:=V (H (H (I c0))) q6
lemma As:N oe ak 4:=V (F (F (G c0))) An
lemma Se:a6 rz 7:=b2 (V (I (F (G c0))) (a5 C3))
lemma Bg:N js aF 8:=V (G (F (G c0))) Y2
lemma dB:a4 fe pn pk ck da 0x20923864924923922 9 [ch,cb] Fg aN=true:=by decide +kernel
lemma gP:Y fe aN 9 [ch,cb]:=a9 (F (G l4)) (E (a1 (G (H (I b6))) w5) (E (a1 (G (H (I b6))) H2) (E (Z 4023 I5) (E (a1 (G (H (I b6))) Ar) (E (a1 (G (H (I b6))) As) (E (a1 (G (H (I b6))) M2) (E (a1 (G (H (I b6))) J2) (E (Z 4023 Se) (E (Z 4023 C0) (E (a1 (G (H (I b6))) t7) (E (a1 (F (F (H b3))) Bg) a3))))))))))) dB
lemma dC:a4 fe pn pk ck cz 0x923864924923922 9 [ce,ch,cb] Fh ak=true:=by decide +kernel
lemma gQ:Y fe ak 9 [ce,ch,cb]:=a9 (I (G l4)) (E w5 (E H2 (E (Z 4087 I5) (E Ar (E As (E M2 (E J2 (E (Z 4087 Se) (E (Z 4087 C0) (E t7 a3)))))))))) dC
lemma zZ:Y fe ak 9 [ch,cb]:=b5 ce (H (H (I b6))) gP (b4 (H (F (G c0))) gQ)
lemma qa:Y fe ak 9 [ch]:=b5 cb (H (H (H b6))) zY (b4 (F (I (G c0))) zZ)
lemma qb:Y fe ak 9 []:=b5 ch (I (F (G c5))) zW (b4 (G (F (G c5))) qa)
lemma Sf:N fe ak 9:=f5 qb
lemma Sg:N fe au 9:=V (I (I (G c0))) Sf
lemma Sh:N jr au 9:=V (G (I (G c0))) Pt
lemma mB:a4 cx em ej cp 2080 2209 11 [] Kd ax=true:=by decide +kernel
lemma qc:Y cx ax 11 []:=a9 (G (G l4)) (E Qt (E X1 a3)) mB
lemma Si:N kc au 9:=V (H (I (G c0))) N3
lemma mC:a4 cx em ej cp 2080 2145 11 [cb] Ke au=true:=by decide +kernel
lemma qd:Y cx au 11 [cb]:=a9 (H (G l4)) (E Si (E Qv a3)) mC
lemma Sj:N ja ay 9:=V (F (G (G c0))) N3
lemma mD:a4 ii 8593227776 38663127040 gc ia yp 7 [] Kf az=true:=by decide +kernel
lemma qe:N ii az 7:=c1 (F (H l4)) (E (a1 (I (F (G c2))) V7) (E (a1 (I (F (G c2))) Ou) (E (a1 (I (F (G c2))) x7) a3))) mD
lemma Sk:N ew bf 7:=V (I (G (G c0))) qe
lemma mE:a4 di jh gu ck 32 33 9 [] Kg bf=true:=by decide +kernel
lemma qf:Y di bf 9 []:=a9 (I (H l4)) (E Sk a3) mE
lemma mF:a4 di jh gu ck 32 32 9 [cb] Kh bh=true:=by decide +kernel
lemma qg:Y di bh 9 [cb]:=a9 (G (H l4)) (E X7 a3) mF
lemma qh:Y di aN 9 [cc,cb]:=f7 [cc,cb] (a1 (F (F (H b3))) Ql)
lemma qi:N lv bc 6:=V (G (G (G c0))) Pq
lemma qj:N pj bc 6:=V (H (G (G c0))) X5
lemma O2:N oi ak 4:=V (F (H (G c0))) L2
lemma O3:N nn ak 4:=V (I (H (G c0))) V7
lemma mG:a4 11980845 3555372 8425473 oh fl 0x8a28a0 7 [] Ki ak=true:=by decide +kernel
lemma qk:N 11980845 ak 7:=c1 (H (H l4)) (E n6 (E H2 (E O2 (E O3 a3)))) mG
lemma mH:a4 di jh gu ck fl 0x8618a2 9 [ce,cc,cb] Kj bc=true:=by decide +kernel
lemma ql:Y di bc 9 [ce,cc,cb]:=a9 (F (F l5)) (E qi (E qj (E (a1 (G (H (G c0))) qk) (E (a1 (G (H (G c0))) Ae) a3)))) mH
lemma gJ:a6 ob 5:=b2 (V (H (H (G c0))) (a5 x8))
lemma mI:a4 di jh gu ck dx 0x23924924862 9 [ce,ch,cc,cb] Kk ak=true:=by decide +kernel
lemma qm:Y di ak 9 [ce,ch,cc,cb]:=a9 (I (F l5)) (E n6 (E Ae (E q0 (E O2 (E O3 (E D7 (E (Z 4087 gJ) a3))))))) mI
lemma qn:Y di ak 9 [ce,cc,cb]:=b5 ch (I (F (G c5))) ql (b4 (I (F (H b7))) qm)
lemma qo:Y di ak 9 [cc,cb]:=b5 ce (H (H (I b6))) qh (b4 (F (F (H c0))) qn)
lemma qp:Y di ak 9 [cb]:=b5 cc (I (H (I c5))) qg (b4 (I (F (H c0))) qo)
lemma qq:Y di ak 9 []:=b5 cb (H (H (H b6))) qf (b4 (F (F (F c2))) qp)
lemma Sl:N di ak 9:=f5 qq
lemma qr:N rf ay 9:=V (G (F (H c0))) Sl
lemma mJ:a4 cx em ej cp 2080 2145 11 [cd,cb] Kl ay=true:=by decide +kernel
lemma qs:Y cx ay 11 [cd,cb]:=a9 (G (F l5)) (E Sj (E qr a3)) mJ
lemma mK:a4 cx em ej cp 2080 2145 11 [cc,cd,cb] Km ap=true:=by decide +kernel
lemma qt:Y cx ap 11 [cc,cd,cb]:=a9 (H (F l5)) (E Qu (E Z4 a3)) mK
lemma O4:N gf an 9:=V (H (F (H c0))) Pe
lemma mL:a4 cx em ej cp 32 33 11 [ch,cc,cd,cb] Kn an=true:=by decide +kernel
lemma qu:Y cx an 11 [ch,cc,cd,cb]:=a9 (F (I l5)) (E O4 a3) mL
lemma qv:N 63250345658 ar 10:=V (F (I (H c0))) Rh
lemma mM:a4 cx em ej cp 32 32 11 [63,ch,cc,cd,cb] Ko ar=true:=by decide +kernel
lemma qw:Y cx ar 11 [63,ch,cc,cd,cb]:=a9 (I (I l5)) (E qv a3) mM
lemma Sm:N dr aw 9:=V (I (I (H c0))) O4
lemma mN:a4 cx em ej cp 32 33 11 [63,cn,ch,cc,cd,cb] Kp aw=true:=by decide +kernel
lemma qx:Y cx aw 11 [63,cn,ch,cc,cd,cb]:=a9 (G (I l5)) (E Sm a3) mN
lemma At:N ic aq 8:=V (G (I (H c0))) v8
lemma qy:N 54526156850 aq 8:=V (H (I (H c0))) At
lemma mO:a4 cx em ej cp 32 34 11 [63,4032,cn,ch,cc,cd,cb] Kq aq=true:=by decide +kernel
lemma qz:Y cx aq 11 [63,4032,cn,ch,cc,cd,cb]:=a9 (H (I l5)) (E qy a3) mO
lemma Au:N s2 ao 8:=V (F (G (H c0))) v8
lemma mP:a4 cx em ej cp 32 34 11 [63,4032,cn,cj,ch,cc,cd,cb] Kr ao=true:=by decide +kernel
lemma q10:Y cx ao 11 [63,4032,cn,cj,ch,cc,cd,cb]:=a9 (F (G l5)) (E Au a3) mP
lemma mQ:a4 cx em ej cp 32 34 11 [63,4032,cu,cn,cj,ch,cc,cd,cb] Ks al=true:=by decide +kernel
lemma q11:Y cx al 11 [63,4032,cu,cn,cj,ch,cc,cd,cb]:=a9 (I (G l5)) (E v8 a3) mQ
lemma Sn:a6 kc 8:=b2 (V (I (G (H c0))) (a5 I0))
lemma So:a6 gf 8:=b2 (V (G (G (H c0))) (a5 I0))
lemma Sp:a6 xc 8:=b2 (V (H (G (H c0))) (a5 Sn))
lemma Sq:a6 ja 8:=b2 (V (F (H (H c0))) (a5 Sp))
lemma O5:a6 pv 8:=b2 (V (I (H (H c0))) (a5 Z7))
lemma Sr:a6 wu 8:=b2 (V (G (H (H c0))) (a5 O5))
lemma Ss:a6 ot 8:=b2 (V (H (H (H c0))) (a5 Sr))
lemma O6:a6 rb 8:=b2 (V (F (F (F b9))) (a5 Ss))
lemma Av:a6 vg 4:=b2 (V (I (F (F b9))) (a5 N1))
lemma q12:a6 61069069824 4:=b2 (V (G (F (F b9))) (a5 Av))
lemma Su:a6 zl 5:=b2 (V (H (F (F b9))) (a5 x8))
lemma q13:a6 174762 4:=b2 (V (F (I (F b9))) (a5 C5))
lemma Sv:a6 zp 4:=b2 (V (I (I (F b9))) (a5 Z8))
lemma Sw:a6 vq 8:=b2 (V (G (I (F b9))) (a5 O6))
set_option maxHeartbeats 0 in
lemma mR:a4 cx em ej cp yl yk 11 [63,4032,cu,cn,ci,cj,ch,cc,cd,cb] Kt X=true:=by decide +kernel
lemma q14:Y cx X 11 [63,4032,cu,cn,ci,cj,ch,cc,cd,cb]:=a9 (G (G l5)) (E (a5 w1) (E (a5 Sn) (E (a5 So) (E (a5 I0) (E (a5 Sq) (E (a5 M7) (E (a5 O6) (E (a5 Av) (E (a5 q12) (E (a5 Y3) (E (a5 Su) (E (a5 q13) (E (a5 N6) (E (a5 L3) (E (a5 Sv) (E (a5 V9) (E (a5 C5) (E (a5 Sw) a3)))))))))))))))))) mR
lemma q15:Y cx X 11 [63,4032,cu,cn,cj,ch,cc,cd,cb]:=b5 ci (G (I (I b7))) q11 (b4 (H (I (F b9))) q14)
lemma q16:Y cx X 11 [63,4032,cn,cj,ch,cc,cd,cb]:=b5 cu (H (G (I c4))) q10 (b4 (F (G (F b9))) q15)
lemma q17:Y cx X 11 [63,4032,cn,ch,cc,cd,cb]:=b5 cj (F (H (I b7))) qz (b4 (I (G (F b9))) q16)
lemma q18:Y cx X 11 [63,cn,ch,cc,cd,cb]:=b5 4032 (F (G (I b7))) qx (b4 (G (G (F b9))) q17)
lemma q19:Y cx X 11 [63,ch,cc,cd,cb]:=b5 cn (G (G (I b7))) qw (b4 (H (G (F b9))) q18)
lemma q1a:Y cx X 11 [ch,cc,cd,cb]:=b5 63 (I (G (H c4))) qu (b4 (F (H (F b9))) q19)
lemma q1b:Y cx X 11 [cc,cd,cb]:=b5 ch (F (H (G c6))) qt (b4 (I (H (F b9))) q1a)
lemma q1c:Y cx X 11 [cd,cb]:=b5 cc (G (H (I b7))) qs (b4 (G (H (F b9))) q1b)
lemma q1d:Y cx X 11 [cb]:=b5 cd (F (F (G b7))) qd (b4 (H (H (F b9))) q1c)
lemma q1e:Y cx X 11 []:=b5 cb (G (H (G c6))) qc (b4 (F (F (F c2))) q1d)
lemma Aw:a6 cx 11:=b2 (f5 q1e)
lemma I6:a6 oj 11:=b2 (V (F (F (I b9))) (a5 Aw))
lemma Sx:N pc ap 4:=V (I (F (I b9))) G5
lemma O7:N eg ap 4:=V (G (F (I b9))) Sx
lemma q1f:N fy ap 6:=V (H (F (I b9))) Ac
lemma mS:a4 tp 10739778048 1074266304 gc 32 32 5 [] Ku ak=true:=by decide +kernel
lemma Sy:N tp ak 5:=c1 (H (G l5)) (E s1 a3) mS
lemma q1g:N ji ay 5:=V (F (I (I b9))) Sy
lemma mT:a4 fw sr xm db ia 0x23862 7 [] Kv be=true:=by decide +kernel
lemma Ax:N fw be 7:=c1 (F (H l5)) (E (a1 (H (F (F b3))) Pn) (E (a1 (H (F (F b3))) q1g) (E Sc a3))) mT
lemma q1h:N fw bn 7:=V (I (I (I b9))) Ax
lemma q1i:N mt bn 7:=V (G (I (I b9))) Ax
set_option maxHeartbeats 0 in
lemma mU:a4 s5 8858371640 52210698240 db 32 33 7 [] Kw an=true:=by decide +kernel
lemma Sz:N s5 an 7:=c1 (I (H l5)) (E Pc a3) mU
lemma Ay:N tn ak 7:=V (H (I (I b9))) Sz
lemma y6:N kv ap 7:=V (F (G (I b9))) Ay
lemma mV:a4 cr fb eu cm dq 0x861862924 9 [] Kx bn=true:=by decide +kernel
lemma q1j:Y cr bn 9 []:=a9 (G (H l5)) (E (a1 (I (G (I b9))) B9) (E (a1 (G (H (F c4))) O7) (E (a1 (G (H (F c4))) q1f) (E q1h (E q1i (E (a1 (G (H (F c4))) y6) a3)))))) mV
lemma q1k:N sf aw 4:=V (G (G (I b9))) p9
lemma mW:a4 vf 285214208 134320192 gc 32 32 5 [] Ky aw=true:=by decide +kernel
lemma Ta:N vf aw 5:=c1 (H (H l5)) (E q1k a3) mW
lemma q1l:N ln ap 5:=V (H (G (I b9))) Ta
lemma q1m:N 30064887552 ap 5:=V (F (H (I b9))) Sy
lemma Tb:N iv aw 4:=V (I (H (I b9))) t4
lemma Tc:N xf aw 7:=V (G (H (I b9))) Ay
lemma mX:a4 tb 8593082112 xp jo 0 0 4 [] Kz bg=true:=by decide +kernel
lemma Td:N tb bg 4:=c1 (F (F j4)) a3 mX
lemma q1n:N 7456512 bp 4:=V (H (H (I b9))) Td
lemma Te:N dz ap 4:=V (F (F (G b9))) q1
set_option maxHeartbeats 0 in
lemma mY:a4 cr fb eu cm dx 0x249219238e1 9 [cu] La bp=true:=by decide +kernel
lemma q1o:Y cr bp 9 [cu]:=a9 (I (F j4)) (E (a1 (I (F (G b9))) y6) (E (a1 (I (F (G b9))) q1l) (E (a1 (I (F (G b9))) q1m) (E (a1 (G (F (G b9))) Tb) (E (a1 (G (F (G b9))) Tc) (E q1n (E (a1 (I (F (G b9))) Te) a3))))))) mY
lemma q1p:N 31138631680 ap 5:=V (H (F (G b9))) Oz
lemma mZ:a4 fr zy 138412032 255 0 0 3 [] Lb X=true:=by decide +kernel
lemma q1q:a6 fr 3:=i5 (G (F j4)) a3 mZ
lemma nA:a4 zv zy 138514432 gc 32 33 5 [] Lc bt=true:=by decide +kernel
lemma q1r:N zv bt 5:=c1 (H (F j4)) (E (Z 4027 q1q) a3) nA
lemma Tf:N nm az 5:=V (F (I (G b9))) q1r
lemma nB:a4 kv 3426048 4296768 db 32 32 6 [] Ld az=true:=by decide +kernel
lemma q1s:N kv az 6:=c1 (F (I j4)) (E Tf a3) nB
lemma q1t:N il br 6:=V (I (I (G b9))) q1s
lemma nC:a4 xj 8592295424 18257907776 db 32 33 7 [] Le az=true:=by decide +kernel
lemma q1u:N xj az 7:=c1 (I (I j4)) (E Tf a3) nC
lemma q1v:N fy br 7:=V (G (I (G b9))) q1u
set_option maxHeartbeats 0 in
lemma nD:a4 cr fb eu cm dw 0x218a3924 9 [4032,cu] Lf br=true:=by decide +kernel
lemma q1w:Y cr br 9 [4032,cu]:=a9 (G (I j4)) (E (a1 (H (I (G b9))) o8) (E (a1 (F (G (G b9))) O7) (E (a1 (F (G (G b9))) q1p) (E q1t (E q1v a3))))) nD
lemma q1x:N 3461952 bc 4:=V (I (G (G b9))) Td
set_option maxHeartbeats 0 in
lemma nE:a4 cr fb eu cm dw 0x24864921 9 [4032,cu,ci] Lg bc=true:=by decide +kernel
lemma q1y:Y cr bc 9 [4032,cu,ci]:=a9 (H (I j4)) (E (a1 (G (H (G c0))) Ay) (E (a1 (H (G (I c0))) O7) (E (a1 (G (H (G c0))) t4) (E (a1 (H (G (I c0))) y6) (E q1x a3))))) nE
lemma Tg:N 5591061 ap 5:=V (G (G (G b9))) W4
lemma Az:N aa3 ap 5:=V (H (G (G b9))) Tg
abbrev gS:=f8 cr fb Lh ap
abbrev gY:=m4 cr fb eu cm fl
abbrev V3:=j2 cm fl 0x8e4864 9 [4032,cu,cl,ci] cr gS
abbrev U8:=V3.flatMap (fun s=>j3 cr cm fl 8 (true,s))
abbrev U2:=x3 cr fb eu cm fl 8
set_option maxHeartbeats 0 in
lemma bO:(U8.take 26).all (U2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bP:(U8.drop 26).all (U2)=true:=by decide +kernel
lemma dE:U8.all (U2)=true:=z4 bO bP
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nF:V3.all (gY 9)=true:=z5 cr fb eu cm fl 6 V3 (by decide +kernel) dE
lemma q1z:Y cr ap 9 [4032,cu,cl,ci]:=a9 (F (G j4)) (E O7 (E y6 (E Te (E Az a3)))) nF
lemma q1A:Y cr ap 9 [4032,cu,ci]:=b5 cl (F (H (G b9))) q1y (b4 (I (H (G b9))) q1z)
lemma q1B:Y cr ap 9 [4032,cu]:=b5 ci (G (H (G b9))) q1w (b4 (H (H (G b9))) q1A)
lemma q1C:Y cr ap 9 [cu]:=b5 4032 (F (F (H b9))) q1o (b4 (I (F (H b9))) q1B)
lemma q1D:Y cr ap 9 []:=b5 cu (G (F (H b9))) q1j (b4 (G (H (I c6))) q1C)
lemma q7:N cr ap 9:=f5 q1D
lemma O8:N cr ak 9:=V (H (F (H b9))) q7
lemma nG:a4 co dh dl cf dw 0x22820965 10 [] Li bk=true:=by decide +kernel
lemma q1E:Y co bk 10 []:=a9 (I (G j4)) (E (a1 (F (I (H b9))) s1) (E (a1 (F (I (H b9))) y9) (E (a1 (H (H (G b3))) Q6) (E (a1 (F (I (H b9))) O8) (E (Z 3959 I2) a3))))) nG
lemma Th:N yw ak 4:=V (I (I (H b9))) s1
lemma nH:a4 gi 2148812032 22553374912 dd dw zf 8 [] Lj ak=true:=by decide +kernel
lemma Ti:N gi ak 8:=c1 (G (G j4)) (E Th (E t4 (E q8 (E s1 (E (Z 4087 p8) a3))))) nH
lemma nI:a4 co dh dl cf dw 0x22821965 10 [cj] Lk ak=true:=by decide +kernel
lemma q1F:Y co ak 10 [cj]:=a9 (H (G j4)) (E s1 (E y9 (E Ti (E O8 (E (Z 4087 I2) a3))))) nI
lemma q1G:Y co ak 10 []:=b5 cj (I (H (H b6))) q1E (b4 (I (F (F b7))) q1F)
lemma Ba:N co ak 10:=f5 q1G
lemma Bb:N co aw 10:=V (G (I (H b9))) Ba
lemma q1H:Y co aw 10 []:=f7 [] Bb
lemma Tj:N xt al 4:=V (H (I (H b9))) q8
lemma Tk:N kn al 4:=V (F (G (H b9))) w7
lemma Tl:N oc al 4:=V (I (G (H b9))) w7
lemma Bc:N fd al 6:=V (G (G (H b9))) o9
lemma Tm:N fv al 7:=V (H (G (H b9))) Z2
lemma nJ:a4 fu yc xo cm da 0x208618a4924924922 9 [] Ll be=true:=by decide +kernel
lemma q1I:Y fu be 9 []:=a9 (F (H j4)) (E (a1 (G (F (F b3))) o7) (E (a1 (G (F (F b3))) Tj) (E (a1 (G (F (F b3))) q1) (E (a1 (G (F (F b3))) o8) (E (a1 (G (F (F b3))) Tk) (E (a1 (G (F (F b3))) Tl) (E (a1 (G (F (F b3))) v9) (E (a1 (G (F (F b3))) Bc) (E (a1 (G (F (F b3))) Tm) (E (a1 (G (F (F b3))) Z5) (E Sd a3))))))))))) nJ
lemma nK:a4 fu yc xo cm cz 0x8618a4924924922 9 [cc] Lm al=true:=by decide +kernel
lemma q1J:Y fu al 9 [cc]:=a9 (I (H j4)) (E o7 (E Tj (E q1 (E o8 (E Tk (E Tl (E v9 (E Bc (E Tm (E Z5 a3)))))))))) nK
lemma q1K:Y fu al 9 []:=b5 cc (H (H (H c6))) q1I (b4 (F (F (F c0))) q1J)
lemma q1L:N fu al 9:=f5 q1K
lemma nL:a4 co dh dl cf 2080 2081 10 [] Ln al=true:=by decide +kernel
lemma Tn:N co al 10:=c1 (G (H j4)) (E L7 (E q1L a3)) nL
lemma q1M:Y co al 10 [4032]:=f7 [4032] Tn
lemma q1N:Y co ak 10 [4032,ci]:=f7 [4032,ci] Ba
lemma O9:N ez au 8:=V (F (H (H b9))) Ri
lemma nM:a4 il 8593344256 22552772672 db 32 32 5 [] Lo X=true:=by decide +kernel
lemma D1:a6 il 5:=i5 (H (H j4)) (E w3 a3) nM
lemma To:N eg al 4:=V (I (H (H b9))) x7
lemma nN:a4 cr fb eu cm dq 0x8218e2923 8 [] Lp be=true:=by decide +kernel
lemma q1O:Y cr be 8 []:=a9 (F (F j5)) (E (a1 (G (F (F b3))) o8) (E (Z 3551 H7) (E (Z 3551 D1) (E (a1 (G (F (F b3))) To) (E (a1 (G (F (F b3))) C8) (E Ax a3)))))) nN
set_option maxHeartbeats 0 in
lemma nO:a4 cr fb eu cm dq 0x9218e2923 8 [cc] Lq al=true:=by decide +kernel
lemma q1P:Y cr al 8 [cc]:=a9 (I (F j5)) (E o8 (E (Z 4063 H7) (E (Z 4063 D1) (E To (E C8 (E (Z 4063 Z9) a3)))))) nO
lemma q1Q:Y cr al 8 []:=b5 cc (H (H (H c6))) q1O (b4 (F (F (F c0))) q1P)
lemma Bd:N cr al 8:=f5 q1Q
lemma Tp:N cr aF 8:=V (G (H (H b9))) Bd
lemma I7:N cr au 8:=V (H (H (H b9))) Tp
lemma Tq:N xr au 6:=V (F (F (F c7))) Q5
set_option maxHeartbeats 0 in
lemma nP:a4 co dh dl cf dq 0x8e1863921 10 [] Lr bo=true:=by decide +kernel
lemma q1R:Y co bo 10 []:=a9 (G (F j5)) (E (a1 (I (F (F c7))) N7) (E (Z 3067 w1) (E (Z 3067 t5) (E (a1 (H (G (F c4))) O9) (E (a1 (H (G (F c4))) I7) (E (a1 (H (G (F c4))) Tq) a3)))))) nP
lemma q1S:Y co bi 10 [cu]:=f7 [cu] (a1 (H (F (I b3))) Bb)
lemma q1T:Y co ca 10 [4032,cu]:=f7 [4032,cu] (a1 (I (F (H c6))) Tn)
lemma q1U:Y co bl 10 [4032,cu,ci]:=f7 [4032,cu,ci] (a1 (G (F (F c7))) Ba)
lemma Tr:N 4981952 au 4:=V (H (F (F c7))) y7
set_option maxHeartbeats 0 in
lemma nQ:a4 co dh dl cf dx 0x25964921863 10 [4032,cu,cl,ci] Ls au=true:=by decide +kernel
lemma q1V:Y co au 10 [4032,cu,cl,ci]:=a9 (H (F j5)) (E (Z 3071 t5) (E O9 (E I7 (E (Z 3071 w1) (E (Z 3071 p8) (E Ao (E Tr a3))))))) nQ
lemma q1W:Y co au 10 [4032,cu,ci]:=b5 cl (F (I (F c7))) q1U (b4 (I (H (G b9))) q1V)
lemma q1X:Y co au 10 [4032,cu]:=b5 ci (I (I (F c7))) q1T (b4 (H (H (G b9))) q1W)
lemma q1Y:Y co au 10 [cu]:=b5 4032 (G (I (F c7))) q1S (b4 (I (F (H b9))) q1X)
lemma q1Z:Y co au 10 []:=b5 cu (H (I (F c7))) q1R (b4 (G (H (I c6))) q1Y)
lemma q20:N co au 10:=f5 q1Z
lemma q21:N co aF 10:=V (F (G (F c7))) q20
lemma q22:Y co aF 10 [4032,cl,ci]:=f7 [4032,cl,ci] q21
lemma Be:N cr ay 9:=V (I (G (F c7))) q7
lemma nR:a4 co dh dl cf 32 32 10 [] Lt ay=true:=by decide +kernel
lemma Ts:N co ay 10:=c1 (F (I j5)) (E Be a3) nR
lemma q23:Y co az 10 [4032,cl,ci,ce]:=f7 [4032,cl,ci,ce] (a1 (F (F (H b6))) Ts)
set_option maxHeartbeats 0 in
lemma nS:a4 co dh dl cf dq 0x8e18e4861 10 [4032,cl,ci,ce,cc] Lu bo=true:=by decide +kernel
lemma q24:Y co bo 10 [4032,cl,ci,ce,cc]:=a9 (I (I j5)) (E (a1 (H (G (F c4))) I7) (E (a1 (H (G (F c4))) O9) (E (Z 3067 w1) (E (Z 3067 t5) (E (a1 (I (F (F c7))) N7) (E (a1 (H (G (F c4))) Tq) a3)))))) nS
lemma nT:a4 co dh dl cf 32 32 10 [4032,cl,ci,ce,cc,cd] Lv bz=true:=by decide +kernel
lemma q25:Y co bz 10 [4032,cl,ci,ce,cc,cd]:=a9 (G (I j5)) (E (a1 (F (F (I c4))) Q6) a3) nT
lemma nU:a4 co dh dl cf 32 32 10 [4032,cl,ci,ce,cj,cc,cd] Lw bn=true:=by decide +kernel
lemma q26:Y co bn 10 [4032,cl,ci,ce,cj,cc,cd]:=a9 (H (I j5)) (E (a1 (G (H (F c4))) q7) a3) nU
lemma q27:N 16110121920 ao 8:=V (G (G (F c7))) Rg
lemma Tt:N cr ao 8:=V (H (G (F c7))) Bd
lemma q28:a6 kv 5:=b2 (V (F (H (F c7))) (a5 D1))
lemma nV:a4 6923904 2098688 4825216 jo 0 0 3 [] Lx X=true:=by decide +kernel
lemma q29:a6 6923904 3:=i5 (F (G j5)) a3 nV
abbrev gT:=f8 co dh Ly ao
abbrev gZ:=m4 co dh dl cf da
abbrev V4:=j2 cf da 0x269219a18e3961965 10 [4032,cl,ci,ce,cj,ch,cc,cd] co gT
abbrev U9:=V4.flatMap (fun s=>j3 co cf da 9 (true,s))
abbrev U3:=x3 co dh dl cf da 9
set_option maxHeartbeats 0 in
lemma bQ:(U9.take 29).all (U3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bS:(U9.drop 29).all (U3)=true:=by decide +kernel
lemma dF:U9.all (U3)=true:=z4 bQ bS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nW:V4.all (gZ 10)=true:=z5 co dh dl cf da 7 V4 (by decide +kernel) dF
lemma q2a:Y co ao 10 [4032,cl,ci,ce,cj,ch,cc,cd]:=a9 (I (G j5)) (E B9 (E (Z 4091 y5) (E N7 (E x7 (E Ro (E Rp (E q27 (E (Z 4091 Rq) (E Tt (E (Z 4091 q28) (E (Z 4091 q29) a3))))))))))) nW
lemma q2b:Y co ao 10 [4032,cl,ci,ce,cj,cc,cd]:=b5 ch (F (F (H b7))) q26 (b4 (I (H (F c7))) q2a)
lemma q2c:Y co ao 10 [4032,cl,ci,ce,cc,cd]:=b5 cj (H (H (H c4))) q25 (b4 (G (H (F c7))) q2b)
lemma q2d:Y co ao 10 [4032,cl,ci,ce,cc]:=b5 cd (H (F (F c6))) q24 (b4 (H (H (F c7))) q2c)
lemma q2e:Y co ao 10 [4032,cl,ci,ce]:=b5 cc (G (F (H b7))) q23 (b4 (F (F (I c7))) q2d)
lemma q2f:Y co ay 10 [4032,cu,cl,ci,ce]:=f7 [4032,cu,cl,ci,ce] Ts
lemma nX:a4 co dh dl cf 32 32 10 [] Lz ap=true:=by decide +kernel
lemma q2g:N co ap 10:=c1 (G (G j5)) (E q7 a3) nX
lemma q2h:Y co ap 10 [4032,cu,cl,ci,ce,cc]:=f7 [4032,cu,cl,ci,ce,cc] q2g
lemma nY:a4 co dh dl cf 32 32 10 [4032,cu,cl,ci,ce,ch,cc] Ma aq=true:=by decide +kernel
lemma q2i:Y co aq 10 [4032,cu,cl,ci,ce,ch,cc]:=a9 (H (G j5)) (E Q6 a3) nY
set_option maxHeartbeats 0 in
lemma nZ:a4 co dh dl cf dx 0x25863924961 10 [4032,cu,cl,ci,ce,cj,ch,cc] Mb au=true:=by decide +kernel
lemma q2j:Y co au 10 [4032,cu,cl,ci,ce,cj,ch,cc]:=a9 (F (H j5)) (E O9 (E Tr (E (Z 3071 w1) (E (Z 3071 p8) (E (Z 3071 t5) (E I7 (E Ao a3))))))) nZ
lemma q2k:a6 7518056448 5:=b2 (V (I (F (I c7))) (a5 p8))
lemma q2l:a6 eo 5:=b2 (V (G (F (I c7))) (a5 q2))
lemma P0:a6 ln 4:=b2 (V (H (F (I c7))) (a5 Sv))
lemma q2m:Y cr ay 8 []:=f7 [] (Cf (by decide) (Be))
lemma q2n:Y cr ap 8 [cc]:=f7 [cc] (Cf (by decide) (q7))
lemma q2o:Y cr aF 8 [ch,cc]:=f7 [ch,cc] Tp
lemma q2p:Y cr ak 8 [ce,ch,cc]:=f7 [ce,ch,cc] (Cf (by decide) (O8))
lemma q2q:Y cr al 8 [cl,ce,ch,cc]:=f7 [cl,ce,ch,cc] Bd
lemma q2r:Y cr ao 8 [cl,ci,ce,ch,cc]:=f7 [cl,ci,ce,ch,cc] Tt
lemma q2s:Y cr au 8 [cu,cl,ci,ce,ch,cc]:=f7 [cu,cl,ci,ce,ch,cc] I7
lemma oA:a4 mt 8589952768 22548680768 db 32 32 5 [] Mc X=true:=by decide +kernel
lemma Tu:a6 mt 5:=i5 (I (H j5)) (E P0 a3) oA
lemma oB:a4 cr fb eu cm dq 0x8228e38e3 8 [cu,cl,ci,ce,ch,cc,cd] Md aw=true:=by decide +kernel
lemma q2t:Y cr aw 8 [cu,cl,ci,ce,ch,cc,cd]:=a9 (G (H j5)) (E (Z 4093 y5) (E (Z 4093 w3) (E (Z 4093 P0) (E (Z 4093 H5) (E (Z 4093 Tu) (E Tc a3)))))) oB
lemma oC:a4 cr fb eu cm dw zf 8 [4032,cu,cl,ci,ce,ch,cc,cd] Me X=true:=by decide +kernel
lemma q2u:Y cr X 8 [4032,cu,cl,ci,ce,ch,cc,cd]:=a9 (H (H j5)) (E (a5 y5) (E (a5 w3) (E (a5 P0) (E (a5 H5) (E (a5 Tu) a3))))) oC
lemma q2v:Y cr X 8 [cu,cl,ci,ce,ch,cc,cd]:=b5 4032 (F (G (I b7))) q2t (b4 (F (I (I c7))) q2u)
lemma q2w:Y cr X 8 [cu,cl,ci,ce,ch,cc]:=b5 cd (F (F (G b7))) q2s (b4 (I (I (I c7))) q2v)
lemma q2x:Y cr X 8 [cl,ci,ce,ch,cc]:=b5 cu (H (G (I c4))) q2r (b4 (G (I (I c7))) q2w)
lemma q2y:Y cr X 8 [cl,ce,ch,cc]:=b5 ci (G (I (I b7))) q2q (b4 (H (I (I c7))) q2x)
lemma q2z:Y cr X 8 [ce,ch,cc]:=b5 cl (F (I (I b7))) q2p (b4 (F (G (I c7))) q2y)
lemma q2A:Y cr X 8 [ch,cc]:=b5 ce (G (F (G b7))) q2o (b4 (I (G (I c7))) q2z)
lemma q2B:Y cr X 8 [cc]:=b5 ch (F (H (G c6))) q2n (b4 (G (G (I c7))) q2A)
lemma q2C:Y cr X 8 []:=b5 cc (G (H (I b7))) q2m (b4 (F (F (F c0))) q2B)
lemma q2D:a6 cr 8:=b2 (f5 q2C)
abbrev gU:=f8 co dh Mf X
abbrev hB:=m4 co dh dl cf en
abbrev V5:=j2 cf en yn 10 [4032,cu,cl,ci,ce,cj,ch,cc,cd] co gU
abbrev v6:=V5.flatMap (fun s=>j3 co cf en 9 (true,s))
abbrev v0:=x3 co dh dl cf en 9
set_option maxHeartbeats 0 in
lemma bT:(v6.take 9).all (v0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bU:((v6.drop 9).take 16).all (v0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bV:((v6.drop 25).take 7).all (v0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bW:((v6.drop 32).take 10).all (v0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bX:((v6.drop 42).take 11).all (v0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bY:((v6.drop 53).take 41).all (v0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bZ:(v6.drop 94).all (v0)=true:=by decide +kernel
lemma dG:v6.all (v0)=true:=z4 bT (n7 bU (n7 bV (n7 bW (n7 bX (n7 bY bZ)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oD:V5.all (hB 10)=true:=z5 co dh dl cf en 7 V5 (by decide +kernel) dG
lemma q2E:Y co X 10 [4032,cu,cl,ci,ce,cj,ch,cc,cd]:=a9 (F (F j6)) (E (a5 q2) (E (a5 p8) (E (a5 t5) (E (a5 Ai) (E (a5 w1) (E (a5 w3) (E (a5 H9) (E (a5 w4) (E (a5 y5) (E (a5 I2) (E (a5 q2k) (E (a5 q2l) (E (a5 V8) (E (a5 P0) (E (a5 H5) (E (a5 Rc) (E (a5 q2D) a3))))))))))))))))) oD
lemma q2F:Y co X 10 [4032,cu,cl,ci,ce,cj,ch,cc]:=b5 cd (F (F (G b7))) q2j (b4 (H (G (I c7))) q2E)
lemma q2G:Y co X 10 [4032,cu,cl,ci,ce,ch,cc]:=b5 cj (F (H (I b7))) q2i (b4 (F (H (I c7))) q2F)
lemma q2H:Y co X 10 [4032,cu,cl,ci,ce,cc]:=b5 ch (F (H (G c6))) q2h (b4 (I (H (I c7))) q2G)
lemma q2I:Y co X 10 [4032,cu,cl,ci,ce]:=b5 cc (G (H (I b7))) q2f (b4 (G (H (I c7))) q2H)
lemma q2J:Y co X 10 [4032,cl,ci,ce]:=b5 cu (H (G (I c4))) q2e (b4 (H (H (I c7))) q2I)
lemma q2K:Y co X 10 [4032,cl,ci]:=b5 ce (G (F (G b7))) q22 (b4 (F (F (G c7))) q2J)
lemma q2L:Y co X 10 [4032,ci]:=b5 cl (F (I (I b7))) q1N (b4 (I (F (G c7))) q2K)
lemma q2M:Y co X 10 [4032]:=b5 ci (G (I (I b7))) q1M (b4 (G (F (G c7))) q2L)
lemma q2N:Y co X 10 []:=b5 4032 (F (G (I b7))) q1H (b4 (H (F (G c7))) q2M)
lemma Bf:a6 co 10:=b2 (f5 q2N)
lemma I8:a6 ol 10:=b2 (V (F (I (G c7))) (a5 Bf))
lemma Tv:N wz au 8:=V (I (I (G c7))) Q3
lemma q2O:N gr aq 4:=V (G (I (G c7))) x7
lemma q2P:N fo aq 4:=V (H (I (G c7))) Qn
lemma q2Q:N ll aw 4:=V (F (G (G c7))) P9
lemma q2R:N fd aq 6:=V (I (G (G c7))) Bc
lemma oE:a4 jf yj xq ee dw 0x218e38e3 8 [] Mg bx=true:=by decide +kernel
lemma q2S:N jf bx 8:=c1 (I (F j6)) (E (a1 (G (G (G c7))) q2O) (E (a1 (G (G (G c7))) q2P) (E (a1 (H (G (G c7))) q2Q) (E (a1 (G (G (G c7))) Ch) (E (a1 (G (G (G c7))) q2R) a3))))) oE
lemma q2T:N 630458725 bu 8:=V (F (H (G c7))) q2S
lemma oF:a4 dg gy gw ck 32 32 9 [] Mh bu=true:=by decide +kernel
lemma q2U:Y dg bu 9 []:=a9 (G (F j6)) (E q2T a3) oF
lemma q2V:N gm bp 7:=V (I (H (G c7))) Am
lemma oG:a4 dg gy gw ck 32 33 9 [cn] Mi bp=true:=by decide +kernel
lemma q2W:Y dg bp 9 [cn]:=a9 (H (F j6)) (E q2V a3) oG
lemma Tw:N gm bc 7:=V (G (H (G c7))) Am
lemma oH:a4 dg gy gw ck 32 33 9 [4032,cn] Mj bc=true:=by decide +kernel
lemma q2X:Y dg bc 9 [4032,cn]:=a9 (F (I j6)) (E Tw a3) oH
lemma oI:a4 dg gy gw ck 32 32 9 [] Mk an=true:=by decide +kernel
lemma q2Y:N dg an 9:=c1 (I (I j6)) (E G6 a3) oI
lemma q2Z:Y dg bq 9 [4032,cl,cn]:=f7 [4032,cl,cn] (a1 (H (H (G c7))) q2Y)
lemma Tx:N oe ap 4:=V (F (F (H c7))) y8
lemma q30:N kr ap 4:=V (I (F (H c7))) Qo
lemma q31:N sv ap 4:=V (G (F (H c7))) y8
lemma q32:a6 620759397 5:=b2 (V (H (F (H c7))) (a5 L6))
lemma q33:N ks ap 4:=V (F (I (H c7))) y8
set_option maxHeartbeats 0 in
lemma oJ:a4 dg gy gw ck dx 0x21923924924 9 [63,4032,cl,cn] Ml ap=true:=by decide +kernel
lemma q34:Y dg ap 9 [63,4032,cl,cn]:=a9 (G (I j6)) (E Tx (E q30 (E y8 (E q31 (E (Z 3839 q32) (E q33 (E Rn a3))))))) oJ
lemma q35:Y dg ap 9 [4032,cl,cn]:=b5 63 (I (I (H c7))) q2Z (b4 (G (I (H c7))) q34)
lemma q36:Y dg ap 9 [4032,cn]:=b5 cl (F (H (G b9))) q2X (b4 (H (I (H c7))) q35)
lemma q37:Y dg ap 9 [cn]:=b5 4032 (F (F (H b9))) q2W (b4 (F (G (H c7))) q36)
lemma q38:Y dg ap 9 []:=b5 cn (I (G (H c7))) q2U (b4 (G (G (H c7))) q37)
lemma Ty:N dg ap 9:=f5 q38
lemma q39:N dg au 9:=V (H (G (H c7))) Ty
lemma oK:a4 dg gy gw ck 32 32 9 [] Mm aN=true:=by decide +kernel
lemma q3a:Y dg aN 9 []:=a9 (H (I j6)) (E (a1 (F (F (H b3))) Bg) a3) oK
lemma oL:a4 dg gy gw ck 32 33 9 [ce] Mn bc=true:=by decide +kernel
lemma q3b:Y dg bc 9 [ce]:=a9 (F (G j6)) (E Tw a3) oL
lemma q3c:a6 903089472 6:=b2 (V (F (H (H c7))) (a5 G9))
set_option maxHeartbeats 0 in
lemma oM:a4 dg gy gw ck er aa9 9 [ce,ch] Mo ak=true:=by decide +kernel
lemma q3d:Y dg ak 9 [ce,ch]:=a9 (I (G j6)) (E Z2 (E M2 (E B8 (E Y7 (E As (E An (E H2 (E Q1 (E Ar (E t4 (E o9 (E (Z 4087 I5) (E (Z 4087 q3c) a3))))))))))))) oM
lemma q3e:Y dg ak 9 [ce]:=b5 ch (I (F (G c5))) q3b (b4 (I (H (H c7))) q3d)
lemma q3f:Y dg ak 9 []:=b5 ce (H (H (I b6))) q3a (b4 (F (F (G b6))) q3e)
lemma q3g:N dg ak 9:=f5 q3f
lemma Tz:N se au 9:=V (G (H (H c7))) q3g
abbrev Fq:=f8 a7 dp Mp au
abbrev hC:=m4 a7 dp eh cg da
abbrev qJ:List d7:=[⟨0,Nat.sub 0x249259249238a4925 (d3 Fq),Fq⟩]
lemma oN:qJ.all (hC 14)=true:=by decide +kernel
lemma q3h:Y a7 au 14 au:=t8 (G (G j6)) (E zV (E Sg (E Sh (E (Z 3071 I6) (E (Z 3071 I8) (E X9 (E (Z 3071 Z1) (E Si (E Tv (E q39 (E Tz a3))))))))))) oN
lemma q3i:N 64356089915 be 11:=V (H (H (H c7))) Po
lemma q3j:Y a7 be 14 be:=e5 e3 e6 (F (F (F c9))) q3i
lemma q3k:Y a7 (B 3567) 14 (B 3567):=e5 e3 e6 (I (F (F c9))) (a1 (G (F (F c9))) I3)
lemma Ua:N xd an 9:=V (H (F (F c9))) q7
lemma q3l:N 30534647836 bq 8:=V (F (I (F c9))) G4
lemma q3m:N 5452595205 an 4:=V (I (I (F c9))) D6
lemma q3n:N 335626260 ap 4:=V (G (I (F c9))) y8
lemma oO:a4 xe 8861533952 rp dt 32 32 8 [] Mq ak=true:=by decide +kernel
lemma q3o:N xe ak 8:=c1 (H (G j6)) (E B6 a3) oO
lemma q3p:N 14180208653 an 8:=V (H (I (F c9))) q3o
lemma Bh:N dn ak 9:=V (F (G (F c9))) Ty
lemma Ub:N gh an 9:=V (I (G (F c9))) Bh
lemma oP:a4 kd 8878571548 22754201601 kx da 0x269218a69a68a3862 11 [] Mr bq=true:=by decide +kernel
lemma P1:N kd bq 11:=c1 (F (H j6)) (E (a1 (G (G (F c9))) I4) (E (a1 (H (H (G c7))) Ua) (E (a1 (H (H (G c7))) Af) (E q3l (E (a1 (H (H (G c7))) q3m) (E (a1 (G (G (F c9))) Tx) (E (a1 (G (G (F c9))) q3n) (E (a1 (H (H (G c7))) q3p) (E (a1 (H (H (G c7))) Ub) (E (a1 (G (G (F c9))) Pg) (E (a1 (G (G (F c9))) Sx) a3))))))))))) oP
lemma q3q:N gg bh 11:=V (H (G (F c9))) P1
lemma q3r:Y a7 bh 14 bh:=e5 e3 e6 (F (H (F c9))) q3q
lemma q3s:Y a7 az 14 az:=e5 e3 e6 (I (H (F c9))) W1
lemma q3t:N gg bg 11:=V (G (H (F c9))) P1
lemma q3u:Y a7 bg 14 bg:=e5 e3 e6 (H (H (F c9))) q3t
lemma q3v:N kd bv 11:=V (F (F (I c9))) P1
lemma q3w:Y a7 bv 14 bv:=e5 e3 e6 (I (F (I c9))) q3v
lemma oQ:a4 cy el ei cq 32 32 11 [] Ms ax=true:=by decide +kernel
lemma q3x:Y cy ax 11 []:=a9 (I (H j6)) (E Qx a3) oQ
lemma oR:a4 cy el ei cq 32 32 11 [cb] Mt au=true:=by decide +kernel
lemma q3y:Y cy au 11 [cb]:=a9 (G (H j6)) (E Qw a3) oR
lemma q3z:N fj ap 6:=V (G (F (I c9))) W8
lemma P2:N uk ap 7:=V (H (F (I c9))) Ag
lemma Uc:a6 jx 5:=b2 (V (F (I (I c9))) (a5 C2))
lemma q3A:N ik an 4:=V (I (I (I c9))) y7
lemma oS:a4 jb yx vz dd fl 0x8238a2 8 [] Mu an=true:=by decide +kernel
lemma P3:N jb an 8:=c1 (H (H j6)) (E Pl (E (Z 4094 Uc) (E q3A (E Ah a3)))) oS
lemma Ud:N vx ap 8:=V (G (I (I c9))) P3
lemma I9:N os ak 7:=V (H (I (I c9))) G8
lemma P4:a6 rh 4:=b2 (V (F (G (I c9))) (a5 N2))
lemma oT:a4 dk la ka dt dj sp 9 [] Mv bh=true:=by decide +kernel
lemma q3B:Y dk bh 9 []:=a9 (F (F j7)) (E (a1 (H (I (I b3))) q0) (E (a1 (H (I (I b3))) J5) (E (a1 (H (I (I b3))) n5) (E (a1 (H (I (I b3))) C7) (E (a1 (H (I (I b3))) n6) (E (a1 (H (I (I b3))) t7) (E (a1 (H (I (I b3))) I9) (E (Z 3575 P4) (E X7 a3))))))))) oT
lemma oU:a4 dk la ka dt dj 0x21921922924924 9 [cc] Mw bf=true:=by decide +kernel
lemma q3C:Y dk bf 9 [cc]:=a9 (I (F j7)) (E (a1 (I (G (I b3))) q0) (E (a1 (I (G (I b3))) J5) (E (a1 (I (G (I b3))) n5) (E (a1 (I (G (I b3))) C7) (E (a1 (I (G (I b3))) n6) (E (a1 (I (G (I b3))) t7) (E (a1 (I (G (I b3))) I9) (E (Z 2039 P4) (E Sk a3))))))))) oU
lemma cZ:a4 dk la ka dt dj sp 9 [cc,cb] Fe aN=true:=by decide +kernel
lemma gN:Y dk aN 9 [cc,cb]:=a9 (G (F j7)) (E (a1 (G (H (I b6))) q0) (E (a1 (G (H (I b6))) J5) (E (a1 (G (H (I b6))) n5) (E (a1 (G (H (I b6))) C7) (E (a1 (G (H (I b6))) n6) (E (a1 (G (H (I b6))) t7) (E (a1 (G (H (I b6))) I9) (E (Z 4023 P4) (E Qs a3))))))))) cZ
set_option maxHeartbeats 0 in
lemma dA:a4 dk la ka dt ep 0x921922924924 9 [ce,cc,cb] Ff ak=true:=by decide +kernel
lemma gO:Y dk ak 9 [ce,cc,cb]:=a9 (H (F j7)) (E q0 (E J5 (E n5 (E C7 (E n6 (E t7 (E I9 (E (Z 4087 P4) a3)))))))) dA
lemma q3D:Y dk ak 9 [cc,cb]:=b5 ce (H (H (I b6))) gN (b4 (F (F (H c0))) gO)
lemma q3E:Y dk ak 9 [cc]:=b5 cb (H (H (H b6))) q3C (b4 (I (G (I c9))) q3D)
lemma q3F:Y dk ak 9 []:=b5 cc (I (H (I c5))) q3B (b4 (F (F (F c0))) q3E)
lemma Bi:N dk ak 9:=f5 q3F
lemma Bj:N ff ap 9:=V (G (G (I c9))) Bi
lemma oV:a4 iz 10740713216 55847790720 cf dq 0x8218a48e5 10 [] Mx ap=true:=by decide +kernel
lemma J0:N iz ap 10:=c1 (F (I j7)) (E D9 (E q3z (E (Z 3839 C2) (E P2 (E Ud (E Bj a3)))))) oV
lemma q3G:N iz ay 10:=V (H (G (I c9))) J0
lemma oW:a4 cy el ei cq 2080 2081 11 [cd,cb] My ay=true:=by decide +kernel
lemma q3H:Y cy ay 11 [cd,cb]:=a9 (I (I j7)) (E Sj (E q3G a3)) oW
lemma oX:a4 cy el ei cq 2080 2081 11 [cc,cd,cb] Mz ap=true:=by decide +kernel
lemma q3I:Y cy ap 11 [cc,cd,cb]:=a9 (G (I j7)) (E Z4 (E J0 a3)) oX
lemma oY:a4 cy el ei cq 32 32 11 [ch,cc,cd,cb] Na aq=true:=by decide +kernel
lemma q3J:Y cy aq 11 [ch,cc,cd,cb]:=a9 (H (I j7)) (E Qy a3) oY
lemma oZ:a4 cy el ei cq 32 34 11 [cj,ch,cc,cd,cb] Nb ar=true:=by decide +kernel
lemma q3K:Y cy ar 11 [cj,ch,cc,cd,cb]:=a9 (F (G j7)) (E Z6 a3) oZ
lemma Ue:N cv ay 9:=V (F (H (I c9))) O4
lemma Uf:N wn ay 9:=V (I (H (I c9))) Ue
lemma q3L:N ja aw 9:=V (G (H (I c9))) Uf
lemma pA:a4 cy el ei cq 32 33 11 [cn,cj,ch,cc,cd,cb] Nc aw=true:=by decide +kernel
lemma q3M:Y cy aw 11 [cn,cj,ch,cc,cd,cb]:=a9 (I (G j7)) (E q3L a3) pA
lemma pB:a4 du iq ib ct 32 34 10 [] Nd bf=true:=by decide +kernel
lemma q3N:Y du bf 10 []:=a9 (G (G j7)) (E Pr a3) pB
lemma q3O:N oz bk 7:=V (H (H (I c9))) J4
lemma pC:a4 du iq ib ct 32 34 10 [cb] Nf bk=true:=by decide +kernel
lemma q3P:Y du bk 10 [cb]:=a9 (H (G j7)) (E q3O a3) pC
lemma pD:a4 du iq ib ct 32 33 10 [cj,cb] Ng bl=true:=by decide +kernel
lemma q3Q:Y du bl 10 [cj,cb]:=a9 (F (H j7)) (E (a1 (I (I (I c5))) Tv) a3) pD
lemma pE:a4 wl yi 39728494784 0x3fffffffffffff 32 32 9 [] Nh bg=true:=by decide +kernel
lemma q3R:N wl bg 9:=c1 (I (H j7)) (E X6 a3) pE
lemma q3S:N 66588499968 bc 9:=V (F (F (G c9))) q3R
lemma pF:a4 du iq ib ct 32 32 10 [cj,cd,cb] Ni bc=true:=by decide +kernel
lemma q3T:Y du bc 10 [cj,cd,cb]:=a9 (G (H j7)) (E q3S a3) pF
lemma q3U:N ie bh 8:=V (I (F (G c9))) X6
lemma pG:a4 du iq ib ct 32 33 10 [cj,ch,cd,cb] Nj bh=true:=by decide +kernel
lemma q3V:Y du bh 10 [cj,ch,cd,cb]:=a9 (H (H j7)) (E q3U a3) pG
lemma q3W:a6 886259712 5:=b2 (V (G (F (G c9))) (a5 C2))
set_option maxHeartbeats 0 in
lemma pH:a4 du iq ib ct cz 0x8e39249249658a2 10 [cj,ch,cc,cd,cb] Nk ak=true:=by decide +kernel
lemma q3X:Y du ak 10 [cj,ch,cc,cd,cb]:=a9 (F (F j8)) (E (Z 4087 C3) (E B6 (E O3 (E y9 (E (Z 4087 q5) (E (Z 4087 m5) (E (Z 4087 y0) (E (Z 4087 q3W) (E Cb (E Q5 a3)))))))))) pH
lemma q3Y:Y du ak 10 [cj,ch,cd,cb]:=b5 cc (I (H (I c5))) q3V (b4 (H (F (G c9))) q3X)
lemma q3Z:Y du ak 10 [cj,cd,cb]:=b5 ch (I (F (G c5))) q3T (b4 (F (I (G c9))) q3Y)
lemma q40:Y du ak 10 [cj,cb]:=b5 cd (H (G (H b6))) q3Q (b4 (F (H (H b6))) q3Z)
lemma q41:Y du ak 10 [cb]:=b5 cj (I (H (H b6))) q3P (b4 (G (H (H b6))) q40)
lemma q42:Y du ak 10 []:=b5 cb (H (H (H b6))) q3N (b4 (F (F (F c2))) q41)
lemma Bk:N du ak 10:=f5 q42
lemma pI:a4 cy el ei cq 32 32 11 [4032,cn,cj,ch,cc,cd,cb] Nl ak=true:=by decide +kernel
lemma q43:Y cy ak 11 [4032,cn,cj,ch,cc,cd,cb]:=a9 (I (F j8)) (E Bk a3) pI
lemma pJ:a4 cy el ei cq 32 34 11 [4032,cl,cn,cj,ch,cc,cd,cb] Nm ao=true:=by decide +kernel
lemma q44:Y cy ao 11 [4032,cl,cn,cj,ch,cc,cd,cb]:=a9 (G (F j8)) (E Au a3) pJ
lemma pK:a4 cy el ei cq 32 34 11 [4032,cu,cl,cn,cj,ch,cc,cd,cb] Nn al=true:=by decide +kernel
lemma q45:Y cy al 11 [4032,cu,cl,cn,cj,ch,cc,cd,cb]:=a9 (H (F j8)) (E v8 a3) pK
lemma q46:a6 886050048 4:=b2 (V (I (I (G c9))) (a5 Av))
lemma q47:a6 374867328 4:=b2 (V (G (I (G c9))) (a5 Z0))
lemma q48:a6 15270936576 4:=b2 (V (H (I (G c9))) (a5 w3))
set_option maxHeartbeats 0 in
lemma pL:a4 cy el ei cq um ul 11 [4032,cu,cl,cn,ci,cj,ch,cc,cd,cb] No X=true:=by decide +kernel
lemma q49:Y cy X 11 [4032,cu,cl,cn,ci,cj,ch,cc,cd,cb]:=a9 (F (I j8)) (E (a5 N6) (E (a5 C3) (E (a5 Sq) (E (a5 O5) (E (a5 Sw) (E (a5 O6) (E (a5 I0) (E (a5 Z7) (E (a5 M7) (E (a5 q5) (E (a5 m5) (E (a5 Z8) (E (a5 Qj) (E (a5 p8) (E (a5 H9) (E (a5 x8) (E (a5 q46) (E (a5 H0) (E (a5 q47) (E (a5 q48) a3)))))))))))))))))))) pL
lemma q4a:Y cy X 11 [4032,cu,cl,cn,cj,ch,cc,cd,cb]:=b5 ci (G (I (I b7))) q45 (b4 (F (G (G c9))) q49)
lemma q4b:Y cy X 11 [4032,cl,cn,cj,ch,cc,cd,cb]:=b5 cu (H (G (I c4))) q44 (b4 (I (G (G c9))) q4a)
lemma q4c:Y cy X 11 [4032,cn,cj,ch,cc,cd,cb]:=b5 cl (F (I (I b7))) q43 (b4 (G (G (G c9))) q4b)
lemma q4d:Y cy X 11 [cn,cj,ch,cc,cd,cb]:=b5 4032 (F (G (I b7))) q3M (b4 (H (G (G c9))) q4c)
lemma q4e:Y cy X 11 [cj,ch,cc,cd,cb]:=b5 cn (G (G (I b7))) q3K (b4 (F (H (G c9))) q4d)
lemma q4f:Y cy X 11 [ch,cc,cd,cb]:=b5 cj (F (H (I b7))) q3J (b4 (I (H (G c9))) q4e)
lemma q4g:Y cy X 11 [cc,cd,cb]:=b5 ch (F (H (G c6))) q3I (b4 (I (H (F b9))) q4f)
lemma q4h:Y cy X 11 [cd,cb]:=b5 cc (G (H (I b7))) q3H (b4 (G (H (F b9))) q4g)
lemma q4i:Y cy X 11 [cb]:=b5 cd (F (F (G b7))) q3y (b4 (H (H (F b9))) q4h)
lemma q4j:Y cy X 11 []:=b5 cb (G (H (G c6))) q3x (b4 (F (F (F c2))) q4i)
lemma Ug:a6 cy 11:=b2 (f5 q4j)
lemma Bl:a6 s7 11:=b2 (V (G (H (G c9))) (a5 Ug))
lemma Bm:a6 s8 3:=b2 (V (H (H (G c9))) (a5 y2))
lemma pM:a4 s3 10737549312 51539714048 32767 32 32 4 [] Np al=true:=by decide +kernel
lemma Uh:N s3 al 4:=c1 (I (I j8)) (E (Z 4063 Bm) a3) pM
lemma Ui:a6 wp 5:=b2 (V (F (F (H c9))) (a5 V9))
lemma q4k:N 64424759040 be 8:=V (I (F (H c9))) Qr
lemma pN:a4 ff yh we dt cz 0x8239258238a4924 9 [] Nq be=true:=by decide +kernel
lemma q4l:Y ff be 9 []:=a9 (G (I j8)) (E (a1 (G (F (F b3))) o8) (E (a1 (G (F (F b3))) Uh) (E (a1 (G (F (F b3))) q1) (E (a1 (G (F (F b3))) o7) (E (Z 3551 N5) (E (a1 (G (F (F b3))) v8) (E (Z 3551 Bm) (E (a1 (G (F (F b3))) v9) (E (Z 3551 Ui) (E q4k a3)))))))))) pN
lemma pO:a4 ff yh we dt dj 0x239258238a4924 9 [cc] Nr al=true:=by decide +kernel
lemma q4m:Y ff al 9 [cc]:=a9 (H (I j8)) (E o8 (E Uh (E q1 (E o7 (E (Z 4063 N5) (E v8 (E (Z 4063 Bm) (E v9 (E (Z 4063 Ui) a3))))))))) pO
lemma q4n:Y ff al 9 []:=b5 cc (H (H (H c6))) q4l (b4 (F (F (F c0))) q4m)
lemma q4o:N ff al 9:=f5 q4n
lemma Uj:N lr aF 9:=V (G (F (H c9))) q4o
lemma q4p:N lr ax 9:=V (H (F (H c9))) Uj
lemma pP:a4 es ku kq cf 32 32 10 [] Ns ax=true:=by decide +kernel
lemma q4q:Y es ax 10 []:=a9 (F (G j8)) (E q4p a3) pP
lemma pQ:a4 es ku kq cf 32 32 10 [cb] Nt aF=true:=by decide +kernel
lemma q4r:Y es aF 10 [cb]:=a9 (I (G j8)) (E Uj a3) pQ
lemma pR:a4 es ku kq cf 2080 2080 10 [ce,cb] Nu au=true:=by decide +kernel
lemma q4s:Y es au 10 [ce,cb]:=a9 (G (G j8)) (E Sh (E Sg a3)) pR
lemma q4t:N od ap 8:=V (F (I (H c9))) I4
lemma pS:a4 es ku kq cf 2080 2145 10 [ce,cd,cb] Nv ap=true:=by decide +kernel
lemma q4u:Y es ap 10 [ce,cd,cb]:=a9 (H (G j8)) (E q4t (E I4 a3)) pS
lemma Uk:a6 zm 6:=b2 (V (I (I (H c9))) (a5 Ru))
lemma Bn:a6 vh 5:=b2 (V (G (I (H c9))) (a5 C4))
lemma Ul:a6 lv 5:=b2 (V (H (I (H c9))) (a5 y4))
lemma Um:a6 it 7:=b2 (V (F (G (H c9))) (a5 Y4))
lemma Bo:a6 vb 7:=b2 (V (I (G (H c9))) (a5 Um))
lemma P5:a6 lm 5:=b2 (V (G (G (H c9))) (a5 m5))
lemma Bp:a6 ip 6:=b2 (V (H (G (H c9))) (a5 Ai))
lemma Un:N ou aw 7:=V (F (H (H c9))) O0
lemma pT:a4 dn ny my ck de 0x8238e18628a28a28a2 8 [] Nw aw=true:=by decide +kernel
lemma q4v:Y dn aw 8 []:=a9 (F (H j8)) (E (Z 4093 C1) (E (Z 4093 P5) (E (Z 4093 M9) (E (Z 4093 m5) (E (Z 4093 D1) (E (Z 4093 C4) (E (Z 4093 N0) (E (Z 4093 Bp) (E (Z 4093 G9) (E X4 (E Sb (E Un a3)))))))))))) pT
lemma pU:a4 dn ny my ck de 0x8e08e18628a28a28a2 8 [4032] Nx ak=true:=by decide +kernel
lemma q4w:Y dn ak 8 [4032]:=a9 (I (H j8)) (E (Z 4087 C1) (E (Z 4087 P5) (E (Z 4087 M9) (E (Z 4087 m5) (E (Z 4087 D1) (E (Z 4087 C4) (E (Z 4087 N0) (E (Z 4087 Bp) (E (Z 4087 G9) (E t4 (E O0 (E D6 a3)))))))))))) pU
lemma pV:a4 dn ny my ck dj 0x218628a28a28a2 8 [4032,cl] Ny X=true:=by decide +kernel
lemma q4x:Y dn X 8 [4032,cl]:=a9 (G (H j8)) (E (a5 C1) (E (a5 P5) (E (a5 M9) (E (a5 m5) (E (a5 D1) (E (a5 C4) (E (a5 N0) (E (a5 Bp) (E (a5 G9) a3))))))))) pV
lemma q4y:Y dn X 8 [4032]:=b5 cl (F (I (I b7))) q4w (b4 (I (H (H c9))) q4x)
lemma q4z:Y dn X 8 []:=b5 4032 (F (G (I b7))) q4v (b4 (H (F (G c7))) q4y)
lemma Bq:a6 dn 8:=b2 (f5 q4z)
lemma Br:a6 dg 8:=b2 (V (G (H (H c9))) (a5 Bq))
lemma pW:a4 es ku kq cf da 0x218218a49249248e3 10 [ce,ch,cd,cb] Nz an=true:=by decide +kernel
lemma q4A:Y es an 10 [ce,ch,cd,cb]:=a9 (H (H j8)) (E (Z 4094 Aj) (E (Z 4094 Uk) (E (Z 4094 G1) (E (Z 4094 Aq) (E (Z 4094 I5) (E (Z 4094 Bn) (E (Z 4094 Ul) (E (Z 4094 Bo) (E (Z 4094 Br) (E (Z 4094 y1) (E G6 a3))))))))))) pW
lemma pX:a4 es ku kq cf cz 0x8218a49249248e3 10 [63,ce,ch,cd,cb] Oa X=true:=by decide +kernel
lemma q4B:Y es X 10 [63,ce,ch,cd,cb]:=a9 (F (F j9)) (E (a5 Aj) (E (a5 Uk) (E (a5 G1) (E (a5 Aq) (E (a5 I5) (E (a5 Bn) (E (a5 Ul) (E (a5 Bo) (E (a5 Br) (E (a5 y1) a3)))))))))) pX
lemma q4C:Y es X 10 [ce,ch,cd,cb]:=b5 63 (I (G (H c4))) q4A (b4 (H (H (H c9))) q4B)
lemma q4D:Y es X 10 [ce,cd,cb]:=b5 ch (F (H (G c6))) q4u (b4 (F (F (F c8))) q4C)
lemma q4E:Y es X 10 [ce,cb]:=b5 cd (F (F (G b7))) q4s (b4 (I (F (F c8))) q4D)
lemma q4F:Y es X 10 [cb]:=b5 ce (G (F (G b7))) q4r (b4 (I (I (H b7))) q4E)
lemma q4G:Y es X 10 []:=b5 cb (G (H (G c6))) q4q (b4 (F (F (F c2))) q4F)
lemma Uo:a6 es 10:=b2 (f5 q4G)
lemma q4H:a6 1039650877 10:=b2 (V (G (F (F c8))) (a5 Uo))
lemma q4I:N 27269529625 ay 8:=V (H (F (F c8))) I4
lemma Up:N dk an 9:=V (F (I (F c8))) Bi
lemma q4J:N 64340623419 ay 9:=V (I (I (F c8))) Up
lemma Uq:N xu an 4:=V (G (I (F c8))) e8
lemma Ur:N wx an 4:=V (H (I (F c8))) y7
lemma Us:N vv an 7:=V (F (G (F c8))) O0
lemma q4K:N 255651840 ak 6:=V (I (G (F c8))) Ac
lemma pY:a4 L5 20202240 235450560 ck dw 0x238e0863 8 [] Ob ak=true:=by decide +kernel
lemma q4L:N L5 ak 8:=c1 (I (F j9)) (E (Z 4087 Qi) (E q4K (E Ad (E (Z 4087 N2) (E (Z 4087 Z0) a3))))) pY
lemma Ut:N 15445690 an 8:=V (G (G (F c8))) q4L
lemma pZ:a4 sy 10739646520 51552821250 ck dw 0x218e28a3 8 [] Oc an=true:=by decide +kernel
lemma Uu:N sy an 8:=c1 (G (F j9)) (E G7 (E M0 (E (Z 4094 L4) (E N8 (E Rk a3))))) pZ
lemma qA:a4 lc yg wj cf de 0x8638618a2925965964 10 [] Od bw=true:=by decide +kernel
lemma q4M:Y lc bw 10 []:=a9 (H (F j9)) (E (Z 3966 L4) (E (a1 (H (G (F c8))) Uq) (E (a1 (H (G (F c8))) N8) (E (a1 (H (G (F c8))) Ur) (E (a1 (H (G (F c8))) G7) (E (a1 (H (G (F c8))) M0) (E (a1 (H (G (F c8))) I1) (E (a1 (H (G (F c8))) Us) (E (a1 (H (G (F c8))) Ut) (E (a1 (H (G (F c8))) Uu) (E (a1 (F (H (F c8))) Wa) (E (a1 (F (H (F c8))) At) a3)))))))))))) qA
set_option maxHeartbeats 0 in
lemma qB:a4 lc yg wj cf cz 0x8618a2925965964 10 [cj] Oe an=true:=by decide +kernel
lemma q4N:Y lc an 10 [cj]:=a9 (F (I j9)) (E (Z 4094 L4) (E Uq (E N8 (E Ur (E G7 (E M0 (E I1 (E Us (E Ut (E Uu a3)))))))))) qB
lemma q4O:Y lc an 10 []:=b5 cj (I (H (F c8))) q4M (b4 (I (F (F b7))) q4N)
lemma q4P:N lc an 10:=f5 q4O
lemma q4Q:N 67628433470 ay 10:=V (G (H (F c8))) q4P
abbrev Fr:=f8 a7 dp Of ay
abbrev hE:=m4 a7 dp eh cg cz
abbrev qK:List d7:=[⟨0,Nat.sub 0x8e49249648e28a4 (d3 Fr),Fr⟩]
lemma qC:qK.all (hE 14)=true:=by decide +kernel
lemma q4R:Y a7 ay 14 ay:=t8 (I (I j9)) (E Be (E (Z 3583 Bl) (E (Z 3583 Aw) (E (Z 3583 q4H) (E (Z 3583 H1) (E q4I (E q4J (E Uf (E Ue (E q4Q a3)))))))))) qC
lemma P6:N fx ap 7:=V (H (H (F c8))) B6
lemma P7:N rj ap 7:=V (F (F (I c8))) I1
lemma Bs:N sj ap 7:=V (I (F (I c8))) Ad
lemma Bt:N mi ap 9:=V (G (F (I c8))) Bi
lemma Bu:N fs ap 7:=V (H (F (I c8))) G8
lemma q4S:N 13847808 ap 5:=V (F (I (I c8))) Tg
lemma q4T:N 9853248 ap 5:=V (I (I (I c8))) Az
lemma q4U:N pt ap 7:=V (G (I (I c8))) W6
lemma q4V:N gi ap 8:=V (H (I (I c8))) P3
lemma q4W:N ri ap 8:=V (F (G (I c8))) P3
lemma qD:a4 py 2148943104 56921503936 ct da 0x218629249228618a2 10 [] Og ap=true:=by decide +kernel
lemma Bv:N py ap 10:=c1 (G (I j9)) (E Bu (E P6 (E Rm (E Ud (E P7 (E Az (E q4S (E q4T (E q4U (E q4V (E q4W a3))))))))))) qD
lemma q4X:N pt bc 8:=V (I (G (I c8))) G4
lemma qE:a4 dy jk ju dc gz aa0 12 [] Oh bc=true:=by decide +kernel
lemma q4Y:Y dy bc 12 []:=a9 (H (I j9)) (E (a1 (H (G (I c0))) q7) (E (a1 (H (G (I c0))) D9) (E (a1 (H (G (I c0))) P2) (E (a1 (H (G (I c0))) y6) (E (a1 (H (G (I c0))) J0) (E (a1 (H (G (I c0))) P6) (E (a1 (H (G (I c0))) P7) (E (a1 (H (G (I c0))) Bs) (E (a1 (H (G (I c0))) Bt) (E (a1 (H (G (I c0))) Bv) (E (a1 (G (H (G c0))) t4) (E (a1 (G (H (G c0))) O3) (E (a1 (G (H (G c0))) O2) (E q4X a3)))))))))))))) qE
lemma Uv:N oa ap 4:=V (G (G (I c8))) D9
lemma Uw:N wk ap 10:=V (H (G (I c8))) J0
lemma Ux:N 183040 aw 4:=V (F (H (I c8))) X3
lemma q4Z:N pt bp 8:=V (I (H (I c8))) M1
lemma qF:a4 dy jk ju dc gz aa1 12 [cl] Oi bp=true:=by decide +kernel
lemma q50:Y dy bp 12 [cl]:=a9 (F (G j9)) (E (a1 (I (F (G b9))) q7) (E (a1 (I (F (G b9))) P2) (E (a1 (I (F (G b9))) y6) (E (a1 (I (F (G b9))) Bj) (E (a1 (I (F (G b9))) Uv) (E (a1 (I (F (G b9))) P6) (E (a1 (I (F (G b9))) Bu) (E (a1 (I (F (G b9))) Bs) (E (a1 (I (F (G b9))) Uw) (E (a1 (I (F (G b9))) Bv) (E (a1 (G (F (G b9))) Tb) (E (a1 (G (F (G b9))) Ux) (E (a1 (G (F (G b9))) X3) (E q4Z a3)))))))))))))) qF
lemma qG:a4 dy jk ju dc dw 0x238e2922 12 [4032,cl] Oj br=true:=by decide +kernel
lemma q51:Y dy br 12 [4032,cl]:=a9 (I (G j9)) (E (a1 (F (G (G b9))) q7) (E (a1 (F (G (G b9))) P7) (E (a1 (F (G (G b9))) Bt) (E (a1 (H (I (G b9))) L7) (E (a1 (H (I (G b9))) v8) a3))))) qG
lemma q52:N rn ap 4:=V (G (H (I c8))) D9
abbrev gV:=f8 dy jk Ok ap
abbrev hH:=m4 dy jk ju dc fa
abbrev V6:=j2 dc fa zg 12 [4032,cl,ci] dy gV
abbrev V0:=V6.flatMap (fun s=>j3 dy dc fa 11 (true,s))
abbrev U4:=x3 dy jk ju dc fa 11
set_option maxHeartbeats 0 in
lemma cA:(V0.take 18).all (U4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cB:(V0.drop 18).all (U4)=true:=by decide +kernel
lemma dH:V0.all (U4)=true:=z4 cA cB
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qH:V6.all (hH 12)=true:=z5 dy jk ju dc fa 9 V6 (by decide +kernel) dH
lemma q53:Y dy ap 12 [4032,cl,ci]:=a9 (G (G j9)) (E q7 (E D9 (E P2 (E y6 (E J0 (E Bj (E q52 (E Uv (E P6 (E Bu (E P7 (E Bs (E Bt (E Uw (E Bv a3))))))))))))))) qH
lemma q54:Y dy ap 12 [4032,cl]:=b5 ci (G (H (G b9))) q51 (b4 (H (H (I c8))) q53)
lemma dM:Y dy ap 12 [cl]:=b5 4032 (F (F (H b9))) q50 (b4 (F (F (G c8))) q54)
lemma dN:Y dy ap 12 []:=b5 cl (F (H (G b9))) q4Y (b4 (I (H (H c4))) dM)
lemma F5:N dy ap 12:=f5 dN
lemma dO:Y a7 br 14 br:=e5 e3 e6 (I (F (G c8))) (a1 (F (G (G b9))) F5)
lemma dP:Y a7 bu 14 bu:=e5 e3 e6 (G (F (G c8))) (a1 (H (F (G c8))) I3)
lemma dQ:Y a7 bc 14 bc:=e5 e3 e6 (F (I (G c8))) (a1 (H (G (I c0))) F5)
lemma dR:Y a7 bn 14 bn:=e5 e3 e6 (I (I (G c8))) (a1 (G (H (F c4))) F5)
lemma dS:Y a7 bp 14 bp:=e5 e3 e6 (G (I (G c8))) (a1 (I (F (G b9))) F5)
lemma dT:Y a7 bq 14 bq:=e5 e3 e6 (H (I (G c8))) P1
lemma dU:Y a7 ap 14 ap:=e5 e3 e6 (F (G (G c8))) F5
lemma dV:Y a7 (B 3935) 14 (B 3935):=e5 e3 e6 (I (G (G c8))) (a1 (G (G (G c8))) J6)
lemma dW:Y a7 bs 14 bs:=e5 e3 e6 (H (G (G c8))) R0
lemma dX:Y a7 bk 14 bk:=e5 e3 e6 (F (H (G c8))) (a1 (H (H (G b3))) J6)
lemma U6:N s6 aq 11:=V (I (H (G c8))) Q8
lemma dY:Y a7 bz 14 bz:=e5 e3 e6 (G (H (G c8))) (a1 (F (F (I c4))) U6)
lemma dZ:Y a7 bx 14 bx:=e5 e3 e6 (H (H (G c8))) (a1 (G (G (G c7))) J6)
lemma eA:Y a7 bw 14 bw:=e5 e3 e6 (F (F (H c8))) (a1 (F (H (F c8))) J6)
lemma eB:Y a7 aq 14 aq:=e5 e3 e6 (I (F (H c8))) U6
lemma eC:N ms (B 3999) 10:=V (G (F (H c8))) R0
lemma eD:Y a7 (B 3999) 14 (B 3999):=e5 e3 e6 (H (F (H c8))) eC
lemma eE:Y a7 (B 4015) 14 (B 4015):=e5 e3 e6 (F (I (H c8))) (a1 (I (I (H c8))) I3)
lemma eF:N gh aN 10:=V (G (I (H c8))) Ap
lemma eG:Y a7 aN 14 aN:=e5 e3 e6 (H (I (H c8))) eF
lemma eH:N dk bt 10:=V (F (G (H c8))) R0
lemma eI:Y a7 bt 14 bt:=e5 e3 e6 (I (G (H c8))) eH
lemma eJ:Y a7 bL 14 bL:=e5 e3 e6 (G (G (H c8))) W2
lemma eK:Y a7 bR 14 bR:=e5 e3 e6 (H (G (H c8))) Pb
lemma eL:N 688036457 aF 8:=V (F (H (H c8))) At
lemma eM:N 42530245095 aF 9:=V (I (H (H c8))) Vz
lemma cN:a4 sd 288636956 239710211 cf 32 32 10 [] Er au=true:=by decide +kernel
lemma eN:N sd au 10:=c1 (H (G j9)) (E Tz a3) cN
lemma eO:N sd aF 10:=V (G (H (H c8))) eN
lemma gM:N 51254397935 aF 11:=V (H (H (H c8))) U6
lemma eP:Y a7 aF 14 aF:=Ws (F (H j9)) (E (Z 4031 I8) (E Bg (E eL (E eM (E eO (E (Z 4031 N9) (E gM a3))))))) q55
lemma eQ:Y a7 al 14 al:=e5 e3 e6 (g3 (F (F f4))) Q8
lemma eR:Y a7 ar 14 ar:=e5 e3 e6 (g4 (F (F f4))) I3
lemma eS:N ty ak 9:=V (g3 (I (F f4))) Bh
lemma cO:a4 ek li jz ct 32 34 10 [] Et bf=true:=by decide +kernel
lemma eT:Y ek bf 10 []:=a9 (I (H j9)) (E Qm a3) cO
lemma eU:N 630610240 aN 8:=V (g4 (I (F f4))) M4
lemma cP:a4 ek li jz ct 32 33 10 [cb] Eu aN=true:=by decide +kernel
lemma eV:Y ek aN 10 [cb]:=a9 (G (H j9)) (E eU a3) cP
lemma eW:N 203840 au 4:=V (g3 (G (F f4))) G2
lemma eX:N mf aw 7:=V (g4 (G (F f4))) I9
lemma eY:N pp ay 7:=V (g3 (H (F f4))) I1
lemma eZ:N 956538432 au 7:=V (g4 (H (F f4))) eY
lemma fA:N 51539807232 aw 4:=V (g3 (F (I f4))) D4
lemma fB:N rm au 4:=V (g4 (F (I f4))) G5
lemma cQ:a4 vs 8875279872 53284542528 dd dj 0x249218648e28e3 9 [] Ev bi=true:=by decide +kernel
lemma fC:N vs bi 9:=c1 (H (H j9)) (E (Z 3069 N5) (E (Z 3069 Su) (E Sa (E (a1 (H (F (I b3))) Ta) (E (a1 (I (I (I c0))) eW) (E (a1 (H (F (I b3))) eX) (E (a1 (I (I (I c0))) eZ) (E (a1 (H (F (I b3))) fA) (E (a1 (I (I (I c0))) fB) a3))))))))) cQ
lemma fD:N ot bc 9:=V (g3 (I (I f4))) fC
lemma cR:a4 ek li jz ct 32 32 10 [ce,cb] Ew bc=true:=by decide +kernel
lemma fE:Y ek bc 10 [ce,cb]:=a9 (g3 (F v7)) (E fD a3) cR
lemma fF:N wv bk 7:=V (g4 (I (I f4))) Wb
lemma cS:a4 ek li jz ct 32 34 10 [ce,ch,cb] Ex bk=true:=by decide +kernel
lemma fG:Y ek bk 10 [ce,ch,cb]:=a9 (g4 (F v7)) (E fF a3) cS
lemma fH:N ri ak 8:=V (g3 (G (I f4))) Ti
lemma gI:a6 630458688 4:=b2 (V (g4 (G (I f4))) (a5 H0))
set_option maxHeartbeats 0 in
lemma cT:a4 ek li jz ct da 0x258628a49659658e4 10 [ce,cj,ch,cb] Ey ak=true:=by decide +kernel
lemma fI:Y ek ak 10 [ce,cj,ch,cb]:=a9 (g3 (I v7)) (E (Z 4087 C2) (E (Z 4087 Rf) (E O2 (E C7 (E Th (E s1 (E (Z 4087 V8) (E Y0 (E G8 (E fH (E (Z 4087 gI) a3))))))))))) cT
lemma fJ:Y ek ak 10 [ce,ch,cb]:=b5 cj (I (H (H b6))) fG (b4 (g3 (H (I f4))) fI)
lemma fK:Y ek ak 10 [ce,cb]:=b5 ch (I (F (G c5))) fE (b4 (I (H (G c6))) fJ)
lemma fL:Y ek ak 10 [cb]:=b5 ce (H (H (I b6))) eV (b4 (I (I (H b7))) fK)
lemma fM:Y ek ak 10 []:=b5 cb (H (H (H b6))) eT (b4 (F (F (F c2))) fL)
lemma Fi:N ek ak 10:=f5 fM
lemma fN:N 42540468711 ak 10:=V (g3 (g4 (H (I f4)))) Fi
abbrev Em:=f8 a7 dp Ez ak
abbrev cH:=m4 a7 dp eh cg cz
abbrev dI:List d7:=[⟨0,Nat.sub 0x8e4924924924923 (d3 Em),Em⟩]
lemma cU:dI.all (cH 14)=true:=by decide +kernel
lemma fO:Y a7 ak 14 ak:=t8 (g4 (I v7)) (E Bk (E (Z 4087 y1) (E Sl (E Bh (E (Z 4087 Ak) (E Qe (E O8 (E Sf (E eS (E fN a3)))))))))) cU
lemma fP:N 63265546240 ao 9:=V (g4 (g4 (H (I f4)))) Cd
lemma fQ:N 46892497600 ao 9:=V (g3 (F (G f4))) Cd
abbrev En:=f8 a7 dp Fa ao
abbrev cI:=m4 a7 dp eh cg er
abbrev dJ:List d7:=[⟨0,Nat.sub aa5 (d3 En),En⟩]
lemma cV:dJ.all (cI 14)=true:=by decide +kernel
lemma fR:Y a7 ao 14 ao:=t8 (g3 (G v7)) (E L8 (E (Z 4091 y1) (E Z3 (E (Z 4091 Bf) (E Au (E (Z 4091 I6) (E (Z 4091 I8) (E Al (E (Z 4091 O1) (E Vw (E fP (E fQ (E (Z 4091 w1) a3))))))))))))) cV
lemma Fj:N vw aw 10:=V (g4 (F (G f4))) Bk
lemma fS:N 64340868800 aw 10:=V (g3 (I (G f4))) Fj
lemma fT:N 23997187456 aw 7:=V (g4 (I (G f4))) Ah
lemma fU:N jp aw 7:=V (g3 (G (G f4))) G8
lemma Fk:N dn aw 9:=V (g4 (G (G f4))) Ub
lemma fV:N ty aw 9:=V (g3 (H (G f4))) Fk
abbrev Eo:=f8 a7 dp Fb aw
abbrev cJ:=m4 a7 dp eh cg en
abbrev dK:List d7:=[⟨0,Nat.sub ym (d3 Eo),Eo⟩]
set_option maxHeartbeats 0 in
lemma cW:dK.all (cJ 14)=true:=by decide +kernel
lemma fW:Y a7 aw 14 aw:=t8 (g4 (G v7)) (E Qf (E (Z 4093 I8) (E (Z 4093 M7) (E (Z 4093 Uo) (E Bb (E Un (E Ag (E (Z 4093 I6) (E (Z 4093 Bl) (E fS (E Fj (E Sm (E fT (E fU (E fV (E Fk (E Ux a3))))))))))))))))) cW
lemma Fl:N zn an 7:=V (g3 (g4 (H (G f4)))) Sz
lemma fX:N 954207800 an 7:=V (g4 (g4 (H (G f4)))) Fl
lemma fY:N 55616683251 an 10:=V (g3 (F (H f4))) Fi
abbrev Ep:=f8 a7 dp Fc an
abbrev cK:=m4 a7 dp eh cg er
abbrev dL:List d7:=[⟨0,Nat.sub aa6 (d3 Ep),Ep⟩]
set_option maxHeartbeats 0 in
lemma cX:dL.all (cK 14)=true:=by decide +kernel
lemma fZ:Y a7 an 14 an:=t8 (g3 (H v7)) (E (Z 4094 Ak) (E O4 (E Rl (E (Z 4094 N9) (E (Z 4094 I6) (E G6 (E fX (E Af (E Up (E Ua (E fY (E P3 (E Fl a3))))))))))))) cX
lemma Fm:a6 gh 8:=b2 (V (g4 (F (H f4))) (a5 Bq))
lemma gA:a6 se 8:=b2 (V (g3 (I (H f4))) (a5 Fm))
lemma gB:a6 1056694334 9:=b2 (V (g4 (I (H f4))) (a5 O1))
lemma gC:a6 33294250015 10:=b2 (V (g3 (G (H f4))) (a5 Bf))
lemma Fn:a6 wm 8:=b2 (V (g4 (G (H f4))) (a5 O5))
lemma Fo:a6 xw 8:=b2 (V (g3 (H (H f4))) (a5 Fn))
lemma gD:a6 55616679987 8:=b2 (V (g3 (g4 (H (H f4)))) (a5 Fo))
lemma gE:a6 23991418902 5:=b2 (V (g4 (g4 (H (H f4)))) (a5 C2))
abbrev Eq:=f8 a7 dp Fd (B 4095)
abbrev cL:=m4 a7 dp eh cg cw
abbrev U5:List d7:=[⟨0,Nat.sub mb (d3 Eq),Eq⟩]
abbrev n2:=U5.flatMap (fun s=>j3 a7 cg cw 13 (true,s))
abbrev p7:=x3 a7 dp eh cg cw 13
abbrev T7:=x3 a7 dp eh cg cw 12
set_option maxHeartbeats 0 in
lemma aT:(n2.take 6).all (p7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aU:((n2.drop 6).take 1).all (p7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aV:((n2.drop 7).take 5).all (p7)=true:=by decide +kernel
abbrev T2:=((n2.drop 12).take 1).flatMap (j3 a7 cg cw 12)
set_option maxHeartbeats 0 in
lemma Yy:(T2.take 10).all (T7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yz:(T2.drop 10).all (T7)=true:=by decide +kernel
lemma Zi:T2.all (T7)=true:=z4 Yy Yz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aW:((n2.drop 12).take 1).all (p7)=true:=Co a7 dp eh cg cw 10 ((n2.drop 12).take 1) (by decide +kernel) Zi
set_option maxHeartbeats 0 in
lemma aX:((n2.drop 13).take 2).all (p7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aY:((n2.drop 15).take 5).all (p7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aZ:((n2.drop 20).take 4).all (p7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bA:((n2.drop 24).take 1).all (p7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bB:((n2.drop 25).take 3).all (p7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bC:(n2.drop 28).all (p7)=true:=by decide +kernel
lemma cD:n2.all (p7)=true:=z4 aT (n7 aU (n7 aV (n7 aW (n7 aX (n7 aY (n7 aZ (n7 bA (n7 bB bC))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cY:U5.all (cL 14)=true:=z5 a7 dp eh cg cw 11 U5 (by decide +kernel) cD
lemma gH:Y a7 (B 4095) 14 (B 4095):=t8 (g4 (H v7)) (E (Z 4095 Um) (E (Z 4095 Fm) (E (Z 4095 gA) (E (Z 4095 Sr) (E (Z 4095 N9) (E (Z 4095 gB) (E (Z 4095 O1) (E (Z 4095 y1) (E (Z 4095 H1) (E (Z 4095 I6) (E (Z 4095 Bl) (E (Z 4095 Ug) (E (Z 4095 gC) (E (Z 4095 I8) (E (Z 4095 Z1) (E (Z 4095 Aw) (E (Z 4095 I2) (E (Z 4095 Br) (E (Z 4095 C3) (E (Z 4095 Bq) (E (Z 4095 Fo) (E (Z 4095 Ss) (E (Z 4095 M8) (E (Z 4095 Fn) (E (Z 4095 gD) (E (Z 4095 Bo) (E (Z 4095 Rv) (E (Z 4095 Sp) (E (Z 4095 So) (E (Z 4095 O5) (E (Z 4095 O6) (E (Z 4095 q5) (E (Z 4095 m5) (E (Z 4095 y3) (E (Z 4095 L3) (E (Z 4095 Bn) (E (Z 4095 P5) (E (Z 4095 Uc) (E (Z 4095 Aa) (E (Z 4095 gE) (E (Z 4095 M3) (E (Z 4095 C5) (E (Z 4095 y5) a3))))))))))))))))))))))))))))))))))))))))))) cY
abbrev Zu:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zy:a2 a7 d8 eh cg 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yv:(j2 cg 0 0 14 [] a7 (f8 a7 d8 [] X)).all (fun s=>Zu.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Za:a6 a7 14:=Yx Zy e3 Yv (E q5W (E q62 (E qP (E rM (E rO (E sN (E yQ (E yR (E zH (E zJ (E zK (E zS (E zU (E q3h (E q3j (E q3k (E q3r (E q3s (E q3u (E q3w (E q4R (E dO (E dP (E dQ (E dR (E dS (E dT (E dU (E dV (E dW (E dX (E dY (E dZ (E eA (E eB (E eD (E eE (E eG (E eI (E eJ (E eK (E eP (E eQ (E eR (E fO (E fR (E fW (E fZ (E gH a3)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,T9 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(11026188092:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,f9 a7 (Bw a7) (d6 t0 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp aA i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:d6 t0 i=0
      . exact Or.inl hx0
      . by_cases hx1:d6 t0 i=a7
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Zf Eg (Nat.le_of_not_lt h))
 have hfin:d6 (F3 C.gates t0) C.output=d8:=by
  rw [← Zz,d6,Zl,List.map_map]
  congr 1;unfold t0;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=E8 (nu2:=1) (Zm C.gates hF E4.1 E4.2.1 12 t0 (Bw a7) Eg bK hinv C.output hfin) hs (by rw [Wn];exact hN)
 rw [← E4.2.2] at hb
 exact Za hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem cM (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (11026188092:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124990__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def U0:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[5,6]⟩,⟨.or,[2,11]⟩,⟨.or,[12,13]⟩,⟨.or,[10,12]⟩,⟨.or,[3,9]⟩,⟨.and,[14,16]⟩,⟨.or,[3,14]⟩,⟨.or,[4,17]⟩,⟨.or,[1,15]⟩,⟨.or,[7,19]⟩,⟨.and,[18,20]⟩,⟨.or,[21,22]⟩,⟨.not,[23]⟩,⟨.and,[15,21]⟩,⟨.or,[24,25]⟩],26⟩
theorem cG:PEqualNP.MetaComplexity.FanInTwo U0:=by
 intro g hg
 simp only [U0,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124990__k15_aux
open PEqualNP.Outside.V_meta_124990__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124990__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11026188092 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11026188092 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨U0, cG, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => cM C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
