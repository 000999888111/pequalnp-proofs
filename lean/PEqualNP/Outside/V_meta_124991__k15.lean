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
namespace PEqualNP.Outside.V_meta_124991__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def f6:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>f6 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,f6 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,f6 k (nu - 1) (insert z av))
def h7:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>h7 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,h7 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,h7 u (un - 1) (insert z av0) av)
def Ch (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def l4 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Ch bop uop isU A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def f2:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (l4 bop uop false s z s'/\f2 nu zs s') \/
   (0 < nu/\l4 bop uop true s z s'/\f2 (nu - 1) zs s')
variable {bop uop goal}
theorem w4 {k nu1 nu2:ℕ} {av:Finset α} (h:f6 bop uop goal k nu1 av) (hle:nu1 ≤ nu2) :
  f6 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hle)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail hle⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem K0 {k n nu1 nu2:ℕ} {av:Finset α} (h:f6 bop uop goal k nu1 av)
  (hle:k ≤ n) (hnu:nu1 ≤ nu2):f6 bop uop goal n nu2 av:=by
 have h1:f6 bop uop goal k nu2 av:=w4 h hnu
 induction hle with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem z3 {k nu:ℕ} {av1 av2:Finset α} (h:f6 bop uop goal k nu av1) (hsub:av1 ⊆ av2) :
  f6 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem P8 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:h7 bop uop u un av0 av1) (hsub:av2 ⊆ av1):h7 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,a,ha,z,hz,ih tail⟩)
theorem Bg {u un m mn:ℕ} {av0 av:Finset α}
  (hr:h7 bop uop u un av0 av) (hb:f6 bop uop goal m mn av) :
  f6 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using w4 (z3 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
  . have hsub:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,hsub ▸ ih tail⟩)
theorem At {u un:ℕ} {av0 av:Finset α} (h:h7 bop uop u un av0 av) :
 h7 bop uop (u+1) un av0 av:=Or.inl h
theorem Av {u un:ℕ} {av0 av:Finset α} (h:h7 bop uop u un av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  h7 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hpos,x,hx,w,hw,ih tail⟩)
theorem Aw {u un:ℕ} {av0 av:Finset α} (h:h7 bop uop u un av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  h7 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . have heq:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [heq] using ih tail⟩)
theorem Ar {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:h7 bop uop u un av0 s) (hs:l4 bop uop isU s z s') :
  h7 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases hok with ⟨a,b,hab,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using P8 (Av hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 | true =>
  rcases hok with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
  simpa using P8 (Aw hr ha hz) (Finset.insert_subset_insert z hsub)
theorem As {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:f2 bop uop goal nu1 zs s) (hle:nu1 ≤ nu2) :
  f2 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
  . exact ⟨s',Or.inl ⟨hst,ih htl hle⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,hst,ih htl (by omega)⟩⟩
theorem Bd {k nu:ℕ} {av:Finset α} (h:f6 bop uop goal k nu av) :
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
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,As htr (by omega)⟩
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
theorem Am {nu:ℕ} {zs:List α} {s:Finset α} (h:f2 bop uop goal nu zs s) :
  f6 bop uop goal zs.length nu s:=by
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
theorem m0 {nu:ℕ} {zs:List α} {s:Finset α} (h:f2 bop uop goal nu zs s) :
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
theorem Rm (D:α->Prop) (hd:D goal)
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
theorem Rn (D:α->Prop) (hd:D goal)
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
theorem Q0 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:f2 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,hout,rfl,rfl⟩,htl⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,hout,rfl,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
    have ht:=m0 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
    have ht:=m0 htl;rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le ({a}:Finset α) rest
    simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def E5 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,Ch bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def h9:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (E5 bop uop false ls s z s'/\h9 nu z zs s') \/
   (0 < nu/\E5 bop uop true ls s z s'/\h9 (nu - 1) z zs s')
variable {bop uop goal}
theorem j3 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:h9 bop uop goal nu ls zs s) :
  f2 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hpos,⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
  . exact ⟨s',Or.inr ⟨hpos,⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩⟩
theorem Rs {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:h9 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  h9 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,hok,hpc,hout,hs,rfl⟩,htl⟩ | ⟨_,⟨A,rest,hok,_,hout,hs,rfl⟩,htl⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=m0 (j3 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,b,hab,rfl,hz⟩
    have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest
    have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];rw [hs] at hc;simp only [List.length_cons] at hc;omega
    exact ⟨insert z rest,Or.inl ⟨⟨{a,b},rest,⟨a,b,hab,rfl,hz⟩,hpc,hout,hs,rfl⟩,ih htl hcard'⟩⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have ht:=m0 (j3 htl);rw [Finset.card_insert_of_notMem hzr] at ht
    rcases hok with ⟨a,rfl,_⟩
    have hu:=Finset.card_union_le ({a}:Finset ℕ) rest
    rw [hs] at hc;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
lemma Ss {isU1 isU2:Bool} {s0 s1 d2:Finset ℕ} {z1 z2:ℕ}
  (h1:l4 bop uop isU1 s0 z1 s1) (h2:l4 bop uop isU2 s1 z2 d2)
  (hnot:¬ E5 bop uop isU2 z1 s1 z2 d2) :
  (∃ s' ⊆ s0,l4 bop uop isU1 s' z1 d2) \/
  (z2 < z1/\∃ sm,l4 bop uop isU2 s0 z2 sm/\l4 bop uop isU1 sm z1 d2):=by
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
def A4:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\A4 xs ys)
 | _,_=>False
lemma Rr (pfx:List ℕ) {xs ys:List ℕ} (h:A4 xs ys) :
  A4 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Td:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ A4 ys xs:=by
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
def m4 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (l4 bop uop false s0 z sm/\m4 bop uop un zs sm s) \/
   (0 < un/\l4 bop uop true s0 z sm/\m4 bop uop (un - 1) zs sm s)
lemma Sc {u1 u2:ℕ} {p q:List ℕ} {s0 s1 d2:Finset ℕ}
  (h1:m4 bop uop u1 p s0 s1) (h2:m4 bop uop u2 q s1 d2) :
  m4 bop uop (u1+u2) (p++q) s0 d2:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Su {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 d2:Finset ℕ} {z:ℕ}
  (h1:m4 bop uop un p s0 s1) (h2:l4 bop uop isU s1 z d2) :
  m4 bop uop (un+isU.toNat) (p++[z]) s0 d2:=by
 apply Sc h1
 cases isU with
 | false=>exact ⟨d2,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨d2,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Rg {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:m4 bop uop u1 p s0 s1) (h2:f2 bop uop goal u2 q s1) :
  f2 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,htr⟩ | ⟨hpos,hs,htr⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih htr⟩⟩
  . have heq:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,heq ▸ ih htr⟩⟩
lemma Ro {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:m4 bop uop un p s0 s) :
  h7 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 d2:Finset ℕ),
   h7 bop uop u un0 av0 s1->m4 bop uop un1 p s1 d2 ->
   h7 bop uop (u+p.length) (un0+un1) av0 d2:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 d2 hr htr
   rcases htr with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 d2 hr htr
   rcases htr with ⟨sm,⟨hst,htl⟩ | ⟨hpos,hst,htl⟩⟩
   . have hr':=Ar hr hst
     have res:=ih (u+1) un0 un1 sm d2 (by simpa using hr') htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Ar hr hst
     have res:=ih (u+1) (un0+1) (un1 - 1) sm d2 (by simpa using hr') htl
     have heq:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [heq] at res
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s hsub h
lemma Ri:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  m4 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\m4 bop uop u_prev L s_cur s_prev/\l4 bop uop isU1 s_prev z1 s:=by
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
lemma Sa {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ f2 bop uop goal nu_tot zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,f2 bop uop goal nu_tot ys s')->¬ A4 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx ≤ nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   m4 bop uop un_pfx pfx s0 s ->
   f2 bop uop goal nu_sfx sfx s ->
   h9 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum heq_full hlen hreach htr
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl ≤ nu_sfx ->
    l4 bop uop isU2 s z2 s_next ->
    f2 bop uop goal nu_tl sfx s_next ->
    E5 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    h9 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 hst2 htr_tl
   have hpor2:E5 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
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
      Ri prev_rev.reverse un_pfx z1 s0 s (hp ▸ hreach)
     rcases Ss hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:h7 bop uop prev_rev.reverse.length u_prev av0 s' :=
        P8 (Ro hs0 hr_prev) hs'sub
       have htr_short:f2 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨hst_short,by simpa using htr_tl⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,hst_short,by simpa using htr_tl⟩⟩
       have hb_tl:f6 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using Am htr_short
       have hb_all:f6 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        w4 (Bg hr_av hb_tl) (by omega)
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=Bd hb_all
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
        As (Rg hr_prev htr_tail) (by omega)
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:A4 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Rr prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':m4 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Su hreach hst2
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
theorem Sw {k nu:ℕ} {av0:Finset ℕ} (h:f6 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length ≤ k/\∃ s ⊆ av0,h9 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=Bd h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,f2 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t ≤ k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,f2 bop uop goal nu zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ f2 bop uop goal nu zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Td t (fun xs=>∃ s ⊆ av0,f2 bop uop goal nu xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Sa hs hmin_len hlex_min zs [] 0 nu s (by omega) rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end Por
section Lists
theorem Uj {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem Ur {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem w1 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Uj L f c h1 h2
theorem h5 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Ur L f s c h1 h2
theorem a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Ul {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem J4 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Bx {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma e9 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma e5 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma o1 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem e7 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def c0 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma K3 (x l:ℕ):c0 x l=(x/64^l) % 64:=by
 unfold c0
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma m2 (x:ℕ):c0 x 0=x % 64:=by rw [K3];simp
lemma m1 (x l:ℕ):c0 x (l+1)=c0 (x/64) l:=by
 rw [K3,K3,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma t8 (x y l:ℕ):c0 (x&&&y) l=c0 x l&&&c0 y l:=by
 unfold c0
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma E7 (x y l:ℕ):c0 (x|||y) l=c0 x l|||c0 y l:=by
 unfold c0
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Aq:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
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
  have h0:x % 64+y % 64 < 64:=by simpa [m2] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,c0 (x/64) l+c0 (y/64) l < 64:=fun l hl=>by
   simpa [m1] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [m2,m2,m2,hmod]
    | succ l=>rw [m1,m1,m1,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma i9:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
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
  have h0:y % 64 ≤ x % 64:=by simpa [m2] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,c0 (y/64) l ≤ c0 (x/64) l:=fun l hl=>by
   simpa [m1] using hle (l+1) (Nat.succ_lt_succ hl)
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
     have hhd:b % 64 ≤ a % 64:=by simpa [m2] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [m1] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [m2,m2,m2,hmod]
  | succ l=>rw [m1,m1,m1,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def f8:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f8 L
def g4 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*g4 K rest
lemma t6:∀ (L x:ℕ),x < 64^L ->
  (x&&&f8 L=f8 L<->∀ l < L,32 ≤ c0 x l):=by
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
    | zero=>rw [m2];exact h0
    | succ l=>rw [m1];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [m2] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [m1] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma J5 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K ≤ 30) (hLb:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 19+K) :
  g4 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,c0 (g4 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [g4],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold g4
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [m2];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [m1]
     have hdiv:((32+K - p.2)+64*g4 K rest)/64=g4 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma D9 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma R7 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u|||v) ≤ 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma R2 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u&&&v) ≤ 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Tj {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Sl {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Sv {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Tk {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u|||x)|||(v&&&y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Tm {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u&&&x)|||(v|||y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma w5 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def d1 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d5 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f4 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Bv (M a b:ℕ):d1 M a b=d1 M b a:=by
 simp [d1,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma m3 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma n0 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma E6 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma t9 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Ax {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:f4 M' av (a&&&M')) (hb:f4 M' av (b&&&M'))
  (hz:z ∈ d1 M a b) :
  f4 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ d1 M' a' b'):=by
 simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [m3] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,m3];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [n0] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,t9 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,t9 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Ay {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:f4 M' av (a&&&M')) (hz:z ∈ d5 M a) :
  f4 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d5 M' a'):=by
 simp only [d5,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [E6 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def d4 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma n5 (M' w:ℕ):d4 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold d4;simp
theorem Al {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   f2 (d1 M) (d5 M) target nu zs s ->
   (∀ w ∈ s,f4 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>d4 M' w=true)).card ≤ zs.length /\
    f6 (d1 M') (d5 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av htr hinv
  change s={target} at htr;subst htr
  have hnf:d4 M' target=false:=by
   cases h:d4 M' target
   . rfl
   . rcases (n5 M' target).mp h with h0 | h1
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
    have hinv_rest:∀ w ∈ rest,f4 M' av (w&&&M'):=fun w hw =>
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
     rw [n5] at hfa hfb ⊢
     simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [m3]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [n0]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:d4 M' a=true\/d4 M' b=true\/d4 M' z=true
    . have hz_in:f4 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (n5 M' a).mp hfa with h0 | h1
         . simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [m3,h0];left;simp
           . rw [n0,h0,Nat.zero_or];exact hb_inv
         . simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [m3,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [n0,h1,Nat.or_comm,t9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (n5 M' b).mp hfb with h0 | h1
         . simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [m3,h0];left;simp
           . rw [n0,h0,Nat.or_zero];exact ha_inv
         . simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [m3,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [n0,h1,t9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (n5 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,f4 M' av (w&&&M'):=fun w hw =>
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
      rcases Ax av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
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
    have hflat_eq:d4 M' z=d4 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,n5,n5,E6 hsub]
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
    . have hz_in:f4 M' av (z&&&M'):=by
       rcases (n5 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,f4 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,w4 hb' (by omega)⟩
    . rcases Ay hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,f4 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,w4 hb' (by omega)⟩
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
def p4:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*p4 l
theorem Q9 (l:List Bool) (i:ℕ):(p4 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [p4]
 | cons b l ih =>
  cases i with
  | zero=>simp only [p4,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [p4];cases b
   . simp
   . simp;omega
lemma L1 (w p:ℕ):Nat.beq (Nat.land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [Bool.not_false,beq_iff_eq];apply Nat.eq_of_testBit_eq;intro k
   rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [Bool.not_true,beq_eq_false_iff_ne];intro h0
   have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def l7 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (Nat.beq (Nat.land w (Nat.pow 2 pq.1)) 0)) pairs
def l6 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (Nat.beq (Nat.land w (Nat.pow 2 pq.2)) 0)) pairs
lemma Yj (pairs:List (ℕ×ℕ)) (w:ℕ):l7 pairs w=p4 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (l7 tl w))) (Nat.mul 2 (l7 tl w)) (Nat.beq (Nat.land w (Nat.pow 2 pq.1)) 0)=_
  rw [L1,ih,List.map_cons,p4];cases w.testBit pq.1 <;> simp
lemma Yi (pairs:List (ℕ×ℕ)) (w:ℕ):l6 pairs w=p4 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (l6 tl w))) (Nat.mul 2 (l6 tl w)) (Nat.beq (Nat.land w (Nat.pow 2 pq.2)) 0)=_
  rw [L1,ih,List.map_cons,p4];cases w.testBit pq.2 <;> simp
lemma Bh {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma m9 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (l7 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [Yj,Q9,Bh]
lemma m8 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (l6 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [Yi,Q9,Bh]
lemma Uz (pairs:List (ℕ×ℕ)) (a b:ℕ):l7 pairs (a&&&b)=l7 pairs a&&&l7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,m9,m9,m9]
 split_ifs <;> simp
lemma Vv (pairs:List (ℕ×ℕ)) (a b:ℕ):l7 pairs (a|||b)=l7 pairs a|||l7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,m9,m9,m9]
 split_ifs <;> simp
lemma Ux (pairs:List (ℕ×ℕ)) (a b:ℕ):l6 pairs (a&&&b)=l6 pairs a&&&l6 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,m8,m8,m8]
 split_ifs <;> simp
lemma Vm (pairs:List (ℕ×ℕ)) (a b:ℕ):l6 pairs (a|||b)=l6 pairs a|||l6 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,m8,m8,m8]
 split_ifs <;> simp
lemma Va {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  l7 pairs (M^^^a)=(2^pairs.length - 1)^^^l7 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,m9,m9]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Uy {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  l6 pairs (M^^^a)=(2^pairs.length - 1)^^^l6 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,m8,m8]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def E8 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def R3 (pq:ℕ×ℕ):Bool :=
 Nat.beq (pq.1/6) (pq.2/6)||Nat.beq (pq.1 % 6) (pq.2 % 6)
def n7 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>R3 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!R3 (p,q)).map fun q=>(p,q))
lemma Q3 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ n7 M target cells<->pq ∈ E8 M target cells:=by
 simp only [n7,E8,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter]
 constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:R3 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Q7 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ n7 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 rw [Q3] at hpq
 simp only [E8,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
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
def a9 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def t4 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem g2 (n:ℕ) (f:ℕ->Bool):a9 n f=f n:=by cases n <;> rfl
theorem K9 {α:Type} (n:ℕ) (f:ℕ->α):t4 n f=f n:=by cases n <;> rfl
def e4 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem i2 (x y:Bool):e4 x y=(x||y):=by cases x <;> rfl
def f5 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  true
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Nat.beq ls 0)
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  (Nat.ble s ls)
def n3 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  true
  (Bool.rec (motive:=fun _=>Bool)
   (Nat.beq ls 0)
   true (Nat.beq a ls))
  (Nat.ble s ls)
theorem w8 (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):f5 ls a b s=true:=by
 unfold f5;simp only [e7]
 rcases h with rfl | h | h | hlt
 . cases Nat.ble s 0 <;> cases Nat.beq a 0 <;> cases Nat.beq b 0 <;> simp
 . subst h;cases Nat.ble s ls <;> simp
 . subst h;cases Nat.ble s ls <;> cases Nat.beq a ls <;> simp
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_gt hlt)
   simp [hble]
theorem Up (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):n3 ls a s=true:=by
 unfold n3;simp only [e7]
 rcases h with rfl | h | hlt
 . cases Nat.ble s 0 <;> cases Nat.beq a 0 <;> simp
 . subst h;cases Nat.ble s ls <;> simp
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_gt hlt)
   simp [hble]
lemma g8 {x y:ℕ} (h:x≠y):Nat.beq x y=false:=by
 cases hx:Nat.beq x y
 . rfl
 . exact absurd (Nat.beq_eq.mp hx) h
lemma r4 {x y:ℕ} (h:y < x):Nat.ble x y=false:=by
 cases hx:Nat.ble x y
 . rfl
 . exact absurd (Nat.le_of_ble_eq_true hx) (Nat.not_le_of_gt h)
lemma Q8 {x y:ℕ} (h:Nat.ble x y=false):y < x:=by
 cases Nat.lt_or_ge y x with
 | inl hlt=>exact hlt
 | inr hle=>exfalso;have:=Nat.ble_eq_true_of_le hle;simp [this] at h
lemma u3 {ls a b s:ℕ} (h:ls=0\/a=ls):f5 ls a b s=true:=by
 rcases h with rfl | h
 . exact w8 0 a b s (Or.inl rfl)
 . exact w8 ls a b s (Or.inr (Or.inl h.symm))
lemma Tq {ls a b:ℕ} (hls:ls≠0) (ha:a≠ls) (hale:a ≤ ls) (hb:b≠ls) :
  f5 ls a b (Nat.land a b)=false:=by
 unfold f5;simp only [e7]
 have hle:Nat.ble (Nat.land a b) ls=true:=Nat.ble_eq_true_of_le (Nat.le_trans (e9 a b ▸ Nat.and_le_left) hale)
 rw [hle,g8 ha,g8 hb,g8 hls];rfl
lemma Bq {ls a b:ℕ} (hls:ls≠0) (ha:a≠ls) (hb:b≠ls) :
  f5 ls a b (Nat.lor a b)=!(Nat.ble (Nat.lor a b) ls):=by
 unfold f5;simp only [e7]
 rw [g8 ha,g8 hb,g8 hls];cases Nat.ble (Nat.lor a b) ls <;> rfl
lemma Tw {ls a b:ℕ} (halt:ls < a):f5 ls a b (Nat.lor a b)=true :=
 w8 ls a b (Nat.lor a b) (Or.inr (Or.inr (Or.inr (Nat.lt_of_lt_of_le halt (e5 a b ▸ Nat.left_le_or)))))
lemma Sz {ls a b:ℕ} (hls:ls≠0) (ha:a≠ls) (hb:b≠ls) (hble:b ≤ ls) :
  f5 ls a b (Nat.land a b)=false:=by
 unfold f5;simp only [e7]
 have hle:Nat.ble (Nat.land a b) ls=true:=Nat.ble_eq_true_of_le (Nat.le_trans (e9 a b ▸ Nat.and_le_right) hble)
 rw [hle,g8 ha,g8 hb,g8 hls];rfl
lemma Bf {ls a b:ℕ} (hls:ls≠0) (ha:a≠ls) (hb:b≠ls) :
  f5 ls a b (Nat.land a b)=!(Nat.ble (Nat.land a b) ls):=by
 unfold f5;simp only [e7]
 rw [g8 ha,g8 hb,g8 hls];cases Nat.ble (Nat.land a b) ls <;> rfl
lemma q5 (a b:Bool):(if a=true then true else b)=(a||b):=by cases a <;> rfl
lemma w7 (a b c:Bool):(if a=true then true else if b=true then true else c)=(a||b||c):=by
 cases a <;> cases b <;> rfl
lemma K5 {ls:ℕ} {a b:J} {f0 f1 k0 k1 r:Bool}
  (hls:ls≠0) (ha:a.tt≠ls) (hale:a.tt ≤ ls)
  (h0:f5 ls a.tt b.tt (Nat.land a.tt b.tt)=true->f0=k0)
  (h1:f5 ls a.tt b.tt (Nat.lor a.tt b.tt)=true->f1=k1)
  (hk0:f5 ls a.tt b.tt (Nat.land a.tt b.tt)=false->k0=false)
  (hk1:f5 ls a.tt b.tt (Nat.lor a.tt b.tt)=false->k1=false) :
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) r true (Bool.rec (motive:=fun _=>Bool) f1 false (Nat.ble (Nat.lor a.tt b.tt) ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) r true f1) true f0)
   (Nat.beq b.tt ls)=(k0||k1||r):=by
 simp only [e7]
 by_cases hbl:b.tt=ls
 . rw [Nat.beq_eq.mpr hbl,h0 (w8 _ _ _ _ (Or.inr (Or.inr (Or.inl hbl.symm)))),
     h1 (w8 _ _ _ _ (Or.inr (Or.inr (Or.inl hbl.symm))))]
   simp only [↓reduceIte];exact w7 k0 k1 r
 . rw [g8 hbl,hk0 (Tq hls ha hale hbl)]
   simp only [Bool.false_eq_true,↓reduceIte,Bool.false_or]
   cases hble:Nat.ble (Nat.lor a.tt b.tt) ls
   . rw [h1 (by rw [Bq hls ha hbl,hble];rfl)];simp only [Bool.false_eq_true,↓reduceIte];exact q5 k1 r
   . rw [hk1 (by rw [Bq hls ha hbl,hble];rfl)];simp
lemma K4 {ls:ℕ} {a b:J} {f0 f1 k0 k1 r:Bool}
  (hls:ls≠0) (halt:ls < a.tt)
  (h0:f5 ls a.tt b.tt (Nat.land a.tt b.tt)=true->f0=k0)
  (h1:f5 ls a.tt b.tt (Nat.lor a.tt b.tt)=true->f1=k1)
  (hk0:f5 ls a.tt b.tt (Nat.land a.tt b.tt)=false->k0=false) :
  Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) r true f1) true
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) f0 false (Nat.ble (Nat.land a.tt b.tt) ls))
    (Bool.rec (motive:=fun _=>Bool) false f0 (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=(k0||k1||r):=by
 have hane:a.tt≠ls:=by omega
 simp only [e7];rw [h1 (Tw halt)]
 have hc:(if Nat.ble b.tt ls=true then if Nat.beq b.tt ls=true then f0 else false
   else if Nat.ble (Nat.land a.tt b.tt) ls=true then false else f0)=k0:=by
  cases hbleb:Nat.ble b.tt ls
  . have hbne:b.tt≠ls:=by have:=Q8 hbleb;omega
    simp only [Bool.false_eq_true,↓reduceIte]
    cases hbleab:Nat.ble (Nat.land a.tt b.tt) ls
    . simp only [Bool.false_eq_true,↓reduceIte];exact h0 (by rw [Bf hls hane hbne,hbleab];rfl)
    . simp only [↓reduceIte];exact (hk0 (by rw [Bf hls hane hbne,hbleab];rfl)).symm
  . simp only [↓reduceIte]
    by_cases hbl:b.tt=ls
    . rw [Nat.beq_eq.mpr hbl];simp only [↓reduceIte];exact h0 (w8 _ _ _ _ (Or.inr (Or.inr (Or.inl hbl.symm))))
    . rw [g8 hbl];simp only [Bool.false_eq_true,↓reduceIte];exact (hk0 (Sz hls hane hbl (Nat.le_of_ble_eq_true hbleb))).symm
 rw [hc];exact w7 k0 k1 r
lemma J7 {ls:ℕ} {a:J} {gG gL gF k r:Bool}
  (hG:ls < a.tt->gG=k) (hF:a.tt=ls->gF=k) (hL:a.tt≠ls->a.tt ≤ ls->gL=k) :
  Bool.rec (motive:=fun _=>Bool) r true
   (Bool.rec (motive:=fun _=>Bool) gG
    (Bool.rec (motive:=fun _=>Bool) gL gF (Nat.beq a.tt ls))
    (Nat.ble a.tt ls))=(k||r):=by
 simp only [e7]
 have hi:(if Nat.ble a.tt ls=true then if Nat.beq a.tt ls=true then gF else gL else gG)=k:=by
  cases hble:Nat.ble a.tt ls
  . simp only [Bool.false_eq_true,↓reduceIte];exact hG (Q8 hble)
  . simp only [↓reduceIte]
    by_cases he:a.tt=ls
    . rw [Nat.beq_eq.mpr he];simp only [↓reduceIte];exact hF he
    . rw [g8 he];simp only [Bool.false_eq_true,↓reduceIte];exact hL he (Nat.le_of_ble_eq_true hble)
 rw [hi];exact q5 k r
def c8 (d:Bool) (w:J):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b8 (d:Bool) (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (c8 d w) ih) ws
theorem u4 (d:Bool):b8 d []=0:=rfl
theorem h8 (d:Bool) (w:J) (ws:List J):b8 d (w::ws)=(c8 d w)|||b8 d ws:=rfl
theorem w6 (d:Bool) (l1 l2:List J):b8 d (l1++l2)=b8 d l1|||b8 d l2:=by
 induction l1 with
 | nil=>simp [u4]
 | cons x xs ih=>simp [h8,ih,Nat.or_assoc]
theorem q3 (d:Bool) (ws:List J) (r:ℕ) :
  (b8 d ws).testBit r=ws.any (fun w=>(c8 d w).testBit r):=by
 induction ws with
 | nil=>simp [u4]
 | cons w ws ih=>simp [h8,ih]
theorem Bj (d:Bool) (l:List J):b8 d l.reverse=b8 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih =>
  rw [List.reverse_cons,w6,ih,h8,h8,u4,Nat.or_zero,Nat.or_comm]
def e3 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def x0 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
theorem o5 (ws:List J):e3 ws=b8 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (e3 ws)=w.s0|||b8 false ws;rw [ih,e5]
theorem K7 (ws:List J):x0 ws=b8 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (x0 ws)=w.s1|||b8 true ws;rw [ih,e5]
def z4 (m60:ℕ) (ws:List J):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun r0 sA=>Nat.beq (Nat.lor r0 sA) m60)
  (fun w tl ih =>
   t4 (Nat.land w.hi w.s1) (fun wA =>
   t4 (x0 tl) (fun suf =>
   fun r0 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (a9 (Nat.lor r0 w.s0) (fun r1 =>
      a9 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (e4
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
        (Nat.beq r1 r0))))
     true (Nat.beq (Nat.lor r0 sA) m60))))
  ws
def o8 (m60:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool) (z4 m60 ws 0 0) true (Nat.beq (e3 ws) m60)
def T1 (z:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Vw (z:ℕ) (ws:List J):T1 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (T1 z xs) true (Nat.beq z x.tt)=_
  rw [e7,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def g1 (cell z:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (T1 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem Bi {cell z:ℕ} {ws:List J} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map J.tt) :
  g1 cell z ws=true:=by
 unfold g1;simp only [e7,Vw]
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
def i1 (xs acc:List J) (k:List J->Bool):Bool :=
 List.rec (motive:=fun _=>List J->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem w9 (xs:List J):∀ acc k,i1 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change i1 xs (x::acc) k=_;rw [ih];simp
def n2 (target:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem Br (target:ℕ) (ws:List J):n2 target ws=(ws.map J.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [n2];rfl
  | cons _ _=>simp [n2]
def n8 (nb:Bool) (target ngoal:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e4 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (e4 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def q9 (nb:Bool) (cell target ngoal:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e4 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt ngoal) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (a9 (Nat.land a.tt b.tt) fun ab =>
     a9 (Nat.lor a.tt b.tt) fun aob =>
      e4 (Nat.beq a.tt target)
      (e4 (Nat.beq b.tt target)
      (e4 (Nat.beq ab target)
      (e4 (Nat.beq aob target)
       (Bool.rec (motive:=fun _=>Bool) false
        (e4 (Nat.beq ab ngoal)
        (e4 (Nat.beq aob ngoal)
         (a9 (Nat.xor cell a.tt) fun na =>
         a9 (Nat.xor cell b.tt) fun nbw =>
          e4 (Nat.beq (Nat.land na b.tt) target)
          (e4 (Nat.beq (Nat.lor na b.tt) target)
          (e4 (Nat.beq (Nat.land a.tt nbw) target)
             (Nat.beq (Nat.lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (a9 (Nat.land a.tt b.tt) fun ab =>
      a9 (Nat.lor a.tt b.tt) fun aob =>
       e4 (Nat.beq a.tt target)
       (e4 (Nat.beq b.tt target)
       (e4 (Nat.beq c.tt target)
       (e4 (Nat.beq (Nat.land ab c.tt) target)
       (e4 (Nat.beq (Nat.lor aob c.tt) target)
       (e4 (Nat.beq (Nat.lor ab c.tt) target)
       (e4 (Nat.beq (Nat.land aob c.tt) target)
       (e4 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (e4 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (e4 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def x3 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem Vu (ws:List J):x3 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change x3 _+1=_+1;rw [ih]
def A6 (d:Bool):List J->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=A6 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,d2::_=>Nat.lor (c8 d w2) d2::rest
  | _,[]=>[0]
def Kd (m60:ℕ) (next:ℕ->ℕ->List J->Bool)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 a9 (Nat.xor zlo zhi) fun zs1 =>
 a9 (Nat.land zlo zs1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (i1 mid post fun m=>i1 pre m fun r =>
     next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
   (Nat.beq (Nat.lor (Nat.lor pmCut (e3 post)) zs0) m60)
def i8 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt:ℕ):Bool :=
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 a9 (Nat.lor x y) fun zc =>
 a9 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Kd m60 next a b pmCut pre mid post isOr tt x y zc pz0)
    (g1 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def v0 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (a9 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (a9 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post false tt))
  rem mid pmCut
def B1 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (a9 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i8 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
      (a9 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post true tt))
     true
     (a9 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post false tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def F6 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (a9 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (a9 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i8 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
     (Bool.rec (motive:=fun _=>Bool) false
      (a9 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post false tt)
      (Nat.beq b.tt ls))
     (Nat.ble b.tt ls)))
  rem mid pmCut
def N9 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
     (Bool.rec (motive:=fun _=>Bool)
      (F6 cell m60 guard ls pz next ws a pre rest [] preCut)
      (Bool.rec (motive:=fun _=>Bool)
       (B1 cell m60 guard ls pz next ws a pre rest [] preCut)
       (v0 cell m60 guard pz next ws a pre rest [] preCut)
       (Nat.beq a.tt ls))
      (Nat.ble a.tt ls)))
   rem pre preCut)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
     (v0 cell m60 guard pz next ws a pre rest [] preCut))
   rem pre preCut)
  (Nat.beq ls 0)
def Kb (m60 guard:ℕ) (next:ℕ->ℕ->List J->Bool)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 a9 (Nat.xor zlo zhi) fun zs1 =>
 a9 (Nat.lor (Nat.lor pmCut (x0 post)) zs1) fun baseZ =>
  e4
   (Bool.rec (motive:=fun _=>Bool) false
    (a9 (Nat.land zlo zs1) fun zs0 =>
     i1 mid post fun m=>i1 pre m fun r =>
      Bool.rec (motive:=fun _=>Bool) false (next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
       (o8 m60 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r)))
    (Nat.beq baseZ m60))
  (e4
   (a9 (Nat.sub pz0 a.c) fun pza =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (a9 (Nat.land zlo zs1) fun zs0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (i1 mid post fun m=>i1 pre m fun r=>next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
        (Nat.beq (Nat.lor (Nat.lor (Nat.lor (e3 pre) (e3 mid)) (e3 post)) (Nat.lor zs0 a.s0)) m60))
      (Nat.beq (Nat.lor baseZ a.s1) m60))
     (Nat.beq (Nat.land pza guard) guard))
   (a9 (Nat.sub pz0 b.c) fun pzb =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (a9 (Nat.land zlo zs1) fun zs0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (i1 mid post fun m=>i1 pre m fun r=>next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
        (Nat.beq (Nat.lor (Nat.lor (Nat.lor (e3 pre) (e3 mid)) (e3 post)) (Nat.lor zs0 b.s0)) m60))
      (Nat.beq (Nat.lor baseZ b.s1) m60))
     (Nat.beq (Nat.land pzb guard) guard)))
def i6 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt:ℕ):Bool :=
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 a9 (Nat.lor x y) fun zc =>
 a9 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Kb m60 guard next a b pmCut pre mid post isOr tt x y zc pz0)
    (g1 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def u8 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a9 (Nat.lor a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (a9 (Nat.land a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post false tt))
  rem mid pmCut
def A9 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a9 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i6 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
      (a9 (Nat.lor a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post true tt))
     true
     (a9 (Nat.land a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post false tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def F4 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a9 (Nat.lor a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (a9 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i6 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
     (Bool.rec (motive:=fun _=>Bool) false
      (a9 (Nat.land a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post false tt)
      (Nat.beq b.tt ls))
     (Nat.ble b.tt ls)))
  rem mid pmCut
def Z6 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool)
      (F4 cell m60 guard ls pz next ws a pre rest [] preCut)
      (Bool.rec (motive:=fun _=>Bool)
       (A9 cell m60 guard ls pz next ws a pre rest [] preCut)
       (u8 cell m60 guard pz next ws a pre rest [] preCut)
       (Nat.beq a.tt ls))
      (Nat.ble a.tt ls)))
   rem pre preCut)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (u8 cell m60 guard pz next ws a pre rest [] preCut))
   rem pre preCut)
  (Nat.beq ls 0)
def Ka (m60 guard:ℕ) (next:ℕ->ℕ->List J->Bool)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 a9 (Nat.xor zlo zhi) fun zs1 =>
 a9 (Nat.lor (Nat.lor pmCut (x0 post)) zs1) fun baseZ =>
  let mk:=fun (k:J->List J->Bool) =>
   a9 (Nat.land zlo zs1) fun zs0 =>
    i1 mid post fun m=>i1 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ r
  e4
   (Bool.rec (motive:=fun _=>Bool) false
    (mk fun nw r=>next tt pz0 (nw::r))
    (Nat.beq baseZ m60))
  (e4
   (a9 (Nat.sub pz0 a.c) fun pza =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>Bool.rec (motive:=fun _=>Bool) false (next tt pza (nw::a::r)) (o8 m60 (nw::a::r)))
      (Nat.beq (Nat.lor baseZ a.s1) m60))
     (Nat.beq (Nat.land pza guard) guard))
  (e4
   (a9 (Nat.sub pz0 b.c) fun pzb =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>Bool.rec (motive:=fun _=>Bool) false (next tt pzb (nw::b::r)) (o8 m60 (nw::b::r)))
      (Nat.beq (Nat.lor baseZ b.s1) m60))
     (Nat.beq (Nat.land pzb guard) guard))
   (a9 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
    Bool.rec (motive:=fun _=>Bool) false
     (a9 (Nat.land zlo zs1) fun zs0 =>
      Bool.rec (motive:=fun _=>Bool) false
       (i1 mid post fun m=>i1 pre m fun r=>next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
       (Nat.beq (Nat.lor (Nat.lor (Nat.lor (e3 pre) (e3 mid)) (e3 post)) (Nat.lor zs0 (Nat.lor a.s0 b.s0))) m60))
     (Nat.beq (Nat.land pzab guard) guard))))
def i5 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt:ℕ):Bool :=
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 a9 (Nat.lor x y) fun zc =>
 a9 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Ka m60 guard next a b pmCut pre mid post isOr tt x y zc pz0)
    (g1 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def u7 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a9 (Nat.lor a.tt b.tt) fun tt=>i5 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (a9 (Nat.land a.tt b.tt) fun tt=>i5 cell m60 guard pz next ws a b pmCut pre mid post false tt))
  rem mid pmCut
def A8 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a9 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i5 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
      (a9 (Nat.lor a.tt b.tt) fun tt=>i5 cell m60 guard pz next ws a b pmCut pre mid post true tt))
     true
     (a9 (Nat.land a.tt b.tt) fun tt=>i5 cell m60 guard pz next ws a b pmCut pre mid post false tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def F3 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a9 (Nat.lor a.tt b.tt) fun tt=>i5 cell m60 guard pz next ws a b pmCut pre mid post true tt))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (a9 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i5 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
     (Bool.rec (motive:=fun _=>Bool) false
      (a9 (Nat.land a.tt b.tt) fun tt=>i5 cell m60 guard pz next ws a b pmCut pre mid post false tt)
      (Nat.beq b.tt ls))
     (Nat.ble b.tt ls)))
  rem mid pmCut
def Z5 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool)
      (F3 cell m60 guard ls pz next ws a pre rest [] preCut)
      (Bool.rec (motive:=fun _=>Bool)
       (A8 cell m60 guard ls pz next ws a pre rest [] preCut)
       (u7 cell m60 guard pz next ws a pre rest [] preCut)
       (Nat.beq a.tt ls))
      (Nat.ble a.tt ls)))
   rem pre preCut)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (u7 cell m60 guard pz next ws a pre rest [] preCut))
   rem pre preCut)
  (Nat.beq ls 0)
def Kc (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 a9 (Nat.xor zlo zhi) fun zs1 =>
 a9 (Nat.lor (Nat.lor pmCut (x0 post)) zs1) fun baseZ =>
  let mk:=fun (k:J->List J->Bool) =>
   a9 (Nat.land zlo zs1) fun zs0 =>
    i1 mid post fun m=>i1 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ r
  e4
   (Bool.rec (motive:=fun _=>Bool) false
    (mk fun nw r=>next tt pz0 (nw::r))
    (Nat.beq baseZ m60))
  (e4
   (a9 (Nat.sub pz0 a.c) fun pza =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>next tt pza (nw::a::r))
      (Nat.beq (Nat.lor baseZ a.s1) m60))
     (Nat.beq (Nat.land pza guard) guard))
  (e4
   (a9 (Nat.sub pz0 b.c) fun pzb =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>next tt pzb (nw::b::r))
      (Nat.beq (Nat.lor baseZ b.s1) m60))
     (Nat.beq (Nat.land pzb guard) guard))
   (a9 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
    Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>Bool.rec (motive:=fun _=>Bool) (next tt pzab (nw::a::b::r))
      (Bool.rec (motive:=fun _=>Bool) false (next tt pzab (nw::a::b::r)) (o8 m60 (nw::a::b::r)))
      (Nat.beq (Nat.succ (Nat.succ sz)) maxNext))
     (Nat.beq (Nat.land pzab guard) guard))))
def i7 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt:ℕ):Bool :=
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 a9 (Nat.lor x y) fun zc =>
 a9 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Kc m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (g1 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def u9 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a9 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt))
    true
    (a9 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt))
  rem mid pmCut
def B0 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a9 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i7 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
      (a9 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt))
     true
     (a9 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt))
    (Nat.beq b.tt ls))
  rem mid pmCut
def F5 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (a9 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (a9 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (i7 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
     (Bool.rec (motive:=fun _=>Bool) false
      (a9 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt)
      (Nat.beq b.tt ls))
     (Nat.ble b.tt ls)))
  rem mid pmCut
def Z7 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool)
      (F5 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)
      (Bool.rec (motive:=fun _=>Bool)
       (B0 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)
       (u9 cell m60 guard maxNext sz pz next ws a pre rest [] preCut)
       (Nat.beq a.tt ls))
      (Nat.ble a.tt ls)))
   rem pre preCut)
  (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih pre preCut =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (u9 cell m60 guard maxNext sz pz next ws a pre rest [] preCut))
   rem pre preCut)
  (Nat.beq ls 0)
def Bt (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 a9 (Nat.xor zlo zhi) fun zs1 =>
 a9 (Nat.land zlo zs1) fun zs0 =>
 a9 (Nat.lor (Nat.lor pmCut (e3 post)) zs0) fun baseZ =>
  let mk:=fun (k:J->List J->Bool) =>
   i1 mid post fun m=>i1 pre m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ r
  e4
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>next tt pz0 (nw::r))
     (Nat.beq baseZ m60))
    (Nat.ble (Nat.sub sz 1) maxNext))
  (e4
   (Bool.rec (motive:=fun _=>Bool) false
    (a9 (Nat.sub pz0 a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>next tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ a.s0) m60))
      (Nat.beq (Nat.land pza guard) guard))
    (Nat.ble sz maxNext))
  (e4
   (Bool.rec (motive:=fun _=>Bool) false
    (a9 (Nat.sub pz0 b.c) fun pzb =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>next tt pzb (nw::b::r))
       (Nat.beq (Nat.lor baseZ b.s0) m60))
      (Nat.beq (Nat.land pzb guard) guard))
    (Nat.ble sz maxNext))
   (Bool.rec (motive:=fun _=>Bool) false
    (a9 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>next tt pzab (nw::a::b::r))
      (Nat.beq (Nat.land pzab guard) guard))
    (Nat.ble (Nat.succ sz) maxNext))))
def Bu (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) (tt:ℕ):Bool :=
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 a9 (Nat.lor x y) fun zc =>
 a9 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Bt m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (g1 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def z6 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool):Bool :=
 a9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bu cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (f5 ls a.tt b.tt tt)
def K1 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (pre:List J) (rem mid:List J) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (z6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (z6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def R0 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (K1 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def g6 (pre mid post:List J):List J:=pre.reverse++(mid.reverse++post)
lemma Bp (pre mid post:List J) :
  b8 false (g6 pre mid post)=Nat.lor (Nat.lor (e3 pre) (e3 mid)) (e3 post):=by
 unfold g6
 rw [w6,w6,Bj,Bj,← o5,← o5,← o5,e5,e5,Nat.or_assoc]
lemma Az (nw a:J) (pre mid post:List J) :
  b8 false (nw::a::g6 pre mid post) =
   Nat.lor (Nat.lor (Nat.lor (e3 pre) (e3 mid)) (e3 post)) (Nat.lor nw.s0 a.s0):=by
 rw [h8,h8,Bp]
 change (nw.s0|||(a.s0|||((e3 pre|||e3 mid)|||e3 post))) =
  (((e3 pre|||e3 mid)|||e3 post)|||(nw.s0|||a.s0))
 rw [← Nat.or_assoc,Nat.or_comm]
lemma Au (nw a b:J) (pre mid post:List J) :
  b8 false (nw::a::b::g6 pre mid post) =
   Nat.lor (Nat.lor (Nat.lor (e3 pre) (e3 mid)) (e3 post)) (Nat.lor nw.s0 (Nat.lor a.s0 b.s0)):=by
 rw [h8,h8,h8,Bp]
 change (nw.s0|||(a.s0|||(b.s0|||((e3 pre|||e3 mid)|||e3 post)))) =
  (((e3 pre|||e3 mid)|||e3 post)|||(nw.s0|||(a.s0|||b.s0)))
 rw [← Nat.or_assoc,← Nat.or_assoc,Nat.or_comm];simp only [Nat.or_assoc]
def p0 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J):List e6 :=
 if chkT then (if Nat.beq (b8 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if o8 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def g7 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb pmCut:ℕ) (r post:List J) (isOr:Bool):List e6 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !f5 ls a.tt b.tt tt then [] else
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
 let nw:J:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (b8 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then p0 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then p0 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then p0 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then p0 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def f3 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J) (a:J) (sa:ℕ) (pre:List J) :
  List J->List J->ℕ->List e6
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=c8 d b
  let r:=g6 pre mid post
  g7 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  g7 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  f3 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def g0 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List e6
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=c8 d a
  f3 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  g0 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma p5 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma n4 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb pmCut:ℕ) (r post:List J) (isOr:Bool)
  (hpf:f5 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=false)
  (f:e6->Bool) :
  (g7 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post isOr).any f=false:=by
 unfold g7;simp only [hpf,Bool.not_false,↓reduceIte,List.any_nil]
lemma Sx (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb pmCut:ℕ) (r post:List J) (isOr:Bool) (hgt:maxNext+1 < sz) :
  g7 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post isOr=[]:=by
 unfold g7
 have h0:Nat.ble (Nat.sub sz 1) maxNext=false:=r4 (show maxNext < sz - 1 by omega)
 have h1:Nat.ble sz maxNext=false:=r4 (by omega)
 have h2:Nat.ble (Nat.succ sz) maxNext=false:=r4 (show maxNext < sz+1 by omega)
 cases isOr <;> simp only [h0,h1,h2,Bool.false_and,Bool.false_eq_true,↓reduceIte,List.append_nil] <;>
 . split
   . rfl
   . split
     . rfl
     . split <;> rfl
lemma Se (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J)
  (a:J) (sa:ℕ) (pre:List J) (hgt:maxNext+1 < sz) :
  ∀ rem mid pmCut,f3 cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut=[]:=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih=>intro mid pmCut;simp [f3,Sx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgt,ih]
lemma Sf (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List J)
  (hgt:maxNext+1 < sz) :
  ∀ rem pre preCut,g0 cell m60 guard d maxNext sz ls pz ws rem pre preCut=[]:=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih=>intro pre preCut;simp [g0,Se _ _ _ _ _ _ _ _ _ _ _ _ hgt,ih]
theorem A3 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool)
  (hp:f5 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true) :
  i8 cell m60 guard pz next ws a b pmCut pre mid post isOr (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) =
   (g7 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g6 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold i8 Kd g7 g6
 simp only [g2,e7,w9,o5,p0,Bool.false_and,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte]
 have hble0:Nat.ble (Nat.sub (Nat.succ maxNext) 1) maxNext=true:=Nat.ble_eq_true_of_le (show maxNext+1 - 1 ≤ maxNext by omega)
 have hble1:Nat.ble (Nat.succ maxNext) maxNext=false:=r4 (show maxNext < maxNext+1 by omega)
 have hble2:Nat.ble (Nat.succ (Nat.succ maxNext)) maxNext=false:=r4 (show maxNext < maxNext+2 by omega)
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,hble0,hble1,hble2,Bool.true_and,Bool.false_and,List.append_nil]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g1 cell (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases Nat.beq (Nat.lor (Nat.lor pmCut (b8 false post)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) m60 <;> simp
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g1 cell (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases Nat.beq (Nat.lor (Nat.lor pmCut (b8 false post)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) m60 <;> simp
theorem Ce (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hf:ls=0\/a.tt=ls) :
  ∀ rem mid pmCut,v0 cell m60 guard pz next ws a pre rem mid pmCut =
   (f3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  have h0:=A3 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false (u3 hf)
  have h1:=A3 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true (u3 hf)
  simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (v0 cell m60 guard pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
   (a9 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (a9 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post false tt)=_
  simp only [f3,c8,List.any_append,e7,g2,ih,h0,h1]
  exact w7 _ _ _
theorem Vl (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hls:ls≠0) (ha:a.tt≠ls) (hale:a.tt ≤ ls) :
  ∀ rem mid pmCut,B1 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (B1 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
   (a9 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i8 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (B1 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (a9 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
    (a9 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post false tt)) (Nat.beq b.tt ls)=_
  simp only [f3,c8,List.any_append,g2,ih]
  exact K5 hls ha hale
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using A3 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false hp)
   (fun hp=>by simpa only [↓reduceIte] using A3 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true hp)
   (fun hp=>n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
   (fun hp=>n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true hp _)
theorem Vh (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hls:ls≠0) (halt:ls < a.tt) :
  ∀ rem mid pmCut,F6 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (F6 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
   (a9 (Nat.lor a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (Bool.rec (motive:=fun _=>Bool) (a9 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i8 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) false (a9 (Nat.land a.tt b.tt) fun tt=>i8 cell m60 guard pz next ws a b pmCut pre mid post false tt) (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=_
  simp only [f3,c8,List.any_append,g2,ih]
  exact K4 hls halt
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using A3 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false hp)
   (fun hp=>by simpa only [↓reduceIte] using A3 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true hp)
   (fun hp=>n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
theorem Ci (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) :
  ∀ rem pre preCut,N9 cell m60 guard ls pz next ws rem pre preCut =
   (g0 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;unfold N9
 by_cases hls0:ls=0
 . rw [Nat.beq_eq.mpr hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true (v0 cell m60 guard pz next ws a pre rest [] preCut)) rest (a::pre) (Nat.lor preCut a.s0)) true (v0 cell m60 guard pz next ws a pre rest [] preCut)=_
    rw [ih,e7,Ce cell m60 guard maxNext ls pz next ws a pre (Or.inl hls0)]
    simp only [g0,c8,List.any_append]
    exact q5 _ _
 . rw [g8 hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
     (Bool.rec (motive:=fun _=>Bool) (F6 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (B1 cell m60 guard ls pz next ws a pre rest [] preCut) (v0 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))) rest (a::pre) (Nat.lor preCut a.s0)) true
     (Bool.rec (motive:=fun _=>Bool) (F6 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (B1 cell m60 guard ls pz next ws a pre rest [] preCut) (v0 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))=_
    simp only [g0,c8,List.any_append,ih]
    exact J7
     (fun h=>Vh cell m60 guard maxNext ls pz next ws a pre hls0 h rest [] preCut)
     (fun h=>Ce cell m60 guard maxNext ls pz next ws a pre (Or.inr h) rest [] preCut)
     (fun h1 h2=>Vl cell m60 guard maxNext ls pz next ws a pre hls0 h1 h2 rest [] preCut)
theorem z9 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool)
  (hp:f5 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true) :
  i6 cell m60 guard pz next ws a b pmCut pre mid post isOr (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) =
   (g7 cell m60 guard true maxNext maxNext ls pz ws a b a.s1 b.s1 pmCut (g6 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold i6 Kb g7
 have hble0:Nat.ble (Nat.sub maxNext 1) maxNext=true:=Nat.ble_eq_true_of_le (show maxNext - 1 ≤ maxNext by omega)
 have hble1:Nat.ble maxNext maxNext=true:=Nat.ble_eq_true_of_le (Nat.le_refl _)
 have hble2:Nat.ble (Nat.succ maxNext) maxNext=false:=r4 (show maxNext < maxNext+1 by omega)
 have hbeq0:Nat.beq maxNext maxNext=true:=Nat.beq_eq.mpr rfl
 have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
 simp only [g2,e7,w9,i2,K7,p0,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte,
  hble0,hble1,hble2,hbeq0,Bool.true_and,Bool.false_and,List.append_nil]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g1 cell (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        p5,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       have hr:pre.reverse++(mid.reverse++post)=g6 pre mid post:=rfl
       simp only [hr,Az]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g1 cell (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        p5,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       have hr:pre.reverse++(mid.reverse++post)=g6 pre mid post:=rfl
       simp only [hr,Az]
theorem Cc (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hf:ls=0\/a.tt=ls) :
  ∀ rem mid pmCut,u8 cell m60 guard pz next ws a pre rem mid pmCut =
   (f3 cell m60 guard true maxNext maxNext ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  have h0:=z9 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false (u3 hf)
  have h1:=z9 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true (u3 hf)
  simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (u8 cell m60 guard pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a9 (Nat.lor a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (a9 (Nat.land a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post false tt)=_
  simp only [f3,c8,List.any_append,e7,g2,ih,h0,h1]
  exact w7 _ _ _
theorem Vj (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hls:ls≠0) (ha:a.tt≠ls) (hale:a.tt ≤ ls) :
  ∀ rem mid pmCut,A9 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f3 cell m60 guard true maxNext maxNext ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (A9 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a9 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i6 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (A9 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (a9 (Nat.lor a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
    (a9 (Nat.land a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post false tt)) (Nat.beq b.tt ls)=_
  simp only [f3,c8,List.any_append,g2,ih]
  exact K5 hls ha hale
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using z9 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false hp)
   (fun hp=>by simpa only [↓reduceIte] using z9 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true hp)
   (fun hp=>n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
   (fun hp=>n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true hp _)
theorem Vf (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hls:ls≠0) (halt:ls < a.tt) :
  ∀ rem mid pmCut,F4 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f3 cell m60 guard true maxNext maxNext ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (F4 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a9 (Nat.lor a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (Bool.rec (motive:=fun _=>Bool) (a9 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i6 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) false (a9 (Nat.land a.tt b.tt) fun tt=>i6 cell m60 guard pz next ws a b pmCut pre mid post false tt) (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=_
  simp only [f3,c8,List.any_append,g2,ih]
  exact K4 hls halt
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using z9 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false hp)
   (fun hp=>by simpa only [↓reduceIte] using z9 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true hp)
   (fun hp=>n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
theorem Vz (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) :
  ∀ rem pre preCut,Z6 cell m60 guard ls pz next ws rem pre preCut =
   (g0 cell m60 guard true maxNext maxNext ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;unfold Z6
 by_cases hls0:ls=0
 . rw [Nat.beq_eq.mpr hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true (u8 cell m60 guard pz next ws a pre rest [] preCut)) rest (a::pre) (Nat.lor preCut a.s1)) true (u8 cell m60 guard pz next ws a pre rest [] preCut)=_
    rw [ih,e7,Cc cell m60 guard maxNext ls pz next ws a pre (Or.inl hls0)]
    simp only [g0,c8,List.any_append]
    exact q5 _ _
 . rw [g8 hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (F4 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (A9 cell m60 guard ls pz next ws a pre rest [] preCut) (u8 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))) rest (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (F4 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (A9 cell m60 guard ls pz next ws a pre rest [] preCut) (u8 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))=_
    simp only [g0,c8,List.any_append,ih]
    exact J7
     (fun h=>Vf cell m60 guard maxNext ls pz next ws a pre hls0 h rest [] preCut)
     (fun h=>Cc cell m60 guard maxNext ls pz next ws a pre (Or.inr h) rest [] preCut)
     (fun h1 h2=>Vj cell m60 guard maxNext ls pz next ws a pre hls0 h1 h2 rest [] preCut)
theorem z8 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool)
  (sz:ℕ) (hsz:Nat.succ sz=maxNext)
  (hp:f5 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true) :
  i5 cell m60 guard pz next ws a b pmCut pre mid post isOr (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) =
   (g7 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g6 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold i5 Ka g7
 have hble0:Nat.ble (Nat.sub sz 1) maxNext=true:=Nat.ble_eq_true_of_le (show sz - 1 ≤ maxNext by omega)
 have hble1:Nat.ble sz maxNext=true:=Nat.ble_eq_true_of_le (by omega)
 have hble2:Nat.ble (Nat.succ sz) maxNext=true:=Nat.ble_eq_true_of_le (show sz+1 ≤ maxNext by omega)
 have hbeq0:Nat.beq sz maxNext=false:=g8 (by omega)
 have hbeq1:Nat.beq (Nat.succ sz) maxNext=true:=Nat.beq_eq.mpr hsz
 have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
 simp only [g2,e7,w9,i2,K7,p0,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte,
  hble0,hble1,hble2,hbeq0,hbeq1,Bool.true_and]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g1 cell (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        p5,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       have hr:pre.reverse++(mid.reverse++post)=g6 pre mid post:=rfl
       simp only [hr,Au]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g1 cell (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        p5,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       have hr:pre.reverse++(mid.reverse++post)=g6 pre mid post:=rfl
       simp only [hr,Au]
theorem Cb (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (sz:ℕ) (hsz:Nat.succ sz=maxNext) (hf:ls=0\/a.tt=ls) :
  ∀ rem mid pmCut,u7 cell m60 guard pz next ws a pre rem mid pmCut =
   (f3 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  have h0:=z8 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false sz hsz (u3 hf)
  have h1:=z8 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true sz hsz (u3 hf)
  simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (u7 cell m60 guard pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a9 (Nat.lor a.tt b.tt) fun tt=>i5 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (a9 (Nat.land a.tt b.tt) fun tt=>i5 cell m60 guard pz next ws a b pmCut pre mid post false tt)=_
  simp only [f3,c8,List.any_append,e7,g2,ih,h0,h1]
  exact w7 _ _ _
theorem Vi (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (sz:ℕ) (hsz:Nat.succ sz=maxNext) (hls:ls≠0) (ha:a.tt≠ls) (hale:a.tt ≤ ls) :
  ∀ rem mid pmCut,A8 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f3 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (A8 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a9 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i5 cell m60 guard pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (A8 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (a9 (Nat.lor a.tt b.tt) fun tt=>i5 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
    (a9 (Nat.land a.tt b.tt) fun tt=>i5 cell m60 guard pz next ws a b pmCut pre mid post false tt)) (Nat.beq b.tt ls)=_
  simp only [f3,c8,List.any_append,g2,ih]
  exact K5 hls ha hale
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using z8 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false sz hsz hp)
   (fun hp=>by simpa only [↓reduceIte] using z8 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true sz hsz hp)
   (fun hp=>n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
   (fun hp=>n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true hp _)
theorem Ve (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (sz:ℕ) (hsz:Nat.succ sz=maxNext) (hls:ls≠0) (halt:ls < a.tt) :
  ∀ rem mid pmCut,F3 cell m60 guard ls pz next ws a pre rem mid pmCut =
   (f3 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (F3 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a9 (Nat.lor a.tt b.tt) fun tt=>i5 cell m60 guard pz next ws a b pmCut pre mid post true tt)) true
   (Bool.rec (motive:=fun _=>Bool) (a9 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i5 cell m60 guard pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) false (a9 (Nat.land a.tt b.tt) fun tt=>i5 cell m60 guard pz next ws a b pmCut pre mid post false tt) (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=_
  simp only [f3,c8,List.any_append,g2,ih]
  exact K4 hls halt
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using z8 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post false sz hsz hp)
   (fun hp=>by simpa only [↓reduceIte] using z8 cell m60 guard maxNext ls pz next ws a b pmCut pre mid post true sz hsz hp)
   (fun hp=>n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
theorem Vy (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) (sz:ℕ) (hsz:Nat.succ sz=maxNext) :
  ∀ rem pre preCut,Z5 cell m60 guard ls pz next ws rem pre preCut =
   (g0 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;unfold Z5
 by_cases hls0:ls=0
 . rw [Nat.beq_eq.mpr hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true (u7 cell m60 guard pz next ws a pre rest [] preCut)) rest (a::pre) (Nat.lor preCut a.s1)) true (u7 cell m60 guard pz next ws a pre rest [] preCut)=_
    rw [ih,e7,Cb cell m60 guard maxNext ls pz next ws a pre sz hsz (Or.inl hls0)]
    simp only [g0,c8,List.any_append]
    exact q5 _ _
 . rw [g8 hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (F3 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (A8 cell m60 guard ls pz next ws a pre rest [] preCut) (u7 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))) rest (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (F3 cell m60 guard ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (A8 cell m60 guard ls pz next ws a pre rest [] preCut) (u7 cell m60 guard pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))=_
    simp only [g0,c8,List.any_append,ih]
    exact J7
     (fun h=>Ve cell m60 guard maxNext ls pz next ws a pre sz hsz hls0 h rest [] preCut)
     (fun h=>Cb cell m60 guard maxNext ls pz next ws a pre sz hsz (Or.inr h) rest [] preCut)
     (fun h1 h2=>Vi cell m60 guard maxNext ls pz next ws a pre sz hsz hls0 h1 h2 rest [] preCut)
theorem A0 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool)
  (hlt:sz+2 ≤ maxNext)
  (hp:f5 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true) :
  i7 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) =
   (g7 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g6 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold i7 Kc g7 g6
 have hble0:Nat.ble (Nat.sub sz 1) maxNext=true:=Nat.ble_eq_true_of_le (show sz - 1 ≤ maxNext by omega)
 have hble1:Nat.ble sz maxNext=true:=Nat.ble_eq_true_of_le (by omega)
 have hble2:Nat.ble (Nat.succ sz) maxNext=true:=Nat.ble_eq_true_of_le (show sz+1 ≤ maxNext by omega)
 have hbeq0:Nat.beq sz maxNext=false:=g8 (by omega)
 have hbeq1:Nat.beq (Nat.succ sz) maxNext=false:=g8 (show sz+1≠maxNext by omega)
 have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
 simp only [g2,e7,w9,i2,K7,p0,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte,
  hble0,hble1,hble2,hbeq0,hbeq1,Bool.true_and,Bool.false_and]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g1 cell (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        p5,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       cases Nat.beq (Nat.succ (Nat.succ sz)) maxNext <;> simp [p5]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g1 cell (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        p5,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       cases Nat.beq (Nat.succ (Nat.succ sz)) maxNext <;> simp [p5]
theorem Cd (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hlt:sz+2 ≤ maxNext) (hf:ls=0\/a.tt=ls) :
  ∀ rem mid pmCut,u9 cell m60 guard maxNext sz pz next ws a pre rem mid pmCut =
   (f3 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  have h0:=A0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false hlt (u3 hf)
  have h1:=A0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true hlt (u3 hf)
  simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (u9 cell m60 guard maxNext sz pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a9 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt)) true
   (a9 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt)=_
  simp only [f3,c8,List.any_append,e7,g2,ih,h0,h1]
  exact w7 _ _ _
theorem Vk (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hlt:sz+2 ≤ maxNext) (hls:ls≠0) (ha:a.tt≠ls) (hale:a.tt ≤ ls) :
  ∀ rem mid pmCut,B0 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
   (f3 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (B0 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a9 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i7 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (B0 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (a9 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt)) true
    (a9 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt)) (Nat.beq b.tt ls)=_
  simp only [f3,c8,List.any_append,g2,ih]
  exact K5 hls ha hale
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using A0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false hlt hp)
   (fun hp=>by simpa only [↓reduceIte] using A0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true hlt hp)
   (fun hp=>n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
   (fun hp=>n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true hp _)
theorem Vg (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) (hlt:sz+2 ≤ maxNext) (hls:ls≠0) (halt:ls < a.tt) :
  ∀ rem mid pmCut,F5 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
   (f3 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (F5 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
   (a9 (Nat.lor a.tt b.tt) fun tt=>i7 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post true tt)) true
   (Bool.rec (motive:=fun _=>Bool) (a9 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (i7 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) false (a9 (Nat.land a.tt b.tt) fun tt=>i7 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post false tt) (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=_
  simp only [f3,c8,List.any_append,g2,ih]
  exact K4 hls halt
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using A0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false hlt hp)
   (fun hp=>by simpa only [↓reduceIte] using A0 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true hlt hp)
   (fun hp=>n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
theorem Wa (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) (hlt:sz+2 ≤ maxNext) :
  ∀ rem pre preCut,Z7 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
   (g0 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;unfold Z7
 by_cases hls0:ls=0
 . rw [Nat.beq_eq.mpr hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true (u9 cell m60 guard maxNext sz pz next ws a pre rest [] preCut)) rest (a::pre) (Nat.lor preCut a.s1)) true (u9 cell m60 guard maxNext sz pz next ws a pre rest [] preCut)=_
    rw [ih,e7,Cd cell m60 guard maxNext sz ls pz next ws a pre hlt (Or.inl hls0)]
    simp only [g0,c8,List.any_append]
    exact q5 _ _
 . rw [g8 hls0];dsimp only
   induction rem with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a rest ih pre preCut=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (F5 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (B0 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut) (u9 cell m60 guard maxNext sz pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))) rest (a::pre) (Nat.lor preCut a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (F5 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut) (Bool.rec (motive:=fun _=>Bool) (B0 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut) (u9 cell m60 guard maxNext sz pz next ws a pre rest [] preCut) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))=_
    simp only [g0,c8,List.any_append,ih]
    exact J7
     (fun h=>Vg cell m60 guard maxNext sz ls pz next ws a pre hlt hls0 h rest [] preCut)
     (fun h=>Cd cell m60 guard maxNext sz ls pz next ws a pre hlt (Or.inr h) rest [] preCut)
     (fun h1 h2=>Vk cell m60 guard maxNext sz ls pz next ws a pre hlt hls0 h1 h2 rest [] preCut)
theorem Ts (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pmCut:ℕ) (pre mid post:List J) (isOr:Bool) :
  z6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (g7 cell m60 guard false maxNext sz ls pz ws a b a.s0 b.s0 pmCut (g6 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold z6 Bu Bt g7 g6
 simp only [g2,e7,w9,i2,p0,o5,Bool.false_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases f5 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g1 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          p5,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
 . cases f5 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g1 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          p5,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem Th (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) (a:J) (pre:List J) :
  ∀ rem mid pmCut,
   K1 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (f3 cell m60 guard false maxNext sz ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (K1 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
   (z6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true)) true
   (z6 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  simp only [f3,c8,List.any_append,e7,ih,Ts]
  exact w7 _ _ _
theorem Ti (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List J->Bool)
  (ws:List J) :
  ∀ rem pre preCut,
   R0 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (g0 cell m60 guard false maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool) (R0 cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (K1 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  simp only [g0,c8,List.any_append,e7,ih,Th]
  exact q5 _ _
theorem Tv (d:Bool):∀ ws:List J,
  A6 d ws=match ws with | []=>[] | _::tl=>b8 d tl::A6 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold A6
   simp only [ih];rfl
def Ra (m60:ℕ) (next0:ℕ->ℕ->List J->Bool)
  (a:J) (preCut0:ℕ) (pre post:List J) (tt pz0:ℕ):Bool :=
 a9 (Nat.land a.hi a.s1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (a9 (Nat.xor m60 a.lo) fun zlo =>
    a9 (Nat.xor m60 a.hi) fun zhi =>
     i1 pre post fun r=>next0 tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
   (Nat.beq (Nat.lor (Nat.lor preCut0 (e3 post)) zs0) m60)
def P5 (cell m60 guard pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (preCut0:ℕ) (pre post:List J) (tt:ℕ):Bool :=
 a9 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Ra m60 next0 a preCut0 pre post tt pz0)
    (g1 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def Ag (cell m60 guard ls pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (a9 (Nat.xor cell a.tt) fun tt =>
     Bool.rec (motive:=fun _=>Bool) false
      (P5 cell m60 guard pz next0 ws a preCut0 pre post tt)
      (n3 ls a.tt tt)))
  rem pre preCut0
def Qz (m60 guard:ℕ) (next0:ℕ->ℕ->List J->Bool)
  (a:J) (preCut0:ℕ) (pre post:List J) (tt pz0:ℕ):Bool :=
 a9 (Nat.land a.hi a.s1) fun zs0 =>
 a9 (Nat.lor (Nat.lor preCut0 (e3 post)) zs0) fun baseZ0 =>
  let mk:=fun (k:J->List J->Bool) =>
   a9 (Nat.xor m60 a.lo) fun zlo =>
   a9 (Nat.xor m60 a.hi) fun zhi =>
    i1 pre post fun r=>k ⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩ r
  e4
   (Bool.rec (motive:=fun _=>Bool) false
    (mk fun nw r=>next0 tt pz0 (nw::r))
    (Nat.beq baseZ0 m60))
   (a9 (Nat.sub pz0 a.c) fun pza =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>next0 tt pza (nw::a::r))
      (Nat.beq (Nat.lor baseZ0 a.s0) m60))
     (Nat.beq (Nat.land pza guard) guard))
def P4 (cell m60 guard pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (preCut0:ℕ) (pre post:List J) (tt:ℕ):Bool :=
 a9 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Qz m60 guard next0 a preCut0 pre post tt pz0)
    (g1 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def P3 (cell m60 guard ls pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem pre:List J) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (a9 (Nat.xor cell a.tt) fun tt =>
     Bool.rec (motive:=fun _=>Bool) false
      (P4 cell m60 guard pz next0 ws a preCut0 pre post tt)
      (n3 ls a.tt tt)))
  rem pre preCut0
def p6 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List J) (a:J) (preCut0:ℕ) (r post:List J):List e6 :=
 let tt:=Nat.xor cell a.tt
 if !n3 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !g1 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:J:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (b8 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def m5 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List e6
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  p6 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  m5 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
lemma Sm (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List J)
  (a:J) (preCut0:ℕ) (r post:List J) (hgt:maxNext < sz) :
  p6 cell m60 guard maxNext sz ls pz ws a preCut0 r post=[]:=by
 unfold p6
 have h1:Nat.ble sz maxNext=false:=r4 (by omega)
 have h2:Nat.ble (Nat.succ sz) maxNext=false:=r4 (show maxNext < sz+1 by omega)
 simp only [h1,h2,Bool.false_and,Bool.false_eq_true,↓reduceIte,List.append_nil]
 split
 . rfl
 . split
   . rfl
   . split <;> rfl
lemma Tl (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List J) (hgt:maxNext < sz) :
  ∀ rem pre preCut0,m5 cell m60 guard maxNext sz ls pz ws rem pre preCut0=[]:=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih=>intro pre preCut0;simp [m5,Sm _ _ _ _ _ _ _ _ _ _ _ _ hgt,ih]
theorem Xh (cell m60 guard maxNext ls pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J) :
  ∀ rem pre preCut0,Ag cell m60 guard ls pz next0 ws rem pre preCut0 =
   (m5 cell m60 guard maxNext maxNext ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 have hble1:Nat.ble maxNext maxNext=true:=Nat.ble_eq_true_of_le (Nat.le_refl _)
 have hble2:Nat.ble (Nat.succ maxNext) maxNext=false:=r4 (show maxNext < maxNext+1 by omega)
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool) (Ag cell m60 guard ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (a9 (Nat.xor cell a.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (P5 cell m60 guard pz next0 ws a preCut0 pre post tt) (n3 ls a.tt tt))=_
  rw [e7,ih]
  have hone:(a9 (Nat.xor cell a.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (P5 cell m60 guard pz next0 ws a preCut0 pre post tt) (n3 ls a.tt tt)) =
   (p6 cell m60 guard maxNext maxNext ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws):=by
   unfold P5 Ra p6
   simp only [g2,e7,w9,o5,hble1,hble2,Bool.true_and,Bool.false_and]
   cases n3 ls a.tt (Nat.xor cell a.tt)
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
     cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
     . simp
     . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
       cases g1 cell (Nat.xor cell a.tt) ws
       . simp
       . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
         cases Nat.beq (Nat.lor (Nat.lor preCut0 (b8 false post)) (Nat.land a.hi a.s1)) m60 <;> simp
  rw [hone];simp only [m5,List.any_append];exact q5 _ _
theorem Cj (cell m60 guard maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List J->Bool) (ws:List J) (hlt:sz < maxNext) :
  ∀ rem pre preCut0,P3 cell m60 guard ls pz next0 ws rem pre preCut0 =
   (m5 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 have hble1:Nat.ble sz maxNext=true:=Nat.ble_eq_true_of_le (by omega)
 have hble2:Nat.ble (Nat.succ sz) maxNext=true:=Nat.ble_eq_true_of_le (show sz+1 ≤ maxNext by omega)
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool) (P3 cell m60 guard ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (a9 (Nat.xor cell a.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (P4 cell m60 guard pz next0 ws a preCut0 pre post tt) (n3 ls a.tt tt))=_
  rw [e7,ih]
  have hone:(a9 (Nat.xor cell a.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (P4 cell m60 guard pz next0 ws a preCut0 pre post tt) (n3 ls a.tt tt)) =
   (p6 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws):=by
   unfold P4 Qz p6
   simp only [g2,e7,w9,i2,o5,hble1,hble2,Bool.true_and]
   cases n3 ls a.tt (Nat.xor cell a.tt)
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
     cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
     . simp
     . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
       cases g1 cell (Nat.xor cell a.tt) ws
       . simp
       . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append]
         congr 1
         . cases Nat.beq (Nat.lor (Nat.lor preCut0 (b8 false post)) (Nat.land a.hi a.s1)) m60 <;> simp
         . cases Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) guard) guard <;>
           cases Nat.beq (Nat.lor (Nat.lor (Nat.lor preCut0 (b8 false post)) (Nat.land a.hi a.s1)) a.s0) m60 <;> simp
  rw [hone];simp only [m5,List.any_append];exact q5 _ _
def R1 (cell target m60 guard:ℕ) (nk:ℕ)
  (next0:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 a9 (x3 ws) fun sz =>
  a9 (Nat.succ nk) fun maxNext =>
   e4 (n2 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (R0 cell m60 guard maxNext sz ls pz next0 ws ws [] 0)
      (N9 cell m60 guard ls pz next0 ws ws [] 0)
      (Nat.beq sz (Nat.succ maxNext)))
     (Nat.beq (e3 ws) m60))
def R6 (cell target m60 guard:ℕ) (nk:ℕ)
  (next0 next1:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 a9 (x3 ws) fun sz =>
  a9 (Nat.succ nk) fun maxNext =>
   e4 (n2 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) false
        (e4 (Z7 cell m60 guard maxNext sz ls pz next1 ws ws [] 0)
           (P3 cell m60 guard ls pz next0 ws ws [] 0))
        (Nat.ble sz maxNext))
       (e4 (Z5 cell m60 guard ls pz next1 ws ws [] 0)
          (P3 cell m60 guard ls pz next0 ws ws [] 0))
       (Nat.beq (Nat.succ sz) maxNext))
      (e4 (Z6 cell m60 guard ls pz next1 ws ws [] 0)
         (Ag cell m60 guard ls pz next0 ws ws [] 0))
      (Nat.beq sz maxNext))
     (Bool.rec (motive:=fun _=>Bool) false
      (N9 cell m60 guard ls pz next0 ws ws [] 0)
      (Nat.beq (e3 ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def n1 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool) :=
 Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
  (fun _ _ ws=>n2 target ws,fun _ _ ws=>n2 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
    (fun _ _ ws=>n8 false target ngoal ws,fun _ _ ws=>n8 true target ngoal ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
      (fun _ _ ws=>q9 false cell target ngoal ws,fun _ _ ws=>q9 true cell target ngoal ws)
      (fun k2 _ =>
       Prod.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
        (fun ih0 ih1 =>
         (R1 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0,
          R6 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0 ih1))
        ih)
      k1)
    k)
def f7 (cell target ngoal m60 guard:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List J):Bool :=
 if nb then (n1 cell target ngoal m60 guard k).2 ls pz ws
 else (n1 cell target ngoal m60 guard k).1 ls pz ws
theorem Ba (cell target ngoal m60 guard k:ℕ) :
  n1 cell target ngoal m60 guard (k+3) =
   (R1 cell target m60 guard (k+2)
    (n1 cell target ngoal m60 guard (k+2)).1,
    R6 cell target m60 guard (k+2)
    (n1 cell target ngoal m60 guard (k+2)).1
    (n1 cell target ngoal m60 guard (k+2)).2):=rfl
def j2 (cell m60 guard nk:ℕ) (p:Bool×e6):List (Bool×e6) :=
 let sz:=x3 p.2.ws
 let maxNext:=Nat.succ nk
 if !p.1||Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (b8 false p.2.ws) m60 then
   (g0 cell m60 guard false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (g0 cell m60 guard true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (m5 cell m60 guard maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
theorem By (cell target ngoal m60 guard k2:ℕ) (p:Bool×e6) :
  f7 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws =
   (n2 target p.2.ws||(j2 cell m60 guard (Nat.succ (Nat.succ k2)) p).any
    (fun q=>f7 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)):=by
 cases hnb:p.1
 . unfold f7 j2
   simp only [hnb,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,Ba]
   unfold R1
   simp only [g2,i2,e7,o5,Ti]
   congr 1
   cases hc:Nat.beq (b8 false p.2.ws) m60
   . simp
   . simp only [↓reduceIte,List.any_map,Function.comp_def]
     cases hsz:Nat.beq (x3 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . simp
     . simp only [↓reduceIte];rw [Nat.beq_eq.mp hsz]
       exact Ci cell m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz
        (n1 cell target ngoal m60 guard (Nat.succ (Nat.succ k2))).1 p.2.ws p.2.ws [] 0
 . unfold f7 j2
   simp only [hnb,↓reduceIte,Bool.not_true,Bool.false_or,Ba]
   unfold R6
   simp only [g2,i2,e7,o5]
   congr 1
   generalize x3 p.2.ws=sz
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
           have hgt:maxNext+1 < sz:=by have:=Q8 hble;omega
           rw [Sf _ _ _ _ _ _ _ _ _ hgt,Tl _ _ _ _ _ _ _ _ (by omega)];rfl
         . simp only [↓reduceIte]
           have hle:sz ≤ maxNext:=Nat.le_of_ble_eq_true hble
           rw [Wa cell m60 guard maxNext sz p.2.ls p.2.pz _ p.2.ws (by omega),
             Cj cell m60 guard maxNext sz p.2.ls p.2.pz _ p.2.ws (by omega)]
       . simp only [↓reduceIte]
         have h1:Nat.succ sz=maxNext:=Nat.beq_eq.mp hsz1
         rw [Vy cell m60 guard maxNext p.2.ls p.2.pz _ p.2.ws sz h1,
           Cj cell m60 guard maxNext sz p.2.ls p.2.pz _ p.2.ws (by omega)]
     . simp only [↓reduceIte]
       rw [Nat.beq_eq.mp hszEq]
       rw [Vz cell m60 guard maxNext p.2.ls p.2.pz _ p.2.ws,
         Xh cell m60 guard maxNext p.2.ls p.2.pz _ p.2.ws]
   . simp only [↓reduceIte]
     cases hc:Nat.beq (b8 false p.2.ws) m60
     . simp
     . simp only [↓reduceIte,List.any_map,Function.comp_def]
       rw [Nat.beq_eq.mp hszT]
       exact Ci cell m60 guard maxNext p.2.ls p.2.pz
        (n1 cell target ngoal m60 guard (Nat.succ (Nat.succ k2))).1 p.2.ws p.2.ws [] 0
theorem Uf (cell target ngoal m60 guard k2:ℕ) (p:Bool×e6) :
  f7 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (n2 target p.2.ws||(j2 cell m60 guard (Nat.succ (Nat.succ k2)) p).any
    (fun q=>f7 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 rw [By];exact id
theorem Tg (cell target ngoal m60 guard k:ℕ) (nb:Bool) (st0:e6) :
  (n2 target st0.ws||(j2 cell m60 guard (k+2) (nb,st0)).any
   (fun q=>f7 cell target ngoal m60 guard (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   f7 cell target ngoal m60 guard (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have:=By cell target ngoal m60 guard k (nb,st0)
 dsimp only at this;rw [this];exact id
theorem Ao (cell target ngoal m60 guard k2:ℕ) (ps:List (Bool×e6))
  (hgoal:ps.all (fun p=>!n2 target p.2.ws)=true)
  (hkids:(ps.flatMap (j2 cell m60 guard (Nat.succ (Nat.succ k2)))).all
   (fun q=>!f7 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!f7 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at hgoal hkids ⊢
 intro p hp
 have hg:n2 target p.2.ws=false:=by simpa using hgoal p hp
 rw [Bool.not_eq_true']
 cases h:f7 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso
   have himp:=Uf cell target ngoal m60 guard k2 p h
   rw [hg,Bool.false_or,List.any_eq_true] at himp
   obtain ⟨q,hq,hnq⟩:=himp
   have hm:q ∈ ps.flatMap (j2 cell m60 guard (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩
   have:=hkids q hm
   simp [hnq] at this
theorem w3 (cell target ngoal m60 guard k2:ℕ) (rs:List e6)
  (hgoal:rs.all (fun s=>!n2 target s.ws)=true)
  (hkids:(rs.flatMap (fun s=>j2 cell m60 guard (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!f7 cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!f7 cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Ao cell target ngoal m60 guard k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using hgoal)
  (by simpa [List.flatMap_map,Function.comp] using hkids)
 simpa [List.all_map,Function.comp] using h1
def d3 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def p7 (m60 guard binit k:ℕ) (l:List J):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (d3 l)) guard) guard &&
 Nat.beq (b8 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then o8 m60 l else true)
end FastEval
section Soundness
def F0 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,c0 x l ≤ 1/\(c0 x l=1->P l)
structure c6 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=l7 pairs w.tt
 hhi:w.hi=l6 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:F0 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:F0 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma q2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c6 M pairs lanes w) :
  F0 w.c lanes.length (fun l=>d4 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ w5 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,E7]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=R7 ha1 hb1
 refine ⟨h1,fun he=>(n5 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma t7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c6 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,m9,m8]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma J6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c6 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,m9,m8]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma E2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c6 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,m9,m8]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Vc {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:c6 M pairs lanes a) (hb:c6 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  c6 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [m3,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Uz]
 . rw [ha.hhi,hb.hhi,Ux]
 . refine ⟨w5 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [E7]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=R7 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [m3]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨D9 ha.hb.1,fun l hl=>?_⟩
   rw [t8]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=R2 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [m3,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Vx {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:c6 M pairs lanes a) (hb:c6 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  c6 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [n0,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Vv]
 . rw [ha.hhi,hb.hhi,Vm]
 . refine ⟨D9 ha.ha.1,fun l hl=>?_⟩
   rw [t8]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=R2 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [n0,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨w5 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [E7]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=R7 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [n0]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,t9 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,t9 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Vd {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:J}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:c6 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  c6 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Va (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Uy (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,m9,m8]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [E6 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [E6 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Rv {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:c6 M pairs lanes a) (hb:c6 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c0 (a.c&&&b.c) l ≤ c0 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,t8,E7]
 . exact Sl h1 h2 h3 h4
 . exact Sv h1 h2 h3 h4
lemma Ut (M p q a b z:ℕ) (hz:z ∈ d1 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Vb (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d5 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d5,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma z7 (M p q a b z:ℕ) (hz:z ∈ d1 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Um (M p q a b z:ℕ) (hz:z ∈ d1 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma y9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List J} (hwf:∀ w ∈ ws,c6 M pairs lanes w)
  (h:f2 (d1 M) (d5 M) target nu zs (ws.map J.tt).toFinset) :
  b8 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [q3,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Rm (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Ut M pairs[r].1 pairs[r].2) (Vb M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [E2 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c8 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [E2 (hwf w hw)] at hwr;simp [hr] at hwr
lemma Q1 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List J} (hwf:∀ w ∈ ws,c6 M pairs lanes w)
  (h:f2 (d1 M) (d5 M) target 0 zs (ws.map J.tt).toFinset) :
  b8 false ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [q3,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Rn (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (z7 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [t7 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c8 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [t7 (hwf w hw)] at hwr;simp [hr] at hwr
lemma E1 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (hnd:(ws.map J.tt).Nodup)
  (hwf:∀ w ∈ ws,c6 M pairs lanes w)
  (h:f2 (d1 M) (d5 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k+1) :
  b8 false ws=2^pairs.length - 1:=by
 have hcard_le:=m0 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [q3,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Q0 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (z7 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [t7 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c8 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [t7 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Rh {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),f2 (d1 M) (d5 M) target nu zs s->s.card=zs.length ->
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
    have htcard:=m0 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w,hw,hd⟩:=Q0 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (z7 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases z7 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases z7 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Um M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
        . have hRrest:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
          have hSrest:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
          exact ⟨R',S',hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),hdisj,hcov⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=m0 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
    obtain ⟨w,hw,hd⟩:=Q0 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (z7 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma K6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List J) (hwf:∀ w ∈ rest,c6 M pairs lanes w)
  (R S:Finset ℕ) (r0 sA:ℕ)
  (hR:R ⊆ (rest.map J.tt).toFinset) (hS:S ⊆ (rest.map J.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor r0 sA) (b8 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,e5,e5]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,q3,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [E2 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [E2 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(c8 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(c8 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [E2 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Rp {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List J),(ws.map J.tt).Nodup->(∀ w ∈ ws,c6 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (r0 sA:ℕ),
   R ⊆ (ws.map J.tt).toFinset->S ⊆ (ws.map J.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) ->
   z4 (2^pairs.length - 1) ws r0 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S r0 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,e5];apply Nat.eq_of_testBit_eq;intro r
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
  have hwf_r:∀ x ∈ rest,c6 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (t4 (Nat.land w.hi w.s1) (fun wA=>t4 (x0 rest) (fun suf =>
   fun r0 sA=>Bool.rec (a9 (Nat.lor r0 w.s0) (fun r1=>a9 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (e4
     (Bool.rec false (z4 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (z4 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (z4 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (z4 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 r0))))
    true (Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1))))) r0 sA=true
  simp only [K9,g2,e7,K7]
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
     rw [e5,Nat.testBit_lor,t7 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length ≤ r->r0.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [e5,Nat.testBit_lor,e9,J6 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor r0 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [e5,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [e5,Nat.testBit_lor,t7 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),r0.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [e5,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [e5,Nat.testBit_lor,e9,J6 hwf_w];simp [hr,hu1,hu2]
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
       . right;left;rw [e5,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,e5,Nat.testBit_lor,t7 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [e5,Nat.testBit_lor,e9,J6 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=K6 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
         . left;rw [e5,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [e5,Nat.testBit_lor,t7 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,e5,Nat.testBit_lor,e9,J6 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=K6 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,i2,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map J.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=K6 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map J.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=K6 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma P9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (hnd:(ws.map J.tt).Nodup)
  (hwf:∀ w ∈ ws,c6 M pairs lanes w)
  (h:f2 (d1 M) (d5 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k) :
  o8 (2^pairs.length - 1) ws=true:=by
 unfold o8;rw [e7,o5]
 by_cases h0:Nat.beq (b8 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=m0 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=E1 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Rh hp zs nu (ws.map J.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Rp ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma Q2 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (hnd:(ws.map J.tt).Nodup)
  (h:f2 (d1 M) (d5 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length ≤ 1) :
  n8 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=J4 hnd h
  simp [n8,i2,ha]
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
     simp only [d1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [n8,i2,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [n8,i2,Bool.or_eq_true,Nat.beq_eq,e9];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [n8,i2,Bool.or_eq_true,Nat.beq_eq,e5];right;rw [h1,h2,Nat.or_comm,← he]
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
     obtain ⟨x,rfl,hx⟩:=J4 hnd hs'
     simp only [d5,Finset.mem_filter,Finset.mem_singleton] at hz
     have hae:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
     simp [n8,i2,hx,hae]
lemma Bb {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (hnd:(ws.map J.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:f2 (d1 M) (d5 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length ≤ 2) :
  q9 nb M target (M^^^target) ws=true:=by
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
 . have hr1:=Q2 hnd h h1
   cases ws with
   | nil=>simp [n8] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [q9,n8] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [n8,i2,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [q9,g2,i2,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [n8] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=m0 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    have hex2:∃ isU1 isU2 s1 d2,
      isU1.toNat+isU2.toNat ≤ nb.toNat /\
      l4 (d1 M) (d5 M) isU1 (ws.map J.tt).toFinset z1 s1 /\
      l4 (d1 M) (d5 M) isU2 s1 z2 d2/\d2={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨d2,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩ | ⟨hp1,hs1,⟨d2,⟨hs2,htl⟩ | ⟨hp2,hs2,htl⟩⟩⟩⟩
     . exact ⟨false,false,s1,d2,by simp,hs1,hs2,htl⟩
     . exact ⟨false,true,s1,d2,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,false,s1,d2,by simp;omega,hs1,hs2,htl⟩
     . exact ⟨true,true,s1,d2,by cases nb <;> simp at hp1 hp2,hs1,hs2,htl⟩
    obtain ⟨isU1,isU2,s1,d2,hnu12,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩:=hex2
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
       simp only [q9,g2,i2,Bool.or_eq_true,Nat.beq_eq,e9,e5]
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
        simp only [q9,g2,i2,Bool.or_eq_true,Nat.beq_eq,e9,e5,o1]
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
        simp only [q9,g2,i2,Bool.or_eq_true,Nat.beq_eq,e9,e5,o1]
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
       simp only [q9,g2,i2,Bool.or_eq_true,Nat.beq_eq,e9,e5]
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
def e2 (ws:List J) (l:ℕ):ℕ:=(ws.map fun w=>c0 w.c l).sum
lemma Sb {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (hnd:(ws.map J.tt).Nodup) (hwf:∀ w ∈ ws,c6 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  e2 ws l ≤ ((ws.map J.tt).toFinset.filter (fun t=>d4 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [e2]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c6 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(q2 hwf_w).2 l hl
  simp only [e2,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map J.tt).toFinset.filter (fun t=>d4 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:d4 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold e2 at iht;omega
  . have hc0:c0 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
def l5 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List J):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  c0 pz l ≤ 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu ≤ 1 /\
   h7 (d1 M_l) (d5 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,f4 M_l av (w.tt&&&M_l)) /\
   c0 pz l+lb_l+e2 ws l=32+u+k
lemma Sn {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List J}
  (h:l5 avM_fn lanes k nu2 pz ws) (hle:nu1 ≤ nu2) :
  l5 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩
 obtain ⟨h62,u,un,av,hun,hr,hav,heq⟩:=h.2 l hl
 exact ⟨h62,u,un,av,by omega,hr,hav,heq⟩
lemma E4 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f6 (d1 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List J}
  (hnd:(ws.map J.tt).Nodup) (hwf:∀ w ∈ ws,c6 M pairs lanes w)
  (hinv:l5 avM_fn lanes k nu pz ws)
  (htr:f2 (d1 M) (d5 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length ≤ k) :
  pz&&&f8 lanes.length=f8 lanes.length:=by
 rw [t6 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map J.tt).toFinset,f4 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Al hsub_l ht0_l ht1_l zs nu (ws.map J.tt).toFinset av htr hav_fs
 have hb_all:=Bg hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2 ≤ u+m:=by
  by_contra hlt
  exact hno (K0 hb_all (by omega) hun)
 have hfc:=Sb hnd hwf hl
 omega
lemma Rx {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List J} {a b:J} :
  ∀ (l1 acc:List J) (accCut:ℕ) (post:List J) (c:e6),
   (c ∈ g7 cell m60 guard d maxNext sz ls pz ws a b (c8 d a) (c8 d b)
      (Nat.lor accCut (b8 d l1)) (g6 pre (l1.reverse++acc) post) post false \/
    c ∈ g7 cell m60 guard d maxNext sz ls pz ws a b (c8 d a) (c8 d b)
      (Nat.lor accCut (b8 d l1)) (g6 pre (l1.reverse++acc) post) post true) ->
   c ∈ f3 cell m60 guard d maxNext sz ls pz ws a (c8 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,f3,List.mem_append,List.reverse_nil,u4,e5,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,f3,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c8 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,h8,e5,Nat.or_assoc] using hc
lemma Ry {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List J} {a b:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (l1 post:List J) (c:e6),
   (c ∈ g7 cell m60 guard d maxNext sz ls pz ws a b (c8 d a) (c8 d b)
      (Nat.lor (Nat.lor accCut (b8 d l0)) (b8 d l1)) (g6 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ g7 cell m60 guard d maxNext sz ls pz ws a b (c8 d a) (c8 d b)
      (Nat.lor (Nat.lor accCut (b8 d l0)) (b8 d l1)) (g6 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ g0 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,g0,List.mem_append,List.reverse_nil,u4,e5,Nat.or_zero] at hc ⊢
  left;exact Rx l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,g0,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c8 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,h8,e5,Nat.or_assoc] using hc
lemma Te {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List J} {a:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (post:List J) (c:e6),
   c ∈ p6 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut (b8 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ m5 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,m5,List.mem_append,List.reverse_nil,u4,e5,Nat.or_zero] at hc ⊢
  left;exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,m5,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut y.s0) post c
  simpa [List.reverse_cons,List.append_assoc,h8,c8,e5,Nat.or_assoc] using hc
lemma Bk {l1 l2:List J} (hp:l1.Perm l2) (l:ℕ):e2 l1 l=e2 l2 l :=
 (hp.map _).sum_eq
lemma Rl {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List J} {a b nw:J} (isOr:Bool)
  (hwf_a:c6 M pairs lanes a) (hwf_b:c6 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ d1 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:l5 avM_fn lanes (k+1) nu pz ws)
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
  l5 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,c0 pz0 l ≤ 62 /\
   c0 pz0 l+c0 nw.c l=c0 pz l+c0 (a.c&&&b.c) l):=by
 have hac_bl:=q2 hwf_a
 have hbc_bl:=q2 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=D9 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact w5 (w5 hwf_a.ha.1 hwf_b.ha.1) (D9 hwf_a.hb.1)
  . exact w5 (D9 hwf_a.ha.1) (w5 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,c0 nw.c l ≤ 1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,t8,E7]
  . exact Tk h1 h2 h3 h4
  . exact Tm h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,c0 (a.c&&&b.c) l ≤ 1:=by
  intro l hl;rw [t8]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (R2 h1 h2).1
 have hadd:=Aq lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=i9 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Rv hwf_a hwf_b isOr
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
    h7 (d1 M_l) (d5 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),f4 M_l av' (w.tt&&&M_l)) /\
    c0 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+e2 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:e2 ws l=c0 a.c l+c0 b.c l+e2 r l:=by
   rw [Bk hperm l];simp only [e2,List.map_cons,List.sum_cons];omega
  have hsum_nwr:e2 (nw::r) l=c0 nw.c l+e2 r l:=by
   simp only [e2,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:c0 a.c l=0/\c0 b.c l=0
  . rcases Ax av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,hun,At hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:c0 (a.c&&&b.c) l=0:=by rw [t8,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,hun,Av hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:c0 (a.c&&&b.c) l=0:=by rw [t8,hboth0.1,hboth0.2];rfl
        omega
  . have hone:c0 a.c l=1\/c0 b.c l=1:=by omega
    have hz_in:f4 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (n5 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [m3,h0];left;simp
         . rw [n0,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [m3,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [n0,h1,Nat.or_comm,t9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (n5 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [m3,h0];left;simp
         . rw [n0,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [m3,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [n0,h1,t9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,hun,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Tj hca1 hcb1).2 hone
      rw [t8] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=i9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:e2 (nw::b::r) l=c0 b.c l+e2 (nw::r) l:=by
    simp only [e2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=i9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:e2 (nw::a::r) l=c0 a.c l+e2 (nw::r) l:=by
    simp only [e2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=i9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=i9 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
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
lemma Rq {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List J} {a nw:J}
  (hwf_a:c6 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d5 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:l5 avM_fn lanes (k+1) 1 pz ws)
  (hge32:∀ l < lanes.length,32 ≤ c0 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  l5 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,c0 pz0 l ≤ 62/\c0 pz0 l=c0 pz l - c0 a.c l):=by
 have hac_bl:=q2 hwf_a
 have hsub0:=i9 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 ≤ 1 /\
    h7 (d1 M_l) (d5 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),f4 M_l av' (w.tt&&&M_l)) /\
    c0 (pz - a.c) l+lb_l+e2 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:e2 ws l=c0 a.c l+e2 r l:=by
   rw [Bk hperm l];simp only [e2,List.map_cons,List.sum_cons]
  have hsum_nwr:e2 (nw::r) l=c0 a.c l+e2 r l:=by
   simp only [e2,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:c0 a.c l=0
  . rcases Ay (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,At hr_av,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Aw hr_av ha' hz',?_,by omega⟩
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
    have hz_in:f4 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,E6 (hL_sub _ hmem)]
     rcases (n5 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
 . have hsa:=i9 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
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
lemma Tx {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f6 (d1 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (hnd:(ws.map J.tt).Nodup) (hwf:∀ w ∈ ws,c6 M pairs lanes w)
  (hinv:l5 avM_fn lanes (k+3) nb.toNat pz ws)
  (hpor:h9 (d1 M) (d5 M) target nb.toNat ls zs (ws.map J.tt).toFinset)
  (hle:zs.length ≤ k+3) (hng:ws.map J.tt≠[target]) :
  ∃ (c:e6) (nb':Bool),
   (if !nb||Nat.beq ws.length (k+4) then
     b8 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ g0 M (2^pairs.length - 1) (f8 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ g0 M (2^pairs.length - 1) (f8 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ m5 M (2^pairs.length - 1) (f8 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length ≤ k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,c6 M pairs lanes w) /\
    l5 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    h9 (d1 M) (d5 M) target nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have htr:=j3 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=J4 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=f8 lanes.length
  have hge32:∀ l < lanes.length,32 ≤ c0 pz l :=
   (t6 lanes.length pz hinv.1).mp (E4 hL_ok hnd hwf hinv htr hle)
  have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at hle;omega
  have hmem_chk:∀ (nu_c:ℕ) (rest:Finset ℕ) (htl_tr:f2 (d1 M) (d5 M) target nu_c zs' (insert z rest))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List J),
    (cws.map J.tt).Nodup->(∀ w ∈ cws,c6 M pairs lanes w) ->
    (cws.map J.tt).toFinset=insert z rest ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ p0 m60 chkT chkS cls cpz cws:=by
   intro nu_c rest htl_tr chkT chkS cls cpz cws hnc hwfc hfc hT hS
   unfold p0;cases chkT
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=P9 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=E1 hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases hpor with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
            ⟨hpos,⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩⟩
  . have htl_tr:=j3 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have htr_card:=m0 htl_tr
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
      z ∈ d1 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      h9 (d1 M) (d5 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List J,(cws.map J.tt).Nodup->(∀ w ∈ cws,c6 M pairs lanes w) ->
       (cws.map J.tt).toFinset=insert z rest->b8 d cws=m60) ->
      ∃ c ∈ g0 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length ≤ k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,c6 M pairs lanes w) /\
        l5 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        h9 (d1 M) (d5 M) target nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 post hnu_le hws hset hz' hpor_ab htl_por_out hcut_c
     have htl_tr_out:=j3 htl_por_out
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
     have hwf_a:c6 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:c6 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,c6 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:g1 M z ws=true :=
      Bi hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:f5 ls a.tt b.tt z=true:=w8 ls a.tt b.tt z hpor_ab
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
     have hwf_nw:c6 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact Vc hwf_a hwf_b
      . subst hz_eq;exact Vx hwf_a hwf_b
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
     have hli:=Rl (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm (Sn hinv hnu_le) hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map J.tt).Nodup/\(∀ w ∈ cws,c6 M pairs lanes w) /\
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
     have hstep_inv':l5 avM_fn lanes (k+2) nu_out cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=E4 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr_out) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [t6 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(t6 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hsub_le:c0 cpz l ≤ c0 pz0 l:=by
       rw [hcpz_eq]
       have hac_bl:=q2 hwf_a;have hbc_bl:=q2 hwf_b
       have h31:∀ j < lanes.length,31 ≤ c0 pz0 j:=by
        intro j hj
        have hq:c0 pz0 j+c0 nw.c j=c0 pz j+c0 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=hge32 j hj
        have:=(q2 hwf_nw).2 j hj |>.1
        omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(i9 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(i9 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=i9 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=i9 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=h31 j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have hcut:b8 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (b8 d l0)) (b8 d l1)) (b8 d post)=b8 d r:=by
      simp [r,w6,Nat.or_assoc]
     have hbin:⟨z,cpz,cws⟩ ∈ g7 M m60 gd d (k+3) ws.length ls pz ws a b (c8 d a) (c8 d b)
       (Nat.lor (Nat.lor 0 (b8 d l0)) (b8 d l1)) r post isOr:=by
      unfold g7
      have hpor':f5 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e9,e5,← hz_eq] using hpor_b
      have hfr':g1 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e9,e5,← hz_eq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
      have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b8 d l0)) (b8 d l1)) (b8 d post)) (if d then zs1 else zs0) =
        c8 d nw|||b8 d r:=by
       rw [hbase_cut,e5,Nat.or_comm];cases d <;> rfl
      have hnw_eq:(⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
        if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
        if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
        Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
        Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
        if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
        if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
        Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩:J)=nw:=by
       cases isOr <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,za,zb,zc,e9,e5,o1]
      have hz_if:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       cases isOr <;> simp [hz_eq]
      have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))=pz0:=by
       cases isOr <;> rfl
      simp only [hpz0_if,hcond_pz0,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b8 d l0)) (b8 d l1)) (b8 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        c8 d nw|||b8 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,e9,e5,o1] using hbase_eq
      rw [hnw_eq,hz_if,hbase_if]
      simp only [List.mem_append]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
      . subst hcws_eq;subst hcpz_eq
        left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (c8 d nw|||b8 d r) m60=true:=by simpa [Nat.beq_eq,h8] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c8 d nw|||b8 d r) (c8 d b)) m60=true:=by
         rw [Nat.beq_eq,e5,← hcut,h8,h8]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (c8 d nw).testBit i <;> cases (b8 d r).testBit i <;> cases (c8 d b).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c8 d nw|||b8 d r) (c8 d a)) m60=true:=by
         rw [Nat.beq_eq,e5,← hcut,h8,h8]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (c8 d nw).testBit i <;> cases (b8 d r).testBit i <;> cases (c8 d a).testBit i <;> rfl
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
       apply Ry l0 [] 0 l1 post ⟨z,cpz,cws⟩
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
    . have hcut_ws:b8 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
       . cases nb with
         | false=>exact Q1 hp hwf htr
         | true=>simp at hnb0
       . exact E1 hp hnd hwf htr hle (Nat.beq_eq.mp htight)
      have htl_por0:h9 (d1 M) (d5 M) target 0 z zs' (insert z rest):=by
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
         exact Rs htl_por hclen
      have hcut_child:∀ (cws:List J),(cws.map J.tt).Nodup->(∀ w ∈ cws,c6 M pairs lanes w) ->
        (cws.map J.tt).toFinset=insert z rest->b8 false cws=m60:=fun cws _ hwfc hfc =>
       Q1 hp hwfc (hfc ▸ j3 htl_por0)
      obtain ⟨l0,l1,post,hws | hws⟩:=Bx hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws hs hz hpor_pair htl_por0 hcut_child
        exact ⟨c,false,by simp [hmono,hcut_ws,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) hws (by rw [hs,Finset.pair_comm]) (Bv M wa.tt wb.tt ▸ hz) (by tauto) htl_por0 hcut_child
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
      obtain ⟨l0,l1,post,hws | hws⟩:=Bx hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws hs hz hpor_pair htl_por (fun _ _ hwfc hfc=>y9 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) hws (by rw [hs,Finset.pair_comm]) (Bv M wa.tt wb.tt ▸ hz) (by tauto) htl_por (fun _ _ hwfc hfc=>y9 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,true,by simp [hne_len,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at hpos
    | true =>
     have htl_por0:h9 (d1 M) (d5 M) target 0 z zs' (insert z rest):=by simpa using htl_por
     have htl_tr0:=j3 htl_por0
     have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
     have htr_card:=m0 htl_tr0
     rw [Finset.card_insert_of_notMem hzr] at htr_card
     have ha_mem:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
     have hz_props:=Finset.mem_filter.mp hz
     have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
     have hws_le:ws.length ≤ k+3:=by
      rw [← List.length_map J.tt,← List.toFinset_card_of_nodup hnd,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have hfr:g1 M z ws=true :=
      Bi hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_u:n3 ls a.tt z=true:=Up ls a.tt z (by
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
     have hwf_a:c6 M pairs lanes a:=hwf a ha_in
     have hwf_r:∀ w ∈ r,c6 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     let nw:J:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
     have hwf_nw:c6 M pairs lanes nw:=by
      subst hzeq
      exact Vd (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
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
     have hli:=Rq (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
     have hwfc:∀ w ∈ cws,c6 M pairs lanes w:=by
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
     have hcpz_gd:cpz&&&gd=gd:=E4 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr0) hle'
     have hpz0_gd:(pz - a.c)&&&gd=gd:=by
      rw [t6 lanes.length (pz - a.c) hpz0_lt]
      intro l hl
      have h32c:=(t6 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
      cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=q2 hwf_a
        have hsa:=i9 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have hcut0:b8 false cws=m60:=Q1 hp hwfc (hfc ▸ htl_tr0)
     have hbase_cut:Nat.lor (Nat.lor 0 (b8 false l0)) (b8 false post)=b8 false r:=by
      simp [r,w6]
     have hun:⟨z,cpz,cws⟩ ∈ p6 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (b8 false l0)) r post:=by
      unfold p6
      have hpor':n3 ls a.tt (Nat.xor M a.tt)=true:=by simpa [o1,← hzeq] using hpor_u
      have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hfr':g1 M (Nat.xor M a.tt) ws=true:=by simpa [o1,← hzeq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
      have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,
        a.b,a.a,a.c⟩:J)=nw:=by
       simp [nw,hzeq,e9,o1]
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (b8 false l0)) (b8 false post)) (Nat.land a.hi a.s1) =
        c8 false nw|||b8 false r:=by
       rw [hbase_cut,e5,Nat.or_comm];rfl
      rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
      cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
      . left
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
        have hcut_b:Nat.beq (c8 false nw|||b8 false r) m60=true:=by simpa [Nat.beq_eq,h8] using hcut0
        simp [hle_b,hcut_b]
      . right
        have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c8 false nw|||b8 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,e5,← hcut0,h8,h8]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         change ((c8 false nw).testBit i||(b8 false r).testBit i||(c8 false a).testBit i) =
             ((c8 false nw).testBit i||((c8 false a).testBit i||(b8 false r).testBit i))
         cases (c8 false nw).testBit i <;> cases (b8 false r).testBit i <;> cases (c8 false a).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have hmem_un:⟨z,cpz,cws⟩ ∈ m5 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ m5 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply Te l0 [] 0 post ⟨z,cpz,cws⟩
       simpa [r] using hun
      rwa [← hws] at htmp
     have hne_cap:Nat.beq ws.length (k+4)=false:=by
      cases hb:Nat.beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [hne_cap,hmem_un,m60,gd],zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por0⟩
theorem Be {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f6 (d1 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,c6 M pairs lanes w) ->
   l5 avM_fn lanes k nb.toNat pz ws ->
   h9 (d1 M) (d5 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length ≤ k ->
   f7 M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=J4 hnd hpor
  cases nb <;> simp [f7,n1,Br,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . unfold f7 n1;simp only [Bool.false_eq_true,↓reduceIte];exact Q2 hnd (j3 hpor) hle
   . unfold f7 n1;simp only [↓reduceIte];exact Q2 hnd (j3 hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . unfold f7 n1;simp only [Bool.false_eq_true,↓reduceIte];exact Bb hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (j3 hpor) hle
    . unfold f7 n1;simp only [↓reduceIte];exact Bb hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (j3 hpor) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    apply Tg M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) k nb ⟨ls,pz,ws⟩
    rw [Bool.or_eq_true]
    by_cases hg:ws.map J.tt=[target]
    . left;simp [Br,hg]
    . right
      obtain ⟨c,nb',hmem,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Tx hp hL_ok hnd hwf hinv hpor hle hg
      unfold j2
      simp only [Vu]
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
def q6 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*q6 tt rest
def q7 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*q7 tt rest
lemma Sg (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  F0 (q6 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [q6],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold q6
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m2];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*q6 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e9] using he
    | succ l =>
     rw [m1]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*q6 tt rest)/64 =
       q6 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Sh (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  F0 (q7 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [q7],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold q7
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m2];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*q7 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e9] using he
    | succ l =>
     rw [m1]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*q7 tt rest)/64 =
       q7 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma E9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (hwf:∀ w ∈ ws,c6 M pairs lanes w) (hlen:ws.length ≤ 63) :
  d3 ws < 64^lanes.length /\
  ∀ l < lanes.length,c0 (d3 ws) l=e2 ws l/\e2 ws l ≤ ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [d3,e2,K3],by simp [e2]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c6 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=q2 hwf_w
  have hadd:=Aq lanes.length w.c (d3 rest) hc_bl.1 hlt_r (fun l hl=>by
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
def b2:ℕ:=68719476735
def e1:ℕ:=11172692135
lemma Un:b2=2^e8 - 1:=by decide +kernel
lemma u0 (r:ℕ):b2.testBit r=decide (r < e8):=by
 rw [Un,Nat.testBit_two_pow_sub_one]
def Bz:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Xg (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def r3:List (List Bool):=Bz.map Xg
def X:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Z4 (M:ℕ):Finset ℕ:=(X.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def a6 (M k:ℕ):Prop:=¬ f6 (d1 M) (d5 M) (e1&&&M) k 1 (Z4 M)
def A5 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (l7 pairs w.tt)&&Nat.beq w.hi (l6 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (q6 w.tt lanes)&&Nat.beq w.b (q7 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def D0 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=l7 pairs w
 let hi:=l6 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=q6 w lanes
 let b:=q7 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def n6:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then n6 xs acc else n6 xs (x::acc)
lemma K2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (h:A5 M pairs lanes w=true):c6 M pairs lanes w:=by
 unfold A5 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e9,e5,o1] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Sg w.tt lanes
 . rw [hb];exact Sh w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def d7 (J:List (List Bool)) (i:ℕ):ℕ:=p4 (J.map fun w=>w.getD i false)
theorem Tn (J:List (List Bool)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases J[r]? <;> simp
theorem o4 (J:List (List Bool)) (i r:ℕ) :
  (d7 J i).testBit r=(J.getD r []).getD i false:=by
 rw [d7,Q9,Tn]
theorem R5 {J:List (List Bool)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem R4 {J:List (List Bool)} {r:ℕ} (h:J.length ≤ r):J.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Tp {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem To {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Bn (J:List (List Bool)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < J.length
 . simp [h]
 . simp [h]
theorem R9 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):d7 (J.map (fun w=>step w g)) i=d7 J i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [o4,o4,Bn]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];rw [Tp (by rw [hl _ (R5 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [R4 (Nat.le_of_not_lt h)]
theorem Tz {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L ≤ i):d7 J i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [o4,Nat.zero_testBit]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (R5 h)];exact hi)
 . rw [R4 (Nat.le_of_not_lt h)];rfl
theorem Us {J:List (List Bool)} (hN:J.length=e8) (i r:ℕ) (hr:e8 ≤ r) :
  (d7 J i).testBit r=false:=by
 rw [o4,R4 (by omega)];rfl
lemma Bw {x:ℕ} (hx:∀ r,e8 ≤ r->x.testBit r=false):x&&&b2=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,u0]
 by_cases h:r < e8 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Ca {x:ℕ} (hx:∀ r,e8 ≤ r->x.testBit r=false):x|||b2=b2:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,u0]
 by_cases h:r < e8 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def S1 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2
theorem q8 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=e8) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < e8->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (e8 ≤ r->z.testBit r=false)) :
  d7 (J.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [o4,Bn]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte]
   have:=To (w:=J.getD r []) (g:=g)
   rw [hl _ (R5 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Cg:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def o7 (gs:List Gate):ℕ :=
 (gs.filter fun g=>Cg g.op).length
lemma Rj (C:Circuit):o7 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold o7 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 cases g.op <;> rfl
theorem Ub {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=e8) (av:Finset ℕ) (hinv:∀ i,f4 b2 av (d7 J i))
  (g:Gate) (hg:S1 g) :
  ∃ z,(f4 b2 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ d1 b2 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ d5 b2 a)) /\
   d7 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Us hN
 have hmk:∀ r,e8 ≤ r->b2.testBit r=false:=fun r hr=>by rw [u0];simp;omega
 have hmk':∀ r,r < e8->b2.testBit r=true:=fun r hr=>by rw [u0];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨b2,Or.inl (Or.inr (Or.inl rfl)),q8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),q8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨b2,Or.inl (Or.inr (Or.inl rfl)),q8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d7 J i,Or.inl (hinv i),q8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [o4,GateOp.eval],hi i r⟩
  . refine ⟨d7 J i,Or.inl (hinv i),q8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [o4,GateOp.eval],hi i r⟩
  . refine ⟨b2^^^d7 J i,?_,q8 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:b2^^^d7 J i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:b2^^^d7 J i=b2
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,d7 J i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,o4,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d7 J i&&&d7 J j,?_,q8 hl hN _ _ ?_⟩
    . by_cases hz0:d7 J i&&&d7 J j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d7 J i&&&d7 J j=b2
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,Bw (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,Bw (hi i)];exact hinv i
            . by_cases he:d7 J i=d7 J j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [o4,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨d7 J i|||d7 J j,?_,q8 hl hN _ _ ?_⟩
    . by_cases hz0:d7 J i|||d7 J j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:d7 J i|||d7 J j=b2
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,Ca (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,Ca (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:d7 J i=d7 J j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [o4,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨b2^^^d7 J i,?_,q8 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:b2^^^d7 J i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:b2^^^d7 J i=b2
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,d7 J i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,o4,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def F1 (gs:List Gate) (J:List (List Bool)):List (List Bool) :=
 gs.foldl (fun J g=>J.map (fun w=>step w g)) J
theorem Ug (gs:List Gate) :
  ∀ J,F1 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp [F1]
 | cons g gs ih=>intro J;show F1 gs (J.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Uh (gs:List Gate) (hg:∀ g ∈ gs,S1 g)
  (ht0:e1≠0) (ht1:e1≠b2) :
  ∀ (L:ℕ) (J:List (List Bool)) (av:Finset ℕ),(∀ w ∈ J,w.length=L)->J.length=e8 ->
   (∀ i,f4 b2 av (d7 J i))->∀ o,d7 (F1 gs J) o=e1 ->
   f6 (d1 b2) (d5 b2) e1 gs.length (o7 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Ub hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 hw0]
  have hN':(J.map (fun w=>step w g)).length=e8:=by simp [hN]
  have hnc_le:o7 gs ≤ o7 (g::gs):=by
   unfold o7;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hnot,a,ha,hz⟩
  . have hinv':∀ i,f4 b2 av (d7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [R9 hl g hi];exact hinv i
    exact Or.inl (w4 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) hnc_le)
  . have hinv':∀ i,f4 b2 (insert z av) (d7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [R9 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     w4 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) hnc_le⟩)
  . have hinv':∀ i,f4 b2 (insert z av) (d7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [R9 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:o7 (g::gs)=o7 gs+1:=by
     unfold o7;rw [List.filter_cons,if_pos (by simp [Cg,hnot])];simp
    have hsub:o7 (g::gs) - 1=o7 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     hsub.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Wb:r3.length=e8:=by decide +kernel
lemma Cf:∀ w ∈ r3,w.length=12:=by decide +kernel
lemma E3:e1≠0/\e1≠b2/\e1&&&b2=e1:=by decide +kernel
lemma Uw:(List.range 12).all (fun i =>
 let x:=d7 r3 i
 Nat.beq x 0||Nat.beq x b2||(X.map (fun u=>Nat.land u b2)).contains x)=true:=by decide +kernel
lemma Uv:p4 (Bz.map (fun p=>(11172692135:ℕ).testBit (6*p.1.val+p.2.val)))=e1:=by decide +kernel
def J9 (i j w:Nat):Nat :=
 t4 (Nat.pow 2 i) fun pi=>t4 (Nat.pow 2 j) fun pj =>
  Bool.rec (motive:=fun _=>Nat) (Nat.xor w (Nat.lor pi pj)) w (Bool.beq (Nat.beq (Nat.land w pi) 0) (Nat.beq (Nat.land w pj) 0))
lemma ql (i j w:Nat):J9 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold J9;rw [K9,K9,L1,L1];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Sr (i j w k:Nat) :
  (J9 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [ql]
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
def h6:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>J9 i j (h6 xs w)
def Q6:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Q6 xs)
theorem E0 (xs:List (Nat×Nat)) (w k:Nat) :
  (h6 xs w).testBit k=w.testBit (Q6 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Sr i j _ k).trans (ih _)
theorem Sp (xs:List (Nat×Nat)):Function.Injective (h6 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(Q6 xs).surjective k
 simpa only [E0] using congrArg (fun z:Nat=>z.testBit j) eq
theorem So (xs:List (Nat×Nat)) (a b:Nat) :
  h6 xs (a&&&b)=h6 xs a&&&h6 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [E0,Nat.testBit_land]
theorem Sy (xs:List (Nat×Nat)) (a b:Nat) :
  h6 xs (a|||b)=h6 xs a|||h6 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [E0,Nat.testBit_lor]
theorem Sq (xs:List (Nat×Nat)) (a b:Nat) :
  h6 xs (a^^^b)=h6 xs a^^^h6 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [E0,Nat.testBit_xor]
theorem Si (xs:List (Nat×Nat)):h6 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [E0]
theorem Rt (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  f6 (d1 m) (d5 m) g k nu s ->
  f6 (d1 (h6 xs m)) (d5 (h6 xs m))
   (h6 xs g) k nu (s.image (h6 xs)):=by
 let f:=h6 xs
 have fi:Function.Injective f:=Sp xs
 have z0:f 0=0:=Si xs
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
      . exact Finset.mem_insert.mpr (Or.inl (So xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Sy xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hpos,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Sq xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def g3 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ f6 (d1 M) (d5 M) (e1&&&M) k 1 (g3 M A)
def u5:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::u5 xs (am/2) else u5 xs (am/2)
def B (am:ℕ):List ℕ:=u5 X am
theorem Sk {M k:ℕ} (h:a6 M k):V M X k:=h
theorem Bc {M k:ℕ} (h:V M X k):a6 M k:=h
theorem Uk {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):g3 M A ⊆ g3 M A':=by
 intro x hx
 simp only [g3,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem Ap {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (z3 hb (Uk h))
theorem Rz {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':V M A' k):V M A k :=
 Ap (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem J8 (L:List ℕ):∀ (am a:ℕ),a ∈ u5 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [u5] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [u5] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Rk (am:ℕ) {M k:ℕ} (h:a6 M k):V M (B am) k :=
 Ap (fun a ha=>J8 X am a ha) h
def Y (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K->S ⊆ g3 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ h9 (d1 M) (d5 M) (e1&&&M) 1 0 zs S
theorem P6 {M K:ℕ} {A:List ℕ} (h:Y M A K []) :
  V M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Sw hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem Tf (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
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
   simp only [g3,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def F2 (M:ℕ) (req:List ℕ) (l:List J):Bool :=
 req.all (fun r=>(l.map J.tt).contains (Nat.land r M))
def f9 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List J :=
 let pairs:=n7 M target (List.range e8)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (n6 raw []).map (D0 pairs lanes)
def q4 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List J)
  (A:List ℕ):Bool :=
 let pairs:=n7 M target (List.range e8)
 Nat.beq (Nat.land M b2) M &&
 Nat.beq target (Nat.land e1 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f8 lanes.length) &&
 Nat.beq binit (g4 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e1 p.1) 0&&!Nat.beq (Nat.land e1 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K)) &&
 decide (inpw.map J.tt).Nodup &&
 inpw.all (A5 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map J.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def a3 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=n7 M target (List.range e8)
 Nat.beq (Nat.land M b2) M &&
 Nat.beq target (Nat.land e1 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f8 lanes.length) &&
 Nat.beq binit (g4 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e1 p.1) 0&&!Nat.beq (Nat.land e1 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K))
theorem Tb (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List J)
  (A:List ℕ) :
  q4 M target ngoal m60 guard binit K lanes inpw A =
   (a3 M target ngoal m60 guard binit K lanes &&
   decide (inpw.map J.tt).Nodup &&
   inpw.all (A5 M (n7 M target (List.range e8)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map J.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem Bm:∀ (xs acc:List ℕ) (y:ℕ),y ∈ n6 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [n6]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [n6,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [n6,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Tc:∀ (xs acc:List ℕ),acc.Nodup->(n6 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [n6];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [n6,if_pos hc];exact ih acc h
  . rw [n6,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Xf (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(D0 pairs lanes w).tt=w:=rfl
theorem Ue (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (D0 pairs lanes)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Xf]
theorem Bs (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (f9 M target lanes A).map J.tt =
   n6 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Ue _ _ _
theorem Ua {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  A5 M pairs lanes (D0 pairs lanes y)=true:=by
 unfold A5 D0
 simp only [hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem Bo {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:J}
  (hw:w ∈ f9 M target lanes A) :
  ∃ x ∈ A,w=D0 (n7 M target (List.range e8)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [f9,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(Bm _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem Q5 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a3 M target ngoal m60 guard binit K lanes=true) :
  q4 M target ngoal m60 guard binit K lanes (f9 M target lanes A) A=true:=by
 rw [Tb,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Bs];exact Tc _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=Bo hw
   exact Ua (by rw [e9,e9,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((f9 M target lanes A).map J.tt).contains (Nat.land x M))=true
   rw [Bs]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (Bm _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=Bo hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Ul ha hl
theorem Sj {M K:ℕ} {A req req':List ℕ}
  (hsub:req'.all (fun r=>req.contains r)=true) (h:Y M A K req'):Y M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp hsub r hr))) hpor
theorem Rf {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:V M A K) :
  Y M A K req:=by
 intro zs S hle hS _ hpor
 exact h (z3 (K0 (Am (j3 hpor)) hle (le_refl 1)) hS)
theorem Bl {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A req:List ℕ}
  (hchk:q4 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>F2 M req l&&p7 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length ≤ K->¬ h9 (d1 M) (d5 M) target 1 0 zs (l.map J.tt).toFinset) :
  Y M A K req:=by
 unfold q4 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e9,o1,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=n7 M target (List.range e8)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Q7 M target (List.range e8)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f6 (d1 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (g3 p.1 A):=by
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
 have hl_nd:(l.map J.tt).Nodup:=by
  have hsubl:(l.map J.tt).Sublist (inpw.map J.tt):=List.Sublist.map J.tt List.filter_sublist
  exact hnd_inpw.sublist hsubl
 have hwf_l:∀ w ∈ l,c6 M pairs lanes w:=fun w hw =>
  K2 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map J.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [g3,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':h9 (d1 M) (d5 M) target 1 0 zs (l.map J.tt).toFinset:=hl_fs ▸ hpor
 have htr':=j3 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=m0 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=J5 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=E9 hwf_l (by omega)
 have hsub_bi:=i9 lanes.length (g4 K lanes) (d3 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:l5 (fun M'=>g3 M' A) lanes K 1 (binit - d3 l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,g3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
  exact E4 (avM_fn:=fun M'=>g3 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=y9 hpairs hwf_l htr'
    rw [hl,u4] at h1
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
         rw [Nat.testBit_land,u0] at this;simp [hb'] at this;exact this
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
         rw [Nat.testBit_land,u0] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,Q3,E8,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:p7 m60 guard binit K l=true:=by
  unfold p7
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e9]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact y9 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact E1 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact P9 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:F2 M req l=true:=by
  simp only [F2,List.all_eq_true,e9,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>F2 M req l&&p7 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
theorem Ru {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A:List ℕ}
  (hchk:q4 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hSingle:p7 m60 guard binit K inpw=true ->
   !f7 M target ngoal m60 guard K true 0 (Nat.sub binit (d3 inpw)) inpw=true) :
  Y M A K A:=by
 unfold q4 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e9,o1,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=n7 M target (List.range e8)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Q7 M target (List.range e8)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f6 (d1 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (g3 p.1 A):=by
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
 have hwf_l:∀ w ∈ inpw,c6 M pairs lanes w:=fun w hw=>K2 (hwf_inpw w hw)
 have hl_fs:(inpw.map J.tt).toFinset=S:=by
  rw [← hl_eq]
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [g3,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':h9 (d1 M) (d5 M) target 1 0 zs (inpw.map J.tt).toFinset:=hl_fs ▸ hpor
 have htr':=j3 hpor'
 have hcard_l:inpw.length ≤ K+1:=by
  have:=m0 htr'
  rw [List.toFinset_card_of_nodup hnd_inpw,List.length_map] at this;omega
 have hbi:=J5 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=E9 hwf_l (by omega)
 have hsub_bi:=i9 lanes.length (g4 K lanes) (d3 inpw) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:l5 (fun M'=>g3 M' A) lanes K 1 (binit - d3 inpw) inpw:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,g3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
  exact E4 (avM_fn:=fun M'=>g3 M' A) hL_props hnd_inpw hwf_l hinv_l htr' hzs_le
 have hne:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=y9 hpairs hwf_l htr'
    rw [hl,u4] at h1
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
         rw [Nat.testBit_land,u0] at this;simp [hb'] at this;exact this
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
         rw [Nat.testBit_land,u0] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,Q3,E8,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:p7 m60 guard binit K inpw=true:=by
  unfold p7
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e9]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq inpw.length (K+1)
    . simp only [Bool.not_false];exact y9 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact E1 hpairs hnd_inpw hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact P9 hpairs hnd_inpw hwf_l htr' hzs_le h
    . rfl
 have h1:=Be (avM_fn:=fun M'=>g3 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - d3 inpw) zs inpw hnd_inpw hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=hSingle hok
 change !f7 M target ngoal m60 guard K true 0 (binit - d3 inpw) inpw=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem D8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hRoot:([⟨0,Nat.sub binit (d3 (f9 M target lanes A)),f9 M target lanes A⟩]:List e6).all
   (fun s=>!f7 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K A :=
 Ru (Q5 hchk) hL (fun _=>by simpa using hRoot)
theorem Rw {K m:ℕ}
  (hprop:X.all (fun x=>(Nat.land x b2==x)&&(x != 0)&&(x != b2))=true)
  (h:Y b2 (B m) K (B m)) (zs:List ℕ) (hk:zs.length ≤ K) :
  ¬ h9 (d1 b2) (d5 b2) e1 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b2=x/\x≠0/\x≠b2:=by
  have hp:=List.all_eq_true.mp hprop x (J8 X m x hx)
  simpa [Bool.and_eq_true,e9,and_assoc] using hp
 have ht:e1&&&b2=e1:=E3.2.2
 rw [← ht]
 apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
theorem a1 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':V M A' k):V M A k:=Rz h h'
theorem Z (am:ℕ) {M k:ℕ} (h:a6 M k):V M (B am) k:=Rk am h
theorem a2 {M k:ℕ} (h:a6 M k):V M X k:=h
theorem a8 {M k:ℕ} (h:V M X k):a6 M k:=h
theorem b5 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:Y M A' K req) (h2:Y M A K (w::req)):Y M A K req:=Tf w hA h1 h2
theorem b4 {M K:ℕ} {A req req':List ℕ} (hsub:req'.all (fun r=>req.contains r)=true) (h:Y M A K req'):Y M A K req:=Sj hsub h
theorem l9 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:V M A K):Y M A K req:=Rf req h
theorem g5 {M K:ℕ} {A:List ℕ} (h:Y M A K []):V M A K:=P6 h
theorem m6 {a b:Bool} (h:(a&&b)=true):a=true:=(Bool.and_eq_true a b ▸ h).1
theorem m7 {a b:Bool} (h:(a&&b)=true):b=true:=(Bool.and_eq_true a b ▸ h).2
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=m6 (m6 (m6 h))
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=m7 (m6 (m6 h))
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=m7 (m6 h)
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=m7 h
def K8 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>Nat.land a M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
lemma Ak {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ K8 M A<->x ∈ g3 M A:=by
 simp only [K8,g3,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e9]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def O (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::O (n/4096)
def N (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (h6 xs M) M' &&
 Nat.beq (h6 xs (Nat.land e1 M)) (Nat.land e1 M') &&
 (K8 M A).all (fun x=>(K8 M' A').contains (h6 xs x))
theorem U {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (hchk:N xs M M' A A'=true)
  (h:V M' A' k):V M A k:=by
 unfold N at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e9,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12⟩:=hchk
 intro hb
 have hb':=Rt xs M (e1&&&M) k 1 (g3 M A) hb
 rw [hM,hT] at hb'
 apply h
 apply z3 hb'
 intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
 exact Ak.mp (h12 x (Ak.mpr hx))
lemma Q4:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(u5 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,hnd=>by
  rw [List.nodup_cons] at hnd
  unfold u5
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun hmem=>hnd.1 (J8 xs (m/2) x hmem),Q4 xs (m/2) hnd.2⟩
  . exact Q4 xs (m/2) hnd.2
def d6 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 Nat.beq (Nat.land M_sub b2) M_sub &&
 !Nat.beq (Nat.land e1 M_sub) 0 &&
 !Nat.beq (Nat.land e1 M_sub) M_sub &&
 Nat.ble K ((A.filter (fun u=>d4 M_sub u)).length+K_sub)
theorem d9 {M_sub K_sub K m:ℕ}
  (hprop:X.all (fun x=>(Nat.land x b2==x)&&(x != 0)&&(x != b2))=true)
  (hnd:X.Nodup)
  (hKill:d6 M_sub K_sub K (B m)=true)
  (hL:V M_sub (B m) K_sub) :
  Y b2 (B m) K (B m):=by
 unfold d6 at hKill
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e9] at hKill
 obtain ⟨⟨⟨hM_sub,ht0_b⟩,ht1_b⟩,hlen_ge⟩:=hKill
 have ht0:e1&&&M_sub≠0:=fun h=>by simp [h] at ht0_b
 have ht1:e1&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:e1&&&b2=e1:=E3.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b2=x/\x≠0/\x≠b2:=by
  have hp:=List.all_eq_true.mp hprop x (J8 X m x hx)
  simpa [Bool.and_eq_true,e9,and_assoc] using hp
 intro zs S hzs_le hS_sub hreq hpor
 rw [ht] at hpor
 have hS_eq:S=(B m).toFinset:=by
  ext x
  constructor
  . intro hx
    have hav:=hS_sub hx
    simp only [g3,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hav
    rcases hav with ⟨⟨u,hu,rfl⟩,_,_⟩
    rw [(valid hu).1];exact List.mem_toFinset.mpr hu
  . intro hx
    have hu:=List.mem_toFinset.mp hx
    have hr:=hreq x hu
    rwa [(valid hu).1] at hr
 subst hS_eq
 have htr:=j3 hpor
 have hav_fs:∀ t ∈ (B m).toFinset,f4 M_sub (g3 M_sub (B m)) (t&&&M_sub):=by
  intro t ht_in
  have hu:=List.mem_toFinset.mp ht_in
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,hbm⟩:=Al hM_sub ht0 ht1 zs 1 (B m).toFinset (g3 M_sub (B m)) htr hav_fs
 have hnd_m:(B m).Nodup:=Q4 X m hnd
 have hflt_eq:((B m).toFinset.filter (fun w=>d4 M_sub w=true)) =
   ((B m).filter (fun w=>d4 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>d4 M_sub w=true)).card =
   ((B m).filter (fun w=>d4 M_sub w)).length:=by
  rw [hflt_eq,List.toFinset_card_of_nodup (hnd_m.filter _)]
 have hmc_le_k:mc ≤ K_sub:=by omega
 exact hL (K0 hbm hmc_le_k (le_refl 1))
def z5 (m60 guard K:ℕ) (req:List ℕ) (M:ℕ) :
  List J->List ℕ->ℕ->ℕ->ℕ->List J->List e6
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List e6) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List e6) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (o8 m60 l) (Nat.beq len K))
       (Nat.beq (e3 l) m60)
       (Nat.beq len (K+1))))
    (!acc.isEmpty&&Nat.beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List e6) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List e6)
       (Bool.rec (motive:=fun _=>List e6) []
        (z5 m60 guard K req M ws sufsTl len pz cut1 acc)
        (Nat.beq (Nat.lor cut1 suf) m60))
       []
       (req.any (fun r=>Nat.beq (Nat.land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List e6) []
       (t4 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List e6) []
         (t4 (Nat.lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List e6) []
           (z5 m60 guard K req M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (Nat.beq (Nat.lor cut1' suf) m60))
         (Nat.beq (Nat.land pz' guard) guard))
       (Nat.ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def j1 (m60 guard binit K:ℕ) (req:List ℕ) (M:ℕ) (inpw:List J):List e6 :=
 z5 m60 guard K req M inpw (A6 true inpw) 0 binit 0 []
lemma Ty (l1 l2:List J):d3 (l1++l2)=d3 l1+d3 l2:=by
 induction l1 with
 | nil=>simp [d3]
 | cons w ws ih=>change w.c+d3 (ws++l2)=(w.c+d3 ws)+d3 l2;omega
lemma Ui {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c6 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,m9,m8]
 have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma P7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List J} (hwf:∀ w ∈ ws,c6 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r) :
  (b8 d ws).testBit r=false:=by
 rw [q3]
 simp only [List.any_eq_false]
 intro w hw
 have h1:=Ui (hwf w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(hwf w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma An {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (hwf:∀ w ∈ ws,c6 M pairs lanes w) (h:b8 false ws=2^pairs.length - 1) :
  b8 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) h
   rw [hm,q3,List.any_eq_true] at hf
   obtain ⟨w,hw,hws0⟩:=hf
   rw [q3,List.any_eq_true]
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true at hws0
   rw [(hwf w hw).hs0,Nat.testBit_land,Bool.and_eq_true] at hws0
   exact hws0.2
 . have hge:pairs.length ≤ r:=by omega
   rw [P7 hwf r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma Ai {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List J} (hsub:l2.Sublist ws)
  (hwf1:∀ w ∈ l1,c6 M pairs lanes w) (hwfw:∀ w ∈ ws,c6 M pairs lanes w)
  (hfull:b8 true (l1++l2)=2^pairs.length - 1) :
  Nat.lor (b8 true l1) (b8 true ws)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 change ((b8 true l1)|||(b8 true ws)).testBit r=_
 rw [Nat.testBit_lor]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm]
   have hf:=congrArg (fun x=>x.testBit r) hfull
   rw [hm,w6,Nat.testBit_lor,Bool.or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [q3,List.any_eq_true] at h2
     obtain ⟨w,hw,hwr⟩:=h2
     have hws:(b8 true ws).testBit r=true:=by
      rw [q3,List.any_eq_true]
      exact ⟨w,hsub.subset hw,hwr⟩
     rw [hws,Bool.or_true]
 . have hge:pairs.length ≤ r:=by omega
   rw [P7 hwf1 r hge,P7 hwfw r hge,Nat.testBit_two_pow_sub_one]
   simp [hr]
lemma Sd {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K)
  {p q:List J} (hwf_p:∀ w ∈ p,c6 M pairs lanes w) (hwf_q:∀ w ∈ q,c6 M pairs lanes w)
  (hlen:(p++q).length ≤ K+1)
  (hg:(g4 K lanes - d3 (p++q))&&&f8 lanes.length=f8 lanes.length) :
  (g4 K lanes - d3 p)&&&f8 lanes.length=f8 lanes.length:=by
 have hbi:=J5 K lanes (by omega)
  (fun r hr=>⟨(hL_bnd r hr).1,by have:=(hL_bnd r hr).2;omega⟩)
 have hwf_pq:∀ w ∈ p++q,c6 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact hwf_p w hp
  . exact hwf_q w hq
 have hsc_pq:=E9 hwf_pq (by omega)
 have hsc_p:=E9 hwf_p (by simp at hlen;omega)
 have hsub_pq:=i9 lanes.length (g4 K lanes) (d3 (p++q)) hbi.1 hsc_pq.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_pq.2 idx hidx).1];have:=(hsc_pq.2 idx hidx).2;omega)
 have hsub_p:=i9 lanes.length (g4 K lanes) (d3 p) hbi.1 hsc_p.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc_p.2 idx hidx).1];have:=(hsc_p.2 idx hidx).2;simp at hlen;omega)
 rw [t6 lanes.length _ hsub_pq.1] at hg
 rw [t6 lanes.length _ hsub_p.1]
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
lemma Aj {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (hK15:K ≤ 15) (hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K) :
  ∀ (ws acc l2:List J),
   l2.Sublist ws ->
   ((acc.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,c6 M pairs lanes w) ->
   F2 M req (acc.reverse++l2)=true ->
   p7 (2^pairs.length - 1) (f8 lanes.length) (g4 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,g4 K lanes - d3 (acc.reverse++l2),acc.reverse++l2⟩:e6) ∈
    z5 (2^pairs.length - 1) (f8 lanes.length) K req M ws (A6 true ws)
     acc.length (g4 K lanes - d3 acc.reverse) (b8 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 hsub _ hwf _ hok
  cases hsub
  simp only [List.append_nil] at hwf hok ⊢
  unfold p7 at hok
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,e9] at hok
  obtain ⟨⟨⟨⟨hne,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=hok
  have hacc_ne:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at hne
   | cons _ _=>rfl
  have hcut1:b8 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact An hwf hnc
  unfold z5
  have hcond1:(!acc.isEmpty&&Nat.beq (b8 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [hacc_ne,hcut1]
  have hcond2:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (o8 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
    (Nat.beq (e3 acc.reverse) (2^pairs.length - 1))
    (Nat.beq acc.length (K+1))=true:=by
   rw [o5]
   cases h1:acc.length.beq (K+1)
   . simp only [e7,Bool.false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [e7,↓reduceIte]
       have hKeq:acc.length=K:=Nat.beq_eq.mp h2
       simp [hKeq] at hdj;exact hdj
   . simp only [e7,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [hcond1]
  change (⟨0,g4 K lanes - d3 acc.reverse,acc.reverse⟩:e6) ∈
   Bool.rec (motive:=fun _=>List e6) [] [⟨0,g4 K lanes - d3 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (o8 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
     (Nat.beq (e3 acc.reverse) (2^pairs.length - 1))
     (Nat.beq acc.length (K+1)))
  rw [hcond2]
  exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 hsub hnd hwf hreq hok
  have hwf_acc:∀ x ∈ acc.reverse,c6 M pairs lanes x:=fun x hx=>hwf x (List.mem_append_left _ hx)
  have hwf_w:c6 M pairs lanes w:=hwf w (List.mem_append_right _ (List.mem_cons_self))
  have hwf_ws:∀ x ∈ ws,c6 M pairs lanes x:=fun x hx=>hwf x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hwf_l:∀ x ∈ acc.reverse++l2,c6 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact hwf_acc x ha
   . exact hwf x (List.mem_append_right _ (hsub.subset hl))
  have hok_u:=hok
  unfold p7 at hok_u
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,e9] at hok_u
  have hcut_full:b8 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact An hwf_l hnc
  rw [Tv true (w::ws)]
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
      . exact hnd2.1 ((List.Sublist.map J.tt hsub').subset h_in_l2)
   have hsuf_ok:Nat.lor (b8 true acc.reverse) (b8 true ws)=2^pairs.length - 1 :=
    Ai hsub' hwf_acc hwf_ws hcut_full
   simp only [hnot_req,hsuf_ok,Nat.beq_refl,e7,Bool.false_eq_true,↓reduceIte]
   have hnd':((acc.reverse++ws).map J.tt).Nodup:=by
    have hsub_all:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact hnd.sublist (hsub_all.map J.tt)
   have hwf':∀ x ∈ acc.reverse++ws,c6 M pairs lanes x:=fun x hx=>by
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
    rw [List.reverse_cons,Ty];change d3 acc.reverse+(w.c+0)=_;omega
   have hpz_eq:Nat.sub (g4 K lanes - d3 acc.reverse) w.c =
     g4 K lanes - d3 (w::acc).reverse:=by
    rw [hsum_w];exact Nat.sub_sub _ _ _
   have hwf_wacc:∀ x ∈ (w::acc).reverse,c6 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact hwf_acc x ha
    . exact hwf_w
   have hwf_l2':∀ x ∈ l2',c6 M pairs lanes x:=fun x hx=>hwf_ws x (hsub'.subset hx)
   have hgd_pref:(g4 K lanes - d3 (w::acc).reverse)&&&f8 lanes.length =
     f8 lanes.length:=by
    apply Sd hK15 hL_bnd hwf_wacc hwf_l2'
    . rw [happ];exact hok_u.1.1.1.2
    . rw [happ];exact hok_u.1.1.2
   have hcut1_eq:Nat.lor (b8 true acc.reverse) w.s1=b8 true (w::acc).reverse:=by
    rw [List.reverse_cons,w6]
    change (b8 true acc.reverse)|||w.s1=(b8 true acc.reverse)|||(w.s1|||0)
    simp
   have hsuf_ok:Nat.lor (b8 true (w::acc).reverse) (b8 true ws)=2^pairs.length - 1:=by
    apply Ai hsub' hwf_wacc hwf_ws
    rw [happ];exact hcut_full
   simp only [hlen_succ,e7,↓reduceIte,K9,hpz_eq,e9,hgd_pref,Nat.beq_refl,hcut1_eq,hsuf_ok]
   have hnd':(((w::acc).reverse++ws).map J.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using hnd
   have hwf':∀ x ∈ (w::acc).reverse++ws,c6 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using hwf
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [happ];exact hreq) (by rw [happ];exact hok)
   simpa [happ] using hres
theorem Ta {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A req:List ℕ}
  (hchk:q4 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hRoots:(j1 m60 guard binit K req M inpw).all
   (fun s=>!f7 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K req:=by
 have hchk0:=hchk
 unfold q4 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e9,o1,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=n7 M target (List.range e8)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Q7 M target (List.range e8)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ f6 (d1 p.1) (d5 p.1) (target&&&p.1) (p.2 - 1) 1 (g3 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e1&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=fun p hp=>⟨(hL_chk p hp).1.2,(hL_chk p hp).2⟩
 have hwf_all:∀ w ∈ inpw,c6 M pairs lanes w:=fun w hw=>K2 (hwf_inpw w hw)
 apply Bl hchk0 hL
 intro l hl zs hzs_le hpor'
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist inpw:=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,binit - d3 l,l⟩:e6) ∈ j1 m60 guard binit K req M inpw:=by
  unfold j1
  rw [hm60,hguard,hbinit]
  have h1:=Aj hK15 hL_bnd inpw [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,hguard,hbinit] using hok_l)
  simpa [d3,b8] using h1
 have hwf_l:∀ w ∈ l,c6 M pairs lanes w:=fun w hw=>hwf_all w (hl_sub.subset hw)
 have hl_nd:(l.map J.tt).Nodup:=hnd_inpw.sublist (hl_sub.map J.tt)
 have htr':=j3 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=m0 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=J5 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=E9 hwf_l (by omega)
 have hsub_bi:=i9 lanes.length (g4 K lanes) (d3 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:l5 (fun M'=>g3 M' A) lanes K 1 (binit - d3 l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,0,g3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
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
 have h1:=Be (avM_fn:=fun M'=>g3 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - d3 l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨0,binit - d3 l,l⟩ hmem_gen
 change !f7 M target ngoal m60 guard K true 0 (binit - d3 l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem b3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hRoots:(j1 m60 guard binit K req M (f9 M target lanes A)).all
   (fun s=>!f7 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K req :=
 Ta (Q5 hchk) hL hRoots
theorem c3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (hRoots:(j1 m60 guard binit K [] M (f9 M target lanes A)).all
   (fun s=>!f7 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  V M A K :=
 P6 (b3 hchk hL hRoots)
theorem j0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,a6 p.1 (p.2 - 1))
  (hRoots:(j1 m60 guard binit K [] M (f9 M target lanes X)).all
   (fun s=>!f7 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a6 M K :=
 Bc (c3 hchk (fun p hp=>Sk (hL p hp)) hRoots)
abbrev n9 (cell target ngoal m60 guard k:ℕ) (s:e6):Bool :=
 !f7 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev u6 (cell target ngoal m60 guard k:ℕ) (q:Bool×e6):Bool :=
 !f7 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a5 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (j1 M60 GD BI K req M (f9 M T L A)).all (n9 M T NG M60 GD K)
theorem Tt {K m60 ngoal:ℕ} {masks:List ℕ}
  (hchk:a3 b2 e1 ngoal m60 0 0 K []=true)
  (hprop:X.all (fun x=>(Nat.land x b2==x)&&(x != 0)&&(x != b2))=true)
  (hcov:(j1 m60 0 0 K [] b2 (f9 b2 e1 [] X)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀ m ∈ masks,Y b2 (B m) K (B m)) :
  a6 b2 K:=by
 have hchkA:=Q5 (A:=X) hchk
 have hchk0:=hchkA
 unfold q4 at hchkA
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e9,o1,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=n7 b2 e1 (List.range e8)
 have hwf_all:∀ w ∈ f9 b2 e1 [] X,c6 b2 pairs [] w :=
  fun w hw=>K2 (hwf_inpw w hw)
 apply Bc
 apply P6
 apply Bl hchk0 a4
 intro l hl zs hz hp
 obtain ⟨hl_sub_mem,hl_cond⟩:=List.mem_filter.mp hl
 have hl_sub:l.Sublist (f9 b2 e1 [] X):=List.mem_sublists.mp hl_sub_mem
 obtain ⟨hreq_l,hok_l⟩:=Bool.and_eq_true _ _ ▸ hl_cond
 have hmem_gen:(⟨0,0 - d3 l,l⟩:e6) ∈
   j1 m60 0 0 K [] b2 (f9 b2 e1 [] X):=by
  unfold j1
  have h1:=Aj (lanes:=[]) hK15 (fun _ h=>by cases h)
   (f9 b2 e1 [] X) [] l hl_sub
   (by simpa using hnd_inpw) (by simpa using hwf_all)
   (by simpa using hreq_l) (by simpa [hm60,f8,g4] using hok_l)
  rw [hm60]
  simpa [d3,b8,f8,g4] using h1
 have h:=List.all_eq_true.mp hcov ⟨0,0 - d3 l,l⟩ hmem_gen
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Rw hprop (every m hm) zs hz hp
abbrev ac:=[(3670030,5),(85196805,5),(15036055552,5),(6444023814,5),(10740039690,5),(221511680,5),(6544687104,5),(3407885,5),(153354249,5),(5453905920,5),(11998593035,8),(7635468288,8)]
abbrev ad:=[(357827925,7),(119275968,6),(352321557,5),(357826560,5),(1835456,5),(1835463,6),(340787220,5),(85196805,5),(374867350,8),(374867350,9)]
abbrev ae:=[(13315250,9)]
abbrev af:=[(369190294,9)]
abbrev ag:=[(31625170973,10)]
abbrev ah:=B 4087
abbrev ai:=B 3839
abbrev aj:=B 4094
abbrev ak:=B 3967
abbrev al:=B 4093
abbrev an:=B 4063
abbrev ao:=B 4031
abbrev ap:=B 2047
abbrev aq:=B 3071
abbrev ar:=B 4079
abbrev au:=B 4091
abbrev aw:=B 3583
abbrev ax:=B 3837
abbrev ay:=B 3831
abbrev az:=B 4029
abbrev aF:=B 4023
abbrev aN:=B 3575
abbrev bc:=B 3039
abbrev bd:=B 2039
abbrev be:=B 4015
abbrev bf:=B 3965
abbrev bg:=B 3823
abbrev bh:=B 3999
abbrev bi:=B 3069
abbrev bj:=B 3838
abbrev bk:=B 3835
abbrev bl:=B 3063
abbrev bn:=B 2046
abbrev bo:=B 3807
abbrev bp:=B 2045
abbrev bq:=B 2043
abbrev br:=B 4027
abbrev bs:=B 3935
abbrev bt:=B 3959
abbrev bu:=B 2031
abbrev bv:=B 3567
abbrev bw:=B 3551
abbrev bx:=B 4030
abbrev bz:=B 3581
abbrev bL:=B 3067
abbrev bR:=B 2015
abbrev ca:=B 3963
abbrev cb:=0xfffffffffffffffffffffffff
abbrev cc:=34905131040
abbrev cd:=1090785345
abbrev ce:=1056964608
abbrev cf:=2181570690
abbrev cg:=0x7fffffffffffffff
abbrev ch:=17452565520
abbrev ci:=4363141380
abbrev cj:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ck:=67645734912
abbrev cl:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev cm:=8726282760
abbrev cn:=0xffffffffffffffff
abbrev co:=66521911357
abbrev cp:=16515072
abbrev cq:=16361717775
abbrev cr:=391906775
abbrev cs:=920350134
abbrev ct:=31632654365
abbrev cu:=63366479611
abbrev cv:=258048
abbrev cw:=0x7ffffffffffffffffffffffff
abbrev cx:=0x20820820820820820
abbrev cy:=33814216735
abbrev cz:=0x20820820820820820820820820820820820820820820820820
abbrev da:=0x820820820820820820
abbrev db:=0xffffffffffffffffffffffff
abbrev dc:=57512431640
abbrev dd:=0x820820820820820
abbrev de:=282149030
abbrev df:=0x7ffffffff
abbrev dg:=638201104
abbrev dh:=9009479717
abbrev di:=0x20820820820820
abbrev dj:=62292471424
abbrev dk:=52614282840
abbrev dl:=10752196771
abbrev dm:=16361718720
abbrev dn:=22615949336
abbrev dp:=664697280
abbrev dq:=290455687
abbrev dr:=0x20820820820820820820
abbrev ds:=101451088
abbrev dt:=0x20820820820
abbrev du:=0x820820820820
abbrev dv:=0x20820820820820820820820820820
abbrev dw:=9016705029
abbrev dx:=4981971
abbrev dy:=0xfffffffffffffff
abbrev dz:=5768598
abbrev ea:=25082032128
abbrev eb:=0xfffffffff
abbrev ec:=0x820820820820820820820
abbrev ed:=0x7fffffffffffff
abbrev ee:=0x20820820820820820820820820
abbrev ef:=937393600
abbrev eg:=26843648025
abbrev eh:=0x820820820
abbrev ei:=26850099225
abbrev ej:=14380470
abbrev ek:=11172692135
abbrev el:=62292467712
abbrev em:=53700403200
abbrev en:=47244820524
abbrev eo:=31625170973
abbrev ep:=13315200
abbrev er:=0x820820
abbrev es:=357826560
abbrev et:=1573254
abbrev eu:=30534533148
abbrev ev:=15036055552
abbrev ew:=10891558919
abbrev ex:=0x88a7c78498087868cb8907cd84f80e78c8d1
abbrev ey:=119275968
abbrev ez:=13315250
abbrev fa:=63366475835
abbrev fb:=62292467770
abbrev fc:=28998107163
abbrev fd:=27924104832
abbrev fe:=20719939584
abbrev ff:=5767190
abbrev fg:=61218459705
abbrev fh:=57546784600
abbrev fj:=391906752
abbrev fk:=374867328
abbrev fl:=117469632
abbrev fm:=11164188679
abbrev fo:=5470158856
abbrev fp:=0x5158847c18038427808c588a7c78498087868cb8907cd80f84e78c8d169b
abbrev fq:=869219520
abbrev fr:=49404370990
abbrev fs:=48330362925
abbrev ft:=44034162729
abbrev fu:=30541873180
abbrev fv:=28998108891
abbrev fw:=22650028056
abbrev fx:=13962051597
abbrev fy:=10119552
abbrev fz:=357827925
abbrev ga:=221511680
abbrev gb:=27924103168
abbrev gc:=0x5560c424a3d08626dc
abbrev gf:=374867350
abbrev gg:=369190294
abbrev gh:=0xfffff
abbrev gi:=22900985877
abbrev gj:=15032385550
abbrev gk:=14176747533
abbrev gl:=10891559040
abbrev gm:=10752196736
abbrev gn:=357826581
abbrev gp:=221511693
abbrev gq:=0x5158847c18038427808c52098907cd84f80e78c8d182169b
abbrev gr:=920346678
abbrev gu:=638466368
abbrev gv:=85196805
abbrev gw:=62277267072
abbrev gx:=60129771576
abbrev gy:=49392312366
abbrev gz:=15032442880
abbrev ia:=12888047628
abbrev ib:=0x7166536d561469275700218830e7a0
abbrev ic:=0x4163533d5394312457
abbrev ie:=0x1560d31150940520174443c14033823403058ca8478898087c678b35044d30f44c7a279f8e18de75c6d975b758
abbrev ig:=5470159680
abbrev ii:=0x20820820
abbrev ij:=0x6d60d32543d28576441c23407c560a3473c918830678b71064d6cf60e70c8916a265f6e172061e72375c61a
abbrev ik:=0x209249249249238a2
abbrev il:=920350080
abbrev im:=54774411315
abbrev io:=51540274688
abbrev ip:=45108169344
abbrev iq:=45108166698
abbrev ir:=22906404885
abbrev it:=22649253888
abbrev iu:=11995710144
abbrev iv:=0x110330d40f6a061f72176365e6e2187289493595
abbrev iw:=26230912
abbrev ix:=889409589
abbrev iy:=638467392
abbrev iz:=630607872
abbrev ja:=298926208
abbrev jb:=238551936
abbrev jc:=117440960
abbrev jd:=102236544
abbrev je:=0x8219248e49248e2
abbrev jf:=0x3ffff
abbrev jg:=0x20820
abbrev jh:=65431388220
abbrev ji:=6444023814
abbrev jj:=32220119070
abbrev jk:=28991141595
abbrev jl:=28991139867
abbrev jm:=2432778240
abbrev jn:=15270937472
abbrev jo:=15036056462
abbrev jp:=15036055566
abbrev jq:=15032442894
abbrev jr:=10740040320
abbrev js:=0xffffffff
abbrev jt:=851971250
abbrev ju:=817889328
abbrev jv:=323749056
abbrev jw:=0x20820820820820820820820
abbrev jx:=13713574
abbrev jy:=11184768
abbrev jz:=0x5565d45d20c414214024a2c82c68507cd88f8ce80c7916e265f72176069e6236dc
abbrev ka:=5505045
abbrev kb:=755159085
abbrev kc:=62174527545
abbrev kd:=62159818809
abbrev ke:=61083746360
abbrev kf:=61069066296
abbrev kg:=49404373888
abbrev kh:=42960158760
abbrev kk:=40812306432
abbrev kl:=369190272
abbrev km:=357827904
abbrev kn:=33814218688
abbrev ko:=28998108864
abbrev kp:=25087967255
abbrev kq:=22906404864
abbrev kr:=22900985856
abbrev ks:=218103821
abbrev kt:=18258067473
abbrev ku:=16361717760
abbrev kv:=15036056448
abbrev kw:=11998593035
abbrev kx:=10905191040
abbrev ky:=0x1d60557d43526572448423c06c588840670b8907cd84f80e80c6917a062361a
abbrev kz:=5506389
abbrev la:=51118272
abbrev lc:=4457553
abbrev ld:=13581555
abbrev lf:=10119590
abbrev lg:=0x81e75164d68c60e7106cf080206512
abbrev lh:=0x7166536d561469275700218871064d6cf68e60c75172265f6e162069e763
abbrev li:=0x65d3574d11cb0457e339441665b4d534f1c90437e16583524cc1c60407de
abbrev lj:=0x4163533d53944523171402c68de758
abbrev lk:=0x208618a28a28a4924922
abbrev ll:=822284337
abbrev lm:=738377772
abbrev ln:=6444024192
abbrev lp:=352321557
abbrev lq:=340787220
abbrev lr:=187432971
abbrev lu:=62292471482
abbrev lv:=53700198400
abbrev lw:=50478379055
abbrev lx:=49392315264
abbrev ly:=47256354860
abbrev lz:=47256174636
abbrev ma:=47244823340
abbrev mb:=40812306470
abbrev md:=32723437440
abbrev me:=32723435550
abbrev mf:=29451093696
abbrev mg:=27917395584
abbrev mh:=19327427712
abbrev mi:=16357848000
abbrev mj:=15267323918
abbrev ml:=14176800781
abbrev mm:=10740039690
abbrev mo:=0x861924924924924924
abbrev mq:=0x48c4cd50e54f5905d1
abbrev mr:=0x2201df2a219e2612e3
abbrev ms:=4793472
abbrev mt:=0x25aaa9e6965962a68a68a68a288e38e49249248a28e5965965
abbrev mu:=822083633
abbrev mv:=630610240
abbrev mw:=391905303
abbrev mx:=369100182
abbrev my:=204472332
abbrev mz:=7635468288
abbrev nc:=0x4d94cd49a60e7a031400218831848c55b54f5dd5d159c590
abbrev nd:=64356089915
abbrev nf:=60144451640
abbrev ng:=54525952000
abbrev nh:=52614279192
abbrev ni:=51540271128
abbrev nj:=50176122926
abbrev nl:=45108166656
abbrev nm:=40802344960
abbrev nn:=39728844808
abbrev np:=38655369224
abbrev nq:=30064771100
abbrev nr:=28353496704
abbrev ns:=23991418902
abbrev nt:=1835456
abbrev nv:=15032443790
abbrev nx:=13958696973
abbrev ny:=11814043659
abbrev nz:=10752196643
abbrev oa:=10752196642
abbrev ob:=10749001766
abbrev oc:=0x8218a1924924922
abbrev od:=0x3c28416c524054480d69120c5106631de4e22d85dc48a
abbrev oe:=0x32361f4a00221a174d5ce1502cf4da05c1db582283548
abbrev og:=0x2168130956923972448416c03c588770640b8cd74c65e
abbrev oh:=0x1d63550547d265720438380068540988670b84c6d1623
abbrev oi:=0x1134158942927173437c21c064530978860b84e6d16a3
abbrev oj:=666896
abbrev ol:=937390135
abbrev oo:=906194358
abbrev oq:=872628276
abbrev os:=596379840
abbrev ot:=297861248
abbrev ou:=289669137
abbrev ov:=10915881
abbrev ow:=0x5564930c400124a1873d030d6e261f7216a065e763
abbrev ox:=0x49400288a7c78497888068cb71064d6cf60e68c751
abbrev oy:=8601518117
abbrev oz:=7633661952
abbrev o0:=7633633280
abbrev o6:=6815770
abbrev o9:=3271569408
abbrev pa:=1597824
abbrev pb:=0x3fffffffffffffffffffffffffffffffffffff
abbrev pc:=64340868859
abbrev pd:=63366479552
abbrev pe:=63265308730
abbrev pf:=62292230202
abbrev pg:=62277263418
abbrev ph:=60129542200
abbrev pk:=58902405174
abbrev pl:=53700403250
abbrev pm:=53435633713
abbrev pn:=51254587439
abbrev po:=49073541165
abbrev pp:=48330178605
abbrev pt:=46182173376
abbrev pu:=46182170667
abbrev pv:=45097328682
abbrev pw:=45097156650
abbrev px:=36516134946
abbrev py:=32715571230
abbrev ra:=27269529625
abbrev rb:=25082032151
abbrev rc:=23997186048
abbrev rd:=23991508992
abbrev re:=213044
abbrev rf:=19629342738
abbrev rg:=19332071442
abbrev rh:=15267266574
abbrev ri:=13045809
abbrev rj:=11451115
abbrev rk:=10905190410
abbrev rl:=0x88a7c78498087868cb
abbrev rm:=0x8618e38e38e3
abbrev rn:=0x78c7cd80e84f8908d17987d981a85b89c8dd
abbrev ro:=0x6dc5563d024a0c4862
abbrev rp:=0x69d51739120b085823
abbrev rq:=0x5d48e02c875a44e142
abbrev rr:=0x5d41422c844e8e075a
abbrev rt:=0x5565530c40c124a2473d03cd86285f6dc6d9
abbrev ru:=0x4163533d539431245740a3473c938830644b
abbrev rv:=0x3123d5394416457353
abbrev rx:=571358272
abbrev ry:=4981952
abbrev rz:=251720655
abbrev sc:=234881934
abbrev sd:=218157888
abbrev se:=218157069
abbrev sf:=187433664
abbrev sg:=119275520
abbrev sh:=6544687104
abbrev si:=5453905920
abbrev sj:=208050
abbrev sk:=6817408
abbrev sl:=50331843
abbrev sn:=3407885
abbrev so:=2884299
abbrev sp:=14377014
abbrev sq:=10747945
abbrev sr:=0x79930d61f49300118781a85b8dd89c
abbrev ss:=0x78688971b40f2a11035958088cb7c7
abbrev su:=0x69d39751120b0858234163d5312353
abbrev sv:=0x69d08582320b59051148c54f5ce4cd
abbrev sw:=0x5d48e02c845a74e1423db35931841c
abbrev sx:=0x3983db31a35945d41c20651281e080
abbrev sy:=0x3943534164528de2c65cc7581403d5
abbrev s2:=0x8020668c64d60e6cf71075151281e
abbrev s3:=0x259619a69a68659a69a69a69a3861
abbrev s4:=0x218a29239659659659659628a38e3
abbrev s5:=869010624
abbrev s6:=732695275
abbrev s7:=469762076
abbrev s8:=374865942
abbrev s9:=369100160
abbrev ta:=352407573
abbrev tb:=238551054
abbrev tc:=187433675
abbrev td:=153354249
abbrev te:=119275975
abbrev tf:=91542
abbrev tg:=62277267130
abbrev th:=57797726208
abbrev ti:=55629840435
abbrev tj:=53687296050
abbrev tk:=53435433009
abbrev tm:=52344913968
abbrev tn:=51266911168
abbrev tp:=50164064302
abbrev tq:=49404370944
abbrev tr:=47244823296
abbrev ts:=46182173419
abbrev tu:=45108338730
abbrev tv:=45108338688
abbrev tw:=44034165353
abbrev tx:=38168166400
abbrev ty:=31625052189
abbrev tz:=29444126400
abbrev ua:=28991141568
abbrev ub:=27924103194
abbrev uc:=27917393920
abbrev ud:=22900899861
abbrev ue:=22548664341
abbrev uf:=20406075411
abbrev ug:=20406075392
abbrev uh:=20401172480
abbrev ui:=19629416448
abbrev uj:=16357786560
abbrev uk:=16357785615
abbrev ul:=16110059535
abbrev um:=14176748365
abbrev uo:=13962052429
abbrev uq:=13962052416
abbrev ur:=10874781824
abbrev ut:=0x8a29239659659659659628a38e3
abbrev uu:=0x820820820820820820820820820
abbrev uv:=0x239249248639248e38e48a3863
abbrev uw:=0x21964924924964924923865864
abbrev ux:=3670030
abbrev uy:=6543138816
abbrev uz:=4396155648
abbrev va:=3271557312
abbrev vb:=13048945
abbrev vc:=12247086
abbrev vd:=11182122
abbrev ve:=10918505
abbrev vf:=102425
abbrev vg:=0x248a18a49249248a3924924
abbrev vh:=0x239258a49a68a69a4921862
abbrev vi:=939524152
abbrev vj:=889412981
abbrev vk:=889412928
abbrev vl:=872631604
abbrev vm:=851971200
abbrev vn:=801045440
abbrev vo:=687865897
abbrev vp:=681574440
abbrev vq:=638201088
abbrev vr:=604379456
abbrev vs:=596523200
abbrev vt:=596377600
abbrev vu:=587204800
abbrev vv:=352322901
abbrev vw:=323749075
abbrev vx:=323747859
abbrev vy:=318846144
abbrev vz:=290455680
abbrev wc:=290455557
abbrev wd:=282148992
abbrev we:=251659215
abbrev wf:=234881920
abbrev wg:=221512512
abbrev wh:=218157056
abbrev wi:=204473088
abbrev wj:=187432960
abbrev wk:=184550091
abbrev wl:=170394240
abbrev wm:=151044096
abbrev wn:=101451072
abbrev wo:=101450048
abbrev wp:=0x9218a49249248a3924924
abbrev wq:=0x8a39a49258e49249228a2
abbrev wr:=0x8618618a28a28a4924922
abbrev wt:=9963942
abbrev wu:=9853248
abbrev wv:=3727374
abbrev ww:=0x248618a28a28a4924922
abbrev wx:=0x218a49249248a3924924
abbrev wy:=0x218618a28a28a4924922
abbrev wz:=0x218618628a28e38a28a2
lemma d8:X.all (fun x=>(Nat.land x b2==x)&&(x != 0)&&(x != b2))=true:=by decide +kernel
lemma e0:X.Nodup:=by decide +kernel
abbrev Rb:List (ℕ×ℕ):=[]
abbrev Rc:List (ℕ×ℕ):=[]
abbrev Rd:List (ℕ×ℕ):=[]
abbrev Ph:List (ℕ×ℕ):=[]
abbrev Pi:List (ℕ×ℕ):=[]
abbrev Pj:=[(lc,5)]
abbrev Pk:=[(gb,5),(ei,6),(uf,7),(ug,5)]
abbrev Pl:=[(et,5),(ff,5)]
abbrev Pm:=[(dx,7),(dz,7)]
abbrev Pn:=[(fy,6)]
abbrev Po:List (ℕ×ℕ):=[]
abbrev Pp:=[(ey,8)]
abbrev Pq:=[(td,5),(mm,5),(ny,6),(lr,6)]
abbrev Pr:List (ℕ×ℕ):=[]
abbrev Ps:=[(kx,5),(wf,5),(jr,5),(wl,5),(jb,7)]
abbrev Pt:=[(ks,5),(tb,6),(ga,5),(lp,5),(23997186070,9),(25081937943,8),(32723435520,7),(ku,9),(uk,8),(ty,9),(s7,5)]
abbrev Pu:=[(rd,7),(uh,5),(fe,7)]
abbrev Pv:=[(oz,8)]
abbrev Pw:=[(oz,8)]
abbrev Fb:List (ℕ×ℕ):=[]
abbrev Fh:=[(ui,5),(o9,5)]
abbrev Da:List (ℕ×ℕ):=[]
abbrev Db:=[(wh,4)]
abbrev Jw:=[(fe,8),(rd,7),(o0,5),(o9,5),(uy,5),(kr,5),(ui,5)]
abbrev Jx:=[(fe,7),(rd,7),(uy,5),(o9,5)]
abbrev Px:List (ℕ×ℕ):=[]
abbrev Py:=[(es,4)]
abbrev Pz:=[(km,6)]
abbrev Qa:=[(fj,9),(te,9),(nt,5),(et,5),(mx,6),(kz,6),(fz,9),(gf,9)]
abbrev Qb:=[(kp,11)]
abbrev Qc:=[(wf,5),(201327372,5)]
abbrev Cp:List (ℕ×ℕ):=[]
abbrev Cq:List (ℕ×ℕ):=[]
abbrev Cr:=[(la,5),(wk,7),(lr,7)]
abbrev Cs:=[(vi,5),(kf,8),(iq,8),(54539059250,9)]
abbrev Ct:=[(me,11)]
abbrev Cu:=[(ka,5)]
abbrev Cv:=[(vp,5),(kh,5),(ju,5)]
abbrev Cw:=[(sq,5),(ju,5),(698613801,8),(834928689,8),(ft,7),(53448278016,6),(ke,9),(698613760,5),(vp,5)]
abbrev Cx:=[(ct,11)]
abbrev Cy:=[(ty,9)]
abbrev Cz:List (ℕ×ℕ):=[]
abbrev Dc:=[(ta,6),(kr,5),(ud,5),(ue,5)]
abbrev Dd:=[(em,7),(nl,5),(uc,5)]
abbrev De:=[(lp,5),(es,5),(gv,5),(lq,5),(gk,6),(ir,7),(ia,5),(nq,5),(my,5),(ga,5),(ks,5),(eu,7),(fu,8),(fx,7),(ka,5)]
abbrev Df:=[(lp,5),(es,5),(gv,5),(lq,5),(gk,6),(ir,7),(ia,5),(nq,5),(my,5),(ga,5),(ks,5),(eu,7),(fu,8),(ka,5)]
abbrev Dg:=[(lp,5),(es,5),(gv,5),(lq,5),(gk,6),(ir,7),(ia,5),(nq,5),(my,5),(ga,5),(ks,5),(eu,7),(fu,8)]
abbrev Dh:=ac
abbrev Di:=ac
abbrev Dj:List (ℕ×ℕ):=[]
abbrev Dk:=[(ev,5),(ga,5),(11814043648,4)]
abbrev Dl:=[(ux,5),(gv,5),(ev,5),(ji,5),(mm,5),(ga,5),(sh,5),(sn,5),(td,5),(si,5),(kw,8),(ku,9)]
abbrev Dm:=[(ux,5),(gv,5),(ev,5),(ji,5),(mm,5),(ga,5),(sh,5),(sn,5),(td,5),(si,5),(kw,8)]
abbrev Dn:List (ℕ×ℕ):=[]
abbrev Do:=[(36516274176,5)]
abbrev Dp:=[(28353495066,6),(rh,6),(eu,6),(ns,6)]
abbrev Dq:=ad
abbrev Dr:=ad
abbrev Ds:=[(ev,5),(ji,5),(mm,5),(ux,5),(ff,5),(gb,5),(23628087318,7),(ub,7)]
abbrev Dt:=[(fz,7),(ey,6),(lp,5),(es,5),(nt,5),(1835463,6),(lq,5),(gv,5),(gf,8),(mw,9)]
abbrev Du:=[(fz,7),(ey,6),(lp,5),(es,5),(nt,5),(1835463,6),(lq,5),(gv,5),(gf,8),(fk,6)]
abbrev Jy:=[(jc,5),(s9,5),(nt,5),(ry,5),(jv,7),(fk,7),(fk,8)]
abbrev Jz:=[(jc,5),(s9,5),(nt,5),(ry,5),(jv,7),(fk,7)]
abbrev Dv:=[(sl,5),(et,5),(318768339,7),(dz,7),(fj,9)]
abbrev Dw:=[(et,5),(ev,5),(ji,5),(jr,5),(mm,5),(ux,5),(kv,7),(3670926,7)]
abbrev Dx:=[(fz,7),(mx,7),(dx,7),(mw,9)]
abbrev Dy:=[(dz,7),(dx,7),(ey,6),(ff,5),(et,5),(jd,5),(ou,5),(ka,5),(gv,5),(es,5),(gf,9)]
abbrev Dz:=[(dz,7),(dx,7),(ey,6),(ff,5),(et,5),(jd,5),(ou,5),(ka,5),(gv,5),(es,5),(fj,9)]
abbrev Ea:=[(dz,7),(dx,7),(ey,6),(ff,5),(et,5),(jd,5),(ou,5),(ka,5),(gv,5),(es,5),(mw,9)]
abbrev Eb:=[(dz,7),(dx,7),(ey,6),(ff,5),(et,5),(jd,5),(ou,5),(ka,5),(gv,5),(es,5),(jv,6)]
abbrev Ec:=[(fj,9)]
abbrev Ed:=[(mw,9)]
abbrev Ee:=[(dx,6),(gf,8),(gn,6),(fz,7),(kz,5),(s8,6),(fk,6),(mx,6),(km,5),(vv,5),(vx,6),(vw,8),(et,5),(es,5),(gv,5),(lq,5),(ey,6)]
abbrev Ef:=[(dx,6),(gf,8),(gn,6),(fz,7),(kz,5),(s8,6),(fk,6),(mx,6),(km,5),(vv,5),(vx,6),(vw,8)]
abbrev Eg:=[(em,7),(pw,5),(nl,5),(kh,5),(px,5),(gb,5),(el,8),(nf,7),(pg,8),(tu,9)]
abbrev Eh:=[(em,7),(pw,5),(nl,5),(kh,5),(px,5),(gb,5),(el,8),(nf,7),(pg,8),(pf,9)]
abbrev Ei:=[(em,7),(pw,5),(nl,5),(kh,5),(px,5),(gb,5),(el,8),(nf,7),(pg,8),(tj,6)]
abbrev Ej:=[(ct,10),(cq,10),(uk,8),(ks,5),(ga,5),(lp,5),(es,5),(lq,5),(nq,5),(ia,5),(tb,6),(kp,10),(s7,5),(ev,5),(gj,5),(sg,5),(me,10),(rc,6),(ns,6)]
abbrev Ek:=[(fd,7)]
abbrev El:=[(ub,7),(dx,7),(fc,8),(lc,5),(2359881,5),(so,7),(ko,8)]
abbrev Em:List (ℕ×ℕ):=[]
abbrev En:List (ℕ×ℕ):=[]
abbrev Eo:List (ℕ×ℕ):=[]
abbrev Ep:=[(ll,6),(tk,5),(53435633664,4)]
abbrev Eq:=[(ep,6),(lv,4),(sk,4),(ms,4),(mh,4),(ip,6),(fd,6),(em,6),(mg,6),(jy,6),(el,7),(gw,7),(gw,8)]
abbrev Er:=[(ep,6),(lv,4),(sk,4),(ms,4),(mh,4),(ip,6),(fd,6),(em,6),(mg,6),(jy,6),(el,7),(gw,7),(el,8)]
abbrev Es:=[(ep,6),(lv,4),(sk,4),(ms,4),(mh,4),(ip,6),(fd,6),(em,6),(mg,6),(jy,6),(el,7),(gw,7),(ep,7),(jy,7)]
abbrev Et:=[(ep,6),(lv,4),(sk,4),(ms,4),(mh,4),(ip,6),(fd,6),(em,6),(mg,6),(jy,6),(el,7),(gw,7),(fd,7)]
abbrev Eu:=[(ep,6),(lv,4),(sk,4),(ms,4),(mh,4),(ip,6),(fd,6),(em,6),(mg,6),(jy,6),(el,7),(gw,7),(60129775104,4)]
abbrev Ev:=[(fc,9),(im,10),(fb,10),(em,7),(uf,7),(uc,5),(gb,5),(jl,9),(uh,5),(ug,5),(20401172499,7),(fg,9),(ei,6),(nf,7),(52626395185,8)]
abbrev Ew:=[(vy,7),(jv,7),(318768320,4),(la,5),(os,8),(ep,7),(vu,5)]
abbrev Ex:=[(9963904,4)]
abbrev Ey:=[(ka,5),(86037,5),(re,5),(ri,7)]
abbrev Ez:=[(42949836840,5),(ft,7),(nx,7),(en,7),(fx,7),(11980845,8)]
abbrev Fa:=[(rk,5),(my,5),(45801799722,7),(lm,7),(15270936590,9),(gy,9),(45812809770,9),(mj,9),(783999022,10),(671252520,5),(mb,7)]
abbrev Fc:=[(s5,9),(jv,7),(vm,7),(208000,5),(838864000,5),(302064768,5),(ms,5),(vy,7),(ep,7),(ry,5),(79040,5)]
abbrev Fd:=[(gy,9)]
abbrev Fe:=[(po,10),(kb,9),(46892318763,9),(gy,9),(mj,9),(11995754507,9)]
abbrev Ff:=[(fl,8),(fy,7),(os,8),(ey,8),(iz,7)]
abbrev Fg:=[(dp,11)]
abbrev Fi:=[(kl,8),(ep,8),(fy,8),(fk,8)]
abbrev Fj:=[(il,11)]
abbrev Fk:=[(fq,11)]
abbrev Fl:=[(iz,6)]
abbrev Fm:=[(fy,7),(29120,5),(fl,8),(ey,8),(nt,5),(100688256,5),(jd,5),(pa,5),(mv,7)]
abbrev Fn:=[(dp,11)]
abbrev Fo:=[(fq,11)]
abbrev Fp:=[(fk,7),(ep,7),(vm,7),(kl,7),(fy,7),(pa,5)]
abbrev Fq:=[(iz,8)]
abbrev Fr:=[(fl,8)]
abbrev Fs:=[(os,8)]
abbrev Ft:=[(fl,8)]
abbrev Fu:=[(vt,5),(vu,5)]
abbrev Fv:=[(117469184,5),(vt,5),(sg,5),(620908544,5),(630456320,5),(iz,7),(vs,7)]
abbrev Fw:=[(ms,5),(s5,9),(ep,7),(fy,7),(kl,7),(fk,7),(fj,9),(385971648,9),(il,10),(dp,10)]
abbrev Fx:=[(ft,7),(ri,7),(ov,7),(ei,7),(eg,7),(gx,7)]
abbrev Fy:=[(va,4),(ln,4),(o0,5),(kx,5),(7518027776,5),(jr,5),(kv,7),(iu,7),(255591360,9)]
abbrev Fz:=[(fj,9),(s9,5),(ry,5),(gb,5),(28353495040,5),(nr,7),(fd,7),(25087967232,9),(mf,10),(md,10),(dm,10)]
abbrev Ga:=[(fj,9),(pf,9),(dj,10),(nv,9)]
abbrev Gb:=[(gj,5),(gz,5),(6442475526,5)]
abbrev Gc:=[(gn,8)]
abbrev Gd:=[(ka,5)]
abbrev Ge:=[(gn,8)]
abbrev Gf:=[(31146115101,9)]
abbrev Gg:=[(gp,8)]
abbrev Gh:=[(ka,5),(es,5),(ei,6),(fx,6),(ou,5),(ga,5),(fu,7)]
abbrev Gi:=[(jt,9)]
abbrev Gj:=ae
abbrev Gk:=ae
abbrev Gl:=ae
abbrev Gm:=ae
abbrev Gn:=[(ri,6),(dx,6),(vb,7),(ez,8),(77843,4),(79059,6)]
abbrev Go:=[(sj,6),(ep,6),(ez,8),(ju,5),(12779568,5),(8915106,5),(jt,8),(oo,9),(vl,7)]
abbrev Gp:=af
abbrev Gq:=af
abbrev Gr:=af
abbrev Gs:=af
abbrev Gt:=[(gf,9)]
abbrev Gu:=[(13312050,6),(5857302,5)]
abbrev Gv:=[(fy,6),(dz,6),(sp,7),(lf,7),(ez,8),(pa,4),(tf,6),(5857302,5)]
abbrev Gw:=[(sq,5),(sn,5),(lz,5)]
abbrev Gx:=[(ly,7),(sn,5),(sq,5),(pp,7),(ft,7)]
abbrev Gy:=[(ly,7),(sn,5),(sq,5),(pp,7)]
abbrev Gz:=[(gf,8),(oo,9),(335626260,5),(24966,5),(et,5),(kl,6),(ej,9),(gr,9),(gg,8)]
abbrev Ha:=[(ez,8),(90134,5),(ff,5),(91520,5),(dz,7),(ep,7),(tf,7),(lf,8)]
abbrev Hb:=[(ej,10),(il,10)]
abbrev Hc:=[(oo,10),(gr,10)]
abbrev Hd:=ae
abbrev He:=[(sj,8)]
abbrev Hf:=[(wk,7),(jc,5),(ks,5),(184549387,5),(sl,5)]
abbrev Hg:=[(224694,9)]
abbrev Hh:=[(ep,6),(90134,5),(24966,5),(re,5),(sj,7),(tf,7)]
abbrev Hi:=[(ej,10)]
abbrev Hj:=[(il,10)]
abbrev Hk:=[(gr,10)]
abbrev Hl:=[(jt,8),(ez,8),(fk,6),(fy,6),(ep,6),(jd,5),(gf,8),(gr,9)]
abbrev Hm:=[(gf,8),(ez,8),(jt,8),(fk,6),(s8,6),(fy,6),(tf,6),(lf,7),(216372,5),(oq,6),(851968050,6),(647651328,4),(vl,7),(gg,8)]
abbrev Hn:=[(ku,9)]
abbrev Ho:=[(mz,8)]
abbrev Hp:=[(mz,8)]
abbrev Hq:List (ℕ×ℕ):=[]
abbrev Hr:=[(jd,5),(wi,4),(ev,5),(sh,5),(ln,5),(kv,7)]
abbrev Hs:=[(jn,9)]
abbrev Ht:=[(ga,5),(sf,6),(jb,6),(ev,5),(jd,5),(ln,5),(kv,7)]
abbrev Hu:=[(eo,10),(s6,10),(cr,10),(pk,11),(rb,10),(mi,10),(nr,7),(kc,10)]
abbrev Hv:=[(jj,9),(jo,9),(fg,9),(ti,10),(dm,10),(ct,10),(cs,11),(dz,7),(46903593664,10),(tw,7),(uo,7)]
abbrev Hw:=[(fc,8),(fg,9),(ny,6),(em,7),(jl,8),(im,9),(fb,10),(ft,6),(pu,8)]
abbrev Hx:=[(fc,8),(fg,9),(ny,6),(em,7),(jl,8),(im,9),(fb,10),(ft,6)]
abbrev Hy:=[(lu,11)]
abbrev Hz:=[(fa,11)]
abbrev Ia:=[(so,6),(pt,7),(pu,8),(tw,7)]
abbrev Ib:=[(pt,7),(jy,7),(ep,7),(ua,7)]
abbrev Ic:=[(ld,9),(dx,6),(ts,9),(61218463353,10),(pd,10),(jk,9)]
abbrev Id:=[(iz,8)]
abbrev Ie:=[(26850100825,9)]
abbrev If:=[(fv,10)]
abbrev Ig:=[(jk,10)]
abbrev Ih:=[(im,9),(ua,7),(so,6),(eg,7),(ei,7),(pu,8),(rj,9),(ko,7)]
abbrev Ii:=[(tu,9),(rj,10)]
abbrev Ij:=[(pf,9),(dj,10)]
abbrev Ik:=[(ld,10),(im,10)]
abbrev Il:=[(fa,11)]
abbrev Im:=[(jk,10)]
abbrev In:=[(jl,8),(11184810,8),(ez,8),(fg,9),(dj,9),(ip,6),(iq,6),(em,6),(13110450,6),(79059,6),(ep,6),(fd,6),(ft,6),(gx,6),(pl,8),(ve,7),(tg,9),(fv,9),(fv,10)]
abbrev Io:=[(jl,8),(11184810,8),(ez,8),(fg,9),(dj,9),(ip,6),(iq,6),(em,6),(13110450,6),(79059,6),(ep,6),(fd,6),(ft,6),(gx,6),(pl,8),(ve,7),(tg,9),(fv,9)]
abbrev Ip:=[(rz,10),(eo,10),(rb,10),(fg,9),(tz,9),(ej,10),(pk,11),(pc,12),(nv,9),(gw,8),(mi,10)]
abbrev Iq:=[(vn,12)]
abbrev Ir:=[(en,6),(kk,6),(pv,6),(vd,6),(wv,5),(lz,5),(jp,6),(iq,6),(jq,6),(vc,7),(ly,7),(mb,8)]
abbrev Is:=[(en,6),(kk,6),(pv,6),(vd,6),(wv,5),(lz,5),(jp,6),(iq,6),(jq,6),(vc,7),(ly,7),(kk,7)]
abbrev It:=[(en,6),(kk,6),(pv,6),(vd,6),(wv,5),(lz,5),(jp,6),(iq,6),(jq,6),(vc,7),(ly,7),(mb,7),(tq,7)]
abbrev Iu:=[(gp,6),(gn,6),(ei,6),(fx,6),(gk,6),(eu,6),(kq,5),(ir,7),(fu,7),(si,5),(kt,5)]
abbrev Iv:=[(gp,6),(gn,6),(ei,6),(fx,6),(gk,6),(eu,6),(kq,5),(ir,7),(fu,7),(fu,8)]
abbrev Iw:=[(gp,6),(gn,6),(ei,6),(fx,6),(gk,6),(eu,6),(kq,5),(ir,7),(fu,7),(ra,7),(ei,7),(ga,5)]
abbrev Ix:=[(gp,6),(gn,6),(ei,6),(fx,6),(gk,6),(eu,6),(kq,5),(ir,7),(fu,7),(ra,7)]
abbrev Iy:=[(ul,9)]
abbrev Iz:=[(ul,9)]
abbrev Ja:=[(fx,6),(gp,6),(gk,6),(jp,6),(tb,6),(11995709451,6),(lr,6),(ny,6),(rh,6)]
abbrev Jb:=[(kp,10),(cq,10)]
abbrev Jc:=[(352407552,5)]
abbrev Jd:=[(oq,6),(tm,5),(mu,5),(vo,5),(th,7),(jh,9),(kd,9),(eo,10),(lm,6),(kf,7),(ix,8),(kb,8)]
abbrev Je:=[(oq,6),(tm,5),(mu,5),(vo,5),(th,7),(jh,9),(kd,9),(eo,10),(lm,6)]
abbrev Jf:=[(fy,7),(ip,6),(lx,7),(jy,7),(tr,4)]
abbrev Jg:=[(jh,10)]
abbrev Jh:=[(352408917,9)]
abbrev Ji:=[(57797726261,10)]
abbrev Jj:=[(gi,9)]
abbrev Jk:=[(po,10)]
abbrev Jl:=[(gi,9)]
abbrev Jm:=[(jh,9),(kd,9),(eu,6),(eg,6),(ml,8),(kr,5),(gi,7)]
abbrev Jn:=[(ml,9),(ix,9)]
abbrev Jo:=[(lm,6),(gx,7),(229432,5),(kf,7),(ix,8),(kb,8)]
abbrev Jp:=ag
abbrev Jq:=ag
abbrev Jr:=ag
abbrev Js:=[(ix,9)]
abbrev Jt:=[(po,10)]
abbrev Ju:=[(gk,6),(jh,9),(kr,5),(kd,9),(gi,7),(oq,6),(eu,6),(se,6),(eg,6),(ud,5),(ta,6),(688033833,6),(lm,6),(ll,6),(nx,6),(ue,5),(eo,9)]
abbrev Jv:=[(903303221,9),(ct,9),(md,9),(kg,9),(fg,9),(cy,11),(pc,12),(cu,12),(s6,10),(ti,10),(rz,10),(rb,10),(46903590955,10),(pk,11),(cs,11),(co,11),(iz,6),(15032443776,6),(fx,6),(km,5),(rc,6),(wg,5),(jb,6),(kq,5),(67612438462,12),(fv,9),(32715573150,9),(fr,9),(pl,8),(lf,7),(10918464,4),(52626395136,4),(mf,9)]
lemma b7:((((((((((N (O 0x7c28418c57808038843603df46331e3a142239a35945d3183db41c34e3cd4d45531c8247) gz gj an aj)&&(N (O 0x5e359f49e4e056252115110d00c04e0d008f5dd55949859a51c4db0c11025cb5074865484ca589) ff gz ah an))&&(N (O 0x1567532d55d44528d770128314240088570a6476497483467cb7106cd64f7ce64c85169f7618e069e61975a) ju ff ap ah))&&(N (O 0x6176916cb70566361a49448e5485824e00160100ca06261b31548f4890033611921de1d31cd) mu ju ar ap))&&((((N (O 0x6dc69d0c408586282324a20b3d0391556517) ks mu ar ar)&&(N (O ie) en dz X X))&&(N (O 0x8146a039a8556e13db7d76631cb35d4d104565335f79261e31889672241c) tb en X X))&&(N (O 0x968132153926970c48412432023c06c584a7c77c980834664b7d088d84f80e7cc71186279f6236dc61961b) ev et ai ah)))&&((((N (O 0x6a068859572188929b40f1035972a370b89d41110549361f78719930d00159289e28671840c1002a270a) es ev ai ai)&&(N (O 0x55686224a3d06dc0c4) ga es ai ai))&&(N (O 0x940a008808e05305f04704d0164a278a19061c30431201e30600c0d50e10c90cf15716314b151) lp es ai ai))&&(N (O 0x7d68938158547928d78847c18438027808c57ca8878098487868cb8907cd84f80e78c8d17e282165c69b) gb ff an ah)))&&((((N (O 0x160d305509411215778a8477c98088868cb8907cd84f80e78c8d17a285f61c6d9) ei dx X X)&&(N (O 0x1132954148927171c33427c064588a7c718930878660b8907cd78f78e84c6d17a06a361b61a) uf dx aq ah))&&(N (O ex) kt lc ah ah))&&(N (O 0x11771389229441502361f1a03210457046416001c234365d2da45b1cb389351) ug kt aq ah)))&&(((((((bc.all (fun a=>an.contains a))&&(bc.all (fun a=>aq.contains a)))&&(N (O 0x29422018824e2da1c21131df0070cd1597162e260a6d075c1442d219e84c8d87558e12c974f5db1432e3751) 23997186070 fc bg bc))&&(N (O 0x7166536d561469275700288a7c78497888068cb71064d6cf68e60c75161a) 25081937943 6030807 ar ah))&&((((N (O 0x65234c1c00464de7d86d52436e16942026a07d63500441ca6624dc4d73511c504b7e365d65365f) sf ei X X)&&(N (O 0x20651855b4d949a5dd59c81e38c080) jb sf X X))&&(N (O 0x5d48e02c845a74e1425d58e12c975b44f14345d35931841c) fy jb X X))&&(N (O 0x1168932951144127170c48412432823c06c584a7c77c988834664b85080d88f7ce7cc69179f8216236dc61961b61a) 32723435520 lf X X)))&&((((N (O 0x18c24f4d41ce0423487e065a2902d1) fl fl az br)&&(N (O sx) fl fl ax az))&&(N (O 0x50e4cd5d148c54f590) ey fl ax ax))&&(N (O 0x164931956147923170c41812436c28403c56ca60720968880638b69084d6cf70e88c6916e26df7217608de6a375c69961b) ku te bg ax)))&&((((N (O 0x4934954947046016436c268074570a6876096486c674b7106cd68f60e64c75172265f6e16a061e76361961b61a) td et ah ah)&&(N (O fp) mm et ah ah))&&(N (O 0x5542603c80da84e6c24d51e134905b7cf6434971a330b01d79160505931e3062a240a11c) iu en X X))&&(N (O 0x4864c95475085cb58a01805b0d909a15d11c7e100c0cf04d08e151110043) ny iu X X))))&&(((((((N (O 0x7944a018831a60e0028553db7d74e31cb35d65104549379f18761930d00189641c) lr en X X)&&(N (O 0x5168130952146923970848412426c03c520a88770640b3908cd74c82265e69c) uk kw ai ah))&&(N (O 0x1d42602da18e2827d58db78f8834d77e31cb4dd49158565360d701612400716) kx ev al ai))&&(N (O 0x5173960938126942156a346215f69e7602e10853440806421c339d41c35945841a29b38b30a3474064484093d038c) nm kt ai ah))&&((((N (O 0x5542608483da6ce0c25d52e18c945b74f1432e345d1df35919e3182a241c) wf nm aw ai)&&(N (O 0x1d42602da18e2827d58db78f88365761170548d581400) jr ev al ai))&&(N (O 0x49701631379261419502312241f11e7202a11850c43c12806c224325d19c45929825a2db30b3ca3474064483493d131038d) vf rg ao ah))&&(N (O 0x1c024c2122982de0cd09311915f0c22483ce3d441a46054f59b5e15907625d1) wl vf al ao)))&&((((N (O 0x160d30550941121573043c134338240044578a8477c98088868cb3103cd61c6d9) eg dx aj ah)&&(N (O 0x1c01812822432042c54cc48d58e54f5105d17d879989a85b81c8dd) jb eg al aj))&&(bz.all (fun a=>al.contains a)))&&(bz.all (fun a=>aw.contains a))))&&((((N (O 0x8547a07887ce89a8c20d301f8c704d1191415564a284a0d055c5c425219e8cc8582c06d55cf743151) ty jn bg bz)&&(N (O 0x20949851b4d955a5dd59c3123953533d445741631e3a135f3e0463422083) pa wl al al))&&(N (O 0x68808768938a50680b6ce0cd68f69054c8516426436444c07c57146536d569669289761a71b79d7a07a17a2) s7 pa ai al))&&(bg.all (fun a=>ar.contains a)))))&&(((((((bg.all (fun a=>ai.contains a))&&(N (O 0x1401411422c62c72c844c44d44e5d25d35d475875975a8de8df8e0) gx eg aj aj))&&(N (O 0x8028418837c58c078468e6cd70f65174c6106a071f6216e365e76275975b61d71824728928b286553595597592) fe gx an aj))&&(N (O lg) rd fe an an))&&((((N (O 0x5948a028871a40e1025958a128971b40f1034977a318b61d31100559289e28671840c100) uh nm aq ai)&&(N (O 0x260e64d6cf75168c7101a01df2612e321e2a2494) oz fl bh ax))&&(N (O 0x2201df2612e319e2a2) oz fl bo ax))&&(N (O 0x59771611389229441572376215f71e2e04611056446401c234361c19a31b28b18a389411310) ng kt aq ah)))&&((((N (O 0x7dc6621ca3500444d66587de1c634c0404d281d6a320b3910855177d985b) o0 ng ak aq)&&(N (O 0x79980d8538c188731a3d44424086d27407065c358910b) o9 o0 an ak))&&(N (O lg) uy o9 an an))&&(N (O 0x7dc8dd79885b81a8998848c57808438027c136246331e3e13a041f40a44b3063c93883473504d6) ui rf an ar)))&&((((bs.all (fun a=>an.contains a))&&(N (O ss) kr sd X X))&&(bs.all (fun a=>ak.contains a)))&&(an.all (fun a=>a==cf||bs.contains a)))))=true:=by decide +kernel
lemma b9:(((((((((([cd,cf,ci,ch].all (fun r=>(cf::[cd,ci,ch]).contains r))&&(an.all (fun a=>a==ci||bo.contains a)))&&([cd,ci,ch].all (fun r=>(ci::[cd,ch]).contains r)))&&(an.all (fun a=>a==cd||bh.contains a)))&&(((([cd,ch].all (fun r=>(cd::[ch]).contains r))&&(an.all (fun a=>a==ch||bc.contains a)))&&([ch].all (fun r=>(ch::[]).contains r)))&&(N (O 0x2231df2de1a02a226169164d74c60e7106cf51d4d95d849a59c55b1851c12002c22842435cb4c748650858a549) s5 ea al an)))&&((((N (O rp) fj s5 al al)&&(N (O 0x1d62932552142d21972841c12432021802c534a4073c938844630b7e28de65c758) 9054336 lc al ah))&&(N (O 0x2c644c1406946536d57167526178de) 50344128 9054336 al al))&&(N (O 0x54f4cd48c5d150e5905614df49e5e35205a25434c14805c5502584) la 50344128 al al)))&&((((N (O 0x48960778830b00a4db7da35d05c7925157d38143970968213e30e238f150083) jc la ao al)&&(N (O 0x8020638c69251881e6536d5716757) nt jc ai ao))&&(N (O 0x81d51769138b08522321a80e85c5566d03ca0c426225b84f79878c7867d97cd7c7) ia ju ai ap))&&(N (O 0x942200551e17c965b34f4c34d77e31cb65d3510450531df01219e1162a2) et ia ai ai)))&&(((((((N (O lh) mx dx X X)&&(N (O 0x4a04c854e5da5825d361f6476cd7597014967a260a8508dc7845d219e74624c2d82c02616c945b4432e315d) es ji X X))&&(N (O 0x5163843413c340230044520a8107cd84f88e78c8d16a265f6e172061e763) kz km ax bi))&&(N (O 0x5166846416c370260074520a390822) fz fz ax bi))&&((((N (O 0x1d60553546527d72841c128340270088524a3c86c684b6d064d70f30e60c79172265f6e162069e6236dc758) gf fc ax bc)&&(ax.all (fun a=>al.contains a)))&&(ax.all (fun a=>ai.contains a)))&&(N (O mr) kp cr bo ax)))&&((((N (O rq) vi s7 ap ai)&&(N (O 0x6d67136556146927570c40c100224a2471886506cd70f68e60c75172265f6e162069e7636dc6d9) 201327372 lc ar ah))&&(bv.all (fun a=>aw.contains a)))&&(bv.all (fun a=>ar.contains a))))&&((((N (O 0x5942a088840e11a70255325f8473cd0d96c155285e2463cc6d80c05d52e18c944f15b743) kf sc bn bv)&&(N (O 0x51968d39f09380120709a50e0a00945586cc3de0d28402465db74f4611558c32c98dd1515e315759c5905a2116) iq gp bn aN))&&(N (O 0x6466c960768874b70a4d27de34c040) la la ar al))&&(N (O 0x6d66537156146927570c400224a18871064d6cf68e60c7516e265f72162069e763) wk dz ar ah))))&&(((((((be.all (fun a=>ar.contains a))&&(N (O 0x8568937d58148d27977c48418838027808c56ca70764968874660b6506cd70f68e60c75172265f6e16a075e623) 54539059250 tc bn be))&&(bn.all (fun a=>ap.contains a)))&&(N (O 0x4945d20021401882c630e44c7a08de61a758) me pe bj bn))&&((((N (O 0x5564935d40c400114224a1872c83d030d44e86279f8e06dc61975a) sq ff ah ah)&&(N (O 0x590da3ce8605546c224801815b44f8e15d57432c915d11c) 698613801 gp bd aN))&&(N (O 0x5911a40e8a059470228801815b44f8e15d57432c971d4118a359710528b) 834928689 gp bd aN))&&(N (O 0x8967938557d48d28170010021401871882c630d30e44c72261f6e166075e6a369975a758) ft lr bd be)))&&((((N (O 0x49349500100318718930d30f79f7a161961b) ka ff ah ah)&&(N (O 0x5d65d47446416c37026006858ca7c784988878680b69064d6cf74e60c7118228e0) 53448278016 kz ah ah))&&(N (O ro) vp ju ap ap))&&(N (O 0x8dd8d18cb81a80e80885c5566d03ca0c426225b84f79878c7867d97cd7c7) kh ju ap ap)))&&((((bd.all (fun a=>ap.contains a))&&(N (O 0x5544a05484da58e5c26d56214c965b70f7436177a348b7dd89178519f64728d48171231e58629840c880110) 698613760 ia ah ai))&&(bd.all (fun a=>ah.contains a)))&&(N (O rr) ct kc ay bd))))&&(((((((N (O 0x946a068801562178919b30f4834971a360b79d31100501379f18761930d48161e60611672270a) gv ia ai ai)&&(N (O 0x82309f39e6a022252121110d40c70e29058f69d1592182dc5db0851001c44c3286489517592) lq gz ai an))&&(N (O 0x200560e64d6cf69174c7107a07a375a61d18818b494497) gk en X X))&&(N (O 0x561130950140d21576447016836026c074564a7076c968860674b71064d68f60e6cc75166271f6216e069e763) ta jp X X))&&((((N (O 0x7e381f81e8a065168d74c70e6106cf05d09915811a01c0db1050010801021cb2072062884d7513512594) tk kr X X)&&(N (O 0x69d82320b39108551769981f20738d081513) ud tk X X))&&(N (O 0x8a040e15d05901811a09c0db288594) ue kr X X))&&(N (O 0x5905d148c54f50e4cd) ir gi X X)))&&((((N (O 0x1567538d22d445516312271f11e2a04214450c46c14002423c36dc6d81da35b44b40a3473c63c83093103ce) ph kt ap ah)&&(N (O rp) nq ph ai ap))&&(N (O 0x6a06886e16c976374b65f64761e60672270a) my ia ai ai))&&(N (O 0x946a008808e01562148979b18f30315776314b15131379f00761948d18119261e30600c11672210a110) ks ev ai ai)))&&((((N (O 0x1c01812422032c42854cc48d54e50f5d05916526136d46957567177d879985a81b8dc89d) fy eg al aj)&&(N (O 0x68808768938a50680b70e10d70f58c8916426434c07c56d465369571669285761a79d7a07a1) eu fy ai al))&&(N (O 0x7a331149d4d95d851a59c55b5c54c148050258454348b4c75c650858a549) em fe an an))&&(N (O 0x7a381e4914cd50c5ce59054f51d4d95d849a59c55b5c54c148050258454348b4c75065c858a549517512) nl gz an an))))=true:=by decide +kernel
lemma a7:((((((((((N (O 0x8a040e71a102288594) uc gz an an)&&(N (O ij) fu el ai an))&&(N (O 0x160d311509405215704400378a8478898087c68cb7d088d78f80e84c8d186279f7a161c6d961b) fx dz aj ah))&&(N (O 0x1c11d09815b0da0594845855005c35424c15625235de4a15a04df5ca54b5865094884c75905d148c54f50e4cd496497512515) ka mu aj ar))&&((((bj.all (fun a=>ai.contains a))&&(bj.all (fun a=>aj.contains a)))&&(ay.all (fun a=>ai.contains a)))&&(ay.all (fun a=>ah.contains a))))&&((((ai.all (fun a=>a==cp||ay.contains a))&&([63,cp,ce].all (fun r=>(cp::[63,ce]).contains r)))&&(ai.all (fun a=>a==63||bj.contains a)))&&([63,ce].all (fun r=>(63::[ce]).contains r))))&&((((ai.all (fun a=>a==ce||bg.contains a))&&([ce].all (fun r=>(ce::[]).contains r)))&&(N (O gc) ux ff ah ah))&&(N (O 0x49349500100370a6076496886c674b7106cd60f68e64c75172265f6e16a061e76361961b) gv et ah ah)))&&(((((((N (O 0x5165158047c18838427808c584a7c78098887868cb8907cd84f80e78c8d182282169c69b) ev ff ah ah)&&(N (O ex) ji et ah ah))&&(N (O 0x5164935156846017036c26407456ca64768970860674b71060d6cf68e64c7516a265f7216e061e7636dc61969b) ga ff ah ah))&&(N (O 0x5165135127636a271f65e6206e17456046817006426c365c61969820a20720639038d38c) sh kt ah ah))&&((((N (O 0x5564930c400124a1873d030d86279f6dc619) sn ff ah ah)&&(N (O 0x5165135156847016436c260074580a8877c98487868cb6d068d70f64e60c75186281f65c6d969b) si lc ah ah))&&(N (O 0x3127863d584939480841688a4578cb3537c7) mz fl aF br))&&(aF.all (fun a=>ah.contains a))))&&((((N (O sr) mz mz bt aF)&&(bt.all (fun a=>ah.contains a)))&&(N (O 0x79960d31f49300118781a80e31878c85b84f8dd8d189c890) 11814043648 wj aN aN))&&(aN.all (fun a=>ah.contains a))))&&((((ah.all (fun a=>a==cm||aN.contains a))&&([cd,cf,cm].all (fun r=>(cm::[cd,cf]).contains r)))&&(ah.all (fun a=>a==cf||bt.contains a)))&&([cd,cf].all (fun r=>(cf::[cd]).contains r)))))&&(((((((ah.all (fun a=>a==cd||aF.contains a))&&([cd].all (fun r=>(cd::[]).contains r)))&&(N (O og) cq cq ai ah))&&(N (O mr) fz ir X X))&&((((N (O 0x962133956928172814037008853496467cb6cc85175e) ey ey ai ah)&&(N (O 0x5d65d35d28c48818438027c078544a4073c938834630b7908cd84f80e88c7d175c759758) 36516274176 lc ah ah))&&(N (O 0x3962130958146928174042814038827003853ca2474098486c688b3106cd70f78e60c6916e261f72162065e72369c6d9758) 1835463 tv ai ah))&&(N (O 0x421417ce8cd84f81178c89066075f6e16a361e7221c82c74d45d3) rh en X X)))&&((((N (O 0x7026c16857406436048a085f8a389e61a71d40e3cd41140c59455359759228824728b286) 28353495066 rh X X)&&(N (O rv) eg ei X X))&&(N (O 0x20639868c81e0805123db41c45d359) eu eg X X))&&(N (O 0x7868897c784880b8ca71b71a71d3124153533d43974568e18a044f40e103102105) fe sf X X)))&&((((N (O 0x32341f45e3a03623e101d11915809a05c0db18b287497593) tj fe X X)&&(N (O 0xc21436ce64d74f69160c7108608e175a75b2482c95545d5) ns tj X X))&&(N (O 0x20057a07a349a4d951d5d855b59c5ce4cd49150c54f59018818b) fc py X X))&&(N (O 0x89741611329271441546215f2de7604613441c06423432dd31c1d919819a29b38a2063093d0) ez fc X X))))&&(((((((N (O 0x71064d6cf68e60c75172265f6e16a061e763) jt ez X X)&&(N (O rp) gf jt X X))&&(N (O 0x6d66537156146927570c400224a18871064d6cf68e60c7518627a06dc61a) gg tc bk be))&&(N (O 0x4573944163d5312353) gf gg ay bk))&&((((N (O fp) gb ff ah ah)&&(N (O ex) 23628087318 dz ah ah))&&(N (O fp) ub dz ah ah))&&(N (O 0x561130950140d21576447016836026c07451ca20918835038f30e66271f6e16a061e76369b61a) mw jj aj ah)))&&((((N (O 0x5025815c54805434c46a071f76361e6e166250e4cd5d148c54f590593287) rc ns X X)&&(N (O mr) fk rc X X))&&([63,4032,cp].all (fun r=>(63::[4032,cp]).contains r)))&&([4032,cp].all (fun r=>(cp::[4032]).contains r))))&&((((ai.all (fun a=>a==4032||ax.contains a))&&([4032].all (fun r=>(4032::[]).contains r)))&&(N (O ib) cr cr ao ai))&&(N (O 0x65d0574d134b1c57e365a1d404e4c83427e061c01649030a1847a265b3551cf0494c37e119200c) sl ju ak ap))))=true:=by decide +kernel
lemma b6:((((((((((N (O oh) et ff ak ah)&&(N (O 0x1d66536550543527d718460134300230078570770918840688b7106cd64f6ce64c85172269f6216606de66375969b) 318768339 dz ak ah))&&(N (O oh) dz dz ak ah))&&(N (O 0x4064634c4d21d87de6886c970a74b) jc jc ak ao))&&((((N (O 0x3480494ca7c664b08f51080c6915448406c589271781a7d985b89c79879d8de) s9 9054336 ak al)&&(N (O 0x4c66497c834b04a51869b7d981a39d09c5157943170168213e30e238f150083) nt la ak al))&&(N (O 0x1dc4e264a7d03440562d85de7468cc4401521635d105f4cd21a52050e50225b56154f543) ry ng ak aq))&&(N (O 0x1d66530553546527d72847012834021c088518a60760930864678b6106cd64f64e70c85172269f6216606de6636dc75961a) jv dx ak ah)))&&((((N (O 0x1d60553546527d72841c128340270088520a34740938868680b38f6cc8516a265f7216e061e6236dc69b758) fk dx ak ah)&&(N (O 0x3004013823c33444456067076886c964a74b60c64d68e6cf7107517928938148557d68d7) dx fe bl bs))&&(N (O 0x68639880c09e50021238981b08f52120369564a35c7d00624c41d680809a50e74b45d8d11635c53477d904d4df) fk dx bf bl))&&(bf.all (fun a=>ak.contains a))))&&((((ak.all (fun a=>a==4032||bf.contains a))&&(N (O 0x7161137154142928976446433421c07c568a34740938838680b6d064d70f70e6cc85162265f6a16e071e72375c61b) mx dx aq ah))&&(N (O oi) dx dx aq ah))&&(N (O gq) jr et ah ah)))&&(((((((N (O 0x5165158047c18838427808c520a2098507cd80f88e78c8d169c69b) kv dz ah ah)&&(N (O gc) 3670926 dz ah ah))&&(N (O 0x1160d30550940121574043c134338230044570a6c764968860674b3cd85f) mj jo aj ah))&&(N (O od) gy mj aw aj))&&((((N (O 0x6a06886e16c976374b49361f78719930d00119e60672270a) kb gy aw aw)&&(N (O 0x28971b40f8a1103595) ix kb aq aw))&&(N (O 0x65d3574d11cb0457e339441665b4d534f1c90437e1312353) mw ix aq aq))&&(N (O 0x4804c654c5925185de4c124d2932192df5026ce71476058328958f11571b1615904625c55d1) jd jc ah ao)))&&((((N (O 0x5944a058855a5ce4c271562170974f6438977a348b61d7917c511301f10700d29219e58671828c1004162a2) ou ev ah ai)&&(N (O 0x5164934956846016437026c074570a6c760968864674b69064d6cf70e60c75172261f6616a06de76369c6d961b) es ff ah ah))&&(bt.all (fun a=>ak.contains a)))&&(bl.all (fun a=>ah.contains a))))&&((((bl.all (fun a=>aq.contains a))&&(N (O 0x28928828b71b71a71d5955945978a18a08a340f40e411103102105) jv sf X X))&&(ah.all (fun a=>a==ch||bl.contains a)))&&([cf,ci,ch].all (fun r=>(ch::[cf,ci]).contains r)))))&&((((((([cf,ci].all (fun r=>(cf::[ci]).contains r))&&(ah.all (fun a=>a==ci||ay.contains a)))&&([ci].all (fun r=>(ci::[]).contains r)))&&(N (O ib) cr cr ar ah))&&((((N (O 0x8623d06dc0c424a556) se ta X X)&&(N (O mq) gp se X X))&&(N (O 0x59540f1032898a171b) gn gp X X))&&(N (O 0x1809b0da05915d11c38f2090120d509405315711601e0a10e005f163122) 54093 sd X X)))&&((((N (O 0x48c4cd50e10328958f41571b8a15d1) kz 54093 X X)&&(N (O 0x78c28971b88f4211035952c875a8ce4601425d47cd) ll gk X X))&&(N (O lg) oq ll X X))&&(N (O li) s8 oq X X)))&&((((N (O 0x4cd4df50e52048c49e54f5615d15e35905a2) wg sd X X)&&(N (O 0x7868898478087cb8ca71b71971d5955935978e189f40f40d411103101105) kq wg X X))&&(N (O mr) km kq X X))&&(N (O lh) vv kz X X))))&&(((((((N (O 0x59048c65d7e31cb4d104535750e54f) vx ll X X)&&(N (O 0x7166536d56947526171402c671064d6cf68e60c75172265f6e16a075e623) vw ez X X))&&(X.all (fun a=>a==ci||ai.contains a)))&&([63,4032,cp,ce,cd,cf,ci,ch].all (fun r=>(ci::[63,4032,cp,ce,cd,cf,ch]).contains r)))&&((((X.all (fun a=>a==cp||ah.contains a))&&([63,4032,cp,ce,cd,cf,ch].all (fun r=>(cp::[63,4032,ce,cd,cf,ch]).contains r)))&&(X.all (fun a=>a==63||aj.contains a)))&&([63,4032,ce,cd,cf,ch].all (fun r=>(63::[4032,ce,cd,cf,ch]).contains r))))&&((((X.all (fun a=>a==4032||al.contains a))&&([4032,ce,cd,cf,ch].all (fun r=>(4032::[ce,cd,cf,ch]).contains r)))&&(X.all (fun a=>a==ce||ar.contains a)))&&([ce,cd,cf,ch].all (fun r=>(ce::[cd,cf,ch]).contains r))))&&((((X.all (fun a=>a==ch||aq.contains a))&&([cd,cf,ch].all (fun r=>(ch::[cd,cf]).contains r)))&&(X.all (fun a=>a==cf||ak.contains a)))&&(X.all (fun a=>a==cd||ao.contains a)))))=true:=by decide +kernel
lemma c2:((((((((((N (O ex) kp cr X X)&&(N (O 0x940a009a11359f28740d8997017161220d255e2463cc8586c06d50e115716315d) gj es ai ai))&&(N (O 0x8146a039a8556e13db7d76631cb35d4d104579361f18731948d00131231e31889672241c) sg nm ai ai))&&(N (O 0x8568d38957d48127970c414114214088a7878498c87c680b85080d88f78e8cc7d16dc75975a758) pw ff an ah))&&((((N (O 0x8968d37d58548127978847818c37c284080588a8077898c87c684b89084d80f78e8cc7d175975b75a758) kh et an ah)&&(N (O 0x8968d38557d481279714114214088a7878498c87c680b89080d84f78e8cc7d175975a758) px et an ah))&&(N (O 0x48860718900a78630b5ce74d30f1508cc58270100388069349581261b7d87a1) 903303168 lf X X))&&(N (O 0x6dc86224a3d00c45566d985f2473cd0c1553) 766955520 903303168 X X)))&&((((N (O sr) tq 766955520 X X)&&(N (O 0x5948a028871a40e10259289e28671840c100) el tq X X))&&(N (O 0x40c45e3d240634039858f5e15894c351b10d15f10709989188b81d71082251638a08469c688) ke el X X))&&(N (O 0x45d41c35931839a3db44b40a3473063883c9) nf ke X X)))&&((((N (O 0x1428e045a35939d3183db41c5d42c8) pg py X X)&&(N (O 0x3d60d38542526d73447c21c064540a3473c988840670b3907cd84f80e88c6916a265f6e18e071e76369c758) tu jj aw ah))&&(bw.all (fun a=>an.contains a)))&&(bw.all (fun a=>aw.contains a))))&&(((((((N (O 0x1d60557d43526572448423c06c588840670b8907cd84f80e80c69172265f6e18e069e763758) pf jo ak ah)&&([cf,cm].all (fun r=>(cf::[cm]).contains r)))&&(an.all (fun a=>a==cm||bw.contains a)))&&([cm].all (fun r=>(cm::[]).contains r)))&&((((N (O ij) me fb ai an)&&([63,cp,ce,ck].all (fun r=>(cp::[63,ce,ck]).contains r)))&&([63,ce,ck].all (fun r=>(63::[ce,ck]).contains r)))&&(ai.all (fun a=>a==ck||bo.contains a))))&&(((([ce,ck].all (fun r=>(ck::[ce]).contains r))&&(N (O rr) nd cy ap ai))&&(d6 nd 11 14 bR))&&(bR.all (fun a=>ap.contains a))))&&((((d6 nd 11 14 bu)&&(bu.all (fun a=>ap.contains a)))&&(d6 kc 10 14 bd))&&(N (O rt) 2359881 lc ah ah))))&&(((((((N (O gc) so dx ah ah)&&(N (O gq) fd dz ah ah))&&(N (O 0x4161134152948927173443431c27c064530a7c788918878660b3d088e84c6d16e265f7216208de7636dc75a) im fv aq ah))&&(N (O ru) jl fc bc bc))&&((((N (O 0x5948a028870e11a40259389f28710d4197014967a218a61001c30455285e2466cc0d83c00cf0db75115d) 20401172499 eu aq ai)&&(N (O 0x5d48e02c845a74e1425958a128941b70f10335959289e28671840c10041c) ep jb X X))&&(N (O 0x5d55d45d28847c18c384280078588a7c77898c884680b8907cd80f78e8cc85175b75a758) lv o6 X X))&&(N (O 0x2841c12432021802c5) sk o6 X X)))&&((((N (O 0x2934151148927172841c13431c27c064540a2473c93488466cb38f80c69185f8216236d969b) ms o6 X X)&&(N (O 0x18860778930a00648b60e64d7cf65004c4d10026818036045057946d38557d681285771989b7dd8e1) va 58240 X X))&&(N (O 0x10028658c71241889e4cd65310228870e41459a8a010328940f59571b8a15907165d1757) mh va X X))&&(N (O 0x5d855b49a4d951d59c50c54f5ce4cd4915902c62c88de8e0140142) ip iu X X)))&&((((N (O gq) fd dz X X)&&(N (O 0x59c58a5845d88de74644c2c015215d5cb4d94c74c151a50850255b549543) em fe X X))&&(N (O 0x4163533953d43124578847c18038427808c520969b) mg dz X X))&&(N (O sw) jy jb X X))))&&(((((((N (O 0x5565535d40c40c114224a2472c885088d7cf8ce78c8117e285f6dc6d975a) uq 13048896 X X)&&(N (O 0x5d44602c88ce75a14235f42231e5d58e12c944f75b143463) wu uq X X))&&(N (O 0x1401021038c67c788880984a78b44c40e40f7526537146956d66177987d985a89b81c8dd8a08a1) 53435633664 wu X X))&&(N (O 0x2e31df21e1a02622a12d11cd18c20e29024f2dd1d921819a25c29b0800c4512556) ma pm X X))&&((((N (O 0x4947a018831a60e0023db4977a318b61d31100549379f18731960d00141c) um ma X X)&&(N (O 0x80685888c7c08d268970f64375538a3444561c22d41cb65d3517e30450574c1) uj um X X))&&(N (O 0x35945a74e8e05d41422c841870c89e5921002863db) gw uj X X))&&(N (O 0x8560d33d53d42526d78848814038422807058ca7074496c82c674b7d088d88f7ce70c65182285f6de6a36dc699758) ma ko aw ah)))&&((((N (O 0x7948c889a84e7c231544941b34319729d1c549379f18759930d48161289e28671840c58011c) lx ma au aw)&&(N (O 0x8a040e71a102288594) gw lx au au))&&(N (O 0x1814823037846054c83497ca64b54e8506d18166978dc) eg eg ao aj))&&(N (O 0x1c028c2122582de10d0930d915f0c224870e6946da76058f6d55e1716462757) ep eg al ao)))&&((((N (O 0x2483ce0c25546da860) jy fy al al)&&(N (O sy) tr uq X X))&&(N (O 0x5948a028871a40e10259389f28771940d10159289e28671840c100) 60129775104 tr X X))&&([4032,cv,cp,ck].all (fun r=>(cp::[4032,cv,ck]).contains r)))))=true:=by decide +kernel
lemma c1:(((((((((([4032,cv,ck].all (fun r=>(4032::[cv,ck]).contains r))&&(X.all (fun a=>a==ck||an.contains a)))&&([cv,ck].all (fun r=>(ck::[cv]).contains r)))&&(X.all (fun a=>a==cv||au.contains a)))&&(((([cv].all (fun r=>(cv::[]).contains r))&&(N (O 0x51608420a39082269c) kg dj X X))&&(N (O 0x3594cd41a58e8a071410228859870c89e4121002863db54f71d4118a359710528b41c590) mf kg X X))&&(N (O 0x3123d5353394457416) tz mf X X)))&&((((N (O 0x3dc32244a3443968588c67c081225d1c52170d909355a) kd tz X X)&&(N (O 0x2c65d844c8de14075255b59c51a4d9) fg kd X X))&&(N (O 0x15f75e4602e25e12d110d70c40e29058f15d05905811a1dc4db2c5081100282204503207286489513512594) 52626395185 lx aq au))&&(N (O 0x25228c1c02de21858f4c35e151b70e6427603444627c5) lu fa bq bc)))&&((((d6 lu 11 14 bq)&&(N (O 0x2e31df19e2202a22612c51c1180202284243) vy fe al an))&&(N (O 0x1d62932552141922d76447016c368260074571064d6cf68e60c75166271f6e16a061e763) jv dx al ah))&&(N (O 0x18928860f64d6cc75170e6907a18a0003102495594) 318768320 58240 X X)))&&(((((((N (O 0x48c54f50e4cd5d1590) ey fl az az)&&(N (O 0x2c875a5d48e044e142) os ey az az))&&(N (O 0x61c1a278a3100044962e31df220261) vu ng ao aq))&&(az.all (fun a=>al.contains a)))&&((((az.all (fun a=>ao.contains a))&&(N (O 0x49d61731118b0057a351a59c55b4d9) fq fq bp az))&&(d6 fq 10 14 bp))&&(d6 pe 10 14 bn)))&&((((d6 nd 11 14 ap)&&(d6 fa 11 14 bc))&&(N (O 0x1160d30950540121578848418037c27808c570a6c768964860674b8907cd84f80e78c8d172269f6616e061e763) rk et aj ah))&&(N (O 0x1160d305509401215770a6c764968860674b71064d6cf68e60c7517226df6616a061e763) my et aj ah)))&&((((N (O 0x1560d31150540920178c48418837c280078574a6c770964868660b8108cd78f88e84c7d162271f7616e065e6a3) 45801799722 dz aj ah)&&(N (O ie) en dz aj ah))&&(N (O 0x6a065f6e176361e722) lm en aj aj))&&(N (O 0x5165d55d22041c12c32822401851892c639044f44c8228e18de69c75b758) 9963904 o6 X X))))&&(((((((N (O 0x1160d305509401215770a6c764968860674b71064d6cf68e60c75185f6d9) 15270936590 jo aj ah)&&(N (O 0x1560d30550941120174443c134338240030540a3c734938830644b45044c8e285f8de75c6d9758) gy jj aj ah))&&(N (O 0x1160d305515409201700214070a6c764974868660b71064d6cf60e74c69185f8e08de6d9) 45812809770 jo aj ah))&&(N (O 0x61180cc09e1400520c941b3a144335508a89c3908228c47d614809a44e1602c21d48cb15d6570477d905f) 42949836840 vf aj ao))&&((((N (O 0x160d311515405209704400330a3c740944834638b35030f7a285f7a18e061c6d961b75a) ov dz aj ah)&&(N (O rn) ft ov aj aj))&&(N (O 0x1021442882ca78c7cd88e84f8d08117927d38d48558168977987d981a85b89c8dd8a08e2) nx ov aj aj))&&(N (O 0x1c11d09815b0da0593044053804433c23413e23a345e32142035f44a3cb406389308347496497512515) 86037 mu aj ar)))&&((((N (O 0x6315f01e1200e20a135140e3d015d0590180da09c11b0451cb28824a4d7594556) re gz aj an)&&(N (O 0x10328940f59571b8a1) ri ov aj aj))&&(N (O 0x6dc0c486224a3d0556) 11980845 14110773 aj aj))&&(N (O 0x49300118730d72261f6e16a065e763) 783999022 fs aj aj)))&&((((N (O 0xc814708904a10600b3ce44d45044c0011446d475369565671261761975c8608df8e28de) 671252520 pa aj al)&&(N (O 0x2cc1de21224029814f06109511b8cd81389939741d39082251620a08451c694) mb el X X))&&(N (O og) lw nj aw aj))&&(N (O iv) ol lw aq aw))))&&(((((((d6 ol 11 14 (B 3055))&&((B 3055).all (fun a=>aq.contains a)))&&(d6 ol 11 14 bl))&&(d6 ol 11 14 bL))&&((((bL.all (fun a=>aq.contains a))&&(N (O rq) kf eu ap ai))&&(N (O 0x29d21725118b1c51a341a3943ce3083422604166d060a6446223d54894c33216583524cc0060401de3537c1) vm kf al ap))&&(N (O 0x5942a088871a40e1025958a128971b40f1032e31df59229e88671840c100) 208000 nm aq ai)))&&((((N (O 0x59d41711188b7052a351a39408e80841c1164db35504f7c96431e135805264c1c64c07de05905304d7c7) 838864000 ph aq ap)&&(N (O 0x1dc2dd19825b21a2992842c51802432021c136246331e3e13a041f1ca4d6) 302064768 rf al ar))&&(N (O 0x2d71d62931922142552e32a21df19e2202614453444013003823c32dd1dc29919821a25b44b40a3473063883c9) ms rg al ah))&&(N (O oi) ry lc aq ah)))&&((((N (O 0x71d59711188b4052a371a59440e2881028a061c49601078a3041a265b4d504f7c93431e1) 79040 ph aq ap)&&(bi.all (fun a=>al.contains a)))&&(bi.all (fun a=>aq.contains a)))&&(d6 fq 10 14 bi))))=true:=by decide +kernel
lemma c9:((((((((((d6 ol 11 14 (B 3070))&&((B 3070).all (fun a=>aq.contains a)))&&(d6 ol 11 14 aq))&&(d6 lw 11 14 bw))&&((((N (O 0x3c26c184524054468d81120c51022061f2617a319e4a221a75925b19d2d85dc1874ca5d3497) po tp aw aj)&&(N (O 0x78c84f8901c865a7ce3600424d48d1) 46892318763 kb aw aw))&&(N (O od) mj gy aw aj))&&(N (O 0x8426c13c52405447ce64d6cf6511cc4d07a061f2611e319e4a219a19925b61d21851c1c818b5ca494493497) 11995754507 gy aw aj)))&&((((d6 pn 11 14 bv)&&(d6 lw 11 14 aN))&&(aN.all (fun a=>aw.contains a)))&&(d6 lw 11 14 (B 3579))))&&(((((B 3579).all (fun a=>aw.contains a))&&(N (O mq) ei eg ao ao))&&(N (O 0xc60061e51508f6832093a181b68e8025d61507442ca4628dc7518c504d64165f) iz ei ao ao))&&(N (O 0x68681808c51e38021280951b38f22108369564a7dc0504e23441d650851a08e52074b8dd1515e37c74d9) kl dx bf bl)))&&(((((((N (O 0x4467588cc15e5c02d28c975b14f5e12c345534a65c7d00624c41d614875a5ce2e04428d45cb5d15e35c57c704d4df4c1) ep dx bf bl)&&(N (O 0x4467588cc15e5c02d28c975b14f5e12c345534a65c7d00624c41d614875a5ce2e04428d47cb65d0514e31c53573477cd05f4c1) fy dx bf bl))&&(N (O 0x20668938750880b08a39865b3594da7dd05c51239531379701631e3613df3a03630e238c44d150080043141) 29120 la ai al))&&(N (O 0x20620b6cf64d68c61174e71075869d81e823080085512517) 100688256 50344128 al al))&&((((N (O 0x20620951849b4d955a5dd59c55251581e82138c38f080083) jd la al al)&&(N (O 0x5d48e074845a2ce1425d58e14492db74f14349379f60731918d00130631870a41c) iz jb X X))&&(N (O 0x28818a2c670e64d6cf61074c6911020041406146536d575669271775a75c7588a07a28de) kl fy al al))&&(N (O 0x1d62932551942122d72841c12432021802c564a7076c960868674b71064d6cf68e60c75166271f6e162069e763) fk dx al ah)))&&((((N (O 0x2a22e319e2612201df) 385971648 ea al an)&&(N (O 0x1160930151540520d714114314214040a3873094483463cb44d44f44e44c81f7a18e08de69961b75a758) iz sc be bv))&&(N (O 0x3123d54545ce1422c88e075a5d64501442ca8e275c457353) os fl aF br))&&(N (O 0x30608138720d51369981f3c940a44b) 117469184 jc ao ao)))&&((((N (O 0x61c7a218a310004496) tx ng ao aq)&&(N (O 0x49e56144d5df8d32c71417595a2520) vt tx ao ao))&&(N (O 0x48648c08150720d39369981f38850e54954f58a5905cb5d1) sg jc ao ao))&&(N (O 0x78c84f80d39f5132070816998d139082251620a08469c80e) 620908544 tx ao ao))))&&(((((((N (O 0x31848c48020939b50f8216830952ca45c5d08e274415651a08e5dd1513594cd4c1) 630456320 vf ao ao)&&(ao.all (fun a=>a==4032||az.contains a)))&&([4032,cv,cp,ce].all (fun r=>(4032::[cv,cp,ce]).contains r)))&&(ao.all (fun a=>a==cp||aF.contains a)))&&(((([cv,cp,ce].all (fun r=>(cp::[cv,ce]).contains r))&&(ao.all (fun a=>a==cv||br.contains a)))&&([cv,ce].all (fun r=>(cv::[ce]).contains r)))&&(ao.all (fun a=>a==ce||be.contains a))))&&((((N (O 0x35d39730b4053e34da48858256005c00a0e27db7891d8) dp dp al ao)&&(al.all (fun a=>a==cc||bp.contains a)))&&([cd,cf,ci,ch,cc].all (fun r=>(cc::[cd,cf,ci,ch]).contains r)))&&(al.all (fun a=>a==ci||ax.contains a))))&&(((([cd,cf,ci,ch].all (fun r=>(ci::[cd,cf,ch]).contains r))&&(al.all (fun a=>a==ch||bi.contains a)))&&(al.all (fun a=>a==cf||bf.contains a)))&&(al.all (fun a=>a==cd||az.contains a)))))&&(((((((N (O ro) vn ef al al)&&(d6 vn 11 14 bz))&&(d6 lw 11 14 (B 3582)))&&((B 3582).all (fun a=>aw.contains a)))&&((((d6 pn 11 14 aw)&&(d6 kp 10 14 bo))&&(d6 cy 11 14 bg))&&(d6 ct 10 14 ay)))&&((((N (O sv) 33806217247 nd ai ap)&&(d6 33806217247 11 14 bk))&&(bk.all (fun a=>ai.contains a)))&&(d6 cr 10 14 ax)))&&((((d6 me 10 14 bj)&&(d6 cy 11 14 ai))&&(N (O 0x561d57d43526570c41c12438423c06c524a88840670b8507cd88f80e80c6917a06236dc61a) gb et ak ah))&&(N (O 0x4d66530557d41d23570446c18422403c564a7076c988864640b7d068d84f80e88c81172261f6e17a065e72369c759) 28353495040 et ak ah))))=true:=by decide +kernel
lemma d0:((((((((((N (O 0x1c03426434c47c530860948a78b48c4cd40e70f5908916126537146d56d68576da81d8a08a1) nr ov ak aj)&&(N (O ky) fd dz ak ah))&&(N (O ex) 25087967232 fj ak ak))&&(N (O mq) ei eg aj aj))&&((((N (O 0x6d60d33d42528576443421c07c560a30878b71064d6cf70e60c8916a265f6e172061e72375c) md fg ak aj)&&(N (O 0x6147a018830e49a0026537166d5757) mf md ak ak))&&(N (O 0x1d67d505435265720480338068588940670b8907cd84f80e84c6d17a162361b) ln o6 X X))&&(N (O 0x3631df05e6604e21e13d124d0cc6ce5501cf1dd2d91581da5dc25b0c51810c248418324b20750a557513554) kx gz ak an)))&&((((N (O nc) 7518027776 o0 ak ak)&&(N (O ky) jr ff ak ah))&&(N (O 0x1c03426434c47c520634738868950a80b38c60f4907916926536146d56d685771b89d81e8a1) iu ov ak aj))&&(N (O nc) kv iu ak ak)))&&((((N (O gc) 255591360 fj ak ak)&&(d6 kn 11 14 bs))&&(d6 kn 11 14 (B 3951)))&&((B 3951).all (fun a=>ak.contains a))))&&(((((((d6 kn 11 14 bt)&&(N (O 0x4163533d53943124574043413c3382300445) 33806219200 kn ak ak))&&(d6 33806219200 11 14 ca))&&(ca.all (fun a=>ak.contains a)))&&((((d6 kn 11 14 bf)&&(d6 nj 11 14 (B 3966)))&&((B 3966).all (fun a=>aj.contains a)))&&(N (O 0x3d60d36d42528573446421c07c538a6476c968868680b70e70c89176075e61a) dj fg ak aj)))&&((((N (O 0x1d63530557d43526572443c18423c06c540788840670b30d78e61179f6a3619) nv jj ak ah)&&(N (O ib) cy cy ao ai))&&(d6 cy 11 14 bh))&&(bh.all (fun a=>ao.contains a))))&&((((d6 cy 11 14 be)&&(be.all (fun a=>ao.contains a)))&&(d6 cy 11 14 aF))&&(aF.all (fun a=>ao.contains a)))))&&(((((((N (O 0x6946d56177a318b49d311005653716) 29444126427 lu br bq)&&(d6 29444126427 11 14 br))&&(d6 dp 10 14 az))&&(d6 cy 11 14 bx))&&((((bx.all (fun a=>ao.contains a))&&(d6 cy 11 14 ao))&&(N (O 0x8cb8c580880288a8848498437867807c77c1) 59993190400 ef an al))&&(d6 59993190400 11 14 an)))&&((((N (O 0x8427c18c57808038846da3ce554248) gj gj an aj)&&(N (O 0x8c27c17858408038847a086345a35931d3d839b41c30e3d15d44975522c818b246) 6442475526 rk an aj))&&(N (O 0x18828718900e10d08f0500cc1516027016836446c07456947136d565661275779a89981b7dc8588dd86089f7a1) gn jq bl bs))&&(N (O 0x8547887ce89a8c20d38df00704d1191412567a218a01019c2c43d28de30614c0184403c90cf0db5c344b15d) 31146115101 jn aF bz)))&&((((N (O 0x7868098477c88cb88a01809b0d905a15d11c7927d58138548d789600c04f08d0ce151110) fx iu X X)&&(N (O 0x49d61731118b0057a361a49430e1880027a059c55b4984d9) ra ke X X))&&(N (O 0x69238c08020681e5186d5716757653) fu ra X X))&&([cd,ci,cm,ch].all (fun r=>(cm::[cd,ci,ch]).contains r)))))&&((((((([cd,ci,ch].all (fun r=>(cd::[ci,ch]).contains r))&&([ci,ch].all (fun r=>(ci::[ch]).contains r)))&&(N (O rv) eo ct au ah))&&(N (O s2) eo eo ar au))&&((((N (O 0x3d63534153943124570c424a8626dc) rz cr X X)&&(N (O 0x75a48c54f5ce4cd5115902c88e0142) s6 rz X X))&&(N (O 0x4161134158942927173443437c21c06453ca3474098484066cb3907cd88f80e84c6916a265f7218e06de76369b758) ez fc bq bc))&&(N (O 0x45d39a41c3db318359) jt ez bu bq)))&&((((N (O 0x1d60557d43526572841c128388240070524a8483c66cb8507cd88f80e80c6916e265f7218e069e7636dc758) ez fc bp bc)&&(N (O 0x21d69709138b50582339a21420e0881dc65605034a4c47e225b2550cf0c919819200c0063591d31cd047) ez gg bn bk))&&(N (O 0x39d69751120b08582351a39441c4163db3d5318312359353) ez gg bd bk))&&(N (O lj) sj dx X X)))&&((((N (O 0x15f75e4602e25e12d110d70c40e29058f15d05905811a1dc4db0011c2184483288509493594) 12779568 gz ap an)&&(N (O 0x1542e08c875a44e5c20551e17c965b34f4c301219e1162a2) 8915106 ia ap ai))&&(N (O 0x7a331149d4d95d851a59c55b0055cb4c748650858a549497) ri ll X X))&&(N (O 0x20651868c81e08039255b54f59c59039a50e5dd5d14d94cd) uo um X X))))=true:=by decide +kernel
lemma c7:((((((((((N (O 0x78c59588f10328942171b5d48ce1422c846075a7cd) vb uo X X)&&(N (O 0x561130150d40921573444013033c238044534a4073c938830644b30f30e7e27a17a065c61b61a) 77843 o6 X X))&&(N (O ic) 79059 dx X X))&&(N (O 0x4163533d53144523970021401882c671064d6cf60e74c69172265f6e16a061e76361a758) oo ld X X))&&((((N (O 0x2e31df21e1a02a226175164d68c60e7106cf080512) vl pm X X)&&(ap.all (fun a=>a==cp||bd.contains a)))&&([63,4032,cv,cp,ce].all (fun r=>(cp::[63,4032,cv,ce]).contains r)))&&(ap.all (fun a=>a==63||bn.contains a))))&&(((([63,4032,cv,ce].all (fun r=>(63::[4032,cv,ce]).contains r))&&(ap.all (fun a=>a==cv||bq.contains a)))&&([4032,cv,ce].all (fun r=>(cv::[4032,ce]).contains r)))&&(ap.all (fun a=>a==4032||bp.contains a))))&&(((([4032,ce].all (fun r=>(4032::[ce]).contains r))&&(ap.all (fun a=>a==ce||bu.contains a)))&&(N (O 0x51d39769120b08582339a39459c41655b3d54983124d9353) gg ez bg bq))&&(N (O 0x51d09721168b38582309a39408e0884dc0561d064a3447e255b0d524f0c949801218c00605935304d047) gg ez ax bq)))&&(((((((N (O 0x2dd15121a08e1dc4d605064a3447e225b0cf19800c) gg gg bj bk)&&(N (O su) 335626260 ju ai ap))&&(N (O 0x3962135150948126973441c12031c27c064540a40738934888670b3d038d84c6d186285f8216236dc6d969b) 24966 ff ai ah))&&(N (O 0x3824014453003c33446a071f76361e6e166221a2992dd19825b1dc2142932d71922551d6) kl ns X X))&&((((N (O 0x561130d515409201700214034a4073c944838630b30e44c7e28e08de65c75a758) 13312050 dz X X)&&(N (O 0x2961138952947124172040818032826803851ca7c964634b7d080d84f88e6cc85166269f7a172061e6e3758) 5857302 wt X X))&&(N (O 0x1d44e03487ce65a0423531df2962a240a19219e3062552613c92d72e344b) pa ln X X))&&(N (O ic) tf dz X X)))&&((((N (O 0x968132156923970c48412432026c03c524a88770640b3d08cd74c86265e6dc) ly sp X X)&&(N (O 0x1160d305509401215788a8477c98087868cb8907cd84f80e78c8d185f6d9) lz wt X X))&&(ah.all (fun a=>a==cc||bd.contains a)))&&([cc].all (fun r=>(cc::[]).contains r))))&&((((N (O ow) gr fs ah ah)&&(N (O oe) gr gr ai ah))&&(N (O su) gg jt X X))&&([63,4032,cv,cp,ce,cc].all (fun r=>(cp::[63,4032,cv,ce,cc]).contains r)))))&&((((((([63,4032,cv,ce,cc].all (fun r=>(63::[4032,cv,ce,cc]).contains r))&&(ai.all (fun a=>a==cv||bk.contains a)))&&([4032,cv,ce,cc].all (fun r=>(cv::[4032,ce,cc]).contains r)))&&([4032,ce,cc].all (fun r=>(4032::[ce,cc]).contains r)))&&(((([ce,cc].all (fun r=>(ce::[cc]).contains r))&&(N (O 0x8c21417455c04432c48df6a351e3a122221a2d971d59841b29c20e28d2d14cc28f1d05d35975951962c7289) re rk ap aj))&&(N (O 0x65d4d73511cb0457e365b4d534f1c90437e16584d234c1c60407de) 90134 re ak ap))&&(N (O li) ff re ak ap)))&&((((N (O 0x35d6574d104b1c57e34da35464e1c80427e065c4d635004a1c47e235b6554cf1c90437e14d835264c0461c07de) 91520 vi ak ap)&&(N (O 0x4cc35e7d20461c065858f42189510928371b7cd4df8915a341728b10571d10a50e520088) ep eg ak ao))&&(N (O 0x1d63533550547d265720438138380068540740988670b3cd84c6d185f6236d9) tf dz ak ah))&&(N (O 0x51621309581469239780428180388270040588a2478098486c63cb3903cd38f8ce74c86281f65e69c6d969b) lf el ak an)))&&((((N (O 0x2931154148927172413c28406c53487c664b80c691623) il il ak al)&&(N (O 0x7161134157142928976443436421c07c574a7c74498882c68cb6d06ce44c8516a265f6e172069e72361c75a) oo fv aq ah))&&(N (O ow) gr fs aj aj))&&(N (O oe) gr gr aq aj))))&&(((((((N (O jz) sj sc bL bv)&&(N (O 0x6dc65d65a0c40450428627e37e024a1cb1c83d035134e5564d74d4) 184549387 mu ar ar))&&(N (O 0x6c664960768874b70a65865b5524d50de06101f0a016312204c00f0cd08e151110) sl kx ar al))&&(N (O jz) 224694 we bk be))&&((((N (O ru) 90134 ff au ah)&&(N (O ic) 24966 et au ah))&&(N (O 0x4164533553943d231714114314040a3074493883463cb3cd30f44c8df8e18de75975b758) re ff au ah))&&(N (O lj) sj dx au ah)))&&((((N (O ic) tf dz au ah)&&(au.all (fun a=>a==ci||bk.contains a)))&&([cf,ci,ch,cc].all (fun r=>(ci::[cf,ch,cc]).contains r)))&&(au.all (fun a=>a==ch||bL.contains a))))&&(((([cf,ch,cc].all (fun r=>(ch::[cf,cc]).contains r))&&(au.all (fun a=>a==cf||ca.contains a)))&&([cf,cc].all (fun r=>(cf::[cc]).contains r)))&&(au.all (fun a=>a==cc||bq.contains a)))))=true:=by decide +kernel
lemma c4:((((((((((N (O lj) 216372 kz X X)&&(N (O 0x59c5905d88de2c674c1404524dd7e31cb65104535751a50e55b54f) 851968050 ll X X))&&(N (O 0x406466076886c970a74b34c4d27de) 647651328 wu X X))&&([63,4032,cv,cp,cf,ci,ch,cc].all (fun r=>(cp::[63,4032,cv,cf,ci,ch,cc]).contains r)))&&(((([63,4032,cv,cf,ci,ch,cc].all (fun r=>(63::[4032,cv,cf,ci,ch,cc]).contains r))&&([4032,cv,cf,ci,ch,cc].all (fun r=>(4032::[cv,cf,ci,ch,cc]).contains r)))&&([cv,cf,ci,ch,cc].all (fun r=>(cv::[cf,ci,ch,cc]).contains r)))&&([cf,ci,ch,cc].all (fun r=>(ch::[cf,ci,cc]).contains r))))&&(((([cf,ci,cc].all (fun r=>(cf::[ci,cc]).contains r))&&([ci,cc].all (fun r=>(ci::[cc]).contains r)))&&(X.all (fun a=>a==cc||ap.contains a)))&&(N (O rl) pk cs X X)))&&((((N (O ss) rb rz X X)&&(N (O 0x5004864cc5525985de08150708d0d311915f3820c83d441a46054929b2e14445ca1502d689c8e28dd) ln vf ah ao))&&([cd,cf,ci,cm].all (fun r=>(ci::[cd,cf,cm]).contains r)))&&([cd,cf,cm].all (fun r=>(cd::[cf,cm]).contains r))))&&(((((((N (O rv) mi dm au ah)&&(N (O 0x68c81e5122060803986cf64d751710) mi mi ar au))&&(N (O 0x7166536956d46127578847c18038427808c520971064d6cf68e60c75169b) nr dz ar ah))&&(N (O sv) kc eo ar ar))&&((((N (O 0x19e40f2a159588910371b1df2e3220) ti s6 X X)&&(N (O rr) 46903593664 dm ah ah))&&(N (O rt) ve vb X X))&&(N (O rn) tw ve X X)))&&((((N (O 0x4574163533123943d545d41c35931839a3db44b40a3473063883c9) jl fc X X)&&(N (O rl) im ld X X))&&(N (O 0x5d444e1422c88e075a5d64501442ca8e275c) ft fx X X))&&(N (O 0x1967930153146172448413c26c588740870b80d691663) pu kw ao ah)))&&((((bh.all (fun a=>an.contains a))&&(N (O 0x1c06424c33447c560848930a78b70e58f8916d485781d) lu fa ap an))&&(N (O gc) so dx X X))&&(N (O 0x8148e078889a84e7c28d55e148959b8cf4c37972e318b29d4911c589329f60771958d70179230641858029642211c) pt ma X X))))&&(((((((N (O 0x3d65530d56d42528573440c16421c07c530a24760878b3cd70e8917226df6616a061e6a375a) ua vb X X)&&(N (O 0x3d60d36d42528573446421c07c530a60878b70e891760) 61218463353 pd ao al))&&(N (O 0x3d60d36d42528573446421c07c530a60878b70e89172265f6e16a061e6a375a) jk ld X X))&&(N (O 0x4d65135d55d43443814433c23004051ca2072c92c87d080d8cf84e78c89166269f7616e061e72375c75969b75a) 26850100825 mv bx be))&&((((N (O ic) jk fv au ah)&&(br.all (fun a=>au.contains a)))&&(N (O gc) rj ld X X))&&(N (O 0x4118a359728b10571d) ko pt X X)))&&(((([63,4032,cv,cp,ck,cc].all (fun r=>(cv::[63,4032,cp,ck,cc]).contains r))&&([63,4032,cp,ck,cc].all (fun r=>(cp::[63,4032,ck,cc]).contains r)))&&(ao.all (fun a=>a==63||bx.contains a)))&&([63,4032,ck,cc].all (fun r=>(63::[4032,ck,cc]).contains r))))&&(((([4032,ck,cc].all (fun r=>(4032::[ck,cc]).contains r))&&(ao.all (fun a=>a==ck||bh.contains a)))&&([ck,cc].all (fun r=>(ck::[cc]).contains r)))&&(N (O 0x2201df55626284a3d06dc0c419e2e3) rj im aw aq))))&&(((((((N (O 0x10328940f59571b8a1) ld rj aq aw)&&(N (O 0x45d39a3dc5566d024a0c4862318359) 11184810 jt X X))&&(N (O rq) iq jp X X))&&(N (O 0x5d45d21421402c82c644e44c8e08de75a758) 13110450 dz X X))&&((((N (O 0x2c675844c8de1405d22c875a44e8e01425d4) gx eg X X)&&(N (O rl) pl ez X X))&&(N (O mq) fv jk X X))&&(N (O sy) tg fv X X)))&&(((([cv,cp,ck,cd,cf,cm,ch,cc].all (fun r=>(cp::[cv,ck,cd,cf,cm,ch,cc]).contains r))&&([cv,ck,cd,cf,cm,ch,cc].all (fun r=>(cv::[ck,cd,cf,cm,ch,cc]).contains r)))&&([ck,cd,cf,cm,ch,cc].all (fun r=>(ck::[cd,cf,cm,ch,cc]).contains r)))&&([cd,cf,cm,ch,cc].all (fun r=>(ch::[cd,cf,cm,cc]).contains r))))&&(((([cd,cf,cm,cc].all (fun r=>(cf::[cd,cm,cc]).contains r))&&(X.all (fun a=>a==cm||aw.contains a)))&&([cd,cm,cc].all (fun r=>(cm::[cd,cc]).contains r)))&&([cd,cc].all (fun r=>(cd::[cc]).contains r)))))=true:=by decide +kernel
lemma c5:((((((((((N (O 0x7166536d56947526171402c644c8de) pc cu X X)&&(N (O ic) nv jo au ah))&&(d6 tn 12 14 al))&&(d6 nj 11 14 aj))&&((((N (O 0x5d42e08c845a74e1425d58e12c975b44f1432e345d1df35919e3182a241c) kk jb X X)&&(N (O 0x4d43601c865a7ce0423e146331e422) pv en X X))&&(N (O 0x8d44602c875a5ce1428553e17d73631cb65d4d104579231e896422) vd en X X))&&(N (O 0x4e05c849a58e54206114901b10f59736344b31d41110534779988d59289e40641828c10041c) wv lz X X)))&&((((N (O 0x401c634c4d27d879981a85b89c8dd) jq se X X)&&(N (O gc) vc sp X X))&&(N (O 0x543601c864e4da7c211341f28770d5998811564622ca7505dc8c401231e60c0187551612c98cf45b5c3) mb fu ak ai))&&(N (O 0x8087c784988a7868cb8027c18438847808c581a7d985b89c7988dd) kk fy an al)))&&(((([ck,cf].all (fun r=>(ck::[cf]).contains r))&&([cf].all (fun r=>(cf::[]).contains r)))&&(N (O iv) 903303221 fr X X))&&(N (O 0x48960778830b00a79851b69981a39d09c7924d58137d43570568213e30e234f38d150043081) ga kx ao al)))&&((((((([cp,cd,ci].all (fun r=>(cd::[cp,ci]).contains r))&&([cp,ci].all (fun r=>(ci::[cp]).contains r)))&&([cp].all (fun r=>(cp::[]).contains r)))&&(N (O 0x4945d20021401882c671064d6cf60e74c6917a08de75a758) md dj X X))&&((((N (O 0x1967930156143172448416c23c588770840b8cd74e660) cq cq ao ah)&&(N (O 0x160d305509411215718a2473103cd7a285f61c6d9) ul jj aj ah))&&(N (O 0x1d60557d46523572448426c03c588870640b8ce74c69e) cq cq aw aj))&&(N (O 0x7d44e01c865a34e0428558d7792896) cq cq ak ai)))&&((((N (O ib) cq cq ar ah)&&(N (O 0x8968138557d47928d708120738d699) cq cq an ah))&&(N (O 0x69980d39f51308120778c84f8d1890) 11995709451 se X X))&&([63,cp,ce,ck,cd,cf,ci,cm].all (fun r=>(63::[cp,ce,ck,cd,cf,ci,cm]).contains r))))&&(((([cp,ce,ck,cd,cf,ci,cm].all (fun r=>(cp::[ce,ck,cd,cf,ci,cm]).contains r))&&([ce,ck,cd,cf,ci,cm].all (fun r=>(ck::[ce,cd,cf,ci,cm]).contains r)))&&([ce,cd,cf,ci,cm].all (fun r=>(ce::[cd,cf,ci,cm]).contains r)))&&([cd,cf,ci,cm].all (fun r=>(cf::[cd,ci,cm]).contains r)))))&&((((((([cd,ci,cm].all (fun r=>(cm::[cd,ci]).contains r))&&([cd,ci].all (fun r=>(ci::[cd]).contains r)))&&(N (O 0x2c875a5d48e044e142) 46903590955 cq X X))&&(N (O 0x7166536d569475261714088a7c78498088c678b71064d6cf68e60c751758) tm lc ar ah))&&((((N (O 0x6c260168564074370476065f6e361e6a17226193ce30d3d155449355724818724b) vo gj ar aj)&&(N (O 0x46339f35e3203e242175168d64c60e6d070f6dc0810800c420720624a513512556) 352407552 gz au an))&&(N (O ox) th vk ar au))&&(N (O 0x41c45d3983db31a35908081e206512) jh kd X X)))&&((((N (O 0x6a065f6e176361e722) lm en X X)&&(N (O 0x8968138557d47928d708188a7c78498087868cb89080d84f7ce78c8d1699) ml kw an ah))&&(N (O 0x2df45e7605e216118d60e49000f21951c09b5c52814805025845834ca4c9556) ix ml ap an))&&(N (O ro) kb ix ap ap)))&&((((bu.all (fun a=>ar.contains a))&&(ar.all (fun a=>a==cc||bu.contains a)))&&(N (O 0x35945a74e8e05d41422c875844c8de5d21402c63db45d41c) lx uj X X))&&(bp.all (fun a=>al.contains a)))))&&(((((((N (O 0x6423437c51c04c470e4cd40f89128c5906a065f7216a321e52261a1d929b21d19849c50918b5ca5d4595497) jh kg bR bp)&&(N (O 0x3963533d54143124576846416c370260074520a822) 352408917 fz ax bi))&&(N (O ox) 57797726261 vj bh ax))&&(N (O 0x3963533d54143124576846416c370260074580a7c78498887868cb) gi fz bo bi))&&((((N (O 0x4163533d539431245788a7c78498087868cb) gi fz bc bi)&&([ce,cd,ci,cm,ch,cc].all (fun r=>(ch::[ce,cd,ci,cm,cc]).contains r)))&&([ce,cd,ci,cm,cc].all (fun r=>(cm::[ce,cd,ci,cc]).contains r)))&&([ce,cd,ci,cc].all (fun r=>(ci::[ce,cd,cc]).contains r))))&&(((([ce,cd,cc].all (fun r=>(cd::[ce,cc]).contains r))&&(an.all (fun a=>a==cc||bR.contains a)))&&([ce,cc].all (fun r=>(cc::[ce]).contains r)))&&(N (O 0x70668c75e6c065210908f1610552102e21d64603547d7) ml kb aj aw)))&&((((N (O iv) ix gy aj aj)&&(N (O sw) gx eu ap ai))&&(N (O 0x44c8de5d22c614075844d8df5d32c7141759) 229432 vf ap ao))&&(N (O 0x7166536d561469275700270a6476c968860674b71064d6cf60e68c7517a0) eo ct ao ai))))=true:=by decide +kernel
lemma l8:(((((N (O s2) eo eo ai ao)&&((N (O 0x8623d06dc0c424a556) 688033833 ll X X)&&(N (O 0x53117a361d18b497) nx en X X)))&&((((N (O 0x3123d5353394457416) eo ct X X)&&([63,cv,ce,ck,cd,ci,cm,ch,cc].all (fun r=>(cm::[63,cv,ce,ck,cd,ci,ch,cc]).contains r)))&&([63,cv,ce,ck,cd,ci,ch,cc].all (fun r=>(ch::[63,cv,ce,ck,cd,ci,cc]).contains r)))&&([63,cv,ce,ck,cd,ci,cc].all (fun r=>(ci::[63,cv,ce,ck,cd,cc]).contains r))))&&(((([63,cv,ce,ck,cd,cc].all (fun r=>(cd::[63,cv,ce,ck,cc]).contains r))&&([63,cv,ce,ck,cc].all (fun r=>(cv::[63,ce,ck,cc]).contains r)))&&([63,ce,ck,cc].all (fun r=>(cc::[63,ce,ck]).contains r)))&&(N (O sx) 15032443776 iu X X)))&&((((N (O 0x2066cf64d68c75160e71081e080512) 67612438462 pc X X)&&(N (O 0x8020668c39251881e64d65350e6946cf6d5710716751757) 32715573150 jk X X))&&(N (O 0xc22483ce5546da860) 10918464 wu X X))&&(N (O 0x19e40f2a159588910371b40d89f5932871017192e32a2220) 52626395136 10918464 X X)))=true:=by decide +kernel
lemma j7:(((((((a3 gj 10737418246 4294967304 255 0 0 4 Rb)&&(a3 dz 5243014 525584 gh 0 0 5 Rc))&&(a3 et 1048710 524544 255 0 0 4 Rd))&&(a3 dx 4194435 787536 gh 0 0 5 Ph))&&((((a3 lc 4194305 263248 255 0 0 4 Pi)&&(a3 dx 4194435 787536 gh 32 33 6 Pj))&&(a3 fc 10743709699 18254397464 eb er 0x8e18a3 8 Pk))&&(a3 dz 5243014 525584 gh 2080 2145 6 Pl)))&&((((a3 6030807 5243015 787792 eb 2080 2080 7 Pm)&&(a3 lf 9453734 665856 df 32 32 6 Pn))&&(a3 fl 16793728 100675904 jf 0 0 7 Po))&&(a3 te 17825927 wo eb 32 32 8 Pp)))&&((((a3 kw 10890510339 1108082696 df er 0x8618a2 7 Pq)&&(a3 rg 2151677954 17180393488 511 0 0 4 Pr))&&(a3 jn ur uz eb ii 0x218e38e3 8 Ps))&&(a3 cy fm fw cw cx 0x268a38a48e29a6966 11 Pt)))=true:=by decide +kernel
lemma j8:(((((((a3 ea jm it df jg 0x218e1 8 Pu)&&(a3 ea jm it df 32 32 8 Pv))&&(a3 ea jm it df 32 32 8 Pw))&&(a3 rf 2415919106 17213423632 511 0 0 4 Fb))&&((((a3 fe 2432761856 18287177728 gh 2080 2210 7 Fh)&&(a3 wh wm 67112960 255 0 0 3 Da))&&(a3 sd wm 67113792 gh 32 32 4 Db))&&(a3 ea jm it df dt 0x238e38e3860 8 Jw)))&&((((a3 ea jm it df er 0x8e3861 8 Jx)&&(a3 ji 2148532230 4295491584 255 0 0 3 Px))&&(a3 km 290455552 67372352 gh 32 33 5 Py))&&(a3 fz wc 67372368 eb 32 34 8 Pz)))&&((((a3 cr dq ds cn du 0x861924965861 10 Qa)&&(a3 cy fm fw cw 32 32 11 Qb))&&(a3 sc 134217862 100664072 gh 2080 2210 7 Qc))&&(a3 gp 154140677 67371016 jf 0 0 7 Cp)))=true:=by decide +kernel
lemma j9:(((((((a3 lr 153092099 34340872 gh 0 0 6 Cq)&&(a3 tc 153092227 34341448 eb jg 0x21863 8 Cr))&&(a3 pe 11154751522 52110557208 cg er 0x8628a5 10 Cs))&&(a3 cy fm fw cw 32 32 11 Ct))&&((((a3 kz 5242885 263504 gh 32 32 5 Cu)&&(a3 ke 9007267872 52076478488 df jg 0x238e3 8 Cv))&&(a3 kc 9024045089 53150482456 cg di 0x259619238a2965 10 Cw))&&(a3 cy fm fw cw 32 32 11 Cx)))&&((((a3 ct dw dn cg 32 32 9 Cy)&&(a3 jp 10740563974 4295491592 jf 0 0 5 Cz))&&(a3 gi 285294597 22615691280 eb er 0x861860 6 Dc))&&(a3 el 10752196608 51540271104 df jg 0x228a0 7 Dd)))&&((((a3 ct dw dn cg jw vg 9 De)&&(a3 ct dw dn cg ec wp 9 Df))&&(a3 ct dw dn cg dr wx 9 Dg))&&(a3 cq ew fo cg da mo 9 Dh)))=true:=by decide +kernel
lemma k3:(((((((a3 cq ew fo cg da mo 9 Di)&&(a3 wj 153092096 34340864 511 0 0 3 Dj))&&(a3 ku 10891558912 5470158848 eb jg 0x248e3 8 Dk))&&(a3 cq ew fo cg da 0x821924924924924924 9 Dl))&&((((a3 cq ew fo cg cx 0x21924924924924924 9 Dm)&&(a3 ey 17825920 wo jf 0 0 5 Dn))&&(a3 tv 10747936768 34360401920 gh 32 32 5 Do))&&(a3 py 11140071430 21575499800 eb er 0x861861 7 Dp)))&&((((a3 cr dq ds cn dd je 9 Dq)&&(a3 cr dq ds cn dd je 9 Dr))&&(a3 jj 10744758278 21475360792 df du rm 8 Ds))&&(a3 cr dq ds cn dd je 9 Dt)))&&((((a3 cr dq ds cn dd 0x8e19248e49248e2 9 Du)&&(a3 fj vz wn df dt 0x208618e38e3 8 Jy))&&(a3 fj vz wn df eh 0x8618e38e3 8 Jz))&&(a3 cr dq ds cn ii 0x208a2924 9 Dv)))=true:=by decide +kernel
lemma k4:(((((((a3 jo 10740564102 4295492360 df du rm 8 Dw)&&(a3 cr dq ds cn er 0x8228a2 9 Dx))&&(a3 cr dq ds cn cx ik 9 Dy))&&(a3 cr dq ds cn cx ik 9 Dz))&&((((a3 cr dq ds cn cx ik 9 Ea)&&(a3 cr dq ds cn cx 0x239249249249238a2 9 Eb))&&(a3 cr dq ds cn 32 32 9 Ec))&&(a3 cr dq ds cn 32 32 9 Ed)))&&((((a3 cr dq ds cn ee uv 9 Ee)&&(a3 cr dq ds cn da 0x8639248e38e48a3863 9 Ef))&&(a3 fb oa ni cg dd oc 9 Eg))&&(a3 fb oa ni cg dd oc 9 Eh)))&&((((a3 fb oa ni cg dd 0x8e18a1924924922 9 Ei)&&(a3 cy fm fw cw dv s3 11 Ej))&&(a3 ko 10743709824 18254399040 df 32 32 7 Ek))&&(a3 fv 10743709827 18254399064 cg dt 0x218a49218a2 9 El)))=true:=by decide +kernel
lemma k5:(((((((a3 o6 6291458 524312 511 0 0 3 Em)&&(a3 58240 49280 8960 511 0 0 3 En))&&(a3 13048896 12648448 400448 jf 0 0 3 Eo))&&(a3 pm 285278241 53150355472 df jg 0x22860 6 Ep))&&((((a3 dj gm io cn dr lk 8 Eq)&&(a3 dj gm io cn dr lk 8 Er))&&(a3 dj gm io cn ec wr 8 Es))&&(a3 dj gm io cn dr wy 8 Et)))&&((((a3 dj gm io cn dr ww 8 Eu)&&(a3 fa nz nh cb jw vh 11 Ev))&&(a3 fq ot rx dy dt 0x258e29668e3 10 Ew))&&(a3 wt 9437350 526592 jf 32 32 4 Ex)))&&((((a3 14110773 13713445 397328 js er 0x8228a2 7 Ey)&&(a3 fs oy nn cg eh 0x8628a28a4 9 Ez))&&(a3 nj 10883219494 39292903432 cw cx 0x249a18a28a29249a6 11 Fa))&&(a3 fq ot rx dy cx 0x259638e59659638e1 10 Fc)))=true:=by decide +kernel
lemma k6:(((((((a3 tp 10871685158 39292379144 cn 32 32 9 Fd)&&(a3 pn 10888462375 40366125064 cb eh 0x8a28a28a1 11 Fe))&&(a3 dp iw gu ed ii 0x238a28e2 10 Ff))&&(a3 ef ja iy db 32 32 11 Fg))&&((((a3 il wd vq cg er 0x8a28a2 10 Fi)&&(a3 ef ja iy db 32 32 11 Fj))&&(a3 ef ja iy db 32 32 11 Fk))&&(a3 mv 26230784 vr js 32 32 6 Fl)))&&((((a3 dp iw gu ed di 0x239659658a2963 10 Fm)&&(a3 ef ja iy db 32 32 11 Fn))&&(a3 ef ja iy db 32 32 11 Fo))&&(a3 il wd vq cg eh 0x9228a28a2 9 Fp)))&&((((a3 dp iw gu ed 32 33 9 Fq)&&(a3 dp iw gu ed 32 33 9 Fr))&&(a3 dp iw gu ed 32 33 9 Fs))&&(a3 dp iw gu ed 32 33 9 Ft)))=true:=by decide +kernel
lemma k7:(((((((a3 vs 25165952 571357248 0x7ffffff 2080 2145 6 Fu)&&(a3 dp iw gu ed dt 0x228a4924924 9 Fv))&&(a3 ef ja iy db dd 0x8618a29249248a6 11 Fw))&&(a3 fg 8604712993 52613746712 cn eh 0x8a28a28a2 9 Fx))&&((((a3 dm gl ig cg di 0x208a2924924965 9 Fy)&&(a3 kn 11164188800 22650029888 cw cx 0x218618a49269a69a2 11 Fz))&&(a3 b2 ek fh cj er 0x964965 14 Ga))&&(a3 jq 10737467398 4294975496 jf jg 0x228a2 7 Gb)))&&((((a3 ct dw dn cg 32 33 9 Gc)&&(a3 gn wc 67371024 jf 32 34 7 Gd))&&(a3 ct dw dn cg 32 33 9 Ge))&&(a3 ct dw dn cg 32 32 9 Gf)))&&((((a3 ct dw dn cg 32 33 9 Gg)&&(a3 ct dw dn cg dt 0x229248e3924 9 Gh))&&(a3 cs de dg cb 32 33 10 Gi))&&(a3 cs de dg cb 32 33 10 Gj)))=true:=by decide +kernel
lemma k8:(((((((a3 cs de dg cb 32 33 10 Gk)&&(a3 cs de dg cb 32 33 10 Gl))&&(a3 cs de dg cb 32 33 10 Gm))&&(a3 ld 12648611 932944 cg eh 0x8a48218a2 8 Gn))&&((((a3 cs de dg cb di 0x23862965962924 10 Go)&&(a3 cs de dg cb 32 33 10 Gp))&&(a3 cs de dg cb 32 33 10 Gq))&&(a3 cs de dg cb 32 33 10 Gr)))&&((((a3 cs de dg cb 32 33 10 Gs)&&(a3 cs de dg cb 32 33 10 Gt))&&(a3 sp 13713446 663568 js 2080 2144 6 Gu))&&(a3 ej jx oj cg du 0x8e29208618a2 8 Gv)))&&((((a3 pp 8601468965 39728709640 df jg 0x21861 6 Gw)&&(a3 fs oy nn cg ii 0x218638e1 8 Gx))&&(a3 fs oy nn cg er 0x8638e1 8 Gy))&&(a3 cs de dg cb di 0x22861925965862 10 Gz)))=true:=by decide +kernel
lemma k9:(((((((a3 ej jx oj cg du 0x8628a2924921 9 Ha)&&(a3 cs de dg cb 2080 2080 10 Hb))&&(a3 cs de dg cb 2080 2080 10 Hc))&&(a3 ej jx oj cg 32 32 9 Hd))&&((((a3 ej jx oj cg 32 33 9 He)&&(a3 we 150995079 100664136 eb ii 0x238e38e1 8 Hf))&&(a3 ej jx oj cg 32 32 9 Hg))&&(a3 ej jx oj cg eh 0x8a2924923 9 Hh)))&&((((a3 cs de dg cb 32 32 10 Hi)&&(a3 cs de dg cb 32 32 10 Hj))&&(a3 cs de dg cb 32 32 10 Hk))&&(a3 cs de dg cb du 0x8629649248a2 10 Hl)))&&((((a3 cs de dg cb ec wq 10 Hm)&&(a3 dm gl ig cg 32 32 9 Hn))&&(a3 dm gl ig cg 32 33 9 Ho))&&(a3 dm gl ig cg 32 33 9 Hp)))=true:=by decide +kernel
lemma j4:(((((((a3 wi 137363456 67109632 511 0 0 3 Hq)&&(a3 jn ur uz eb eh 0x8638e3923 8 Hr))&&(a3 dm gl ig cg 32 32 9 Hs))&&(a3 dm gl ig cg dt 0x229249238e4 9 Ht))&&((((a3 b2 ek fh cj du 0x9279248e4924 14 Hu)&&(a3 b2 ek fh cj cx 0x279e49e3924925965 14 Hv))&&(a3 fa nz nh cb di 0x229208628e4862 10 Hw))&&(a3 fa nz nh cb du 0x9208628e4862 10 Hx)))&&((((a3 cu dl dk cl 32 32 11 Hy)&&(a3 cu dl dk cl 32 32 11 Hz))&&(a3 ts 10747904163 35434269256 cn er 0x860862 8 Ia))&&(a3 pd gm 52614282816 db er 0x8a28a2 9 Ib)))&&((((a3 cu dl dk cl eh 0x8a1862962 11 Ic)&&(a3 mv 26230784 vr js 32 32 8 Id))&&(a3 cu dl dk cl 32 34 11 Ie))&&(a3 cu dl dk cl 32 33 11 If)))=true:=by decide +kernel
lemma j5:(((((((a3 cu dl dk cl 32 33 11 Ig)&&(a3 cu dl dk cl du 0x9228e4925922 11 Ih))&&(a3 cu dl dk cl 2080 2146 11 Ii))&&(a3 cu dl dk cl 2080 2146 11 Ij))&&((((a3 cu dl dk cl 2080 2145 11 Ik)&&(a3 cu dl dk cl 32 32 11 Il))&&(a3 cu dl dk cl 32 33 11 Im))&&(a3 cu dl dk cl dv s4 11 In)))&&((((a3 cu dl dk cl uu ut 11 Io)&&(a3 b2 ek fh cj cx 0x249a58a3925964924 14 Ip))&&(a3 tn 10899996800 40366914368 pb 32 32 12 Iq))&&(a3 fr ob np dy da 0x8218628a28e38a28a2 8 Ir)))&&((((a3 fr ob np dy da 0x8618628a28e38a28a2 8 Is)&&(a3 fr ob np dy dr wz 8 It))&&(a3 ct dw dn cg cx 0x238e18638a28a28a2 8 Iu))&&(a3 ct dw dn cg dd 0x8218638a28a28a2 8 Iv)))=true:=by decide +kernel
lemma j6:(((((((a3 ct dw dn cg da 0x8e18618638a28a28a2 8 Iw)&&(a3 ct dw dn cg dd 0x8618638a28a28a2 8 Ix))&&(a3 cq ew fo cg 32 32 9 Iy))&&(a3 cq ew fo cg 32 32 9 Iz))&&((((a3 cq ew fo cg di 0x238e38e38e38e3 9 Ja)&&(a3 cy fm fw cw 2080 2080 10 Jb))&&(a3 vk 285294592 604118336 js 32 33 6 Jc))&&(a3 co dh dc cb da 0x8a28e4821863965964 10 Jd)))&&((((a3 co dh dc cb di 0x24821863965964 10 Je)&&(a3 kg 10749001856 38655372032 cn ii 0x258a28e2 9 Jf))&&(a3 co dh dc cb 32 32 10 Jg))&&(a3 vj 285294629 604118352 cg 32 32 9 Jh)))&&((((a3 co dh dc cb 32 32 10 Ji)&&(a3 co dh dc cb 32 33 10 Jj))&&(a3 co dh dc cb 32 32 10 Jk))&&(a3 co dh dc cb 32 33 10 Jl)))=true:=by decide +kernel
lemma p8:(((((a3 co dh dc cb dt 0x23962924861 10 Jm)&&(a3 co dh dc cb 2080 2145 10 Jn))&&((a3 co dh dc cb eh 0x8a28e58e4 10 Jo)&&((a3 co dh dc cb 32 32 10 Jp)&&(a3 co dh dc cb 32 32 10 Jq))))&&((a3 co dh dc cb 32 32 10 Jr)&&(a3 co dh dc cb 32 33 10 Js)))&&((a3 co dh dc cb 32 32 10 Jt)&&((a3 co dh dc cb ee uw 10 Ju)&&(a3 b2 ek fh cj cz mt 14 Jv))))=true:=by decide +kernel
lemma q1v:a5 gj 10737418246 4294967304 255 0 0 4 [] Rb aj=true:=by decide +kernel
lemma s0:V gj aj 4:=c3 (H (H j7)) a4 q1v
lemma s1:V gz an 4:=U (H (H (H b7))) s0
lemma d2:V ff ah 4:=U (F (H (H b7))) s1
lemma t5:V ju ap 4:=U (I (H (H b7))) d2
lemma D7:V mu ar 4:=U (G (H (H b7))) t5
lemma Re:V ks ar 4:=U (H (F (H b7))) D7
lemma q1w:a5 dz 5243014 525584 gh 0 0 5 [] Rc X=true:=by decide +kernel
lemma y8:a6 dz 5:=j0 (F (H j7)) a4 q1w
lemma o3:a6 en 5:=a8 (U (F (F (H b7))) (a2 y8))
lemma Ah:a6 tb 5:=a8 (U (I (F (H b7))) (a2 o3))
lemma q1x:a5 et 1048710 524544 255 0 0 4 [] Rd ah=true:=by decide +kernel
lemma i3:V et ah 4:=c3 (I (H j7)) a4 q1x
lemma y4:V ev ai 4:=U (G (F (H b7))) i3
lemma o2:V es ai 4:=U (H (I (H b7))) y4
lemma I8:V ga ai 4:=U (F (I (H b7))) o2
lemma r8:V lp ai 4:=U (I (I (H b7))) o2
lemma I9:V gb an 4:=U (G (I (H b7))) d2
lemma qm:a5 dx 4194435 787536 gh 0 0 5 [] Ph X=true:=by decide +kernel
lemma r9:a6 dx 5:=j0 (G (H j7)) a4 qm
lemma t0:a6 ei 5:=a8 (U (H (G (H b7))) (a2 r9))
lemma qn:a5 lc 4194305 263248 255 0 0 4 [] Pi ah=true:=by decide +kernel
lemma q1:V lc ah 4:=c3 (H (F j7)) a4 qn
lemma qo:a5 dx 4194435 787536 gh 32 33 6 [] Pj ah=true:=by decide +kernel
lemma l3:V dx ah 6:=c3 (F (F j7)) (E q1 a4) qo
lemma Qd:V uf aq 6:=U (F (G (H b7))) l3
lemma D1:V kt ah 4:=U (I (G (H b7))) q1
lemma Qe:V ug aq 4:=U (G (G (H b7))) D1
lemma qp:a5 fc 10743709699 18254397464 eb er 0x8e18a3 8 [] Pk bc=true:=by decide +kernel
lemma D2:V fc bc 8:=c3 (I (F j7)) (E (a1 (H (H (F b7))) I9) (E (Z 3039 t0) (E (a1 (F (H (F b7))) Qd) (E (a1 (F (H (F b7))) Qe) a4)))) qp
lemma q18:V 23997186070 bg 8:=U (I (H (F b7))) D2
lemma qq:a5 dz 5243014 525584 gh 2080 2145 6 [] Pl ah=true:=by decide +kernel
lemma g9:V dz ah 6:=c3 (G (F j7)) (E i3 (E d2 a4)) qq
lemma qr:a5 6030807 5243015 787792 eb 2080 2080 7 [] Pm ah=true:=by decide +kernel
lemma q19:V 6030807 ah 7:=c3 (H (I j7)) (E l3 (E g9 a4)) qr
lemma q1a:V 25081937943 ar 7:=U (G (H (F b7))) q19
lemma O0:a6 sf 5:=a8 (U (H (F (F b7))) (a2 t0))
lemma y5:a6 jb 5:=a8 (U (F (F (F b7))) (a2 O0))
lemma O1:a6 fy 5:=a8 (U (I (F (F b7))) (a2 y5))
lemma qs:a5 lf 9453734 665856 df 32 32 6 [] Pn X=true:=by decide +kernel
lemma J0:a6 lf 6:=j0 (F (I j7)) (E O1 a4) qs
lemma q1b:a6 32723435520 6:=a8 (U (G (F (F b7))) (a2 J0))
lemma qt:a5 fl 16793728 100675904 jf 0 0 7 [] Po br=true:=by decide +kernel
lemma O2:V fl br 7:=c3 (I (I j7)) a4 qt
lemma O3:V fl az 7:=U (H (I (F b7))) O2
lemma O4:V fl ax 7:=U (F (I (F b7))) O3
lemma Qf:V ey ax 7:=U (I (I (F b7))) O4
lemma qu:a5 te 17825927 wo eb 32 32 8 [] Pp ax=true:=by decide +kernel
lemma Qg:V te ax 8:=c3 (G (I j7)) (E Qf a4) qu
lemma q1c:V ku bg 8:=U (G (I (F b7))) Qg
lemma J1:V td ah 4:=U (H (G (F b7))) i3
lemma y6:V mm ah 4:=U (F (G (F b7))) i3
lemma O5:a6 iu 5:=a8 (U (I (G (F b7))) (a2 o3))
lemma O6:a6 ny 5:=a8 (U (G (G (F b7))) (a2 O5))
lemma Qh:a6 lr 5:=a8 (U (H (H (I b7))) (a2 o3))
lemma qv:a5 kw 10890510339 1108082696 df er 0x8618a2 7 [] Pq ah=true:=by decide +kernel
lemma y7:V kw ah 7:=c3 (H (G j7)) (E J1 (E y6 (E (Z 4087 O6) (E (Z 4087 Qh) a4)))) qv
lemma Qi:V uk ai 7:=U (F (H (I b7))) y7
lemma Z8:V kx al 4:=U (I (H (I b7))) y4
lemma O7:V nm ai 4:=U (G (H (I b7))) D1
lemma Qj:V wf aw 4:=U (H (F (I b7))) O7
lemma q1d:V jr al 4:=U (F (F (I b7))) y4
lemma qw:a5 rg 2151677954 17180393488 511 0 0 4 [] Pr ah=true:=by decide +kernel
lemma Qk:V rg ah 4:=c3 (F (G j7)) a4 qw
lemma J2:V vf ao 4:=U (I (F (I b7))) Qk
lemma Ql:V wl al 4:=U (G (F (I b7))) J2
lemma D3:V eg aj 6:=U (H (I (I b7))) l3
lemma q1e:V jb al 6:=U (F (I (I b7))) D3
lemma qx:a5 jn ur uz eb ii 0x218e38e3 8 [] Ps bz=true:=by decide +kernel
lemma Qm:V jn bz 8:=c3 (I (G j7)) (E (a1 (I (I (I b7))) Z8) (E (a1 (G (I (I b7))) Qj) (E (a1 (I (I (I b7))) q1d) (E (a1 (I (I (I b7))) Ql) (E (a1 (I (I (I b7))) q1e) a4))))) qx
lemma Qn:V ty bg 8:=U (H (G (I b7))) Qm
lemma O8:V pa al 4:=U (F (G (I b7))) Ql
lemma Z9:V s7 ai 4:=U (I (G (I b7))) O8
set_option maxHeartbeats 0 in
lemma qy:a5 cy fm fw cw cx 0x268a38a48e29a6966 11 [] Pt bg=true:=by decide +kernel
lemma q1f:Y cy bg 11 []:=b3 (G (G j7)) (E (a1 (G (G (I b7))) Re) (E (Z 3823 Ah) (E (a1 (H (H (G b7))) I8) (E (a1 (H (H (G b7))) r8) (E q18 (E (a1 (G (G (I b7))) q1a) (E (Z 3823 q1b) (E q1c (E (a1 (H (H (G b7))) Qi) (E Qn (E (a1 (H (H (G b7))) Z9) a4))))))))))) qy
lemma Qo:V gx aj 6:=U (F (H (G b7))) D3
lemma J3:V fe an 6:=U (I (H (G b7))) Qo
lemma Aa:V rd an 6:=U (G (H (G b7))) J3
lemma Qp:V uh aq 4:=U (H (F (G b7))) O7
lemma qz:a5 ea jm it df jg 0x218e1 8 [] Pu bc=true:=by decide +kernel
lemma q1g:Y ea bc 8 []:=b3 (H (H j8)) (E (a1 (H (H (F b7))) Aa) (E (a1 (F (H (F b7))) Qp) (E (a1 (H (H (F b7))) J3) a4))) qz
lemma q1h:V oz bh 7:=U (F (F (G b7))) O4
lemma q10:a5 ea jm it df 32 32 8 [ch] Pv bh=true:=by decide +kernel
lemma q1i:Y ea bh 8 [ch]:=b3 (F (H j8)) (E q1h a4) q10
lemma q1j:V oz bo 7:=U (I (F (G b7))) O4
lemma q11:a5 ea jm it df 32 32 8 [cd,ch] Pw bo=true:=by decide +kernel
lemma q1k:Y ea bo 8 [cd,ch]:=b3 (I (H j8)) (E q1j a4) q11
lemma O9:V ng aq 4:=U (G (F (G b7))) D1
lemma P0:V o0 ak 4:=U (H (I (G b7))) O9
lemma P1:V o9 an 4:=U (F (I (G b7))) P0
lemma Qq:V uy an 4:=U (I (I (G b7))) P1
lemma aY:a5 rf 2415919106 17213423632 511 0 0 4 [] Fb ar=true:=by decide +kernel
lemma Mw:V rf ar 4:=c3 (G (H j8)) a4 aY
lemma Nc:V ui an 4:=U (G (I (G b7))) Mw
lemma bE:a5 fe 2432761856 18287177728 gh 2080 2210 7 [] Fh bs=true:=by decide +kernel
lemma Nd:V fe bs 7:=c3 (H (F j8)) (E (a1 (H (G (G b7))) Nc) (E (a1 (H (G (G b7))) P1) a4)) bE
lemma Yv:a5 wh wm 67112960 255 0 0 3 [] Da X=true:=by decide +kernel
lemma gU:a6 wh 3:=j0 (F (F j8)) a4 Yv
lemma Yw:a5 sd wm 67113792 gh 32 32 4 [] Db X=true:=by decide +kernel
lemma U0:a6 sd 4:=j0 (I (F j8)) (E gU a4) Yw
lemma B4:a6 kr 4:=a8 (U (F (G (G b7))) (a2 U0))
lemma fV:a5 ea jm it df dt 0x238e38e3860 8 [cd,ci,ch] Jw bs=true:=by decide +kernel
lemma qg:Y ea bs 8 [cd,ci,ch]:=b3 (G (F j8)) (E Nd (E (a1 (H (G (G b7))) Aa) (E (a1 (I (G (G b7))) P0) (E (a1 (H (G (G b7))) P1) (E (a1 (H (G (G b7))) Qq) (E (Z 3935 B4) (E (a1 (H (G (G b7))) Nc) a4))))))) fV
lemma fW:a5 ea jm it df er 0x8e3861 8 [cd,cf,ci,ch] Jx an=true:=by decide +kernel
lemma qh:Y ea an 8 [cd,cf,ci,ch]:=b3 (H (I j8)) (E J3 (E Aa (E Qq (E P1 a4)))) fW
lemma q1l:Y ea an 8 [cd,ci,ch]:=b5 cf (G (G (G b7))) qg (b4 (H (H (H b9))) qh)
lemma q1m:Y ea an 8 [cd,ch]:=b5 ci (F (H (H b9))) q1k (b4 (I (H (H b9))) q1l)
lemma q1n:Y ea an 8 [ch]:=b5 cd (G (H (H b9))) q1i (b4 (H (F (H b9))) q1m)
lemma q1o:Y ea an 8 []:=b5 ch (F (F (H b9))) q1g (b4 (I (F (H b9))) q1n)
lemma Qr:V ea an 8:=g5 q1o
lemma Ab:V s5 al 8:=U (G (F (H b9))) Qr
lemma Ac:V fj al 8:=U (H (I (H b9))) Ab
lemma Qs:V 9054336 al 4:=U (F (I (H b9))) q1
lemma Qt:V 50344128 al 4:=U (I (I (H b9))) Qs
lemma D4:V la al 4:=U (G (I (H b9))) Qt
lemma D5:V jc ao 4:=U (H (G (H b9))) D4
lemma D6:V nt ai 4:=U (F (G (H b9))) D5
lemma t1:V ia ai 4:=U (I (G (H b9))) t5
lemma Ad:V et ai 4:=U (G (G (H b9))) t1
lemma Ae:a6 mx 5:=a8 (U (H (H (F b9))) (a2 r9))
lemma q12:a5 ji 2148532230 4295491584 255 0 0 3 [] Px X=true:=by decide +kernel
lemma q1p:a6 ji 3:=j0 (F (I j8)) a4 q12
lemma q1q:a6 es 3:=a8 (U (F (H (F b9))) (a2 q1p))
lemma q13:a5 km 290455552 67372352 gh 32 33 5 [] Py bi=true:=by decide +kernel
lemma Qu:V km bi 5:=c3 (I (I j8)) (E (Z 3069 q1q) a4) q13
lemma q1r:V kz ax 5:=U (I (H (F b9))) Qu
lemma q14:a5 fz wc 67372368 eb 32 34 8 [] Pz bi=true:=by decide +kernel
lemma P2:V fz bi 8:=c3 (G (I j8)) (E Qu a4) q14
lemma q1s:V fz ax 8:=U (G (H (F b9))) P2
lemma Qv:V gf ax 8:=U (H (F (F b9))) D2
set_option maxHeartbeats 0 in
lemma q15:a5 cr dq ds cn du 0x861924965861 10 [] Qa ax=true:=by decide +kernel
lemma Qw:V cr ax 10:=c3 (H (G j8)) (E (a1 (F (F (F b9))) Ac) (E Qg (E (a1 (I (F (F b9))) D6) (E (a1 (I (F (F b9))) Ad) (E (Z 3837 Ae) (E q1r (E q1s (E Qv a4)))))))) q15
lemma Qx:V kp bo 10:=U (G (F (F b9))) Qw
lemma q16:a5 cy fm fw cw 32 32 11 [ce] Qb bo=true:=by decide +kernel
lemma q1t:Y cy bo 11 [ce]:=b3 (F (G j8)) (E Qx a4) q16
lemma Qy:V vi ap 4:=U (H (I (F b9))) Z9
lemma q1u:V 201327372 ar 4:=U (F (I (F b9))) q1
lemma q17:a5 sc 134217862 100664072 gh 2080 2210 7 [] Qc bv=true:=by decide +kernel
lemma Af:V sc bv 7:=c3 (I (G j8)) (E (a1 (I (I (F b9))) Qj) (E (a1 (G (I (F b9))) q1u) a4)) q17
lemma gD:V kf bn 7:=U (H (G (F b9))) Af
lemma Yk:a5 gp 154140677 67371016 jf 0 0 7 [] Cp aN=true:=by decide +kernel
lemma L2:V gp aN 7:=c3 (G (G j8)) a4 Yk
lemma gE:V iq bn 7:=U (F (G (F b9))) L2
lemma gH:V la ar 4:=U (I (G (F b9))) D4
lemma Ke:V wk ar 6:=U (G (G (F b9))) g9
lemma Yl:a5 lr 153092099 34340872 gh 0 0 6 [] Cq be=true:=by decide +kernel
lemma Kf:V lr be 6:=c3 (H (H j9)) a4 Yl
lemma Ym:a5 tc 153092227 34341448 eb jg 0x21863 8 [] Cr be=true:=by decide +kernel
lemma Kg:V tc be 8:=c3 (F (H j9)) (E (a1 (H (H (I b9))) gH) (E (a1 (H (H (I b9))) Ke) (E Kf a4))) Ym
lemma gI:V 54539059250 bn 8:=U (F (H (I b9))) Kg
lemma Yn:a5 pe 11154751522 52110557208 cg er 0x8628a5 10 [] Cs bn=true:=by decide +kernel
lemma Kh:V pe bn 10:=c3 (I (H j9)) (E (a1 (I (H (I b9))) Qy) (E gD (E gE (E gI a4)))) Yn
lemma Ki:V me bj 10:=U (G (H (I b9))) Kh
lemma Yo:a5 cy fm fw cw 32 32 11 [ce,ck] Ct bj=true:=by decide +kernel
lemma gJ:Y cy bj 11 [ce,ck]:=b3 (G (H j9)) (E Ki a4) Yo
lemma L3:V sq ah 4:=U (H (F (I b9))) d2
lemma gK:V 698613801 bd 7:=U (F (F (I b9))) L2
lemma gM:V 834928689 bd 7:=U (I (F (I b9))) L2
lemma Kj:V ft bd 6:=U (G (F (I b9))) Kf
lemma v2:V ka ah 4:=U (H (I (I b9))) d2
lemma Yp:a5 kz 5242885 263504 gh 32 32 5 [] Cu ah=true:=by decide +kernel
lemma gN:V kz ah 5:=c3 (H (F j9)) (E v2 a4) Yp
lemma gO:V 53448278016 ah 5:=U (F (I (I b9))) gN
lemma Kk:V vp ap 4:=U (I (I (I b9))) t5
lemma gP:V kh ap 4:=U (G (I (I b9))) t5
lemma Yq:a5 ke 9007267872 52076478488 df jg 0x238e3 8 [] Cv bd=true:=by decide +kernel
lemma gQ:V ke bd 8:=c3 (F (F j9)) (E (a1 (H (G (I b9))) Kk) (E (a1 (H (G (I b9))) gP) (E (a1 (H (G (I b9))) t5) a4))) Yq
lemma gR:V 698613760 ah 4:=U (F (G (I b9))) t1
lemma Yr:a5 kc 9024045089 53150482456 cg di 0x259619238a2965 10 [] Cw bd=true:=by decide +kernel
lemma Kl:V kc bd 10:=c3 (I (F j9)) (E (a1 (I (G (I b9))) L3) (E (a1 (H (G (I b9))) t5) (E gK (E gM (E Kj (E (a1 (I (G (I b9))) gO) (E gQ (E (a1 (I (G (I b9))) gR) (E (a1 (H (G (I b9))) Kk) a4))))))))) Yr
lemma Km:V ct ay 10:=U (G (G (I b9))) Kl
lemma Ys:a5 cy fm fw cw 32 32 11 [63,ce,ck] Cx ay=true:=by decide +kernel
lemma gS:Y cy ay 11 [63,ce,ck]:=b3 (G (F j9)) (E Km a4) Ys
lemma Yt:a5 ct dw dn cg 32 32 9 [] Cy bg=true:=by decide +kernel
lemma gT:Y ct bg 9 []:=b3 (H (I j9)) (E Qn a4) Yt
lemma v3:V gv ai 4:=U (H (H (G b9))) t1
lemma r5:V lq ai 4:=U (F (H (G b9))) s1
lemma p9:a6 gk 5:=a8 (U (I (H (G b9))) (a2 o3))
lemma Yu:a5 jp 10740563974 4295491592 jf 0 0 5 [] Cz X=true:=by decide +kernel
lemma B3:a6 jp 5:=j0 (F (I j9)) a4 Yu
lemma T9:a6 ta 5:=a8 (U (G (H (G b9))) (a2 B3))
lemma Kn:a6 tk 4:=a8 (U (H (F (G b9))) (a2 B4))
lemma Ko:a6 ud 4:=a8 (U (F (F (G b9))) (a2 Kn))
lemma Kp:a6 ue 4:=a8 (U (I (F (G b9))) (a2 B4))
lemma Yx:a5 gi 285294597 22615691280 eb er 0x861860 6 [] Dc X=true:=by decide +kernel
lemma U1:a6 gi 6:=j0 (I (I j9)) (E T9 (E B4 (E Ko (E Kp a4)))) Yx
lemma v4:a6 ir 6:=a8 (U (G (F (G b9))) (a2 U1))
lemma U2:V ph ap 4:=U (H (I (G b9))) D1
lemma L4:V nq ai 4:=U (F (I (G b9))) U2
lemma U3:V my ai 4:=U (I (I (G b9))) t1
lemma L5:V ks ai 4:=U (G (I (G b9))) y4
lemma r6:V fy al 6:=U (H (G (G b9))) D3
lemma B5:V eu ai 6:=U (F (G (G b9))) r6
lemma x4:V em an 6:=U (I (G (G b9))) J3
lemma L7:V nl an 4:=U (G (G (G b9))) s1
lemma Kq:V uc an 4:=U (H (H (H a7))) s1
lemma Yy:a5 el 10752196608 51540271104 df jg 0x228a0 7 [] Dd an=true:=by decide +kernel
lemma B6:V el an 7:=c3 (G (I j9)) (E x4 (E L7 (E Kq a4))) Yy
lemma F7:V fu ai 7:=U (F (H (H a7))) B6
lemma Kr:V fx aj 6:=U (I (H (H a7))) g9
lemma Ks:V ka aj 4:=U (G (H (H a7))) D7
lemma Yz:a5 ct dw dn cg jw vg 9 [ce] De bj=true:=by decide +kernel
lemma gV:Y ct bj 9 [ce]:=b3 (H (G j9)) (E (a1 (H (F (H a7))) r8) (E (a1 (H (F (H a7))) o2) (E (a1 (H (F (H a7))) v3) (E (a1 (H (F (H a7))) r5) (E (Z 3838 p9) (E (Z 3838 v4) (E (a1 (H (F (H a7))) t1) (E (a1 (H (F (H a7))) L4) (E (a1 (H (F (H a7))) U3) (E (a1 (H (F (H a7))) I8) (E (a1 (H (F (H a7))) L5) (E (a1 (H (F (H a7))) B5) (E (a1 (H (F (H a7))) F7) (E (a1 (F (F (H a7))) Kr) (E (a1 (F (F (H a7))) Ks) a4))))))))))))))) Yz
lemma Za:a5 ct dw dn cg ec wp 9 [63,ce] Df ay=true:=by decide +kernel
lemma gW:Y ct ay 9 [63,ce]:=b3 (F (G j9)) (E (a1 (I (F (H a7))) r8) (E (a1 (I (F (H a7))) o2) (E (a1 (I (F (H a7))) v3) (E (a1 (I (F (H a7))) r5) (E (Z 3831 p9) (E (Z 3831 v4) (E (a1 (I (F (H a7))) t1) (E (a1 (I (F (H a7))) L4) (E (a1 (I (F (H a7))) U3) (E (a1 (I (F (H a7))) I8) (E (a1 (I (F (H a7))) L5) (E (a1 (I (F (H a7))) B5) (E (a1 (I (F (H a7))) F7) (E (a1 (G (F (H a7))) v2) a4)))))))))))))) Za
set_option maxHeartbeats 0 in
lemma Zb:a5 ct dw dn cg dr wx 9 [63,cp,ce] Dg ai=true:=by decide +kernel
lemma gX:Y ct ai 9 [63,cp,ce]:=b3 (I (G j9)) (E r8 (E o2 (E v3 (E r5 (E (Z 3839 p9) (E (Z 3839 v4) (E t1 (E L4 (E U3 (E I8 (E L5 (E B5 (E F7 a4))))))))))))) Zb
lemma gY:Y ct ai 9 [63,ce]:=b5 cp (H (I (H a7))) gW (b4 (F (I (H a7))) gX)
lemma gZ:Y ct ai 9 [ce]:=b5 63 (I (I (H a7))) gV (b4 (G (I (H a7))) gY)
lemma hB:Y ct ai 9 []:=b5 ce (H (G (H a7))) gT (b4 (F (G (H a7))) gZ)
lemma Kt:V ct ai 9:=g5 hB
lemma B7:V ux ah 4:=U (I (G (H a7))) d2
lemma v5:V gv ah 4:=U (G (G (H a7))) i3
lemma v6:V ev ah 4:=U (H (H (F a7))) d2
lemma B8:V ji ah 4:=U (F (H (F a7))) i3
lemma x5:V ga ah 4:=U (I (H (F a7))) d2
lemma F8:V sh ah 4:=U (G (H (F a7))) D1
lemma x6:V sn ah 4:=U (H (F (F a7))) d2
lemma F9:V si ah 4:=U (F (F (F a7))) q1
lemma U4:V mz aF 7:=U (I (F (F a7))) O2
lemma Zc:a5 cq ew fo cg da mo 9 [] Dh aF=true:=by decide +kernel
lemma hC:Y cq aF 9 []:=b3 (G (G j9)) (E (a1 (G (F (F a7))) B7) (E (a1 (G (F (F a7))) v5) (E (a1 (G (F (F a7))) v6) (E (a1 (G (F (F a7))) B8) (E (a1 (G (F (F a7))) y6) (E (a1 (G (F (F a7))) x5) (E (a1 (G (F (F a7))) F8) (E (a1 (G (F (F a7))) x6) (E (a1 (G (F (F a7))) J1) (E (a1 (G (F (F a7))) F9) (E (a1 (G (F (F a7))) y7) (E U4 a4)))))))))))) Zc
lemma Ku:V mz bt 7:=U (H (I (F a7))) U4
lemma Zd:a5 cq ew fo cg da mo 9 [cd] Di bt=true:=by decide +kernel
lemma hE:Y cq bt 9 [cd]:=b3 (H (H k3)) (E (a1 (F (I (F a7))) B7) (E (a1 (F (I (F a7))) v5) (E (a1 (F (I (F a7))) v6) (E (a1 (F (I (F a7))) B8) (E (a1 (F (I (F a7))) y6) (E (a1 (F (I (F a7))) x5) (E (a1 (F (I (F a7))) F8) (E (a1 (F (I (F a7))) x6) (E (a1 (F (I (F a7))) J1) (E (a1 (F (I (F a7))) F9) (E (a1 (F (I (F a7))) y7) (E Ku a4)))))))))))) Zd
lemma Ze:a5 wj 153092096 34340864 511 0 0 3 [] Dj aN=true:=by decide +kernel
lemma hH:V wj aN 3:=c3 (F (H k3)) a4 Ze
lemma hI:V 11814043648 aN 3:=U (I (I (F a7))) hH
lemma Zf:a5 ku 10891558912 5470158848 eb jg 0x248e3 8 [] Dk aN=true:=by decide +kernel
lemma Kv:V ku aN 8:=c3 (I (H k3)) (E (a1 (G (I (F a7))) v6) (E (a1 (G (I (F a7))) x5) (E hI a4))) Zf
lemma Zg:a5 cq ew fo cg da 0x821924924924924924 9 [cd,cf] Dl aN=true:=by decide +kernel
lemma hJ:Y cq aN 9 [cd,cf]:=b3 (G (H k3)) (E (a1 (G (I (F a7))) B7) (E (a1 (G (I (F a7))) v5) (E (a1 (G (I (F a7))) v6) (E (a1 (G (I (F a7))) B8) (E (a1 (G (I (F a7))) y6) (E (a1 (G (I (F a7))) x5) (E (a1 (G (I (F a7))) F8) (E (a1 (G (I (F a7))) x6) (E (a1 (G (I (F a7))) J1) (E (a1 (G (I (F a7))) F9) (E (a1 (G (I (F a7))) y7) (E Kv a4)))))))))))) Zg
set_option maxHeartbeats 0 in
lemma Zh:a5 cq ew fo cg cx 0x21924924924924924 9 [cd,cf,cm] Dm ah=true:=by decide +kernel
lemma hO:Y cq ah 9 [cd,cf,cm]:=b3 (H (F k3)) (E B7 (E v5 (E v6 (E B8 (E y6 (E x5 (E F8 (E x6 (E J1 (E F9 (E y7 a4))))))))))) Zh
lemma hQ:Y cq ah 9 [cd,cf]:=b5 cm (H (G (F a7))) hJ (b4 (F (G (F a7))) hO)
lemma hU:Y cq ah 9 [cd]:=b5 cf (I (G (F a7))) hE (b4 (G (G (F a7))) hQ)
lemma hV:Y cq ah 9 []:=b5 cd (H (H (I a7))) hC (b4 (F (H (I a7))) hU)
lemma G0:V cq ah 9:=g5 hV
lemma U5:V cq ai 9:=U (I (H (I a7))) G0
lemma x7:a6 fz 6:=a8 (U (G (H (I a7))) (a2 v4))
lemma Zi:a5 ey 17825920 wo jf 0 0 5 [] Dn ah=true:=by decide +kernel
lemma G1:V ey ah 5:=c3 (F (F k3)) a4 Zi
lemma G2:V ey ai 5:=U (H (F (I a7))) G1
lemma hW:V 36516274176 ah 4:=U (F (F (I a7))) q1
lemma Zj:a5 tv 10747936768 34360401920 gh 32 32 5 [] Do ah=true:=by decide +kernel
lemma hX:V tv ah 5:=c3 (I (F k3)) (E hW a4) Zj
lemma L8:V 1835463 ai 5:=U (I (F (I a7))) hX
lemma U6:a6 rh 5:=a8 (U (G (F (I a7))) (a2 o3))
lemma hY:a6 28353495066 5:=a8 (U (H (I (I a7))) (a2 U6))
lemma M0:a6 eg 5:=a8 (U (F (I (I a7))) (a2 t0))
lemma x8:a6 eu 5:=a8 (U (I (I (I a7))) (a2 M0))
lemma Kw:a6 fe 5:=a8 (U (G (I (I a7))) (a2 O0))
lemma Kx:a6 tj 5:=a8 (U (H (G (I a7))) (a2 Kw))
lemma M1:a6 ns 5:=a8 (U (F (G (I a7))) (a2 Kx))
lemma Zk:a5 py 11140071430 21575499800 eb er 0x861861 7 [] Dp X=true:=by decide +kernel
lemma Ky:a6 py 7:=j0 (G (F k3)) (E hY (E U6 (E x8 (E M1 a4)))) Zk
lemma G3:a6 fc 7:=a8 (U (I (G (I a7))) (a2 Ky))
lemma p3:a6 ez 7:=a8 (U (G (G (I a7))) (a2 G3))
lemma B9:a6 jt 7:=a8 (U (H (H (G a7))) (a2 p3))
lemma r7:a6 gf 7:=a8 (U (F (H (G a7))) (a2 B9))
lemma Zl:a5 cr dq ds cn dd je 9 [] Dq ax=true:=by decide +kernel
lemma hZ:Y cr ax 9 []:=b3 (H (I k3)) (E (Z 3837 x7) (E (a1 (I (F (F b9))) G2) (E (a1 (I (F (F b9))) r8) (E (a1 (I (F (F b9))) o2) (E (a1 (I (F (F b9))) D6) (E (a1 (I (F (F b9))) L8) (E (a1 (I (F (F b9))) r5) (E (a1 (I (F (F b9))) v3) (E (Z 3837 r7) (E Qv a4)))))))))) Zl
lemma G4:V gg bk 8:=U (I (H (G a7))) Kg
lemma U7:V gf ay 8:=U (G (H (G a7))) G4
lemma Zm:a5 cr dq ds cn dd je 9 [4032] Dr ay=true:=by decide +kernel
lemma iA:Y cr ay 9 [4032]:=b3 (F (I k3)) (E (Z 3831 x7) (E (a1 (I (F (H a7))) G2) (E (a1 (I (F (H a7))) r8) (E (a1 (I (F (H a7))) o2) (E (a1 (I (F (H a7))) D6) (E (a1 (I (F (H a7))) L8) (E (a1 (I (F (H a7))) r5) (E (a1 (I (F (H a7))) v3) (E (Z 3831 r7) (E U7 a4)))))))))) Zm
lemma iB:V gb ah 4:=U (H (F (G a7))) d2
lemma iC:V 23628087318 ah 6:=U (F (F (G a7))) g9
lemma Kz:V ub ah 6:=U (I (F (G a7))) g9
lemma Zn:a5 jj 10744758278 21475360792 df du rm 8 [] Ds ah=true:=by decide +kernel
lemma C0:V jj ah 8:=c3 (I (I k3)) (E v6 (E B8 (E y6 (E B7 (E d2 (E iB (E iC (E Kz a4)))))))) Zn
lemma La:V mw aj 8:=U (G (F (G a7))) C0
lemma Zo:a5 cr dq ds cn dd je 9 [4032,cp] Dt bj=true:=by decide +kernel
lemma iD:Y cr bj 9 [4032,cp]:=b3 (G (I k3)) (E (Z 3838 x7) (E (a1 (H (F (H a7))) G2) (E (a1 (H (F (H a7))) r8) (E (a1 (H (F (H a7))) o2) (E (a1 (H (F (H a7))) D6) (E (a1 (H (F (H a7))) L8) (E (a1 (H (F (H a7))) r5) (E (a1 (H (F (H a7))) v3) (E (Z 3838 r7) (E (a1 (F (F (H a7))) La) a4)))))))))) Zo
lemma U8:a6 rc 5:=a8 (U (H (I (G a7))) (a2 M1))
lemma G5:a6 fk 5:=a8 (U (F (I (G a7))) (a2 U8))
set_option maxHeartbeats 0 in
lemma Zp:a5 cr dq ds cn dd 0x8e19248e49248e2 9 [63,4032,cp] Du ai=true:=by decide +kernel
lemma iE:Y cr ai 9 [63,4032,cp]:=b3 (H (G k3)) (E (Z 3839 x7) (E G2 (E r8 (E o2 (E D6 (E L8 (E r5 (E v3 (E (Z 3839 r7) (E (Z 3839 G5) a4)))))))))) Zp
lemma iF:Y cr ai 9 [4032,cp]:=b5 63 (I (I (H a7))) iD (b4 (I (I (G a7))) iE)
lemma iG:Y cr ai 9 [4032]:=b5 cp (H (I (H a7))) iA (b4 (G (I (G a7))) iF)
lemma iH:Y cr ai 9 []:=b5 4032 (H (G (G a7))) hZ (b4 (F (G (G a7))) iG)
lemma iI:V cr ai 9:=g5 iH
lemma iJ:V cr ao 9:=U (I (G (G a7))) iI
lemma iK:Y cr ao 9 []:=l9 [] iJ
lemma iL:V sl ak 4:=U (G (G (G a7))) t5
lemma iM:V et ak 4:=U (H (H (H b6))) d2
lemma iN:V 318768339 ak 6:=U (F (H (H b6))) g9
lemma Lb:V dz ak 6:=U (I (H (H b6))) g9
lemma Lc:V jc ak 4:=U (G (H (H b6))) D5
lemma U9:V s9 ak 4:=U (H (F (H b6))) Qs
lemma Ld:V nt ak 4:=U (F (F (H b6))) D4
lemma V0:V ry ak 4:=U (I (F (H b6))) O9
lemma Le:V jv ak 6:=U (G (F (H b6))) l3
lemma Lf:V fk ak 6:=U (H (I (H b6))) l3
lemma N1:V dx bl 7:=U (F (I (H b6))) Nd
lemma Nf:V fk bf 7:=U (I (I (H b6))) N1
lemma fX:a5 fj vz wn df dt 0x208618e38e3 8 [] Jy bf=true:=by decide +kernel
lemma qi:Y fj bf 8 []:=b3 (F (G k3)) (E (a1 (G (I (H b6))) Lc) (E (a1 (G (I (H b6))) U9) (E (a1 (G (I (H b6))) Ld) (E (a1 (G (I (H b6))) V0) (E (a1 (G (I (H b6))) Le) (E (a1 (G (I (H b6))) Lf) (E Nf a4))))))) fX
lemma fY:a5 fj vz wn df eh 0x8618e38e3 8 [4032] Jz ak=true:=by decide +kernel
lemma qj:Y fj ak 8 [4032]:=b3 (I (G k3)) (E Lc (E U9 (E Ld (E V0 (E Le (E Lf a4)))))) fY
lemma qk:Y fj ak 8 []:=b5 4032 (H (G (H b6))) qi (b4 (F (G (G a7))) qj)
lemma C1:V fj ak 8:=g5 qk
lemma Zq:a5 cr dq ds cn ii 0x208a2924 9 [] Dv ak=true:=by decide +kernel
lemma iO:V cr ak 9:=c3 (G (G k3)) (E iL (E iM (E iN (E Lb (E C1 a4))))) Zq
lemma iP:Y cr ak 9 [cd]:=l9 [cd] iO
lemma iQ:V mx aq 6:=U (F (G (H b6))) l3
lemma iR:V dx aq 6:=U (I (G (H b6))) l3
lemma iS:V jr ah 4:=U (G (G (H b6))) i3
lemma V1:V kv ah 6:=U (H (H (F b6))) g9
lemma iT:V 3670926 ah 6:=U (F (H (F b6))) g9
lemma Zr:a5 jo 10740564102 4295492360 df du rm 8 [] Dw ah=true:=by decide +kernel
lemma C2:V jo ah 8:=c3 (H (H k4)) (E i3 (E v6 (E B8 (E iS (E y6 (E B7 (E V1 (E iT a4)))))))) Zr
lemma Lg:V mj aj 8:=U (I (H (F b6))) C2
lemma Lh:V gy aw 8:=U (G (H (F b6))) Lg
lemma M2:V kb aw 8:=U (H (F (F b6))) Lh
lemma Li:V ix aq 8:=U (F (F (F b6))) M2
lemma Lj:V mw aq 8:=U (I (F (F b6))) Li
lemma Zs:a5 cr dq ds cn er 0x8228a2 9 [] Dx aq=true:=by decide +kernel
lemma iU:V cr aq 9:=c3 (F (H k4)) (E (Z 3071 x7) (E iQ (E iR (E Lj a4)))) Zs
lemma iV:Y cr aq 9 [cd,cf]:=l9 [cd,cf] iU
lemma x9:V jd ah 4:=U (G (F (F b6))) D5
lemma G6:V ou ah 4:=U (H (I (F b6))) y4
lemma G7:V es ah 4:=U (F (I (F b6))) d2
lemma Zt:a5 cr dq ds cn cx ik 9 [] Dy ay=true:=by decide +kernel
lemma iW:Y cr ay 9 []:=b3 (I (H k4)) (E (a1 (G (F (H a7))) g9) (E (a1 (G (F (H a7))) l3) (E (a1 (G (F (H a7))) G1) (E (a1 (G (F (H a7))) d2) (E (a1 (G (F (H a7))) i3) (E (a1 (G (F (H a7))) x9) (E (a1 (G (F (H a7))) G6) (E (a1 (G (F (H a7))) v2) (E (a1 (G (F (H a7))) v5) (E (a1 (G (F (H a7))) G7) (E U7 a4))))))))))) Zt
lemma Zu:a5 cr dq ds cn cx ik 9 [ci] Dz bt=true:=by decide +kernel
lemma iX:Y cr bt 9 [ci]:=b3 (G (H k4)) (E (a1 (F (I (F a7))) g9) (E (a1 (F (I (F a7))) l3) (E (a1 (F (I (F a7))) G1) (E (a1 (F (I (F a7))) d2) (E (a1 (F (I (F a7))) i3) (E (a1 (F (I (F a7))) x9) (E (a1 (F (I (F a7))) G6) (E (a1 (F (I (F a7))) v2) (E (a1 (F (I (F a7))) v5) (E (a1 (F (I (F a7))) G7) (E (a1 (I (I (F b6))) C1) a4))))))))))) Zu
lemma Zv:a5 cr dq ds cn cx ik 9 [cf,ci] Ea bl=true:=by decide +kernel
lemma iY:Y cr bl 9 [cf,ci]:=b3 (H (F k4)) (E (a1 (G (I (F b6))) g9) (E (a1 (G (I (F b6))) l3) (E (a1 (G (I (F b6))) G1) (E (a1 (G (I (F b6))) d2) (E (a1 (G (I (F b6))) i3) (E (a1 (G (I (F b6))) x9) (E (a1 (G (I (F b6))) G6) (E (a1 (G (I (F b6))) v2) (E (a1 (G (I (F b6))) v5) (E (a1 (G (I (F b6))) G7) (E (a1 (H (G (F b6))) Lj) a4))))))))))) Zv
lemma iZ:a6 jv 5:=a8 (U (F (G (F b6))) (a2 O0))
lemma Zw:a5 cr dq ds cn cx 0x239249249249238a2 9 [cf,ci,ch] Eb ah=true:=by decide +kernel
lemma jA:Y cr ah 9 [cf,ci,ch]:=b3 (F (F k4)) (E g9 (E l3 (E G1 (E d2 (E i3 (E x9 (E G6 (E v2 (E v5 (E G7 (E (Z 4087 iZ) a4))))))))))) Zw
lemma jB:Y cr ah 9 [cf,ci]:=b5 ch (I (G (F b6))) iY (b4 (G (G (F b6))) jA)
lemma jC:Y cr ah 9 [ci]:=b5 cf (I (G (F a7))) iX (b4 (H (H (I b6))) jB)
lemma jD:Y cr ah 9 []:=b5 ci (F (H (I b6))) iW (b4 (I (H (I b6))) jC)
lemma Lk:V cr ah 9:=g5 jD
lemma jE:V cr ar 9:=U (G (H (I b6))) Lk
lemma jF:Y cr ar 9 [cd,cf,ch]:=l9 [cd,cf,ch] jE
lemma Zx:a5 cr dq ds cn 32 32 9 [] Ec al=true:=by decide +kernel
lemma jG:V cr al 9:=c3 (I (F k4)) (E Ac a4) Zx
lemma jH:Y cr al 9 [ce,cd,cf,ch]:=l9 [ce,cd,cf,ch] jG
lemma Zy:a5 cr dq ds cn 32 32 9 [] Ed aj=true:=by decide +kernel
lemma jI:V cr aj 9:=c3 (G (F k4)) (E La a4) Zy
lemma jJ:Y cr aj 9 [4032,ce,cd,cf,ch]:=l9 [4032,ce,cd,cf,ch] jI
lemma jK:Y cr ah 9 [63,4032,ce,cd,cf,ch]:=l9 [63,4032,ce,cd,cf,ch] Lk
lemma M3:a6 se 5:=a8 (U (H (F (I b6))) (a2 T9))
lemma C3:a6 gp 5:=a8 (U (F (F (I b6))) (a2 M3))
lemma C4:a6 gn 5:=a8 (U (I (F (I b6))) (a2 C3))
lemma jL:a6 54093 4:=a8 (U (G (F (I b6))) (a2 U0))
lemma M4:a6 kz 4:=a8 (U (H (I (I b6))) (a2 jL))
lemma y0:a6 ll 5:=a8 (U (F (I (I b6))) (a2 p9))
lemma G8:a6 oq 5:=a8 (U (I (I (I b6))) (a2 y0))
lemma V2:a6 s8 5:=a8 (U (G (I (I b6))) (a2 G8))
lemma Ll:a6 wg 4:=a8 (U (H (G (I b6))) (a2 U0))
lemma C5:a6 kq 4:=a8 (U (F (G (I b6))) (a2 Ll))
lemma V3:a6 km 4:=a8 (U (I (G (I b6))) (a2 C5))
lemma Lm:a6 vv 4:=a8 (U (G (G (I b6))) (a2 M4))
lemma Ln:a6 vx 5:=a8 (U (H (H (G b6))) (a2 y0))
lemma Lo:a6 vw 7:=a8 (U (F (H (G b6))) (a2 p3))
set_option maxHeartbeats 0 in
lemma Zz:a5 cr dq ds cn ee uv 9 [63,4032,cp,ce,cd,cf,ch] Ee ai=true:=by decide +kernel
lemma jM:Y cr ai 9 [63,4032,cp,ce,cd,cf,ch]:=b3 (H (I k4)) (E (Z 3839 r9) (E (Z 3839 r7) (E (Z 3839 C4) (E (Z 3839 x7) (E (Z 3839 M4) (E (Z 3839 V2) (E (Z 3839 G5) (E (Z 3839 Ae) (E (Z 3839 V3) (E (Z 3839 Lm) (E (Z 3839 Ln) (E (Z 3839 Lo) (E Ad (E o2 (E v3 (E r5 (E G2 a4))))))))))))))))) Zz
abbrev Xr:=f9 cr dq Ef X
abbrev Xx:=n9 cr dq ds cn da
abbrev T2:=j1 cn da 0x8639248e38e48a3863 9 [63,4032,cp,ce,cd,cf,ci,ch] cr Xr
abbrev S7:=T2.flatMap (fun s=>j2 cr cn da 8 (true,s))
abbrev S3:=u6 cr dq ds cn da 8
set_option maxHeartbeats 0 in
lemma Wc:(S7.take 41).all (S3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wd:(S7.drop 41).all (S3)=true:=by decide +kernel
lemma Xk:S7.all (S3)=true:=w1 Wc Wd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aA:T2.all (Xx 9)=true:=w3 cr dq ds cn da 6 T2 (by decide +kernel) Xk
lemma jN:Y cr X 9 [63,4032,cp,ce,cd,cf,ci,ch]:=b3 (F (I k4)) (E (a2 r9) (E (a2 r7) (E (a2 C4) (E (a2 x7) (E (a2 M4) (E (a2 V2) (E (a2 G5) (E (a2 Ae) (E (a2 V3) (E (a2 Lm) (E (a2 Ln) (E (a2 Lo) a4)))))))))))) aA
lemma jO:Y cr X 9 [63,4032,cp,ce,cd,cf,ch]:=b5 ci (I (H (G b6))) jM (b4 (G (H (G b6))) jN)
lemma jP:Y cr X 9 [63,4032,ce,cd,cf,ch]:=b5 cp (H (F (G b6))) jK (b4 (F (F (G b6))) jO)
lemma jQ:Y cr X 9 [4032,ce,cd,cf,ch]:=b5 63 (I (F (G b6))) jJ (b4 (G (F (G b6))) jP)
lemma jR:Y cr X 9 [ce,cd,cf,ch]:=b5 4032 (H (I (G b6))) jH (b4 (F (I (G b6))) jQ)
lemma jS:Y cr X 9 [cd,cf,ch]:=b5 ce (I (I (G b6))) jF (b4 (G (I (G b6))) jR)
lemma jT:Y cr X 9 [cd,cf]:=b5 ch (H (G (G b6))) iV (b4 (F (G (G b6))) jS)
lemma jU:Y cr X 9 [cd]:=b5 cf (I (G (G b6))) iP (b4 (G (G (F a7))) jT)
lemma jV:Y cr X 9 []:=b5 cd (G (G (G b6))) iK (b4 (F (H (I a7))) jU)
lemma V4:a6 cr 9:=a8 (g5 jV)
lemma Lp:a6 kp 9:=a8 (U (H (H (H c2))) (a2 V4))
lemma jW:V gj ai 4:=U (F (H (H c2))) o2
lemma jX:V sg ai 4:=U (I (H (H c2))) O7
lemma V5:V pw an 4:=U (G (H (H c2))) d2
lemma V6:V kh an 4:=U (H (F (H c2))) i3
lemma V7:V px an 4:=U (F (F (H c2))) i3
lemma jY:a6 903303168 6:=a8 (U (I (F (H c2))) (a2 J0))
lemma jZ:a6 766955520 6:=a8 (U (G (F (H c2))) (a2 jY))
lemma Lq:a6 tq 6:=a8 (U (H (I (H c2))) (a2 jZ))
lemma y1:a6 el 6:=a8 (U (F (I (H c2))) (a2 Lq))
lemma Lr:a6 ke 6:=a8 (U (I (I (H c2))) (a2 y1))
lemma M5:a6 nf 6:=a8 (U (G (I (H c2))) (a2 Lr))
lemma V8:a6 pg 7:=a8 (U (H (G (H c2))) (a2 Ky))
lemma Ls:V tu aw 8:=U (F (G (H c2))) C0
lemma aB:a5 fb oa ni cg dd oc 9 [] Eg bw=true:=by decide +kernel
lemma kA:Y fb bw 9 []:=b3 (I (I k4)) (E (a1 (I (G (H c2))) x4) (E (a1 (I (G (H c2))) V5) (E (a1 (I (G (H c2))) L7) (E (a1 (I (G (H c2))) V6) (E (a1 (I (G (H c2))) V7) (E (a1 (I (G (H c2))) I9) (E (a1 (I (G (H c2))) B6) (E (Z 3551 M5) (E (Z 3551 V8) (E (a1 (G (G (H c2))) Ls) a4)))))))))) aB
lemma V9:V pf ak 8:=U (H (H (F c2))) C2
lemma aC:a5 fb oa ni cg dd oc 9 [cm] Eh bs=true:=by decide +kernel
lemma kB:Y fb bs 9 [cm]:=b3 (G (I k4)) (E (a1 (H (G (G b7))) x4) (E (a1 (H (G (G b7))) V5) (E (a1 (H (G (G b7))) L7) (E (a1 (H (G (G b7))) V6) (E (a1 (H (G (G b7))) V7) (E (a1 (H (G (G b7))) I9) (E (a1 (H (G (G b7))) B6) (E (Z 3935 M5) (E (Z 3935 V8) (E (a1 (I (G (G b7))) V9) a4)))))))))) aC
set_option maxHeartbeats 0 in
lemma aD:a5 fb oa ni cg dd 0x8e18a1924924922 9 [cf,cm] Ei an=true:=by decide +kernel
lemma kC:Y fb an 9 [cf,cm]:=b3 (H (G k4)) (E x4 (E V5 (E L7 (E V6 (E V7 (E I9 (E B6 (E (Z 4063 M5) (E (Z 4063 V8) (E (Z 4063 Kx) a4)))))))))) aD
lemma kD:Y fb an 9 [cm]:=b5 cf (G (G (G b7))) kB (b4 (F (H (F c2))) kC)
lemma kE:Y fb an 9 []:=b5 cm (I (H (F c2))) kA (b4 (G (H (F c2))) kD)
lemma M6:V fb an 9:=g5 kE
lemma kF:V me ai 9:=U (H (F (F c2))) M6
abbrev Xs:=f9 cy fm Ej ai
abbrev Xy:=n9 cy fm fw cw dv
abbrev T3:=j1 cw dv s3 11 [63,cp,ce,ck] cy Xs
abbrev x2:=T3.flatMap (fun s=>j2 cy cw dv 10 (true,s))
abbrev x1:=u6 cy fm fw cw dv 10
set_option maxHeartbeats 0 in
lemma We:(x2.take 9).all (x1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wf:((x2.drop 9).take 1).all (x1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wg:((x2.drop 10).take 2).all (x1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wh:((x2.drop 12).take 7).all (x1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wi:((x2.drop 19).take 7).all (x1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wj:(x2.drop 26).all (x1)=true:=by decide +kernel
lemma Xl:x2.all (x1)=true:=w1 We (h5 Wf (h5 Wg (h5 Wh (h5 Wi Wj))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aE:T3.all (Xy 11)=true:=w3 cy fm fw cw dv 8 T3 (by decide +kernel) Xl
lemma kG:Y cy ai 11 [63,cp,ce,ck]:=b3 (F (G k4)) (E Kt (E U5 (E Qi (E L5 (E I8 (E r8 (E o2 (E r5 (E L4 (E t1 (E (Z 3839 Ah) (E (Z 3839 Lp) (E Z9 (E y4 (E jW (E jX (E kF (E (Z 3839 U8) (E (Z 3839 M1) a4))))))))))))))))))) aE
lemma kH:Y cy ai 11 [63,ce,ck]:=b5 cp (H (I (H a7))) gS (b4 (F (F (F c2))) kG)
lemma kI:Y cy ai 11 [ce,ck]:=b5 63 (I (I (H a7))) gJ (b4 (I (F (F c2))) kH)
lemma kJ:Y cy ai 11 [ce]:=b5 ck (G (F (F c2))) q1t (b4 (H (I (F c2))) kI)
lemma kK:Y cy ai 11 []:=b5 ce (H (G (H a7))) q1f (b4 (F (G (H a7))) kJ)
lemma M7:V cy ai 11:=g5 kK
lemma M8:V nd ap 11:=U (F (I (F c2))) M7
lemma kL:Y b2 bR 14 bR:=d9 d8 e0 (I (I (F c2))) (a1 (G (I (F c2))) M8)
lemma kM:Y b2 bu 14 bu:=d9 d8 e0 (H (G (F c2))) (a1 (F (G (F c2))) M8)
lemma kN:Y b2 bd 14 bd:=d9 d8 e0 (I (G (F c2))) Kl
lemma kO:V 2359881 ah 4:=U (G (G (F c2))) q1
lemma kP:V so ah 6:=U (H (H (I c2))) l3
lemma Lt:V fd ah 6:=U (F (H (I c2))) g9
lemma aG:a5 ko 10743709824 18254399040 df 32 32 7 [] Ek ah=true:=by decide +kernel
lemma Lu:V ko ah 7:=c3 (I (G k4)) (E Lt a4) aG
lemma aH:a5 fv 10743709827 18254399064 cg dt 0x218a49218a2 9 [] El ah=true:=by decide +kernel
lemma G9:V fv ah 9:=c3 (G (G k4)) (E Kz (E l3 (E (Z 4087 G3) (E q1 (E kO (E kP (E Lu a4))))))) aH
lemma W0:V im aq 9:=U (I (H (I c2))) G9
lemma kQ:V jl bc 8:=U (G (H (I c2))) D2
lemma kR:V 20401172499 aq 6:=U (H (F (I c2))) B5
lemma q0:a6 ep 5:=a8 (U (F (F (I c2))) (a2 y5))
lemma aI:a5 o6 6291458 524312 511 0 0 3 [] Em X=true:=by decide +kernel
lemma C6:a6 o6 3:=j0 (H (H k5)) a4 aI
lemma H0:a6 lv 3:=a8 (U (I (F (I c2))) (a2 C6))
lemma H1:a6 sk 3:=a8 (U (G (F (I c2))) (a2 C6))
lemma H2:a6 ms 3:=a8 (U (H (I (I c2))) (a2 C6))
lemma aJ:a5 58240 49280 8960 511 0 0 3 [] En X=true:=by decide +kernel
lemma Lv:a6 58240 3:=j0 (F (H k5)) a4 aJ
lemma Lw:a6 va 3:=a8 (U (F (I (I c2))) (a2 Lv))
lemma H3:a6 mh 3:=a8 (U (I (I (I c2))) (a2 Lw))
lemma v7:a6 ip 5:=a8 (U (G (I (I c2))) (a2 O5))
lemma y2:a6 fd 5:=a8 (U (H (G (I c2))) (a2 y8))
lemma y3:a6 em 5:=a8 (U (F (G (I c2))) (a2 Kw))
lemma H4:a6 mg 5:=a8 (U (I (G (I c2))) (a2 y8))
lemma H5:a6 jy 5:=a8 (U (G (G (I c2))) (a2 y5))
lemma aK:a5 13048896 12648448 400448 jf 0 0 3 [] Eo X=true:=by decide +kernel
lemma kS:a6 13048896 3:=j0 (I (H k5)) a4 aK
lemma Lx:a6 uq 3:=a8 (U (H (H (G c2))) (a2 kS))
lemma W1:a6 wu 3:=a8 (U (F (H (G c2))) (a2 Lx))
lemma kT:a6 53435633664 3:=a8 (U (I (H (G c2))) (a2 W1))
lemma aL:a5 pm 285278241 53150355472 df jg 0x22860 6 [] Ep X=true:=by decide +kernel
lemma Ly:a6 pm 6:=j0 (G (H k5)) (E y0 (E Kn (E kT a4))) aL
lemma Lz:a6 ma 6:=a8 (U (G (H (G c2))) (a2 Ly))
lemma Ma:a6 um 6:=a8 (U (H (F (G c2))) (a2 Lz))
lemma Mb:a6 uj 6:=a8 (U (F (F (G c2))) (a2 Ma))
lemma H6:a6 gw 6:=a8 (U (I (F (G c2))) (a2 Mb))
lemma kU:V ma aw 7:=U (G (F (G c2))) Lu
lemma Mc:V lx au 7:=U (H (I (G c2))) kU
lemma Md:V gw au 7:=U (F (I (G c2))) Mc
lemma aM:a5 dj gm io cn dr lk 8 [] Eq au=true:=by decide +kernel
lemma kV:Y dj au 8 []:=b3 (H (F k5)) (E (Z 4091 q0) (E (Z 4091 H0) (E (Z 4091 H1) (E (Z 4091 H2) (E (Z 4091 H3) (E (Z 4091 v7) (E (Z 4091 y2) (E (Z 4091 y3) (E (Z 4091 H4) (E (Z 4091 H5) (E (Z 4091 y1) (E (Z 4091 H6) (E Md a4))))))))))))) aM
lemma aO:a5 dj gm io cn dr lk 8 [cv] Er an=true:=by decide +kernel
lemma kW:Y dj an 8 [cv]:=b3 (F (F k5)) (E (Z 4063 q0) (E (Z 4063 H0) (E (Z 4063 H1) (E (Z 4063 H2) (E (Z 4063 H3) (E (Z 4063 v7) (E (Z 4063 y2) (E (Z 4063 y3) (E (Z 4063 H4) (E (Z 4063 H5) (E (Z 4063 y1) (E (Z 4063 H6) (E B6 a4))))))))))))) aO
lemma M9:V eg ao 6:=U (I (I (G c2))) D3
lemma C7:V ep al 6:=U (G (I (G c2))) M9
lemma W2:V jy al 6:=U (H (G (G c2))) r6
lemma aP:a5 dj gm io cn ec wr 8 [cv,ck] Es al=true:=by decide +kernel
lemma kX:Y dj al 8 [cv,ck]:=b3 (I (F k5)) (E (Z 4093 q0) (E (Z 4093 H0) (E (Z 4093 H1) (E (Z 4093 H2) (E (Z 4093 H3) (E (Z 4093 v7) (E (Z 4093 y2) (E (Z 4093 y3) (E (Z 4093 H4) (E (Z 4093 H5) (E (Z 4093 y1) (E (Z 4093 H6) (E C7 (E W2 a4)))))))))))))) aP
lemma aQ:a5 dj gm io cn dr wy 8 [4032,cv,ck] Et ah=true:=by decide +kernel
lemma kY:Y dj ah 8 [4032,cv,ck]:=b3 (G (F k5)) (E (Z 4087 q0) (E (Z 4087 H0) (E (Z 4087 H1) (E (Z 4087 H2) (E (Z 4087 H3) (E (Z 4087 v7) (E (Z 4087 y2) (E (Z 4087 y3) (E (Z 4087 H4) (E (Z 4087 H5) (E (Z 4087 y1) (E (Z 4087 H6) (E Lt a4))))))))))))) aQ
lemma Me:a6 tr 3:=a8 (U (F (G (G c2))) (a2 Lx))
lemma kZ:a6 60129775104 3:=a8 (U (I (G (G c2))) (a2 Me))
lemma aR:a5 dj gm io cn dr ww 8 [4032,cv,cp,ck] Eu X=true:=by decide +kernel
lemma lA:Y dj X 8 [4032,cv,cp,ck]:=b3 (H (I k5)) (E (a2 q0) (E (a2 H0) (E (a2 H1) (E (a2 H2) (E (a2 H3) (E (a2 v7) (E (a2 y2) (E (a2 y3) (E (a2 H4) (E (a2 H5) (E (a2 y1) (E (a2 H6) (E (a2 kZ) a4))))))))))))) aR
lemma lB:Y dj X 8 [4032,cv,ck]:=b5 cp (H (F (G b6))) kY (b4 (G (G (G c2))) lA)
lemma lC:Y dj X 8 [cv,ck]:=b5 4032 (H (I (G b6))) kX (b4 (H (H (H c1))) lB)
lemma lD:Y dj X 8 [cv]:=b5 ck (F (H (H c1))) kW (b4 (I (H (H c1))) lC)
lemma lE:Y dj X 8 []:=b5 cv (G (H (H c1))) kV (b4 (H (F (H c1))) lD)
lemma N0:a6 dj 8:=a8 (g5 lE)
lemma Mf:a6 kg 8:=a8 (U (F (F (H c1))) (a2 N0))
lemma Mg:a6 mf 8:=a8 (U (I (F (H c1))) (a2 Mf))
lemma Mh:a6 tz 8:=a8 (U (G (F (H c1))) (a2 Mg))
lemma C8:a6 kd 8:=a8 (U (H (I (H c1))) (a2 Mh))
lemma v8:a6 fg 8:=a8 (U (F (I (H c1))) (a2 C8))
lemma lF:V 52626395185 aq 7:=U (I (I (H c1))) Mc
set_option maxHeartbeats 0 in
lemma aS:a5 fa nz nh cb jw vh 11 [] Ev bc=true:=by decide +kernel
lemma Mi:V fa bc 11:=c3 (F (I k5)) (E D2 (E (a1 (F (H (F b7))) W0) (E (a1 (H (H (F b7))) M6) (E (a1 (H (H (F b7))) x4) (E (a1 (F (H (F b7))) Qd) (E (a1 (H (H (F b7))) Kq) (E (a1 (H (H (F b7))) I9) (E kQ (E (a1 (F (H (F b7))) Qp) (E (a1 (F (H (F b7))) Qe) (E (a1 (F (H (F b7))) kR) (E (Z 3039 v8) (E (Z 3039 t0) (E (Z 3039 M5) (E (a1 (F (H (F b7))) lF) a4))))))))))))))) aS
lemma Mj:V lu bq 11:=U (G (I (H c1))) Mi
lemma lG:Y b2 bq 14 bq:=d9 d8 e0 (H (G (H c1))) Mj
lemma Mk:V vy al 6:=U (F (G (H c1))) J3
lemma Ml:V jv al 6:=U (I (G (H c1))) l3
lemma lH:a6 318768320 3:=a8 (U (G (G (H c1))) (a2 Lv))
lemma Mm:V ey az 7:=U (H (H (F c1))) O3
lemma Mn:V os az 7:=U (F (H (F c1))) Mm
lemma Mo:V vu ao 4:=U (I (H (F c1))) O9
abbrev Xt:=f9 fq ot Ew az
abbrev Xz:=n9 fq ot rx dy dt
abbrev T4:=j1 dy dt 0x258e29668e3 10 [] fq Xt
abbrev S8:=T4.flatMap (fun s=>j2 fq dy dt 9 (true,s))
abbrev S4:=u6 fq ot rx dy dt 9
set_option maxHeartbeats 0 in
lemma Wk:(S8.take 14).all (S4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wl:(S8.drop 14).all (S4)=true:=by decide +kernel
lemma Xm:S8.all (S4)=true:=w1 Wk Wl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aT:T4.all (Xz 10)=true:=w3 fq ot rx dy dt 7 T4 (by decide +kernel) Xm
lemma lI:V fq az 10:=c3 (I (I k5)) (E (a1 (G (H (F c1))) Mk) (E (a1 (G (H (F c1))) Ml) (E (Z 4029 lH) (E (a1 (G (H (F c1))) D4) (E Mn (E (a1 (G (H (F c1))) C7) (E (a1 (H (F (F c1))) Mo) a4))))))) aT
lemma Mp:V fq bp 10:=U (F (F (F c1))) lI
lemma lJ:Y b2 bp 14 bp:=d9 d8 e0 (I (F (F c1))) Mp
lemma lK:Y b2 bn 14 bn:=d9 d8 e0 (G (F (F c1))) Kh
lemma lL:Y b2 ap 14 ap:=d9 d8 e0 (H (I (F c1))) M8
lemma lM:Y b2 bc 14 bc:=d9 d8 e0 (F (I (F c1))) Mi
lemma W3:V rk aj 4:=U (I (I (F c1))) i3
lemma lN:V my aj 4:=U (G (I (F c1))) i3
lemma lO:V 45801799722 aj 6:=U (H (G (F c1))) g9
lemma Mq:V en aj 6:=U (F (G (F c1))) g9
lemma lP:V lm aj 6:=U (I (G (F c1))) Mq
lemma lQ:a6 9963904 3:=a8 (U (G (G (F c1))) (a2 C6))
lemma aU:a5 wt 9437350 526592 jf 32 32 4 [] Ex X=true:=by decide +kernel
lemma Mr:a6 wt 4:=j0 (G (I k5)) (E lQ a4) aU
lemma lR:V 15270936590 aj 8:=U (H (H (I c1))) C2
lemma H7:V gy aj 8:=U (F (H (I c1))) C0
lemma lS:V 45812809770 aj 8:=U (I (H (I c1))) C2
lemma lT:V 42949836840 aj 4:=U (G (H (I c1))) J2
lemma C9:V ov aj 6:=U (H (F (I c1))) g9
lemma Ms:V ft aj 6:=U (F (F (I c1))) C9
lemma lU:V nx aj 6:=U (I (F (I c1))) C9
lemma lV:V 86037 aj 4:=U (G (F (I c1))) D7
lemma lW:V re aj 4:=U (H (I (I c1))) s1
lemma Mt:V ri aj 6:=U (F (I (I c1))) C9
lemma aV:a5 14110773 13713445 397328 js er 0x8228a2 7 [] Ey aj=true:=by decide +kernel
lemma lX:V 14110773 aj 7:=c3 (H (G k5)) (E Ks (E lV (E lW (E Mt a4)))) aV
lemma lY:V 11980845 aj 7:=U (I (I (I c1))) lX
lemma aW:a5 fs oy nn cg eh 0x8628a28a4 9 [] Ez aj=true:=by decide +kernel
lemma Mu:V fs aj 9:=c3 (F (G k5)) (E lT (E Ms (E lU (E Mq (E Kr (E lY a4)))))) aW
lemma lZ:V 783999022 aj 9:=U (G (I (I c1))) Mu
lemma mA:V 671252520 aj 4:=U (H (G (I c1))) O8
lemma Ov:a6 mb 6:=a8 (U (F (G (I c1))) (a2 y1))
set_option maxHeartbeats 0 in
lemma aX:a5 nj 10883219494 39292903432 cw cx 0x249a18a28a29249a6 11 [] Fa aj=true:=by decide +kernel
lemma W4:V nj aj 11:=c3 (I (G k5)) (E W3 (E lN (E lO (E lP (E lR (E H7 (E lS (E Lg (E lZ (E mA (E (Z 4094 Ov) a4))))))))))) aX
lemma H8:V lw aw 11:=U (I (G (I c1))) W4
lemma H9:V ol aq 11:=U (G (G (I c1))) H8
lemma mB:Y b2 (B 3055) 14 (B 3055):=d9 d8 e0 (H (H (G c1))) (a1 (F (H (G c1))) H9)
lemma mC:Y b2 bl 14 bl:=d9 d8 e0 (I (H (G c1))) (a1 (H (G (F b6))) H9)
lemma mD:Y b2 bL 14 bL:=d9 d8 e0 (G (H (G c1))) (a1 (H (F (G c1))) H9)
lemma W5:V kf ap 6:=U (F (F (G c1))) B5
lemma Mv:V vm al 6:=U (I (F (G c1))) W5
lemma mE:V 208000 aq 4:=U (G (F (G c1))) O7
lemma mF:V 838864000 aq 4:=U (H (I (G c1))) U2
lemma mG:V 302064768 al 4:=U (F (I (G c1))) Mw
lemma Mx:V ms al 4:=U (I (I (G c1))) Qk
lemma mH:V ry aq 4:=U (G (I (G c1))) q1
lemma mI:V 79040 aq 4:=U (H (G (G c1))) U2
set_option maxHeartbeats 0 in
lemma aZ:a5 fq ot rx dy cx 0x259638e59659638e1 10 [] Fc bi=true:=by decide +kernel
lemma My:V fq bi 10:=c3 (G (G k5)) (E (a1 (F (G (G c1))) Ab) (E (a1 (F (G (G c1))) Ml) (E (a1 (F (G (G c1))) Mv) (E (a1 (I (G (G c1))) mE) (E (a1 (I (G (G c1))) mF) (E (a1 (F (G (G c1))) mG) (E (a1 (F (G (G c1))) Mx) (E (a1 (F (G (G c1))) Mk) (E (a1 (F (G (G c1))) C7) (E (a1 (I (G (G c1))) mH) (E (a1 (I (G (G c1))) mI) a4))))))))))) aZ
lemma mJ:Y b2 bi 14 bi:=d9 d8 e0 (G (G (G c1))) My
lemma mK:Y b2 (B 3070) 14 (B 3070):=d9 d8 e0 (H (H (H c9))) (a1 (F (H (H c9))) H9)
lemma mL:Y b2 aq 14 aq:=d9 d8 e0 (I (H (H c9))) H9
lemma mM:Y b2 bw 14 bw:=d9 d8 e0 (G (H (H c9))) (a1 (G (G (H c2))) H8)
lemma bA:a5 tp 10871685158 39292379144 cn 32 32 9 [] Fd aj=true:=by decide +kernel
lemma mN:V tp aj 9:=c3 (H (H k6)) (E H7 a4) bA
lemma W6:V po aw 9:=U (H (F (H c9))) mN
lemma mO:V 46892318763 aw 8:=U (F (F (H c9))) M2
lemma mP:V mj aw 8:=U (I (F (H c9))) H7
lemma mQ:V 11995754507 aw 8:=U (G (F (H c9))) H7
lemma bB:a5 pn 10888462375 40366125064 cb eh 0x8a28a28a1 11 [] Fe aw=true:=by decide +kernel
lemma Mz:V pn aw 11:=c3 (F (H k6)) (E W6 (E M2 (E mO (E Lh (E mP (E mQ a4)))))) bB
lemma mR:Y b2 bv 14 bv:=d9 d8 e0 (H (I (H c9))) (a1 (I (I (F b9))) Mz)
lemma mS:Y b2 aN 14 aN:=d9 d8 e0 (F (I (H c9))) (a1 (I (I (H c9))) H8)
lemma mT:Y b2 (B 3579) 14 (B 3579):=d9 d8 e0 (G (I (H c9))) (a1 (H (G (H c9))) H8)
lemma W7:V ei ao 6:=U (F (G (H c9))) M9
lemma Na:V iz ao 6:=U (I (G (H c9))) W7
lemma bC:a5 dp iw gu ed ii 0x238a28e2 10 [] Ff az=true:=by decide +kernel
lemma Nb:V dp az 10:=c3 (I (H k6)) (E O3 (E (a1 (G (H (F c1))) r6) (E Mn (E Mm (E (a1 (H (F (F c1))) Na) a4))))) bC
lemma bD:a5 ef ja iy db 32 32 11 [] Fg az=true:=by decide +kernel
lemma mU:Y ef az 11 []:=b3 (G (H k6)) (E Nb a4) bD
lemma mV:V kl bf 7:=U (G (G (H c9))) N1
lemma mW:V ep bf 7:=U (H (H (F c9))) N1
lemma mX:V fy bf 7:=U (F (H (F c9))) N1
lemma bF:a5 il wd vq cg er 0x8a28a2 10 [] Fi bf=true:=by decide +kernel
lemma mY:V il bf 10:=c3 (H (F k6)) (E mV (E mW (E mX (E Nf a4)))) bF
lemma bG:a5 ef ja iy db 32 32 11 [cd] Fj bf=true:=by decide +kernel
lemma mZ:Y ef bf 11 [cd]:=b3 (F (F k6)) (E mY a4) bG
lemma bH:a5 ef ja iy db 32 32 11 [cd,cf] Fk bi=true:=by decide +kernel
lemma nA:Y ef bi 11 [cd,cf]:=b3 (I (F k6)) (E My a4) bH
lemma nB:V 29120 ai 4:=U (I (H (F c9))) D4
lemma nC:V 100688256 al 4:=U (G (H (F c9))) Qt
lemma nD:V jd al 4:=U (H (F (F c9))) D4
lemma Ng:a6 iz 5:=a8 (U (F (F (F c9))) (a2 y5))
lemma bI:a5 mv 26230784 vr js 32 32 6 [] Fl ai=true:=by decide +kernel
lemma nE:V mv ai 6:=c3 (G (F k6)) (E (Z 3839 Ng) a4) bI
set_option maxHeartbeats 0 in
lemma bJ:a5 dp iw gu ed di 0x239659658a2963 10 [] Fm ax=true:=by decide +kernel
lemma nF:V dp ax 10:=c3 (H (I k6)) (E (a1 (F (F (F b9))) r6) (E (a1 (I (F (F b9))) nB) (E O4 (E Qf (E (a1 (I (F (F b9))) D6) (E (a1 (F (F (F b9))) nC) (E (a1 (F (F (F b9))) nD) (E (a1 (F (F (F b9))) O8) (E (a1 (I (F (F b9))) nE) a4))))))))) bJ
lemma bK:a5 ef ja iy db 32 32 11 [cd,cf,ch] Fn ax=true:=by decide +kernel
lemma nG:Y ef ax 11 [cd,cf,ch]:=b3 (F (I k6)) (E nF a4) bK
lemma bM:a5 ef ja iy db 32 32 11 [cd,cf,ci,ch] Fo bp=true:=by decide +kernel
lemma nH:Y ef bp 11 [cd,cf,ci,ch]:=b3 (I (I k6)) (E Mp a4) bM
lemma Nh:V kl al 6:=U (I (F (F c9))) r6
lemma Ni:V fk al 6:=U (G (F (F c9))) l3
lemma nI:V 385971648 al 8:=U (H (I (F c9))) Qr
lemma bN:a5 il wd vq cg eh 0x9228a28a2 9 [] Fp al=true:=by decide +kernel
lemma W8:V il al 9:=c3 (G (I k6)) (E Ni (E C7 (E Mv (E Nh (E r6 (E O8 a4)))))) bN
lemma Nj:V iz be 7:=U (F (I (F c9))) Af
lemma bO:a5 dp iw gu ed 32 33 9 [] Fq be=true:=by decide +kernel
lemma nJ:Y dp be 9 []:=b3 (H (G k6)) (E Nj a4) bO
lemma bP:a5 dp iw gu ed 32 33 9 [ce] Fr br=true:=by decide +kernel
lemma nK:Y dp br 9 [ce]:=b3 (F (G k6)) (E O2 a4) bP
lemma nL:V os aF 7:=U (I (I (F c9))) O2
lemma bQ:a5 dp iw gu ed 32 33 9 [cv,ce] Fs aF=true:=by decide +kernel
lemma nM:Y dp aF 9 [cv,ce]:=b3 (I (G k6)) (E nL a4) bQ
lemma bS:a5 dp iw gu ed 32 33 9 [cv,cp,ce] Ft az=true:=by decide +kernel
lemma nN:Y dp az 9 [cv,cp,ce]:=b3 (G (G k6)) (E O3 a4) bS
lemma nO:V 117469184 ao 4:=U (G (I (F c9))) D5
lemma Nk:V tx ao 4:=U (H (G (F c9))) O9
lemma Nl:V vt ao 4:=U (F (G (F c9))) Nk
lemma nP:V sg ao 4:=U (I (G (F c9))) D5
lemma nQ:V 620908544 ao 4:=U (G (G (F c9))) Nk
lemma nR:V 630456320 ao 4:=U (H (H (I c9))) J2
lemma bT:a5 vs 25165952 571357248 0x7ffffff 2080 2145 6 [] Fu ao=true:=by decide +kernel
lemma nS:V vs ao 6:=c3 (H (H k7)) (E Nl (E Mo a4)) bT
lemma bU:a5 dp iw gu ed dt 0x228a4924924 9 [4032,cv,cp,ce] Fv ao=true:=by decide +kernel
lemma nT:Y dp ao 9 [4032,cv,cp,ce]:=b3 (F (H k7)) (E nO (E Nl (E nP (E nQ (E nR (E Na (E nS a4))))))) bU
lemma nU:Y dp ao 9 [cv,cp,ce]:=b5 4032 (F (H (I c9))) nN (b4 (I (H (I c9))) nT)
lemma nV:Y dp ao 9 [cv,ce]:=b5 cp (G (H (I c9))) nM (b4 (H (F (I c9))) nU)
lemma nW:Y dp ao 9 [ce]:=b5 cv (F (F (I c9))) nK (b4 (I (F (I c9))) nV)
lemma nX:Y dp ao 9 []:=b5 ce (G (F (I c9))) nJ (b4 (F (G (H a7))) nW)
lemma nY:V dp ao 9:=g5 nX
lemma nZ:V dp al 9:=U (H (I (I c9))) nY
set_option maxHeartbeats 0 in
lemma bV:a5 ef ja iy db dd 0x8618a29249248a6 11 [cd,cf,ci,ch,cc] Fw al=true:=by decide +kernel
lemma oA:Y ef al 11 [cd,cf,ci,ch,cc]:=b3 (I (H k7)) (E Mx (E Ab (E C7 (E r6 (E Nh (E Ni (E Ac (E nI (E W8 (E nZ a4)))))))))) bV
lemma oB:Y ef al 11 [cd,cf,ci,ch]:=b5 cc (F (I (I c9))) nH (b4 (I (I (I c9))) oA)
lemma oC:Y ef al 11 [cd,cf,ch]:=b5 ci (G (I (I c9))) nG (b4 (H (G (I c9))) oB)
lemma oD:Y ef al 11 [cd,cf]:=b5 ch (F (G (I c9))) nA (b4 (F (G (G b6))) oC)
lemma oE:Y ef al 11 [cd]:=b5 cf (I (G (I c9))) mZ (b4 (G (G (F a7))) oD)
lemma oF:Y ef al 11 []:=b5 cd (G (G (I c9))) mU (b4 (F (H (I a7))) oE)
lemma Nm:V ef al 11:=g5 oF
lemma Nn:V vn al 11:=U (H (H (G c9))) Nm
lemma oG:Y b2 bz 14 bz:=d9 d8 e0 (F (H (G c9))) (a1 (I (I (I b7))) Nn)
lemma oH:Y b2 (B 3582) 14 (B 3582):=d9 d8 e0 (I (H (G c9))) (a1 (G (H (G c9))) H8)
lemma oI:Y b2 aw 14 aw:=d9 d8 e0 (H (F (G c9))) Mz
lemma oJ:Y b2 bo 14 bo:=d9 d8 e0 (F (F (G c9))) Qx
lemma oK:Y b2 bg 14 bg:=d9 d8 e0 (I (F (G c9))) (a1 (H (H (G b7))) M7)
lemma oL:Y b2 ay 14 ay:=d9 d8 e0 (G (F (G c9))) Km
lemma oM:V 33806217247 ai 11:=U (H (I (G c9))) M8
lemma oN:Y b2 bk 14 bk:=d9 d8 e0 (F (I (G c9))) (a1 (I (I (G c9))) oM)
lemma oO:Y b2 ax 14 ax:=d9 d8 e0 (G (I (G c9))) Qw
lemma oP:Y b2 bj 14 bj:=d9 d8 e0 (H (G (G c9))) Ki
lemma oQ:Y b2 ai 14 ai:=d9 d8 e0 (F (G (G c9))) M7
lemma oR:V gb ak 4:=U (I (G (G c9))) i3
lemma oS:V 28353495040 ak 4:=U (G (G (G c9))) i3
lemma oT:V nr ak 6:=U (H (H (H d0))) C9
lemma oU:V fd ak 6:=U (F (H (H d0))) g9
lemma oV:V 25087967232 ak 8:=U (I (H (H d0))) C1
lemma oW:V ei aj 6:=U (G (H (H d0))) D3
lemma bW:a5 fg 8604712993 52613746712 cn eh 0x8a28a28a2 9 [] Fx aj=true:=by decide +kernel
lemma No:V fg aj 9:=c3 (G (H k7)) (E Ms (E Mt (E C9 (E oW (E D3 (E Qo a4)))))) bW
lemma Np:V md ak 9:=U (H (F (H d0))) No
lemma oX:V mf ak 9:=U (F (F (H d0))) Np
lemma Nq:a6 ln 3:=a8 (U (I (F (H d0))) (a2 C6))
lemma oY:V kx ak 4:=U (G (F (H d0))) s1
lemma oZ:V 7518027776 ak 4:=U (H (I (H d0))) P0
lemma pA:V jr ak 4:=U (F (I (H d0))) d2
lemma Nr:V iu ak 6:=U (I (I (H d0))) C9
lemma pB:V kv ak 6:=U (G (I (H d0))) Nr
lemma pC:V 255591360 ak 8:=U (H (G (H d0))) C1
lemma bX:a5 dm gl ig cg di 0x208a2924924965 9 [] Fy ak=true:=by decide +kernel
lemma pD:V dm ak 9:=c3 (H (F k7)) (E (Z 3967 Lw) (E (Z 3967 Nq) (E P0 (E oY (E oZ (E pA (E pB (E Nr (E pC a4))))))))) bX
set_option maxHeartbeats 0 in
lemma bY:a5 kn 11164188800 22650029888 cw cx 0x218618a49269a69a2 11 [] Fz ak=true:=by decide +kernel
lemma I0:V kn ak 11:=c3 (F (F k7)) (E C1 (E U9 (E V0 (E oR (E oS (E oT (E oU (E oV (E oX (E Np (E pD a4))))))))))) bY
lemma pE:Y b2 bs 14 bs:=d9 d8 e0 (F (G (H d0))) (a1 (I (G (G b7))) I0)
lemma pF:Y b2 (B 3951) 14 (B 3951):=d9 d8 e0 (I (G (H d0))) (a1 (G (G (H d0))) I0)
lemma pG:Y b2 bt 14 bt:=d9 d8 e0 (H (H (F d0))) (a1 (I (I (F b6))) I0)
lemma pH:V 33806219200 ak 11:=U (F (H (F d0))) I0
lemma pI:Y b2 ca 14 ca:=d9 d8 e0 (I (H (F d0))) (a1 (G (H (F d0))) pH)
lemma pJ:Y b2 bf 14 bf:=d9 d8 e0 (H (F (F d0))) (a1 (G (I (H b6))) I0)
lemma pK:Y b2 (B 3966) 14 (B 3966):=d9 d8 e0 (F (F (F d0))) (a1 (I (F (F d0))) W4)
lemma Ns:V dj ak 9:=U (G (F (F d0))) No
lemma pL:V nv ak 8:=U (H (I (F d0))) C0
abbrev Ck:=f9 b2 ek Ga ak
abbrev Ya:=n9 b2 ek fh cj er
abbrev fZ:List e6:=[⟨0,Nat.sub 0x964965 (d3 Ck),Ck⟩]
lemma bZ:fZ.all (Ya 14)=true:=by decide +kernel
lemma pM:Y b2 ak 14 ak:=D8 (I (F k7)) (E C1 (E V9 (E Ns (E pL a4)))) bZ
lemma I1:V cy ao 11:=U (F (I (F d0))) M7
lemma pN:Y b2 bh 14 bh:=d9 d8 e0 (I (I (F d0))) (a1 (G (I (F d0))) I1)
lemma pO:Y b2 be 14 be:=d9 d8 e0 (H (G (F d0))) (a1 (F (G (F d0))) I1)
lemma pP:Y b2 aF 14 aF:=d9 d8 e0 (I (G (F d0))) (a1 (G (G (F d0))) I1)
lemma pQ:V 29444126427 br 11:=U (H (H (I d0))) Mj
lemma pR:Y b2 br 14 br:=d9 d8 e0 (F (H (I d0))) pQ
lemma pS:Y b2 az 14 az:=d9 d8 e0 (I (H (I d0))) Nb
lemma pT:Y b2 bx 14 bx:=d9 d8 e0 (G (H (I d0))) (a1 (H (F (I d0))) I1)
lemma pU:Y b2 ao 14 ao:=d9 d8 e0 (F (F (I d0))) I1
lemma pV:V 59993190400 an 11:=U (I (F (I d0))) Nm
lemma pW:Y b2 an 14 an:=d9 d8 e0 (G (F (I d0))) pV
lemma pX:V gj an 4:=U (H (I (I d0))) s0
lemma pY:V 6442475526 an 4:=U (F (I (I d0))) W3
lemma cA:a5 jq 10737467398 4294975496 jf jg 0x228a2 7 [] Gb bs=true:=by decide +kernel
lemma pZ:V jq bs 7:=c3 (G (F k7)) (E (a1 (H (G (G b7))) pX) (E (a1 (H (G (G b7))) s1) (E (a1 (H (G (G b7))) pY) a4))) cA
lemma qA:V gn bl 7:=U (I (I (I d0))) pZ
lemma cB:a5 ct dw dn cg 32 33 9 [] Gc bl=true:=by decide +kernel
lemma qB:Y ct bl 9 []:=b3 (H (I k7)) (E qA a4) cB
lemma cC:a5 gn wc 67371024 jf 32 34 7 [] Gd ay=true:=by decide +kernel
lemma qC:V gn ay 7:=c3 (F (I k7)) (E (a1 (G (F (H a7))) v2) a4) cC
lemma cD:a5 ct dw dn cg 32 33 9 [ch] Ge ay=true:=by decide +kernel
lemma qD:Y ct ay 9 [ch]:=b3 (I (I k7)) (E qC a4) cD
lemma qE:V 31146115101 aF 8:=U (G (I (I d0))) Qm
lemma cE:a5 ct dw dn cg 32 32 9 [ci,ch] Gf aF=true:=by decide +kernel
lemma qF:Y ct aF 9 [ci,ch]:=b3 (G (I k7)) (E qE a4) cE
lemma cF:a5 ct dw dn cg 32 33 9 [cd,ci,ch] Gg aN=true:=by decide +kernel
lemma qG:Y ct aN 9 [cd,ci,ch]:=b3 (H (G k7)) (E L2 a4) cF
lemma v9:a6 fx 5:=a8 (U (H (G (I d0))) (a2 O5))
lemma Z2:a6 ra 6:=a8 (U (F (G (I d0))) (a2 Lr))
lemma I7:a6 fu 6:=a8 (U (I (G (I d0))) (a2 Z2))
set_option maxHeartbeats 0 in
lemma cG:a5 ct dw dn cg dt 0x229248e3924 9 [cd,ci,cm,ch] Gh ah=true:=by decide +kernel
lemma qH:Y ct ah 9 [cd,ci,cm,ch]:=b3 (F (G k7)) (E v2 (E G7 (E (Z 4087 t0) (E (Z 4087 v9) (E G6 (E x5 (E (Z 4087 I7) a4))))))) cG
lemma qI:Y ct ah 9 [cd,ci,ch]:=b5 cm (H (G (F a7))) qG (b4 (G (G (I d0))) qH)
lemma qJ:Y ct ah 9 [ci,ch]:=b5 cd (H (H (I a7))) qF (b4 (H (H (G d0))) qI)
lemma qK:Y ct ah 9 [ch]:=b5 ci (F (H (I b6))) qD (b4 (F (H (G d0))) qJ)
lemma qL:Y ct ah 9 []:=b5 ch (I (G (F b6))) qB (b4 (I (F (H b9))) qK)
lemma Nt:V ct ah 9:=g5 qL
lemma W9:V eo au 9:=U (I (H (G d0))) Nt
lemma N2:V eo ar 9:=U (G (H (G d0))) W9
lemma N3:a6 rz 9:=a8 (U (H (F (G d0))) (a2 V4))
lemma X0:a6 s6 9:=a8 (U (F (F (G d0))) (a2 N3))
lemma I2:V ez bq 8:=U (I (F (G d0))) D2
lemma qM:V jt bu 8:=U (G (F (G d0))) I2
lemma cH:a5 cs de dg cb 32 33 10 [] Gi bu=true:=by decide +kernel
lemma qN:Y cs bu 10 []:=b3 (I (G k7)) (E qM a4) cH
lemma qO:V ez bp 8:=U (H (I (G d0))) D2
lemma cI:a5 cs de dg cb 32 33 10 [ce] Gj bp=true:=by decide +kernel
lemma qP:Y cs bp 10 [ce]:=b3 (G (G k7)) (E qO a4) cI
lemma cJ:a5 cs de dg cb 32 33 10 [4032,ce] Gk bq=true:=by decide +kernel
lemma qQ:Y cs bq 10 [4032,ce]:=b3 (H (H k8)) (E I2 a4) cJ
lemma qR:V ez bn 8:=U (F (I (G d0))) G4
lemma cK:a5 cs de dg cb 32 33 10 [4032,cv,ce] Gl bn=true:=by decide +kernel
lemma qS:Y cs bn 10 [4032,cv,ce]:=b3 (F (H k8)) (E qR a4) cK
lemma qT:V ez bd 8:=U (I (I (G d0))) G4
lemma cL:a5 cs de dg cb 32 33 10 [63,4032,cv,ce] Gm bd=true:=by decide +kernel
lemma qU:Y cs bd 10 [63,4032,cv,ce]:=b3 (I (H k8)) (E qT a4) cL
lemma qV:a6 sj 5:=a8 (U (G (I (G d0))) (a2 r9))
lemma qW:V 12779568 ap 4:=U (H (G (G d0))) s1
lemma qX:V 8915106 ap 4:=U (F (G (G d0))) t1
lemma qY:a6 ri 5:=a8 (U (I (G (G d0))) (a2 y0))
lemma Nu:a6 uo 6:=a8 (U (G (G (G d0))) (a2 Ma))
lemma X1:a6 vb 6:=a8 (U (H (H (H c7))) (a2 Nu))
lemma qZ:a6 77843 3:=a8 (U (F (H (H c7))) (a2 C6))
lemma X2:a6 79059 5:=a8 (U (I (H (H c7))) (a2 r9))
lemma cM:a5 ld 12648611 932944 cg eh 0x8a48218a2 8 [] Gn X=true:=by decide +kernel
lemma I3:a6 ld 8:=j0 (G (H k8)) (E qY (E r9 (E X1 (E p3 (E qZ (E X2 a4)))))) cM
lemma Nv:a6 oo 8:=a8 (U (G (H (H c7))) (a2 I3))
lemma Nw:a6 vl 6:=a8 (U (H (F (H c7))) (a2 Ly))
set_option maxHeartbeats 0 in
lemma cN:a5 cs de dg cb di 0x23862965962924 10 [63,4032,cv,cp,ce] Go ap=true:=by decide +kernel
lemma rA:Y cs ap 10 [63,4032,cv,cp,ce]:=b3 (H (F k8)) (E (Z 2047 qV) (E (Z 2047 q0) (E (Z 2047 p3) (E t5 (E qW (E qX (E (Z 2047 B9) (E (Z 2047 Nv) (E (Z 2047 Nw) a4))))))))) cN
lemma rB:Y cs ap 10 [63,4032,cv,ce]:=b5 cp (F (F (H c7))) qU (b4 (I (F (H c7))) rA)
lemma rC:Y cs ap 10 [4032,cv,ce]:=b5 63 (G (F (H c7))) qS (b4 (H (I (H c7))) rB)
lemma rD:Y cs ap 10 [4032,ce]:=b5 cv (F (I (H c7))) qQ (b4 (I (I (H c7))) rC)
lemma rE:Y cs ap 10 [ce]:=b5 4032 (G (I (H c7))) qP (b4 (H (G (H c7))) rD)
lemma rF:Y cs ap 10 []:=b5 ce (F (G (H c7))) qN (b4 (F (G (H a7))) rE)
lemma rG:V gg bg 8:=U (I (G (H c7))) I2
lemma cO:a5 cs de dg cb 32 33 10 [cc] Gp bg=true:=by decide +kernel
lemma rH:Y cs bg 10 [cc]:=b3 (F (F k8)) (E rG a4) cO
lemma rI:V gg ax 8:=U (G (G (H c7))) I2
lemma cP:a5 cs de dg cb 32 33 10 [ce,cc] Gq ax=true:=by decide +kernel
lemma rJ:Y cs ax 10 [ce,cc]:=b3 (I (F k8)) (E rI a4) cP
lemma cQ:a5 cs de dg cb 32 33 10 [4032,ce,cc] Gr bk=true:=by decide +kernel
lemma rK:Y cs bk 10 [4032,ce,cc]:=b3 (G (F k8)) (E G4 a4) cQ
lemma rL:V gg bj 8:=U (H (H (F c7))) G4
lemma cR:a5 cs de dg cb 32 33 10 [4032,cv,ce,cc] Gs bj=true:=by decide +kernel
lemma rM:Y cs bj 10 [4032,cv,ce,cc]:=b3 (H (I k8)) (E rL a4) cR
lemma cS:a5 cs de dg cb 32 33 10 [63,4032,cv,ce,cc] Gt ay=true:=by decide +kernel
lemma rN:Y cs ay 10 [63,4032,cv,ce,cc]:=b3 (F (I k8)) (E U7 a4) cS
lemma rO:V 335626260 ai 4:=U (F (H (F c7))) t5
lemma rP:V 24966 ai 4:=U (I (H (F c7))) d2
lemma rQ:a6 kl 5:=a8 (U (G (H (F c7))) (a2 M1))
lemma rR:a6 13312050 5:=a8 (U (H (F (F c7))) (a2 y8))
lemma Nx:a6 5857302 4:=a8 (U (F (F (F c7))) (a2 Mr))
lemma cT:a5 sp 13713446 663568 js 2080 2144 6 [] Gu X=true:=by decide +kernel
lemma X3:a6 sp 6:=j0 (I (I k8)) (E rR (E Nx a4)) cT
lemma rS:a6 pa 3:=a8 (U (I (F (F c7))) (a2 Nq))
lemma Ny:a6 tf 5:=a8 (U (G (F (F c7))) (a2 y8))
lemma cU:a5 ej jx oj cg du 0x8e29208618a2 8 [] Gv X=true:=by decide +kernel
lemma rT:a6 ej 8:=j0 (G (I k8)) (E O1 (E y8 (E X3 (E J0 (E p3 (E rS (E Ny (E Nx a4)))))))) cU
lemma I4:a6 ly 6:=a8 (U (H (I (F c7))) (a2 X3))
lemma I5:a6 lz 4:=a8 (U (F (I (F c7))) (a2 Mr))
lemma cV:a5 pp 8601468965 39728709640 df jg 0x21861 6 [] Gw ah=true:=by decide +kernel
lemma Nz:V pp ah 6:=c3 (H (G k8)) (E L3 (E x6 (E (Z 4087 I5) a4))) cV
lemma cW:a5 fs oy nn cg ii 0x218638e1 8 [] Gx bd=true:=by decide +kernel
lemma rU:Y fs bd 8 []:=b3 (F (G k8)) (E (Z 2039 I4) (E (a1 (I (G (I b9))) x6) (E (a1 (I (G (I b9))) L3) (E (a1 (I (G (I b9))) Nz) (E Kj a4))))) cW
lemma cX:a5 fs oy nn cg er 0x8638e1 8 [cc] Gy ah=true:=by decide +kernel
lemma rV:Y fs ah 8 [cc]:=b3 (I (G k8)) (E (Z 4087 I4) (E x6 (E L3 (E Nz a4)))) cX
lemma rW:Y fs ah 8 []:=b5 cc (I (I (F c7))) rU (b4 (G (I (F c7))) rV)
lemma rX:V fs ah 8:=g5 rW
lemma Oa:V gr ah 8:=U (H (G (F c7))) rX
lemma rY:V gr ai 8:=U (F (G (F c7))) Oa
lemma Ob:a6 gg 7:=a8 (U (I (G (F c7))) (a2 B9))
set_option maxHeartbeats 0 in
lemma cY:a5 cs de dg cb di 0x22861925965862 10 [63,4032,cv,cp,ce,cc] Gz ai=true:=by decide +kernel
lemma rZ:Y cs ai 10 [63,4032,cv,cp,ce,cc]:=b3 (G (G k8)) (E (Z 3839 r7) (E (Z 3839 Nv) (E rO (E rP (E Ad (E (Z 3839 rQ) (E (Z 3839 rT) (E rY (E (Z 3839 Ob) a4))))))))) cY
lemma sB:Y cs ai 10 [63,4032,cv,ce,cc]:=b5 cp (H (I (H a7))) rN (b4 (G (G (F c7))) rZ)
lemma sC:Y cs ai 10 [4032,cv,ce,cc]:=b5 63 (I (I (H a7))) rM (b4 (H (H (I c7))) sB)
lemma sD:Y cs ai 10 [4032,ce,cc]:=b5 cv (F (H (I c7))) rK (b4 (I (H (I c7))) sC)
lemma sE:Y cs ai 10 [ce,cc]:=b5 4032 (H (G (G a7))) rJ (b4 (G (H (I c7))) sD)
lemma sF:Y cs ai 10 [cc]:=b5 ce (H (G (H a7))) rH (b4 (H (F (I c7))) sE)
lemma Oc:V re ap 4:=U (F (F (I c7))) W3
lemma sG:V 90134 ak 4:=U (I (F (I c7))) Oc
lemma sH:V ff ak 4:=U (G (F (I c7))) Oc
lemma sI:V 91520 ak 4:=U (H (I (I c7))) Qy
lemma sJ:V ep ak 6:=U (F (I (I c7))) M9
lemma sK:V tf ak 6:=U (I (I (I c7))) g9
lemma sL:V lf ak 7:=U (G (I (I c7))) B6
lemma cZ:a5 ej jx oj cg du 0x8628a2924921 9 [] Ha ak=true:=by decide +kernel
lemma Od:V ej ak 9:=c3 (H (H k9)) (E (Z 3967 p3) (E sG (E sH (E sI (E Lb (E sJ (E sK (E sL a4)))))))) cZ
lemma sM:V il ak 9:=U (H (G (I c7))) W8
lemma dA:a5 cs de dg cb 2080 2080 10 [ci,cc] Hb ak=true:=by decide +kernel
lemma sN:Y cs ak 10 [ci,cc]:=b3 (F (H k9)) (E Od (E sM a4)) dA
lemma sO:V oo aq 9:=U (F (G (I c7))) G9
lemma Oe:V gr aj 9:=U (I (G (I c7))) Mu
lemma sP:V gr aq 9:=U (G (G (I c7))) Oe
lemma dB:a5 cs de dg cb 2080 2080 10 [cf,ci,cc] Hc aq=true:=by decide +kernel
lemma sQ:Y cs aq 10 [cf,ci,cc]:=b3 (I (H k9)) (E sO (E sP a4)) dB
lemma dC:a5 ej jx oj cg 32 32 9 [] Hd bq=true:=by decide +kernel
lemma sR:Y ej bq 9 []:=b3 (G (H k9)) (E I2 a4) dC
lemma sS:Y ej ca 9 [cc]:=l9 [cc] (a1 (G (H (F d0))) Od)
lemma sT:V sj bL 7:=U (H (H (G c7))) Af
lemma dD:a5 ej jx oj cg 32 33 9 [cf,cc] He bL=true:=by decide +kernel
lemma sU:Y ej bL 9 [cf,cc]:=b3 (H (F k9)) (E sT a4) dD
lemma sV:V 184549387 ar 4:=U (F (H (G c7))) D7
lemma sW:V sl ar 4:=U (I (H (G c7))) Z8
lemma dE:a5 we 150995079 100664136 eb ii 0x238e38e1 8 [] Hf be=true:=by decide +kernel
lemma sX:V we be 8:=c3 (F (F k9)) (E (a1 (H (H (I b9))) Ke) (E (a1 (F (G (F d0))) D5) (E (a1 (H (H (I b9))) Re) (E (a1 (H (H (I b9))) sV) (E (a1 (H (H (I b9))) sW) a4))))) dE
lemma sY:V 224694 bk 8:=U (G (H (G c7))) sX
lemma dF:a5 ej jx oj cg 32 32 9 [cf,ch,cc] Hg bk=true:=by decide +kernel
lemma sZ:Y ej bk 9 [cf,ch,cc]:=b3 (I (F k9)) (E sY a4) dF
lemma tA:V 90134 au 4:=U (H (F (G c7))) d2
lemma tB:V 24966 au 4:=U (F (F (G c7))) i3
lemma tC:V re au 4:=U (I (F (G c7))) d2
lemma tD:V sj au 6:=U (G (F (G c7))) l3
lemma tE:V tf au 6:=U (H (I (G c7))) g9
lemma dG:a5 ej jx oj cg eh 0x8a2924923 9 [cf,ci,ch,cc] Hh au=true:=by decide +kernel
lemma tF:Y ej au 9 [cf,ci,ch,cc]:=b3 (G (F k9)) (E (Z 4091 q0) (E tA (E tB (E tC (E tD (E tE a4)))))) dG
lemma tG:Y ej au 9 [cf,ch,cc]:=b5 ci (F (I (G c7))) sZ (b4 (I (I (G c7))) tF)
lemma tH:Y ej au 9 [cf,cc]:=b5 ch (G (I (G c7))) sU (b4 (H (G (G c7))) tG)
lemma tI:Y ej au 9 [cc]:=b5 cf (F (G (G c7))) sS (b4 (I (G (G c7))) tH)
lemma tJ:Y ej au 9 []:=b5 cc (G (G (G c7))) sR (b4 (G (I (F c7))) tI)
lemma Of:V ej au 9:=g5 tJ
lemma dH:a5 cs de dg cb 32 32 10 [cf,ci,ch,cc] Hi au=true:=by decide +kernel
lemma tK:Y cs au 10 [cf,ci,ch,cc]:=b3 (H (I k9)) (E Of a4) dH
lemma dI:a5 cs de dg cb 32 32 10 [cv,cf,ci,ch,cc] Hj al=true:=by decide +kernel
lemma tL:Y cs al 10 [cv,cf,ci,ch,cc]:=b3 (F (I k9)) (E W8 a4) dI
lemma dJ:a5 cs de dg cb 32 32 10 [4032,cv,cf,ci,ch,cc] Hk aj=true:=by decide +kernel
lemma tM:Y cs aj 10 [4032,cv,cf,ci,ch,cc]:=b3 (I (I k9)) (E Oe a4) dJ
lemma dK:a5 cs de dg cb du 0x8629649248a2 10 [63,4032,cv,cf,ci,ch,cc] Hl ah=true:=by decide +kernel
lemma tN:Y cs ah 10 [63,4032,cv,cf,ci,ch,cc]:=b3 (G (I k9)) (E (Z 4087 B9) (E (Z 4087 p3) (E (Z 4087 G5) (E (Z 4087 O1) (E (Z 4087 q0) (E x9 (E (Z 4087 r7) (E Oa a4)))))))) dK
lemma tO:a6 216372 4:=a8 (U (H (H (H c4))) (a2 M4))
lemma tP:a6 851968050 5:=a8 (U (F (H (H c4))) (a2 y0))
lemma tQ:a6 647651328 3:=a8 (U (I (H (H c4))) (a2 W1))
abbrev Xu:=f9 cs de Hm X
abbrev Yb:=n9 cs de dg cb ec
abbrev T5:=j1 cb ec wq 10 [63,4032,cv,cp,cf,ci,ch,cc] cs Xu
abbrev S9:=T5.flatMap (fun s=>j2 cs cb ec 9 (true,s))
abbrev S5:=u6 cs de dg cb ec 9
set_option maxHeartbeats 0 in
lemma Wm:(S9.take 61).all (S5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wn:(S9.drop 61).all (S5)=true:=by decide +kernel
lemma Xn:S9.all (S5)=true:=w1 Wm Wn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dL:T5.all (Yb 10)=true:=w3 cs de dg cb ec 7 T5 (by decide +kernel) Xn
lemma tR:Y cs X 10 [63,4032,cv,cp,cf,ci,ch,cc]:=b3 (H (G k9)) (E (a2 r7) (E (a2 p3) (E (a2 B9) (E (a2 G5) (E (a2 V2) (E (a2 O1) (E (a2 Ny) (E (a2 J0) (E (a2 tO) (E (a2 G8) (E (a2 tP) (E (a2 tQ) (E (a2 Nw) (E (a2 Ob) a4)))))))))))))) dL
lemma tS:Y cs X 10 [63,4032,cv,cf,ci,ch,cc]:=b5 cp (H (F (G b6))) tN (b4 (G (H (H c4))) tR)
lemma tT:Y cs X 10 [4032,cv,cf,ci,ch,cc]:=b5 63 (I (F (G b6))) tM (b4 (H (F (H c4))) tS)
lemma tU:Y cs X 10 [cv,cf,ci,ch,cc]:=b5 4032 (H (I (G b6))) tL (b4 (F (F (H c4))) tT)
lemma tV:Y cs X 10 [cf,ci,ch,cc]:=b5 cv (G (H (H c1))) tK (b4 (I (F (H c4))) tU)
lemma tW:Y cs X 10 [cf,ci,cc]:=b5 ch (H (G (G b6))) sQ (b4 (G (F (H c4))) tV)
lemma tX:Y cs X 10 [ci,cc]:=b5 cf (I (G (G b6))) sN (b4 (H (I (H c4))) tW)
lemma tY:Y cs X 10 [cc]:=b5 ci (I (H (G b6))) sF (b4 (F (I (H c4))) tX)
lemma tZ:Y cs X 10 []:=b5 cc (I (I (H c4))) rF (b4 (G (I (F c7))) tY)
lemma X4:a6 cs 10:=a8 (g5 tZ)
lemma X5:a6 pk 10:=a8 (U (G (I (H c4))) (a2 X4))
lemma X6:a6 rb 9:=a8 (U (H (G (H c4))) (a2 N3))
lemma dM:a5 dm gl ig cg 32 32 9 [] Hn aN=true:=by decide +kernel
lemma uA:Y dm aN 9 []:=b3 (F (G k9)) (E Kv a4) dM
lemma dN:a5 dm gl ig cg 32 33 9 [cm] Ho bt=true:=by decide +kernel
lemma uB:Y dm bt 9 [cm]:=b3 (I (G k9)) (E Ku a4) dN
lemma dO:a5 dm gl ig cg 32 33 9 [cf,cm] Hp aF=true:=by decide +kernel
lemma uC:Y dm aF 9 [cf,cm]:=b3 (G (G k9)) (E U4 a4) dO
lemma dP:a5 wi 137363456 67109632 511 0 0 3 [] Hq ay=true:=by decide +kernel
lemma uD:V wi ay 3:=c3 (H (H j4)) a4 dP
lemma Og:V ln ah 4:=U (F (G (H c4))) J2
lemma dQ:a5 jn ur uz eb eh 0x8638e3923 8 [] Hr ay=true:=by decide +kernel
lemma uE:V jn ay 8:=c3 (F (H j4)) (E (a1 (G (F (H a7))) x9) (E uD (E (a1 (I (F (H a7))) y4) (E (a1 (G (F (H a7))) F8) (E (a1 (G (F (H a7))) Og) (E (a1 (G (F (H a7))) V1) a4)))))) dQ
lemma dR:a5 dm gl ig cg 32 32 9 [cd,cf,cm] Hs ay=true:=by decide +kernel
lemma uF:Y dm ay 9 [cd,cf,cm]:=b3 (I (H j4)) (E uE a4) dR
set_option maxHeartbeats 0 in
lemma dS:a5 dm gl ig cg dt 0x229249238e4 9 [cd,cf,ci,cm] Ht ah=true:=by decide +kernel
lemma uG:Y dm ah 9 [cd,cf,ci,cm]:=b3 (G (H j4)) (E x5 (E (Z 4087 O0) (E (Z 4087 y5) (E v6 (E x9 (E Og (E V1 a4))))))) dS
lemma uH:Y dm ah 9 [cd,cf,cm]:=b5 ci (F (H (I b6))) uF (b4 (I (G (H c4))) uG)
lemma uI:Y dm ah 9 [cf,cm]:=b5 cd (H (H (I a7))) uC (b4 (G (G (H c4))) uH)
lemma uJ:Y dm ah 9 [cm]:=b5 cf (I (G (F a7))) uB (b4 (F (H (F c2))) uI)
lemma uK:Y dm ah 9 []:=b5 cm (H (G (F a7))) uA (b4 (G (H (F c2))) uJ)
lemma X7:V dm ah 9:=g5 uK
lemma Oh:V mi au 9:=U (H (H (F c4))) X7
lemma uL:V mi ar 9:=U (F (H (F c4))) Oh
lemma uM:V nr ar 6:=U (I (H (F c4))) g9
lemma uN:V kc ar 9:=U (G (H (F c4))) N2
abbrev Cl:=f9 b2 ek Hu ar
abbrev Yc:=n9 b2 ek fh cj du
abbrev gA:List e6:=[⟨0,Nat.sub 0x9279248e4924 (d3 Cl),Cl⟩]
lemma dT:gA.all (Yc 14)=true:=by decide +kernel
lemma uO:Y b2 ar 14 ar:=D8 (H (F j4)) (E N2 (E (Z 4079 X0) (E (Z 4079 V4) (E (Z 4079 X5) (E (Z 4079 X6) (E uL (E uM (E uN a4)))))))) dT
lemma Oi:a6 ti 9:=a8 (U (H (F (F c4))) (a2 X0))
lemma uQ:V 46903593664 ah 9:=U (F (F (F c4))) X7
lemma X8:a6 ve 6:=a8 (U (I (F (F c4))) (a2 X1))
lemma Oj:a6 tw 6:=a8 (U (G (F (F c4))) (a2 X8))
abbrev Cm:=f9 b2 ek Hv ah
abbrev Yd:=n9 b2 ek fh cj cx
abbrev gB:List e6:=[⟨0,Nat.sub 0x279e49e3924925965 (d3 Cm),Cm⟩]
lemma dU:gB.all (Yd 14)=true:=by decide +kernel
lemma uR:Y b2 ah 14 ah:=D8 (F (F j4)) (E C0 (E C2 (E (Z 4087 v8) (E (Z 4087 Oi) (E X7 (E Nt (E (Z 4087 X4) (E g9 (E uQ (E (Z 4087 Oj) (E (Z 4087 Nu) a4))))))))))) dU
lemma N4:a6 jl 7:=a8 (U (H (I (F c4))) (a2 G3))
lemma X9:a6 im 8:=a8 (U (F (I (F c4))) (a2 I3))
lemma N5:a6 ft 5:=a8 (U (I (I (F c4))) (a2 v9))
lemma Y0:V pu ao 7:=U (G (I (F c4))) y7
lemma dV:a5 fa nz nh cb di 0x229208628e4862 10 [] Hw bh=true:=by decide +kernel
lemma uS:Y fa bh 10 []:=b3 (I (F j4)) (E (Z 3999 G3) (E (Z 3999 v8) (E (Z 3999 O6) (E (a1 (H (G (F c4))) x4) (E (Z 3999 N4) (E (Z 3999 X9) (E (a1 (H (G (F c4))) M6) (E (Z 3999 N5) (E (a1 (G (I (F d0))) Y0) a4))))))))) dV
lemma dW:a5 fa nz nh cb du 0x9208628e4862 10 [cd] Hx an=true:=by decide +kernel
lemma uT:Y fa an 10 [cd]:=b3 (G (F j4)) (E (Z 4063 G3) (E (Z 4063 v8) (E (Z 4063 O6) (E x4 (E (Z 4063 N4) (E (Z 4063 X9) (E M6 (E (Z 4063 N5) a4)))))))) dW
lemma uU:Y fa an 10 []:=b5 cd (G (H (H b9))) uS (b4 (F (H (I a7))) uT)
lemma Y1:V fa an 10:=g5 uU
lemma uV:V lu ap 10:=U (F (G (F c4))) Y1
lemma dX:a5 cu dl dk cl 32 32 11 [] Hy ap=true:=by decide +kernel
lemma uW:Y cu ap 11 []:=b3 (H (I j4)) (E uV a4) dX
lemma dY:a5 cu dl dk cl 32 32 11 [cc] Hz bh=true:=by decide +kernel
lemma uX:Y cu bh 11 [cc]:=b3 (F (I j4)) (E (a1 (H (G (F c4))) Y1) a4) dY
lemma Ok:a6 so 5:=a8 (U (I (G (F c4))) (a2 r9))
lemma Y2:a6 pt 6:=a8 (U (G (G (F c4))) (a2 Lz))
lemma dZ:a5 ts 10747904163 35434269256 cn er 0x860862 8 [] Ia ao=true:=by decide +kernel
lemma uY:V ts ao 8:=c3 (I (I j4)) (E (Z 4031 Ok) (E (Z 4031 Y2) (E Y0 (E (Z 4031 Oj) a4)))) dZ
lemma Ol:a6 ua 6:=a8 (U (H (H (I c4))) (a2 X1))
lemma eA:a5 pd gm 52614282816 db er 0x8a28a2 9 [] Ib al=true:=by decide +kernel
lemma Om:V pd al 9:=c3 (G (I j4)) (E (Z 4093 Y2) (E W2 (E C7 (E (Z 4093 Ol) a4)))) eA
lemma uZ:V 61218463353 ao 9:=U (F (H (I c4))) Om
lemma Y3:a6 jk 8:=a8 (U (I (H (I c4))) (a2 I3))
lemma eB:a5 cu dl dk cl eh 0x8a1862962 11 [ck,cc] Ic az=true:=by decide +kernel
lemma vA:Y cu az 11 [ck,cc]:=b3 (H (G j4)) (E (Z 4029 I3) (E (Z 4029 r9) (E (a1 (H (F (F c1))) uY) (E (a1 (H (F (F c1))) uZ) (E (a1 (G (H (F c1))) Om) (E (Z 4029 Y3) a4)))))) eB
lemma eC:a5 mv 26230784 vr js 32 32 8 [] Id be=true:=by decide +kernel
lemma vB:V mv be 8:=c3 (F (G j4)) (E Nj a4) eC
lemma vC:V 26850100825 bx 8:=U (G (H (I c4))) vB
lemma eD:a5 cu dl dk cl 32 34 11 [4032,ck,cc] Ie bx=true:=by decide +kernel
lemma vD:Y cu bx 11 [4032,ck,cc]:=b3 (I (G j4)) (E vC a4) eD
lemma eE:a5 cu dl dk cl 32 33 11 [63,4032,ck,cc] If aF=true:=by decide +kernel
lemma vE:Y cu aF 11 [63,4032,ck,cc]:=b3 (G (G j4)) (E (a1 (G (F (F a7))) G9) a4) eE
lemma On:V jk au 9:=U (H (F (I c4))) G9
lemma eF:a5 cu dl dk cl 32 33 11 [63,4032,cp,ck,cc] Ig br=true:=by decide +kernel
lemma vF:Y cu br 11 [63,4032,cp,ck,cc]:=b3 (H (H j5)) (E (a1 (F (F (I c4))) On) a4) eF
lemma vG:a6 rj 8:=a8 (U (I (F (I c4))) (a2 I3))
lemma vH:a6 ko 6:=a8 (U (G (F (I c4))) (a2 Y2))
lemma eG:a5 cu dl dk cl du 0x9228e4925922 11 [63,4032,cv,cp,ck,cc] Ih ao=true:=by decide +kernel
lemma vI:Y cu ao 11 [63,4032,cv,cp,ck,cc]:=b3 (F (H j5)) (E (Z 4031 X9) (E (Z 4031 Ol) (E (Z 4031 Ok) (E M9 (E W7 (E Y0 (E (Z 4031 vG) (E (Z 4031 vH) a4)))))))) eG
lemma vJ:Y cu ao 11 [63,4032,cp,ck,cc]:=b5 cv (F (F (I c9))) vF (b4 (H (I (I c4))) vI)
lemma vK:Y cu ao 11 [63,4032,ck,cc]:=b5 cp (G (H (I c9))) vE (b4 (F (I (I c4))) vJ)
lemma vL:Y cu ao 11 [4032,ck,cc]:=b5 63 (I (I (I c4))) vD (b4 (G (I (I c4))) vK)
lemma vM:Y cu ao 11 [ck,cc]:=b5 4032 (F (H (I c9))) vA (b4 (H (G (I c4))) vL)
lemma vN:Y cu ao 11 [cc]:=b5 ck (F (G (I c4))) uX (b4 (I (G (I c4))) vM)
lemma Oo:V rj aw 9:=U (G (G (I c4))) W0
lemma eH:a5 cu dl dk cl 2080 2146 11 [cd,cc] Ii aw=true:=by decide +kernel
lemma vO:Y cu aw 11 [cd,cc]:=b3 (I (H j5)) (E Ls (E Oo a4)) eH
lemma eI:a5 cu dl dk cl 2080 2146 11 [cd,cm,cc] Ij ak=true:=by decide +kernel
lemma vQ:Y cu ak 11 [cd,cm,cc]:=b3 (G (H j5)) (E V9 (E Ns a4)) eI
lemma vR:V ld aq 9:=U (H (H (G c4))) Oo
lemma eJ:a5 cu dl dk cl 2080 2145 11 [cd,cf,cm,cc] Ik aq=true:=by decide +kernel
lemma vS:Y cu aq 11 [cd,cf,cm,cc]:=b3 (H (F j5)) (E vR (E W0 a4)) eJ
lemma eK:a5 cu dl dk cl 32 32 11 [cd,cf,cm,ch,cc] Il an=true:=by decide +kernel
lemma vT:Y cu an 11 [cd,cf,cm,ch,cc]:=b3 (F (F j5)) (E Y1 a4) eK
lemma eL:a5 cu dl dk cl 32 33 11 [ck,cd,cf,cm,ch,cc] Im au=true:=by decide +kernel
lemma vU:Y cu au 11 [ck,cd,cf,cm,ch,cc]:=b3 (I (F j5)) (E On a4) eL
lemma Op:a6 11184810 7:=a8 (U (F (H (G c4))) (a2 B9))
lemma I6:a6 iq 5:=a8 (U (I (H (G c4))) (a2 B3))
lemma Oq:a6 13110450 5:=a8 (U (G (H (G c4))) (a2 y8))
lemma Os:a6 gx 5:=a8 (U (H (F (G c4))) (a2 M0))
lemma Y4:a6 pl 7:=a8 (U (F (F (G c4))) (a2 p3))
lemma N6:a6 fv 8:=a8 (U (I (F (G c4))) (a2 Y3))
lemma Ot:a6 tg 8:=a8 (U (G (F (G c4))) (a2 N6))
lemma eM:a5 cu dl dk cl dv s4 11 [cv,ck,cd,cf,cm,ch,cc] In ah=true:=by decide +kernel
lemma vV:Y cu ah 11 [cv,ck,cd,cf,cm,ch,cc]:=b3 (G (F j5)) (E (Z 4087 N4) (E (Z 4087 Op) (E (Z 4087 p3) (E (Z 4087 v8) (E (Z 4087 N0) (E (Z 4087 v7) (E (Z 4087 I6) (E (Z 4087 y3) (E (Z 4087 Oq) (E (Z 4087 X2) (E (Z 4087 q0) (E (Z 4087 y2) (E (Z 4087 N5) (E (Z 4087 Os) (E (Z 4087 Y4) (E (Z 4087 X8) (E (Z 4087 Ot) (E (Z 4087 N6) (E G9 a4))))))))))))))))))) eM
set_option maxHeartbeats 0 in
lemma eN:a5 cu dl dk cl uu ut 11 [cv,cp,ck,cd,cf,cm,ch,cc] Io X=true:=by decide +kernel
lemma vW:Y cu X 11 [cv,cp,ck,cd,cf,cm,ch,cc]:=b3 (H (I j5)) (E (a2 N4) (E (a2 Op) (E (a2 p3) (E (a2 v8) (E (a2 N0) (E (a2 v7) (E (a2 I6) (E (a2 y3) (E (a2 Oq) (E (a2 X2) (E (a2 q0) (E (a2 y2) (E (a2 N5) (E (a2 Os) (E (a2 Y4) (E (a2 X8) (E (a2 Ot) (E (a2 N6) a4)))))))))))))))))) eN
lemma vX:Y cu X 11 [cv,ck,cd,cf,cm,ch,cc]:=b5 cp (H (F (G b6))) vV (b4 (H (I (G c4))) vW)
lemma vY:Y cu X 11 [ck,cd,cf,cm,ch,cc]:=b5 cv (G (H (H c1))) vU (b4 (F (I (G c4))) vX)
lemma vZ:Y cu X 11 [cd,cf,cm,ch,cc]:=b5 ck (F (H (H c1))) vT (b4 (I (I (G c4))) vY)
lemma wB:Y cu X 11 [cd,cf,cm,cc]:=b5 ch (H (G (G b6))) vS (b4 (G (I (G c4))) vZ)
lemma wC:Y cu X 11 [cd,cm,cc]:=b5 cf (I (G (G b6))) vQ (b4 (H (G (G c4))) wB)
lemma wD:Y cu X 11 [cd,cc]:=b5 cm (F (G (G c4))) vO (b4 (I (G (G c4))) wC)
lemma wE:Y cu X 11 [cc]:=b5 cd (G (G (G b6))) vN (b4 (G (G (G c4))) wD)
lemma wF:Y cu X 11 []:=b5 cc (I (I (H c4))) uW (b4 (G (I (F c7))) wE)
lemma Ou:a6 cu 11:=a8 (g5 wF)
lemma Y5:a6 pc 11:=a8 (U (H (H (H c5))) (a2 Ou))
lemma wG:V nv au 8:=U (F (H (H c5))) C2
abbrev Cn:=f9 b2 ek Ip au
abbrev Ye:=n9 b2 ek fh cj cx
abbrev gC:List e6:=[⟨0,Nat.sub 0x249a58a3925964924 (d3 Cn),Cn⟩]
lemma eO:gC.all (Ye 14)=true:=by decide +kernel
lemma wH:Y b2 au 14 au:=D8 (F (I j5)) (E (Z 4091 N3) (E W9 (E (Z 4091 X6) (E (Z 4091 v8) (E (Z 4091 Mh) (E Of (E (Z 4091 X5) (E (Z 4091 Y5) (E wG (E Md (E Oh a4))))))))))) eO
lemma eP:a5 tn 10899996800 40366914368 pb 32 32 12 [] Iq al=true:=by decide +kernel
lemma wI:V tn al 12:=c3 (I (I j5)) (E Nn a4) eP
lemma wJ:Y b2 al 14 al:=d9 d8 e0 (I (H (H c5))) wI
lemma wK:Y b2 aj 14 aj:=d9 d8 e0 (G (H (H c5))) W4
lemma Y6:a6 kk 5:=a8 (U (H (F (H c5))) (a2 y5))
lemma Y7:a6 pv 5:=a8 (U (F (F (H c5))) (a2 o3))
lemma Y8:a6 vd 5:=a8 (U (I (F (H c5))) (a2 o3))
lemma Y9:a6 wv 4:=a8 (U (G (F (H c5))) (a2 I5))
lemma Z0:a6 jq 5:=a8 (U (H (I (H c5))) (a2 M3))
lemma Z1:a6 vc 6:=a8 (U (F (I (H c5))) (a2 X3))
lemma wL:V mb ak 7:=U (I (I (H c5))) F7
lemma eQ:a5 fr ob np dy da 0x8218628a28e38a28a2 8 [] Ir ak=true:=by decide +kernel
lemma wM:Y fr ak 8 []:=b3 (G (I j5)) (E (Z 3967 o3) (E (Z 3967 Y6) (E (Z 3967 Y7) (E (Z 3967 Y8) (E (Z 3967 Y9) (E (Z 3967 I5) (E (Z 3967 B3) (E (Z 3967 I6) (E (Z 3967 Z0) (E (Z 3967 Z1) (E (Z 3967 I4) (E wL a4)))))))))))) eQ
lemma wN:V kk an 6:=U (G (I (H c5))) r6
lemma eR:a5 fr ob np dy da 0x8618628a28e38a28a2 8 [cf] Is an=true:=by decide +kernel
lemma wO:Y fr an 8 [cf]:=b3 (H (G j5)) (E (Z 4063 o3) (E (Z 4063 Y6) (E (Z 4063 Y7) (E (Z 4063 Y8) (E (Z 4063 Y9) (E (Z 4063 I5) (E (Z 4063 B3) (E (Z 4063 I6) (E (Z 4063 Z0) (E (Z 4063 Z1) (E (Z 4063 I4) (E wN a4)))))))))))) eR
lemma eS:a5 fr ob np dy dr wz 8 [ck,cf] It X=true:=by decide +kernel
lemma wP:Y fr X 8 [ck,cf]:=b3 (F (G j5)) (E (a2 o3) (E (a2 Y6) (E (a2 Y7) (E (a2 Y8) (E (a2 Y9) (E (a2 I5) (E (a2 B3) (E (a2 I6) (E (a2 Z0) (E (a2 Z1) (E (a2 I4) (E (a2 Ov) (E (a2 Lq) a4))))))))))))) eS
lemma wQ:Y fr X 8 [cf]:=b5 ck (F (H (H c1))) wO (b4 (H (G (H c5))) wP)
lemma wR:Y fr X 8 []:=b5 cf (I (G (G b6))) wM (b4 (F (G (H c5))) wQ)
lemma Ow:a6 fr 8:=a8 (g5 wR)
lemma wS:a6 903303221 8:=a8 (U (I (G (H c5))) (a2 Ow))
lemma eT:a5 ct dw dn cg cx 0x238e18638a28a28a2 8 [] Iu ah=true:=by decide +kernel
lemma wT:Y ct ah 8 []:=b3 (I (G j5)) (E (Z 4087 C3) (E (Z 4087 C4) (E (Z 4087 t0) (E (Z 4087 v9) (E (Z 4087 p9) (E (Z 4087 x8) (E (Z 4087 C5) (E (Z 4087 v4) (E (Z 4087 I7) (E F9 (E D1 a4))))))))))) eT
lemma eU:a5 ct dw dn cg dd 0x8218638a28a28a2 8 [cp] Iv ai=true:=by decide +kernel
lemma wU:Y ct ai 8 [cp]:=b3 (G (G j5)) (E (Z 3839 C3) (E (Z 3839 C4) (E (Z 3839 t0) (E (Z 3839 v9) (E (Z 3839 p9) (E (Z 3839 x8) (E (Z 3839 C5) (E (Z 3839 v4) (E (Z 3839 I7) (E F7 a4)))))))))) eU
lemma wV:V ga ao 4:=U (G (G (H c5))) Z8
lemma eV:a5 ct dw dn cg da 0x8e18618638a28a28a2 8 [cp,ci] Iw ao=true:=by decide +kernel
lemma wW:Y ct ao 8 [cp,ci]:=b3 (H (H j6)) (E (Z 4031 C3) (E (Z 4031 C4) (E (Z 4031 t0) (E (Z 4031 v9) (E (Z 4031 p9) (E (Z 4031 x8) (E (Z 4031 C5) (E (Z 4031 v4) (E (Z 4031 I7) (E (Z 4031 Z2) (E W7 (E wV a4)))))))))))) eV
lemma eW:a5 ct dw dn cg dd 0x8618638a28a28a2 8 [cp,cd,ci] Ix X=true:=by decide +kernel
lemma wX:Y ct X 8 [cp,cd,ci]:=b3 (F (H j6)) (E (a2 C3) (E (a2 C4) (E (a2 t0) (E (a2 v9) (E (a2 p9) (E (a2 x8) (E (a2 C5) (E (a2 v4) (E (a2 I7) (E (a2 Z2) a4)))))))))) eW
lemma wY:Y ct X 8 [cp,ci]:=b5 cd (G (G (G b6))) wW (b4 (H (H (F c5))) wX)
lemma wZ:Y ct X 8 [cp]:=b5 ci (I (H (G b6))) wU (b4 (F (H (F c5))) wY)
lemma xA:Y ct X 8 []:=b5 cp (H (F (G b6))) wT (b4 (I (H (F c5))) wZ)
lemma Ox:a6 ct 8:=a8 (g5 xA)
lemma xB:a6 md 8:=a8 (U (G (H (F c5))) (a2 N0))
lemma xC:V cq ao 9:=U (H (F (F c5))) G0
lemma xD:Y cq ao 9 []:=l9 [] xC
lemma xE:Y cq ai 9 [cd]:=l9 [cd] U5
lemma Oy:V ul aj 8:=U (F (F (F c5))) C0
lemma eX:a5 cq ew fo cg 32 32 9 [] Iy aj=true:=by decide +kernel
lemma xF:V cq aj 9:=c3 (I (H j6)) (E Oy a4) eX
lemma xG:V cq aw 9:=U (I (F (F c5))) xF
lemma xH:Y cq aw 9 [cd,ci]:=l9 [cd,ci] xG
lemma xI:V cq ak 9:=U (G (F (F c5))) U5
lemma xJ:Y cq ak 9 [cd,ci,cm]:=l9 [cd,ci,cm] xI
lemma xK:V cq ar 9:=U (H (I (F c5))) G0
lemma xL:Y cq ar 9 [cd,cf,ci,cm]:=l9 [cd,cf,ci,cm] xK
lemma xM:V cq an 9:=U (F (I (F c5))) G0
lemma xN:Y cq an 9 [ce,cd,cf,ci,cm]:=l9 [ce,cd,cf,ci,cm] xM
lemma xO:Y cq ah 9 [ce,ck,cd,cf,ci,cm]:=l9 [ce,ck,cd,cf,ci,cm] G0
lemma eY:a5 cq ew fo cg 32 32 9 [cp,ce,ck,cd,cf,ci,cm] Iz aj=true:=by decide +kernel
lemma xP:Y cq aj 9 [cp,ce,ck,cd,cf,ci,cm]:=b3 (G (H j6)) (E Oy a4) eY
lemma xQ:a6 11995709451 5:=a8 (U (I (I (F c5))) (a2 M3))
abbrev Xv:=f9 cq ew Ja X
abbrev Yf:=n9 cq ew fo cg di
abbrev T6:=j1 cg di 0x238e38e38e38e3 9 [63,cp,ce,ck,cd,cf,ci,cm] cq Xv
abbrev T0:=T6.flatMap (fun s=>j2 cq cg di 8 (true,s))
abbrev S6:=u6 cq ew fo cg di 8
set_option maxHeartbeats 0 in
lemma Wo:(T0.take 55).all (S6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wp:(T0.drop 55).all (S6)=true:=by decide +kernel
lemma Xo:T0.all (S6)=true:=w1 Wo Wp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eZ:T6.all (Yf 9)=true:=w3 cq ew fo cg di 6 T6 (by decide +kernel) Xo
lemma xR:Y cq X 9 [63,cp,ce,ck,cd,cf,ci,cm]:=b3 (H (F j6)) (E (a2 v9) (E (a2 C3) (E (a2 p9) (E (a2 B3) (E (a2 Ah) (E (a2 xQ) (E (a2 Qh) (E (a2 O6) (E (a2 U6) a4))))))))) eZ
lemma xS:Y cq X 9 [cp,ce,ck,cd,cf,ci,cm]:=b5 63 (I (F (G b6))) xP (b4 (G (I (F c5))) xR)
lemma xT:Y cq X 9 [ce,ck,cd,cf,ci,cm]:=b5 cp (H (F (G b6))) xO (b4 (H (G (F c5))) xS)
lemma xU:Y cq X 9 [ce,cd,cf,ci,cm]:=b5 ck (F (H (H c1))) xN (b4 (F (G (F c5))) xT)
lemma xV:Y cq X 9 [cd,cf,ci,cm]:=b5 ce (I (I (G b6))) xL (b4 (I (G (F c5))) xU)
lemma xW:Y cq X 9 [cd,ci,cm]:=b5 cf (I (G (G b6))) xJ (b4 (G (G (F c5))) xV)
lemma xX:Y cq X 9 [cd,ci]:=b5 cm (F (G (G c4))) xH (b4 (H (H (I c5))) xW)
lemma xY:Y cq X 9 [cd]:=b5 ci (I (H (G b6))) xE (b4 (F (H (I c5))) xX)
lemma xZ:Y cq X 9 []:=b5 cd (G (G (G b6))) xD (b4 (F (H (I a7))) xY)
lemma Oz:a6 cq 9:=a8 (g5 xZ)
lemma fA:a5 cy fm fw cw 2080 2080 10 [] Jb X=true:=by decide +kernel
lemma yA:Y cy X 10 []:=b3 (F (F j6)) (E (a2 Lp) (E (a2 Oz) a4)) fA
lemma yB:a6 cy 10:=a8 (g5 yA)
lemma yC:a6 46903590955 9:=a8 (U (I (H (I c5))) (a2 Oz))
lemma Pa:V tm ar 4:=U (G (H (I c5))) q1
lemma Pb:V vo ar 4:=U (H (F (I c5))) s0
lemma yD:V 352407552 au 4:=U (F (F (I c5))) s1
lemma fB:a5 vk 285294592 604118336 js 32 33 6 [] Jc au=true:=by decide +kernel
lemma yE:V vk au 6:=c3 (I (F j6)) (E yD a4) fB
lemma Pc:V th ar 6:=U (I (F (I c5))) yE
lemma N7:a6 jh 8:=a8 (U (G (F (I c5))) (a2 C8))
lemma N8:a6 lm 5:=a8 (U (H (I (I c5))) (a2 o3))
lemma Pd:V ml an 7:=U (F (I (I c5))) y7
lemma Z3:V ix ap 7:=U (I (I (I c5))) Pd
lemma Pe:V kb ap 7:=U (G (I (I c5))) Z3
lemma fC:a5 co dh dc cb da 0x8a28e4821863965964 10 [] Jd bu=true:=by decide +kernel
lemma yF:Y co bu 10 []:=b3 (G (F j6)) (E (Z 2031 G8) (E (a1 (H (G (I c5))) Pa) (E (a1 (H (G (I c5))) D7) (E (a1 (H (G (I c5))) Pb) (E (a1 (H (G (I c5))) Pc) (E (Z 2031 N7) (E (Z 2031 C8) (E (a1 (H (G (I c5))) N2) (E (Z 2031 N8) (E (a1 (F (G (F c2))) W5) (E (a1 (F (G (F c2))) Z3) (E (a1 (F (G (F c2))) Pe) a4)))))))))))) fC
lemma fD:a5 co dh dc cb di 0x24821863965964 10 [cc] Je ar=true:=by decide +kernel
lemma yG:Y co ar 10 [cc]:=b3 (H (I j6)) (E (Z 4079 G8) (E Pa (E D7 (E Pb (E Pc (E (Z 4079 N7) (E (Z 4079 C8) (E N2 (E (Z 4079 N8) a4))))))))) fD
lemma yH:Y co ar 10 []:=b5 cc (F (G (I c5))) yF (b4 (G (I (F c7))) yG)
lemma yI:a6 lx 6:=a8 (U (I (G (I c5))) (a2 Mb))
set_option maxHeartbeats 0 in
lemma fE:a5 kg 10749001856 38655372032 cn ii 0x258a28e2 9 [] Jf bp=true:=by decide +kernel
lemma yJ:V kg bp 9:=c3 (F (I j6)) (E (a1 (G (G (I c5))) r6) (E (Z 2045 v7) (E (Z 2045 yI) (E (a1 (G (G (I c5))) W2) (E (Z 2045 Me) a4))))) fE
lemma yK:V jh bR 9:=U (H (H (G c5))) yJ
lemma fF:a5 co dh dc cb 32 32 10 [ce] Jg bR=true:=by decide +kernel
lemma yL:Y co bR 10 [ce]:=b3 (I (I j6)) (E yK a4) fF
lemma yM:V 352408917 ax 8:=U (F (H (G c5))) P2
lemma fG:a5 vj 285294629 604118352 cg 32 32 9 [] Jh ax=true:=by decide +kernel
lemma yN:V vj ax 9:=c3 (G (I j6)) (E yM a4) fG
lemma yO:V 57797726261 bh 9:=U (I (H (G c5))) yN
lemma fH:a5 co dh dc cb 32 32 10 [ce,cc] Ji bh=true:=by decide +kernel
lemma yP:Y co bh 10 [ce,cc]:=b3 (H (G j6)) (E yO a4) fH
lemma yQ:V gi bo 8:=U (G (H (G c5))) P2
lemma fI:a5 co dh dc cb 32 33 10 [ce,cd,cc] Jj bo=true:=by decide +kernel
lemma yR:Y co bo 10 [ce,cd,cc]:=b3 (F (G j6)) (E yQ a4) fI
lemma fJ:a5 co dh dc cb 32 32 10 [ce,cd,ci,cc] Jk bw=true:=by decide +kernel
lemma yS:Y co bw 10 [ce,cd,ci,cc]:=b3 (I (G j6)) (E (a1 (G (G (H c2))) W6) a4) fJ
lemma yT:V gi bc 8:=U (H (F (G c5))) P2
lemma fK:a5 co dh dc cb 32 33 10 [ce,cd,ci,cm,cc] Jl bc=true:=by decide +kernel
lemma yU:Y co bc 10 [ce,cd,ci,cm,cc]:=b3 (G (G j6)) (E yT a4) fK
set_option maxHeartbeats 0 in
lemma fL:a5 co dh dc cb dt 0x23962924861 10 [ce,cd,ci,cm,ch,cc] Jm an=true:=by decide +kernel
lemma yV:Y co an 10 [ce,cd,ci,cm,ch,cc]:=b3 (m6 (H p8)) (E (Z 4063 N7) (E (Z 4063 C8) (E (Z 4063 x8) (E (Z 4063 M0) (E Pd (E (Z 4063 B4) (E (Z 4063 U1) a4))))))) fL
lemma yW:Y co an 10 [ce,cd,ci,cm,cc]:=b5 ch (F (F (H b9))) yU (b4 (F (F (G c5))) yV)
lemma yX:Y co an 10 [ce,cd,ci,cc]:=b5 cm (I (H (F c2))) yS (b4 (I (F (G c5))) yW)
lemma yY:Y co an 10 [ce,cd,cc]:=b5 ci (F (H (H b9))) yR (b4 (G (F (G c5))) yX)
lemma yZ:Y co an 10 [ce,cc]:=b5 cd (G (H (H b9))) yP (b4 (H (I (G c5))) yY)
lemma zA:Y co an 10 [ce]:=b5 cc (F (I (G c5))) yL (b4 (I (I (G c5))) yZ)
lemma zB:V ml aj 8:=U (G (I (G c5))) M2
lemma zC:V ix aj 8:=U (H (G (G c5))) H7
lemma fM:a5 co dh dc cb 2080 2145 10 [ce,ck] Jn aj=true:=by decide +kernel
lemma zD:Y co aj 10 [ce,ck]:=b3 (m7 (H p8)) (E zB (E zC a4)) fM
lemma zE:V gx ap 6:=U (F (G (G c5))) B5
lemma zF:V 229432 ap 4:=U (I (G (G c5))) J2
lemma fN:a5 co dh dc cb eh 0x8a28e58e4 10 [63,ce,ck] Jo ap=true:=by decide +kernel
lemma zG:Y co ap 10 [63,ce,ck]:=b3 (m6 (F p8)) (E (Z 2047 N8) (E zE (E zF (E W5 (E Z3 (E Pe a4)))))) fN
lemma fO:a5 co dh dc cb 32 32 10 [63,ce,ck,cc] Jp au=true:=by decide +kernel
lemma zH:Y co au 10 [63,ce,ck,cc]:=b3 (m6 (m7 (F p8))) (E W9 a4) fO
lemma Pf:V eo ao 9:=U (G (G (G c5))) Kt
lemma fP:a5 co dh dc cb 32 32 10 [63,cv,ce,ck,cc] Jq ao=true:=by decide +kernel
lemma zI:Y co ao 10 [63,cv,ce,ck,cc]:=b3 (m7 (m7 (F p8))) (E Pf a4) fP
lemma zJ:V eo ai 9:=U (m6 (H l8)) Pf
lemma fQ:a5 co dh dc cb 32 32 10 [63,cv,ce,ck,cd,cc] Jr ai=true:=by decide +kernel
lemma zK:Y co ai 10 [63,cv,ce,ck,cd,cc]:=b3 (m6 (I p8)) (E zJ a4) fQ
lemma fR:a5 co dh dc cb 32 33 10 [63,cv,ce,ck,cd,ci,cc] Js aq=true:=by decide +kernel
lemma zL:Y co aq 10 [63,cv,ce,ck,cd,ci,cc]:=b3 (m7 (I p8)) (E Li a4) fR
lemma fS:a5 co dh dc cb 32 32 10 [63,cv,ce,ck,cd,ci,ch,cc] Jt aw=true:=by decide +kernel
lemma zM:Y co aw 10 [63,cv,ce,ck,cd,ci,ch,cc]:=b3 (m6 (G p8)) (E W6 a4) fS
lemma zN:a6 688033833 5:=a8 (U (m6 (m7 (H l8))) (a2 y0))
lemma zO:a6 nx 5:=a8 (U (m7 (m7 (H l8))) (a2 o3))
lemma zP:a6 eo 8:=a8 (U (H (F l8)) (a2 Ox))
abbrev Xw:=f9 co dh Ju X
abbrev Yg:=n9 co dh dc cb ee
abbrev T7:=j1 cb ee uw 10 [63,cv,ce,ck,cd,ci,cm,ch,cc] co Xw
abbrev B2:=T7.flatMap (fun s=>j2 co cb ee 9 (true,s))
abbrev A7:=u6 co dh dc cb ee 9
set_option maxHeartbeats 0 in
lemma Wq:(B2.take 10).all (A7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wr:((B2.drop 10).take 14).all (A7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ws:((B2.drop 24).take 1).all (A7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wt:((B2.drop 25).take 19).all (A7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wu:(B2.drop 44).all (A7)=true:=by decide +kernel
lemma Xp:B2.all (A7)=true:=w1 Wq (h5 Wr (h5 Ws (h5 Wt Wu)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fT:T7.all (Yg 10)=true:=w3 co dh dc cb ee 7 T7 (by decide +kernel) Xp
lemma zQ:Y co X 10 [63,cv,ce,ck,cd,ci,cm,ch,cc]:=b3 (m6 (m7 (G p8))) (E (a2 p9) (E (a2 N7) (E (a2 B4) (E (a2 C8) (E (a2 U1) (E (a2 G8) (E (a2 x8) (E (a2 M3) (E (a2 M0) (E (a2 Ko) (E (a2 T9) (E (a2 zN) (E (a2 N8) (E (a2 y0) (E (a2 zO) (E (a2 Kp) (E (a2 zP) a4))))))))))))))))) fT
lemma zR:Y co X 10 [63,cv,ce,ck,cd,ci,ch,cc]:=b5 cm (F (G (G c4))) zM (b4 (F (F l8)) zQ)
lemma zS:Y co X 10 [63,cv,ce,ck,cd,ci,cc]:=b5 ch (H (G (G b6))) zL (b4 (I (F l8)) zR)
lemma zT:Y co X 10 [63,cv,ce,ck,cd,cc]:=b5 ci (I (H (G b6))) zK (b4 (G (F l8)) zS)
lemma zU:Y co X 10 [63,cv,ce,ck,cc]:=b5 cd (G (G (G b6))) zI (b4 (H (I l8)) zT)
lemma zV:Y co X 10 [63,ce,ck,cc]:=b5 cv (G (H (H c1))) zH (b4 (F (I l8)) zU)
lemma zW:Y co X 10 [63,ce,ck]:=b5 cc (I (I (H c4))) zG (b4 (I (I l8)) zV)
lemma zX:Y co X 10 [ce,ck]:=b5 63 (I (F (G b6))) zD (b4 (I (F (F c2))) zW)
lemma zY:Y co X 10 [ce]:=b5 ck (F (H (H c1))) zA (b4 (H (I (F c2))) zX)
lemma zZ:Y co X 10 []:=b5 ce (I (I (G b6))) yH (b4 (F (G (H a7))) zY)
lemma qa:a6 co 10:=a8 (g5 zZ)
lemma qb:a6 15032443776 5:=a8 (U (G (I l8)) (a2 O5))
lemma qc:a6 67612438462 11:=a8 (U (H (G l8)) (a2 Y5))
lemma qd:a6 32715573150 8:=a8 (U (F (G l8)) (a2 Y3))
lemma Pg:a6 10918464 3:=a8 (U (I (G l8)) (a2 W1))
lemma qe:a6 52626395136 3:=a8 (U (G (G l8)) (a2 Pg))
abbrev Co:=f9 b2 ek Jv (B 4095)
abbrev Yh:=n9 b2 ek fh cj cz
abbrev T8:List e6:=[⟨0,Nat.sub mt (d3 Co),Co⟩]
abbrev i0:=T8.flatMap (fun s=>j2 b2 cj cz 13 (true,s))
abbrev i4:=u6 b2 ek fh cj cz 13
abbrev S0:=u6 b2 ek fh cj cz 12
abbrev R8:=(i0.take 1).flatMap (j2 b2 cj cz 12)
set_option maxHeartbeats 0 in
lemma Uc:(R8.take 14).all (S0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ud:(R8.drop 14).all (S0)=true:=by decide +kernel
lemma Uo:R8.all (S0)=true:=w1 Uc Ud
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wv:(i0.take 1).all (i4)=true:=Ao b2 ek fh cj cz 10 (i0.take 1) (by decide +kernel) Uo
set_option maxHeartbeats 0 in
lemma Ww:((i0.drop 1).take 1).all (i4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wx:((i0.drop 2).take 1).all (i4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wy:((i0.drop 3).take 3).all (i4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wz:((i0.drop 6).take 1).all (i4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xa:((i0.drop 7).take 1).all (i4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xb:((i0.drop 8).take 3).all (i4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xc:((i0.drop 11).take 6).all (i4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xd:((i0.drop 17).take 2).all (i4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xe:((i0.drop 19).take 4).all (i4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vn:((i0.drop 23).take 1).all (i4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vo:((i0.drop 24).take 1).all (i4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vp:((i0.drop 25).take 5).all (i4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vq:((i0.drop 30).take 5).all (i4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vr:((i0.drop 35).take 1).all (i4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vs:((i0.drop 36).take 2).all (i4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vt:(i0.drop 38).all (i4)=true:=by decide +kernel
lemma Xq:i0.all (i4)=true:=w1 Wv (h5 Ww (h5 Wx (h5 Wy (h5 Wz (h5 Xa (h5 Xb (h5 Xc (h5 Xd (h5 Xe (h5 Vn (h5 Vo (h5 Vp (h5 Vq (h5 Vr (h5 Vs Vt)))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fU:T8.all (Yh 14)=true:=w3 b2 ek fh cj cz 11 T8 (by decide +kernel) Xq
lemma qf:Y b2 (B 4095) 14 (B 4095):=D8 (m7 (m7 (G p8))) (E (Z 4095 wS) (E (Z 4095 Ox) (E (Z 4095 xB) (E (Z 4095 Mf) (E (Z 4095 v8) (E (Z 4095 yB) (E (Z 4095 Y5) (E (Z 4095 Ou) (E (Z 4095 X0) (E (Z 4095 Oi) (E (Z 4095 N3) (E (Z 4095 X6) (E (Z 4095 yC) (E (Z 4095 X5) (E (Z 4095 X4) (E (Z 4095 qa) (E (Z 4095 Ng) (E (Z 4095 qb) (E (Z 4095 v9) (E (Z 4095 V3) (E (Z 4095 U8) (E (Z 4095 Ll) (E (Z 4095 y5) (E (Z 4095 C5) (E (Z 4095 qc) (E (Z 4095 N6) (E (Z 4095 qd) (E (Z 4095 Ow) (E (Z 4095 Y4) (E (Z 4095 J0) (E (Z 4095 Pg) (E (Z 4095 qe) (E (Z 4095 Mg) a4))))))))))))))))))))))))))))))))) fU
abbrev Uq:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uu:a3 b2 e1 fh cj 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tr:(j1 cj 0 0 14 [] b2 (f9 b2 e1 [] X)).all (fun s=>Uq.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tu:a6 b2 14:=Tt Uu d8 Tr (E kL (E kM (E kN (E lG (E lJ (E lK (E lL (E lM (E mB (E mC (E mD (E mJ (E mK (E mL (E mM (E mR (E mS (E mT (E oG (E oH (E oI (E oJ (E oK (E oL (E oN (E oO (E oP (E oQ (E pE (E pF (E pG (E pI (E pJ (E pK (E pM (E pN (E pO (E pP (E pR (E pS (E pT (E pU (E pW (E uO (E uR (E wH (E wJ (E wK (E qf a4)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,S1 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(11172692135:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,f4 b2 (Z4 b2) (d7 r3 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Uw i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:d7 r3 i=0
      . exact Or.inl hx0
      . by_cases hx1:d7 r3 i=b2
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Tz Cf (Nat.le_of_not_lt h))
 have hfin:d7 (F1 C.gates r3) C.output=e1:=by
  rw [← Uv,d7,Ug,List.map_map]
  congr 1;unfold r3;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=K0 (nu2:=1) (Uh C.gates hF E3.1 E3.2.1 12 r3 (Z4 b2) Cf Wb hinv C.output hfin) hs (by rw [Rj];exact hN)
 rw [← E3.2.2] at hb
 exact Tu hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Xj (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (11172692135:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124991__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def S2:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[5,6]⟩,⟨.or,[4,9]⟩,⟨.or,[8,12]⟩,⟨.or,[0,13]⟩,⟨.or,[11,14]⟩,⟨.and,[15,16]⟩,⟨.or,[0,1]⟩,⟨.and,[2,11]⟩,⟨.or,[18,19]⟩,⟨.or,[12,20]⟩,⟨.or,[7,17]⟩,⟨.and,[21,22]⟩,⟨.or,[21,22]⟩,⟨.not,[24]⟩,⟨.or,[23,25]⟩],26⟩
theorem Xi:PEqualNP.MetaComplexity.FanInTwo S2:=by
 intro g hg
 simp only [S2,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124991__k15_aux
open PEqualNP.Outside.V_meta_124991__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124991__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11172692135 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11172692135 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨S2, Xi, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Xj C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
