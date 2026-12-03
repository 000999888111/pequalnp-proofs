import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP/Outside/V_meta_125166__k14.lean (PR #141645),Apache-2.0,
PEqualNP/Outside/V_meta_125361__k14.lean (PR #142044,Junko Tambo),Apache-2.0,
and PEqualNP/Outside/V_meta_124847__k14.lean (PR #142075,Uwe Schwarz),Apache-2.0,
extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT5-Lawine).
-/
namespace PEqualNP.Outside.V_meta_125012__k15_aux
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def j2:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>j2 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,j2 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,j2 k (nu - 1) (insert z av))
def l5:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>l5 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,l5 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,l5 u (un - 1) (insert z av0) av)
def Az (e:Bool) (A:Finset α) (z:α):Prop :=
 match e with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def o9 (e:Bool) (s:Finset α) (z:α) (s':Finset α):Prop:=∃ A rest:Finset α,Az bop uop e A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i2:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (o9 bop uop false s z s'/\i2 nu zs s') \/
   (0 < nu/\o9 bop uop true s z s'/\i2 (nu - 1) zs s')
variable {bop uop goal}
theorem y5 {k e nu2:ℕ} {av:Finset α} (h:j2 bop uop goal k e av) (f:e<=nu2) :
  j2 bop uop goal k nu2 av:=by
 induction k generalizing e nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip f)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,i,z,hz,ih tail f⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem J3 {k n e nu2:ℕ} {av:Finset α} (h:j2 bop uop goal k e av)
  (i:k<=n) (f:e<=nu2):j2 bop uop goal n nu2 av:=by
 have h1:j2 bop uop goal k nu2 av:=y5 h f
 induction i with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem A6 {k nu:ℕ} {f av2:Finset α} (h:j2 bop uop goal k nu f) (e:f ⊆ av2) :
  j2 bop uop goal k nu av2:=by
 induction k generalizing nu f av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,j,z,hz,tail⟩ | ⟨i,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,e ha,b,e hb,j,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
  . exact Or.inr (Or.inr ⟨i,a,e ha,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
theorem N8 {u un:ℕ} {e j av2:Finset α}
  (h:l5 bop uop u un e j) (f:av2 ⊆ j):l5 bop uop u un e av2:=by
 induction u generalizing un e with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,k,z,hz,tail⟩ | ⟨i,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,k,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨i,a,ha,z,hz,ih tail⟩)
theorem Z7 {u un m mn:ℕ} {av0 av:Finset α}
  (hr:l5 bop uop u un av0 av) (hb:j2 bop uop goal m mn av) :
  j2 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using y5 (A6 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem Y1 {u un:ℕ} {e av:Finset α} (h:l5 bop uop u un e av) :
 l5 bop uop (u+1) un e av:=Or.inl h
theorem Y3 {u un:ℕ} {e av:Finset α} (h:l5 bop uop u un e av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (j:a≠b) (hz:z ∈ bop a b) :
  l5 bop uop (u+1) un e (insert z av):=by
 induction u generalizing un e with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,j,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,i,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,i,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨f,x,hx,w,hw,ih tail⟩)
theorem Y4 {u un:ℕ} {e av:Finset α} (h:l5 bop uop u un e av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  l5 bop uop (u+1) (un+1) e (insert z av):=by
 induction u generalizing un e with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have i:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [i] using ih tail⟩)
theorem X8 {u un:ℕ} {j s s':Finset α} {z:α} {h:Bool}
  (hr:l5 bop uop u un j s) (hs:o9 bop uop h s z s') :
  l5 bop uop (u+1) (un+h.toNat) j s':=by
 rcases hs with ⟨A,rest,i,_,e,rfl⟩
 have f:rest ⊆ s:=e ▸ Finset.subset_union_right
 cases h with
 | false =>
  rcases i with ⟨a,b,k,rfl,hz⟩
  have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  simpa using N8 (Y3 hr ha hb k hz) (Finset.insert_subset_insert z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  simpa using N8 (Y4 hr ha hz) (Finset.insert_subset_insert z f)
theorem X9 {e nu2:ℕ} {zs:List α} {s:Finset α}
  (h:i2 bop uop goal e zs s) (j:e<=nu2) :
  i2 bop uop goal nu2 zs s:=by
 induction zs generalizing e nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨i,f⟩ | ⟨hpos,i,f⟩⟩
  . exact ⟨s',Or.inl ⟨i,ih f j⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,i,ih f (by omega)⟩⟩
theorem Z5 {k nu:ℕ} {av:Finset α} (h:j2 bop uop goal k nu av) :
  ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,i2 bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,n,z,hz,tail⟩ | ⟨m,a,ha,z,hz,tail⟩
  . obtain ⟨zs,e,s,hs,l⟩:=ih skip
    exact ⟨zs,Nat.le_succ_of_le e,s,hs,l⟩
  . obtain ⟨zs,e,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,l⟩
    . have i:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht)
      let rest:=t.erase z
      have j:rest ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu;exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:=({a,b}:Finset α) ∪ rest
      have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) j;refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z rest,
       Or.inl ⟨⟨{a,b},rest,⟨a,b,n,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [rest,Finset.insert_erase i] using l
  . obtain ⟨zs,e,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,X9 l (by omega)⟩
    . have i:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht)
      let rest:=t.erase z
      have j:rest ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu;exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:={a} ∪ rest
      have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) j;refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z rest,
       Or.inr ⟨m,⟨{a},rest,⟨a,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [rest,Finset.insert_erase i] using l
theorem X4 {nu:ℕ} {zs:List α} {s:Finset α} (h:i2 bop uop goal nu zs s) :
  j2 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,j,_,e,rfl⟩,i⟩ | ⟨k,⟨A,rest,j,_,e,rfl⟩,i⟩⟩
  . have hb:=ih i
    have f:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right)
    rcases j with ⟨a,b,l,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,e ▸ Finset.mem_union_left _ (by simp),
     b,e ▸ Finset.mem_union_left _ (by simp),l,z,hz,A6 hb f⟩)
  . have hb:=ih i
    have f:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right)
    rcases j with ⟨a,rfl,hz⟩
    exact Or.inr (Or.inr ⟨k,a,e ▸ Finset.mem_union_left _ (by simp),z,hz,A6 hb f⟩)
theorem m7 {nu:ℕ} {zs:List α} {s:Finset α} (h:i2 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,i⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,e,rfl,rfl⟩,i⟩⟩
  . have f:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=ih i;rw [Finset.card_insert_of_notMem f] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) rest;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;simp only [length_cons];omega
  . have f:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=ih i;rw [Finset.card_insert_of_notMem f] at ht;have hu:=Finset.card_union_le ({a}:Finset α) rest;simp only [Finset.card_singleton,length_cons] at hu ⊢;omega
theorem Nx (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i2 bop uop goal nu zs s):∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,e⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,hz⟩,_,rfl,rfl⟩,e⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih e
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih e
    rcases Finset.mem_insert.mp hw with rfl | hw
    . exact ⟨a,Finset.mem_union_left _ (by simp),f a w hz hD⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
theorem Ny (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i2 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,i⟩ | ⟨e,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih i
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases f a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . exact absurd e (Nat.not_lt_zero 0)
theorem O3 (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i2 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,e,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=m7 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) rest;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];simp only [length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih j hcard'
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases k a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . have i:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=m7 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) rest;simp only [Finset.card_singleton,length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def D7 (e:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop:=∃ A rest:Finset ℕ,Az bop uop e A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def l8:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (D7 bop uop false ls s z s'/\l8 nu z zs s') \/
   (0 < nu/\D7 bop uop true ls s z s'/\l8 (nu - 1) z zs s')
variable {bop uop goal}
theorem m3 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:l8 bop uop goal nu ls zs s) :
  i2 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,f,_,hz,hs,hs'⟩,e⟩ | ⟨i,⟨A,rest,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',Or.inr ⟨i,⟨A,rest,f,hz,hs,hs'⟩,ih e⟩⟩
theorem Od {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:l8 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  l8 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,k,l,e,hs,rfl⟩,j⟩ | ⟨_,⟨A,rest,k,_,e,hs,rfl⟩,j⟩⟩
  . have i:z ∉ rest:=fun hm=>e (hs ▸ Finset.mem_union_right _ hm)
    have ht:=m7 (m3 j);rw [Finset.card_insert_of_notMem i] at ht
    rcases k with ⟨a,b,m,rfl,hz⟩
    have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];rw [hs] at hc;simp only [length_cons] at hc;omega
    exact ⟨insert z rest,Or.inl ⟨⟨{a,b},rest,⟨a,b,m,rfl,hz⟩,l,e,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ rest:=fun hm=>e (hs ▸ Finset.mem_union_right _ hm)
    have ht:=m7 (m3 j);rw [Finset.card_insert_of_notMem i] at ht
    rcases k with ⟨a,rfl,_⟩
    have hu:=Finset.card_union_le ({a}:Finset ℕ) rest;rw [hs] at hc;simp only [Finset.card_singleton,length_cons] at hu hc;omega
lemma Pg {q p:Bool} {s0 s1 s2:Finset ℕ} {z1 z2:ℕ}
  (h1:o9 bop uop q s0 z1 s1) (h2:o9 bop uop p s1 z2 s2)
  (a1:¬ D7 bop uop p z1 s1 z2 s2) :
  (∃ s' ⊆ s0,o9 bop uop q s' z1 s2) \/
  (z2 < z1/\∃ sm,o9 bop uop p s0 z2 sm/\o9 bop uop q sm z1 s2):=by
 rcases h1 with ⟨A1,r1,y,k,hs0,hs1⟩
 rcases h2 with ⟨A2,r2,v,j,hs1',z⟩
 have aa:z1≠z2:=fun he=>j (hs1 ▸ he ▸ Finset.mem_insert_self _ _);have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  a1 ⟨A2,r2,v,hc,j,hs1',z⟩
 have i:z1 ∉ A2:=fun hm=>o (Or.inr (Or.inl hm));have ab:z2 < z1:=by
  have hle:z2<=z1:=Nat.le_of_not_lt (fun h=>o (Or.inr (Or.inr h)));omega
 have t:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _;exact (Finset.mem_union.mp hm).resolve_left i
 let Q:=r2.erase z1
 have u:z1 ∉ Q:=Finset.notMem_erase z1 r2;have f:r2=insert z1 Q:=(Finset.insert_erase t).symm;have m:z1 ∉ r1:=fun hm=>k (hs0 ▸ Finset.mem_union_right _ hm);have e:r1=A2 ∪ Q:=by
  ext x
  have a2:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [<- hs1,hs1',<- f]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [m,i,u]
  . simpa [Finset.mem_insert,hx] using a2
 by_cases n:z2 ∈ s0
 . left
   have l:z2 ∉ r1:=fun hm=>j (hs1 ▸ Finset.mem_insert_of_mem hm);have r:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ n)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,y,?_,?_,?_⟩
   . rw [hs0,e];exact Finset.union_subset_union_right Finset.subset_union_right
   . intro hm;exact k (hs0 ▸ (Finset.union_subset_union_right (e ▸ Finset.subset_union_right)) hm)
   . ext x;simp only [Finset.mem_union,Finset.mem_insert]
     constructor
     . rintro (h | h)
       . exact Or.inl h
       . exact Or.inr (Or.inr h)
     . rintro (h | rfl | h)
       . exact Or.inl h
       . exact Or.inl r
       . exact Or.inr h
   . rw [z,f,Finset.insert_comm]
 . right
   refine ⟨ab,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,v,n,?_,rfl⟩,
    ⟨A1,insert z2 Q,y,?_,?_,?_⟩⟩
   . rw [hs0,e];ext x;simp only [Finset.mem_union];tauto
   . intro hm;rcases Finset.mem_insert.mp hm with he | hm'
     . exact aa he
     . exact k (hs0 ▸ (Finset.union_subset_union_right (e ▸ Finset.subset_union_right)) hm')
   . rw [Finset.union_insert]
   . rw [z,f,Finset.insert_comm]
def B2:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\B2 xs ys)
 | _,_=>False
lemma Oc (e:List ℕ) {xs ys:List ℕ} (h:B2 xs ys) :
  B2 (e++xs) (e++ys):=by
 induction e with
 | nil=>exact h
 | cons a e ih=>exact Or.inr ⟨rfl,ih⟩
lemma Ps:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ B2 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,f,hP⟩;have hx:xs=[]:=List.eq_nil_of_length_eq_zero f;subst hx;exact ⟨[],rfl,hP,fun ys k _=>by rw [List.eq_nil_of_length_eq_zero k];exact id⟩
 | succ t ih =>
  intro P hex
  classical
  have e:∃ a:ℕ,∃ tl:List ℕ,tl.length=t/\P (a::tl):=by
   rcases hex with ⟨xs,f,hP⟩
   cases xs with
   | nil=>simp at f
   | cons a tl=>exact ⟨a,tl,succ.inj f,hP⟩
  let a0:=Nat.find e
  have ha0:∃ tl:List ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec e;obtain ⟨tl0,i,l,h⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp [i],l,fun ys k m j=>?_⟩
  cases ys with
  | nil=>simp at k
  | cons b yt =>
   rcases j with n | ⟨rfl,hlex'⟩
   . exact Nat.find_min e n ⟨yt,succ.inj k,m⟩
   . exact h yt (succ.inj k) m hlex'
def p8 (f:ℕ->ℕ->Finset ℕ) (e:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (o9 f e false s0 z sm/\p8 f e un zs sm s) \/
   (0 < un/\o9 f e true s0 z sm/\p8 f e (un - 1) zs sm s)
lemma Oq {u1 u2:ℕ} {p q:List ℕ} {s0 s1 s2:Finset ℕ}
  (h1:p8 bop uop u1 p s0 s1) (h2:p8 bop uop u2 q s1 s2) :
  p8 bop uop (u1+u2) (p++q) s0 s2:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Ph {un:ℕ} {e:Bool} {p:List ℕ} {s0 s1 s2:Finset ℕ} {z:ℕ}
  (h1:p8 bop uop un p s0 s1) (h2:o9 bop uop e s1 z s2) :
  p8 bop uop (un+e.toNat) (p++[z]) s0 s2:=by
 apply Oq h1
 cases e with
 | false=>exact ⟨s2,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨s2,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Nr {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:p8 bop uop u1 p s0 s1) (h2:i2 bop uop goal u2 q s1) :
  i2 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Nz {un:ℕ} {p:List ℕ} {f s0 s:Finset ℕ}
  (l:s0 ⊆ f) (h:p8 bop uop un p s0 s) :
  l5 bop uop p.length un f s:=by
 have go:∀ (p:List ℕ) (u e un1:ℕ) (s1 s2:Finset ℕ),
   l5 bop uop u e f s1->p8 bop uop un1 p s1 s2 ->
   l5 bop uop (u+p.length) (e+un1) f s2:=by
  intro p;induction p with
  | nil =>
   intro u e un1 s1 s2 hr i
   rcases i with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u e un1 s1 s2 hr i
   rcases i with ⟨sm,⟨k,j⟩ | ⟨hpos,k,j⟩⟩
   . have hr':=X8 hr k
     have res:=ih (u+1) e un1 sm s2 (by simpa using hr') j
     simpa [length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=X8 hr k
     have res:=ih (u+1) (e+1) (un1 - 1) sm s2 (by simpa using hr') j
     have m:(e+1)+(un1 - 1)=e+un1:=by omega
     rw [m] at res;simpa [length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s l h
lemma Nt:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (h s:Finset ℕ),
  p8 bop uop un (L++[z1]) h s ->
  ∃ (i:Bool) (e:ℕ) (f:Finset ℕ),
   e+i.toNat=un/\p8 bop uop e L h f/\o9 bop uop i f z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 h s hr;simp only [List.nil_append] at hr
  rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨o,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,h,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,h,by simp only [Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 h s hr
  rcases hr with ⟨sm,⟨n,j⟩ | ⟨o,n,j⟩⟩
  . obtain ⟨i,e,f,l,k,m⟩:=ihp un z1 sm s j
    exact ⟨i,e,f,l,⟨sm,Or.inl ⟨n,k⟩⟩,m⟩
  . obtain ⟨i,e,f,l,k,m⟩:=ihp (un - 1) z1 sm s j
    exact ⟨i,e+1,f,by omega,⟨sm,Or.inr ⟨Nat.zero_lt_succ _,n,by simpa using k⟩⟩,m⟩
lemma Oo {k t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (a2:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i2 bop uop goal k zs s)
  (a1:∀ ys,ys.length=t->(∃ s' ⊆ av0,i2 bop uop goal k ys s')->¬ B2 ys full_zs) :
  ∀ (o:List ℕ) (p:List ℕ) (h f:ℕ) (s:Finset ℕ),
   h+f<=k ->
   p++o=full_zs ->
   full_zs.length=t ->
   p8 bop uop h p s0 s ->
   i2 bop uop goal f o s ->
   l8 bop uop goal f (p.getLastD 0) o s:=by
 intro o;induction o with
 | nil=>intro p h f s _ _ _ _ al;exact al
 | cons z2 o ih =>
  intro p h f s hsum j x n al;have r:∀ (m:Bool) (i:ℕ) (s_next:Finset ℕ),
    m.toNat+i<=f ->
    o9 bop uop m s z2 s_next ->
    i2 bop uop goal i o s_next ->
    D7 bop uop m (p.getLastD 0) s z2 s_next /\
    l8 bop uop goal i z2 o s_next:=by
   intro m i s_next hnu2 q e;have ai:D7 bop uop m (p.getLastD 0) s z2 s_next:=by
    cases hpeq:p.reverse with
    | nil =>
     have hp:p=[]:=List.reverse_eq_nil_iff.mp hpeq;subst hp
     rcases q with ⟨A,rest,au,hz,hs,hs'⟩
     exact ⟨A,rest,au,Or.inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:p=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse hpeq;simpa using this
     have y:p.getLastD 0=z1:=by rw [hp];simp
     rw [y]
     by_contra hnot
     obtain ⟨isU1,u_prev,s_prev,hu_eq,u,ao⟩ :=
      Nt prev_rev.reverse h z1 s0 s (hp ▸ n)
     rcases Pg ao q hnot with ⟨s',hs'sub,l⟩ | ⟨av,sm,ac,ab⟩
     . have ah:l5 bop uop prev_rev.reverse.length u_prev av0 s' :=
        N8 (Nz hs0 u) hs'sub
       have v:i2 bop uop goal (isU1.toNat+i) (z1::o) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨l,by simpa using e⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,l,by simpa using e⟩⟩
       have ak:j2 bop uop goal (1+o.length) (isU1.toNat+i) s':=by
        simpa [Nat.add_comm] using X4 v
       have af:j2 bop uop goal (prev_rev.reverse.length+(1+o.length)) k av0 :=
        y5 (Z7 ah ak) (by omega)
       obtain ⟨zs',hzs'_le,s_w,ap,ag⟩:=Z5 af;have aj:zs'.length < t:=by
        rw [<- j,hp] at x;simp only [length_append,length_cons,length_nil] at x;omega
       exact a2 zs' aj s_w ap ag
     . let ys:=prev_rev.reverse++(z2::z1::o)
       have z:i2 bop uop goal (m.toNat+(isU1.toNat+i)) (z2::z1::o) s_prev:=by
        have h1:i2 bop uop goal (isU1.toNat+i) (z1::o) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨ab,by simpa using e⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,ab,by simpa using e⟩⟩
        cases m with
        | false=>exact ⟨sm,Or.inl ⟨ac,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,ac,by simpa using h1⟩⟩
       have ae:i2 bop uop goal k ys s0 :=
        X9 (Nr u z) (by omega)
       have aa:ys.length=t:=by
        rw [<- j,hp] at x;simp only [ys,length_append,length_cons,length_nil] at x ⊢;omega
       have ar:B2 ys full_zs:=by
        have an:full_zs=prev_rev.reverse++(z1::z2::o):=by rw [<- j,hp];simp
        rw [an];exact Oc prev_rev.reverse (Or.inl av)
       exact a1 ys aa ⟨s0,hs0,ae⟩ ar
   have hreach':p8 bop uop (h+m.toNat) (p++[z2]) s0 s_next:=Ph n q;have heq':(p++[z2])++o=full_zs:=by simpa [List.append_assoc] using j
   have hlast':(p++[z2]).getLastD 0=z2:=by simp
   have htl_por:=ih (p++[z2]) (h+m.toNat) i s_next (by omega) heq' x hreach' e
   rw [hlast'] at htl_por;exact ⟨ai,htl_por⟩
  rcases al with ⟨s_next,⟨q,e⟩ | ⟨aq,q,e⟩⟩
  . obtain ⟨am,ad⟩:=r false f s_next (by simp) q e
    exact ⟨s_next,Or.inl ⟨am,ad⟩⟩
  . obtain ⟨am,ad⟩:=r true (f - 1) s_next (by simp;omega) q e
    exact ⟨s_next,Or.inr ⟨aq,am,ad⟩⟩
theorem Pk {k nu:ℕ} {j:Finset ℕ} (h:j2 bop uop goal k nu j) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ j,l8 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,p,s0,hs0,l⟩:=Z5 h;have n:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ j,i2 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,l⟩
 let t:=Nat.find n
 have m:t<=k:=le_trans (Nat.find_min' n ⟨zs0,rfl,s0,hs0,l⟩) p;have i:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ j,i2 bop uop goal nu zs s:=Nat.find_spec n;have f:∀ zs,zs.length < t->∀ s ⊆ j,¬ i2 bop uop goal nu zs s:=by
  intro zs q s hs o;exact Nat.find_min n q ⟨zs,rfl,s,hs,o⟩
 obtain ⟨zs,e,⟨s,hs,o⟩,hlex_min⟩ :=
  Ps t (fun xs=>∃ s ⊆ j,i2 bop uop goal nu xs s) i
 refine ⟨zs,e ▸ m,s,hs,?_⟩;have hpor:=Oo hs f hlex_min zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ o
 simpa using hpor
end Por
section Lists
theorem Rb {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [<- List.take_append_drop c L,all_append,h1,h2];rfl
theorem Rl {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
theorem Np {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Rb L f c h1 h2
theorem u5 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Rl L f s c h1 h2
theorem a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Rd {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem I4 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma As {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
  ∃ l0 l1 post,ws=l0++(a::(l1++(b::post)))\/ws=l0++(b::(l1++(a::post))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only [mem_cons] at ha hb
  rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl e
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
lemma h8 (a b:ℕ):land a b=a&&&b:=rfl
lemma h9 (a b:ℕ):lor a b=a|||b:=rfl
lemma p9 (a b:ℕ):xor a b=a^^^b:=rfl
theorem d8 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b3 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma J7 (x l:ℕ):b3 x l=(x/64^l) % 64:=by
 unfold b3;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma n1 (x:ℕ):b3 x 0=x % 64:=by rw [J7];simp
lemma n0 (x l:ℕ):b3 x (l+1)=b3 (x/64) l:=by
 rw [J7,J7,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma r5 (x y l:ℕ):b3 (x&&&y) l=b3 x l&&&b3 y l:=by
 unfold b3;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma n2 (x y l:ℕ):b3 (x|||y) l=b3 x l|||b3 y l:=by
 unfold b3;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma N9:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b3 x l+b3 y l < 64) ->
  x+y < 64^L/\∀ l < L,b3 (x+y) l=b3 x l+b3 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:x % 64+y % 64 < 64:=by simpa [n1] using e 0 (Nat.zero_lt_succ L)
  have f:∀ l < L,b3 (x/64) l+b3 (y/64) l < 64:=fun l hl=>by
   simpa [n0] using e (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [n1,n1,n1,i]
    | succ l=>rw [n0,n0,n0,j];exact h l (Nat.lt_of_succ_lt_succ hl)
lemma k5:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b3 y l<=b3 x l) ->
  x - y < 64^L/\∀ l < L,b3 (x - y) l=b3 x l - b3 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have p:x=0:=by simp at hx;omega
  have o:y=0:=by simp at hy;omega
  subst p o;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy n;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:y % 64<=x % 64:=by simpa [n1] using n 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,b3 (y/64) l<=b3 (x/64) l:=fun l hl=>by
   simpa [n0] using n (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have hge_div:y/64<=x/64:=by
   by_contra m
   have q:x/64 < y/64:=Nat.lt_of_not_le m
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b3 b l<=b3 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64<=a % 64:=by simpa [n1] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [n0] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [n1,n1,n1,i]
  | succ l=>rw [n0,n0,n0,j];exact f l (Nat.lt_of_succ_lt_succ hl)
def f0:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f0 L
def j6 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j6 K rest
lemma r3:∀ (L x:ℕ),x < 64^L ->
  (x&&&f0 L=f0 L<->∀ l < L,32<=b3 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [f0]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have f:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply Nat.eq_of_testBit_eq;intro r
       have e:(64:ℕ)=2^6:=by decide
       rw [Nat.testBit_land,e,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
       by_cases hr:r < 6
       . simp only [hr,decide_true,Bool.true_and];rw [<- Nat.testBit_land,h]
       . simp [hr]
     . apply Nat.eq_of_testBit_eq;intro r
       have e:(64:ℕ)=2^6:=by decide
       rw [Nat.testBit_land,e,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,<- Nat.testBit_land,h]
   . rintro ⟨hlo,hhi⟩
     apply Nat.eq_of_testBit_eq;intro r
     by_cases hr:r < 6
     . have e:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw [Nat.testBit_land,e,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1;simp only [hr,decide_true,Bool.true_and] at h1;rw [Nat.testBit_land];exact h1
     . have e:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw [Nat.testBit_land,e,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1;rw [hr',Nat.testBit_land];exact h1
  rw [f];unfold f0;have hm:(32+64*f0 L) % 64=32:=by omega
  have hd:(32+64*f0 L)/64=f0 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [n1];exact h0
    | succ l=>rw [n0];exact k l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [n1] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [n0] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma I7 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  j6 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b3 (j6 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j6],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=h p (by simp)
  obtain ⟨hlt,e⟩:=ih (fun q hq=>h q (List.mem_cons_of_mem _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold j6;refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [n1];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [n0];have f:((32+K - p.2)+64*j6 K rest)/64=j6 K rest:=by omega
     rw [f];simpa [List.getD_cons_succ] using e l (Nat.lt_of_succ_lt_succ hl)
lemma r0 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma R0 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma K0 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Pw {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Oz {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Pj {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Px {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Qe {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma q0 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def m0:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*m0 n
lemma O9 (L:ℕ):m0 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold m0;rw [Nat.pow_succ,Nat.mul_comm];omega
lemma D0 (L l:ℕ) (hl:l < L):b3 (m0 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold m0
  cases l with
  | zero=>rw [n1];omega
  | succ l =>
   rw [n0];have e:(1+64*m0 L)/64=m0 L:=by omega
   rw [e];exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma Ns (L:ℕ):f0 L=32*m0 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f0 m0;rw [ih];omega
lemma Pb (L:ℕ):shiftRight (f0 L) 5=m0 L:=by
 change (f0 L)>>>5=m0 L;rw [Nat.shiftRight_eq_div_pow,Ns];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma E1 (x y l:ℕ):b3 (x^^^y) l=b3 x l^^^b3 y l:=by
 unfold b3;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Ac {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Y8:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b3 x l=b3 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:x % 64=y % 64:=by simpa [n1] using e 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [n0] using e (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Qf {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Qm {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma P2 (a b:ℕ):a<=a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
   have hy':y/2 < 2^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
   have hih:=ih (x/2) (y/2) hx' hy';have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_div_two,Nat.testBit_lor]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_div_two,Nat.testBit_land,Nat.testBit_xor,Nat.testBit_lor]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw [h1,h1,h1,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_xor,Nat.testBit_lor]
    cases x.testBit 0 <;> cases y.testBit 0 <;> decide
   omega
 have e:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) e)
  (lt_of_le_of_lt (le_max_right a b) e)
 omega
lemma O8 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact P2 (a&&&b) a
lemma Y9 (a b:ℕ):a&&&b<=b:=by
 rw [Nat.and_comm];exact O8 b a
end BitPacked
section MaskOps
def e4 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f4 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def i8 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Ao (M a b:ℕ):e4 M a b=e4 M b a:=by
 simp [e4,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma p7 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma q3 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma D8 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma w5 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Y5 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:i8 M' av (a&&&M')) (hb:i8 M' av (b&&&M'))
  (hz:z ∈ e4 M a b) :
  i8 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e4 M' a' b'):=by
 simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [p7] at h0 h1 ⊢
       rcases ha with ha0 | j | f
       . simp [ha0] at h0
       . left;rw [j,Nat.and_comm,p7];simpa [Nat.and_self] using hb
       . rcases hb with i | h | e
         . simp [i] at h0
         . left;rw [h,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [q3] at h0 h1 ⊢
       rcases ha with ha0 | j | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [j,Nat.or_comm,w5 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with i | h | e
         . left;rw [i,Nat.or_zero];exact Or.inr (Or.inr f)
         . rw [h,w5 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Y6 {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:i8 M' av (a&&&M')) (hz:z ∈ f4 M a) :
  i8 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ f4 M' a'):=by
 simp only [f4,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [D8 e]
 rcases ha with ha0 | h | f
 . left;right;left;simp [ha0]
 . left;left;simp [h]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',f,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def f2 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma r4 (M' w:ℕ):f2 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold f2;simp
theorem X3 {M M' target:ℕ} (v:M'&&&M=M')
  (ad:target&&&M'≠0) (ac:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   i2 (e4 M) (f4 M) target nu zs s ->
   (∀ w ∈ s,i8 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>f2 M' w=true)).card<=zs.length /\
    j2 (e4 M') (f4 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av y i;change s={target} at y;subst y;have af:f2 M' target=false:=by
   cases h:f2 M' target
   . rfl
   . rcases (r4 M' target).mp h with h0 | h1
     . exact absurd h0 ad
     . exact absurd h1 ac
  have ag:({target}:Finset ℕ).filter (fun w=>f2 M' w=true)=∅:=by
   ext x;simp only [Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
   rintro rfl;simp [af]
  refine ⟨0,by simp [ag],?_⟩
  rcases i target (Finset.mem_singleton_self _) with h0 | h1 | hm
  . exact absurd h0 ad
  . exact absurd h1 ac
  . exact hm
 | cons z zs ih =>
  intro nu s av y i
  rcases y with ⟨s',⟨⟨A,rest,⟨a,b,ae,rfl,hz⟩,t,hs,rfl⟩,r⟩ |
            ⟨ab,⟨A,rest,⟨a,rfl,hz⟩,t,hs,rfl⟩,r⟩⟩
  . have a1:z ∉ rest:=fun hm=>t (hs ▸ Finset.mem_union_right _ hm)
    have f:∀ w ∈ rest,i8 M' av (w&&&M'):=fun w hw =>
     i w (hs ▸ Finset.mem_union_right _ hw)
    have o:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have u:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=i a o;have hb_inv:=i b u;have e:(s.filter (fun w=>f2 M' w=true)).card ≤
      (rest.filter (fun w=>f2 M' w=true)).card +
      (if f2 M' a=true then 1 else 0)+(if f2 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union];have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>f2 M' w=true))
      (rest.filter (fun w=>f2 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>f2 M' w=true)).card ≤
       (if f2 M' a=true then 1 else 0)+(if f2 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton];split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>f2 M' w=true)).card =
      (rest.filter (fun w=>f2 M' w=true)).card+(if f2 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert];split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>a1 (Finset.mem_filter.mp hm).1)]
     . simp
    have p:f2 M' a=true->f2 M' b=true->f2 M' z=true:=by
     intro k n;rw [r4] at k n ⊢;simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [p7]
       rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [q3]
       rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases q:f2 M' a=true\/f2 M' b=true\/f2 M' z=true
    . have j:i8 M' av (z&&&M'):=by
       rcases q with k | n | hfz
       . rcases (r4 M' a).mp k with h0 | h1
         . simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [p7,h0];left;simp
           . rw [q3,h0,Nat.zero_or];exact hb_inv
         . simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [p7,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [q3,h1,Nat.or_comm,w5 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r4 M' b).mp n with h0 | h1
         . simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [p7,h0];left;simp
           . rw [q3,h0,Nat.or_zero];exact ha_inv
         . simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [p7,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [q3,h1,w5 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r4 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,i8 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z rest) av r hinv';refine ⟨m',?_,hb'⟩;simp only [length_cons]
      cases k:f2 M' a <;> cases n:f2 M' b
      . simp only [k,n,false_eq_true,↓reduceIte] at e hcard_s';omega
      . simp only [k,n,false_eq_true,↓reduceIte] at e hcard_s';omega
      . simp only [k,n,false_eq_true,↓reduceIte] at e hcard_s';omega
      . have hfz:=p k n
        simp only [k,n,hfz,↓reduceIte] at e hcard_s';omega
    . push Not at q
      obtain ⟨k,n,hfz⟩:=q;have hfa':f2 M' a=false:=Bool.eq_false_iff.mpr k;have hfb':f2 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':f2 M' z=false:=Bool.eq_false_iff.mpr hfz;simp only [hfa',hfb',hfz',false_eq_true,↓reduceIte,Nat.add_zero] at e hcard_s'
      rcases Y5 av ha_inv hb_inv hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,i8 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) av r hinv';exact ⟨m',by simp only [length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,i8 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) (insert (z&&&M') av) r hinv';exact ⟨m'+1,by simp only [length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have a1:z ∉ rest:=fun hm=>t (hs ▸ Finset.mem_union_right _ hm)
    have f:∀ w ∈ rest,i8 M' av (w&&&M'):=fun w hw =>
     i w (hs ▸ Finset.mem_union_right _ hw)
    have o:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=i a o;have aa:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1);have l:f2 M' z=f2 M' a:=by
     rw [aa,Bool.eq_iff_iff,r4,r4,D8 v];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [<- Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [<- Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have e:(s.filter (fun w=>f2 M' w=true)).card ≤
      (rest.filter (fun w=>f2 M' w=true)).card+(if f2 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton];have hu:=Finset.card_union_le (if f2 M' a=true then {a} else ∅)
      (rest.filter (fun w=>f2 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>f2 M' w=true)).card =
      (rest.filter (fun w=>f2 M' w=true)).card+(if f2 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,l];split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>a1 (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases k:f2 M' a=true
    . have j:i8 M' av (z&&&M'):=by
       rcases (r4 M' z).mp (l ▸ k) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,i8 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av r hinv';exact ⟨m',by simp only [length_cons];omega,y5 hb' (by omega)⟩
    . rcases Y6 v av ha_inv hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,i8 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av r hinv';exact ⟨m',by simp only [length_cons];omega,y5 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z rest,i8 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) (insert (z&&&M') av) r hinv';exact ⟨m'+1,by simp only [length_cons];omega,
         Or.inr (Or.inr ⟨ab,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def t5:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*t5 l
theorem Q6 (l:List Bool) (i:ℕ):(t5 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [t5]
 | cons b l ih =>
  cases i with
  | zero=>simp only [t5,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,<- ih i]
   congr 1;simp only [t5];cases b
   . simp
   . simp;omega
lemma K5 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [Bool.not_false,beq_iff_eq];apply Nat.eq_of_testBit_eq;intro k
   rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [Bool.not_true,beq_eq_false_iff_ne];intro h0
   have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def p6 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) pairs
def p5 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) pairs
lemma Tx (pairs:List (ℕ×ℕ)) (w:ℕ):p6 pairs w=t5 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (p6 tl w))) (Nat.mul 2 (p6 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw [K5,ih,List.map_cons,t5];cases w.testBit pq.1 <;> simp
lemma Tw (pairs:List (ℕ×ℕ)) (w:ℕ):p5 pairs w=t5 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (p5 tl w))) (Nat.mul 2 (p5 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw [K5,ih,List.map_cons,t5];cases w.testBit pq.2 <;> simp
lemma Aa {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma q2 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p6 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [Tx,Q6,Aa]
lemma q1 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p5 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [Tw,Q6,Aa]
lemma Rt (pairs:List (ℕ×ℕ)) (a b:ℕ):p6 pairs (a&&&b)=p6 pairs a&&&p6 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,q2,q2,q2];split_ifs <;> simp
lemma Sc (pairs:List (ℕ×ℕ)) (a b:ℕ):p6 pairs (a|||b)=p6 pairs a|||p6 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,q2,q2,q2];split_ifs <;> simp
lemma Rr (pairs:List (ℕ×ℕ)) (a b:ℕ):p5 pairs (a&&&b)=p5 pairs a&&&p5 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,q1,q1,q1];split_ifs <;> simp
lemma Rz (pairs:List (ℕ×ℕ)) (a b:ℕ):p5 pairs (a|||b)=p5 pairs a|||p5 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,q1,q1,q1];split_ifs <;> simp
lemma Ru {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  p6 pairs (M^^^a)=(2^pairs.length - 1)^^^p6 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,q2,q2]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Rs {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  p5 pairs (M^^^a)=(2^pairs.length - 1)^^^p5 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,q1,q1]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def E3 (M target:ℕ) (e:List ℕ):List (ℕ×ℕ):=(e.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p=>(e.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def Q7 (pq:ℕ×ℕ):Bool:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def q5 (M target:ℕ) (e:List ℕ):List (ℕ×ℕ) :=
 let pos:=e.filter fun b=>M.testBit b&&target.testBit b
 let neg:=e.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Q7 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Q7 (p,q)).map fun q=>(p,q))
lemma O7 (M target:ℕ) (e:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ q5 M target e<->pq ∈ E3 M target e:=by
 simp only [q5,E3,mem_append,List.mem_flatMap,mem_map,List.mem_filter];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Q7 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma P8 (M target:ℕ) (e:List ℕ) :
  ∀ pq ∈ q5 M target e,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq f;rw [O7] at f;simp only [E3,List.mem_flatMap,mem_map,List.mem_filter,and_eq_true,Bool.not_eq_true'] at f
 rcases f with ⟨p,⟨_,k,i⟩,q,⟨_,j,h⟩,rfl⟩
 exact ⟨k,i,j,h⟩
end Encoding
structure I where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a0:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 nc:ℕ
 deriving DecidableEq
structure h7 where
 ls:ℕ
 pz:ℕ
 ws:List I
 deriving DecidableEq
inductive m2 where
 | nil:m2
 | cons:I->ℕ->m2->m2
inductive e1 where
 | nil:e1
 | cons:I->ℕ->ℕ->e1->e1
inductive d5 where
 | nil:d5
 | cons:I->Bool->ℕ->d5->d5
section FastEval
def e9 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def I0 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
theorem c5 (n:ℕ) (f:ℕ->Bool):e9 n f=f n:=rfl
theorem x7 {α:Type} (n:ℕ) (f:ℕ->α):I0 n f=f n:=rfl
theorem d6 (x y:Bool):Bool.rec y true x=(x||y):=by cases x <;> rfl
lemma n4 (x y:Bool):(if x=true then true else y)=(x||y):=by cases x <;> rfl
lemma f8 {c t:Bool} (h:Bool.rec false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma g2 {c t:Bool} (hc:c=true) (ht:t=true) :
 Bool.rec false t c=true:=by rw [hc];exact ht
def g9 (ls a b s:ℕ):Bool:=Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def x6 (ls a s:ℕ):Bool:=Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
theorem Rv (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):g9 ls a b s=true:=by
 unfold g9;simp only [d8]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Rg (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):x6 ls a s=true:=by
 unfold x6;simp only [d8]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem m8 (ls a b s:ℕ):g9 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold g9;simp only [d8]
 by_cases h0:beq ls 0=true
 . simp [h0,Nat.beq_eq.mp h0]
 . simp only [h0,false_eq_true,↓reduceIte]
   have h0':ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   by_cases ha:beq a ls=true
   . simp [ha,Nat.beq_eq.mp ha]
   . simp only [ha,false_eq_true,↓reduceIte]
     have ha':a≠ls:=fun he=>ha (Nat.beq_eq.mpr he)
     by_cases hb:beq b ls=true
     . simp [hb,Nat.beq_eq.mp hb]
     . simp only [hb,false_eq_true,↓reduceIte]
       have hb':b≠ls:=fun he=>hb (Nat.beq_eq.mpr he)
       cases hble:ble s ls
       . have e:ls < s:=by
          by_contra hge
          have:ble s ls=true:=Nat.ble_eq.mpr (by omega)
          rw [this] at hble;cases hble
         simp [h0',ha',hb',e]
       . have hle:s<=ls:=Nat.ble_eq.mp hble
         simp [h0',ha',hb',show ¬ ls < s by omega]
def e2 (d:Bool) (w:I):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def c6 (d:Bool) (ws:List I):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e2 d w) ih) ws
theorem x0 (d:Bool):c6 d []=0:=rfl
theorem m4 (d:Bool) (w:I) (ws:List I):c6 d (w::ws)=(e2 d w)|||c6 d ws:=rfl
theorem w6 (d:Bool) (l1 l2:List I):c6 d (l1++l2)=c6 d l1|||c6 d l2:=by
 induction l1 with
 | nil=>simp [x0]
 | cons x xs ih=>simp [m4,ih,Nat.or_assoc]
theorem P4 (d:Bool) (l:List I):c6 d l.reverse=c6 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [List.reverse_cons,w6,ih,m4,m4,x0,Nat.or_zero,Nat.or_comm]
theorem k7 (d:Bool) (ws:List I) (r:ℕ) :
  (c6 d ws).testBit r=ws.any (fun w=>(e2 d w).testBit r):=by
 induction ws with
 | nil=>simp [x0]
 | cons w ws ih=>simp [m4,ih]
def a7 (ws:List I):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def a9 (ws:List I):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def B5 (d:Bool):List I->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=B5 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,s2::_=>lor (e2 d w2) s2::rest
  | _,[]=>[0]
theorem Qq (d:Bool):∀ ws:List I,
  B5 d ws=match ws with | []=>[] | _::tl=>c6 d tl::B5 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold B5
   simp only [ih];rfl
theorem l4 (ws:List I):a7 ws=c6 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (a7 ws)=lor w.s0 (c6 false ws);rw [ih]
theorem k4 (ws:List I):a9 ws=c6 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (a9 ws)=lor w.s1 (c6 true ws);rw [ih]
def p4:List I->m2
 | []=>.nil
 | w::tl=>.cons w (a7 tl) (p4 tl)
def e3:List I->e1
 | []=>.nil
 | w::tl=>.cons w (a9 tl) (a7 tl) (e3 tl)
noncomputable def B1 (l:m2):List I:=m2.rec (motive:=fun _=>List I) [] (fun w _ _ ih=>w::ih) l
noncomputable def i5 (l:e1):List I:=e1.rec (motive:=fun _=>List I) [] (fun w _ _ _ ih=>w::ih) l
theorem O6 (ws:List I):B1 (p4 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::B1 (p4 tl)=w::tl;rw [ih]
theorem j9 (ws:List I):i5 (e3 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::i5 (e3 tl)=w::tl;rw [ih]
def R5 (ws:List I) (k:ℕ->e1->Bool):Bool:=List.rec (motive:=fun _=>(ℕ->ℕ->e1->Bool)->Bool) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun suf0 suf1 tl=>let nsuf0:=lor w.s0 suf0;let nsuf1:=lor w.s1 suf1;k nsuf0 nsuf1 (.cons w suf1 suf0 tl)) ws (fun suf0 _ l2=>k suf0 l2)
theorem Ar (ws:List I) (k:ℕ->e1->Bool) :
  R5 ws k=k (a7 ws) (e3 ws):=by
 have go:∀ (l:List I) (k2:ℕ->ℕ->e1->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->e1->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let f:=lor w.s0 suf0;
      let e:=lor w.s1 suf1;
       k f e (.cons w suf1 suf0 tl))
    l k2=k2 (a7 l) (a9 l) (e3 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [c5];rfl
 exact go ws (fun suf0 _ l2=>k suf0 l2)
def f3 (pz e:ℕ):List I->d5
 | []=>.nil
 | w::tl=>.cons w (beq (land (sub pz w.c) e) e) (a9 tl) (f3 pz e tl)
noncomputable def m5 (l:d5):List I:=d5.rec (motive:=fun _=>List I) [] (fun w _ _ _ ih=>w::ih) l
theorem m9 (pz e:ℕ) (ws:List I):m5 (f3 pz e ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::m5 (f3 pz e tl)=w::tl;rw [ih]
def Ay (pz e:ℕ) (ws:List I) (k:ℕ->d5->Bool):Bool:=List.rec (motive:=fun _=>(ℕ->ℕ->d5->Bool)->Bool) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun suf0 suf1 tl=>let nsuf0:=lor w.s0 suf0;let nsuf1:=lor w.s1 suf1;Bool.rec (k nsuf0 nsuf1 (.cons w false suf1 tl)) (k nsuf0 nsuf1 (.cons w true suf1 tl)) (beq (land (sub pz w.c) e) e)) ws (fun suf0 _ l1k=>k suf0 l1k)
theorem An (pz e:ℕ) (ws:List I) (k:ℕ->d5->Bool) :
  Ay pz e ws k=k (a7 ws) (f3 pz e ws):=by
 have go:∀ (l:List I) (k2:ℕ->ℕ->d5->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->d5->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let i:=lor w.s0 suf0;
      let f:=lor w.s1 suf1;
      Bool.rec
       (k i f (.cons w false suf1 tl))
       (k i f (.cons w true suf1 tl))
       (beq (land (sub pz w.c) e) e))
    l k2=k2 (a7 l) (a9 l) (f3 pz e l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih]
   cases h:beq (land (sub pz w.c) e) e <;> simp only [f3,a7,a9,h]
 exact go ws (fun suf0 _ l1k=>k suf0 l1k)
def K4 (ws:List I) (k:ℕ->m2->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->m2->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun suf0 tl=>let ns:=lor w.s0 suf0;k ns (.cons w suf0 tl))
  ws k
theorem K1 (ws:List I):∀ k,K4 ws k=k (a7 ws) (p4 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change K4 tl _=_;rw [ih];simp only [c5];rfl
def f6:List I->ℕ
 | []=>0
 | w::tl=>w.s1|||f6 tl
def g5:List I->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f6 tl)|||g5 tl
lemma J4 (l1 l2:List I):f6 (l1++l2)=f6 l1|||f6 l2:=by
 induction l1 with
 | nil=>simp [f6]
 | cons w tl ih=>simp [f6,ih,Nat.or_assoc]
lemma Q4 (l1 l2:List I):g5 (l1++l2)=(f6 l1&&&f6 l2)|||g5 l1|||g5 l2:=by
 induction l1 with
 | nil=>simp [f6,g5]
 | cons w tl ih =>
  simp only [List.cons_append,g5,f6,J4,ih];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases w.s1.testBit r <;> cases (f6 tl).testBit r <;> cases (f6 l2).testBit r <;> cases (g5 tl).testBit r <;> cases (g5 l2).testBit r <;> rfl
lemma Q0 (l:List I):f6 l.reverse=f6 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,J4,ih];simp [f6,Nat.or_comm]
lemma Ag (l:List I):g5 l.reverse=g5 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [List.reverse_cons,Q4,Q0,ih];simp only [f6,g5,Nat.or_zero,Nat.and_zero];rw [Nat.and_comm,Nat.or_comm]
lemma Ah (ws:List I) (r:ℕ) :
  (f6 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f6]
 | cons w tl ih=>simp [f6,ih]
lemma I5 (ws:List I) (r:ℕ) :
  (g5 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [g5,Nat.testBit_lor,Nat.testBit_land,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h
  rcases mem_cons.mp f with rfl | hw1' <;> rcases mem_cons.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw [Ah,List.any_eq_true];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw [Ah,List.any_eq_true];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def t8 (ws:List I) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=List.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma y6 (ws:List I):∀ s d k,
  t8 ws s d k=k (s|||f6 ws) (d|||(s&&&f6 ws)|||g5 ws):=by
 induction ws with
 | nil=>intro s d k;simp [t8,f6,g5]
 | cons w tl ih =>
  intro s d k;change t8 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw [ih]
  congr 1
  . simp only [f6,h9,Nat.or_assoc]
  . simp only [f6,g5,h9,h8]
    apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f6 tl).testBit r <;> cases (g5 tl).testBit r <;> rfl
noncomputable def Ap (ws:e1) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=e1.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Qh (ws:e1):∀ s d k,Ap ws s d k=t8 (i5 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def B4 (e:ℕ) (w:I):Bool:=beq (land e w.s0) 0||beq (land e w.a0) 0
def v4 (e:ℕ) (w:I):ℕ:=if beq (land e w.s0) 0 then (if beq (land e w.a0) 0 then w.s1 else w.a0) else w.s0
def m6 (e:ℕ):List I->ℕ
 | []=>0
 | w::tl=>v4 e w|||m6 e tl
lemma P0 (e:ℕ) (l1 l2:List I) :
  m6 e (l1++l2)=m6 e l1|||m6 e l2:=by
 induction l1 with
 | nil=>simp [m6]
 | cons w tl ih=>simp [m6,ih,Nat.or_assoc]
lemma Z4 (e:ℕ) (l:List I):m6 e l.reverse=m6 e l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,P0,ih];simp [m6,Nat.or_comm]
lemma Pn (e:ℕ) (ws:List I) (r:ℕ) :
  (m6 e ws).testBit r=ws.any (fun w=>(v4 e w).testBit r):=by
 induction ws with
 | nil=>simp [m6]
 | cons w tl ih=>simp [m6,ih]
def n3 (e:ℕ) (ws:List I) (f:ℕ) (k:ℕ->Bool):Bool:=List.rec (motive:=fun _=>ℕ->Bool) k (fun w _ ih f=>Bool.rec (Bool.rec false (ih (lor f w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor f w.a0)) (ih (lor f w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws f
lemma Q2 (e:ℕ) (ws:List I):∀ f k,
  n3 e ws f k=(ws.all (B4 e)&&k (f|||m6 e ws)):=by
 induction ws with
 | nil=>intro f k;simp [n3,m6]
 | cons w tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (n3 e tl (lor f w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (n3 e tl (lor f w.a0) k) (n3 e tl (lor f w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [d8,ih,all_cons,B4,v4,m6,h9,Nat.or_assoc]
  cases beq (land e w.s0) 0 <;> cases beq (land e w.a0) 0 <;> simp
noncomputable def E7 (e:ℕ) (ws:e1) (f:ℕ) (k:ℕ->Bool):Bool:=e1.rec (motive:=fun _=>ℕ->Bool) k (fun w _ _ _ ih f=>Bool.rec (Bool.rec false (ih (lor f w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor f w.a0)) (ih (lor f w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws f
lemma Qg (e:ℕ) (ws:e1):∀ f k,E7 e ws f k=n3 e (i5 ws) f k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (E7 e tl (lor f w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (E7 e tl (lor f w.a0) k) (E7 e tl (lor f w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [ih];rfl
def p3 (e:ℕ) (ws:List I):Bool:=t8 ws 0 0 fun _ d=>let once:=xor e d;n3 once ws 0 fun cov=>beq cov e
lemma Q3 (e:ℕ) (ws:List I) :
  p3 e ws=(ws.all (B4 (e^^^g5 ws))&&beq (m6 (e^^^g5 ws) ws) e):=by
 unfold p3;rw [y6,Q2];simp [p9]
noncomputable def J0 (l i h f:ℕ) (j k:List I) (e:e1):Bool :=
 t8 j h 0 fun s1 d1 =>
 t8 k s1 d1 fun s2 d2 =>
 Ap e s2 d2 fun _ d3 =>
  let once:=xor l d3;
   let go (cov0:ℕ):Bool :=
    n3 once j cov0 fun c1 =>
    n3 once k c1 fun c2 =>
    E7 once e c2 fun c3=>beq c3 l
   Bool.rec
    (Bool.rec false (go i) (beq (land once f) 0))
    (Bool.rec (go f) (go h) (beq (land once f) 0))
    (beq (land once i) 0)
def x8 (f e j k h i:ℕ):Bool:=let o0:=lor e j;Bool.rec (Bool.rec (let o1:=lor e k;Bool.rec (beq (lor o1 i) f) true (beq (lor o1 h) f)) true (beq (lor o0 i) f)) true (beq (lor o0 h) f)
def g8 (f h e:List I):List I:=f.reverse++(h.reverse++e)
lemma I6 (i:ℕ) (nw:I) (f h:List I) (e:e1) :
  J0 i nw.s0 nw.s1 nw.a0 f h e =
   p3 i (nw::g8 f h (i5 e)):=by
 unfold J0;rw [y6,y6,Qh,y6,Q3];have j :
   ((((0|||(nw.s1&&&f6 f)|||g5 f) |||
    ((nw.s1|||f6 f)&&&f6 h)|||g5 h) |||
    (((nw.s1|||f6 f)|||f6 h)&&&f6 (i5 e))|||g5 (i5 e))) =
   g5 (nw::g8 f h (i5 e)):=by
  simp only [g8,g5,f6,Q4,J4,Ag,Q0,h8,h9];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land,Nat.zero_testBit]
  cases nw.s1.testBit r <;> cases (f6 f).testBit r <;> cases (g5 f).testBit r <;>
  cases (f6 h).testBit r <;> cases (g5 h).testBit r <;>
  cases (f6 (i5 e)).testBit r <;> cases (g5 (i5 e)).testBit r <;> rfl
 rw [show xor i _=i^^^g5 (nw::g8 f h (i5 e)) from congrArg (i^^^·) j]
 set once:=i^^^g5 (nw::g8 f h (i5 e))
 simp only [d8,Qg,Q2,g8,all_cons,all_append,all_reverse,
  B4,v4,m6,P0,Z4,h9,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 simp [Nat.or_assoc]
noncomputable def Ak (ws:d5) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=d5.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Pz (ws:d5):∀ s d k,Ak ws s d k=t8 (m5 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
noncomputable def y8 (e:ℕ) (ws:d5) (f:ℕ) (k:ℕ->Bool):Bool:=d5.rec (motive:=fun _=>ℕ->Bool) k (fun w _ _ _ ih f=>Bool.rec (Bool.rec false (ih (lor f w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor f w.a0)) (ih (lor f w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws f
lemma Py (e:ℕ) (ws:d5):∀ f k,y8 e ws f k=n3 e (m5 ws) f k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (y8 e tl (lor f w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (y8 e tl (lor f w.a0) k) (y8 e tl (lor f w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [ih];rfl
noncomputable def I2 (j m k l:ℕ) (e:I) (h i:List I) (f:d5):Bool :=
 t8 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 t8 i s1 d1 fun s2 d2 =>
 Ak f s2 d2 fun _ d3 =>
 let once:=xor j d3;
  let go (cov0:ℕ):Bool :=
   Bool.rec
    (Bool.rec false
     (n3 once h (lor cov0 e.s0) fun c1 =>
      n3 once i c1 fun c2 =>
      y8 once f c2 fun c3=>beq c3 j)
     (beq (land once e.a0) 0))
    (Bool.rec
     (n3 once h (lor cov0 e.a0) fun c1 =>
      n3 once i c1 fun c2 =>
      y8 once f c2 fun c3=>beq c3 j)
     (n3 once h (lor cov0 e.s1) fun c1 =>
      n3 once i c1 fun c2 =>
      y8 once f c2 fun c3=>beq c3 j)
     (beq (land once e.a0) 0))
    (beq (land once e.s0) 0)
  Bool.rec
   (Bool.rec false (go m) (beq (land once l) 0))
   (Bool.rec (go l) (go k) (beq (land once l) 0))
   (beq (land once m) 0)
lemma w3 (j:ℕ) (nw e:I) (h i:List I) (f:d5) :
  I2 j nw.s0 nw.s1 nw.a0 e h i f =
   p3 j (nw::e::g8 h i (m5 f)):=by
 unfold I2;rw [y6,y6,Pz,y6,Q3];have k :
   ((((land nw.s1 e.s1|||(lor nw.s1 e.s1&&&f6 h)|||g5 h) |||
    ((lor nw.s1 e.s1|||f6 h)&&&f6 i)|||g5 i) |||
    (((lor nw.s1 e.s1|||f6 h)|||f6 i)&&&f6 (m5 f))|||g5 (m5 f))) =
   g5 (nw::e::g8 h i (m5 f)):=by
  simp only [g8,g5,f6,Q4,J4,Ag,Q0,h8,h9];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f6 h).testBit r <;>
  cases (g5 h).testBit r <;> cases (f6 i).testBit r <;> cases (g5 i).testBit r <;>
  cases (f6 (m5 f)).testBit r <;> cases (g5 (m5 f)).testBit r <;> rfl
 rw [show xor j _=j^^^g5 (nw::e::g8 h i (m5 f)) from congrArg (j^^^·) k]
 set once:=j^^^g5 (nw::e::g8 h i (m5 f))
 simp only [d8,Py,Q2,g8,all_cons,all_append,all_reverse,
  B4,v4,m6,P0,Z4,h9,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 cases beq (land once e.s0) 0 <;> cases beq (land once e.a0) 0 <;>
 simp [Nat.or_assoc]
def z5 (z:ℕ) (ws:List I):Bool:=List.rec (motive:=fun _=>Bool) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
theorem Sd (z:ℕ) (ws:List I):z5 z ws=(ws.map I.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (z5 z xs) true (beq z x.tt)=_;rw [d8,ih,List.map_cons,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def q4 (e z:ℕ) (ws:List I):Bool:=Bool.rec (Bool.rec (Bool.rec true false (z5 z ws)) false (beq z e)) false (beq z 0)
def k8 (z:ℕ) (ws:List I):Bool:=Bool.rec (Bool.rec true false (z5 z ws)) false (beq z 0)
def k9 (e z:ℕ) (ws:List I):Bool:=Bool.rec (Bool.rec true false (z5 z ws)) false (beq z e)
theorem Ab {e z:ℕ} {ws:List I} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map I.tt) :
  q4 e z ws=true:=by
 unfold q4;simp only [d8,Sd];have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:beq z e=false:=by
  cases h:beq z e
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map I.tt).contains z=false:=by
  cases h:(ws.map I.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,false_eq_true,↓reduceIte]
theorem Oa {e z:ℕ} {ws:List I} (h:q4 e z ws=true) :
  k8 z ws=true:=by
 unfold q4 at h;unfold k8;simp only [d8] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:z5 z ws <;> simp_all
theorem Ok {e z:ℕ} {ws:List I} (h:q4 e z ws=true) :
  k9 e z ws=true:=by
 unfold q4 at h;unfold k9;simp only [d8] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:z5 z ws <;> simp_all
def e8 (xs e:List I) (k:List I->Bool):Bool:=List.rec (motive:=fun _=>List I->Bool) (fun e=>k e) (fun x _ ih e=>ih (x::e)) xs e
theorem j4 (xs:List I):∀ e k,e8 xs e k=k (xs.reverse++e):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro e k;change e8 xs (x::e) k=_;rw [ih];simp
def r8 (target:ℕ) (ws:List I):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (beq a.tt target) (fun _ _ _=>false) t) ws
theorem Al (target:ℕ) (ws:List I):r8 target ws=(ws.map I.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [r8];rfl
  | cons _ _=>simp [r8]
def s3 (nb:Bool) (target e:ℕ) (ws:List I):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt target)) (fun b t2 _=>List.rec (motive:=fun _=>Bool) (Bool.rec (beq (lor a.tt b.tt) target) true (beq (land a.tt b.tt) target)) (fun _ _ _=>false) t2) t) ws
def v5 (nb:Bool) (f target e:ℕ) (ws:List I):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt target)) (fun b t2 _=>List.rec (motive:=fun _=>Bool) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) target) true (beq (land a.tt nbw) target)) true (beq (lor na b.tt) target)) true (beq (land na b.tt) target)) true (beq aob e)) true (beq ab e)) nb) true (beq aob target)) true (beq ab target)) true (beq b.tt target)) true (beq a.tt target)) (fun c t3 _=>List.rec (motive:=fun _=>Bool) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) target) true (beq (lor (land b.tt c.tt) a.tt) target)) true (beq (land (lor a.tt c.tt) b.tt) target)) true (beq (lor (land a.tt c.tt) b.tt) target)) true (beq (land aob c.tt) target)) true (beq (lor ab c.tt) target)) true (beq (lor aob c.tt) target)) true (beq (land ab c.tt) target)) true (beq c.tt target)) true (beq b.tt target)) true (beq a.tt target)) (fun _ _ _=>false) t3) t2) t) ws
def g6 (ws:List I):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
theorem t4 (ws:List I):g6 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g6 _+1=_+1;rw [ih]
def i3 (e tt i j h f l:ℕ) (a b:I) (k:I->Bool):Bool:=Nat.rec (motive:=fun _=>Bool) false (fun tt _=>Nat.rec (motive:=fun _=>Bool) false (fun i _=>Nat.rec (motive:=fun _=>Bool) false (fun j _=>Nat.rec (motive:=fun _=>Bool) false (fun h _=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>Nat.rec (motive:=fun _=>Bool) false (fun l _=>Nat.rec (motive:=fun _=>Bool) false (fun x _=>Nat.rec (motive:=fun _=>Bool) false (fun y _=>Nat.rec (motive:=fun _=>Bool) false (fun zc _=>Nat.rec (motive:=fun _=>Bool) false (fun znc _=>k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩) (add (xor e zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add l 1)) (add f 1)) (add h 1)) (add j 1)) (add i 1)) (add tt 1)
def i4 (e tt i j h f l:ℕ) (a b:I) (k:I->Bool):Bool:=Nat.rec (motive:=fun _=>Bool) false (fun tt _=>Nat.rec (motive:=fun _=>Bool) false (fun i _=>Nat.rec (motive:=fun _=>Bool) false (fun j _=>Nat.rec (motive:=fun _=>Bool) false (fun h _=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>Nat.rec (motive:=fun _=>Bool) false (fun l _=>Nat.rec (motive:=fun _=>Bool) false (fun x _=>Nat.rec (motive:=fun _=>Bool) false (fun y _=>Nat.rec (motive:=fun _=>Bool) false (fun zc _=>Nat.rec (motive:=fun _=>Bool) false (fun znc _=>k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩) (add (xor e zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add l 1)) (add f 1)) (add h 1)) (add j 1)) (add i 1)) (add tt 1)
def R1 (j k e ls pz:ℕ) (f:Bool) (h:ℕ->ℕ->List I->Bool) (ws:List I)
  (a:I) (l i:List I):Bool :=
 let tt:=xor j a.tt;
 Bool.rec false
  (let pz0:=sub pz a.c;
   Bool.rec false
    (Bool.rec false
     (let baseZ0:=lor (lor (a7 l) (a7 i)) a.a0;
      Nat.rec (motive:=fun _=>Bool) false (fun tt _ =>
      Nat.rec (motive:=fun _=>Bool) false (fun zlo _ =>
      Nat.rec (motive:=fun _=>Bool) false (fun zhi _ =>
       e8 l i fun r =>
        let nw:I:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
        Bool.rec (Bool.rec false
          (let pza:=sub pz0 a.c;
           Bool.rec false
            (Bool.rec false
             (Nat.rec (motive:=fun _=>Bool) false (fun pza _=>h tt pza (nw::a::r)) (add pza 1))
             (beq (lor baseZ0 a.s0) k))
            (beq (land pza e) e))
          f) true
         (Bool.rec false
          (Nat.rec (motive:=fun _=>Bool) false (fun pz0 _=>h tt pz0 (nw::r)) (add pz0 1))
          (beq baseZ0 k)))
       (add (xor k a.hi) 1)) (add (xor k a.lo) 1)) (add tt 1))
     (q4 j tt ws))
    (beq (land pz0 e) e))
  (x6 ls a.tt tt)
def z3 (j k i f ls pz:ℕ) (e:Bool) (h:ℕ->ℕ->List I->Bool) (ws:List I):List I->List I->Bool:=fun rem pre=>List.rec (motive:=fun _=>List I->Bool) (fun _=>false) (fun a post ih pre=>Bool.rec (ih (a::pre)) true (Bool.rec false (R1 j k i ls pz e h ws a pre post) (beq (lor f a.s1) k))) rem pre
noncomputable def D6 (o f e pz:ℕ) (j:ℕ->ℕ->List I->Bool) (ws:List I) (a b:I) (l h:ℕ) (k n:List I) (i:m2) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;Bool.rec false (Bool.rec false (let za0:=xor zs1 zs0;i3 e tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 n (B1 i) fun m=>e8 k m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pz0 _=>j nw.tt pz0 (nw::r)) (add pz0 1)) (k8 tt ws)) (beq (lor (lor l h) zs0) o)) (beq (land pz0 f) f)
noncomputable def D9 (k p f e pz:ℕ) (j:ℕ->ℕ->List I->Bool) (ws:List I) (a b:I) (n h:ℕ) (l o:List I) (i:m2) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;Bool.rec false (Bool.rec false (let za0:=xor zs1 zs0;i4 e tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 o (B1 i) fun m=>e8 l m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pz0 _=>j nw.tt pz0 (nw::r)) (add pz0 1)) (k9 k tt ws)) (beq (lor (lor n h) zs0) p)) (beq (land pz0 f) f)
noncomputable def E0 (k l h e ls pz:ℕ) (j:ℕ->ℕ->List I->Bool) (ws:List I)
  (m:m2) (i:List I) (f:ℕ):Bool :=
 m2.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
  (fun a _ rest ih i f =>
   Bool.rec (ih (a::i) (lor f a.s0)) true (m2.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 post ih2 mid pm0 =>
      Bool.rec (Bool.rec (ih2 (b::mid) (lor pm0 b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (D9 k l h e pz j ws a b pm0 suf0 i mid post tt) (g9 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (D6 l h e pz j ws a b pm0 suf0 i mid post tt) (g9 ls a.tt b.tt tt)))
     rest [] f))
  m i f
noncomputable def A9 (t q e f i sz pz:ℕ) (h:ℕ->ℕ->List I->Bool) (ws:List I)
  (n:Bool) (a b:I) (x s:ℕ) (u v:List I) (l:m2) (tt j o p:ℕ):Bool :=
 let zs1:=xor o p;
 let zs0:=land o zs1;
 let baseZ:=lor (lor x s) zs0;
  let mkC (k:I->List I->Bool):Bool :=
   Bool.rec false
    (let za0:=xor zs1 zs0;
     Bool.rec
      (i3 f tt o p zs0 zs1 za0 a b fun nw =>
       e8 v (B1 l) fun m=>e8 u m fun r=>k nw r)
      (i4 f tt o p zs0 zs1 za0 a b fun nw =>
       e8 v (B1 l) fun m=>e8 u m fun r=>k nw r)
      n)
    (Bool.rec (k8 tt ws) (k9 t tt ws) n)
  Bool.rec (Bool.rec (Bool.rec (Bool.rec false
    (let pzab:=sub (sub j a.c) b.c;
     Bool.rec false (mkC fun nw r=>Nat.rec (motive:=fun _=>Bool) false (fun pzab _=>h nw.tt pzab (nw::a::b::r)) (add pzab 1)) (beq (land pzab e) e))
    (ble (succ sz) i)) true (Bool.rec false
    (let pzb:=sub j b.c;
     Bool.rec false (mkC fun nw r=>Nat.rec (motive:=fun _=>Bool) false (fun pzb _=>h nw.tt pzb (nw::b::r)) (add pzb 1)) (beq (land pzb e) e))
    (beq (lor baseZ b.s0) q))) true (Bool.rec false
    (let pza:=sub j a.c;
     Bool.rec false (mkC fun nw r=>Nat.rec (motive:=fun _=>Bool) false (fun pza _=>h nw.tt pza (nw::a::r)) (add pza 1)) (beq (land pza e) e))
    (beq (lor baseZ a.s0) q))) true (Bool.rec false (mkC fun nw r=>Nat.rec (motive:=fun _=>Bool) false (fun j _=>h nw.tt j (nw::r)) (add j 1)) (beq baseZ q))
noncomputable def J5 (l m e f h sz ls pz:ℕ) (k:ℕ->ℕ->List I->Bool) (ws:List I) (n:m2) (j:List I) (i:ℕ):Bool:=m2.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false) (fun a _ rest ih j i=>Bool.rec (ih (a::j) (lor i a.s0)) true (m2.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false) (fun b suf0 post ih2 mid pm0=>Bool.rec (Bool.rec (ih2 (b::mid) (lor pm0 b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;A9 l m e f h sz pz k ws true a b pm0 suf0 j mid post tt pz0 zlo zhi) (beq (land pz0 e) e)) (g9 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;A9 l m e f h sz pz k ws false a b pm0 suf0 j mid post tt pz0 zlo zhi) (beq (land pz0 e) e)) (g9 ls a.tt b.tt tt))) rest [] i)) n j i
noncomputable def x3 (ls:ℕ)
  (e f:I->I->ℕ->ℕ->ℕ->ℕ->List I->List I->e1->ℕ->Bool)
  (l2:e1):Bool :=
 let inFree (a:I) (pre:List I) (rem:e1) (pre1 pre0:ℕ):Bool :=
  e1.rec (motive:=fun _=>List I->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f a b pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (e a b pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt)))
   rem [] pre1 pre0
 let inLt (a:I) (pre:List I) (rem:e1) (pre1 pre0:ℕ):Bool :=
  e1.rec (motive:=fun _=>List I->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (f a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
      (Bool.rec (f a b pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt)) true (e a b pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt)))
      (beq b.tt ls)))
   rem [] pre1 pre0
 let inGt (a:I) (pre:List I) (rem:e1) (pre1 pre0:ℕ):Bool :=
  e1.rec (motive:=fun _=>List I->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f a b pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (e a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
       false (ble b.tt ls))
      (e a b pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt))
      (beq b.tt ls)))
   rem [] pre1 pre0
 let inLtNE (a:I) (pre:List I) (rem:e1) (pre1 pre0:ℕ):Bool :=
  e1.rec (motive:=fun _=>List I->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (f a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)))
   rem [] pre1 pre0
 let inGtNE (a:I) (pre:List I) (rem:e1) (pre1 pre0:ℕ):Bool :=
  e1.rec (motive:=fun _=>List I->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f a b pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (e a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
      false (ble b.tt ls)))
   rem [] pre1 pre0
 Bool.rec
  (e1.rec (motive:=fun _=>Bool) false
   (fun a _ _ rest _ =>
    Bool.rec
     (e1.rec (motive:=fun _=>List I->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ rest ih pre pre1 pre0 =>
       Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
         (Bool.rec
          (inGt a pre rest pre1 pre0) (inLt a pre rest pre1 pre0) (ble a.tt ls))
         (inFree a pre rest pre1 pre0)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (e1.rec (motive:=fun _=>List I->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ rest2 ih pre pre1 pre0 =>
        Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec
          (inGtNE a2 pre rest2 pre1 pre0) (inLtNE a2 pre rest2 pre1 pre0) (ble a2.tt ls)))
       rest [a] a.s1 a.s0) true (inFree a [] rest 0 0))
     (beq a.tt ls))
   l2)
  (e1.rec (motive:=fun _=>List I->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ rest ih pre pre1 pre0 =>
    Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (inFree a pre rest pre1 pre0))
   l2 [] 0 0)
  (beq ls 0)
noncomputable def E4 (ls:ℕ)
  (e f:I->Bool->I->Bool->ℕ->ℕ->List I->List I->d5->ℕ->Bool)
  (l1:d5):Bool :=
 let inFree (a:I) (ka:Bool) (pre:List I) (rem:d5) (pre1:ℕ):Bool :=
  d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (f a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (e a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
   rem [] pre1
 let inLt (a:I) (ka:Bool) (pre:List I) (rem:d5) (pre1:ℕ):Bool :=
  d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (f a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      (Bool.rec (f a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt)) true (e a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
      (beq b.tt ls)))
   rem [] pre1
 let inGt (a:I) (ka:Bool) (pre:List I) (rem:d5) (pre1:ℕ):Bool :=
  d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (f a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (e a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
       false (ble b.tt ls))
      (e a ka b kb pm1 suf1 pre mid post (land a.tt b.tt))
      (beq b.tt ls)))
   rem [] pre1
 let inLtNE (a:I) (ka:Bool) (pre:List I) (rem:d5) (pre1:ℕ):Bool :=
  d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (f a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls)))
   rem [] pre1
 let inGtNE (a:I) (ka:Bool) (pre:List I) (rem:d5) (pre1:ℕ):Bool :=
  d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (f a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (e a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      false (ble b.tt ls)))
   rem [] pre1
 Bool.rec
  (d5.rec (motive:=fun _=>Bool) false
   (fun a ka _ rest _ =>
    Bool.rec
     (d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
      (fun a ka _ rest ih pre pre1 =>
       Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (Bool.rec
         (Bool.rec
          (inGt a ka pre rest pre1) (inLt a ka pre rest pre1) (ble a.tt ls))
         (inFree a ka pre rest pre1)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
       (fun a2 ka2 _ rest2 ih pre pre1 =>
        Bool.rec (ih (a2::pre) (lor pre1 a2.s1)) true (Bool.rec
          (inGtNE a2 ka2 pre rest2 pre1) (inLtNE a2 ka2 pre rest2 pre1) (ble a2.tt ls)))
       rest [a] a.s1) true (inFree a ka [] rest 0))
     (beq a.tt ls))
   l1)
  (d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
   (fun a ka _ rest ih pre pre1 =>
    Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (inFree a ka pre rest pre1))
   l1 [] 0)
  (beq ls 0)
noncomputable def E2 (e:ℕ) (i:ℕ->ℕ->List I->Bool) (ws:List I) (a b:I) (j k:List I) (h:d5) (tt f:ℕ):Bool:=Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;let za0:=xor zs1 zs0;i3 e tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 k (m5 h) fun m=>e8 j m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>i nw.tt f (nw::r)) (add f 1)) (k8 tt ws)
noncomputable def E6 (j e:ℕ) (i:ℕ->ℕ->List I->Bool) (ws:List I) (a b:I) (k l:List I) (h:d5) (tt f:ℕ):Bool:=Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;let za0:=xor zs1 zs0;i4 e tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 l (m5 h) fun m=>e8 k m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>i nw.tt f (nw::r)) (add f 1)) (k9 j tt ws)
noncomputable def y7 (q h f:ℕ) (l:ℕ->ℕ->List I->Bool) (ws:List I) (a b e:I) (i:ℕ) (o p:List I) (j:d5) (tt t n s k:ℕ):Bool:=let pzk:=sub t e.c;Bool.rec false (let zs0:=land n k;let za0:=xor k zs0;Bool.rec false (Bool.rec false (Bool.rec false (i3 f tt n s zs0 k za0 a b fun nw=>e8 p (m5 j) fun m=>e8 o m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzk _=>l nw.tt pzk (nw::e::r)) (add pzk 1)) (k8 tt ws)) (I2 q zs0 k za0 e o p j)) (x8 q i zs0 za0 e.s0 e.a0)) (beq (land pzk h) h)
noncomputable def y9 (n s h f:ℕ) (l:ℕ->ℕ->List I->Bool) (ws:List I) (a b e:I) (i:ℕ) (p q:List I) (j:d5) (tt u o t k:ℕ):Bool:=let pzk:=sub u e.c;Bool.rec false (let zs0:=land o k;let za0:=xor k zs0;Bool.rec false (Bool.rec false (Bool.rec false (i4 f tt o t zs0 k za0 a b fun nw=>e8 q (m5 j) fun m=>e8 p m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzk _=>l nw.tt pzk (nw::e::r)) (add pzk 1)) (k9 n tt ws)) (I2 s zs0 k za0 e p q j)) (x8 s i zs0 za0 e.s0 e.a0)) (beq (land pzk h) h)
noncomputable def P9 (l f e:ℕ) (j:ℕ->ℕ->List I->Bool) (ws:List I) (a b:I) (p q:List I) (i:d5) (tt o k n h:ℕ):Bool:=let pzab:=sub (sub o a.c) b.c;Bool.rec false (let zs0:=land k h;Bool.rec false (Bool.rec false (let za0:=xor h zs0;i3 e tt k n zs0 h za0 a b fun nw=>e8 q (m5 i) fun m=>e8 p m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzab _=>j nw.tt pzab (nw::a::b::r)) (add pzab 1)) (k8 tt ws)) (beq (lor l zs0) l)) (beq (land pzab f) f)
noncomputable def Q1 (k n f e:ℕ) (j:ℕ->ℕ->List I->Bool) (ws:List I) (a b:I) (q s:List I) (i:d5) (tt p l o h:ℕ):Bool:=let pzab:=sub (sub p a.c) b.c;Bool.rec false (let zs0:=land l h;Bool.rec false (Bool.rec false (let za0:=xor h zs0;i4 e tt l o zs0 h za0 a b fun nw=>e8 s (m5 i) fun m=>e8 q m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzab _=>j nw.tt pzab (nw::a::b::r)) (add pzab 1)) (k9 k tt ws)) (beq (lor n zs0) n)) (beq (land pzab f) f)
noncomputable def D3 (n f e pz:ℕ) (j:ℕ->ℕ->List I->Bool) (ws:List I) (a b:I) (l h:ℕ) (k m:List I) (i:d5) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (E2 e j ws a b k m i tt pz0) (beq (lor (lor l h) (xor (land a.lo b.lo) (land a.hi b.hi))) n)) (beq (land pz0 f) f)
noncomputable def D5 (k o f e pz:ℕ) (j:ℕ->ℕ->List I->Bool) (ws:List I) (a b:I) (m h:ℕ) (l n:List I) (i:d5) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (E6 k e j ws a b l n i tt pz0) (beq (lor (lor m h) (xor (lor a.lo b.lo) (lor a.hi b.hi))) o)) (beq (land pz0 f) f)
noncomputable def u6 (k f e pz:ℕ) (j:ℕ->ℕ->List I->Bool) (ws:List I) (a b h:I) (o l:ℕ) (m n:List I) (i:d5) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let other1:=lor o l;let baseZ:=lor other1 zs1;Bool.rec (Bool.rec false (y7 k f e j ws a b h other1 m n i tt pz0 zlo zhi zs1) (beq (lor baseZ h.s1) k)) true (Bool.rec false (E2 e j ws a b m n i tt pz0) (beq baseZ k))) (beq (land pz0 f) f)
noncomputable def u7 (k l f e pz:ℕ) (j:ℕ->ℕ->List I->Bool) (ws:List I) (a b h:I) (p m:ℕ) (n o:List I) (i:d5) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let other1:=lor p m;let baseZ:=lor other1 zs1;Bool.rec (Bool.rec false (y9 k l f e j ws a b h other1 n o i tt pz0 zlo zhi zs1) (beq (lor baseZ h.s1) l)) true (Bool.rec false (E6 k e j ws a b n o i tt pz0) (beq baseZ l))) (beq (land pz0 f) f)
noncomputable def o7 (k f e pz:ℕ) (j:Bool) (i:ℕ->ℕ->List I->Bool) (ws:List I) (a:I) (ka:Bool) (b:I) (kb:Bool) (o n:ℕ) (l m:List I) (h:d5) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let other1:=lor o n;let baseZ:=lor other1 zs1;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (P9 k f e i ws a b l m h tt pz0 zlo zhi zs1) j) true (Bool.rec false (Bool.rec false (y7 k f e i ws a b b other1 l m h tt pz0 zlo zhi zs1) (beq (lor baseZ b.s1) k)) kb)) true (Bool.rec false (Bool.rec false (y7 k f e i ws a b a other1 l m h tt pz0 zlo zhi zs1) (beq (lor baseZ a.s1) k)) ka)) true (Bool.rec false (E2 e i ws a b l m h tt pz0) (beq baseZ k))) (beq (land pz0 f) f)
noncomputable def o8 (j l f e pz:ℕ) (k:Bool) (i:ℕ->ℕ->List I->Bool) (ws:List I) (a:I) (ka:Bool) (b:I) (kb:Bool) (p o:ℕ) (m n:List I) (h:d5) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let other1:=lor p o;let baseZ:=lor other1 zs1;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Q1 j l f e i ws a b m n h tt pz0 zlo zhi zs1) k) true (Bool.rec false (Bool.rec false (y9 j l f e i ws a b b other1 m n h tt pz0 zlo zhi zs1) (beq (lor baseZ b.s1) l)) kb)) true (Bool.rec false (Bool.rec false (y9 j l f e i ws a b a other1 m n h tt pz0 zlo zhi zs1) (beq (lor baseZ a.s1) l)) ka)) true (Bool.rec false (E6 j e i ws a b m n h tt pz0) (beq baseZ l))) (beq (land pz0 f) f)
noncomputable def Q5 (i j f e ls pz:ℕ) (h:ℕ->ℕ->List I->Bool) (ws:List I) (l1:d5):Bool :=
 let doA (a:I) (ka:Bool) (b:I) (kb:Bool) (pm1 suf1:ℕ) (pre mid:List I) (post:d5) (tt:ℕ):Bool :=
  Bool.rec
   (Bool.rec
    (D3 j f e pz h ws a b pm1 suf1 pre mid post tt)
    (u6 j f e pz h ws a b b pm1 suf1 pre mid post tt)
    kb)
   (Bool.rec
    (u6 j f e pz h ws a b a pm1 suf1 pre mid post tt)
    (o7 j f e pz false h ws a true b true pm1 suf1 pre mid post tt)
    kb)
   ka
 let doO (a:I) (ka:Bool) (b:I) (kb:Bool) (pm1 suf1:ℕ) (pre mid:List I) (post:d5) (tt:ℕ):Bool :=
  Bool.rec
   (Bool.rec
    (D5 i j f e pz h ws a b pm1 suf1 pre mid post tt)
    (u7 i j f e pz h ws a b b pm1 suf1 pre mid post tt)
    kb)
   (Bool.rec
    (u7 i j f e pz h ws a b a pm1 suf1 pre mid post tt)
    (o8 i j f e pz false h ws a true b true pm1 suf1 pre mid post tt)
    kb)
   ka
 let inFree (a:I) (ka:Bool) (pre:List I) (rem:d5) (pre1:ℕ):Bool :=
  d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec
     (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true
      (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt)))
     true
     (doA a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
   rem [] pre1
 let inLt (a:I) (ka:Bool) (pre:List I) (rem:d5) (pre1:ℕ):Bool :=
  d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (doO a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      (Bool.rec (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt)) true (doA a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
      (beq b.tt ls)))
   rem [] pre1
 let inGt (a:I) (ka:Bool) (pre:List I) (rem:d5) (pre1:ℕ):Bool :=
  d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (doA a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
       false (ble b.tt ls))
      (doA a ka b kb pm1 suf1 pre mid post (land a.tt b.tt))
      (beq b.tt ls)))
   rem [] pre1
 let inLtNE (a:I) (ka:Bool) (pre:List I) (rem:d5) (pre1:ℕ):Bool :=
  d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (doO a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls)))
   rem [] pre1
 let inGtNE (a:I) (ka:Bool) (pre:List I) (rem:d5) (pre1:ℕ):Bool :=
  d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (doA a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      false (ble b.tt ls)))
   rem [] pre1
 Bool.rec
  (d5.rec (motive:=fun _=>Bool) false
   (fun a ka _ rest _ =>
    Bool.rec
     (d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
      (fun a ka _ rest ih pre pre1 =>
       Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (Bool.rec
         (Bool.rec
          (inGt a ka pre rest pre1) (inLt a ka pre rest pre1) (ble a.tt ls))
         (inFree a ka pre rest pre1)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
       (fun a2 ka2 _ rest2 ih pre pre1 =>
        Bool.rec (ih (a2::pre) (lor pre1 a2.s1)) true (Bool.rec
          (inGtNE a2 ka2 pre rest2 pre1) (inLtNE a2 ka2 pre rest2 pre1) (ble a2.tt ls)))
       rest [a] a.s1) true (inFree a ka [] rest 0))
     (beq a.tt ls))
   l1)
  (d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
   (fun a ka _ rest ih pre pre1 =>
    Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (inFree a ka pre rest pre1))
   l1 [] 0)
  (beq ls 0)
noncomputable def B6 (j k f e i ls pz:ℕ) (h:ℕ->ℕ->List I->Bool) (ws:List I) (l:d5):Bool:=Bool.rec (Q5 j k f e ls pz h ws l) (E4 ls (o7 k f e pz true h ws) (o8 j k f e pz true h ws) l) (beq i k)
noncomputable def F1 (i j f e ls pz:ℕ) (h:ℕ->ℕ->List I->Bool) (ws:List I) (l2:e1):Bool :=
 let bOneG (isOr:Bool) (a b:I) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List I) (post:e1) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let zs0:=land zlo zs1;
  let base0:=lor (lor pm0 suf0) zs0;
   Bool.rec (Bool.rec (Bool.rec false
     (let pzb:=sub pz0 b.c;
      Bool.rec false
       (Bool.rec false
        (let za0:=xor zs1 zs0;
         Bool.rec
          (i3 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e8 mid (i5 post) fun m=>e8 pre m fun r=>h tt pzb (nw::b::r))
          (i4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e8 mid (i5 post) fun m=>e8 pre m fun r=>h tt pzb (nw::b::r))
          isOr)
        (Bool.rec (k8 tt ws) (k9 i tt ws) isOr))
       (beq (land pzb f) f))
     (beq (lor base0 b.s0) j)) true (Bool.rec false
     (let pza:=sub pz0 a.c;
      Bool.rec false
       (Bool.rec false
        (let za0:=xor zs1 zs0;
         Bool.rec
          (i3 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e8 mid (i5 post) fun m=>e8 pre m fun r=>h tt pza (nw::a::r))
          (i4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e8 mid (i5 post) fun m=>e8 pre m fun r=>h tt pza (nw::a::r))
          isOr)
        (Bool.rec (k8 tt ws) (k9 i tt ws) isOr))
       (beq (land pza f) f))
     (beq (lor base0 a.s0) j))) true (let other1:=lor pm1 suf1;
     Bool.rec false
      (let za0:=xor zs1 zs0;
       Bool.rec false
        (Bool.rec false
         (Bool.rec false
          (Bool.rec
           (i3 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            e8 mid (i5 post) fun m=>e8 pre m fun r=>h tt pz0 (nw::r))
           (i4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            e8 mid (i5 post) fun m=>e8 pre m fun r=>h tt pz0 (nw::r))
           isOr)
          (Bool.rec (k8 tt ws) (k9 i tt ws) isOr))
         (J0 j zs0 zs1 za0 pre mid post))
        (Bool.rec (beq (lor other1 za0) j) true (beq (lor other1 zs0) j)))
      (beq (lor other1 zs1) j))
 let doAnd (a b:I) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List I) (post:e1) (tt:ℕ):Bool :=
  let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 pm0 suf0 pre mid post tt pz0 zlo zhi)
    (beq (land pz0 f) f)
 let doOr (a b:I) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List I) (post:e1) (tt:ℕ):Bool :=
  let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 pm0 suf0 pre mid post tt pz0 zlo zhi)
    (beq (land pz0 f) f)
 x3 ls doAnd doOr l2
noncomputable def F2 (l j e f ls pz:ℕ) (i:Bool) (h:ℕ->ℕ->List I->Bool) (ws:List I) (l2:e1):Bool :=
 let bOneG (isOr:Bool) (a b:I) (pm1 suf1:ℕ) (pre mid:List I) (post:e1) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let baseZ:=lor (lor pm1 suf1) zs1;
   let mkC (k:I->List I->Bool):Bool :=
    Bool.rec false
     (let zs0:=land zlo zs1;
      let za0:=xor zs1 zs0;
       Bool.rec
        (i3 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
         e8 mid (i5 post) fun m=>e8 pre m fun r=>k nw r)
        (i4 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
         e8 mid (i5 post) fun m=>e8 pre m fun r=>k nw r)
        isOr)
     (Bool.rec (k8 tt ws) (k9 l tt ws) isOr)
   Bool.rec (Bool.rec (Bool.rec (let pzab:=sub (sub pz0 a.c) b.c;
     Bool.rec false
      (mkC fun nw r =>
       Bool.rec
        (h tt pzab (nw::a::b::r))
        (Bool.rec false (h tt pzab (nw::a::b::r)) (p3 j (nw::a::b::r)))
        i)
      (beq (land pzab e) e)) true (Bool.rec false
     (let pzb:=sub pz0 b.c;
      Bool.rec false (mkC fun nw r=>h tt pzb (nw::b::r)) (beq (land pzb e) e))
     (beq (lor baseZ b.s1) j))) true (Bool.rec false
     (let pza:=sub pz0 a.c;
      Bool.rec false (mkC fun nw r=>h tt pza (nw::a::r)) (beq (land pza e) e))
     (beq (lor baseZ a.s1) j))) true (Bool.rec false (mkC fun nw r=>h tt pz0 (nw::r)) (beq baseZ j))
 let doAnd (a b:I) (pm1 suf1 _ _:ℕ) (pre mid:List I) (post:e1) (tt:ℕ):Bool :=
  let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 let doOr (a b:I) (pm1 suf1 _ _:ℕ) (pre mid:List I) (post:e1) (tt:ℕ):Bool :=
  let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 x3 ls doAnd doOr l2
noncomputable def J8 (i target j h e nk:ℕ) (f:ℕ->ℕ->List I->Bool) (ls pz:ℕ) (ws:List I):Bool:=let sz:=g6 ws;let maxNext:=succ nk;Bool.rec (Bool.rec false (K4 ws fun wsCut0 l0=>Bool.rec false (Bool.rec (J5 i j h e maxNext sz ls pz f ws l0 [] 0) (E0 i j h e ls pz f ws l0 [] 0) (beq sz (succ maxNext))) (beq wsCut0 j)) (ble sz (succ maxNext))) true (r8 target ws)
noncomputable def K2 (h target k f e nk:ℕ) (i j:ℕ->ℕ->List I->Bool) (ls pz:ℕ) (ws:List I):Bool:=let sz:=g6 ws;let maxNext:=succ nk;Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (R5 ws fun wsCut0 l2=>Bool.rec (z3 h k f wsCut0 ls pz true i ws ws []) true (F2 h k f e ls pz (beq (succ (succ sz)) maxNext) j ws l2)) (Ay pz f ws fun wsCut0 l1k=>Bool.rec (z3 h k f wsCut0 ls pz true i ws ws []) true (B6 h k f e wsCut0 ls pz j ws l1k)) (beq (succ sz) maxNext)) (R5 ws fun wsCut0 l2=>Bool.rec (z3 h k f wsCut0 ls pz false i ws ws []) true (F1 h k f e ls pz j ws l2)) (beq sz maxNext)) (K4 ws fun wsCut0 l0=>Bool.rec false (E0 h k f e ls pz i ws l0 [] 0) (beq wsCut0 k)) (beq sz (succ maxNext))) (ble sz (succ maxNext))) true (r8 target ws)
noncomputable def t0 (h target e i f:ℕ):ℕ->(ℕ->ℕ->List I->Bool)×(ℕ->ℕ->List I->Bool):=let laneOnes:=shiftRight f 5;Nat.rec (motive:=fun _=>(ℕ->ℕ->List I->Bool)×(ℕ->ℕ->List I->Bool)) (fun _ _ ws=>r8 target ws,fun _ _ ws=>r8 target ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->List I->Bool)×(ℕ->ℕ->List I->Bool)) (fun _ _ ws=>s3 false target e ws,fun _ _ ws=>s3 true target e ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->List I->Bool)×(ℕ->ℕ->List I->Bool)) (fun _ _ ws=>v5 false h target e ws,fun _ _ ws=>v5 true h target e ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->List I->Bool)×(ℕ->ℕ->List I->Bool)) (fun ih0 ih1=>(J8 h target i f laneOnes (succ (succ k2)) ih0,K2 h target i f laneOnes (succ (succ k2)) ih0 ih1)) ih) k1) k)
noncomputable def j3 (h target e i f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List I):Bool:=if nb then (t0 h target e i f k).2 ls pz ws else (t0 h target e i f k).1 ls pz ws
theorem I8 (h target f i e k:ℕ) :
  t0 h target f i e (k+3) =
   (J8 h target i e (shiftRight e 5) (k+2)
    (t0 h target f i e (k+2)).1,
    K2 h target i e (shiftRight e 5) (k+2)
    (t0 h target f i e (k+2)).1
    (t0 h target f i e (k+2)).2):=by
 rfl
def x5 (h:ℕ) (e f:Bool) (ls pz:ℕ) (c:List I):List h7:=if e then (if beq (c6 false c) h then [⟨ls,pz,c⟩] else []) else if f then (if p3 h c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def i9 (l i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List I)
  (a b:I) (sa sb j:ℕ) (r k:List I) (h:Bool):List h7 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !g9 ls a.tt b.tt tt then [] else
 let pz0:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land pz0 f) f then [] else
 if !(if h then k9 l tt ws else k8 tt ws) then [] else
 let x:=if h then land a.a b.a else lor a.a b.a
 let y:=if h then lor a.b b.b else land a.b b.b
 let zc:=lor x y
 let laneOnes:=shiftRight f 5
 let znc:=xor laneOnes zc
 let zlo:=if h then lor a.lo b.lo else land a.lo b.lo
 let zhi:=if h then lor a.hi b.hi else land a.hi b.hi
 let zs1:=xor zlo zhi
 let zs0:=land zlo zs1
 let za0:=xor zs1 zs0
 let nw:I:=⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
 let other:=lor j (c6 d k)
 let baseZ:=lor other (if d then zs1 else zs0)
 (if ble (sub sz 1) e&&beq baseZ i &&
   (!(d&&beq sz e)||(beq (lor other zs0) i||beq (lor other za0) i))
  then x5 i false (d&&beq sz e) tt pz0 (nw::r) else []) ++
 (let pza:=sub pz0 a.c
  if ble sz e&&beq (land pza f) f &&
   ((d&&beq sz e)||beq (lor baseZ sa) i) &&
   (!(d&&beq (succ sz) e)||x8 i other zs0 za0 a.s0 a.a0)
  then x5 i (d&&beq sz e) (d&&beq (succ sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=sub pz0 b.c
  if ble sz e&&beq (land pzb f) f &&
   ((d&&beq sz e)||beq (lor baseZ sb) i) &&
   (!(d&&beq (succ sz) e)||x8 i other zs0 za0 b.s0 b.a0)
  then x5 i (d&&beq sz e) (d&&beq (succ sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=sub (sub pz0 a.c) b.c
  if ble (succ sz) e&&beq (land pzab f) f
  then x5 i (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt pzab (nw::a::b::r) else [])
def j1 (h i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List I) (a:I) (sa:ℕ) (j:List I) :
  List I->List I->ℕ->List h7
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=e2 d b
  let r:=g8 j mid post
  i9 h i f d e sz ls pz ws a b sa sb pmCut r post false ++
  i9 h i f d e sz ls pz ws a b sa sb pmCut r post true ++
  j1 h i f d e sz ls pz ws a sa j post (b::mid) (lor pmCut sb)
def i1 (h i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List I):List I->List I->ℕ->List h7
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=e2 d a
  j1 h i f d e sz ls pz ws a sa pre rest [] preCut ++
  i1 h i f d e sz ls pz ws rest (a::pre) (lor preCut sa)
def A8 (i j e:ℕ) (f sz ls pz:ℕ) (ws:List I) (a:I) (h:ℕ) (r k:List I):List h7 :=
 let tt:=xor i a.tt
 if !x6 ls a.tt tt then [] else
 let pz0:=sub pz a.c
 if !beq (land pz0 e) e then [] else
 if !q4 i tt ws then [] else
 let zlo:=xor j a.lo
 let zhi:=xor j a.hi
 let nw:I:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor h (c6 false k)) a.a0
 (if ble sz f&&beq baseZ0 j then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=sub pz0 a.c
  if ble (succ sz) f&&beq (land pza e) e&&beq (lor baseZ0 a.s0) j
  then [⟨tt,pza,nw::a::r⟩] else [])
def s6 (h i f:ℕ) (e sz ls pz:ℕ) (ws:List I):List I->List I->ℕ->List h7
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  A8 h i f e sz ls pz ws a preCut0 (pre.reverse++post) post ++
  s6 h i f e sz ls pz ws post (a::pre) (lor preCut0 a.s0)
def r9 (f h e nk:ℕ) (p:Bool×h7):List (Bool×h7) :=
 let sz:=g6 p.2.ws
 let maxNext:=succ nk
 if !p.1||beq sz (succ maxNext) then
  if beq (c6 false p.2.ws) h then
   (i1 f h e false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i1 f h e true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (s6 f h e maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma k0 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma k3 (i:ℕ) (e h:Bool) (ls pz:ℕ) (c:List I) (f:h7->Bool) :
  (x5 i e h ls pz c).any f =
   if e then (beq (c6 false c) i&&f ⟨ls,pz,c⟩)
   else if h then (p3 i c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold x5;cases e <;> cases h <;> cases beq (c6 false c) i <;> cases p3 i c <;> simp
lemma I3 (nw a b:I) (f h e:List I) :
  c6 false (nw::a::b::g8 f h e) =
   lor (a7 (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g8,l4,m4,w6,P4,e2,d8,h9];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (c6 false f).testBit r <;> cases (c6 false h).testBit r <;> cases (c6 false e).testBit r <;> rfl
lemma w4 (nw a:I) (f h e:List I) :
  c6 false (nw::a::g8 f h e) =
   lor (lor (lor (lor (a7 f) (a7 h)) (a7 e)) nw.s0) a.s0:=by
 simp only [g8,l4,m4,w6,P4,e2,d8,h9];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (c6 false f).testBit r <;> cases (c6 false h).testBit r <;> cases (c6 false e).testBit r <;> rfl
theorem Pi (p o f e ls pz:ℕ) (m:ℕ->ℕ->List I->Bool)
  (ws:List I) (a b:I) (n:ℕ) (q r i:List I) :
  (Bool.rec false
   (D6 o f (shiftRight f 5) pz m ws a b n (a7 i) q r (p4 i) (land a.tt b.tt))
   (g9 ls a.tt b.tt (land a.tt b.tt))) =
  (i9 p o f false e (succ e) ls pz ws a b a.s0 b.s0 n (g8 q r i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold D6 i3 i9 g8;simp only [c5,d8,j4,O6,l4,k3,Bool.false_and,false_eq_true,↓reduceIte];have l:ble (sub (succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1<=e;omega)
 have k:ble (succ e) e=false:=by
  cases h:ble (succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:ble (succ (succ e)) e=false:=by
  cases h:ble (succ (succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases g9 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,false_eq_true]
   cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
   . simp
   . simp only [↓reduceIte,Bool.not_true,false_eq_true]
     cases k8 (land a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,Bool.not_true,false_eq_true,l,k,j,
        Bool.true_and,Bool.false_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true,
        any_append,any_nil,Bool.or_false,k0,k3]
       cases beq (lor (lor n (c6 false i)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) o <;> simp
theorem Pp (m p f e ls pz:ℕ) (n:ℕ->ℕ->List I->Bool)
  (ws:List I) (a b:I) (o:ℕ) (q r i:List I) :
  (Bool.rec false
   (D9 m p f (shiftRight f 5) pz n ws a b o (a7 i) q r (p4 i) (lor a.tt b.tt))
   (g9 ls a.tt b.tt (lor a.tt b.tt))) =
  (i9 m p f false e (succ e) ls pz ws a b a.s0 b.s0 o (g8 q r i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold D9 i4 i9 g8;simp only [c5,d8,j4,O6,l4,k3,Bool.false_and,false_eq_true,↓reduceIte];have l:ble (sub (succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1<=e;omega)
 have k:ble (succ e) e=false:=by
  cases h:ble (succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:ble (succ (succ e)) e=false:=by
  cases h:ble (succ (succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases g9 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,false_eq_true]
   cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
   . simp
   . simp only [↓reduceIte,Bool.not_true,false_eq_true]
     cases k9 m (lor a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,Bool.not_true,false_eq_true,l,k,j,
        Bool.true_and,Bool.false_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true,
        any_append,any_nil,Bool.or_false,k0,k3]
       cases beq (lor (lor o (c6 false i)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) p <;> simp
theorem I9 (i n e f ls pz:ℕ) (h:ℕ->ℕ->List I->Bool) (ws:List I) :
  ∀ o j m,
   E0 i n e (shiftRight e 5) ls pz h ws (p4 o) j m =
    (i1 i n e false f (succ f) ls pz ws o j m).any (fun s=>h s.ls s.pz s.ws):=by
 have p:∀ a j o l k,
   m2.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
    (fun b suf0 post ih2 l k =>
     Bool.rec (Bool.rec (ih2 (b::l) (lor k b.s0)) true (e9 (lor a.tt b.tt) fun tt=>Bool.rec false (D9 i n e (shiftRight e 5) pz h ws a b k suf0 j l post tt) (g9 ls a.tt b.tt tt))) true (e9 (land a.tt b.tt) fun tt=>Bool.rec false (D6 n e (shiftRight e 5) pz h ws a b k suf0 j l post tt) (g9 ls a.tt b.tt tt)))
    (p4 o) l k =
   (j1 i n e false f (succ f) ls pz ws a a.s0 j o l k).any (fun s=>h s.ls s.pz s.ws):=by
  intro a j o;induction o with
  | nil=>intro _ _;rfl
  | cons b post ih =>
   intro l k;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e9 (lor a.tt b.tt) fun tt=>Bool.rec false (D9 i n e (shiftRight e 5) pz h ws a b k (a7 post) j l (p4 post) tt) (g9 ls a.tt b.tt tt))) true (e9 (land a.tt b.tt) fun tt=>Bool.rec false (D6 n e (shiftRight e 5) pz h ws a b k (a7 post) j l (p4 post) tt) (g9 ls a.tt b.tt tt))=_;rw [d6,d6,ih];simp only [j1,e2,any_append];rw [Bool.or_assoc]
   congr 1
   . rw [c5];simpa only [g8,List.append_assoc] using Pi i n e f ls pz h ws a b k j l post
   . congr 1
     rw [c5];simpa only [g8,List.append_assoc] using Pp i n e f ls pz h ws a b k j l post
 intro o;induction o with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro j m
  conv_lhs=>unfold E0
  change Bool.rec (motive:=fun _=>Bool) (E0 i n e (shiftRight e 5) ls pz h ws (p4 rest) (a::j) (lor m a.s0)) true _=_;rw [d6,ih];simp only [i1,e2,any_append]
  congr 1
  exact p a j rest [] m
theorem Z9 (j q e f sz ls pz:ℕ) (k:ℕ->ℕ->List I->Bool) (ws:List I)
  (x:sz<=f) :
  ∀ v l o,
   J5 j q e (shiftRight e 5) f sz ls pz k ws (p4 v) l o =
    (i1 j q e false f sz ls pz ws v l o).any (fun s=>k s.ls s.pz s.ws):=by
 have u:ble (sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1<=f;omega)
 have t:ble sz f=true:=Nat.ble_eq.mpr x;have r:∀ (i:Bool) (a b:I) (m:ℕ) (l n h:List I),
   (Bool.rec false
    (e9 (sub pz (if i then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
     Bool.rec false
      (e9 (if i then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
       e9 (if i then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
        A9 j q e (shiftRight e 5) f sz pz k ws i a b m (a7 h) l n (p4 h)
         (if i then lor a.tt b.tt else land a.tt b.tt) pz0 zlo zhi)
      (beq (land pz0 e) e))
    (g9 ls a.tt b.tt (if i then lor a.tt b.tt else land a.tt b.tt))) =
   (i9 j q e false f sz ls pz ws a b a.s0 b.s0 m (g8 l n h) h i).any (fun s=>k s.ls s.pz s.ws):=by
  intro i a b m l n h;unfold A9 i3 i4 i9 g8;simp only [c5,d8,n4,j4,d6,O6,l4,u,t,
   Bool.false_and,Bool.true_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true]
  cases i <;> simp only [↓reduceIte,false_eq_true]
  . cases g9 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,Bool.not_true,false_eq_true]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,Bool.not_true,false_eq_true]
        cases k8 (land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,Bool.not_true,false_eq_true,any_append,k0,k3,Bool.or_assoc]
          have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc]
          congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
  . cases g9 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only [↓reduceIte,Bool.not_true,false_eq_true]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
      . simp
      . simp only [↓reduceIte,Bool.not_true,false_eq_true]
        cases k9 j (lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,Bool.not_true,false_eq_true,any_append,k0,k3,Bool.or_assoc]
          have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc]
          congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
 intro v;induction v with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro l o
  conv_lhs=>unfold J5
  change Bool.rec (motive:=fun _=>Bool) (J5 j q e (shiftRight e 5) f sz ls pz k ws (p4 rest) (a::l) (lor o a.s0)) true _=_;rw [d6,ih];simp only [i1,e2,any_append]
  congr 1
  clear ih;have y:∀ p n m,
    m2.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 h ih2 n m =>
      Bool.rec (Bool.rec (ih2 (b::n) (lor m b.s0)) true (e9 (lor a.tt b.tt) fun tt =>
        Bool.rec false
         (e9 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun pz0 =>
          Bool.rec false
           (e9 (lor a.lo b.lo) fun zlo=>e9 (lor a.hi b.hi) fun zhi =>
            A9 j q e (shiftRight e 5) f sz pz k ws true a b m suf0 l n h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (g9 ls a.tt b.tt tt))) true (e9 (land a.tt b.tt) fun tt =>
        Bool.rec false
         (e9 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
          Bool.rec false
           (e9 (land a.lo b.lo) fun zlo=>e9 (land a.hi b.hi) fun zhi =>
            A9 j q e (shiftRight e 5) f sz pz k ws false a b m suf0 l n h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (g9 ls a.tt b.tt tt)))
     (p4 p) n m =
    (j1 j q e false f sz ls pz ws a a.s0 l p n m).any (fun s=>k s.ls s.pz s.ws):=by
   intro p;induction p with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro n m;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e9 (lor a.tt b.tt) _)) true (e9 (land a.tt b.tt) _)=_;rw [d6,d6,ih2];simp only [j1,e2,any_append,List.append_assoc]
    congr 1
    . rw [c5]
      have hF:=r false a b m l n h;simp only [false_eq_true,↓reduceIte,g8,List.append_assoc] at hF;exact hF
    . congr 1
      rw [c5];have hT:=r true a b m l n h;simp only [false_eq_true,↓reduceIte,g8,List.append_assoc] at hT;exact hT
  exact y rest [] o
theorem P7 (k o i j f sz ls pz:ℕ) (e:Bool)
  (m:ℕ->ℕ->List I->Bool) (ws:List I)
  (u:sz<=f) (v:e=ble (succ sz) f) :
  ∀ q l,
   z3 k o i j ls pz e m ws q l=true ->
    (s6 k o i f sz ls pz ws q l (a7 l)).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=Nat.ble_eq.mpr u;intro q;induction q with
 | nil=>intro _ h;cases h
 | cons a post ih =>
  intro l h;change Bool.rec (motive:=fun _=>Bool) (z3 k o i j ls pz e m ws post (a::l)) true _=true at h;rw [d6,or_eq_true] at h;simp only [s6,any_append,or_eq_true]
  rcases h with h1 | h2
  . left
    unfold A8;simp only [R1,c5,d8,j4,d6,l4] at h1
    by_cases hw:beq (lor j a.s1) o=true
    . simp only [hw,↓reduceIte,c5,d8] at h1
      by_cases hp:x6 ls a.tt (xor k a.tt)=true
      . simp only [hp,↓reduceIte,c5,d8] at h1
        by_cases hg:beq (land (sub pz a.c) i) i=true
        . simp only [hg,↓reduceIte,c5,d8] at h1
          by_cases hf:q4 k (xor k a.tt) ws=true
          . simp only [hf,↓reduceIte,c5,d8,n4,j4,d6,l4,or_eq_true] at h1
            simp only [hp,hg,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,
             k0,List.any_cons,any_nil,Bool.or_false,p,Bool.true_and,
             ← v,l4,or_eq_true]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (c6 false l) (c6 false post)) a.a0) o=true
              . simp only [hb,↓reduceIte] at hd;exact and_eq_true_iff.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:e=true
              . simp only [ha,↓reduceIte,c5,d8] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) i) i=true
                . simp only [n,↓reduceIte,c5,d8] at hk
                  by_cases r:beq (lor (lor (lor (c6 false l) (c6 false post)) a.a0) a.s0) o=true
                  . simp only [r,↓reduceIte] at hk
                    exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨ha,n⟩,r⟩,hk⟩
                  . simp only [r,↓reduceIte] at hk;cases hk
                . simp only [n,↓reduceIte] at hk;cases hk
              . simp only [ha,↓reduceIte] at hk;cases hk
          . simp only [hf,↓reduceIte] at h1;cases h1
        . simp only [hg,↓reduceIte] at h1;cases h1
      . simp only [hp,↓reduceIte] at h1;cases h1
    . simp only [hw,↓reduceIte] at h1;cases h1
  . right
    have t:a7 (a::l)=lor (a7 l) a.s0:=by
     change a.s0|||a7 l=a7 l|||a.s0;exact Nat.or_comm _ _
    rw [<- t];exact ih (a::l) h2
noncomputable abbrev C6 (doAnd doOr:I->I->ℕ->ℕ->ℕ->ℕ->List I->List I->e1->ℕ->Bool) (a:I) (pre:List I) (l:e1) (mid:List I) (pm1 pm0:ℕ):Bool :=
 e1.rec (motive:=fun _=>List I->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (e9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (e9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
noncomputable abbrev H2 (ls:ℕ) (doAnd doOr:I->I->ℕ->ℕ->ℕ->ℕ->List I->List I->e1->ℕ->Bool) (a:I) (pre:List I) (l:e1) (mid:List I) (pm1 pm0:ℕ):Bool :=
 e1.rec (motive:=fun _=>List I->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
    (e9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (Bool.rec (e9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (e9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
noncomputable abbrev H1 (ls:ℕ) (doAnd doOr:I->I->ℕ->ℕ->ℕ->ℕ->List I->List I->e1->ℕ->Bool) (a:I) (pre:List I) (l:e1) (mid:List I) (pm1 pm0:ℕ):Bool :=
 e1.rec (motive:=fun _=>List I->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (e9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec
    (Bool.rec (e9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (e9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
noncomputable abbrev F4 (ls:ℕ) (doOr:I->I->ℕ->ℕ->ℕ->ℕ->List I->List I->e1->ℕ->Bool) (a:I) (pre:List I) (l:e1) (mid:List I) (pm1 pm0:ℕ):Bool :=
 e1.rec (motive:=fun _=>List I->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (e9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
noncomputable abbrev F3 (ls:ℕ) (doAnd doOr:I->I->ℕ->ℕ->ℕ->ℕ->List I->List I->e1->ℕ->Bool) (a:I) (pre:List I) (l:e1) (mid:List I) (pm1 pm0:ℕ):Bool :=
 e1.rec (motive:=fun _=>List I->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (e9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (e9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
noncomputable abbrev K6 (doAnd doOr:I->I->ℕ->ℕ->ℕ->ℕ->List I->List I->e1->ℕ->Bool) (l:e1) (pre:List I) (pre1 pre0:ℕ):Bool :=
 e1.rec (motive:=fun _=>List I->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (C6 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
noncomputable abbrev K7 (ls:ℕ) (doAnd doOr:I->I->ℕ->ℕ->ℕ->ℕ->List I->List I->e1->ℕ->Bool) (l:e1) (pre:List I) (pre1 pre0:ℕ):Bool :=
 e1.rec (motive:=fun _=>List I->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
    (Bool.rec (H1 ls doAnd doOr a pre rest [] pre1 pre0) (H2 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (C6 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
noncomputable abbrev K8 (ls:ℕ) (doAnd doOr:I->I->ℕ->ℕ->ℕ->ℕ->List I->List I->e1->ℕ->Bool) (l:e1) (pre:List I) (pre1 pre0:ℕ):Bool :=
 e1.rec (motive:=fun _=>List I->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (F3 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (F4 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
theorem P6 (v a1 n k sz ls pz:ℕ) (t:ℕ->ℕ->List I->Bool) (ws:List I)
  (q u:I->I->ℕ->ℕ->ℕ->ℕ->List I->List I->e1->ℕ->Bool)
  (aa:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   g9 ls a.tt b.tt (land a.tt b.tt)=true ->
   q a b (lor (a9 e) (a9 f)) (a9 post) (lor (a7 e) (a7 f)) (a7 post) e f (e3 post) (land a.tt b.tt)=true ->
   (i9 v a1 n true k sz ls pz ws a b a.s1 b.s1 (lor (a9 e) (a9 f)) (g8 e f post) post false).any (fun s=>t s.ls s.pz s.ws)=true)
  (ai:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   g9 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (a9 e) (a9 f)) (a9 post) (lor (a7 e) (a7 f)) (a7 post) e f (e3 post) (lor a.tt b.tt)=true ->
   (i9 v a1 n true k sz ls pz ws a b a.s1 b.s1 (lor (a9 e) (a9 f)) (g8 e f post) post true).any (fun s=>t s.ls s.pz s.ws)=true) :
  x3 ls q u (e3 ws)=true ->
   (i1 v a1 n true k sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true:=by
 have l:∀ (x:I) (xs:List I),lor (a9 xs) x.s1=a9 (x::xs):=fun x xs=>by
  change a9 xs|||x.s1=x.s1|||a9 xs;exact Nat.or_comm _ _
 have r:∀ (x:I) (xs:List I),lor (a7 xs) x.s0=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s0=x.s0|||a7 xs;exact Nat.or_comm _ _
 have j:∀ (e f:List I) (b:I),lor (lor (a9 e) (a9 f)) b.s1=lor (a9 e) (a9 (b::f)):=fun e f b=>by
  change (a9 e|||a9 f)|||b.s1=a9 e|||(b.s1|||a9 f);rw [Nat.or_assoc,Nat.or_comm (a9 f) b.s1]
 have o:∀ (e f:List I) (b:I),lor (lor (a7 e) (a7 f)) b.s0=lor (a7 e) (a7 (b::f)):=fun e f b=>by
  change (a7 e|||a7 f)|||b.s0=a7 e|||(b.s0|||a7 f);rw [Nat.or_assoc,Nat.or_comm (a7 f) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra hle;have:=Nat.ble_eq.mpr (Nat.le_of_not_lt hle);rw [this] at h;cases h
 unfold x3;dsimp only;have ab:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   (ls=0\/a.tt=ls) ->
   C6 q u a e (e3 m) f (lor (a9 e) (a9 f)) (lor (a7 e) (a7 f))=true ->
   (j1 v a1 n true k sz ls pz ws a a.s1 e m f (lor (a9 e) (a9 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p an h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e9 (lor a.tt b.tt) fun tt=>u a b (lor (a9 e) (a9 f)) (a9 post) (lor (a7 e) (a7 f)) (a7 post) e f (e3 post) tt)) true (e9 (land a.tt b.tt) fun tt=>q a b (lor (a9 e) (a9 f)) (a9 post) (lor (a7 e) (a7 f)) (a7 post) e f (e3 post) tt)=true at h;rw [d6,d6,c5,c5,or_eq_true,or_eq_true] at h;simp only [j1,e2,d8,any_append,or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left;exact aa a b e f post p (m8 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact ai a b e f post p (m8 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) an h3
 have au:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   H2 ls q u a e (e3 m) f (lor (a9 e) (a9 f)) (lor (a7 e) (a7 f))=true ->
   (j1 v a1 n true k sz ls pz ws a a.s1 e m f (lor (a9 e) (a9 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f p h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [d6,or_eq_true] at h;simp only [j1,e2,d8,any_append,or_eq_true]
   rcases h with h1 | h2
   . simp only [d6,c5,d8,n4] at h1
     by_cases af:beq b.tt ls=true
     . simp only [af,↓reduceIte,c5,or_eq_true] at h1
       have ap:b.tt=ls:=Nat.beq_eq.mp af
       rcases h1 with ar | aq
       . left;left;exact aa a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl ap)))) ar
       . left;right;exact ai a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl ap)))) aq
     . simp only [af,false_eq_true,↓reduceIte,c5,d8] at h1
       cases hble:ble (lor a.tt b.tt) ls
       . simp only [hble,false_eq_true,↓reduceIte,c5,d8] at h1
         left;right;exact ai a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hble))))) h1
       . simp only [hble,↓reduceIte] at h1;cases h1
   . right;rw [j,o] at h2;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have av:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls < a.tt ->
   H1 ls q u a e (e3 m) f (lor (a9 e) (a9 f)) (lor (a7 e) (a7 f))=true ->
   (j1 v a1 n true k sz ls pz ws a a.s1 e m f (lor (a9 e) (a9 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p aj h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true at h;rw [d6,d6,or_eq_true,or_eq_true] at h;simp only [j1,e2,d8,any_append,or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left
     simp only [d6,c5,d8,n4] at h1
     by_cases af:beq b.tt ls=true
     . simp only [af,↓reduceIte,c5] at h1
       exact aa a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl (Nat.beq_eq.mp af))))) h1
     . simp only [af,false_eq_true,↓reduceIte,c5,d8] at h1
       cases hb1:ble b.tt ls
       . simp only [hb1,false_eq_true,↓reduceIte] at h1
         cases hb2:ble (land a.tt b.tt) ls
         . simp only [hb2,false_eq_true,↓reduceIte] at h1
           exact aa a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hb2))))) h1
         . simp only [hb2,↓reduceIte] at h1;cases h1
       . simp only [hb1,↓reduceIte] at h1;cases h1
   . left;right
     rw [c5] at h2;have z:ls < lor a.tt b.tt:=lt_of_lt_of_le aj (P2 a.tt b.tt);exact ai a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z)))) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) aj h3
 have al:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   F4 ls u a e (e3 m) f (lor (a9 e) (a9 f)) (lor (a7 e) (a7 f))=true ->
   (j1 v a1 n true k sz ls pz ws a a.s1 e m f (lor (a9 e) (a9 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f p h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [d6,or_eq_true] at h;simp only [j1,e2,d8,any_append,or_eq_true]
   rcases h with h1 | h2
   . simp only [d6,c5,d8,n4] at h1
     cases hble:ble (lor a.tt b.tt) ls
     . simp only [hble,false_eq_true,↓reduceIte,c5,d8] at h1
       left;right;exact ai a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hble))))) h1
     . simp only [hble,↓reduceIte] at h1;cases h1
   . right;rw [j,o] at h2;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have am:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls < a.tt ->
   F3 ls q u a e (e3 m) f (lor (a9 e) (a9 f)) (lor (a7 e) (a7 f))=true ->
   (j1 v a1 n true k sz ls pz ws a a.s1 e m f (lor (a9 e) (a9 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p aj h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true at h;rw [d6,d6,or_eq_true,or_eq_true] at h;simp only [j1,e2,d8,any_append,or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left
     simp only [d6,c5,d8,n4] at h1
     cases hb1:ble b.tt ls
     . simp only [hb1,false_eq_true,↓reduceIte,c5,d8] at h1
       cases hb2:ble (land a.tt b.tt) ls
       . simp only [hb2,false_eq_true,↓reduceIte] at h1
         exact aa a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hb2))))) h1
       . simp only [hb2,↓reduceIte] at h1;cases h1
     . simp only [hb1,↓reduceIte] at h1;cases h1
   . left;right
     rw [c5] at h2;have z:ls < lor a.tt b.tt:=lt_of_lt_of_le aj (P2 a.tt b.tt);exact ai a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z)))) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) aj h3
 have ac:∀ m e,
   ws=e.reverse++m ->
   ls=0 ->
   K6 q u (e3 m) e (a9 e) (a7 e)=true ->
   (i1 v a1 n true k sz ls pz ws m e (a9 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons a rest ih =>
   intro e p an h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [d6,or_eq_true] at h;simp only [i1,e2,d8,any_append,or_eq_true]
   rcases h with h1 | h2
   . left
     have ae:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have ak:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     rw [ae,ak] at h1;rw [ae];exact ab a e rest [] (by simpa using p) (Or.inl an) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using p) an h2
 have ad:∀ m e,
   ws=e.reverse++m ->
   K7 ls q u (e3 m) e (a9 e) (a7 e)=true ->
   (i1 v a1 n true k sz ls pz ws m e (a9 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a rest ih =>
   intro e p h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [d6,or_eq_true] at h;simp only [i1,e2,d8,any_append,or_eq_true]
   rcases h with h1 | h2
   . left
     have ae:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have ak:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     rw [ae,ak] at h1;rw [ae];rw [d8] at h1
     by_cases ag:beq a.tt ls=true
     . simp only [ag,↓reduceIte] at h1
       exact ab a e rest [] (by simpa using p) (Or.inr (Nat.beq_eq.mp ag)) h1
     . simp only [ag,false_eq_true,↓reduceIte] at h1
       rw [d8] at h1
       cases hble:ble a.tt ls
       . simp only [hble,false_eq_true,↓reduceIte] at h1
         exact av a e rest [] (by simpa using p) (i _ _ hble) h1
       . simp only [hble,↓reduceIte] at h1
         exact au a e rest [] (by simpa using p) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have ah:∀ m e,
   ws=e.reverse++m ->
   K8 ls q u (e3 m) e (a9 e) (a7 e)=true ->
   (i1 v a1 n true k sz ls pz ws m e (a9 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a2 rest2 ih =>
   intro e p h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [d6,or_eq_true] at h;simp only [i1,e2,d8,any_append,or_eq_true]
   rcases h with h1 | h2
   . left
     have ae:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have ak:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     rw [ae,ak] at h1;rw [ae];rw [d8] at h1
     cases hble:ble a2.tt ls
     . simp only [hble,false_eq_true,↓reduceIte] at h1
       exact am a2 e rest2 [] (by simpa using p) (i _ _ hble) h1
     . simp only [hble,↓reduceIte] at h1
       exact al a2 e rest2 [] (by simpa using p) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 intro h;rw [d8] at h
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte] at h
   exact ac ws [] rfl (Nat.beq_eq.mp h0) h
 . simp only [h0,false_eq_true,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a rest =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true at h;rw [d8] at h
    by_cases ag:beq a.tt ls=true
    . simp only [ag,↓reduceIte] at h;rw [d6,or_eq_true] at h
      simp only [i1,e2,d8,any_append,or_eq_true]
      rcases h with h1 | h2
      . left
        exact ab a [] rest [] rfl (Or.inr (Nat.beq_eq.mp ag)) h1
      . right
        have aw:a9 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have ax:a7 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have ao:lor 0 a.s1=a9 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [<- aw,<- ax] at h2;rw [ao];exact ah rest [a] rfl h2
    . simp only [ag,false_eq_true,↓reduceIte] at h
      exact ad (a::rest) [] rfl h
theorem O1 (aa ac p k sz ls pz:ℕ) (z:ℕ->ℕ->List I->Bool) (ws:List I)
  (b1:(ws.map I.tt).Nodup)
  (t a1:I->I->ℕ->ℕ->ℕ->ℕ->List I->List I->e1->ℕ->Bool)
  (ag:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   (i9 aa ac p true k sz ls pz ws a b a.s1 b.s1 (lor (a9 e) (a9 f)) (g8 e f post) post false).any (fun s=>z s.ls s.pz s.ws)=true ->
   g9 ls a.tt b.tt (land a.tt b.tt)=true /\
   t a b (lor (a9 e) (a9 f)) (a9 post) (lor (a7 e) (a7 f)) (a7 post) e f (e3 post) (land a.tt b.tt)=true)
  (av:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   (i9 aa ac p true k sz ls pz ws a b a.s1 b.s1 (lor (a9 e) (a9 f)) (g8 e f post) post true).any (fun s=>z s.ls s.pz s.ws)=true ->
   g9 ls a.tt b.tt (lor a.tt b.tt)=true /\
   a1 a b (lor (a9 e) (a9 f)) (a9 post) (lor (a7 e) (a7 f)) (a7 post) e f (e3 post) (lor a.tt b.tt)=true) :
  (i1 aa ac p true k sz ls pz ws ws [] 0).any (fun s=>z s.ls s.pz s.ws)=true ->
   x3 ls t a1 (e3 ws)=true:=by
 have l:∀ (x:I) (xs:List I),lor (a9 xs) x.s1=a9 (x::xs):=fun x xs=>by
  change a9 xs|||x.s1=x.s1|||a9 xs;exact Nat.or_comm _ _
 have v:∀ (x:I) (xs:List I),lor (a7 xs) x.s0=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s0=x.s0|||a7 xs;exact Nat.or_comm _ _
 have j:∀ (e f:List I) (b:I),lor (lor (a9 e) (a9 f)) b.s1=lor (a9 e) (a9 (b::f)):=fun e f b=>by
  change (a9 e|||a9 f)|||b.s1=a9 e|||(b.s1|||a9 f);rw [Nat.or_assoc,Nat.or_comm (a9 f) b.s1]
 have q:∀ (e f:List I) (b:I),lor (lor (a7 e) (a7 f)) b.s0=lor (a7 e) (a7 (b::f)):=fun e f b=>by
  change (a7 e|||a7 f)|||b.s0=a7 e|||(b.s0|||a7 f);rw [Nat.or_assoc,Nat.or_comm (a7 f) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=Nat.ble_eq.mp hb;omega
 unfold x3;dsimp only;have ah:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   (j1 aa ac p true k sz ls pz ws a a.s1 e m f (lor (a9 e) (a9 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   C6 t a1 a e (e3 m) f (lor (a9 e) (a9 f)) (lor (a7 e) (a7 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f u h;simp only [j1,e2,d8,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e9 (lor a.tt b.tt) fun tt=>a1 a b (lor (a9 e) (a9 f)) (a9 post) (lor (a7 e) (a7 f)) (a7 post) e f (e3 post) tt)) true (e9 (land a.tt b.tt) fun tt=>t a b (lor (a9 e) (a9 f)) (a9 post) (lor (a7 e) (a7 f)) (a7 post) e f (e3 post) tt)=true;rw [d6,d6,c5,c5,or_eq_true,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left;exact (ag a b e f post u h1).2
   . right;left;simpa only [c5] using (av a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) h3
 have ba:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (j1 aa ac p true k sz ls pz ws a a.s1 e m f (lor (a9 e) (a9 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   H2 ls t a1 a e (e3 m) f (lor (a9 e) (a9 f)) (lor (a7 e) (a7 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r af h;simp only [j1,e2,d8,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [d6,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [d6,c5,d8,n4];have ⟨o,ad⟩:=ag a b e f post u h1;have hpor':=(m8 _ _ _ _).mp o;have ak:land a.tt b.tt<=ls:=le_trans (O8 a.tt b.tt) af;have b2:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact h | omega
     simp only [Nat.beq_eq.mpr b2,↓reduceIte,false_eq_true,or_eq_true,c5,ad,true_or,or_true]
   . left
     simp only [d6,c5,d8,n4];have ⟨o,ad⟩:=av a b e f post u h2
     by_cases ap:beq b.tt ls=true
     . simp only [ap,↓reduceIte,false_eq_true,or_eq_true,c5,ad,true_or,or_true]
     . have ab:b.tt≠ls:=fun he=>ap (Nat.beq_eq.mpr he)
       have hpor':=(m8 _ _ _ _).mp o;have aj:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
       simp only [ap,i _ _ aj,↓reduceIte,false_eq_true,or_eq_true,c5,d8,ad,true_or,or_true]
   . right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r af h3
 have bb:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls ->
   (j1 aa ac p true k sz ls pz ws a a.s1 e m f (lor (a9 e) (a9 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   H1 ls t a1 a e (e3 m) f (lor (a9 e) (a9 f)) (lor (a7 e) (a7 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r h;simp only [j1,e2,d8,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true;rw [d6,d6,or_eq_true,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [d6,c5,d8,n4];have ⟨o,ad⟩:=ag a b e f post u h1
     by_cases ap:beq b.tt ls=true
     . simp only [ap,↓reduceIte,false_eq_true,or_eq_true,c5,ad,true_or,or_true]
     . have ab:b.tt≠ls:=fun he=>ap (Nat.beq_eq.mpr he)
       have hpor':=(m8 _ _ _ _).mp o;have aj:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
       have ar:ls < b.tt:=lt_of_lt_of_le aj (Y9 a.tt b.tt);simp only [ap,i _ _ ar,i _ _ aj,↓reduceIte,false_eq_true,or_eq_true,c5,d8,ad,true_or,or_true]
   . right;left;simpa only [c5] using (av a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r h3
 have ay:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ m,b.tt≠ls) ->
   (j1 aa ac p true k sz ls pz ws a a.s1 e m f (lor (a9 e) (a9 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   F4 ls a1 a e (e3 m) f (lor (a9 e) (a9 f)) (lor (a7 e) (a7 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r af am h;have ab:b.tt≠ls:=am b (by simp)
   simp only [j1,e2,d8,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [d6,or_eq_true]
   rcases h with (h1 | h2) | h3
   . exfalso
     have hpor':=(m8 _ _ _ _).mp (ag a b e f post u h1).1;have ak:land a.tt b.tt<=ls:=le_trans (O8 a.tt b.tt) af
     rcases hpor' with h | h | h | h <;> first | exact n h | exact r h | exact ab h | omega
   . left
     simp only [d6,c5,d8,n4];have ⟨o,ad⟩:=av a b e f post u h2;have hpor':=(m8 _ _ _ _).mp o;have aj:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
     simp only [i _ _ aj,↓reduceIte,false_eq_true,or_eq_true,c5,d8,ad,true_or,or_true]
   . right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r af (fun x hx=>am x (by simp [hx])) h3
 have az:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->(∀ b ∈ m,b.tt≠ls) ->
   (j1 aa ac p true k sz ls pz ws a a.s1 e m f (lor (a9 e) (a9 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   F3 ls t a1 a e (e3 m) f (lor (a9 e) (a9 f)) (lor (a7 e) (a7 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r am h;have ab:b.tt≠ls:=am b (by simp)
   simp only [j1,e2,d8,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true;rw [d6,d6,or_eq_true,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [d6,c5,d8,n4];have ⟨o,ad⟩:=ag a b e f post u h1;have hpor':=(m8 _ _ _ _).mp o;have aj:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
     have ar:ls < b.tt:=lt_of_lt_of_le aj (Y9 a.tt b.tt);simp only [i _ _ ar,i _ _ aj,↓reduceIte,false_eq_true,or_eq_true,c5,d8,ad,true_or,or_true]
   . right;left;simpa only [c5] using (av a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r (fun x hx=>am x (by simp [hx])) h3
 have ai:∀ m e,
   ws=e.reverse++m ->
   (i1 aa ac p true k sz ls pz ws m e (a9 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   K6 t a1 (e3 m) e (a9 e) (a7 e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a rest ih =>
   intro e u h;simp only [i1,e2,d8,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [d6,or_eq_true]
   rcases h with h1 | h2
   . left
     have an:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have aw:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     rw [an] at h1;rw [an,aw];exact ah a e rest [] (by simpa using u) h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using u) h2
 have al:∀ m e,
   ws=e.reverse++m ->
   ls≠0 ->
   (i1 aa ac p true k sz ls pz ws m e (a9 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   K7 ls t a1 (e3 m) e (a9 e) (a7 e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons a rest ih =>
   intro e u n h;simp only [i1,e2,d8,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [d6,or_eq_true]
   rcases h with h1 | h2
   . left
     have an:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have aw:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     rw [an] at h1;rw [an,aw];rw [d8]
     by_cases aq:beq a.tt ls=true
     . simp only [aq,↓reduceIte]
       exact ah a e rest [] (by simpa using u) h1
     . simp only [aq,false_eq_true,↓reduceIte]
       have r:a.tt≠ls:=fun he=>aq (Nat.beq_eq.mpr he)
       cases hble:ble a.tt ls
       . simp only [hble,false_eq_true,↓reduceIte]
         exact bb a e rest [] (by simpa using u) n r h1
       . simp only [hble,↓reduceIte]
         exact ba a e rest [] (by simpa using u) n r (Nat.ble_eq.mp hble) h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using u) n h2
 have au:∀ m e,
   ws=e.reverse++m ->
   ls≠0->(∀ x ∈ m,x.tt≠ls) ->
   (i1 aa ac p true k sz ls pz ws m e (a9 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   K8 ls t a1 (e3 m) e (a9 e) (a7 e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 rest2 ih =>
   intro e u n am h;have ao:a2.tt≠ls:=am a2 (by simp)
   have ae:∀ x ∈ rest2,x.tt≠ls:=fun x hx=>am x (by simp [hx])
   simp only [i1,e2,d8,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [d6,or_eq_true]
   rcases h with h1 | h2
   . left
     have an:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have aw:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     rw [an] at h1;rw [an,aw]
     cases hble:ble a2.tt ls
     . simp only [hble,false_eq_true,↓reduceIte]
       exact az a2 e rest2 [] (by simpa using u) n ao ae h1
     . simp only [hble,↓reduceIte]
       exact ay a2 e rest2 [] (by simpa using u) n ao (Nat.ble_eq.mp hble) ae h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using u) n ae h2
 intro h;rw [d8]
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte]
   exact ai ws [] rfl h
 . simp only [h0,false_eq_true,↓reduceIte]
   have n:ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a rest =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true;rw [d8]
    by_cases aq:beq a.tt ls=true
    . simp only [aq,↓reduceIte];rw [d6,or_eq_true]
      simp only [i1,e2,d8,any_append,or_eq_true] at h
      rcases h with h1 | h2
      . left
        exact ah a [] rest [] rfl h1
      . right
        have bc:a9 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have bd:a7 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have b0:lor 0 a.s1=a9 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have ax:a.tt ∉ rest.map I.tt:=(List.nodup_cons.mp b1).1;have ae:∀ x ∈ rest,x.tt≠ls:=fun x hx he =>
         ax (mem_map.mpr ⟨x,hx,he.trans (Nat.beq_eq.mp aq).symm⟩)
        rw [b0] at h2;rw [<- bc,<- bd];exact au rest [a] rfl n ae h2
    . simp only [aq,false_eq_true,↓reduceIte]
      exact al (a::rest) [] rfl n h
theorem Z0 (pz h ls:ℕ)
  (n p:I->Bool->I->Bool->ℕ->ℕ->List I->List I->d5->ℕ->Bool)
  (o q:I->I->ℕ->ℕ->ℕ->ℕ->List I->List I->e1->ℕ->Bool)
  (hA:∀ a b j e f post tt,
   n a (beq (land (sub pz a.c) h) h) b (beq (land (sub pz b.c) h) h) j (a9 post) e f (f3 pz h post) tt =
   o a b j (a9 post) (lor (a7 e) (a7 f)) (a7 post) e f (e3 post) tt)
  (hO:∀ a b j e f post tt,
   p a (beq (land (sub pz a.c) h) h) b (beq (land (sub pz b.c) h) h) j (a9 post) e f (f3 pz h post) tt =
   q a b j (a9 post) (lor (a7 e) (a7 f)) (a7 post) e f (e3 post) tt)
  (ws:List I) :
  E4 ls n p (f3 pz h ws)=x3 ls o q (e3 ws):=by
 have m:∀ (x:I) (xs:List I),lor (a7 xs) x.s0=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s0=x.s0|||a7 xs;exact Nat.or_comm _ _
 have l:∀ (e f:List I) (b:I),lor (lor (a7 e) (a7 f)) b.s0=lor (a7 e) (a7 (b::f)):=fun e f b=>by
  change (a7 e|||a7 f)|||b.s0=a7 e|||(b.s0|||a7 f);rw [Nat.or_assoc,Nat.or_comm (a7 f) b.s0]
 have aa:∀ e:List I,a7 e=lor (a7 e) (a7 []):=fun e=>by change a7 e=a7 e|||0;simp
 have ad:∀ a:I,a.s0=a7 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let ck (w:I):=beq (land (sub pz w.c) h) h
 let iF (a:I) (ka:Bool) (e:List I) (k:d5):=d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (Bool.rec (ih (b::f) (lor j b.s1)) true (p a ka b kb j suf1 e f post (lor a.tt b.tt))) true (n a ka b kb j suf1 e f post (land a.tt b.tt))) k
 let iL (a:I) (ka:Bool) (e:List I) (k:d5):=d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (ih (b::f) (lor j b.s1)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (p a ka b kb j suf1 e f post tt) false (ble tt ls)) (Bool.rec (p a ka b kb j suf1 e f post (lor a.tt b.tt)) true (n a ka b kb j suf1 e f post (land a.tt b.tt))) (beq b.tt ls))) k
 let iG (a:I) (ka:Bool) (e:List I) (k:d5):=d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (Bool.rec (ih (b::f) (lor j b.s1)) true (p a ka b kb j suf1 e f post (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb j suf1 e f post tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb j suf1 e f post (land a.tt b.tt)) (beq b.tt ls))) k
 let z (a:I) (ka:Bool) (e:List I) (k:d5):=d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (ih (b::f) (lor j b.s1)) true (let tt:=lor a.tt b.tt;Bool.rec (p a ka b kb j suf1 e f post tt) false (ble tt ls))) k
 let a1 (a:I) (ka:Bool) (e:List I) (k:d5):=d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (Bool.rec (ih (b::f) (lor j b.s1)) true (p a ka b kb j suf1 e f post (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb j suf1 e f post tt) false (ble tt ls)) false (ble b.tt ls))) k
 have r:∀ a e k f j,iF a (ck a) e (f3 pz h k) f j=C6 o q a e (e3 k) f j (lor (a7 e) (a7 f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [iF,ck,f3,e3,C6] at ih ⊢;rw [hA,hO,l,ih (b::f) (lor j b.s1)];rfl
 have ab:∀ a e k f j,iL a (ck a) e (f3 pz h k) f j=H2 ls o q a e (e3 k) f j (lor (a7 e) (a7 f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [iL,ck,f3,e3,H2] at ih ⊢;rw [hA,hO,l,ih (b::f) (lor j b.s1)];rfl
 have ac:∀ a e k f j,iG a (ck a) e (f3 pz h k) f j=H1 ls o q a e (e3 k) f j (lor (a7 e) (a7 f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [iG,ck,f3,e3,H1] at ih ⊢;rw [hA,hO,l,ih (b::f) (lor j b.s1)];rfl
 have v:∀ a e k f j,z a (ck a) e (f3 pz h k) f j=F4 ls q a e (e3 k) f j (lor (a7 e) (a7 f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [z,ck,f3,e3,F4] at ih ⊢;rw [hO,l,ih (b::f) (lor j b.s1)];rfl
 have y:∀ a e k f j,a1 a (ck a) e (f3 pz h k) f j=F3 ls o q a e (e3 k) f j (lor (a7 e) (a7 f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [a1,ck,f3,e3,F3] at ih ⊢;rw [hA,hO,l,ih (b::f) (lor j b.s1)];rfl
 have u:∀ k e i,d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false) (fun a ka _ rest ih e i=>Bool.rec (ih (a::e) (lor i a.s1)) true (iF a ka e rest [] i)) (f3 pz h k) e i=K6 o q (e3 k) e i (a7 e):=by
  intro k;induction k with | nil=>intro _ _;rfl | cons a rest ih=>intro e i;dsimp only [f3,e3,K6];rw [r,m,<- aa e,ih (a::e) (lor i a.s1)]
 have t:∀ k e i,d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false) (fun a ka _ rest ih e i=>Bool.rec (ih (a::e) (lor i a.s1)) true (Bool.rec (Bool.rec (iG a ka e rest [] i) (iL a ka e rest [] i) (ble a.tt ls)) (iF a ka e rest [] i) (beq a.tt ls))) (f3 pz h k) e i=K7 ls o q (e3 k) e i (a7 e):=by
  intro k;induction k with | nil=>intro _ _;rfl | cons a rest ih=>intro e i;dsimp only [f3,e3,K7];rw [ac,ab,r,m,<- aa e,ih (a::e) (lor i a.s1)]
 have s:∀ k e i,d5.rec (motive:=fun _=>List I->ℕ->Bool) (fun _ _=>false) (fun a2 ka2 _ rest2 ih e i=>Bool.rec (ih (a2::e) (lor i a2.s1)) true (Bool.rec (a1 a2 ka2 e rest2 [] i) (z a2 ka2 e rest2 [] i) (ble a2.tt ls))) (f3 pz h k) e i=K8 ls o q (e3 k) e i (a7 e):=by
  intro k;induction k with | nil=>intro _ _;rfl | cons a2 rest2 ih=>intro e i;dsimp only [f3,e3,K8];rw [y,v,m,<- aa e,ih (a2::e) (lor i a2.s1)]
 unfold E4 x3;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a rest=>change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=_;have hF:=r a [] rest [] 0;dsimp only [iF,ck] at hF;rw [t (a::rest) [] 0,s rest [a] a.s1,hF,<- ad a];rfl
 . exact u ws [] 0
lemma Oh (n f e pz:ℕ) (j:ℕ->ℕ->List I->Bool) (ws:List I)
  (a:I) (ka:Bool) (b:I) (kb:Bool) (l h:ℕ) (k m:List I) (i:d5) (tt:ℕ) :
  Bool.rec
   (Bool.rec
    (D3 n f e pz j ws a b l h k m i tt)
    (u6 n f e pz j ws a b b l h k m i tt)
    kb)
   (Bool.rec
    (u6 n f e pz j ws a b a l h k m i tt)
    (o7 n f e pz false j ws a true b true l h k m i tt)
    kb)
   ka =
  o7 n f e pz false j ws a ka b kb l h k m i tt:=by
 cases ka <;> cases kb <;> simp [D3,u6,o7,d8,n4]
lemma Os (k o f e pz:ℕ) (j:ℕ->ℕ->List I->Bool) (ws:List I)
  (a:I) (ka:Bool) (b:I) (kb:Bool) (m h:ℕ) (l n:List I) (i:d5) (tt:ℕ) :
  Bool.rec
   (Bool.rec
    (D5 k o f e pz j ws a b m h l n i tt)
    (u7 k o f e pz j ws a b b m h l n i tt)
    kb)
   (Bool.rec
    (u7 k o f e pz j ws a b a m h l n i tt)
    (o8 k o f e pz false j ws a true b true m h l n i tt)
    kb)
   ka =
  o8 k o f e pz false j ws a ka b kb m h l n i tt:=by
 cases ka <;> cases kb <;> simp [D5,u7,o8,d8,n4]
lemma Z2 (j k f e l ls pz:ℕ) (i:ℕ->ℕ->List I->Bool) (ws:List I) :
  B6 j k f e l ls pz i ws (f3 pz f ws) =
  E4 ls
   (o7 k f e pz (beq l k) i ws)
   (o8 j k f e pz (beq l k) i ws)
   (f3 pz f ws):=by
 unfold B6
 cases h:beq l k
 . change Q5 j k f e ls pz i ws (f3 pz f ws)=_
   have h1:Q5 j k f e ls pz i ws (f3 pz f ws) =
    E4 ls
     (fun a ka b kb pm1 suf1 pre mid post tt =>
      Bool.rec
       (Bool.rec
        (D3 k f e pz i ws a b pm1 suf1 pre mid post tt)
        (u6 k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
       (Bool.rec
        (u6 k f e pz i ws a b a pm1 suf1 pre mid post tt)
        (o7 k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka)
     (fun a ka b kb pm1 suf1 pre mid post tt =>
      Bool.rec
       (Bool.rec
        (D5 j k f e pz i ws a b pm1 suf1 pre mid post tt)
        (u7 j k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
       (Bool.rec
        (u7 j k f e pz i ws a b a pm1 suf1 pre mid post tt)
        (o8 j k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka)
     (f3 pz f ws):=rfl
   rw [h1];have hA:(fun a ka b kb pm1 suf1 pre mid post tt =>
     Bool.rec
      (Bool.rec
       (D3 k f e pz i ws a b pm1 suf1 pre mid post tt)
       (u6 k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
      (Bool.rec
       (u6 k f e pz i ws a b a pm1 suf1 pre mid post tt)
       (o7 k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka) =
     o7 k f e pz false i ws:=by
    funext a ka b kb pm1 suf1 pre mid post tt;exact Oh ..
   have hO:(fun a ka b kb pm1 suf1 pre mid post tt =>
     Bool.rec
      (Bool.rec
       (D5 j k f e pz i ws a b pm1 suf1 pre mid post tt)
       (u7 j k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
      (Bool.rec
       (u7 j k f e pz i ws a b a pm1 suf1 pre mid post tt)
       (o8 j k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka) =
     o8 j k f e pz false i ws:=by
    funext a ka b kb pm1 suf1 pre mid post tt;exact Os ..
   rw [hA,hO]
 . rfl
abbrev f5 (guard:ℕ) (isOr:Bool) (a b:I):I :=
 let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
 let lo:=if isOr then lor a.lo b.lo else land a.lo b.lo
 let hi:=if isOr then lor a.hi b.hi else land a.hi b.hi
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let xa:=if isOr then land a.a b.a else lor a.a b.a
 let yb:=if isOr then lor a.b b.b else land a.b b.b
 let zc:=lor xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,xor (shiftRight guard 5) zc⟩
noncomputable abbrev w8 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List I->Bool) (ws:List I) (isOr:Bool) (a b:I) (pre mid post:List I):Bool :=
 e9 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (e9 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e9 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e9 (xor zlo zhi) fun zs1 =>
    e9 (land zlo zs1) fun zs0 =>
    e9 (lor (lor (lor (a7 pre) (a7 mid)) (a7 post)) zs0) fun base0 =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     Bool.rec (Bool.rec (Bool.rec false (e9 (sub pz0 b.c) fun pzb=>Bool.rec false (Bool.rec false (e9 (xor zs1 zs0) fun za0=>Bool.rec (i3 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i5 (e3 post)) fun m=>e8 pre m fun r=>next tt pzb (nw::b::r)) (i4 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i5 (e3 post)) fun m=>e8 pre m fun r=>next tt pzb (nw::b::r)) isOr) (Bool.rec (k8 tt ws) (k9 cell tt ws) isOr)) (beq (land pzb guard) guard)) (beq (lor base0 b.s0) m60)) true (Bool.rec false (e9 (sub pz0 a.c) fun pza=>Bool.rec false (Bool.rec false (e9 (xor zs1 zs0) fun za0=>Bool.rec (i3 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i5 (e3 post)) fun m=>e8 pre m fun r=>next tt pza (nw::a::r)) (i4 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i5 (e3 post)) fun m=>e8 pre m fun r=>next tt pza (nw::a::r)) isOr) (Bool.rec (k8 tt ws) (k9 cell tt ws) isOr)) (beq (land pza guard) guard)) (beq (lor base0 a.s0) m60))) true (e9 (lor (lor (a9 pre) (a9 mid)) (a9 post)) fun other1=>Bool.rec false (e9 (xor zs1 zs0) fun za0=>Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec (i3 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i5 (e3 post)) fun m=>e8 pre m fun r=>next tt pz0 (nw::r)) (i4 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i5 (e3 post)) fun m=>e8 pre m fun r=>next tt pz0 (nw::r)) isOr) (Bool.rec (k8 tt ws) (k9 cell tt ws) isOr)) (J0 m60 zs0 zs1 za0 pre mid (e3 post))) (Bool.rec (beq (lor other1 za0) m60) true (beq (lor other1 zs0) m60))) (beq (lor other1 zs1) m60)))
   (beq (land pz0 guard) guard)
noncomputable abbrev w9 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List I->Bool) (ws:List I) (isOr:Bool) (a b:I) (pre mid post:List I):Bool :=
 e9 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (e9 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e9 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e9 (xor zlo zhi) fun zs1 =>
    e9 (lor (lor (lor (a9 pre) (a9 mid)) (a9 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:I->List I->Bool):Bool :=
      Bool.rec false (e9 (land zlo zs1) fun zs0=>e9 (xor zs1 zs0) fun za0=>Bool.rec (i3 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i5 (e3 post)) fun m=>e8 pre m fun r=>k nw r) (i4 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i5 (e3 post)) fun m=>e8 pre m fun r=>k nw r) isOr) (Bool.rec (k8 tt ws) (k9 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (e9 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (p3 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (Bool.rec false (e9 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (e9 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
theorem Ri (o l e f sz ls pz:ℕ) (m:ℕ->ℕ->List I->Bool) (ws:List I)
  (ag:succ sz=f) :
  B6 o l e (shiftRight e 5) (a7 ws) ls pz m ws (f3 pz e ws)=true ->
   (i1 o l e true f sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have a1:ble (sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1<=f;omega)
 have z:ble sz f=true:=Nat.ble_eq.mpr (by omega)
 have y:ble (succ sz) f=true:=Nat.ble_eq.mpr (by omega)
 have ab:beq sz f=false:=by cases h:beq sz f with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have aa:beq (succ sz) f=true:=Nat.beq_eq.mpr ag;have a2:beq (succ (succ sz)) f=false:=by cases h:beq (succ (succ sz)) f with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (p:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   g9 ls a.tt b.tt (if p then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if p then o8 o l e (shiftRight e 5) pz (beq (a7 ws) l) m ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (a9 j) (a9 k)) (a9 i) j k (f3 pz e i) (lor a.tt b.tt)
    else o7 l e (shiftRight e 5) pz (beq (a7 ws) l) m ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (a9 j) (a9 k)) (a9 i) j k (f3 pz e i) (land a.tt b.tt))=true ->
   (i9 o l e true f sz ls pz ws a b a.s1 b.s1 (lor (a9 j) (a9 k)) (g8 j k i) i p).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro p a b j k i t n h
  cases p <;> (
   simp only [o7,o8,false_eq_true,↓reduceIte] at n h;obtain ⟨ah,h⟩:=f8 h;rw [d6,d6,d6,or_eq_true,or_eq_true,or_eq_true] at h;unfold i9;simp only [false_eq_true,↓reduceIte,n,ah,Bool.not_true,a1,z,y,ab,aa,a2,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    k4,any_append,k0,k3,or_eq_true]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f8 h1
     first | unfold E2 at h1 | unfold E6 at h1
     obtain ⟨hf,h1⟩:=f8 h1;simp only [k4] at hb
     (first | unfold i3 at h1 | unfold i4 at h1)
     simp only [j4,m9] at h1;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k0,k3,or_eq_true];left;left;left;exact and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f8 h2;obtain ⟨hb,h2⟩:=f8 h2
     simp only [k4] at hb
     first | unfold y7 at h2 | unfold y9 at h2
     obtain ⟨af,h2⟩:=f8 h2;obtain ⟨u,h2⟩:=f8 h2;simp only [k4] at u;obtain ⟨r,h2⟩:=f8 h2;obtain ⟨hf,h2⟩:=f8 h2
     (first | unfold i3 at h2 | unfold i4 at h2);simp only [j4,m9] at h2
     simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k0,k3,or_eq_true]
     first
     | (have hd:=w3 l (f5 e false a b) a j k (f3 pz e i);simp only [f5,false_eq_true,↓reduceIte,m9] at hd;rw [hd] at r)
     | (have hd:=w3 l (f5 e true a b) a j k (f3 pz e i);simp only [f5,false_eq_true,↓reduceIte,m9] at hd;rw [hd] at r)
     left;left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨af,hb⟩,u⟩,and_eq_true_iff.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f8 h3;obtain ⟨hb,h3⟩:=f8 h3
     simp only [k4] at hb
     first | unfold y7 at h3 | unfold y9 at h3
     obtain ⟨ae,h3⟩:=f8 h3;obtain ⟨u,h3⟩:=f8 h3;simp only [k4] at u;obtain ⟨r,h3⟩:=f8 h3;obtain ⟨hf,h3⟩:=f8 h3
     (first | unfold i3 at h3 | unfold i4 at h3);simp only [j4,m9] at h3
     simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k0,k3,or_eq_true]
     first
     | (have hd:=w3 l (f5 e false a b) b j k (f3 pz e i);simp only [f5,false_eq_true,↓reduceIte,m9] at hd;rw [hd] at r)
     | (have hd:=w3 l (f5 e true a b) b j k (f3 pz e i);simp only [f5,false_eq_true,↓reduceIte,m9] at hd;rw [hd] at r)
     left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨ae,hb⟩,u⟩,and_eq_true_iff.mpr ⟨r,h3⟩⟩
   . obtain ⟨ad,h4⟩:=f8 h4
     have x:a7 ws=l:=Nat.beq_eq.mp ad
     first | unfold P9 at h4 | unfold Q1 at h4
     obtain ⟨v,h4⟩:=f8 h4;obtain ⟨ac,h4⟩:=f8 h4;obtain ⟨hf,h4⟩:=f8 h4
     conv at ac=>arg 1;arg 1;rw [<- x]
     (first | unfold i3 at h4 | unfold i4 at h4);simp only [j4,m9] at h4
     simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k0,k3,or_eq_true]
     first
     | (have hc:=(I3 (f5 e false a b) a b j k i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- t] at hc;rw [hc] at ac)
     | (have hc:=(I3 (f5 e true a b) a b j k i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- t] at hc;rw [hc] at ac)
     right;exact and_eq_true_iff.mpr ⟨v,and_eq_true_iff.mpr ⟨ac,h4⟩⟩)
 rw [Z2];rw [Z0 pz e ls _ _
  (fun a b pm1 suf1 _ _ j k i tt=>o7 l e (shiftRight e 5) pz (beq (a7 ws) l) m ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) pm1 suf1 j k (f3 pz e (i5 i)) tt)
  (fun a b pm1 suf1 _ _ j k i tt=>o8 o l e (shiftRight e 5) pz (beq (a7 ws) l) m ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) pm1 suf1 j k (f3 pz e (i5 i)) tt)
  (fun a b pm1 j k i tt=>by simp only [j9])
  (fun a b pm1 j k i tt=>by simp only [j9])
  ws]
 exact P6 o l e f sz ls pz m ws _ _
  (fun a b j k i t n h=>q false a b j k i t n (by simpa only [j9,false_eq_true,↓reduceIte] using h))
  (fun a b j k i t n h=>q true a b j k i t n (by simpa only [j9,↓reduceIte] using h))
theorem Rh (o q f e ls pz:ℕ) (m:ℕ->ℕ->List I->Bool) (ws:List I) :
  F1 o q f (shiftRight f 5) ls pz m ws (e3 ws)=true ->
   (i1 o q f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:ble (sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1<=e;omega)
 have u:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have t:ble (succ e) e=false:=by cases h:ble (succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have y:beq e e=true:=Nat.beq_eq.mpr rfl;have x:beq (succ e) e=false:=by cases h:beq (succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   g9 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   w8 o q f pz m ws n a b j k i=true ->
   (i9 o q f true e e ls pz ws a b a.s1 b.s1 (lor (a9 j) (a9 k)) (g8 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [w8,false_eq_true,↓reduceIte] at l h;rw [c5] at h;obtain ⟨ab,h⟩:=f8 h;rw [c5,c5,c5,c5,c5,d6,d6,or_eq_true,or_eq_true] at h;unfold i9;simp only [false_eq_true,↓reduceIte,l,ab,Bool.not_true,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    k4,any_append,any_nil,k0,k3,or_eq_true]
   rcases h with h1 | h2 | h3
   . rw [c5] at h1;obtain ⟨hb,h1⟩:=f8 h1;simp only [k4] at hb;rw [c5] at h1
     obtain ⟨z,h1⟩:=f8 h1;simp only [k4] at z;obtain ⟨a1,h1⟩:=f8 h1;obtain ⟨hf,h1⟩:=f8 h1
     (first | unfold i3 at h1 | unfold i4 at h1);simp only [c5,j4,j9] at h1
     simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,k0,k3,or_eq_true,Bool.or_false]
     first
     | (have hd:=I6 q (f5 f false a b) j k (e3 i);simp only [f5,false_eq_true,↓reduceIte,j9] at hd;rw [hd] at a1)
     | (have hd:=I6 q (f5 f true a b) j k (e3 i);simp only [f5,false_eq_true,↓reduceIte,j9] at hd;rw [hd] at a1)
     rw [d6] at z;left;left;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨hb,z⟩,and_eq_true_iff.mpr ⟨a1,h1⟩⟩
   . obtain ⟨r,h2⟩:=f8 h2;rw [c5] at h2
     obtain ⟨aa,h2⟩:=f8 h2;obtain ⟨hf,h2⟩:=f8 h2;rw [c5] at h2;(first | unfold i3 at h2 | unfold i4 at h2);simp only [c5,j4,j9] at h2;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,k0,k3,or_eq_true,Bool.or_false]
     first
     | (have hc:=(w4 (f5 f false a b) a j k i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     | (have hc:=(w4 (f5 f true a b) a j k i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     left;right;exact and_eq_true_iff.mpr ⟨aa,and_eq_true_iff.mpr ⟨r,h2⟩⟩
   . obtain ⟨r,h3⟩:=f8 h3;rw [c5] at h3
     obtain ⟨a2,h3⟩:=f8 h3;obtain ⟨hf,h3⟩:=f8 h3;rw [c5] at h3;(first | unfold i3 at h3 | unfold i4 at h3);simp only [c5,j4,j9] at h3;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,k0,k3,or_eq_true,Bool.or_false]
     first
     | (have hc:=(w4 (f5 f false a b) b j k i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     | (have hc:=(w4 (f5 f true a b) b j k i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     right;exact and_eq_true_iff.mpr ⟨a2,and_eq_true_iff.mpr ⟨r,h3⟩⟩)
 unfold F1;exact P6 o q f e e ls pz m ws _ _
  (fun a b j k i hws l h=>p false a b j k i hws l (by simpa only [w8,c5,false_eq_true,↓reduceIte] using h))
  (fun a b j k i hws l h=>p true a b j k i hws l (by simpa only [w8,c5,↓reduceIte] using h))
theorem Rj (m q f e sz ls pz:ℕ) (k:ℕ->ℕ->List I->Bool) (ws:List I)
  (hsz:succ sz < e) :
  F2 m q f (shiftRight f 5) ls pz (beq (succ (succ sz)) e) k ws (e3 ws)=true ->
   (i1 m q f true e sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have v:ble (sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1<=e;omega)
 have u:ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have t:ble (succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:beq (succ sz) e=false:=by cases h:beq (succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (l:Bool) a b n o i,
   ws=n.reverse++a::(o.reverse++b::i) ->
   g9 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   w9 m q f e sz pz k ws l a b n o i=true ->
   (i9 m q f true e sz ls pz ws a b a.s1 b.s1 (lor (a9 n) (a9 o)) (g8 n o i) i l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b n o i _ j h
  cases l <;> (
   simp only [w9,false_eq_true,↓reduceIte] at j h;rw [c5] at h;obtain ⟨a2,h⟩:=f8 h;rw [c5,c5,c5,c5,d6,d6,d6,or_eq_true,or_eq_true,or_eq_true] at h;unfold i9;simp only [false_eq_true,↓reduceIte,j,a2,Bool.not_true,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    k4,any_append,k0,k3,or_eq_true]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f8 h1;obtain ⟨hf,h1⟩:=f8 h1
     simp only [k4] at hb;rw [c5,c5] at h1;(first | unfold i3 at h1 | unfold i4 at h1);simp only [c5,j4,j9] at h1;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k0,k3,or_eq_true];left;left;left;exact and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f8 h2;simp only [k4] at hb;rw [c5] at h2;obtain ⟨a1,h2⟩:=f8 h2;obtain ⟨hf,h2⟩:=f8 h2
     rw [c5,c5] at h2;(first | unfold i3 at h2 | unfold i4 at h2);simp only [c5,j4,j9] at h2;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k0,k3,or_eq_true];left;left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨a1,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f8 h3;simp only [k4] at hb;rw [c5] at h3;obtain ⟨z,h3⟩:=f8 h3;obtain ⟨hf,h3⟩:=f8 h3
     rw [c5,c5] at h3;(first | unfold i3 at h3 | unfold i4 at h3);simp only [c5,j4,j9] at h3;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k0,k3,or_eq_true];left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨z,hb⟩,h3⟩
   . rw [c5] at h4;obtain ⟨r,h4⟩:=f8 h4;obtain ⟨hf,h4⟩:=f8 h4
     rw [c5,c5] at h4;(first | unfold i3 at h4 | unfold i4 at h4);simp only [c5,j4,j9] at h4;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k0,k3,or_eq_true];right;rw [and_eq_true];refine ⟨r,?_⟩
     cases hc:beq (succ (succ sz)) e
     . simp only [hc,false_eq_true,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨aa,h4⟩:=f8 h4;exact and_eq_true_iff.mpr ⟨aa,h4⟩)
 unfold F2;exact P6 m q f e sz ls pz k ws _ _
  (fun a b n o i hws j h=>p false a b n o i hws j (by simpa only [w9,c5,false_eq_true,↓reduceIte] using h))
  (fun a b n o i hws j h=>p true a b n o i hws j (by simpa only [w9,c5,↓reduceIte] using h))
theorem Qx (i target k j f k2:ℕ) (p:Bool×h7) :
  j3 i target k j f (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (r8 target p.2.ws||(r9 i j f (succ (succ k2)) p).any
    (fun q=>j3 i target k j f (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases hnb:p.1
 . unfold j3 r9
   simp only [hnb,false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,I8];unfold J8;simp only [c5,d6,K1,l4,or_eq_true];intro h
   rcases h with hg | e
   . exact Or.inl hg
   . right
     obtain ⟨m,e⟩:=f8 e;obtain ⟨l,e⟩:=f8 e;simp only [l,↓reduceIte,List.any_map,Function.comp_def]
     cases hsz:beq (g6 p.2.ws) (succ (succ (succ (succ k2))))
     . rw [hsz] at e
       have s:g6 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=Nat.ble_eq.mp m;have hne:g6 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw [Nat.beq_eq.mpr he] at hsz;cases hsz
        omega
       rw [Z9 i j f (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz _ p.2.ws s] at e;exact e
     . rw [hsz] at e
       rw [Nat.beq_eq.mp hsz];rw [I9 i j f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold j3 r9
   simp only [hnb,↓reduceIte,Bool.not_true,Bool.false_or,I8];unfold K2;simp only [c5,d6,K1,Ar,An,l4,or_eq_true];intro h
   rcases h with hg | e
   . exact Or.inl hg
   . right
     obtain ⟨m,e⟩:=f8 e;have hle_all:g6 p.2.ws<=succ (succ (succ (succ k2))):=Nat.ble_eq.mp m
     cases hszT:beq (g6 p.2.ws) (succ (succ (succ (succ k2))))
     . rw [hszT] at e
       simp only [hszT,↓reduceIte,false_eq_true,any_append,List.any_map,Function.comp_def,or_eq_true];have hneT:g6 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw [Nat.beq_eq.mpr he] at hszT;cases hszT
       cases hsz0:beq (g6 p.2.ws) (succ (succ (succ k2)))
       . rw [hsz0] at e
         have hne0:g6 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw [Nat.beq_eq.mpr he] at hsz0;cases hsz0
         cases hsz1:beq (succ (g6 p.2.ws)) (succ (succ (succ k2)))
         . rw [hsz1] at e
           rw [or_eq_true] at e;have hne1:succ (g6 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw [Nat.beq_eq.mpr he] at hsz1;cases hsz1
           have r:succ (g6 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases e with hb | hu
           . left;exact Rj i j f (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz _ p.2.ws r hb
           . right;exact P7 i j f (c6 false p.2.ws) (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw [hsz1] at e
           rw [or_eq_true] at e;have n:succ (g6 p.2.ws)=succ (succ (succ k2)):=Nat.beq_eq.mp hsz1
           rcases e with hb | hu
           . left;exact Ri i j f (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz _ p.2.ws n (by simpa [l4] using hb)
           . right;exact P7 i j f (c6 false p.2.ws) (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw [hsz0] at e
         rw [or_eq_true] at e;have o:g6 p.2.ws=succ (succ (succ k2)):=Nat.beq_eq.mp hsz0
         rcases e with hb | hu
         . left;rw [o];exact Rh i j f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have t:false=ble (succ (g6 p.2.ws)) (succ (succ (succ k2))):=by
            cases hb2:ble (succ (g6 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=Nat.ble_eq.mp hb2;omega
           exact P7 i j f (c6 false p.2.ws) (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) t p.2.ws [] hu
     . rw [hszT] at e
       obtain ⟨l,e⟩:=f8 e;simp only [hszT,l,↓reduceIte,List.any_map,Function.comp_def];rw [Nat.beq_eq.mp hszT];rw [I9 i j f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
theorem Oe (i target f l e k2:ℕ) (ps:List (Bool×h7))
  (k:ps.all (fun p=>!r8 target p.2.ws)=true)
  (j:(ps.flatMap (r9 i l e (succ (succ k2)))).all
   (fun q=>!j3 i target f l e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!j3 i target f l e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at k j ⊢;intro p hp;have hg:r8 target p.2.ws=false:=by simpa using k p hp
 rw [Bool.not_eq_true']
 cases h:j3 i target f l e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso
   have m:=Qx i target f l e k2 p h;rw [hg,Bool.false_or,List.any_eq_true] at m;obtain ⟨q,hq,n⟩:=m;have hm:q ∈ ps.flatMap (r9 i l e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩
   have:=j q hm
   simp [n] at this
theorem Y0 (h target f k e k2:ℕ) (rs:List h7)
  (j:rs.all (fun s=>!r8 target s.ws)=true)
  (i:(rs.flatMap (fun s=>r9 h k e (succ (succ k2)) (true,s))).all
   (fun q=>!j3 h target f k e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!j3 h target f k e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Oe h target f k e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using j)
  (by simpa [List.flatMap_map,Function.comp] using i)
 simpa [List.all_map,Function.comp] using h1
def f1 (ws:List I):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def t9 (h e f k:ℕ) (l:List I):Bool:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub f (f1 l)) e) e&&beq (c6 (!beq l.length (k+1)) l) h&&(if beq l.length k then p3 h l else true)
end FastEval
section Soundness
def E8 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,b3 x l<=1/\(b3 x l=1->P l)
structure d7 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:I):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=p6 pairs w.tt
 hhi:w.hi=p5 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:E8 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:E8 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=m0 lanes.length^^^w.c
lemma l7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:I}
  (hw:d7 M pairs lanes w) :
  E8 w.c lanes.length (fun l=>f2 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q0 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,n2];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=R0 i f;refine ⟨h1,fun he=>(r4 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (h ha)
 . exact Or.inr (e hb)
lemma l9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:I}
  (hw:d7 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,q2,q1];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma l6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:I}
  (hw:d7 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,q2,q1];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma s8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:I}
  (hw:d7 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_xor,q2,q1];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Qd {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:I}
  (hw:d7 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_xor,Nat.testBit_land]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Rx {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:I}
  (ha:d7 M pairs lanes a) (hb:d7 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d7 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m0 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [p7,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Rt]
 . rw [ha.hhi,hb.hhi,Rr]
 . refine ⟨q0 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [n2];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=R0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [p7]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨r0 ha.hb.1,fun l hl=>?_⟩
   rw [r5];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=K0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [p7,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Se {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:I}
  (ha:d7 M pairs lanes a) (hb:d7 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d7 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m0 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q3,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Sc]
 . rw [ha.hhi,hb.hhi,Rz]
 . refine ⟨r0 ha.ha.1,fun l hl=>?_⟩
   rw [r5];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=K0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q3,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q0 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [n2];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=R0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q3]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,w5 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,w5 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Ry {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:I}
  (i:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (e:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:d7 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  d7 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub;simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢;revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Ru (fun pq h=>(i pq h).1)]
 . rw [ha.hhi,Rs (fun pq h=>(i pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,q2,q1]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . rw [ha.ha0]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_xor]
   cases a.s1.testBit r <;> cases a.s0.testBit r <;> rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩;have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [D8 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩;have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [D8 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
 . exact ha.hnc
lemma Qo {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:I} {pz:ℕ}
  (s:∀ p ∈ lanes,p.1≠0)
  (ha:d7 M pairs lanes a) (hb:d7 M pairs lanes b)
  (i:pz < 64^lanes.length)
  (f:∀ l < lanes.length,32<=b3 pz l)
  (q:∀ l < lanes.length,b3 pz l<=62)
  (m:Bool) :
  (if m then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have j:∀ (w:I),d7 M pairs lanes w->∀ l < lanes.length,¬(b3 w.a l=1/\b3 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩;have v:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact s _ v (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ Ac (O9 _) (l7 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ Ac (O9 _) (l7 hb).1;have r:a.c < 64^lanes.length:=(l7 ha).1;have hbc_lt:b.c < 64^lanes.length:=(l7 hb).1;have hadd:=N9 lanes.length pz (a.c&&&b.c) i (r0 r) (fun l hl=>by
  rw [r5];have:=q l hl;have:=((l7 ha).2 l hl).1;have:=((l7 hb).2 l hl).1
  have:=(K0 (by omega:b3 a.c l<=1) (by omega:b3 b.c l<=1)).1;omega)
 cases m <;> simp only [↓reduceIte,false_eq_true,h8,h9]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have k:d < 64^lanes.length:=q0 (r0 ha.ha.1) (r0 hb.ha.1);have h:zc < 64^lanes.length:=q0 (q0 ha.ha.1 hb.ha.1) (r0 ha.hb.1);have e:∀ l < lanes.length,b3 d l<=1/\b3 d l+b3 (a.c&&&b.c) l=b3 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=j a ha l hl;have h6:=j b hb l hl;have hbit:=Qf h1 h2 h3 h4 h5 h6;have o:b3 a.nc l=1^^^(b3 a.a l|||b3 a.b l):=by
     rw [ha.hnc,ha.hc,E1,D0 _ _ hl,n2]
    have n:b3 b.nc l=1^^^(b3 b.a l|||b3 b.b l):=by
     rw [hb.hnc,hb.hc,E1,D0 _ _ hl,n2]
    have u:b3 a.c l=b3 a.a l|||b3 a.b l:=by rw [ha.hc,n2]
    have t:b3 b.c l=b3 b.a l|||b3 b.b l:=by rw [hb.hc,n2]
    simpa [d,zc,n2,r5,o,n,u,t] using hbit
   have hsub1:=k5 lanes.length pz d i k (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have hsub2:=k5 lanes.length (pz+(a.c&&&b.c)) zc hadd.1 h (fun l hl=>by
    rw [hadd.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Y8 lanes.length _ _ hsub1.1 hsub2.1 (fun l hl=>by
    change b3 (pz - d) l=b3 (pz+(a.c&&&b.c) - zc) l;rw [hsub1.2 l hl,hsub2.2 l hl,hadd.2 l hl]
    have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have k:d < 64^lanes.length:=q0 (r0 ha.hb.1) (r0 hb.hb.1);have h:zc < 64^lanes.length:=q0 (r0 ha.ha.1) (q0 ha.hb.1 hb.hb.1);have e:∀ l < lanes.length,b3 d l<=1/\b3 d l+b3 (a.c&&&b.c) l=b3 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=j a ha l hl;have h6:=j b hb l hl;have hbit:=Qm h1 h2 h3 h4 h5 h6;have o:b3 a.nc l=1^^^(b3 a.a l|||b3 a.b l):=by
     rw [ha.hnc,ha.hc,E1,D0 _ _ hl,n2]
    have n:b3 b.nc l=1^^^(b3 b.a l|||b3 b.b l):=by
     rw [hb.hnc,hb.hc,E1,D0 _ _ hl,n2]
    have u:b3 a.c l=b3 a.a l|||b3 a.b l:=by rw [ha.hc,n2]
    have t:b3 b.c l=b3 b.a l|||b3 b.b l:=by rw [hb.hc,n2]
    simpa [d,zc,n2,r5,o,n,u,t] using hbit
   have hsub1:=k5 lanes.length pz d i k (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have hsub2:=k5 lanes.length (pz+(a.c&&&b.c)) zc hadd.1 h (fun l hl=>by
    rw [hadd.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Y8 lanes.length _ _ hsub1.1 hsub2.1 (fun l hl=>by
    change b3 (pz - d) l=b3 (pz+(a.c&&&b.c) - zc) l;rw [hsub1.2 l hl,hsub2.2 l hl,hadd.2 l hl]
    have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Oi {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:I}
  (ha:d7 M pairs lanes a) (hb:d7 M pairs lanes b) (e:Bool) :
  ∀ l < lanes.length,
   let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b3 (a.c&&&b.c) l<=b3 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,false_eq_true,r5,n2]
 . exact Oz h1 h2 h3 h4
 . exact Pj h1 h2 h3 h4
lemma Rn (M p q a b z:ℕ) (hz:z ∈ e4 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Rw (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ f4 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [f4,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma B0 (M p q a b z:ℕ) (hz:z ∈ e4 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Re (M p q a b z:ℕ) (hz:z ∈ e4 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma A4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List I} (f:∀ w ∈ ws,d7 M pairs lanes w)
  (h:i2 (e4 M) (f4 M) target nu zs (ws.map I.tt).toFinset) :
  c6 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [k7,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have i:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Nx (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    i (Rn M pairs[r].1 pairs[r].2) (Rw M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [l6 (f w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e2 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at e;rw [l6 (f w hw)] at e;simp [hr] at e
lemma O4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List I} (f:∀ w ∈ ws,d7 M pairs lanes w)
  (h:i2 (e4 M) (f4 M) target 0 zs (ws.map I.tt).toFinset) :
  c6 false ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [k7,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have i:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩;obtain ⟨t,ht,hd⟩:=Ny (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    i (B0 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l9 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e2 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at e;rw [l9 (f w hw)] at e;simp [hr] at e
lemma y4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List I} (j:(ws.map I.tt).Nodup)
  (i:∀ w ∈ ws,d7 M pairs lanes w)
  (h:i2 (e4 M) (f4 M) target nu zs (ws.map I.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  c6 false ws=2^pairs.length - 1:=by
 have hcard_le:=m7 h;rw [List.toFinset_card_of_nodup j,List.length_map,hc] at hcard_le;have f:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r;rw [k7,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have l:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩;obtain ⟨t,ht,hd⟩:=O3 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    l (B0 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup j,List.length_map,hc,f])
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l9 (i w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e2 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at e;rw [l9 (i w hw)] at e;simp [hr] at e
theorem N6 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),i2 (e4 M) (f4 M) target nu zs s->s.card=zs.length ->
  ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < pairs.length),
    (∃ w ∈ R,w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false) \/
    (∃ w ∈ S,w.testBit pairs[r].1=false/\w.testBit pairs[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro nu s ah hc
  rcases ah with ⟨s',⟨⟨A,rest,⟨a,b,aj,rfl,hz⟩,n,hs,rfl⟩,q⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,hz⟩,n,hs,rfl⟩,q⟩⟩
  . have p:z ∉ rest:=fun hm=>n (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=m7 q;rw [Finset.card_insert_of_notMem p] at htcard;have hs':s=insert a (insert b rest):=by rw [hs];ext x;simp
    by_cases k:a ∈ rest\/b ∈ rest
    . have hrc:rest.card ≥ zs.length:=by
       rw [hs'] at hc;simp only [length_cons] at hc
       rcases k with ha' | hb'
       . rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc
         have:=Finset.card_insert_le b rest;omega
       . rw [Finset.insert_eq_of_mem hb'] at hc
         have:=Finset.card_insert_le a rest;omega
      have j:(insert z rest).card=zs.length+1:=by
       rw [Finset.card_insert_of_notMem p];omega
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have hpr:=hp _ (List.getElem_mem hr);obtain ⟨w,hw,hd⟩:=O3 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (B0 M pairs[r].1 pairs[r].2) q j
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases B0 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
        . exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
      . exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at k;obtain ⟨i,m⟩:=k
      have ai:s.card=rest.card+2:=by
       rw [hs',Finset.card_insert_of_notMem (by simp [aj,i]),Finset.card_insert_of_notMem m]
      have j:(insert z rest).card=zs.length:=by
       rw [Finset.card_insert_of_notMem p];simp only [length_cons] at hc;omega
      obtain ⟨R',S',hR',hS',l,o⟩:=ih nu (insert z rest) q j;have y:R'.erase z ⊆ rest:=fun u hu =>
       (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      have v:S'.erase z ⊆ rest:=fun u hu =>
       (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      by_cases ab:z ∈ R'
      . have aa:z ∉ S':=Finset.disjoint_left.mp l ab
        have e:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>aa (he ▸ hu));refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b y),
         e.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
        . rw [Finset.disjoint_left];intro u hu ac
          rcases Finset.mem_insert.mp hu with rfl | af
          . exact i (e ac)
          . rcases Finset.mem_insert.mp af with rfl | ae
            . exact m (e ac)
            . exact Finset.disjoint_left.mp l (Finset.mem_erase.mp ae).2 ac
        . rcases o r hr with ⟨w,hw,a2⟩ | ⟨w,hw,a1⟩
          . by_cases t:w=z
            . subst t
              rcases B0 M pairs[r].1 pairs[r].2 a b w hz a2 with h1 | h2
              . exact Or.inl ⟨a,by simp,h1⟩
              . exact Or.inl ⟨b,by simp,h2⟩
            . exact Or.inl ⟨w,by simp [t,hw],a2⟩
          . exact Or.inr ⟨w,hw,a1⟩
      . by_cases aa:z ∈ S'
        . have f:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>ab (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           f.trans (fun u hu=>hs' ▸ by simp [hu]),
           hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b v),?_,fun r hr=>?_⟩
          . rw [Finset.disjoint_right];intro u hu ad
            rcases Finset.mem_insert.mp hu with rfl | af
            . exact i (f ad)
            . rcases Finset.mem_insert.mp af with rfl | ae
              . exact m (f ad)
              . exact Finset.disjoint_right.mp l (Finset.mem_erase.mp ae).2 ad
          . rcases o r hr with ⟨w,hw,a2⟩ | ⟨w,hw,a1⟩
            . exact Or.inl ⟨w,hw,a2⟩
            . by_cases t:w=z
              . subst t
                rcases Re M pairs[r].1 pairs[r].2 a b w hz a1 with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [t,hw],a1⟩
        . have f:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>ab (he ▸ hu))
          have e:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>aa (he ▸ hu));exact ⟨R',S',f.trans (fun u hu=>hs' ▸ by simp [hu]),e.trans (fun u hu=>hs' ▸ by simp [hu]),l,o⟩
  . have p:z ∉ rest:=fun hm=>n (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=m7 q;rw [Finset.card_insert_of_notMem p] at htcard;have hs':s=insert a rest:=by rw [hs];ext x;simp
    have i:a ∉ rest:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [length_cons] at hc;omega
    have ai:s.card=rest.card+1:=by rw [hs',Finset.card_insert_of_notMem i]
    have j:(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem p];simp only [length_cons] at hc;omega
    have ag:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1;refine ⟨rest,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have hpr:=hp _ (List.getElem_mem hr);obtain ⟨w,hw,hd⟩:=O3 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (B0 M pairs[r].1 pairs[r].2) q j
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [ag,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma Y2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List I) (j:∀ w ∈ ws,d7 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map I.tt).toFinset) (hS:S ⊆ (ws.map I.tt).toFinset) (l:Disjoint R S)
  (t:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  p3 (2^pairs.length - 1) ws=true:=by
 rw [Q3,and_eq_true]
 set m60:=2^pairs.length - 1
 set once:=m60^^^g5 ws
 have q:∀ w ∈ ws,land once w.s0≠0->w.tt ∈ R:=by
  intro w hw s;have v:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra hno;push Not at hno
   apply s;apply Nat.eq_of_testBit_eq;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (hno r)
   rw [h8,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=v;rw [Nat.testBit_land,and_eq_true] at e;have hws0:=e.2;rw [l9 (j w hw)] at hws0;split_ifs at hws0 with hr;rw [and_eq_true,Bool.not_eq_true'] at hws0;have h:w.s1.testBit r=true:=by rw [l6 (j w hw)];simp [hr,hws0.1,hws0.2]
  have i:(g5 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hr,decide_true] at ho
   cases hd:(g5 ws).testBit r <;> simp [hd] at ho ⊢
  rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
  . obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
    have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (j w' hw')];simp [hr,f,k]
    have heq:=I5 ws r i w hw w' hw' h hw'_s1;exact heq ▸ hu
  . exfalso
    obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (j w' hw')];simp [hr,f,k]
    have heq:=I5 ws r i w hw w' hw' h hw'_s1;rw [<- heq,hws0.1] at f;cases f
 have p:∀ w ∈ ws,land once w.a0≠0->w.tt ∈ S:=by
  intro w hw s;have v:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra hno;push Not at hno
   apply s;apply Nat.eq_of_testBit_eq;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (hno r)
   rw [h8,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=v;rw [Nat.testBit_land,and_eq_true] at e;have hwa0:=e.2;rw [s8 (j w hw)] at hwa0;split_ifs at hwa0 with hr;rw [and_eq_true,Bool.not_eq_true'] at hwa0;have h:w.s1.testBit r=true:=by rw [l6 (j w hw)];simp [hr,hwa0.1,hwa0.2]
  have i:(g5 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hr,decide_true] at ho
   cases hd:(g5 ws).testBit r <;> simp [hd] at ho ⊢
  rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
  . exfalso
    obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (j w' hw')];simp [hr,f,k]
    have heq:=I5 ws r i w hw w' hw' h hw'_s1;rw [<- heq,hwa0.1] at f;cases f
  . obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
    have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (j w' hw')];simp [hr,f,k]
    have heq:=I5 ws r i w hw w' hw' h hw'_s1;exact heq ▸ hu
 constructor
 . rw [List.all_eq_true];intro w hw
   unfold B4;rw [or_eq_true]
   by_cases h1:land once w.s0=0
   . exact Or.inl (Nat.beq_eq.mpr h1)
   . right;apply Nat.beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp l (q w hw h1) (p w hw h2)
 . rw [Nat.beq_eq];apply Nat.eq_of_testBit_eq;intro r
   rw [Pn,Nat.testBit_two_pow_sub_one]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,List.any_eq_true]
     rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
       refine ⟨w,hw,?_⟩;have m:beq (land once w.a0) 0=true:=Nat.beq_eq.mpr (by
        by_contra s;exact Finset.disjoint_left.mp l hu (p w hw s))
       unfold v4;simp only [m,↓reduceIte]
       by_cases n:beq (land once w.s0) 0=true
       . simp only [n,↓reduceIte];rw [l6 (j w hw)];simp [hr,f,k]
       . simp only [n,false_eq_true,↓reduceIte];rw [l9 (j w hw)];simp [hr,f,k]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
       refine ⟨w,hw,?_⟩;have n:beq (land once w.s0) 0=true:=Nat.beq_eq.mpr (by
        by_contra s;exact Finset.disjoint_right.mp l hu (q w hw s))
       unfold v4;simp only [n,↓reduceIte]
       by_cases m:beq (land once w.a0) 0=true
       . simp only [m,↓reduceIte];rw [l6 (j w hw)];simp [hr,f,k]
       . simp only [m,false_eq_true,↓reduceIte];rw [s8 (j w hw)];simp [hr,f,k]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(v4 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,o⟩:=List.any_eq_true.mp ha
       unfold v4 at o;split_ifs at o
       . rw [l6 (j w hw)] at o;simp [hr] at o
       . rw [s8 (j w hw)] at o;simp [hr] at o
       . rw [l9 (j w hw)] at o;simp [hr] at o
lemma O0 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List I} (j:(ws.map I.tt).Nodup)
  (i:∀ w ∈ ws,d7 M pairs lanes w)
  (h:i2 (e4 M) (f4 M) target nu zs (ws.map I.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  p3 (2^pairs.length - 1) ws=true:=by
 have hcard_le:=m7 h;rw [List.toFinset_card_of_nodup j,List.length_map,hc] at hcard_le
 by_cases htight:zs.length+1=k
 . have hcut0:=y4 hp j i h (Nat.le_refl _) (by omega)
   refine Y2 ws i (ws.map I.tt).toFinset ∅ (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have hbit:=congrArg (fun x=>x.testBit r) hcut0;rw [k7,Nat.testBit_two_pow_sub_one] at hbit;simp only [hr,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,e⟩:=hbit;change w.s0.testBit r=true at e;rw [l9 (i w hw)] at e;simp only [hr,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at e;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have l:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,f,m⟩ :=
    N6 hp zs nu (ws.map I.tt).toFinset h (by rw [List.toFinset_card_of_nodup j,List.length_map,hc,l])
   exact Y2 ws i R S hR hS f m
lemma Po {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw:I} {r:List I} (v:((nw::r).map I.tt).Nodup)
  (t:∀ w ∈ nw::r,d7 M pairs lanes w)
  (h:i2 (e4 M) (f4 M) target nu zs ((nw::r).map I.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (c6 true r) nw.s0) (2^pairs.length - 1) ||
   beq (lor (c6 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have hcard_le:=m7 h;rw [List.toFinset_card_of_nodup v,List.length_map,hc] at hcard_le;have n:∃ R S:Finset ℕ,R ⊆ ((nw::r).map I.tt).toFinset/\S ⊆ ((nw::r).map I.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have hcut0:=y4 hp v t h (Nat.le_refl _) (by omega)
    refine ⟨((nw::r).map I.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have hbit:=congrArg (fun x=>x.testBit i) hcut0;rw [k7,Nat.testBit_two_pow_sub_one] at hbit;simp only [hi,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,j⟩:=hbit;change w.s0.testBit i=true at j;rw [l9 (t w hw)] at j;simp only [hi,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at j;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),j.1,j.2⟩
  . exact N6 hp zs nu _ h (by rw [List.toFinset_card_of_nodup v,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,s,q⟩:=n;have hwf_nw:=t nw (by simp)
 have e:∀ w ∈ r,d7 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have p:∀ i,pairs.length<=i->(c6 true r).testBit i=false:=fun i hi=>by
  rw [k7];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l6 (e w hw)];simp [show ¬ i < pairs.length by omega]
 rw [or_eq_true,Nat.beq_eq,Nat.beq_eq]
 by_cases o:nw.tt ∈ R
 . left;apply Nat.eq_of_testBit_eq;intro i
   rw [h9,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,or_eq_true]
     rcases q i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
       rcases mem_cons.mp hw with rfl | f
       . right;rw [l9 hwf_nw];simp [hi,m,l]
       . left;rw [k7,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l6 (e w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
       rcases mem_cons.mp hw with rfl | f
       . exact absurd hu (Finset.disjoint_left.mp s o)
       . left;rw [k7,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l6 (e w f)];simp [hi,m,l]
   . simp only [hi,decide_false,p i (Nat.le_of_not_lt hi),Bool.false_or]
     rw [l9 hwf_nw];simp [hi]
 . right;apply Nat.eq_of_testBit_eq;intro i
   rw [h9,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,or_eq_true]
     rcases q i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
       rcases mem_cons.mp hw with rfl | f
       . exact absurd hu o
       . left;rw [k7,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l6 (e w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
       rcases mem_cons.mp hw with rfl | f
       . right;rw [s8 hwf_nw];simp [hi,m,l]
       . left;rw [k7,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l6 (e w f)];simp [hi,m,l]
   . simp only [hi,decide_false,p i (Nat.le_of_not_lt hi),Bool.false_or]
     rw [s8 hwf_nw];simp [hi]
lemma Z8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw kw:I} {r:List I} (v:((nw::kw::r).map I.tt).Nodup)
  (q:∀ w ∈ nw::kw::r,d7 M pairs lanes w)
  (h:i2 (e4 M) (f4 M) target nu zs ((nw::kw::r).map I.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  x8 (2^pairs.length - 1) (c6 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have hcard_le:=m7 h;rw [List.toFinset_card_of_nodup v,List.length_map,hc] at hcard_le;have o:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map I.tt).toFinset/\S ⊆ ((nw::kw::r).map I.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have hcut0:=y4 hp v q h (Nat.le_refl _) (by omega)
    refine ⟨((nw::kw::r).map I.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have hbit:=congrArg (fun x=>x.testBit i) hcut0;rw [k7,Nat.testBit_two_pow_sub_one] at hbit;simp only [hi,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,j⟩:=hbit;change w.s0.testBit i=true at j;rw [l9 (q w hw)] at j;simp only [hi,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at j;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),j.1,j.2⟩
  . exact N6 hp zs nu _ h (by rw [List.toFinset_card_of_nodup v,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,f,z⟩:=o;have hwf_nw:=q nw (by simp)
 have hwf_kw:=q kw (by simp)
 have l:∀ w ∈ r,d7 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have y:∀ i,pairs.length<=i->(c6 true r).testBit i=false:=fun i hi=>by
  rw [k7];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l6 (l w hw)];simp [show ¬ i < pairs.length by omega]
 have e:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (c6 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 a1 a2 aa ab;apply Nat.eq_of_testBit_eq;intro i;rw [h9,h9,Nat.testBit_lor,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,or_eq_true]
    rcases z i hi with ⟨u,hu,n,m⟩ | ⟨u,hu,n,m⟩
    . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
      rcases mem_cons.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (a2 rfl)
        . left;right;simp only [↓reduceIte,false_eq_true];rw [l9 hwf_nw];simp [hi,n,m]
      . rcases mem_cons.mp hw' with rfl | p
        . cases b2;· exact absurd hu (ab rfl)
          . right;simp only [↓reduceIte,false_eq_true];rw [l9 hwf_kw];simp [hi,n,m]
        . left;left;rw [k7,List.any_eq_true];refine ⟨w,p,?_⟩
          change w.s1.testBit i=true;rw [l6 (l w p)];simp [hi,n,m]
    . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
      rcases mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,false_eq_true];rw [s8 hwf_nw];simp [hi,n,m]
        . exact absurd hu (a1 rfl)
      . rcases mem_cons.mp hw' with rfl | p
        . cases b2;· right;simp only [↓reduceIte,false_eq_true];rw [s8 hwf_kw];simp [hi,n,m]
          . exact absurd hu (aa rfl)
        . left;left;rw [k7,List.any_eq_true];refine ⟨w,p,?_⟩
          change w.s1.testBit i=true;rw [l6 (l w p)];simp [hi,n,m]
  . simp only [hi,decide_false,y i (Nat.le_of_not_lt hi),Bool.false_or]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,false_eq_true]
    . rw [s8 hwf_nw,s8 hwf_kw];simp [hi]
    . rw [s8 hwf_nw,l9 hwf_kw];simp [hi]
    . rw [l9 hwf_nw,s8 hwf_kw];simp [hi]
    . rw [l9 hwf_nw,l9 hwf_kw];simp [hi]
 unfold x8;simp only [c5,d6,or_eq_true,Nat.beq_eq]
 by_cases s:nw.tt ∈ R <;> by_cases t:kw.tt ∈ R
 . left;exact e true true (fun _=>Finset.disjoint_left.mp f s) (by simp) (fun _=>Finset.disjoint_left.mp f t) (by simp)
 . right;left;exact e true false (fun _=>Finset.disjoint_left.mp f s) (by simp) (by simp) (fun _=>t)
 . right;right;left;exact e false true (by simp) (fun _=>s) (fun _=>Finset.disjoint_left.mp f t) (by simp)
 . right;right;right;exact e false false (by simp) (fun _=>s) (by simp) (fun _=>t)
lemma O5 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List I}
  (j:(ws.map I.tt).Nodup)
  (h:i2 (e4 M) (f4 M) target nb.toNat zs (ws.map I.tt).toFinset) (t:zs.length<=1) :
  s3 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=I4 j h;simp [s3,d6,ha]
 | cons z zs =>
  have p:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [length_cons] at t;omega)
  subst p
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,v,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,rest,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z rest={target} at f
    have k:z ∉ rest:=fun hm=>i (hs ▸ Finset.mem_union_right _ hm);have m:rest=∅:=by
     have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem k,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=target:=Finset.singleton_injective (by simpa using f)
    subst l;have hs':(ws.map I.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw [<- List.length_map I.tt,<- List.toFinset_card_of_nodup j,hs',Finset.card_pair v]
    match ws,o,hs' with
    | [x,y],_,hs' =>
     have e:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have q:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=e ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=e ▸ by simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy;have r:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp j).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [s3,d6,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only [s3,d6,or_eq_true,Nat.beq_eq,h8];left;rw [h1,h2,Nat.and_comm,<- he]
       . simp only [s3,d6,or_eq_true,Nat.beq_eq,h9];right;rw [h1,h2,Nat.or_comm,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z rest={target} at f;have k:z ∉ rest:=fun hm=>i (hs ▸ Finset.mem_union_right _ hm);have m:rest=∅:=by
      have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem k,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=target:=Finset.singleton_injective (by simpa using f)
     subst l;have hs':(ws.map I.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=I4 j hs';simp only [f4,Finset.mem_filter,Finset.mem_singleton] at hz;have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [<- Nat.xor_assoc] using this.symm
     simp [s3,d6,hx,u]
lemma Z1 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List I}
  (bg:(ws.map I.tt).Nodup) (ap:∀ w ∈ ws,w.tt&&&M=w.tt) (bf:target≠0) (be:target≠M)
  (h:i2 (e4 M) (f4 M) target nb.toNat zs (ws.map I.tt).toFinset) (hle:zs.length<=2) :
  v5 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha;simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_xor] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length<=1
 . have hr1:=O5 bg h h1
   cases ws with
   | nil=>simp [s3] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [v5,s3] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [s3,d6,or_eq_true,Nat.beq_eq] at hr1;simp only [v5,c5,d6,or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [s3] at hr1
 . have an:zs.length=2:=by omega
   have hcard_ws:=m7 h;rw [List.toFinset_card_of_nodup bg,List.length_map,an] at hcard_ws
   match zs,an with
   | [z1,z2],_ =>
    have bm:∃ isU1 isU2 s1 s2,
      isU1.toNat+isU2.toNat<=nb.toNat /\
      o9 (e4 M) (f4 M) isU1 (ws.map I.tt).toFinset z1 s1 /\
      o9 (e4 M) (f4 M) isU2 s1 z2 s2/\s2={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨s2,⟨ao,ah⟩ | ⟨bo,ao,ah⟩⟩⟩ | ⟨bp,hs1,⟨s2,⟨ao,ah⟩ | ⟨bo,ao,ah⟩⟩⟩⟩
     . exact ⟨false,false,s1,s2,by simp,hs1,ao,ah⟩
     . exact ⟨false,true,s1,s2,by simp;omega,hs1,ao,ah⟩
     . exact ⟨true,false,s1,s2,by simp;omega,hs1,ao,ah⟩
     . exact ⟨true,true,s1,s2,by cases nb <;> simp at bp bo,hs1,ao,ah⟩
    obtain ⟨isU1,isU2,s1,s2,a2,⟨A1,rest1,s,b2,hs0,rfl⟩,⟨A2,rest2,o,b1,hs1,rfl⟩,ah⟩:=bm;have bk:z2 ∉ rest2:=fun hm=>b1 (hs1 ▸ Finset.mem_union_right _ hm);have bl:rest2=∅:=by
     have hc:=congrArg Finset.card ah;rw [Finset.card_insert_of_notMem bk,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst bl;have hz2g:z2=target:=Finset.singleton_injective (by simpa using ah)
    subst z2;have hs1':insert z1 rest1=A2:=by simpa using hs1
    have ai:z1 ∉ rest1:=fun hm=>b2 (hs0 ▸ Finset.mem_union_right _ hm);have au:ws≠[]:=by
     intro he;subst he;simp only [List.map_nil,List.toFinset_nil] at hs0
     cases isU1
     . rcases s with ⟨a,_,_,rfl,_⟩
       exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
     . rcases s with ⟨a,rfl,_⟩
       exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
    match ws,hcard_ws,au with
    | [x],_,_ =>
     have aj:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     cases isU1 with
     | false =>
      exfalso;rcases s with ⟨a,b,ax,rfl,_⟩;have ha:a ∈ ({x.tt}:Finset ℕ):=aj ▸ Finset.mem_union_left _ (by simp)
      have hb:b ∈ ({x.tt}:Finset ℕ):=aj ▸ Finset.mem_union_left _ (by simp)
      simp only [Finset.mem_singleton] at ha hb;exact ax (ha.trans hb.symm)
     | true =>
      rcases s with ⟨a,rfl,ag⟩
      have bn:x.tt=a:=(Finset.mem_singleton.mp (aj ▸ Finset.mem_union_left _ (by simp))).symm
      have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp ag).1;have ak:rest1 ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:Finset ℕ):=aj ▸ Finset.mem_union_right _ hu
       simpa [bn] using this
      cases isU2 with
      | false =>
       exfalso;rcases o with ⟨u,v,aa,rfl,m⟩;have am:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 ak;have hu:u=z1\/u=a:=by simpa using am (by simp)
       have hv:v=z1\/v=a:=by simpa using am (by simp)
       have l:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
         first | exact absurd rfl aa | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hza:=j a (bn ▸ ap x (by simp))
       simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m
       rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases m.1 with h | h
         . exact bf (h.trans (e ▸ hza.1))
         . exact be (h.trans (e ▸ hza.2))
       . rcases m.1 with h | h
         . exact bf (h.trans (Nat.and_comm _ _ ▸ e ▸ hza.1))
         . exact be (h.trans (Nat.or_comm _ _ ▸ e ▸ hza.2))
      | true =>
       cases nb <;> simp at a2
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp bg).1
     have az:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [<- az] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     cases isU1 with
     | false =>
      rcases s with ⟨a,b,ax,rfl,ag⟩
      have aw:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (Finset.mem_union_left _ (by simp))
       have hb:=i b (Finset.mem_union_left _ (by simp))
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl ax | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
      have ad:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at ag
       rcases aw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact ag.1
       . rcases ag.1 with h | h
         . left;rw [h,Nat.and_comm]
         . right;rw [h,Nat.or_comm]
      cases isU2 with
      | false =>
       rcases o with ⟨u,v,aa,rfl,m⟩
       have z:z1=u\/z1=v:=by
        have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
        simpa using this
       have a1:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases z with rfl | rfl
        . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left aa.symm
          exact ⟨v,i v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
        . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left aa
          exact ⟨u,i u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,ab⟩:=a1;simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m;have al:target=z1&&&w\/target=z1|||w:=by
        rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m.1
        . rcases m.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [v5,c5,d6,or_eq_true,Nat.beq_eq,h8,h9]
       rcases ad with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases al with h | h
       . right;right;left;rw [h,(f x.tt y.tt).1]
       . left;rw [h,(f x.tt y.tt).2.1]
       . right;right;left;rw [h,Nat.and_comm x.tt y.tt,(f y.tt x.tt).1,Nat.and_comm]
       . right;left;rw [h,Nat.and_comm x.tt y.tt,(f y.tt x.tt).2.1]
       . left;rw [h,(f x.tt y.tt).2.2.1]
       . right;right;right;left;rw [h,(f x.tt y.tt).2.2.2]
       . right;left;rw [h,Nat.or_comm x.tt y.tt,(f y.tt x.tt).2.2.1]
       . right;right;right;left;rw [h,Nat.or_comm x.tt y.tt,(f y.tt x.tt).2.2.2,Nat.or_comm]
      | true =>
       cases nb with
       | false=>simp at a2
       | true =>
        rcases o with ⟨u,rfl,m⟩
        have b0:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1);have ac:z1=M^^^target:=by
         have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp m).1;rw [<- b0] at h1
         have:=congrArg (M^^^·) h1;simpa [<- Nat.xor_assoc] using this.symm
        simp only [v5,c5,d6,or_eq_true,Nat.beq_eq,h8,h9,p9]
        rcases ad with he | he
        . right;right;right;right;left;exact he.symm.trans ac
        . right;right;right;right;right;left;exact he.symm.trans ac
     | true =>
      cases nb with
      | false=>simp at a2
      | true =>
       cases isU2 with
       | true=>simp at a2
       | false =>
        rcases s with ⟨a,rfl,ag⟩
        rcases o with ⟨u,v,aa,rfl,m⟩
        have bc:a=x.tt\/a=y.tt:=i a (Finset.mem_union_left _ (by simp))
        have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp ag).1;have z:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
         simpa using this
        have a1:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases z with rfl | rfl
         . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left aa.symm
           exact ⟨v,i v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left aa
           exact ⟨u,i u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,ab⟩:=a1;simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m;have al:target=z1&&&w\/target=z1|||w:=by
         rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact m.1
         . rcases m.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [v5,c5,d6,or_eq_true,Nat.beq_eq,h8,h9,p9]
        rcases bc with rfl | rfl <;> rcases hw with rfl | rfl
        . exfalso
          have hza:=j x.tt (ap x (by simp))
          rcases al with h | h
          . exact bf (h.trans (e ▸ hza.1))
          . exact be (h.trans (e ▸ hza.2))
        . rcases al with h | h
          . right;right;right;right;right;right;left;exact (e ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (e ▸ h).symm
        . rcases al with h | h
          . right;right;right;right;right;right;right;right;left;rw [Nat.and_comm];exact (e ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw [Nat.or_comm];exact (e ▸ h).symm
        . exfalso
          have hza:=j y.tt (ap y (by simp))
          rcases al with h | h
          . exact bf (h.trans (e ▸ hza.1))
          . exact be (h.trans (e ▸ hza.2))
    | [x,y,w],_,_ =>
     have aq:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp bg;have h2:=List.nodup_cons.mp h1.2;exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have ay:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have af:(A1 ∪ rest1).card=3:=by
      rw [<- ay,Finset.card_insert_of_notMem (by simp [aq.1,aq.2.1]),
        Finset.card_insert_of_notMem (by simp [aq.2.2]),Finset.card_singleton]
     cases isU1 with
     | true =>
      exfalso;rcases s with ⟨a,rfl,_⟩;have ae:rest1.card<=1:=by
       cases isU2
       . rcases o with ⟨u,v,aa,rfl,_⟩
         have bi:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair aa]
         rw [Finset.card_insert_of_notMem ai] at bi;omega
       . rcases o with ⟨u,rfl,_⟩
         have bj:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
         rw [Finset.card_insert_of_notMem ai] at bj;omega
      have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
     | false =>
      rcases s with ⟨a,b,ax,rfl,ag⟩
      cases isU2 with
      | true =>
       exfalso;rcases o with ⟨u,rfl,_⟩;have bj:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
       rw [Finset.card_insert_of_notMem ai] at bj;have hr0:rest1.card=0:=by omega
       have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1;have h2:=Finset.card_insert_le a {b};simp at h2;omega
      | false =>
       rcases o with ⟨u,v,aa,rfl,m⟩
       have ae:rest1.card=1:=by
        have bi:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair aa]
        rw [Finset.card_insert_of_notMem ai] at bi;omega
       obtain ⟨c,ba⟩:=Finset.card_eq_one.mp ae;subst ba;have l:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
         first | exact absurd rfl aa | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have ar:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
        rw [ay];ext q;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto
       have bd:a≠c:=by
        intro he;subst he
        have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw [this] at af;have:=Finset.card_insert_le a {b};simp at this;omega
       have bb:b≠c:=by
        intro he;subst he
        have:({a,b}:Finset ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw [this] at af;have:=Finset.card_insert_le a {b};simp at this;omega
       have av:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=ar ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=ar ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=ar ▸ by simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc'
        rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl ax
         | exact absurd rfl bd
         | exact absurd rfl bb
         | exact Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
         | exact Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
         | exact Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
       simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at ag m;have al:target=z1&&&c\/target=z1|||c:=by
        rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m.1
        . rcases m.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [v5,c5,d6,or_eq_true,Nat.beq_eq,h8,h9];have bh:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply Nat.eq_of_testBit_eq;intro k;simp only [Nat.testBit_land,Nat.testBit_lor];
          cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
       rcases av with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases ag.1 with rfl | rfl <;> rcases al with h | h
       all_goals
        try (rw [Nat.and_comm y.tt x.tt] at h)
        try (rw [Nat.or_comm y.tt x.tt] at h)
        try (rw [Nat.and_comm w.tt x.tt] at h)
        try (rw [Nat.or_comm w.tt x.tt] at h)
        try (rw [Nat.and_comm w.tt y.tt] at h)
        try (rw [Nat.or_comm w.tt y.tt] at h)
        try (rw [(bh x.tt y.tt w.tt).2.2.1] at h)
        try (rw [(bh x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw [(bh x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw [(bh x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp [<- h]
    | _::_::_::_::_,hc,_=>simp only [length_cons] at hc;omega
def g7 (ws:List I) (l:ℕ):ℕ:=(ws.map fun w=>b3 w.c l).sum
lemma Op {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List I} (f:(ws.map I.tt).Nodup) (h:∀ w ∈ ws,d7 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  g7 ws l<=((ws.map I.tt).toFinset.filter (fun t=>f2 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [g7]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp f;have hwf_w:=h w (by simp)
  have e:∀ x ∈ rest,d7 M pairs lanes x:=fun x hx=>h x (List.mem_cons_of_mem _ hx);have iht:=ih hnd'.2 e;have ⟨hc1,j⟩:=(l7 hwf_w).2 l hl;simp only [g7,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert];have i:w.tt ∉ (rest.map I.tt).toFinset.filter (fun t=>f2 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:f2 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem i];unfold g7 at iht;omega
  . have k:b3 w.c l=0:=by
     by_contra hne;exact hf (j (by omega))
    simp only [hf,k,Nat.zero_add];exact iht
def p0 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List I):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b3 pz l<=62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu<=1 /\
   l5 (e4 M_l) (f4 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,i8 M_l av (w.tt&&&M_l)) /\
   b3 pz l+lb_l+g7 ws l=32+u+k
lemma Pa {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k e nu2 pz:ℕ} {ws:List I}
  (h:p0 avM_fn lanes k nu2 pz ws) (hle:e<=nu2) :
  p0 avM_fn lanes k e pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,f⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,f⟩
lemma A5 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (q:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j2 (e4 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List I}
  (a1:(ws.map I.tt).Nodup) (v:∀ w ∈ ws,d7 M pairs lanes w)
  (i:p0 avM_fn lanes k nu pz ws)
  (y:i2 (e4 M) (f4 M) target nu zs (ws.map I.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f0 lanes.length=f0 lanes.length:=by
 rw [r3 lanes.length pz i.1];intro l hl;have r:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨e,n,j,hlb1,z⟩:=q _ r;obtain ⟨_,u,un,av,x,o,f,heq⟩:=i.2 l hl;have h:∀ t ∈ (ws.map I.tt).toFinset,i8 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);exact f w hw
 obtain ⟨m,hm_le,s⟩:=X3 e n j zs nu (ws.map I.tt).toFinset av y h;have hb_all:=Z7 o s;have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact z (J3 hb_all (by omega) x)
 have hfc:=Op a1 v hl;omega
lemma Ol {j m i:ℕ} {d:Bool} {e sz ls pz:ℕ} {ws l:List I} {a b:I} :
  ∀ (l1 k:List I) (accCut:ℕ) (f:List I) (c:h7),
   (c ∈ i9 j m i d e sz ls pz ws a b (e2 d a) (e2 d b)
      (lor accCut (c6 d l1)) (g8 l (l1.reverse++k) f) f false \/
    c ∈ i9 j m i d e sz ls pz ws a b (e2 d a) (e2 d b)
      (lor accCut (c6 d l1)) (g8 l (l1.reverse++k) f) f true) ->
   c ∈ j1 j m i d e sz ls pz ws a (e2 d a) l (l1++(b::f)) k accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro k accCut f c hc;simp only [List.nil_append,j1,mem_append,List.reverse_nil,x0,h9,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro k accCut f c hc;simp only [List.cons_append,j1,mem_append];right;apply ih (y::k) (lor accCut (e2 d y)) f c;simpa [List.reverse_cons,List.append_assoc,m4,h9,Nat.or_assoc] using hc
lemma Om {i k h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List I} {a b:I} :
  ∀ (l0 j:List I) (accCut:ℕ) (l1 e:List I) (c:h7),
   (c ∈ i9 i k h d f sz ls pz ws a b (e2 d a) (e2 d b)
      (lor (lor accCut (c6 d l0)) (c6 d l1)) (g8 (l0.reverse++j) l1.reverse e) e false \/
    c ∈ i9 i k h d f sz ls pz ws a b (e2 d a) (e2 d b)
      (lor (lor accCut (c6 d l0)) (c6 d l1)) (g8 (l0.reverse++j) l1.reverse e) e true) ->
   c ∈ i1 i k h d f sz ls pz ws (l0++(a::(l1++(b::e)))) j accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro j accCut l1 e c hc;simp only [List.nil_append,i1,mem_append,List.reverse_nil,x0,h9,Nat.or_zero] at hc ⊢;left;exact Ol l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro j accCut l1 e c hc;simp only [List.cons_append,i1,mem_append];right;apply ih (y::j) (lor accCut (e2 d y)) l1 e c;simpa [List.reverse_cons,List.append_assoc,m4,h9,Nat.or_assoc] using hc
lemma Pt {j k h:ℕ} {e sz ls pz:ℕ} {ws:List I} {a:I} :
  ∀ (l0 i:List I) (accCut:ℕ) (f:List I) (c:h7),
   c ∈ A8 j k h e sz ls pz ws a (lor accCut (c6 false l0)) ((l0.reverse++i).reverse++f) f ->
   c ∈ s6 j k h e sz ls pz ws (l0++(a::f)) i accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro i accCut f c hc;simp only [List.nil_append,s6,mem_append,List.reverse_nil,x0,h9,Nat.or_zero] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro i accCut f c hc;simp only [List.cons_append,s6,mem_append];right;apply ih (y::i) (lor accCut y.s0) f c;simpa [List.reverse_cons,List.append_assoc,m4,e2,h9,Nat.or_assoc] using hc
lemma Ad {l1 l2:List I} (hp:l1.Perm l2) (l:ℕ):g7 l1 l=g7 l2 l :=
 (hp.map _).sum_eq
lemma Nw {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List I} {a b nw:I} (j:Bool)
  (i:d7 M pairs lanes a) (m:d7 M pairs lanes b)
  (p:nw.tt=if j then a.tt|||b.tt else a.tt&&&b.tt)
  (ab:nw.c=(if j then a.a&&&b.a else a.a|||b.a)|||(if j then a.b|||b.b else a.b&&&b.b))
  (ak:nw.tt ∈ e4 M a.tt b.tt)
  (s:ws.Perm (a::b::r))
  (ad:p0 avM_fn lanes (k+1) nu pz ws)
  (ah:∀ l < lanes.length,32<=b3 pz l)
  (z y:Bool) :
  let pz0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z,y with
   | false,false=>pz0
   | true,false=>pz0 - a.c
   | false,true=>pz0 - b.c
   | true,true=>(pz0 - a.c) - b.c
  let cws:=match z,y with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  p0 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b3 pz0 l<=62 /\
   b3 pz0 l+b3 nw.c l=b3 pz l+b3 (a.c&&&b.c) l):=by
 have hac_bl:=l7 i;have hbc_bl:=l7 m;have af:a.c&&&b.c < 64^lanes.length:=r0 hac_bl.1;have aj:nw.c < 64^lanes.length:=by
  rw [ab];cases j <;> simp only [↓reduceIte,false_eq_true]
  . exact q0 (q0 i.ha.1 m.ha.1) (r0 i.hb.1)
  . exact q0 (r0 i.ha.1) (q0 i.hb.1 m.hb.1)
 have t:∀ l < lanes.length,b3 nw.c l<=1:=by
  intro l hl;rw [ab];have h1:=(i.ha.2 l hl).1;have h2:=(i.hb.2 l hl).1;have h3:=(m.ha.2 l hl).1;have h4:=(m.hb.2 l hl).1
  cases j <;> simp only [↓reduceIte,false_eq_true,r5,n2]
  . exact Px h1 h2 h3 h4
  . exact Qe h1 h2 h3 h4
 have ac:∀ l < lanes.length,b3 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [r5];have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1;exact (K0 h1 h2).1
 have hadd:=N9 lanes.length pz (a.c&&&b.c) ad.1 af (fun l hl=>by
  have:=(ad.2 l hl).1;have:=ac l hl;omega)
 have hsub0:=k5 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 aj (fun l hl=>by
  rw [hadd.2 l hl];have:=ah l hl;have:=t l hl;omega)
 have hcl:=Oi i m j;have e:∀ l < lanes.length,b3 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=b3 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b3 ((pz+(a.c&&&b.c)) - nw.c) l+b3 nw.c l=b3 pz l+b3 (a.c&&&b.c) l:=by
  intro l hl;rw [hsub0.2 l hl,hadd.2 l hl];have h62:=(ad.2 l hl).1;have h32:=ah l hl;have hcz:=t l hl;have hle_cz:b3 (a.c&&&b.c) l<=b3 nw.c l:=by rw [ab];exact hcl l hl
  omega
 have h:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu<=1 /\
    l5 (e4 M_l) (f4 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),i8 M_l av' (w.tt&&&M_l)) /\
    b3 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g7 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,v,aa,f,ag⟩:=ad.2 l hl;have o:a ∈ ws:=s.mem_iff.mpr (by simp)
  have n:b ∈ ws:=s.mem_iff.mpr (by simp)
  have a2:∀ x ∈ r,x ∈ ws:=fun x hx=>s.mem_iff.mpr (by simp [hx])
  have hsum_ws:g7 ws l=b3 a.c l+b3 b.c l+g7 r l:=by
   rw [Ad s l];simp only [g7,List.map_cons,List.sum_cons];omega
  have hsum_nwr:g7 (nw::r) l=b3 nw.c l+g7 r l:=by
   simp only [g7,List.map_cons,List.sum_cons]
  have ⟨_,_,ae⟩:=e l hl;have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases q:b3 a.c l=0/\b3 b.c l=0
  . rcases Y5 av (f a o) (f b n) ak with a1 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,v,Y1 aa,?_,?_⟩
      . intro w hw;simp only [mem_cons] at hw
        rcases hw with rfl | am | al | ao
        . exact a1
        . rw [am];exact f a o
        . rw [al];exact f b n
        . exact f w (a2 w ao)
      . have aq:b3 (a.c&&&b.c) l=0:=by rw [r5,q.1,q.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,v,Y3 aa ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [mem_cons] at hw
        rcases hw with rfl | am | al | ao
        . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        . rw [am];rcases f a o with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rw [al];rcases f b n with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rcases f w (a2 w ao) with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . have aq:b3 (a.c&&&b.c) l=0:=by rw [r5,q.1,q.2];rfl
        omega
  . have ap:b3 a.c l=1\/b3 b.c l=1:=by omega
    have a1:i8 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases ap with hca | hcb
     . rcases (r4 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [p];cases j <;> simp only [↓reduceIte,false_eq_true]
         . rw [p7,h0];left;simp
         . rw [q3,h0,Nat.zero_or];exact f b n
       . rw [p];cases j <;> simp only [↓reduceIte,false_eq_true]
         . rw [p7,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact f b n
         . rw [q3,h1,Nat.or_comm,w5 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (r4 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [p];cases j <;> simp only [↓reduceIte,false_eq_true]
         . rw [p7,h0];left;simp
         . rw [q3,h0,Nat.or_zero];exact f a o
       . rw [p];cases j <;> simp only [↓reduceIte,false_eq_true]
         . rw [p7,h1,Nat.and_assoc,Nat.and_self];exact f a o
         . rw [q3,h1,w5 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,v,aa,?_,?_⟩
    . intro w hw;simp only [mem_cons] at hw
      rcases hw with rfl | am | al | ao
      . exact a1
      . rw [am];exact f a o
      . rw [al];exact f b n
      . exact f w (a2 w ao)
    . have hrel:=(Pw hca1 hcb1).2 ap
      rw [r5] at ae;omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases z <;> cases y
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=k5 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hcb:=(hbc_bl.2 l hl).1;rw [hsb.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),?_⟩
   have an:g7 (nw::b::r) l=b3 b.c l+g7 (nw::r) l:=by
    simp only [g7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [an];omega
 . have hsa:=k5 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hca:=(hac_bl.2 l hl).1;rw [hsa.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),?_⟩
   have an:g7 (nw::a::r) l=b3 a.c l+g7 (nw::r) l:=by
    simp only [g7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [an];omega
 . have hsa:=k5 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=k5 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1;rw [hsab.2 l hl,hsa.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have an:g7 (nw::a::b::r) l=b3 a.c l+b3 b.c l+g7 (nw::r) l:=by
    simp only [g7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [an];omega
lemma Ob {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (t:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List I} {a nw:I}
  (aa:d7 M pairs lanes a)
  (y:nw.tt=M^^^a.tt) (ab:nw.c=a.c)
  (v:nw.tt ∈ f4 M a.tt)
  (s:ws.Perm (a::r))
  (j:p0 avM_fn lanes (k+1) 1 pz ws)
  (h:∀ l < lanes.length,32<=b3 pz l)
  (m:Bool) :
  let pz0:=pz - a.c
  let pz':=if m then pz0 - a.c else pz0
  let cws:=if m then nw::a::r else nw::r
  p0 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b3 pz0 l<=62/\b3 pz0 l=b3 pz l - b3 a.c l):=by
 have hac_bl:=l7 aa;have hsub0:=k5 lanes.length pz a.c j.1 hac_bl.1 (fun l hl=>by
  have:=h l hl;have:=(hac_bl.2 l hl).1;omega)
 have f:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0<=1 /\
    l5 (e4 M_l) (f4 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),i8 M_l av' (w.tt&&&M_l)) /\
    b3 (pz - a.c) l+lb_l+g7 (nw::r) l=32+u'+k:=by
  intro l hl;have a2:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,ac,q,e,ad⟩:=j.2 l hl;have i:a ∈ ws:=s.mem_iff.mpr (by simp)
  have o:∀ x ∈ r,x ∈ ws:=fun x hx=>s.mem_iff.mpr (by simp [hx])
  have hsum_ws:g7 ws l=b3 a.c l+g7 r l:=by
   rw [Ad s l];simp only [g7,List.map_cons,List.sum_cons]
  have hsum_nwr:g7 (nw::r) l=b3 a.c l+g7 r l:=by
   simp only [g7,List.map_cons,List.sum_cons,ab]
  have hca1:=(hac_bl.2 l hl).1;have h32:=h l hl;rw [hsub0.2 l hl]
  by_cases hca0:b3 a.c l=0
  . rcases Y6 (t _ a2) av (e a i) v with n | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Y1 q,?_,by omega⟩
      intro w hw;simp only [mem_cons] at hw
      rcases hw with rfl | z | a1
      . exact n
      . rw [z];exact e a i
      . exact e w (o w a1)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Y4 q ha' hz',?_,by omega⟩
      intro w hw;simp only [mem_cons] at hw
      rcases hw with rfl | z | a1
      . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      . rw [z];rcases e a i with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . rcases e w (o w a1) with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
  . have hca1':b3 a.c l=1:=by omega
    have n:i8 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [y,D8 (t _ a2)]
     rcases (r4 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,q,?_,by omega⟩
    intro w hw;simp only [mem_cons] at hw
    rcases hw with rfl | z | a1
    . exact n
    . rw [z];exact e a i
    . exact e w (o w a1)
 refine ⟨?_,hsub0.1,fun l hl=>⟨by rw [hsub0.2 l hl];have:=(j.2 l hl).1;omega,hsub0.2 l hl⟩⟩
 cases m <;> simp only [↓reduceIte,false_eq_true]
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=f l hl;exact ⟨by rw [hsub0.2 l hl];have:=(j.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsa:=k5 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=h l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=f l hl;have h62:=(j.2 l hl).1;have h32:=h l hl;have hca:=(hac_bl.2 l hl).1;rw [hsa.2 l hl,hsub0.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g7 (nw::a::r) l=b3 a.c l+g7 (nw::r) l:=by
    simp only [g7,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq';omega
theorem O2 {M:ℕ} {pairs lanes:List (ℕ×ℕ)}
  (i f sz ls pz:ℕ) (e:Bool) (m:ℕ->ℕ->List I->Bool) (ws:List I)
  (a2:∀ w ∈ ws,d7 M pairs lanes w)
  (aa:sz<=f) (ad:e=ble (succ sz) f) :
  ∀ p l,
   ws=l.reverse++p ->
   (s6 M (2^pairs.length - 1) i f sz ls pz ws p l (a7 l)).any (fun s=>m s.ls s.pz s.ws)=true ->
    z3 M (2^pairs.length - 1) i (a7 ws) ls pz e m ws p l=true:=by
 have t:ble sz f=true:=Nat.ble_eq.mpr aa;intro p;induction p with
 | nil=>intro _ _ h;cases h
 | cons a post ih =>
  intro l y h;simp only [s6,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (z3 M (2^pairs.length - 1) i (a7 ws) ls pz e m ws post (a::l)) true _=true;rw [d6,or_eq_true]
  rcases h with h1 | h2
  . left
    unfold A8 at h1
    cases hp':x6 ls a.tt (xor M a.tt)
    . simp only [hp',Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only [hp',hg',Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h1
    cases hf':q4 M (xor M a.tt) ws
    . simp only [hp',hg',hf',Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h1
    simp only [hp',hg',hf',Bool.not_true,false_eq_true,↓reduceIte,any_append,k0,List.any_cons,any_nil,Bool.or_false,t,Bool.true_and,<- ad,l4,or_eq_true] at h1;simp only [R1,c5,d8,n4,j4,d6,l4];have n:beq (lor (c6 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have u:a ∈ ws:=y ▸ by simp
     have hwf_a:=a2 a u;have ab:∀ r,pairs.length<=r->(c6 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [Nat.testBit_lor,k7,l6 hwf_a];have h1:ws.any (fun w=>(e2 false w).testBit r)=false:=by
       simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [l9 (a2 w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have k:∀ (x:ℕ),lor (lor (c6 false l) (c6 false post)) a.a0=x ->
       (x=2^pairs.length - 1\/lor x a.s0=2^pairs.length - 1) ->
       lor (c6 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx v;apply Nat.eq_of_testBit_eq;intro r;rw [h9,Nat.testBit_two_pow_sub_one]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have q:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw [Nat.testBit_lor,Nat.testBit_two_pow_sub_one];simp [hr]
         . rw [<- h9,v,Nat.testBit_two_pow_sub_one];simp [hr]
        rw [<- hx] at q;have o:c6 false ws|||a.s1=((c6 false l|||c6 false post)|||a.a0)|||a.s0:=by
         rw [y,w6,P4,m4,<- Qd hwf_a];apply Nat.eq_of_testBit_eq;intro j;simp only [Nat.testBit_lor,e2,d8]
         cases (c6 false l).testBit j <;> cases (c6 false post).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
        rw [o];exact q
      . simp only [hr,decide_false];exact ab r (Nat.le_of_not_lt hr)
     apply Nat.beq_eq.mpr
     rcases h1 with hd | hk
     . have hb:=(and_eq_true_iff.mp hd).1
       exact k _ rfl (Or.inl (Nat.beq_eq.mp hb))
     . have hb:=(and_eq_true_iff.mp (and_eq_true_iff.mp hk).1).2
       exact k _ rfl (Or.inr (Nat.beq_eq.mp hb))
    simp only [n,hp',hg',hf',↓reduceIte];rw [or_eq_true]
    rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=and_eq_true_iff.mp hd;simp only [hb,hn,↓reduceIte]
    . right
      obtain ⟨h1',hn⟩:=and_eq_true_iff.mp hk;obtain ⟨h2',ac⟩:=and_eq_true_iff.mp h1';obtain ⟨ha,z⟩:=and_eq_true_iff.mp h2';simp only [ha,z,ac,hn,↓reduceIte]
  . right
    have a1:a7 (a::l)=lor (a7 l) a.s0:=by
     change a.s0|||a7 l=a7 l|||a.s0;exact Nat.or_comm _ _
    rw [<- a1] at h2;exact ih (a::l) (by simpa [List.reverse_cons,List.append_assoc] using y) h2
lemma I1 {L pz δ c:ℕ}
  (k:pz < 64^L) (h:∀ l < L,32<=b3 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,b3 δ l<=1)
  (i:c < 64^L) (j:∀ l < L,b3 c l<=1)
  (h1:beq (land (sub pz δ) (f0 L)) (f0 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (f0 L)) (f0 L)=true) :
  beq (land (sub pz c) (f0 L)) (f0 L)=true:=by
 have hsub1:=k5 L pz δ k hδ_lt (fun l hl=>by have:=h l hl;have:=hδ_le l hl;omega)
 have f:∀ l < L,32<=b3 (pz - δ) l :=
  (r3 L (pz - δ) hsub1.1).mp (by simpa [h8,Nat.beq_eq] using h1)
 have hsub2:=k5 L (pz - δ) c hsub1.1 i (fun l hl=>by have:=f l hl;have:=j l hl;omega)
 have e:∀ l < L,32<=b3 (pz - δ - c) l :=
  (r3 L (pz - δ - c) hsub2.1).mp (by simpa [h8,Nat.beq_eq] using h2)
 have hsubc:=k5 L pz c k i (fun l hl=>by have:=h l hl;have:=j l hl;omega)
 exact Nat.beq_eq.mpr ((r3 L (pz - c) hsubc.1).mpr fun l hl=>by
  have hA:=hsub1.2 l hl;have hB:=hsub2.2 l hl;have hC:=hsubc.2 l hl;have hG:=e l hl;omega)
lemma Y7 {L x1 y1 x2 y2:ℕ}
  (j:x1 < 64^L/\∀ l < L,b3 x1 l<=1)
  (h:y1 < 64^L/\∀ l < L,b3 y1 l<=1)
  (i:x2 < 64^L/\∀ l < L,b3 x2 l<=1)
  (f:y2 < 64^L/\∀ l < L,b3 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,b3 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have e:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have k:(64:ℕ)^L=2^(6*L):=by rw [Nat.pow_mul]
  rw [k] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(e x1 y1 j.1 h.1).1;have h2:=(e x2 y2 i.1 f.1).1;refine ⟨(e _ _ h1 h2).2,fun l hl=>?_⟩;simp only [h9,h8,n2,r5];have a1:=j.2 l hl;have b1:=h.2 l hl;have a2:=i.2 l hl;have b2:=f.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p <;> interval_cases q <;> interval_cases r <;> interval_cases s <;> decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma J9 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {w:I} (hw:d7 M pairs lanes w) :
  w.nc < 64^lanes.length/\∀ l < lanes.length,b3 w.nc l<=1:=by
 have hc:=l7 hw;have h1:m0 lanes.length < 64^lanes.length:=O9 lanes.length;have e:(64:ℕ)^lanes.length=2^(6*lanes.length):=by rw [Nat.pow_mul]
 rw [hw.hnc];refine ⟨by rw [e];exact Nat.xor_lt_two_pow (e ▸ h1) (e ▸ hc.1),fun l hl=>?_⟩
 rw [E1,D0 lanes.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases b3 w.c l <;> decide
lemma X7 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List I} {a b:I} (e:Bool)
  (i:∀ w ∈ ws,d7 M pairs lanes w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (a7 ws) (land (if e then lor a.lo b.lo else land a.lo b.lo)
   (xor (if e then lor a.lo b.lo else land a.lo b.lo)
        (if e then lor a.hi b.hi else land a.hi b.hi)))=2^pairs.length - 1) :
  a7 ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;have ha':=i a ha;have hb':=i b hb;have hws_r:=congrArg (fun x=>x.testBit r) h;rw [h9,h8,p9,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_xor] at hws_r;rw [<- hws_r]
 cases hb_ws:(a7 ws).testBit r
 . simp only [Bool.false_or]
   have k:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r <;> simp_all
    have f:(a7 ws).testBit r=true:=by
     rw [l4,k7,List.any_eq_true];exact ⟨a,ha,ht⟩
    rw [f] at hb_ws;cases hb_ws
   have j:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r <;> simp_all
    have f:(a7 ws).testBit r=true:=by
     rw [l4,k7,List.any_eq_true];exact ⟨b,hb,ht⟩
    rw [f] at hb_ws;cases hb_ws
   rw [ha'.hs0,ha'.hs1,Nat.testBit_land,Nat.testBit_xor] at k;rw [hb'.hs0,hb'.hs1,Nat.testBit_land,Nat.testBit_xor] at j
   cases e <;> simp only [false_eq_true,↓reduceIte,h8,h9,Nat.testBit_land,Nat.testBit_lor] <;>
   cases hal:a.lo.testBit r <;> cases hah:a.hi.testBit r <;> cases hbl:b.lo.testBit r <;> cases hbh:b.hi.testBit r <;> simp_all
 . simp
theorem Qb {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (e sz ls pz:ℕ)
  (m:ℕ->ℕ->List I->Bool) (ws:List I)
  (al:(ws.map I.tt).Nodup) (aj:∀ w ∈ ws,d7 M pairs lanes w)
  (n:pz < 64^lanes.length) (q:∀ l < lanes.length,32<=b3 pz l)
  (ak:succ sz=e) :
  (i1 M (2^pairs.length - 1) (f0 lanes.length) true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   B6 M (2^pairs.length - 1) (f0 lanes.length) (shiftRight (f0 lanes.length) 5) (a7 ws) ls pz m ws (f3 pz (f0 lanes.length) ws)=true:=by
 let guard:=f0 lanes.length
 let m60:=2^pairs.length - 1
 have af:ble (sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1<=e;omega)
 have ae:ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have ad:ble (succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have ai:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have ah:beq (succ sz) e=true:=Nat.beq_eq.mpr ak;have ag:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have y:∀ (r:Bool) a b i j f,
   ws=i.reverse++a::(j.reverse++b::f) ->
   (i9 M m60 guard true e sz ls pz ws a b a.s1 b.s1 (lor (a9 i) (a9 j)) (g8 i j f) f r).any (fun s=>m s.ls s.pz s.ws)=true ->
   g9 ls a.tt b.tt (if r then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if r then o8 M m60 guard (shiftRight guard 5) pz (beq (a7 ws) m60) m ws
    a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard)
    (lor (a9 i) (a9 j)) (a9 f) i j (f3 pz guard f) (lor a.tt b.tt)
    else o7 m60 guard (shiftRight guard 5) pz (beq (a7 ws) m60) m ws
    a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard)
    (lor (a9 i) (a9 j)) (a9 f) i j (f3 pz guard f) (land a.tt b.tt))=true:=by
  intro r a b i j f v h;have u:a ∈ ws:=v ▸ by simp
  have t:b ∈ ws:=v ▸ by simp
  have hwf_a:=aj a u;have hwf_b:=aj b t;have p:a.c < 64^lanes.length/\∀ l < lanes.length,b3 a.c l<=1 :=
   ⟨(l7 hwf_a).1,fun l hl=>((l7 hwf_a).2 l hl).1⟩
  have o:b.c < 64^lanes.length/\∀ l < lanes.length,b3 b.c l<=1 :=
   ⟨(l7 hwf_b).1,fun l hl=>((l7 hwf_b).2 l hl).1⟩
  have hδ_and:=Y7
   ⟨hwf_a.ha.1,fun l hl=>(hwf_a.ha.2 l hl).1⟩ (J9 hwf_b)
   ⟨hwf_b.ha.1,fun l hl=>(hwf_b.ha.2 l hl).1⟩ (J9 hwf_a)
  have hδ_or:=Y7
   ⟨hwf_a.hb.1,fun l hl=>(hwf_a.hb.2 l hl).1⟩ (J9 hwf_b)
   ⟨hwf_b.hb.1,fun l hl=>(hwf_b.hb.2 l hl).1⟩ (J9 hwf_a)
  cases r <;> (
   unfold i9 at h;simp only [false_eq_true,↓reduceIte,af,ae,ad,ai,ah,ag,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,k4] at h
   first
   | (
    cases k:g9 ls a.tt b.tt (land a.tt b.tt)
    . simp only [k,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
    . simp only [k,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k8 (land a.tt b.tt) ws
    . simp only [k,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [k,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k0,k3,or_eq_true] at h)
   | (
    cases k:g9 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [k,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
    . simp only [k,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k9 M (lor a.tt b.tt) ws
    . simp only [k,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [k,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k0,k3,or_eq_true] at h)
   refine ⟨k,?_⟩;simp only [o7,o8,false_eq_true,↓reduceIte];apply g2 hgd;rw [d6,d6,d6,or_eq_true,or_eq_true,or_eq_true]
   rcases h with ((h1 | h2) | h3) | h4
   . left
     obtain ⟨hb,hn⟩:=and_eq_true_iff.mp h1;simp only [<- k4] at hb;apply g2 hb
     first | unfold E2 | unfold E6
     apply g2 hf
     (first | unfold i3 | unfold i4);simp only [j4,m9];exact hn
   . right;left
     obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h2;obtain ⟨h1'',ac⟩:=and_eq_true_iff.mp h1';obtain ⟨ab,hb⟩:=and_eq_true_iff.mp h1'';obtain ⟨a1,hn⟩:=and_eq_true_iff.mp h2';have an:beq (land (sub pz a.c) guard) guard=true:=by
      first
      | exact I1 n q hδ_and.1 hδ_and.2 p.1 p.2 hgd ab
      | exact I1 n q hδ_or.1 hδ_or.2 p.1 p.2 hgd ab
     apply g2 an;simp only [<- k4] at hb;apply g2 hb
     first | unfold y7 | unfold y9
     apply g2 ab;simp only [<- k4] at ac;apply g2 ac
     first
     | (have hd:=w3 m60 (f5 guard false a b) a i j (f3 pz guard f);simp only [f5,false_eq_true,↓reduceIte,m9] at hd;rw [<- hd] at a1)
     | (have hd:=w3 m60 (f5 guard true a b) a i j (f3 pz guard f);simp only [f5,false_eq_true,↓reduceIte,m9] at hd;rw [<- hd] at a1)
     apply g2 a1;apply g2 hf;(first | unfold i3 | unfold i4);simp only [j4,m9];exact hn
   . right;right;left
     obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h3;obtain ⟨h1'',ac⟩:=and_eq_true_iff.mp h1';obtain ⟨aa,hb⟩:=and_eq_true_iff.mp h1'';obtain ⟨a1,hn⟩:=and_eq_true_iff.mp h2';have am:beq (land (sub pz b.c) guard) guard=true:=by
      first
      | exact I1 n q hδ_and.1 hδ_and.2 o.1 o.2 hgd aa
      | exact I1 n q hδ_or.1 hδ_or.2 o.1 o.2 hgd aa
     apply g2 am;simp only [<- k4] at hb;apply g2 hb
     first | unfold y7 | unfold y9
     apply g2 aa;simp only [<- k4] at ac;apply g2 ac
     first
     | (have hd:=w3 m60 (f5 guard false a b) b i j (f3 pz guard f);simp only [f5,false_eq_true,↓reduceIte,m9] at hd;rw [<- hd] at a1)
     | (have hd:=w3 m60 (f5 guard true a b) b i j (f3 pz guard f);simp only [f5,false_eq_true,↓reduceIte,m9] at hd;rw [<- hd] at a1)
     apply g2 a1;apply g2 hf;(first | unfold i3 | unfold i4);simp only [j4,m9];exact hn
   . right;right;right
     obtain ⟨z,h2'⟩:=and_eq_true_iff.mp h4;obtain ⟨x,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(I3 (f5 guard false a b) a b i j f).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- v] at hc;rw [<- hc] at x;have hws_eq:=X7 false aj u t (Nat.beq_eq.mp x);have a2:beq (a7 ws) m60=true:=Nat.beq_eq.mpr hws_eq;apply g2 a2;unfold P9;apply g2 z;rw [hws_eq] at x;apply g2 x)
     | (have hc:=(I3 (f5 guard true a b) a b i j f).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- v] at hc;rw [<- hc] at x;have hws_eq:=X7 true aj u t (Nat.beq_eq.mp x);have a2:beq (a7 ws) m60=true:=Nat.beq_eq.mpr hws_eq;apply g2 a2;unfold Q1;apply g2 z;rw [hws_eq] at x;apply g2 x)
     apply g2 hf;(first | unfold i3 | unfold i4);simp only [j4,m9];exact hn)
 change _->B6 M m60 guard (shiftRight guard 5) (a7 ws) ls pz m ws (f3 pz guard ws)=true;rw [Z2];rw [Z0 pz guard ls _ _
  (fun a b pm1 suf1 _ _ i j f tt=>o7 m60 guard (shiftRight guard 5) pz (beq (a7 ws) m60) m ws a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard) pm1 suf1 i j (f3 pz guard (i5 f)) tt)
  (fun a b pm1 suf1 _ _ i j f tt=>o8 M m60 guard (shiftRight guard 5) pz (beq (a7 ws) m60) m ws a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard) pm1 suf1 i j (f3 pz guard (i5 f)) tt)
  (fun a b pm1 i j f tt=>by simp only [j9])
  (fun a b pm1 i j f tt=>by simp only [j9])
  ws]
 exact O1 M m60 guard e sz ls pz m ws al _ _
  (fun a b i j f v h=>by have ⟨hp,hd⟩:=y false a b i j f v h;exact ⟨hp,by simpa only [j9,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b i j f v h=>by have ⟨hp,hd⟩:=y true a b i j f v h;exact ⟨hp,by simpa only [j9,↓reduceIte] using hd⟩)
theorem Qa (m q f e ls pz:ℕ) (n:ℕ->ℕ->List I->Bool) (ws:List I)
  (ab:(ws.map I.tt).Nodup) :
  (i1 m q f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   F1 m q f (shiftRight f 5) ls pz n ws (e3 ws)=true:=by
 have v:ble (sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1<=e;omega)
 have u:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have t:ble (succ e) e=false:=by cases h:ble (succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have y:beq e e=true:=Nat.beq_eq.mpr rfl;have x:beq (succ e) e=false:=by cases h:beq (succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (i9 m q f true e e ls pz ws a b a.s1 b.s1 (lor (a9 k) (a9 l)) (g8 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   g9 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   w8 m q f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold i9 at h;simp only [false_eq_true,↓reduceIte,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,k4] at h
   first
   | (
    cases j:g9 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k8 (land a.tt b.tt) ws
    . simp only [j,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [j,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,k0,k3,or_eq_true,Bool.or_false] at h)
   | (
    cases j:g9 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k9 m (lor a.tt b.tt) ws
    . simp only [j,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [j,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,k0,k3,or_eq_true,Bool.or_false] at h)
   refine ⟨j,?_⟩;simp only [w8,false_eq_true,↓reduceIte];rw [c5];apply g2 hgd;rw [c5,c5,c5,c5,c5,d6,d6,or_eq_true,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h1;obtain ⟨hb,z⟩:=and_eq_true_iff.mp h1';obtain ⟨a1,hn⟩:=and_eq_true_iff.mp h2';rw [c5];simp only [<- k4] at hb;apply g2 hb;rw [c5];simp only [<- k4] at z;rw [<- d6] at z;apply g2 z
     first
     | (have hd:=I6 q (f5 f false a b) k l (e3 i);simp only [f5,false_eq_true,↓reduceIte,j9] at hd;rw [<- hd] at a1)
     | (have hd:=I6 q (f5 f true a b) k l (e3 i);simp only [f5,false_eq_true,↓reduceIte,j9] at hd;rw [<- hd] at a1)
     apply g2 a1;apply g2 hf;(first | unfold i3 | unfold i4);simp only [c5,j4,j9];exact hn
   . right;left
     obtain ⟨aa,h2'⟩:=and_eq_true_iff.mp h2;obtain ⟨r,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(w4 (f5 f false a b) a k l i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- hc] at r)
     | (have hc:=(w4 (f5 f true a b) a k l i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- hc] at r)
     apply g2 r;rw [c5];apply g2 aa;apply g2 hf;rw [c5]
     (first | unfold i3 | unfold i4);simp only [c5,j4,j9];exact hn
   . right;right
     obtain ⟨a2,h2'⟩:=and_eq_true_iff.mp h3;obtain ⟨r,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(w4 (f5 f false a b) b k l i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- hc] at r)
     | (have hc:=(w4 (f5 f true a b) b k l i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- hc] at r)
     apply g2 r;rw [c5];apply g2 a2;apply g2 hf;rw [c5]
     (first | unfold i3 | unfold i4);simp only [c5,j4,j9];exact hn)
 unfold F1;exact O1 m q f e e ls pz n ws ab _ _
  (fun a b k l i hws h=>by
   have ⟨hp,hd⟩:=p false a b k l i hws h;exact ⟨hp,by simpa only [w8,c5,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b k l i hws h=>by
   have ⟨hp,hd⟩:=p true a b k l i hws h;exact ⟨hp,by simpa only [w8,c5,↓reduceIte] using hd⟩)
theorem Qc (k q f e sz ls pz:ℕ) (l:ℕ->ℕ->List I->Bool) (ws:List I)
  (a2:(ws.map I.tt).Nodup) (hsz:succ sz < e) :
  (i1 k q f true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   F2 k q f (shiftRight f 5) ls pz (beq (succ (succ sz)) e) l ws (e3 ws)=true:=by
 have v:ble (sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1<=e;omega)
 have u:ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have t:ble (succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:beq (succ sz) e=false:=by cases h:beq (succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (m:Bool) a b n o j,
   ws=n.reverse++a::(o.reverse++b::j) ->
   (i9 k q f true e sz ls pz ws a b a.s1 b.s1 (lor (a9 n) (a9 o)) (g8 n o j) j m).any (fun s=>l s.ls s.pz s.ws)=true ->
   g9 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   w9 k q f e sz pz l ws m a b n o j=true:=by
  intro m a b n o j _ h
  cases m <;> (
   unfold i9 at h;simp only [false_eq_true,↓reduceIte,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,k4] at h
   first
   | (
    cases i:g9 ls a.tt b.tt (land a.tt b.tt)
    . simp only [i,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [i,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k8 (land a.tt b.tt) ws
    . simp only [i,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [i,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k0,k3,or_eq_true] at h)
   | (
    cases i:g9 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [i,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [i,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k9 k (lor a.tt b.tt) ws
    . simp only [i,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [i,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k0,k3,or_eq_true] at h)
   refine ⟨i,?_⟩;simp only [w9,false_eq_true,↓reduceIte];rw [c5];apply g2 hgd;rw [c5,c5,c5,c5,d6,d6,d6,or_eq_true,or_eq_true,or_eq_true]
   rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=and_eq_true_iff.mp h1
     simp only [<- k4] at hb;apply g2 hb;apply g2 hf;rw [c5,c5]
     (first | unfold i3 | unfold i4);simp only [c5,j4,j9];exact hn
   . right;left;obtain ⟨h1',hn⟩:=and_eq_true_iff.mp h2;obtain ⟨a1,hb⟩:=and_eq_true_iff.mp h1'
     simp only [<- k4] at hb;apply g2 hb;rw [c5];apply g2 a1;apply g2 hf;rw [c5,c5]
     (first | unfold i3 | unfold i4);simp only [c5,j4,j9];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=and_eq_true_iff.mp h3;obtain ⟨z,hb⟩:=and_eq_true_iff.mp h1'
     simp only [<- k4] at hb;apply g2 hb;rw [c5];apply g2 z;apply g2 hf;rw [c5,c5]
     (first | unfold i3 | unfold i4);simp only [c5,j4,j9];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=and_eq_true_iff.mp h4
     rw [c5];apply g2 r;apply g2 hf;rw [c5,c5]
     (first | unfold i3 | unfold i4);simp only [c5,j4,j9]
     cases hc:beq (succ (succ sz)) e
     . simp only [hc,false_eq_true,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨aa,hn⟩:=and_eq_true_iff.mp h2';exact g2 aa hn)
 unfold F2;exact O1 k q f e sz ls pz l ws a2 _ _
  (fun a b n o j hws h=>by
   have ⟨hp,hd⟩:=p false a b n o j hws h;exact ⟨hp,by simpa only [w9,c5,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b n o j hws h=>by
   have ⟨hp,hd⟩:=p true a b n o j hws h;exact ⟨hp,by simpa only [w9,c5,↓reduceIte] using hd⟩)
theorem Pv {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (i k:ℕ) (nb:Bool) (e:h7)
  (p:(e.ws.map I.tt).Nodup) (o:∀ w ∈ e.ws,d7 M pairs lanes w)
  (j:e.pz < 64^lanes.length) (n:∀ l < lanes.length,32<=b3 e.pz l)
  (s:e.ws.length<=k+4) :
  (r8 target e.ws||(r9 M (2^pairs.length - 1) (f0 lanes.length) (k+2) (nb,e)).any
   (fun q=>j3 M target i (2^pairs.length - 1) (f0 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   j3 M target i (2^pairs.length - 1) (f0 lanes.length) (k+3) nb e.ls e.pz e.ws=true:=by
 have m:ble (g6 e.ws) (succ (succ (k+2)))=true:=by
  rw [t4];exact Nat.ble_eq.mpr s
 cases nb
 . unfold j3 r9
   simp only [false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,I8];unfold J8;simp only [c5,d6,d8,n4,K1,l4,m,↓reduceIte,or_eq_true];intro h
   rcases h with hg | f
   . exact Or.inl hg
   . right
     cases hc:beq (c6 false e.ws) (2^pairs.length - 1)
     . simp [hc] at f
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,false_eq_true] at f ⊢
       cases hsz:beq (g6 e.ws) (succ (succ (k+2)))
       . simp only [hsz,↓reduceIte,false_eq_true]
         have x:g6 e.ws<=succ (k+2):=by
          rw [t4] at hsz ⊢;have hne:e.ws.length≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at hsz;cases hsz
          omega
         rw [Z9 M (2^pairs.length - 1) (f0 lanes.length) (succ (k+2)) (g6 e.ws) e.ls e.pz _ e.ws x];exact f
       . simp only [hsz,↓reduceIte]
         rw [Nat.beq_eq.mp hsz] at f;rw [I9 M (2^pairs.length - 1) (f0 lanes.length) (succ (k+2)) e.ls e.pz _ e.ws];exact f
 . unfold j3 r9
   simp only [↓reduceIte,Bool.not_true,Bool.false_or,I8];unfold K2;simp only [c5,d6,d8,n4,K1,Ar,An,l4,m,↓reduceIte,or_eq_true];intro h
   rcases h with hg | f
   . exact Or.inl hg
   . right
     cases hszT:beq (g6 e.ws) (succ (succ (k+2)))
     . simp only [hszT,↓reduceIte,false_eq_true,any_append,List.any_map,Function.comp_def,or_eq_true] at f ⊢
       have r:g6 e.ws≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at hszT;cases hszT
       rw [t4] at r
       cases hsz0:beq (g6 e.ws) (succ (k+2))
       . simp only [hsz0,↓reduceIte,false_eq_true]
         have hne0:e.ws.length≠k+3:=fun he=>by rw [t4,Nat.beq_eq.mpr he] at hsz0;cases hsz0
         cases hsz1:beq (succ (g6 e.ws)) (succ (k+2))
         . simp only [hsz1,↓reduceIte,false_eq_true,or_eq_true]
           have hne1:succ e.ws.length≠k+3:=fun he=>by rw [t4,Nat.beq_eq.mpr he] at hsz1;cases hsz1
           have v:succ (g6 e.ws) < succ (k+2):=by rw [t4];omega
           rcases f with hb | hu
           . left;exact Qc M (2^pairs.length - 1) (f0 lanes.length) (succ (k+2)) (g6 e.ws) e.ls e.pz _ e.ws p v hb
           . right;rw [<- l4];exact O2 (f0 lanes.length) (succ (k+2)) (g6 e.ws) e.ls e.pz true _ e.ws o (by rw [t4];omega) (Nat.ble_eq.mpr (by rw [t4];omega)).symm e.ws [] rfl hu
         . simp only [hsz1,↓reduceIte,or_eq_true]
           have t:succ (g6 e.ws)=succ (k+2):=Nat.beq_eq.mp hsz1
           rcases f with hb | hu
           . left;rw [<- l4];exact Qb (succ (k+2)) (g6 e.ws) e.ls e.pz _ e.ws p o j n t hb
           . right;rw [<- l4];exact O2 (f0 lanes.length) (succ (k+2)) (g6 e.ws) e.ls e.pz true _ e.ws o (by rw [t4];omega) (Nat.ble_eq.mpr (by rw [t4];omega)).symm e.ws [] rfl hu
       . simp only [hsz0,↓reduceIte,or_eq_true]
         have u:g6 e.ws=succ (k+2):=Nat.beq_eq.mp hsz0
         rcases f with hb | hu
         . left;rw [u] at hb;exact Qa M (2^pairs.length - 1) (f0 lanes.length) (succ (k+2)) e.ls e.pz _ e.ws p hb
         . right
           have y:false=ble (succ (g6 e.ws)) (succ (k+2)):=by
            cases hb2:ble (succ (g6 e.ws)) (succ (k+2))
            . rfl
            . have:=Nat.ble_eq.mp hb2;omega
           rw [<- l4];exact O2 (f0 lanes.length) (succ (k+2)) (g6 e.ws) e.ls e.pz false _ e.ws o (by omega) y e.ws [] rfl hu
     . simp only [hszT,↓reduceIte] at f ⊢
       cases hc:beq (c6 false e.ws) (2^pairs.length - 1)
       . simp [hc] at f
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,false_eq_true] at f ⊢
         rw [Nat.beq_eq.mp hszT] at f;rw [I9 M (2^pairs.length - 1) (f0 lanes.length) (succ (k+2)) e.ls e.pz _ e.ws];exact f
lemma Qr {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (ax:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j2 (e4 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List I}
  (ci:(ws.map I.tt).Nodup) (cd:∀ w ∈ ws,d7 M pairs lanes w)
  (bl:p0 avM_fn lanes (k+3) nb.toNat pz ws)
  (ba:l8 (e4 M) (f4 M) target nb.toNat ls zs (ws.map I.tt).toFinset)
  (bj:zs.length<=k+3) (dl:ws.map I.tt≠[target]) :
  ∃ (c:h7) (nb':Bool),
   (if !nb||beq ws.length (k+4) then
     c6 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ i1 M (2^pairs.length - 1) (f0 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i1 M (2^pairs.length - 1) (f0 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ s6 M (2^pairs.length - 1) (f0 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map I.tt).Nodup/\(∀ w ∈ c.ws,d7 M pairs lanes w) /\
    p0 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    l8 (e4 M) (f4 M) target nb'.toNat c.ls zs' (c.ws.map I.tt).toFinset:=by
 have htr:=m3 ba
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=I4 ci ba;exact absurd (by simp [hx]) dl
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=f0 lanes.length
  have b2:∀ l < lanes.length,32<=b3 pz l :=
   (r3 lanes.length pz bl.1).mp (A5 ax ci cd bl htr bj)
  have hle':zs'.length<=k+2:=by simp only [length_cons] at bj;omega
  have ai:∀ (cw:ℕ) (rest:Finset ℕ) (htl_tr:i2 (e4 M) (f4 M) target cw zs' (insert z rest))
    (bx bz:Bool) (dd cpz:ℕ) (cws:List I),
    (cws.map I.tt).Nodup->(∀ w ∈ cws,d7 M pairs lanes w) ->
    (cws.map I.tt).toFinset=insert z rest ->
    (bx=true->cws.length=k+3)->(bz=true->cws.length=k+2) ->
    ⟨dd,cpz,cws⟩ ∈ x5 m60 bx bz dd cpz cws:=by
   intro cw rest htl_tr bx bz dd cpz cws hnc n ak hT hS;unfold x5;cases bx
   . simp only [false_eq_true,↓reduceIte]
     cases bz
     . simp
     . have hd:=O0 hp hnc n (ak ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=y4 hp hnc n (ak ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases ba with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,cv,rfl,hz⟩,bc,b0,hs,rfl⟩,y⟩ |
            ⟨di,⟨A,rest,⟨a_tt,rfl,hz⟩,bc,b0,hs,rfl⟩,y⟩⟩
  . have htl_tr:=m3 y
    have bo:z ∉ rest:=fun hm=>b0 (hs ▸ Finset.mem_union_right _ hm);have htr_card:=m7 htl_tr;rw [Finset.card_insert_of_notMem bo] at htr_card;have be:a_tt ∈ ws.map I.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have cu:b_tt ∈ ws.map I.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,bt,rfl⟩:=mem_map.mp be;obtain ⟨wb,bs,rfl⟩:=mem_map.mp cu;have cx:wa≠wb:=fun he=>cv (congrArg I.tt he);have go:∀ {d:Bool} {nu_out:ℕ} {a b:I} {l0 l1 post:List I},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map I.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ e4 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      l8 (e4 M) (f4 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List I,(cws.map I.tt).Nodup->(∀ w ∈ cws,d7 M pairs lanes w) ->
       (cws.map I.tt).toFinset=insert z rest->c6 d cws=m60) ->
      ∃ c ∈ i1 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map I.tt).Nodup/\(∀ w ∈ c.ws,d7 M pairs lanes w) /\
        p0 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        l8 (e4 M) (f4 M) target nu_out c.ls zs' (c.ws.map I.tt).toFinset:=by
     intro d nu_out a b l0 l1 post cs bi cl hz' ca aj ct;have htl_tr_out:=m3 aj
     let r:=l0++l1++post
     have q:ws.Perm (a::b::r):=by
      rw [bi];have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle;have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have al:((a::b::r).map I.tt).Nodup:=(q.map I.tt).nodup_iff.mp ci;have aw:a.tt ∉ r.map I.tt:=fun hm=>(List.nodup_cons.mp al).1 (List.mem_cons_of_mem _ hm);have br:b.tt ∉ r.map I.tt:=(List.nodup_cons.mp (List.nodup_cons.mp al).2).1;have ap:(r.map I.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp al).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp al).1 (by simp [he])
     have cp:ws.length=r.length+2:=by simpa using q.length_eq
     have a2:d7 M pairs lanes a:=cd a (q.mem_iff.mpr (by simp))
     have ao:d7 M pairs lanes b:=cd b (q.mem_iff.mpr (by simp))
     have an:∀ w ∈ r,d7 M pairs lanes w:=fun w hw=>cd w (q.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz';have ce:q4 M z ws=true :=
      Ab hz_props.2.1 hz_props.2.2 (fun hm=>b0 (List.mem_toFinset.mpr hm))
     have cr:g9 ls a.tt b.tt z=true:=Rv ls a.tt b.tt z ca;have cz:∃ isOr:Bool,z=if isOr then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz_props
      rcases hz_props.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨isOr,ag⟩:=cz
     let zlo:=if isOr then a.lo|||b.lo else a.lo&&&b.lo
     let zhi:=if isOr then a.hi|||b.hi else a.hi&&&b.hi
     let zs1:=zlo^^^zhi
     let zs0:=zlo&&&zs1
     let za:=if isOr then a.a&&&b.a else a.a|||b.a
     let zb:=if isOr then a.b|||b.b else a.b&&&b.b
     let zc:=za|||zb
     let za0:=zs1^^^zs0
     let znc:=m0 lanes.length^^^zc
     let nw:I:=⟨z,zlo,zhi,zs0,zs1,za0,za,zb,zc,znc⟩
     have ac:d7 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,false_eq_true] at ag zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst ag;exact Rx a2 ao
      . subst ag;exact Se a2 ao
     have ah:∀ v,v ∈ r.map I.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v;have bq:(ws.map I.tt).toFinset=insert a.tt (insert b.tt (r.map I.tt).toFinset):=by
       ext x;simp [(q.map I.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map I.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
       rw [<- bq,<- cl]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he;constructor
      . intro hv
        have h1:v≠a.tt:=fun h=>aw (h ▸ hv);have h2:v≠b.tt:=fun h=>br (h ▸ hv)
        rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (Or.inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let e:Bool:=decide (a.tt ∈ rest)
     let af:Bool:=decide (b.tt ∈ rest)
     let pz0:=(pz+(a.c&&&b.c)) - nw.c
     have hli:=Nw (nw:=nw) isOr a2 ao ag rfl hz' q (Pa bl cs) b2 e af;have hstep_inv:=hli.1;have hpz0_lt:=hli.2.1;have bn:∃ cws cpz,
       cws=(match e,af with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match e,af with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map I.tt).Nodup/\(∀ w ∈ cws,d7 M pairs lanes w) /\
       (cws.map I.tt).toFinset=insert z rest/\cws.length<=k+3:=by
      have am:z ∉ r.map I.tt:=fun hm=>bo (ah z |>.mp hm).1;have bf:z≠a.tt:=fun he=>b0 (cl ▸ by simp [he])
      have cf:z≠b.tt:=fun he=>b0 (cl ▸ by simp [he])
      cases hka:e <;> cases hkb:af
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        have hb':b.tt ∉ rest:=by simpa [af] using hkb
        have m:((nw::r).map I.tt).Nodup:=List.nodup_cons.mpr ⟨am,ap⟩;have ab:((nw::r).map I.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have f:(nw::r).length<=k+3:=by
         rw [<- List.length_map I.tt,<- List.toFinset_card_of_nodup m,ab,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::r,pz0,rfl,rfl,m,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact ac;exact an w hw,ab,f⟩
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        have hb':b.tt ∈ rest:=by simpa [af] using hkb
        have m:((nw::b::r).map I.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,cf,am],List.nodup_cons.mpr ⟨br,ap⟩⟩
        have ab:((nw::b::r).map I.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have f:(nw::b::r).length<=k+3:=by
         rw [<- List.length_map I.tt,<- List.toFinset_card_of_nodup m,ab,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,m,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact ac;rcases mem_cons.mp hw with rfl | hw;exact ao;exact an w hw,ab,f⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        have hb':b.tt ∉ rest:=by simpa [af] using hkb
        have m:((nw::a::r).map I.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,bf,am],List.nodup_cons.mpr ⟨aw,ap⟩⟩
        have ab:((nw::a::r).map I.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have f:(nw::a::r).length<=k+3:=by
         rw [<- List.length_map I.tt,<- List.toFinset_card_of_nodup m,ab,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,m,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact ac;rcases mem_cons.mp hw with rfl | hw;exact a2;exact an w hw,ab,f⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        have hb':b.tt ∈ rest:=by simpa [af] using hkb
        have m:((nw::a::b::r).map I.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,bf,cf,am],List.nodup_cons.mpr ⟨by simp [hab',aw],List.nodup_cons.mpr ⟨br,ap⟩⟩⟩
        have ab:((nw::a::b::r).map I.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
         constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . by_cases h2:v=b.tt
             . exact Or.inr (Or.inr (Or.inl h2))
             . exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
        have f:(nw::a::b::r).length<=k+3:=by
         rw [<- List.length_map I.tt,<- List.toFinset_card_of_nodup m,ab,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,m,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact ac;rcases mem_cons.mp hw with rfl | hw;exact a2;rcases mem_cons.mp hw with rfl | hw;exact ao;exact an w hw,ab,f⟩
     obtain ⟨cws,cpz,ad,a1,hnc,n,ak,f⟩:=bn;have hstep_inv':p0 avM_fn lanes (k+2) nu_out cpz cws:=by rw [ad,a1];exact hstep_inv
     have o:cpz&&&gd=gd:=A5 ax hnc n hstep_inv' (ak ▸ htl_tr_out) hle';have az:pz0&&&gd=gd:=by
      rw [r3 lanes.length pz0 hpz0_lt];intro l hl;have h32c:=(r3 lanes.length cpz hstep_inv'.1).mp o l hl;have hsub_le:b3 cpz l<=b3 pz0 l:=by
       rw [a1];have hac_bl:=l7 a2;have hbc_bl:=l7 ao;have db:∀ j < lanes.length,31<=b3 pz0 j:=by
        intro j hj;have hq:b3 pz0 j+b3 nw.c j=b3 pz j+b3 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=b2 j hj
        have:=(l7 ac).2 j hj |>.1
        omega
       cases e <;> cases af
       . exact le_refl _
       . rw [(k5 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=db j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(k5 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=db j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=k5 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=db j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=k5 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=db j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have cn:c6 d cws=m60:=ct cws hnc n ak;have ae:lor (lor (lor 0 (c6 d l0)) (c6 d l1)) (c6 d post)=c6 d r:=by
      simp [r,w6,Nat.or_assoc]
     have cy:⟨z,cpz,cws⟩ ∈ i9 M m60 gd d (k+3) ws.length ls pz ws a b (e2 d a) (e2 d b)
       (lor (lor 0 (c6 d l0)) (c6 d l1)) r post isOr:=by
      unfold i9;have hpor':g9 ls a.tt b.tt (if isOr then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,false_eq_true] at ag ⊢ <;> simpa [h8,h9,<- ag] using cr
      have hfr':(if isOr then k9 M z ws else k8 z ws)=true:=by
       cases isOr <;> simp only [↓reduceIte,false_eq_true]
       . exact Oa ce
       . exact Ok ce
      have d3:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(ax p hp).2.1 (by rw [h0,Nat.and_zero])
      have c3:(if isOr then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=pz0:=by
       have h1:=Qo d3 a2 ao bl.1 b2 (fun l hl=>(bl.2 l hl).1) isOr;simpa [pz0,nw,zc,za,zb] using h1
      have bm:beq (land pz0 gd) gd=true:=Nat.beq_eq.mpr az;simp only [hpor',c3,bm,Bool.not_true,false_eq_true,↓reduceIte];have ar:lor (lor (lor (lor 0 (c6 d l0)) (c6 d l1)) (c6 d post)) (if d then zs1 else zs0) =
        e2 d nw|||c6 d r:=by
       rw [ae,h9,Nat.or_comm];cases d <;> rfl
      have bd:(⟨if isOr then lor a.tt b.tt else land a.tt b.tt,
        if isOr then lor a.lo b.lo else land a.lo b.lo,
        if isOr then lor a.hi b.hi else land a.hi b.hi,
        land (if isOr then lor a.lo b.lo else land a.lo b.lo) (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi)),
        xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi)) (land (if isOr then lor a.lo b.lo else land a.lo b.lo) (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi))),
        if isOr then land a.a b.a else lor a.a b.a,
        if isOr then lor a.b b.b else land a.b b.b,
        lor (if isOr then land a.a b.a else lor a.a b.a) (if isOr then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if isOr then land a.a b.a else lor a.a b.a) (if isOr then lor a.b b.b else land a.b b.b))⟩:I)=nw:=by
       have df:gd>>>5=m0 lanes.length:=Pb lanes.length
       cases isOr <;> simp only [↓reduceIte,false_eq_true] at ag ⊢ <;> simp [nw,ag,zlo,zhi,zs1,zs0,za0,za,zb,zc,znc,df,h8,h9,p9]
      have d1:(if isOr then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases isOr <;> simp [ag]
      have c1:land (if isOr then lor a.lo b.lo else land a.lo b.lo)
        (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases isOr <;> rfl
      have c2:xor (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi))
        (land (if isOr then lor a.lo b.lo else land a.lo b.lo) (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases isOr <;> rfl
      have bw:lor (lor (lor (lor 0 (c6 d l0)) (c6 d l1)) (c6 d post))
        (if d then xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi)
         else land (if isOr then lor a.lo b.lo else land a.lo b.lo) (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi))) =
        e2 d nw|||c6 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,h8,h9,p9] using ar
      rw [bd,d1,bw,ae,c2,c1];simp only [hfr',Bool.not_true,false_eq_true,↓reduceIte,mem_append]
      cases hka:e <;> cases hkb:af <;> simp only [hka,hkb] at ad a1
      . subst ad;subst a1
        left;left;left;have aa:ble (sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at f;omega)
        have u:beq (e2 d nw|||c6 d r) m60=true:=by simpa [Nat.beq_eq,m4] using cn
        have de:(!(d&&beq ws.length (k+3))||(beq (lor (c6 d r) nw.s0) m60||beq (lor (c6 d r) nw.a0) m60))=true:=by
         cases hcd:d&&beq ws.length (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,cg⟩:=and_eq_true_iff.mp hcd;have hlen0':=Nat.beq_eq.mp cg;exact Po hp hnc n (ak ▸ htl_tr_out) hle' (by simp;omega)
        simp only [aa,u,de,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out false (d&&beq ws.length (k+3)) z pz0 (nw::r) hnc n ak (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst ad;subst a1
        left;right;have aa:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:beq (land (sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:beq (lor (e2 d nw|||c6 d r) (e2 d b)) m60=true:=by
         rw [Nat.beq_eq,h9,<- cn,m4,m4];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (e2 d nw).testBit i <;> cases (c6 d r).testBit i <;> cases (e2 d b).testBit i <;> rfl
        have cj:(!(d&&beq (succ ws.length) (k+3))||x8 m60 (c6 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases hcd:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,b1⟩:=and_eq_true_iff.mp hcd;have hlen1':=Nat.beq_eq.mp b1;exact Z8 hp hnc n (ak ▸ htl_tr_out) hle' (by simp;omega)
        simp only [aa,aq,u,cj,Bool.or_true,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc n ak
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst ad;subst a1
        left;left;right;have aa:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:beq (land (sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:beq (lor (e2 d nw|||c6 d r) (e2 d a)) m60=true:=by
         rw [Nat.beq_eq,h9,<- cn,m4,m4];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (e2 d nw).testBit i <;> cases (c6 d r).testBit i <;> cases (e2 d a).testBit i <;> rfl
        have cj:(!(d&&beq (succ ws.length) (k+3))||x8 m60 (c6 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases hcd:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,b1⟩:=and_eq_true_iff.mp hcd;have hlen1':=Nat.beq_eq.mp b1;exact Z8 hp hnc n (ak ▸ htl_tr_out) hle' (by simp;omega)
        simp only [aa,aq,u,cj,Bool.or_true,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc n ak
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst ad;subst a1
        right;have aa:ble (succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:beq (land (sub (sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr o;simp only [aa,aq,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc n ak
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
     have bv:⟨z,cpz,cws⟩ ∈ i1 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have ck:⟨z,cpz,cws⟩ ∈ i1 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Om l0 [] 0 l1 post ⟨z,cpz,cws⟩;have dg:g8 (l0.reverse++[]) l1.reverse post=r:=by simp [g8,r]
       rw [dg]
       cases isOr
       . exact Or.inl cy
       . exact Or.inr cy
      rwa [<- bi] at ck
     exact ⟨⟨z,cpz,cws⟩,bv,zs',hle',hnc,n,hstep_inv',ak ▸ aj⟩
    have ay:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases bc with h0 | hm | dc
     . exact Or.inl h0
     . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
       rcases hm with h | h
       . exact Or.inr (Or.inl h)
       . exact Or.inr (Or.inr (Or.inl h))
     . exact Or.inr (Or.inr (Or.inr dc))
    by_cases av:(!nb||beq ws.length (k+4))=true
    . have bh:c6 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp av with cm | bb
       . cases nb with
         | false=>exact O4 hp cd htr
         | true=>simp at cm
       . exact y4 hp ci cd htr bj (Nat.beq_eq.mp bb)
      have t:l8 (e4 M) (f4 M) target 0 z zs' (insert z rest):=by
       rcases Bool.or_eq_true_iff.mp av with cm | bb
       . cases nb with
         | false=>simpa using y
         | true=>simp at cm
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp bb
         have hwr:ws.length<=rest.card+2:=by
          rw [<- List.length_map I.tt,<- List.toFinset_card_of_nodup ci,hs];have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest;have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have d2:(insert z rest).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem bo];omega
         exact Od y d2
      have au:∀ (cws:List I),(cws.map I.tt).Nodup->(∀ w ∈ cws,d7 M pairs lanes w) ->
        (cws.map I.tt).toFinset=insert z rest->c6 false cws=m60:=fun cws _ n ak =>
       O4 hp n (ak ▸ m3 t)
      obtain ⟨l0,l1,post,bi | bi⟩:=As bt bs cx
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) bi hs hz ay t au
        exact ⟨c,false,by simp [av,bh,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) bi (by rw [hs,Finset.pair_comm]) (Ao M wa.tt wb.tt ▸ hz) (by tauto) t au
        exact ⟨c,false,by simp [av,bh,hc,m60,gd],rest_ex⟩
    . have dj:nb=true:=by
       cases nb with
       | false=>simp at av
       | true=>rfl
      subst dj;have bg:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact av (by simp [hb])
      obtain ⟨l0,l1,post,bi | bi⟩:=As bt bs cx
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) bi hs hz ay y (fun _ _ n ak=>A4 hp n (ak ▸ htl_tr))
        exact ⟨c,true,by simp [bg,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) bi (by rw [hs,Finset.pair_comm]) (Ao M wa.tt wb.tt ▸ hz) (by tauto) y (fun _ _ n ak=>A4 hp n (ak ▸ htl_tr))
        exact ⟨c,true,by simp [bg,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at di
    | true =>
     have t:l8 (e4 M) (f4 M) target 0 z zs' (insert z rest):=by simpa using y
     have htl_tr0:=m3 t;have bo:z ∉ rest:=fun hm=>b0 (hs ▸ Finset.mem_union_right _ hm);have htr_card:=m7 htl_tr0;rw [Finset.card_insert_of_notMem bo] at htr_card;have be:a_tt ∈ ws.map I.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,ch,rfl⟩:=mem_map.mp be;have hz_props:=Finset.mem_filter.mp hz;have bk:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1;have co:ws.length<=k+3:=by
      rw [<- List.length_map I.tt,<- List.toFinset_card_of_nodup ci,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have ce:q4 M z ws=true :=
      Ab hz_props.2.1 hz_props.2.2 (fun hm=>b0 (List.mem_toFinset.mpr hm))
     have cq:x6 ls a.tt z=true:=Rg ls a.tt z (by
      rcases bc with h0 | hm | dc
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr dc))
     obtain ⟨l0,post,bi⟩:=List.append_of_mem ch
     let r:=l0++post
     have q:ws.Perm (a::r):=by rw [bi];exact List.perm_middle
     have bu:((a::r).map I.tt).Nodup:=(q.map I.tt).nodup_iff.mp ci;have aw:a.tt ∉ r.map I.tt:=(List.nodup_cons.mp bu).1;have ap:(r.map I.tt).Nodup:=(List.nodup_cons.mp bu).2;have cp:ws.length=r.length+1:=by simpa using q.length_eq
     have a2:d7 M pairs lanes a:=cd a ch;have an:∀ w ∈ r,d7 M pairs lanes w:=fun w hw=>cd w (q.mem_iff.mpr (by simp [hw]))
     let nw:I:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have ac:d7 M pairs lanes nw:=by
      subst bk;exact Ry (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(ax p h).1) a2
     have ah:∀ v,v ∈ r.map I.tt<->v ∈ rest/\v≠a.tt:=by
      intro v;have bq:(ws.map I.tt).toFinset=insert a.tt (r.map I.tt).toFinset:=by
       ext x;simp [(q.map I.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map I.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [<- bq,<- hs]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he;constructor
      . intro hv;have da:v≠a.tt:=fun h=>aw (h ▸ hv)
        rcases he.mp (Or.inr hv) with h1 | hr
        . exact absurd h1 da
        . exact ⟨hr,da⟩
      . rintro ⟨hv,da⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        . exact absurd h1 da
        . exact hr
     let e:Bool:=decide (a.tt ∈ rest)
     have hli:=Ob (nw:=nw) (fun p h=>(ax p h).1) a2 bk rfl hz q bl b2 e;have hstep_inv:=hli.1;have hpz0_lt:=hli.2.1;have am:z ∉ r.map I.tt:=fun hm=>bo (ah z |>.mp hm).1;have bf:z≠a.tt:=fun he=>b0 (hs ▸ by simp [he])
     let cws:=if e then nw::a::r else nw::r
     let cpz:=if e then (pz - a.c) - a.c else pz - a.c
     have m:(cws.map I.tt).Nodup:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,false_eq_true]
      . exact List.nodup_cons.mpr ⟨am,ap⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,bf,am],List.nodup_cons.mpr ⟨aw,ap⟩⟩
     have n:∀ w ∈ cws,d7 M pairs lanes w:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,false_eq_true]
      . intro w hw;rcases mem_cons.mp hw with rfl | hw;exact ac;exact an w hw
      . intro w hw;rcases mem_cons.mp hw with rfl | hw;exact ac;rcases mem_cons.mp hw with rfl | hw;exact a2;exact an w hw
     have ak:(cws.map I.tt).toFinset=insert z rest:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,false_eq_true]
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
        constructor
        . rintro (rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr hv
        . rintro (rfl | hv);exact Or.inl rfl;exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
        constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
        . rintro (rfl | hv);exact Or.inl rfl
          by_cases h1:v=a.tt
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr ⟨hv,h1⟩)
     have f:cws.length<=k+3:=by
      rw [<- List.length_map I.tt,<- List.toFinset_card_of_nodup m,ak,Finset.card_insert_of_notMem bo];omega
     have o:cpz&&&gd=gd:=A5 ax m n hstep_inv (ak ▸ htl_tr0) hle';have az:(pz - a.c)&&&gd=gd:=by
      rw [r3 lanes.length (pz - a.c) hpz0_lt];intro l hl;have h32c:=(r3 lanes.length cpz hstep_inv.1).mp o l hl
      cases hka:e <;> simp only [cpz,hka,↓reduceIte,false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=l7 a2
        have hsa:=k5 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=b2 j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have bp:c6 false cws=m60:=O4 hp n (ak ▸ htl_tr0);have ae:lor (lor 0 (c6 false l0)) (c6 false post)=c6 false r:=by
      simp [r,w6]
     have dk:⟨z,cpz,cws⟩ ∈ A8 M m60 gd (k+3) ws.length ls pz ws a (lor 0 (c6 false l0)) r post:=by
      unfold A8;have hpor':x6 ls a.tt (xor M a.tt)=true:=by simpa [p9,<- bk] using cq
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr az;have hfr':q4 M (xor M a.tt) ws=true:=by simpa [p9,<- bk] using ce
      simp only [hpor',Bool.not_true,false_eq_true,↓reduceIte,hpz0',hfr',mem_append];have bd:(⟨xor M a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:I)=nw:=by
       simp [nw,bk,p9]
      have ar:lor (lor (lor 0 (c6 false l0)) (c6 false post)) a.a0 =
        e2 false nw|||c6 false r:=by
       rw [ae,h9,Nat.or_comm];rfl
      rw [bd,ar,show xor M a.tt=z from bk.symm]
      cases hka:e <;> simp only [cws,cpz,hka,↓reduceIte,false_eq_true] at m n ak f o bp ⊢
      . left
        have aa:ble ws.length (k+3)=true:=Nat.ble_eq.mpr co;have u:beq (e2 false nw|||c6 false r) m60=true:=by simpa [Nat.beq_eq,m4] using bp
        simp [aa,u]
      . right
        have aa:ble (succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:beq (lor (e2 false nw|||c6 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,h9,<- bp,m4,m4];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor];change ((e2 false nw).testBit i||(c6 false r).testBit i||(e2 false a).testBit i) =
             ((e2 false nw).testBit i||((e2 false a).testBit i||(c6 false r).testBit i))
         cases (e2 false nw).testBit i <;> cases (c6 false r).testBit i <;> cases (e2 false a).testBit i <;> rfl
        simp only [aa,aq,u,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have cc:⟨z,cpz,cws⟩ ∈ s6 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have ck:⟨z,cpz,cws⟩ ∈ s6 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply Pt l0 [] 0 post ⟨z,cpz,cws⟩;simpa [r] using dk
      rwa [<- bi] at ck
     have cb:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [cb,cc,m60,gd],zs',hle',m,n,hstep_inv,ak ▸ t⟩
theorem Z6 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (a2:target≠0) (a1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j2 (e4 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List I),
   (ws.map I.tt).Nodup->(∀ w ∈ ws,d7 M pairs lanes w) ->
   p0 avM_fn lanes k nb.toNat pz ws ->
   l8 (e4 M) (f4 M) target nb.toNat ls zs (ws.map I.tt).toFinset ->
   zs.length<=k ->
   j3 M target (M^^^target) (2^pairs.length - 1) (f0 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws h _ _ e f;have aa:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst aa;obtain ⟨x,rfl,hx⟩:=I4 h e
  cases nb <;> simp [j3,t0,x7,Al,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws h _ _ e f
   cases nb
   . unfold j3 t0;simp only [x7,false_eq_true,↓reduceIte];exact O5 h (m3 e) f
   . unfold j3 t0;simp only [x7,↓reduceIte];exact O5 h (m3 e) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws h y _ e f
    cases nb
    . unfold j3 t0;simp only [x7,false_eq_true,↓reduceIte];exact Z1 h (fun w hw=>(y w hw).sub) a2 a1 (m3 e) f
    . unfold j3 t0;simp only [x7,↓reduceIte];exact Z1 h (fun w hw=>(y w hw).sub) a2 a1 (m3 e) f
   | succ k =>
    intro nb ls pz zs ws h y o e f;have q:ws.length<=k+4:=by
     have hc:=m7 (m3 e);rw [List.toFinset_card_of_nodup h,List.length_map] at hc;omega
    have m:∀ l < lanes.length,32<=b3 pz l :=
     (r3 lanes.length pz o.1).mp (A5 t h y o (m3 e) f)
    apply Pv (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     h y o.1 m q
    rw [or_eq_true]
    by_cases hg:ws.map I.tt=[target]
    . left;simp [Al,hg]
    . right
      obtain ⟨c,nb',n,zs',hle',hnc,u,j,i⟩:=Qr hp t h y o e f hg;unfold r9;simp only [t4]
      by_cases s:(!nb||beq ws.length (k+4))=true
      . simp only [s,↓reduceIte] at n ⊢
        obtain ⟨r,rfl,z⟩:=n;have v:beq (c6 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr r;simp only [v,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true];exact ⟨c,z,ih false c.ls c.pz zs' c.ws hnc u j i hle'⟩
      . simp only [s,false_eq_true,↓reduceIte,any_append,List.any_map,Function.comp_def,or_eq_true,List.any_eq_true] at n ⊢
        rcases n with ⟨rfl,z⟩ | ⟨rfl,ab⟩
        . left;exact ⟨c,z,ih true c.ls c.pz zs' c.ws hnc u j i hle'⟩
        . right;exact ⟨c,ab,ih false c.ls c.pz zs' c.ws hnc u j i hle'⟩
def v0 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*v0 tt rest
def v2 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*v2 tt rest
lemma Ou (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  E8 (v0 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [v0],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold v0;have e:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n1];simp only [List.getD_cons_zero];have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*v0 tt rest) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [Nat.beq_eq,h8] using he
    | succ l =>
     rw [n0];have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*v0 tt rest)/64 =
       v0 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Ov (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  E8 (v2 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [v2],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold v2;have e:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n1];simp only [List.getD_cons_zero];have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*v2 tt rest) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [Nat.beq_eq,h8] using he
    | succ l =>
     rw [n0];have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*v2 tt rest)/64 =
       v2 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma E5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List I} (j:∀ w ∈ ws,d7 M pairs lanes w) (f:ws.length<=63) :
  f1 ws < 64^lanes.length /\
  ∀ l < lanes.length,b3 (f1 ws) l=g7 ws l/\g7 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [f1,g7,J7],by simp [g7]⟩⟩
 | cons w rest ih =>
  have hwf_w:=j w (by simp)
  have h:∀ x ∈ rest,d7 M pairs lanes x:=fun x hx=>j x (List.mem_cons_of_mem _ hx);have ⟨i,e⟩:=ih h (by simp only [length_cons] at f;omega)
  have hc_bl:=l7 hwf_w;have hadd:=N9 lanes.length w.c (f1 rest) hc_bl.1 i (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(e l hl).1;have:=(e l hl).2
   simp only [length_cons] at f;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩;change b3 (w.c+f1 rest) l=b3 w.c l+g7 rest l /\
   b3 w.c l+g7 rest l<=rest.length+1
  rw [hadd.2 l hl,(e l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(e l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i0:ℕ:=36
def c4:ℕ:=68719476735
def f9:ℕ:=15323271515
lemma Rf:c4=2^i0 - 1:=by decide +kernel
lemma w7 (r:ℕ):c4.testBit r=decide (r < i0):=by
 rw [Rf,Nat.testBit_two_pow_sub_one]
def At:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Su (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def v6:List (List Bool):=At.map Su
def a3:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def W2 (M:ℕ):Finset ℕ:=(a3.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d4 (M k:ℕ):Prop:=¬ j2 (e4 M) (f4 M) (f9&&&M) k 1 (W2 M)
def B3 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:I):Bool:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (p6 pairs w.tt)&&beq w.hi (p5 pairs w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (v0 w.tt lanes)&&beq w.b (v2 w.tt lanes)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (m0 lanes.length) w.c)
def C5 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):I :=
 let lo:=p6 pairs w
 let hi:=p5 pairs w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=v0 w lanes
 let b:=v2 w lanes
 let c:=lor a b
 let nc:=xor (m0 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def r6:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then r6 xs acc else r6 xs (x::acc)
lemma J6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:I}
  (h:B3 M pairs lanes w=true):d7 M pairs lanes w:=by
 unfold B3 at h;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,h8,h9,p9] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Ou w.tt lanes
 . rw [hb];exact Ov w.tt lanes
def step (w:List Bool) (g:Gate):List Bool:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g0 (I:List (List Bool)) (i:ℕ):ℕ:=t5 (I.map fun w=>w.getD i false)
theorem Qi (I:List (List Bool)) (i r:ℕ) :
  (I.map fun w=>w.getD i false).getD r false=(I.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases I[r]? <;> simp
theorem s9 (I:List (List Bool)) (i r:ℕ) :
  (g0 I i).testBit r=(I.getD r []).getD i false:=by
 rw [g0,Q6,Qi]
theorem Q9 {I:List (List Bool)} {r:ℕ} (h:r < I.length):I.getD r [] ∈ I:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_mem h
theorem Q8 {I:List (List Bool)} {r:ℕ} (h:I.length<=r):I.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Qk {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Qj {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Ai (I:List (List Bool)) (g:Gate) (r:ℕ) :
  (I.map (fun w=>step w g)).getD r []=if r < I.length then step (I.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < I.length
 . simp [h]
 . simp [h]
theorem R2 {I:List (List Bool)} {L:ℕ} (hl:∀ w ∈ I,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g0 (I.map (fun w=>step w g)) i=g0 I i:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [s9,s9,Ai]
 by_cases h:r < I.length
 . simp only [h,↓reduceIte];rw [Qk (by rw [hl _ (Q9 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [Q8 (Nat.le_of_not_lt h)]
theorem Qt {I:List (List Bool)} {L:ℕ} (hl:∀ w ∈ I,w.length=L) {i:ℕ}
  (hi:L<=i):g0 I i=0:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [s9,Nat.zero_testBit]
 by_cases h:r < I.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (Q9 h)];exact hi)
 . rw [Q8 (Nat.le_of_not_lt h)];rfl
theorem Rm {I:List (List Bool)} (hN:I.length=i0) (i r:ℕ) (hr:i0<=r) :
  (g0 I i).testBit r=false:=by
 rw [s9,Q8 (by omega)];rfl
lemma Aq {x:ℕ} (hx:∀ r,i0<=r->x.testBit r=false):x&&&c4=x:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,w7]
 by_cases h:r < i0 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Au {x:ℕ} (hx:∀ r,i0<=r->x.testBit r=false):x|||c4=c4:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,w7]
 by_cases h:r < i0 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def R3 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem v3 {I:List (List Bool)} {L:ℕ} (hl:∀ w ∈ I,w.length=L)
  (hN:I.length=i0) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i0->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(I.getD r []).getD i false)) /\
   (i0<=r->z.testBit r=false)) :
  g0 (I.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [s9,Ai]
 by_cases h:r < I.length
 . simp only [h,↓reduceIte]
   have:=Qj (w:=I.getD r []) (g:=g)
   rw [hl _ (Q9 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Aw:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def t1 (gs:List Gate):ℕ:=(gs.filter fun g=>Aw g.op).length
lemma Nu (C:Circuit):t1 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold t1 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem Qv {I:List (List Bool)} {L:ℕ} (hl:∀ w ∈ I,w.length=L)
  (hN:I.length=i0) (av:Finset ℕ) (e:∀ i,i8 c4 av (g0 I i))
  (g:Gate) (hg:R3 g) :
  ∃ z,(i8 c4 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e4 c4 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ f4 c4 a)) /\
   g0 (I.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨o,n⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at o;simp only at n;have hi:=Rm hN;have l:∀ r,i0<=r->c4.testBit r=false:=fun r hr=>by rw [w7];simp;omega
 have hmk':∀ r,r < i0->c4.testBit r=true:=fun r hr=>by rw [w7];simp;omega
 match inputs,n with
 | [],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨c4,Or.inl (Or.inr (Or.inl rfl)),v3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],l r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),v3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨c4,Or.inl (Or.inr (Or.inl rfl)),v3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],l r⟩
 | [i],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨g0 I i,Or.inl (e i),v3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [s9,GateOp.eval],hi i r⟩
  . refine ⟨g0 I i,Or.inl (e i),v3 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [s9,GateOp.eval],hi i r⟩
  . refine ⟨c4^^^g0 I i,?_,v3 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | m
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:c4^^^g0 I i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:c4^^^g0 I i=c4
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,g0 I i,m,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,s9,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,l r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨g0 I i&&&g0 I j,?_,v3 hl hN _ _ ?_⟩
    . by_cases k:g0 I i&&&g0 I j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:g0 I i&&&g0 I j=c4
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with v | u | t
          . simp [v] at k
          . left;rw [u,Nat.and_comm,Aq (hi j)];exact e j
          . rcases e j with s | q | p
            . simp [s] at k
            . left;rw [q,Aq (hi i)];exact e i
            . by_cases he:g0 I i=g0 I j
              . left;rw [he,Nat.and_self];exact e j
              . exact Or.inr (Or.inl ⟨_,t,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [s9,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨g0 I i|||g0 I j,?_,v3 hl hN _ _ ?_⟩
    . by_cases k:g0 I i|||g0 I j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:g0 I i|||g0 I j=c4
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with v | u | t
          . left;rw [v,Nat.zero_or];exact e j
          . rw [u,Nat.or_comm,Au (hi j)] at f;exact absurd rfl f
          . rcases e j with s | q | p
            . left;rw [s,Nat.or_zero];exact e i
            . rw [q,Au (hi i)] at f;exact absurd rfl f
            . by_cases he:g0 I i=g0 I j
              . left;rw [he,Nat.or_self];exact e j
              . exact Or.inr (Or.inl ⟨_,t,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [s9,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨c4^^^g0 I i,?_,v3 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | m
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:c4^^^g0 I i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:c4^^^g0 I i=c4
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,g0 I i,m,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,s9,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,l r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def E9 (gs:List Gate) (I:List (List Bool)):List (List Bool):=gs.foldl (fun I g=>I.map (fun w=>step w g)) I
theorem Qy (gs:List Gate) :
  ∀ I,E9 gs I=I.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro I;simp [E9]
 | cons g gs ih=>intro I;show E9 gs (I.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Qz (gs:List Gate) (hg:∀ g ∈ gs,R3 g)
  (p:f9≠0) (n:f9≠c4) :
  ∀ (L:ℕ) (I:List (List Bool)) (av:Finset ℕ),(∀ w ∈ I,w.length=L)->I.length=i0 ->
   (∀ i,i8 c4 av (g0 I i))->∀ o,g0 (E9 gs I) o=f9 ->
   j2 (e4 c4) (f4 c4) f9 gs.length (t1 gs) av:=by
 induction gs with
 | nil =>
  intro L I av _ _ e o ho
  rcases (ho ▸ e o) with h0 | h1 | l
  . exact absurd h0 p
  . exact absurd h1 n
  . exact l
 | cons g gs ih =>
  intro L I av hl hN e o ho;obtain ⟨z,hz,h⟩:=Qv hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ I.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,m,rfl⟩:=mem_map.mp hw;simp [step,hl w0 m]
  have hN':(I.map (fun w=>step w g)).length=i0:=by simp [hN]
  have f:t1 gs<=t1 (g::gs):=by
   unfold t1;rw [List.filter_cons];split_ifs <;> simp
  rw [length_cons]
  rcases hz with q | ⟨a,ha,b,hb,r,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,i8 c4 av (g0 (I.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact q
     . rw [R2 hl g hi];exact e i
    exact Or.inl (y5 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,i8 c4 (insert z av) (g0 (I.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [R2 hl g hi]
       rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,r,z,hz,
     y5 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,i8 c4 (insert z av) (g0 (I.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [R2 hl g hi]
       rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:t1 (g::gs)=t1 gs+1:=by
     unfold t1;rw [List.filter_cons,if_pos (by simp [Aw,k])];simp
    have j:t1 (g::gs) - 1=t1 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Sf:v6.length=i0:=by decide +kernel
lemma Av:∀ w ∈ v6,w.length=12:=by decide +kernel
lemma D4:f9≠0/\f9≠c4/\f9&&&c4=f9:=by decide +kernel
lemma Rq:(List.range 12).all (fun i =>
 let x:=g0 v6 i
 beq x 0||beq x c4||(a3.map (fun u=>land u c4)).contains x)=true:=by decide +kernel
lemma Rp:t5 (At.map (fun p=>(15323271515:ℕ).testBit (6*p.1.val+p.2.val)))=f9:=by decide +kernel
def J2 (i j w:Nat):Nat:=I0 (Nat.pow 2 i) fun pi=>I0 (Nat.pow 2 j) fun pj=>Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma oU (i j w:Nat):J2 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold J2;rw [x7,x7,K5,K5];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Pf (i j w k:Nat) :
  (J2 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [oU]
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
def l3:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>J2 i j (l3 xs w)
def P5:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (P5 xs)
theorem D2 (xs:List (Nat×Nat)) (w k:Nat) :
  (l3 xs w).testBit k=w.testBit (P5 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Pf i j _ k).trans (ih _)
theorem Pd (xs:List (Nat×Nat)):Function.Injective (l3 xs):=by
 intro x y eq;apply Nat.eq_of_testBit_eq;intro k;obtain ⟨j,rfl⟩:=(P5 xs).surjective k;simpa only [D2] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Pc (xs:List (Nat×Nat)) (a b:Nat) :
  l3 xs (a&&&b)=l3 xs a&&&l3 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [D2,Nat.testBit_land]
theorem Pl (xs:List (Nat×Nat)) (a b:Nat) :
  l3 xs (a|||b)=l3 xs a|||l3 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [D2,Nat.testBit_lor]
theorem Pe (xs:List (Nat×Nat)) (a b:Nat) :
  l3 xs (a^^^b)=l3 xs a^^^l3 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [D2,Nat.testBit_xor]
theorem Ow (xs:List (Nat×Nat)):l3 xs 0=0:=by
 apply Nat.eq_of_testBit_eq;intro j;simp [D2]
theorem Of (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  j2 (e4 m) (f4 m) g k nu s ->
  j2 (e4 (l3 xs m)) (f4 (l3 xs m))
   (l3 xs g) k nu (s.image (l3 xs)):=by
 let f:=l3 xs
 have fi:Function.Injective f:=Pd xs;have z0:f 0=0:=Ow xs;have i {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h;exact Finset.mem_image_of_mem f h
 | succ k ih =>
  rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨j,a,ha,z,hz,next⟩)
  . exact Or.inl (ih nu s skip)
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
     fun e=>ne (fi e),f z,Finset.mem_filter.mpr ⟨?_,i pr⟩,?_⟩)
    . rcases Finset.mem_insert.mp member with rfl | h
      . exact Finset.mem_insert.mpr (Or.inl (Pc xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Pl xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,i pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Pe xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def j7 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=¬ j2 (e4 M) (f4 M) (f9&&&M) k 1 (j7 M A)
def x4:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::x4 xs (am/2) else x4 xs (am/2)
def B (am:ℕ):List ℕ:=x4 a3 am
theorem Oy {M k:ℕ} (h:d4 M k):V M a3 k:=h
theorem Z3 {M k:ℕ} (h:V M a3 k):d4 M k:=h
theorem Rc {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):j7 M A ⊆ j7 M A':=by
 intro x hx;simp only [j7,Finset.mem_filter,List.mem_toFinset,mem_map] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem X6 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (A6 hb (Rc h))
theorem On {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':V M A' k):V M A k :=
 X6 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem J1 (L:List ℕ):∀ (am a:ℕ),a ∈ x4 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [x4] at ha
 | cons x xs ih =>
  intro am a ha;simp only [x4] at ha;split_ifs at ha
  . rcases mem_cons.mp ha with rfl | h'
    . exact mem_cons.mpr (Or.inl rfl)
    . exact mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Nv (am:ℕ) {M k:ℕ} (h:d4 M k):V M (B am) k :=
 X6 (fun a ha=>J1 a3 am a ha) h
def U (M:ℕ) (A:List ℕ) (K:ℕ) (e:List ℕ):Prop:=∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ j7 M A->(∀ r ∈ e,r&&&M ∈ S)->¬ l8 (e4 M) (f4 M) (f9&&&M) 1 0 zs S
theorem N5 {M K:ℕ} {A:List ℕ} (h:U M A K []) :
  V M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Pk hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
theorem Pu (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:U M A' K req) (h2:U M A K (w::req)):U M A K req:=by
 intro zs S i hS e f
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S i hS ?_ f
   intro r hr
   rcases mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact e r hr'
 . refine h1 zs S i ?_ e f
   intro x hx;have hxA:=hS hx;simp only [j7,Finset.mem_filter,List.mem_toFinset,mem_map] at hxA ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=List.all_eq_true.mp hA a ha;simp only [or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | h
   . exact absurd hx hw
   . exact h
def F0 (M:ℕ) (e:List ℕ) (l:List I):Bool:=e.all (fun r=>(l.map I.tt).contains (land r M))
def k6 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List I :=
 let pairs:=q5 M target (List.range i0)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (r6 raw []).map (C5 pairs lanes)
def u9 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (e:List I)
  (A:List ℕ):Bool :=
 let pairs:=q5 M target (List.range i0)
 beq (land M c4) M &&
 beq target (land f9 M)&&!beq target 0&&!beq target M &&
 beq ngoal (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq guard (f0 lanes.length) &&
 beq binit (j6 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land f9 p.1) 0&&!beq (land f9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map I.tt).Nodup &&
 e.all (B3 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map I.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d9 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=q5 M target (List.range i0)
 beq (land M c4) M &&
 beq target (land f9 M)&&!beq target 0&&!beq target M &&
 beq ngoal (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq guard (f0 lanes.length) &&
 beq binit (j6 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land f9 p.1) 0&&!beq (land f9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def j5 (M target ngoal m60:ℕ):Bool :=
 let pairs:=q5 M target (List.range i0)
 beq (land M c4) M &&
 beq target (land f9 M)&&!beq target 0&&!beq target M &&
 beq ngoal (xor M target) &&
 beq m60 (2^pairs.length - 1)
def b4 (M guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 beq guard (f0 lanes.length) &&
 beq binit (j6 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land f9 p.1) 0&&!beq (land f9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
theorem b6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (hb:j5 M target ngoal m60=true)
  (hl:b4 M guard binit K lanes=true) :
  d9 M target ngoal m60 guard binit K lanes=true:=by
 unfold d9;unfold j5 at hb;unfold b4 at hl;simp only [and_eq_true] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
theorem Pq (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (e:List I)
  (A:List ℕ) :
  u9 M target ngoal m60 guard binit K lanes e A =
   (d9 M target ngoal m60 guard binit K lanes &&
   decide (e.map I.tt).Nodup &&
   e.all (B3 M (q5 M target (List.range i0)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map I.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem Af:∀ (xs e:List ℕ) (y:ℕ),y ∈ r6 xs e<->y ∈ xs\/y ∈ e:=by
 intro xs
 induction xs with
 | nil=>intro e y;simp [r6]
 | cons x xs ih =>
  intro e y
  by_cases hc:e.contains x=true
  . have hx:x ∈ e:=List.contains_iff_mem.mp hc
    rw [r6,if_pos hc,ih,mem_cons];constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [r6,if_neg hc,ih,mem_cons,mem_cons]
    tauto
theorem Pr:∀ (xs e:List ℕ),e.Nodup->(r6 xs e).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro e h;rw [r6];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro e h
  by_cases hc:e.contains x=true
  . rw [r6,if_pos hc];exact ih e h
  . rw [r6,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Ss (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(C5 pairs lanes w).tt=w:=rfl
theorem Qw (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (C5 pairs lanes)).map I.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Ss]
theorem Am (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (k6 M target lanes A).map I.tt =
   r6 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Qw _ _ _
theorem Qu {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  B3 M pairs lanes (C5 pairs lanes y)=true:=by
 unfold B3 C5;simp only [hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem Aj {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:I}
  (hw:w ∈ k6 M target lanes A) :
  ∃ x ∈ A,w=C5 (q5 M target (List.range i0)) lanes (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only [k6,mem_map] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Af _ [] y).mp hy;simp only [List.not_mem_nil,or_false,List.mem_filter,mem_map,and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem P3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:d9 M target ngoal m60 guard binit K lanes=true) :
  u9 M target ngoal m60 guard binit K lanes (k6 M target lanes A) A=true:=by
 rw [Pq,h,Bool.true_and];simp only [and_eq_true,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Am];exact Pr _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=Aj hw;exact Qu (by rw [h8,h8,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((k6 M target lanes A).map I.tt).contains (land x M))=true
   rw [Am]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr;apply (Af _ _ _).mpr;left;simp only [List.mem_filter,mem_map,and_eq_true,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=Aj hw;exact List.contains_iff_mem.mpr (mem_map.mpr ⟨x,hx,rfl⟩)
theorem J {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Rd ha hl
theorem Ox {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:U M A K req'):U M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp e r hr))) hpor
theorem Nq {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:V M A K) :
  U M A K req:=by
 intro zs S f hS _ e;exact h (A6 (J3 (X4 (m3 e)) f (le_refl 1)) hS)
theorem Ae {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List I}
  {A req:List ℕ}
  (ag:u9 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (am:∀ l ∈ inpw.sublists.filter (fun l=>F0 M req l&&t9 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ l8 (e4 M) (f4 M) target 1 0 zs (l.map I.tt).toFinset) :
  U M A K req:=by
 unfold u9 at ag;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h8,p9,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at ag
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a2,i⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=ag
 have be:target≠0:=fun he=>by simp [he] at ht0_b
 have bd:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=q5 M target (List.range i0)
 have k:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=P8 M target (List.range i0)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j2 (e4 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (j7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨a1,aw⟩,htp1⟩,au⟩,_⟩:=hL_chk p hp;have t:target&&&p.1=f9&&&p.1:=by
   rw [i,Nat.and_assoc,Nat.and_comm M p.1,a1]
  refine ⟨a1,?_,?_,au,?_⟩
  . rw [t];intro he;simp [he] at aw
  . rw [t];intro he;simp [he] at htp1
  . rw [t];exact hL p hp
 have m:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S j al ax y;rw [<- i] at y
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have aj:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist;have v:(l.map I.tt).Nodup:=by
  have aq:(l.map I.tt).Sublist (inpw.map I.tt):=List.Sublist.map I.tt List.filter_sublist;exact hnd_inpw.sublist aq
 have f:∀ w ∈ l,d7 M pairs lanes w:=fun w hw =>
  J6 (hwf_inpw w (List.mem_filter.mp hw).1)
 have af:(l.map I.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,bb⟩,rfl⟩;exact bb
  . intro b0
    have hx_av:=al b0;simp only [j7,Finset.mem_filter,List.mem_toFinset,mem_map] at hx_av
    rcases hx_av with ⟨⟨u,z,rfl⟩,b2,b1⟩
    rcases hcov_inpw u z with (h0 | h1) | o
    . exact absurd h0 b2
    . exact absurd h1 b1
    . obtain ⟨w,ao,ae⟩:=mem_map.mp o
      exact ⟨w,⟨ao,ae.symm ▸ b0⟩,ae⟩
 have hpor':l8 (e4 M) (f4 M) target 1 0 zs (l.map I.tt).toFinset:=af ▸ y;have htr':=m3 hpor';have ad:l.length<=K+1:=by
  have:=m7 htr'
  rw [List.toFinset_card_of_nodup v,List.length_map] at this;omega
 have hbi:=I7 K lanes (by omega)
  (fun p hp=>⟨(m p hp).1,by have:=(m p hp).2;omega⟩)
 have hsc:=E5 f (by omega)
 have hsub_bi:=k5 lanes.length (j6 K lanes) (f1 l) hbi.1 hsc.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=m _ o
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have ak:p0 (fun M'=>j7 M' A) lanes K 1 (binit - f1 l) l:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=s _ o;have hlb:=m _ o;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,j7 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;have ab:w ∈ inpw:=(List.mem_filter.mp hw).1;obtain ⟨u,z,ap⟩:=mem_map.mp (hsub_inpw w ab);have ba:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- ap,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [ba]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have ar:(binit - f1 l)&&&guard=guard:=by
  rw [hguard];exact A5 (avM_fn:=fun M'=>j7 M' A) s v f ak htr' j
 have bl:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=A4 k f htr';rw [hl,x0] at h1;have ai:0 < pairs.length:=by
     have ay:∃ b < i0,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply be;apply Nat.eq_of_testBit_eq;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i0
      . by_cases aa:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' aa)
        . have av:M.testBit b=false:=Bool.eq_false_iff.mpr aa
          rw [i,Nat.testBit_land,av,Bool.and_false]
      . have aa:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) a2
         rw [Nat.testBit_land,w7] at this;simp [hb'] at this;exact this
        rw [i,Nat.testBit_land,aa,Bool.and_false]
     have az:∃ b < i0,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply bd;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < i0
      . by_cases aa:M.testBit b=true
        . have bc:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (hall b hb' aa)
           . rfl
          rw [bc,aa]
        . have av:M.testBit b=false:=Bool.eq_false_iff.mpr aa
          rw [i,Nat.testBit_land,av,Bool.and_false]
      . have aa:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) a2
         rw [Nat.testBit_land,w7] at this;simp [hb'] at this;exact this
        rw [i,Nat.testBit_land,aa,Bool.and_false]
     obtain ⟨p,au,bj,bi⟩:=ay;obtain ⟨q,bh,bg,bf⟩:=az;have o:(p,q) ∈ pairs:=by
      simp only [pairs,O7,E3,List.mem_flatMap,mem_map,List.mem_filter,List.mem_range,
       and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨au,bj,bi⟩,q,⟨bh,bg,bf⟩,rfl⟩
     exact List.length_pos_of_mem o
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt ai) (by decide)
    omega
  . rfl
 have bk:t9 m60 guard binit K l=true:=by
  unfold t9;simp only [bl,Bool.not_false,Bool.true_and,and_eq_true,Nat.ble_eq,Nat.beq_eq,h8];refine ⟨⟨⟨ad,ar⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:beq l.length (K+1)
    . simp only [Bool.not_false];exact A4 k f htr'
    . simp only [Bool.not_true];exact y4 k v f htr' j (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact O0 k v f htr' j h
    . rfl
 have ah:F0 M req l=true:=by
  simp only [F0,List.all_eq_true,h8,List.contains_iff_mem];intro r hr;have hrS:=ax r hr;rw [<- af] at hrS;exact List.mem_toFinset.mp hrS
 have ac:l ∈ inpw.sublists.filter (fun l=>F0 M req l&&t9 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨aj,by simp [ah,bk]⟩
 exact am l ac zs j hpor'
theorem Og {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List I}
  {A:List ℕ}
  (ae:u9 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (ac:t9 m60 guard binit K inpw=true ->
   !j3 M target ngoal m60 guard K true 0 (sub binit (f1 inpw)) inpw=true) :
  U M A K A:=by
 unfold u9 at ae;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h8,p9,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at ae
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a2,k⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=ae
 have aw:target≠0:=fun he=>by simp [he] at ht0_b
 have av:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=q5 M target (List.range i0)
 have i:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=P8 M target (List.range i0)
 have j:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j2 (e4 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (j7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z,ao⟩,htp1⟩,am⟩,_⟩:=hL_chk p hp;have t:target&&&p.1=f9&&&p.1:=by
   rw [k,Nat.and_assoc,Nat.and_comm M p.1,z]
  refine ⟨z,?_,?_,am,?_⟩
  . rw [t];intro he;simp [he] at ao
  . rw [t];intro he;simp [he] at htp1
  . rw [t];exact hL p hp
 have o:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S m ag ap v;rw [<- k] at v
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have ak:l=inpw:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,s,y⟩:=mem_map.mp (hsub_inpw w hw);have hru:=ap u s;rw [y] at hru;exact decide_eq_true hru
 have f:∀ w ∈ inpw,d7 M pairs lanes w:=fun w hw=>J6 (hwf_inpw w hw);have aj:(inpw.map I.tt).toFinset=S:=by
  rw [<- ak]
  ext x;simp only [l,List.mem_toFinset,mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,b0⟩,rfl⟩;exact b0
  . intro au
    have hx_av:=ag au;simp only [j7,Finset.mem_filter,List.mem_toFinset,mem_map] at hx_av
    rcases hx_av with ⟨⟨u,s,rfl⟩,ay,ax⟩
    rcases hcov_inpw u s with (h0 | h1) | r
    . exact absurd h0 ay
    . exact absurd h1 ax
    . obtain ⟨w,ai,ad⟩:=mem_map.mp r
      exact ⟨w,⟨ai,ad.symm ▸ au⟩,ad⟩
 have hpor':l8 (e4 M) (f4 M) target 1 0 zs (inpw.map I.tt).toFinset:=aj ▸ v;have htr':=m3 hpor';have ab:inpw.length<=K+1:=by
  have:=m7 htr'
  rw [List.toFinset_card_of_nodup hnd_inpw,List.length_map] at this;omega
 have hbi:=I7 K lanes (by omega)
  (fun p hp=>⟨(o p hp).1,by have:=(o p hp).2;omega⟩)
 have hsc:=E5 f (by omega)
 have hsub_bi:=k5 lanes.length (j6 K lanes) (f1 inpw) hbi.1 hsc.1 (fun idx e=>by
  have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=o _ r
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have a1:p0 (fun M'=>j7 M' A) lanes K 1 (binit - f1 inpw) inpw:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=j _ r;have hlb:=o _ r;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,j7 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;obtain ⟨u,s,y⟩:=mem_map.mp (hsub_inpw w hw);have az:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- y,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [az]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,s,rfl⟩),h0,h1⟩))
 have al:(binit - f1 inpw)&&&guard=guard:=by
  rw [hguard];exact A5 (avM_fn:=fun M'=>j7 M' A) j hnd_inpw f a1 htr' m
 have bf:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=A4 i f htr';rw [hl,x0] at h1;have af:0 < pairs.length:=by
     have aq:∃ b < i0,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply aw;apply Nat.eq_of_testBit_eq;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i0
      . by_cases aa:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' aa)
        . have an:M.testBit b=false:=Bool.eq_false_iff.mpr aa
          rw [k,Nat.testBit_land,an,Bool.and_false]
      . have aa:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) a2
         rw [Nat.testBit_land,w7] at this;simp [hb'] at this;exact this
        rw [k,Nat.testBit_land,aa,Bool.and_false]
     have ar:∃ b < i0,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply av;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < i0
      . by_cases aa:M.testBit b=true
        . have b1:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (hall b hb' aa)
           . rfl
          rw [b1,aa]
        . have an:M.testBit b=false:=Bool.eq_false_iff.mpr aa
          rw [k,Nat.testBit_land,an,Bool.and_false]
      . have aa:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) a2
         rw [Nat.testBit_land,w7] at this;simp [hb'] at this;exact this
        rw [k,Nat.testBit_land,aa,Bool.and_false]
     obtain ⟨p,am,bd,bc⟩:=aq;obtain ⟨q,bb,ba,b2⟩:=ar;have r:(p,q) ∈ pairs:=by
      simp only [pairs,O7,E3,List.mem_flatMap,mem_map,List.mem_filter,List.mem_range,
       and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨am,bd,bc⟩,q,⟨bb,ba,b2⟩,rfl⟩
     exact List.length_pos_of_mem r
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt af) (by decide)
    omega
  . rfl
 have be:t9 m60 guard binit K inpw=true:=by
  unfold t9;simp only [bf,Bool.not_false,Bool.true_and,and_eq_true,Nat.ble_eq,Nat.beq_eq,h8];refine ⟨⟨⟨ab,al⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:beq inpw.length (K+1)
    . simp only [Bool.not_false];exact A4 i f htr'
    . simp only [Bool.not_true];exact y4 i hnd_inpw f htr' m (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact O0 i hnd_inpw f htr' m h
    . rfl
 have h1:=Z6 (avM_fn:=fun M'=>j7 M' A) aw av i j K true 0
  (binit - f1 inpw) zs inpw hnd_inpw f a1 hpor' m
 rw [<- hngoal,<- hm60,<- hguard] at h1;have h2:=ac be;change !j3 M target ngoal m60 guard K true 0 (binit - f1 inpw) inpw=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem D1 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (f:d9 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (e:([⟨0,sub binit (f1 (k6 M target lanes A)),k6 M target lanes A⟩]:List h7).all
   (fun s=>!j3 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  U M A K A :=
 Og (P3 f) hL (fun _=>by simpa using e)
theorem Oj {K m:ℕ}
  (f:a3.all (fun x=>(land x c4==x)&&(x != 0)&&(x != c4))=true)
  (h:U c4 (B m) K (B m)) (zs:List ℕ) (hk:zs.length<=K) :
  ¬ l8 (e4 c4) (f4 c4) f9 1 0 zs (B m).toFinset:=by
 have e {x:ℕ} (hx:x ∈ B m):x&&&c4=x/\x≠0/\x≠c4:=by
  have hp:=List.all_eq_true.mp f x (J1 a3 m x hx);simpa [and_eq_true,h8,and_assoc] using hp
 have ht:f9&&&c4=f9:=D4.2.2;rw [<- ht];apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx;have hp:=e hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(e hx).1];exact List.mem_toFinset.mpr hx
theorem d0 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':V M A' k):V M A k:=On h h'
theorem b7 (am:ℕ) {M k:ℕ} (h:d4 M k):V M (B am) k:=Nv am h
theorem c9 {M k:ℕ} (h:d4 M k):V M a3 k:=h
theorem e0 {M k:ℕ} (h:V M a3 k):d4 M k:=h
theorem c8 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:U M A' K req) (h2:U M A K (w::req)):U M A K req:=Pu w hA h1 h2
theorem c7 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:U M A K req'):U M A K req:=Ox e h
theorem m1 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:V M A K):U M A K req:=Nq req h
theorem j0 {M K:ℕ} {A:List ℕ} (h:U M A K []):V M A K:=N5 h
theorem N {a b:Bool} (h:(a&&b)=true):a=true:=(and_eq_true a b ▸ h).1
theorem O {a b:Bool} (h:(a&&b)=true):b=true:=(and_eq_true a b ▸ h).2
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=N (N (N h))
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=O (N (N h))
theorem E {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=O (N h)
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=O h
def K3 (M:ℕ) (A:List ℕ):List ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma X2 {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ K3 M A<->x ∈ j7 M A:=by
 simp only [K3,j7,List.mem_filter,mem_map,Finset.mem_filter,List.mem_toFinset,
  and_eq_true,Bool.not_eq_true',Nat.beq_eq,h8]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def Y (n:ℕ):List (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Y (n/4096)
def X (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool:=beq (l3 xs M) M'&&beq (l3 xs (land f9 M)) (land f9 M')&&(K3 M A).all (fun x=>(K3 M' A').contains (l3 xs x))
theorem Z {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:X xs M M' A A'=true)
  (h:V M' A' k):V M A k:=by
 unfold X at e;simp only [and_eq_true,Nat.beq_eq,h8,List.all_eq_true,List.contains_iff_mem] at e;obtain ⟨⟨hM,hT⟩,h12⟩:=e;intro hb;have hb':=Of xs M (f9&&&M) k 1 (j7 M A) hb;rw [hM,hT] at hb';apply h;apply A6 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact X2.mp (h12 x (X2.mpr hx))
lemma P1:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(x4 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [List.nodup_cons] at e;unfold x4;split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun f=>e.1 (J1 xs (m/2) x f),P1 xs (m/2) e.2⟩
  . exact P1 xs (m/2) e.2
def f7 (M_sub K_sub K:ℕ) (A:List ℕ):Bool:=beq (land M_sub c4) M_sub&&!beq (land f9 M_sub) 0&&!beq (land f9 M_sub) M_sub&&ble K ((A.filter (fun u=>f2 M_sub u)).length+K_sub)
theorem g3 {M_sub K_sub K m:ℕ}
  (r:a3.all (fun x=>(land x c4==x)&&(x != 0)&&(x != c4))=true)
  (a2:a3.Nodup)
  (e:f7 M_sub K_sub K (B m)=true)
  (hL:V M_sub (B m) K_sub) :
  U c4 (B m) K (B m):=by
 unfold f7 at e;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h8] at e;obtain ⟨⟨⟨n,q⟩,ht1_b⟩,hlen_ge⟩:=e;have a1:f9&&&M_sub≠0:=fun h=>by simp [h] at q
 have z:f9&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:f9&&&c4=f9:=D4.2.2;have j {x:ℕ} (hx:x ∈ B m):x&&&c4=x/\x≠0/\x≠c4:=by
  have hp:=List.all_eq_true.mp r x (J1 a3 m x hx);simpa [and_eq_true,h8,and_assoc] using hp
 intro zs S hzs_le l y o;rw [ht] at o;have v:S=(B m).toFinset:=by
  ext x
  constructor
  . intro hx
    have hav:=l hx;simp only [j7,Finset.mem_filter,List.mem_toFinset,mem_map] at hav
    rcases hav with ⟨⟨u,hu,rfl⟩,_,_⟩
    rw [(j hu).1];exact List.mem_toFinset.mpr hu
  . intro hx
    have hu:=List.mem_toFinset.mp hx;have hr:=y x hu
    rwa [(j hu).1] at hr
 subst v;have htr:=m3 o;have k:∀ t ∈ (B m).toFinset,i8 M_sub (j7 M_sub (B m)) (t&&&M_sub):=by
  intro t p;have hu:=List.mem_toFinset.mp p
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,aa⟩:=X3 n a1 z zs 1 (B m).toFinset (j7 M_sub (B m)) htr k;have s:(B m).Nodup:=P1 a3 m a2;have i:((B m).toFinset.filter (fun w=>f2 M_sub w=true)) =
   ((B m).filter (fun w=>f2 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>f2 M_sub w=true)).card =
   ((B m).filter (fun w=>f2 M_sub w)).length:=by
  rw [i,List.toFinset_card_of_nodup (s.filter _)]
 have f:mc<=K_sub:=by omega
 exact hL (J3 aa f (le_refl 1))
def A7 (f e K:ℕ) (h:List ℕ) (M:ℕ) :
  List I->List ℕ->ℕ->ℕ->ℕ->List I->List h7
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List h7) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List h7) [] [⟨0,pz,l⟩]
      (Bool.rec
       (Bool.rec true (p3 f l) (beq len K))
       (beq (c6 false l) f)
       (beq len (K+1))))
    (!acc.isEmpty&&beq cut1 f)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List h7) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List h7)
       (Bool.rec (motive:=fun _=>List h7) []
        (A7 f e K h M ws sufsTl len pz cut1 acc)
        (beq (lor cut1 suf) f))
       []
       (h.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List h7) []
       (I0 (sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List h7) []
         (I0 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List h7) []
           (A7 f e K h M ws sufsTl (succ len) pz' cut1' (w::acc))
           (beq (lor cut1' suf) f))
         (beq (land pz' e) e))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def r7 (j f h K:ℕ) (i:List ℕ) (M:ℕ) (e:List I):List h7:=A7 j f K i M e (B5 true e) 0 h 0 []
lemma Qs (l1 l2:List I):f1 (l1++l2)=f1 l1+f1 l2:=by
 induction l1 with
 | nil=>simp [f1]
 | cons w ws ih=>change w.c+f1 (ws++l2)=(w.c+f1 ws)+f1 l2;omega
lemma Ra {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:I}
  (hw:d7 M pairs lanes w) (r:ℕ) (hr:pairs.length<=r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,q2,q1];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma N7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List I} (e:∀ w ∈ ws,d7 M pairs lanes w) (r:ℕ) (hr:pairs.length<=r) :
  (c6 d ws).testBit r=false:=by
 rw [k7];simp only [List.any_eq_false];intro w hw;have h1:=Ra (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(e w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma X5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List I} (f:∀ w ∈ ws,d7 M pairs lanes w) (h:c6 false ws=2^pairs.length - 1) :
  c6 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,k7,List.any_eq_true] at hf;obtain ⟨w,hw,e⟩:=hf;rw [k7,List.any_eq_true];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,Nat.testBit_land,and_eq_true] at e;exact e.2
 . have i:pairs.length<=r:=by omega
   rw [N7 f r i,Nat.testBit_two_pow_sub_one];simp [hr]
lemma X0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List I} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d7 M pairs lanes w) (f:∀ w ∈ ws,d7 M pairs lanes w)
  (e:c6 true (l1++l2)=2^pairs.length - 1) :
  lor (c6 true l1) (c6 true ws)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;change ((c6 true l1)|||(c6 true ws)).testBit r=_;rw [Nat.testBit_lor]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,w6,Nat.testBit_lor,or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [k7,List.any_eq_true] at h2
     obtain ⟨w,hw,l⟩:=h2;have k:(c6 true ws).testBit r=true:=by
      rw [k7,List.any_eq_true];exact ⟨w,i.subset hw,l⟩
     rw [k,Bool.or_true]
 . have j:pairs.length<=r:=by omega
   rw [N7 h r j,N7 f r j,Nat.testBit_two_pow_sub_one];simp [hr]
lemma Ot {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K<=15) (f:∀ p ∈ lanes,1<=p.2/\p.2<=16+K)
  {p q:List I} (h:∀ w ∈ p,d7 M pairs lanes w) (j:∀ w ∈ q,d7 M pairs lanes w)
  (l:(p++q).length<=K+1)
  (hg:(j6 K lanes - f1 (p++q))&&&f0 lanes.length=f0 lanes.length) :
  (j6 K lanes - f1 p)&&&f0 lanes.length=f0 lanes.length:=by
 have hbi:=I7 K lanes (by omega)
  (fun r hr=>⟨(f r hr).1,by have:=(f r hr).2;omega⟩)
 have i:∀ w ∈ p++q,d7 M pairs lanes w:=fun w hw=>by
  rcases mem_append.mp hw with hp | hq
  . exact h w hp
  . exact j w hq
 have hsc_pq:=E5 i (by omega)
 have hsc_p:=E5 h (by simp at l;omega)
 have hsub_pq:=k5 lanes.length (j6 K lanes) (f1 (p++q)) hbi.1 hsc_pq.1 (fun idx e=>by
  have k:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ k
  rw [hbi.2 idx e,(hsc_pq.2 idx e).1];have:=(hsc_pq.2 idx e).2;omega)
 have hsub_p:=k5 lanes.length (j6 K lanes) (f1 p) hbi.1 hsc_p.1 (fun idx e=>by
  have k:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ k
  rw [hbi.2 idx e,(hsc_p.2 idx e).1];have:=(hsc_p.2 idx e).2;simp at l;omega)
 rw [r3 lanes.length _ hsub_pq.1] at hg;rw [r3 lanes.length _ hsub_p.1];intro idx e;have h1:=hg idx e;rw [hsub_pq.2 idx e,(hsc_pq.2 idx e).1] at h1;rw [hsub_p.2 idx e,(hsc_p.2 idx e).1];have hle_sl:g7 p idx<=g7 (p++q) idx:=by
  clear h1 hsub_pq hsub_p hsc_pq hsc_p hbi hg i h j l
  induction p with
  | nil=>simp [g7]
  | cons w ws ih=>simp only [List.cons_append,g7];exact Nat.add_le_add_left ih _
 omega
lemma X1 {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {ao:List ℕ}
  (aq:K<=15) (ag:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws acc l2:List I),
   l2.Sublist ws ->
   ((acc.reverse++ws).map I.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,d7 M pairs lanes w) ->
   F0 M ao (acc.reverse++l2)=true ->
   t9 (2^pairs.length - 1) (f0 lanes.length) (j6 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,j6 K lanes - f1 (acc.reverse++l2),acc.reverse++l2⟩:h7) ∈
    A7 (2^pairs.length - 1) (f0 lanes.length) K ao M ws (B5 true ws)
     acc.length (j6 K lanes - f1 acc.reverse) (c6 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 e _ n _ z
  cases e
  simp only [List.append_nil] at n z ⊢;unfold t9 at z;simp only [and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,h8] at z;obtain ⟨⟨⟨⟨au,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=z;have v:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at au
   | cons _ _=>rfl
  have an:c6 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact X5 n hnc
  unfold A7;have af:(!acc.isEmpty&&beq (c6 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [v,an]
  have ae:Bool.rec
    (Bool.rec true (p3 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
    (beq (c6 false acc.reverse) (2^pairs.length - 1))
    (beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [d8,false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [d8,↓reduceIte]
       have ap:acc.length=K:=Nat.beq_eq.mp h2;simp [ap] at hdj;exact hdj
   . simp only [d8,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [af];change (⟨0,j6 K lanes - f1 acc.reverse,acc.reverse⟩:h7) ∈
   Bool.rec (motive:=fun _=>List h7) [] [⟨0,j6 K lanes - f1 acc.reverse,acc.reverse⟩]
    (Bool.rec
     (Bool.rec true (p3 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
     (beq (c6 false acc.reverse) (2^pairs.length - 1))
     (beq acc.length (K+1)))
  rw [ae];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 e a1 n a2 z;have f:∀ x ∈ acc.reverse,d7 M pairs lanes x:=fun x hx=>n x (List.mem_append_left _ hx);have ai:d7 M pairs lanes w:=n w (List.mem_append_right _ (List.mem_cons_self));have i:∀ x ∈ ws,d7 M pairs lanes x:=fun x hx=>n x (List.mem_append_right _ (List.mem_cons_of_mem _ hx));have aj:∀ x ∈ acc.reverse++l2,d7 M pairs lanes x:=fun x hx=>by
   rcases mem_append.mp hx with ha | hl
   . exact f x ha
   . exact n x (List.mem_append_right _ (e.subset hl))
  have hok_u:=z;unfold t9 at hok_u;simp only [and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,h8] at hok_u;have h:c6 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact X5 aj hnc
  rw [Qq true (w::ws)];unfold A7;simp only [mem_append]
  cases e with
  | cons _ hsub' =>
   left;have q:ao.any (fun r=>beq (land r M) w.tt)=false:=by
    cases hr_any:ao.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso
      obtain ⟨r,ak,al⟩:=List.any_eq_true.mp hr_any;have hreq_all:=List.all_eq_true.mp a2 r ak;rw [List.contains_iff_mem] at hreq_all;have aa:land r M=w.tt:=Nat.beq_eq.mp al;rw [aa] at hreq_all;rw [List.map_append,List.nodup_append] at a1;obtain ⟨hnd1,ah,am⟩:=a1;rw [List.map_cons,List.nodup_cons] at ah;rw [List.map_append,mem_append] at hreq_all
      rcases hreq_all with u | y
      . exact am w.tt u w.tt (List.mem_cons_self) rfl
      . exact ah.1 ((List.Sublist.map I.tt hsub').subset y)
   have j:lor (c6 true acc.reverse) (c6 true ws)=2^pairs.length - 1 :=
    X0 hsub' f i h
   simp only [q,j,Nat.beq_refl,d8,false_eq_true,↓reduceIte];have hnd':((acc.reverse++ws).map I.tt).Nodup:=by
    have o:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact a1.sublist (o.map I.tt)
   have hwf':∀ x ∈ acc.reverse++ws,d7 M pairs lanes x:=fun x hx=>by
    rcases mem_append.mp hx with ha | ar
    . exact f x ha
    . exact i x ar
   exact ih acc l2 hsub' hnd' hwf' a2 z
  | cons_cons _ hsub' =>
   rename_i l2';right;have m:ble (succ acc.length) (K+1)=true:=by
    apply Nat.ble_eq.mpr;have hl:=hok_u.1.1.1.2;simp only [length_append,List.length_reverse,length_cons] at hl;omega
   have l:(w::acc).reverse++l2'=acc.reverse++(w::l2'):=by simp
   have ac:f1 (w::acc).reverse=f1 acc.reverse+w.c:=by
    rw [List.reverse_cons,Qs];change f1 acc.reverse+(w.c+0)=_;omega
   have ad:sub (j6 K lanes - f1 acc.reverse) w.c =
     j6 K lanes - f1 (w::acc).reverse:=by
    rw [ac];exact Nat.sub_sub _ _ _
   have k:∀ x ∈ (w::acc).reverse,d7 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact f x ha
    . exact ai
   have hwf_l2':∀ x ∈ l2',d7 M pairs lanes x:=fun x hx=>i x (hsub'.subset hx);have s:(j6 K lanes - f1 (w::acc).reverse)&&&f0 lanes.length =
     f0 lanes.length:=by
    apply Ot aq ag k hwf_l2'
    . rw [l];exact hok_u.1.1.1.2
    . rw [l];exact hok_u.1.1.2
   have t:lor (c6 true acc.reverse) w.s1=c6 true (w::acc).reverse:=by
    rw [List.reverse_cons,w6];change (c6 true acc.reverse)|||w.s1=(c6 true acc.reverse)|||(w.s1|||0);simp
   have j:lor (c6 true (w::acc).reverse) (c6 true ws)=2^pairs.length - 1:=by
    apply X0 hsub' k i;rw [l];exact h
   simp only [m,d8,↓reduceIte,x7,ad,h8,s,Nat.beq_refl,t,j];have hnd':(((w::acc).reverse++ws).map I.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using a1
   have hwf':∀ x ∈ (w::acc).reverse++ws,d7 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using n
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [l];exact a2) (by rw [l];exact z)
   simpa [l] using hres
theorem Pm {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List I}
  {A req:List ℕ}
  (t:u9 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (ab:(r7 m60 guard binit K req M inpw).all
   (fun s=>!j3 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  U M A K req:=by
 have hchk0:=t;unfold u9 at t;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h8,p9,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at t
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ae⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,k⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=t
 have ak:target≠0:=fun he=>by simp [he] at ht0_b
 have aj:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=q5 M target (List.range i0)
 have a2:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=P8 M target (List.range i0)
 have i:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j2 (e4 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (j7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨o,ag⟩,htp1⟩,al⟩,_⟩:=k p hp;have j:target&&&p.1=f9&&&p.1:=by
   rw [ae,Nat.and_assoc,Nat.and_comm M p.1,o]
  refine ⟨o,?_,?_,al,?_⟩
  . rw [j];intro he;simp [he] at ag
  . rw [j];intro he;simp [he] at htp1
  . rw [j];exact hL p hp
 have f:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(k p hp).1.2,(k p hp).2⟩;have n:∀ w ∈ inpw,d7 M pairs lanes w:=fun w hw=>J6 (hwf_inpw w hw);apply Ae hchk0 hL;intro l hl zs z hpor';obtain ⟨m,v⟩:=List.mem_filter.mp hl;have h:l.Sublist inpw:=List.mem_sublists.mp m;obtain ⟨a1,af⟩:=and_eq_true _ _ ▸ v;have q:(⟨0,binit - f1 l,l⟩:h7) ∈ r7 m60 guard binit K req M inpw:=by
  unfold r7;rw [hm60,hguard,hbinit];have h1:=X1 hK15 f inpw [] l h
   (by simpa using hnd_inpw) (by simpa using n)
   (by simpa using a1) (by simpa [hm60,hguard,hbinit] using af)
  simpa [f1,c6] using h1
 have x:∀ w ∈ l,d7 M pairs lanes w:=fun w hw=>n w (h.subset hw);have y:(l.map I.tt).Nodup:=hnd_inpw.sublist (h.map I.tt);have htr':=m3 hpor';have hcard_l:l.length<=K+1:=by
  have:=m7 htr'
  rw [List.toFinset_card_of_nodup y,List.length_map] at this;omega
 have hbi:=I7 K lanes (by omega)
  (fun p hp=>⟨(f p hp).1,by have:=(f p hp).2;omega⟩)
 have hsc:=E5 x (by omega)
 have hsub_bi:=k5 lanes.length (j6 K lanes) (f1 l) hbi.1 hsc.1 (fun idx e=>by
  have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ r
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have aa:p0 (fun M'=>j7 M' A) lanes K 1 (binit - f1 l) l:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=i _ r;have hlb:=f _ r;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,j7 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;obtain ⟨u,ac,ad⟩:=mem_map.mp (hsub_inpw w (h.subset hw));have ah:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- ad,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [ah]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,ac,rfl⟩),h0,h1⟩))
 have h1:=Z6 (avM_fn:=fun M'=>j7 M' A) ak aj a2 i K true 0
  (binit - f1 l) zs l y x aa hpor' z
 rw [<- hngoal,<- hm60,<- hguard] at h1;have h2:=List.all_eq_true.mp ab ⟨0,binit - f1 l,l⟩ q;change !j3 M target ngoal m60 guard K true 0 (binit - f1 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem c0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (f:d9 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (e:(r7 m60 guard binit K req M (k6 M target lanes A)).all
   (fun s=>!j3 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  U M A K req :=
 Pm (P3 f) hL e
theorem e7 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (f:d9 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (e:(r7 m60 guard binit K [] M (k6 M target lanes A)).all
   (fun s=>!j3 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  V M A K :=
 N5 (c0 f hL e)
theorem u8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (f:d9 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,d4 p.1 (p.2 - 1))
  (e:(r7 m60 guard binit K [] M (k6 M target lanes a3)).all
   (fun s=>!j3 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  d4 M K :=
 Z3 (e7 f (fun p hp=>Oy (hL p hp)) e)
noncomputable abbrev z4 (cell target ngoal m60 guard k:ℕ) (s:h7):Bool :=
 !j3 cell target ngoal m60 guard k true s.ls s.pz s.ws
noncomputable abbrev Ax (cell target ngoal m60 guard k:ℕ) (q:Bool×h7):Bool :=
 !j3 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
noncomputable abbrev a6 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (r7 M60 GD BI K req M (k6 M T L A)).all (z4 M T NG M60 GD K)
theorem Qn {K m60 ngoal:ℕ} {n:List ℕ}
  (v:d9 c4 f9 ngoal m60 0 0 K []=true)
  (q:a3.all (fun x=>(land x c4==x)&&(x != 0)&&(x != c4))=true)
  (u:(r7 m60 0 0 K [] c4 (k6 c4 f9 [] a3)).all
   (fun s=>n.any (fun m=>s.ws.map I.tt==B m))=true)
  (t:∀ m ∈ n,U c4 (B m) K (B m)) :
  d4 c4 K:=by
 have hchkA:=P3 (A:=a3) v;have hchk0:=hchkA;unfold u9 at hchkA;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h8,p9,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=q5 c4 f9 (List.range i0)
 have j:∀ w ∈ k6 c4 f9 [] a3,d7 c4 pairs [] w :=
  fun w hw=>J6 (hwf_inpw w hw)
 apply Z3;apply N5;apply Ae hchk0 a4;intro l hl zs hz hp;obtain ⟨f,k⟩:=List.mem_filter.mp hl;have p:l.Sublist (k6 c4 f9 [] a3):=List.mem_sublists.mp f;obtain ⟨o,r⟩:=and_eq_true _ _ ▸ k;have i:(⟨0,0 - f1 l,l⟩:h7) ∈
   r7 m60 0 0 K [] c4 (k6 c4 f9 [] a3):=by
  unfold r7;have h1:=X1 (lanes:=[]) hK15 (fun _ h=>by cases h)
   (k6 c4 f9 [] a3) [] l p
   (by simpa using hnd_inpw) (by simpa using j)
   (by simpa using o) (by simpa [hm60,f0,j6] using r)
  rw [hm60];simpa [f1,c6,f0,j6] using h1
 have h:=List.all_eq_true.mp u ⟨0,0 - f1 l,l⟩ i;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Oj q (t m hm) zs hz hp
abbrev aF (x:ℕ):=X (Y x)
abbrev aN:=17452565520
abbrev bL:=4363141380
abbrev bR:=8726282760
abbrev dh:=34905131040
abbrev dm:=67645734912
abbrev dn:=1090785345
abbrev dp:=2181570690
abbrev dq:=0x7fffffffffffffff
abbrev dr:=0x7ffffffffffffffffffffffff
abbrev ds:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev dt:=16515072
abbrev du:=0xfffffffffffffffffffffffffffffffffffffff
abbrev dv:=41876093415
abbrev dw:=63366475835
abbrev dx:=258048
abbrev dy:=67662508095
abbrev dz:=0x7fffffffffffffffffffffffffffffffffff
abbrev ea:=24702185495
abbrev eb:=31146235741
abbrev ec:=30534649628
abbrev ed:=0xffffffffffffffff
abbrev ee:=0xfffffffffffffffffffffffff
abbrev ef:=33806219231
abbrev eg:=0xfffffffffffffff
abbrev eh:=64440487740
abbrev ei:=31625172829
abbrev ej:=31625054045
abbrev ek:=31146235712
abbrev el:=66521915261
abbrev em:=64440483900
abbrev en:=48318569325
abbrev eo:=0x820820820
abbrev ep:=0x7ffffffff
abbrev er:=65514491965
abbrev es:=57996435510
abbrev et:=0xffffffffffffffffffffffff
abbrev eu:=0xffffffffffffff
abbrev ev:=59070443575
abbrev ew:=56908537205
abbrev ex:=42530402343
abbrev ey:=40802347392
abbrev ez:=31632773120
abbrev fa:=31138633565
abbrev fb:=14377014
abbrev fc:=59070443520
abbrev fd:=46171077355
abbrev fe:=25087968704
abbrev ff:=23628087318
abbrev fg:=0xfffffffff
abbrev fh:=0x820820
abbrev fj:=0x20820
abbrev fk:=39728601408
abbrev fl:=15978300
abbrev fm:=14380470
abbrev fo:=13312050
abbrev fp:=0x4805c14c558354250448c4cd5d150f58e5504865c74cb54950858a59559475971b71a8df8a18a0
abbrev fq:=41876093376
abbrev fr:=0x20820820
abbrev fs:=7516221447
abbrev ft:=52624433184
abbrev fu:=39728599077
abbrev fv:=37581107235
abbrev fw:=10742042651
abbrev fx:=0x820820820820820820820820820820820820
abbrev fy:=0x820820820820820
abbrev fz:=0x64b4c97c834a0466d78543d60d28da45c1583a209e10c
abbrev ga:=0x18160548378230428d71158f88e64b4c97c86d78548da
abbrev gb:=0x1802011c22432c428548c50d4ce54f5d05916126936546d575671769975c81f8e2
abbrev gc:=7516221888
abbrev gf:=30072225820
abbrev gg:=16106189775
abbrev gh:=0x820820820820820820820820
abbrev gi:=22900901184
abbrev gj:=62292467770
abbrev gk:=15323271515
abbrev gl:=63366475776
abbrev gm:=54774411315
abbrev gn:=52624449572
abbrev gp:=30072225792
abbrev gq:=15038058523
abbrev gr:=0x20820820820820
abbrev gu:=0x1801816053037824842cc60d75174f8ce5d01c664b6097c84ca7d27936978d58148167987d971d69b89a81c8a3821
abbrev gv:=53700403250
abbrev gw:=35433506980
abbrev gx:=31625172800
abbrev gy:=23991420288
abbrev gz:=14909496
abbrev ia:=13958644557
abbrev ib:=1006882620
abbrev ic:=58254
abbrev ie:=0xfffff
abbrev ig:=158118
abbrev ii:=48330362925
abbrev ij:=47244823296
abbrev ik:=37581109440
abbrev il:=32220241950
abbrev im:=23991420310
abbrev io:=22900987200
abbrev ip:=18255791620
abbrev iq:=15317635419
abbrev ir:=12890444121
abbrev it:=7516221895
abbrev iu:=7516193223
abbrev iv:=6442586435
abbrev iw:=16506942
abbrev ix:=13847860
abbrev iy:=469878556
abbrev iz:=0x20820820820
abbrev ja:=5768598
abbrev jb:=0x3017826031844853063477c864934a4cb40d88e70f5917928938146957d681771985a85d8e0
abbrev jc:=53396205220
abbrev jd:=50466061248
abbrev je:=41875933671
abbrev jf:=30534534940
abbrev jg:=30072227612
abbrev jh:=20406153235
abbrev ji:=18488583812
abbrev jj:=0x61074c64f71168d6ce19c2d81db29d21925a7a28de7e181f0041400430814965d24d5513
abbrev jk:=0xc510310248c4cd55158f5ce5104864c758b5095485ca5175155946dd71b71a8638a18a0
abbrev jl:=7456540
abbrev jm:=66521911296
abbrev jn:=64424755260
abbrev jo:=57982279734
abbrev jp:=41886314535
abbrev jq:=41876090919
abbrev jr:=40802347430
abbrev js:=32220241920
abbrev jt:=31146233856
abbrev ju:=23628088726
abbrev jv:=14176748365
abbrev jw:=5244180
abbrev jx:=0x8d78cb8dd7927867983500447d64ca1dc6626537c781480881a85584985b
abbrev jy:=0x7807c18c584388280440e28859471a
abbrev jz:=0x61074c64f7116cd68e75c7587a28de7e118a2c61c90041400434965d24d5
abbrev kc:=0x3004413453c33824042c75d37598df
abbrev kd:=419532800
abbrev ke:=183084
abbrev kf:=143395
abbrev kg:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev kh:=53687296050
abbrev kk:=53351632420
abbrev kl:=52345110528
abbrev km:=51550178852
abbrev kn:=48318569280
abbrev ko:=30534534912
abbrev kp:=22906406208
abbrev kq:=22548664341
abbrev kr:=22548579669
abbrev ks:=18455021060
abbrev kt:=18254225412
abbrev ku:=13962104832
abbrev kv:=13170282841
abbrev kx:=13170151769
abbrev ky:=12890308888
abbrev kz:=0x820820820820820820
abbrev la:=352322880
abbrev lc:=7633633735
abbrev ld:=7518056455
abbrev lf:=6447960083
abbrev lg:=5368709445
abbrev lh:=66588499968
abbrev li:=59056025655
abbrev lj:=52623917092
abbrev lk:=52622352420
abbrev ll:=52613434404
abbrev lm:=51548610596
abbrev ln:=50466061295
abbrev lp:=47256354816
abbrev lq:=45097328640
abbrev lr:=36071039012
abbrev lu:=35433491104
abbrev lv:=31625170944
abbrev lw:=30534649600
abbrev lx:=30534647808
abbrev ly:=30072112924
abbrev lz:=30072111132
abbrev ma:=28998217728
abbrev mb:=28353601536
abbrev md:=24696063447
abbrev me:=23622320150
abbrev mf:=18457116672
abbrev mg:=18354799744
abbrev mh:=16106188815
abbrev mi:=14176801600
abbrev mj:=13175656448
abbrev ml:=12890574873
abbrev mm:=12888096768
abbrev mo:=12888047628
abbrev mq:=11811205824
abbrev mr:=10737586251
abbrev ms:=0x70088128558340268c80d21150f7468c75c96d2853799
abbrev mt:=0x1817824833046057c84c934a64b88e58f7118546d78da
abbrev mu:=604129536
abbrev mv:=477218588
abbrev mw:=15974460
abbrev mx:=13578291
abbrev my:=0x7807c18828438048c56066477086c968a74b40e594
abbrev mz:=0x29018c20f2d11cd24e69b8215844805035c54c1542
abbrev nd:=0xc01013cc40d2462878528938d77958147d66d8719
abbrev nf:=0x8510348c4cd51158f5ce55020b28969d71b8238a1
abbrev ng:=9006244
abbrev nh:=7518027783
abbrev ni:=6733168960
abbrev nj:=6459363331
abbrev nl:=6448091155
abbrev nm:=6447824914
abbrev nn:=4295102801
abbrev np:=216372
abbrev nq:=0xffffffff
abbrev nr:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev nt:=66588500030
abbrev nv:=65431392000
abbrev nx:=57982283190
abbrev ny:=55848419380
abbrev nz:=54774411264
abbrev oa:=49392315310
abbrev ob:=41886314496
abbrev oc:=37581107200
abbrev od:=35433499172
abbrev oe:=32715694110
abbrev og:=30072111104
abbrev oh:=30064771100
abbrev oi:=29444124672
abbrev oj:=25082033623
abbrev ol:=25081939392
abbrev oo:=23997186048
abbrev oq:=21810462720
abbrev os:=19629342738
abbrev ot:=18454939140
abbrev ou:=18255791616
abbrev ov:=172074
abbrev ow:=15175737
abbrev ox:=14159286
abbrev oy:=13170114905
abbrev oz:=12890444096
abbrev pa:=12885070153
abbrev pb:=0x8e8927a288e48e38e39659259a69a69a69a6
abbrev pc:=5858710
abbrev pd:=469763868
abbrev pe:=3727374
abbrev pf:=0xc12473cd5536d985f
abbrev pg:=7633633728
abbrev ph:=116508
abbrev pk:=7341852
abbrev pl:=5374226
abbrev pm:=14913080
abbrev pn:=13844532
abbrev po:=10571300
abbrev pp:=10117158
abbrev pt:=0x5c548058438d50109320769981f543
abbrev pu:=153920
abbrev pv:=65447116860
abbrev pw:=64440238080
abbrev px:=59978776055
abbrev py:=54774414579
abbrev qa:=51550175268
abbrev qb:=49404370990
abbrev qc:=40812306432
abbrev qd:=40349356032
abbrev qe:=38654855424
abbrev qf:=35433507456
abbrev qg:=35433506944
abbrev qh:=33814345695
abbrev qi:=33294250015
abbrev qj:=31632774976
abbrev qk:=31146116957
abbrev ql:=31138633536
abbrev qm:=30534533148
abbrev qn:=27924209664
abbrev qo:=27262977625
abbrev qp:=25082033600
abbrev qq:=23991509014
abbrev qr:=23991418902
abbrev qs:=23628177430
abbrev qt:=23622321558
abbrev qu:=20719862976
abbrev qv:=20401172499
abbrev qw:=18320802816
abbrev qx:=18320720896
abbrev qy:=17381279236
abbrev qz:=15036112910
abbrev qA:=15032553792
abbrev qB:=15032422731
abbrev qC:=13962051584
abbrev qD:=13153370392
abbrev qE:=12890308632
abbrev qF:=9003044
abbrev qG:=5407000
abbrev qH:=5373970
abbrev qI:=0x3ffff
abbrev qJ:=7516193216
abbrev qK:=6447693842
abbrev qL:=6442586432
abbrev qM:=6442451267
abbrev qN:=62415
abbrev qO:=5368729920
abbrev qP:=4580184384
abbrev qQ:=3271557123
abbrev qR:=141474
abbrev qS:=13315250
abbrev qT:=1073767044
abbrev qU:=1023663997
abbrev qV:=0x8a28a49639679e79259a59e2
abbrev qW:=0x228a28a2
abbrev qX:=906194304
abbrev qY:=738283044
abbrev qZ:=503441310
abbrev ra:=385877463
abbrev rb:=0x8618a39a69a69639648a6
abbrev rc:=0x820820820820820820820
abbrev rd:=7454748
abbrev re:=7454720
abbrev rf:=6922266
abbrev rg:=B 4091
abbrev rh:=B 4094
abbrev ri:=B 4093
abbrev rj:=B 3967
abbrev rk:=B 4079
abbrev rl:=B 3839
abbrev rm:=B 3583
abbrev rn:=B 4087
abbrev ro:=B 2047
abbrev rp:=B 4063
abbrev rq:=B 4031
abbrev rr:=B 3807
abbrev rt:=B 2043
abbrev ru:=B 3071
abbrev rv:=B 3965
abbrev rx:=B 3551
abbrev ry:=B 3823
abbrev rz:=B 3055
abbrev rA:=B 3963
abbrev rB:=B 3579
abbrev rC:=B 3966
abbrev rD:=B 3835
abbrev rE:=B 3039
abbrev rF:=B 2046
abbrev rG:=B 2045
abbrev rH:=B 3837
abbrev rI:=B 3582
abbrev rJ:=B 3838
abbrev rK:=B 3070
abbrev rL:=B 3575
abbrev rM:=B 3067
abbrev rN:=B 4027
abbrev rO:=B 3959
abbrev rP:=B 4030
abbrev rQ:=B 3951
abbrev rR:=B 3069
abbrev rS:=B 4015
abbrev rT:=B 4029
abbrev rU:=B 2039
abbrev rV:=B 3935
abbrev rW:=B 3567
abbrev rX:=B 3581
abbrev rY:=B 4023
abbrev rZ:=B 3831
abbrev sc:=B 3063
abbrev sd:=B 2015
abbrev se:=[bL,bR,aN,dh]
abbrev sf:=[bL,aN]
abbrev sg:=[dn,bL,bR,aN]
abbrev sh:=[63,dx,dt,dm]
abbrev si:=[bL,bR,aN]
abbrev sj:=[dn,dp,bL,dh]
abbrev sk:=[63,dx,dt,dm,dn,dp,bR,dh]
abbrev sl:=[dp,bL,aN]
abbrev sn:=[4032,dx,dt,dm,dn,bL,bR]
abbrev so:=[dx,dt,dm]
abbrev sp:=[dt,dm]
abbrev sq:=[63,dx,dt,dm,dp,bR,dh]
abbrev sr:=[63,dx,dm,dn,dp,bL,dh]
abbrev ss:=[4032,dt,dm,dn,bL,bR]
abbrev su:=[4032,dx,dm]
abbrev sv:=[dx,dm,dn,dp,bL,dh]
abbrev sw:=[dt,dm,dn,bR,aN,dh]
abbrev sx:=[63,dx,dt,dm,bR,dh]
abbrev sy:=[dp,aN,dh]
abbrev sA:=[dn,bR,aN]
abbrev sB:=[dn,bL,bR]
abbrev sC:=[bL,bR]
abbrev sD:=[aN,dh]
abbrev sE:=[dt,dm,dn,bL,bR]
abbrev sF:=[dt,dm,bR,aN,dh]
abbrev sG:=[dp,bL,dh]
abbrev sH:=[dp,bL,bR,aN,dh]
abbrev sI:=[dm,dn,dp,bL,dh]
abbrev sJ:=[63,dx,dt,dm,bR]
abbrev sK:=[dp,bL,aN,dh]
abbrev sL:=[bL,dh]
abbrev sM:=[4032,dx]
abbrev sN:=[dt,dp,aN,dh]
abbrev sO:=[dt,dm,bR,aN]
abbrev sP:=[dn,dp,bL,bR]
abbrev sQ:=[dn,dp,bL,aN]
abbrev sR:=[dm,dn,bL,bR]
abbrev sS:=[bR,aN]
abbrev sT:=[dt,dm,aN]
abbrev sU:=[dp,bL,bR]
abbrev sV:=[dn,bR,dh]
abbrev sW:=[dn,bL,dh]
abbrev sX:=[bR,aN,dh]
abbrev sY:=[bL,aN,dh]
abbrev sZ:=[63,dt,dm]
abbrev s4:=[4032,dm]
lemma g1:a3.all (fun x=>(Nat.land x c4==x)&&(x != 0)&&(x != c4))=true:=by decide +kernel
lemma g4:a3.Nodup:=by decide +kernel
abbrev Nn:List (ℕ×ℕ):=[]
abbrev No:List (ℕ×ℕ):=[]
abbrev Ma:List (ℕ×ℕ):=[]
abbrev Mb:List (ℕ×ℕ):=[]
abbrev Mc:List (ℕ×ℕ):=[]
abbrev Md:List (ℕ×ℕ):=[]
abbrev Me:=[(56707203072,8),(40349204480,5),(22900899840,5),(14176800768,6),(qd,7),(lx,7)]
abbrev Mf:=[(fo,7)]
abbrev Cf:List (ℕ×ℕ):=[]
abbrev Mg:=[(ig,8),(np,8),(57982283136,8),(kh,6)]
abbrev Mh:List (ℕ×ℕ):=[]
abbrev Mi:List (ℕ×ℕ):=[]
abbrev Mm:List (ℕ×ℕ):=[]
abbrev Mj:=[(og,5),(qn,6)]
abbrev Mk:=[(ik,7),(qJ,5),(ey,6)]
abbrev Ml:=[(js,9),(53700403200,8),(64440483840,9),(60144222208,5)]
abbrev Mn:List (ℕ×ℕ):=[]
abbrev Mo:=[(qe,5)]
abbrev Mp:=[(jw,5)]
abbrev Mq:=[(oq,5),(la,5),(gi,7)]
abbrev Mr:=[(ov,5),(lq,5),(kh,8),(fo,8),(37590282275,9),(60144451640,9)]
abbrev Ms:=[(fc,11)]
abbrev Mt:List (ℕ×ℕ):=[]
abbrev Mu:=[(ff,8),(kq,8),(nh,8)]
abbrev Mv:=[(il,11)]
abbrev Bo:=[(ii,11)]
abbrev Bp:List (ℕ×ℕ):=[]
abbrev Ch:List (ℕ×ℕ):=[]
abbrev Ci:=[(qv,6)]
abbrev Bq:=[(ff,8),(lz,8),(gp,7),(og,5),(qz,8)]
abbrev Br:=[(ii,11)]
abbrev Bs:=[(gz,6)]
abbrev Bt:=[(jw,5)]
abbrev Bu:=[(la,5)]
abbrev Bv:=[(gi,8)]
abbrev Bw:=[(gi,8)]
abbrev Bx:=[(ow,7),(mo,5),(47256354860,9),(pw,6),(qC,5),(7720989,9),(61218459648,9),(mm,5),(gp,7)]
abbrev By:=[(oh,5)]
abbrev Bz:=[(qt,7),(me,5),(455,5),(kr,7)]
abbrev Ca:=[(gz,7),(mm,5),(jn,9),(lp,7),(gf,9),(re,5)]
abbrev Cb:=[(em,11)]
abbrev Cc:=[(oh,5),(mm,5),(mo,5),(lz,8),(gp,7),(og,5)]
abbrev Cd:=[(gf,10)]
abbrev Ce:=[(em,11)]
abbrev Cg:=[(pk,6),(rd,6),(ph,6)]
abbrev Cj:=[(ja,7),(jw,5),(me,5),(qt,7)]
abbrev Ck:=[(ff,8)]
abbrev Cl:=[(24696156183,9)]
abbrev Cm:=[(ff,8)]
abbrev Cn:=[(nh,8)]
abbrev Co:=[(me,5),(kq,6),(jh,8)]
abbrev Cp:=[(lq,5),(ov,5),(mq,7)]
abbrev Cq:=[(37581109475,9)]
abbrev Cr:=[(fv,7),(mq,7)]
abbrev Cs:=[(fv,8)]
abbrev Ct:=[(fv,7),(kf,5),(ik,6),(lq,5)]
abbrev Cu:=[(mo,5),(gf,9),(gp,7),(gz,6),(mw,8),(pw,6),(re,5),(qC,5),(mm,5),(7340060,5),(31138631709,8),(jt,9),(ii,10),(61218459705,10)]
abbrev Cv:=[(er,12)]
abbrev Cw:=[(fc,11)]
abbrev Cx:=[(fc,11)]
abbrev Cy:=[(ld,10)]
abbrev Cz:=[(ic,6)]
abbrev Da:List (ℕ×ℕ):=[]
abbrev Db:=[(iu,6)]
abbrev Dc:List (ℕ×ℕ):=[]
abbrev Dd:=[(60144451584,7),(11714604,7),(gf,9)]
abbrev De:=[(ig,8)]
abbrev Df:=[(ig,8)]
abbrev Dg:=[(ff,8)]
abbrev Dh:=[(je,9)]
abbrev Di:=[(fs,6),(ik,7),(ey,6),(fv,6)]
abbrev Dj:=[(fo,7),(pn,7)]
abbrev Dk:=[(pp,8)]
abbrev Dl:=[(pp,8)]
abbrev Is:=[(fo,8),(pn,7)]
abbrev It:=[(pn,7),(fo,7)]
abbrev Dm:=[(jr,9)]
abbrev Dn:=[(it,9)]
abbrev Do:=[(455,5),(kf,5),(je,7),(jq,8)]
abbrev Du:=[(pn,7),(199728,5),(13847808,7)]
abbrev En:=[(kf,5),(fv,7),(fk,7),(jr,9)]
abbrev Ih:=[(jq,8),(fu,6),(gc,6),(iu,6),(fs,6),(je,7),(ey,6),(ik,6),(fq,8),(pu,5)]
abbrev Ii:=[(jq,8),(fu,6),(gc,6),(iu,6),(fs,6),(je,7),(ey,6),(ik,6),(fq,8)]
abbrev Dp:=[(mx,7),(ow,7),(ob,8),(qc,6),(7518027776,5),(pe,7),(jt,9),(12247086,9),(62292467712,9),(jp,10)]
abbrev Dq:=[(dw,12)]
abbrev Dr:=[(iw,11)]
abbrev Iq:=[(ov,5),(gz,7),(pe,6),(fb,9),(re,5),(rd,6)]
abbrev Ir:=[(ov,5),(gz,7),(pe,6),(fb,9)]
abbrev Ds:=[(gl,10)]
abbrev Dt:=[(gl,10)]
abbrev Dv:=[(lq,5),(ic,6),(ke,6),(ov,5),(jr,9),(ij,7)]
abbrev Dw:=[(gj,10)]
abbrev Dx:=[(lp,7),(49392312366,8),(qz,8),(mo,5)]
abbrev Dy:=[(gj,10)]
abbrev Dz:=[(54761041971,9)]
abbrev Ea:=[(gm,10)]
abbrev Eb:=[(gm,10)]
abbrev Ec:=[(rf,6),(jh,8),(mx,7),(kf,5),(qv,6),(gv,8)]
abbrev Ed:=[(gm,10),(gj,10)]
abbrev Ee:=[(26172458496,5),(qm,7)]
abbrev Ef:=[(jf,9)]
abbrev Eg:=[(lw,8),(oh,5),(qm,7)]
abbrev Eh:=[(gl,10)]
abbrev Ei:=[(gv,9)]
abbrev Ej:=[(gm,10)]
abbrev Ek:=[(gl,10)]
abbrev El:=[(gj,10)]
abbrev Em:=[(20406153216,6),(gz,6),(fo,6),(ow,7),(kh,6),(ma,8),(mx,7),(qn,6),(fv,6),(46171074603,7)]
abbrev Eo:=[(dw,11),(ny,9),(ma,8),(fu,6),(jp,10),(ov,5),(jo,9),(57996435456,9),(fb,9)]
abbrev Ep:=[(oq,5),(lx,8),(mb,8),(os,5),(qr,7)]
abbrev Eq:=[(ea,11)]
abbrev Er:=[(fc,11)]
abbrev Es:=[(fc,11)]
abbrev Et:=[(ea,11)]
abbrev Eu:List (ℕ×ℕ):=[]
abbrev Ev:=[(ql,9)]
abbrev Ew:=[(ku,8)]
abbrev Ex:=[(30072227584,9)]
abbrev Ey:=[(7456512,7),(gp,6)]
abbrev Ez:=[(ff,8)]
abbrev Fa:=[(ny,9)]
abbrev Fb:=[(ff,8)]
abbrev Fc:=[(55834787892,8)]
abbrev Fd:=[(me,5),(gv,8)]
abbrev Fe:=[(jp,10),(fs,6),(ob,8),(fo,6),(qc,6),(9961510,5),(oc,5),(37590138880,5),(nz,9),(li,10),(ea,10),(es,10)]
abbrev Ff:=[(469878528,8),(np,8),(pd,6)]
abbrev Fg:=[(ph,6),(gz,7),(ke,6),(ix,9),(7456512,7)]
abbrev Fh:=[(mu,5)]
abbrev Fi:=[(ec,10),(ly,9),(fl,10),(dv,10),(gx,10),(em,10)]
abbrev Fj:=[(gc,6),(fs,6),(qO,5)]
abbrev Fk:=[(qd,7),(jq,8),(fs,6),(41439879206,8),(fu,7)]
abbrev Fl:=[(40802344998,8)]
abbrev Fm:=[(fv,7),(kf,5),(fu,6),(fs,7)]
abbrev Fn:=[(fv,8)]
abbrev Fo:=[(fv,7),(kf,5),(fu,6)]
abbrev Fp:=[(gy,7),(im,9),(19629416448,5),(qQ,5),(ra,7),(pg,6),(lc,8),(qp,10),(20719939584,7),(qu,7),(os,5)]
abbrev Fq:=[(iy,9),(369100182,7),(ic,7)]
abbrev Fr:=[(gm,10),(54774414528,10)]
abbrev Fs:=[(fq,9),(qJ,5),(ey,6),(ig,8),(im,9),(55616683251,11),(6442451334,5)]
abbrev Ft:=[(ec,10)]
abbrev Fu:=[(ec,10)]
abbrev Fv:=[(30541987840,9)]
abbrev Fw:=[(ku,8)]
abbrev Fx:=[(ku,8)]
abbrev Fy:=[(lv,9)]
abbrev Fz:=[(477216768,7),(lv,8),(gp,6)]
abbrev Ga:=[(ej,10),(gx,10)]
abbrev Gb:=[(jv,9),(mi,9)]
abbrev In:=[(ia,6),(fk,6),(fu,6),(ke,7),(ij,6)]
abbrev Bd:=[(ia,6),(fk,6),(fu,6),(ke,6),(ij,6),(kn,9)]
abbrev Bg:=[(ia,6),(fk,6),(ke,6),(ij,6),(fu,6)]
abbrev Bh:=[(ia,6),(fk,6),(fu,6),(ke,6),(ij,6)]
abbrev Il:=[(jf,8),(ph,6),(ia,6),(pd,6),(fa,9),(gx,10),(ec,10),(kr,7),(qo,8)]
abbrev Im:=[(jf,8),(ph,6),(ia,6),(pd,6),(fa,9),(gx,10)]
abbrev Gc:=[(ld,9),(em,10),(qj,11),(55616679936,9),(lc,9)]
abbrev Gd:=[(ec,11)]
abbrev Ge:=[(ec,11)]
abbrev Gf:=[(oj,12)]
abbrev Gg:=[(gx,11)]
abbrev Gh:=[(oe,11)]
abbrev Gi:=[(jv,9)]
abbrev Gj:=[(ko,8)]
abbrev Io:=[(gi,8),(la,5),(ko,7),(jv,8)]
abbrev Ip:=[(gi,7),(la,5),(ko,7),(jv,8)]
abbrev Gk:=[(gy,8)]
abbrev Gl:=[(gi,8)]
abbrev Gm:=[(gy,7),(pg,6),(qu,7)]
abbrev Gn:=[(gi,7),(la,5),(7635468288,7),(pg,6)]
abbrev Go:=[(gi,7),(la,5),(gy,7)]
abbrev Gp:=[(qp,10),(oq,5),(gy,7),(pd,6),(ra,7),(lc,8),(os,5),(kd,5),(9814708224,5),(mb,7),(lw,9),(503441280,7),(mi,8),(29444126400,10),(ej,10),(31625170973,10)]
abbrev Gq:=[(ef,13)]
abbrev Bb:=[(gc,6),(ey,7),(kn,9),(ik,7),(oc,5)]
abbrev Bc:=[(gc,6),(ey,7),(kn,9)]
abbrev Gr:=[(jg,10)]
abbrev Gs:=[(jg,10)]
abbrev Gt:=[(fa,10),(ek,10)]
abbrev Gu:=[(fa,10)]
abbrev Gv:=[(gf,9)]
abbrev Gw:=[(fa,10)]
abbrev Gx:=[(ek,10)]
abbrev Gy:=[(ly,9)]
abbrev Ba:=[(ia,6),(fs,6),(iu,6),(mh,7),(qN,7),(gc,6),(it,8)]
abbrev Be:=[(ia,6),(fs,6),(iu,6),(mh,7),(qN,7),(gc,6),(ic,7)]
abbrev Bf:=[(ia,6),(fs,6),(iu,6),(mh,7),(qN,7),(gc,6)]
abbrev Gz:=[(qk,9),(fa,9),(kq,6),(jl,8),(13962051597,6),(26850201600,6),(31146233885,9),(ek,9)]
abbrev Ha:=[(qi,11),(kn,9),(jr,9),(ix,9),(gj,10),(jp,10),(56720834560,9),(ma,8),(ke,6),(qN,7)]
abbrev Hb:=[(ib,11)]
abbrev Hc:=[(fa,11)]
abbrev Hd:=[(ec,11)]
abbrev He:=[(ib,11)]
abbrev Hf:=[(qU,12)]
abbrev Hg:=[(en,11)]
abbrev Hh:=[(fb,8)]
abbrev Hi:=[(fo,7)]
abbrev Hn:=[(gz,6)]
abbrev Hj:=[(ja,6),(9961510,5),(fo,6),(pc,7)]
abbrev Hk:=[(ix,8)]
abbrev Hl:=[(qr,7)]
abbrev Hm:=[(pc,8)]
abbrev Ho:=[(fo,6),(ja,6),(pc,7)]
abbrev Hp:=[(np,8)]
abbrev Hq:=[(lg,5),(216320,5),(kr,7),(fk,7),(56908533813,9)]
abbrev Hr:=[(np,8)]
abbrev Hs:=[(220533,9)]
abbrev Ht:=[(pu,5),(1365,5)]
abbrev Hu:=[(en,10),(gx,10),(jf,8),(ij,6),(201327372,5),(ke,7),(iy,9),(249660,9),(ej,10),(fa,10),(nv,9),(ew,10)]
abbrev Hv:=[(ny,9),(ix,9)]
abbrev Hw:=[(158080,5),(fk,7),(gc,7)]
abbrev Hx:=[(jl,9)]
abbrev Hy:=[(mw,9)]
abbrev Hz:=[(np,8)]
abbrev Ia:=[(mw,8),(jw,5),(rd,6),(ph,6),(ke,6),(pk,6)]
abbrev Ib:=[(fl,10),(em,10)]
abbrev Ic:=[(jg,10)]
abbrev Id:=[(jg,10)]
abbrev Ij:=[(jl,8),(pm,7),(ke,6),(ph,6),(pk,6),(em,10),(249660,9)]
abbrev Ik:=[(jl,8),(pm,7),(ke,6),(ph,6),(pk,6),(em,10)]
abbrev Ie:=[(pv,11),(ju,9),(ox,8),(mv,10),(dw,11),(ea,10),(dv,10),(qo,8),(ec,10),(mx,7)]
abbrev If:=[(6030807,7),(14114112,7),(mx,7),(fm,9)]
abbrev Ig:=[(oi,8),(ma,8),(ol,8),(im,8),(fq,8),(mw,8),(jl,8),(ob,8),(qk,9),(14646775,10),(ib,9),(nv,9),(ei,11),(qj,11),(pv,11),(qi,11),(dv,10),(dw,11),(pe,6),(20406076608,6),(42530242599,7),(jp,10),(pk,6),(eh,11)]
lemma a8:(((((((((((aF 0x7808018c57c388284438d38f40e60668774b6497086ca7928938d78158547d671969b85f8a18a0 56707203072 ig ry rv)&&(aF 0x8080168538320250420c78d61120f18e4906868c774b6097485ca8127d36577958d47d66988596dd79c8de89f821 40349204480 qR rl rh))&&((aF 0x8080138520368250480c7cd7d11cf64e4d068678780b68960848a5128938975157146588d97dd81b7da89c8de85f 22900899840 1573254 rl rh)&&(aF fp ja gz a3 a3)))&&((aF 0x7807c18828438048c56066477086c968a74b78c7cd80e84f8908d15948a0 oo ja a3 a3)&&(aF 0x20720b20918a3933574553d431641269969d69b61c81f8238217a23cd391081085083004 14176800768 oo a3 a3)))&&((aF 0x68268874574b6006066c36c970470a641647 qd fu rl rl)&&(aF 0x7807c18c584388280440e7867c78cb84980888a7927d38d78558948167987d98dd85b81a89c8a0 ey fo rg rg)))&&(((((aF jj lx ey rk rg)&&(ry.all (fun a=>rl.contains a)))&&((ry.all (fun a=>rk.contains a))&&(aF 0x800c110508310250c54d59148f5ce4d020624728b2092886926d371761575465681885989d79b8da7dc7de8df8a18a0 fc jm sd ry)))&&((f7 fc 10 14 sd)&&(aF kc ig ig rG rv)))&&((aF 0x11140559728b71d8a300c0503444d61ca65c7e204d08e0cf np ig rG rv)&&(aF 0x2805814057038822cc5cd74f8ce4876097886557d485a fo fo ro rg))))&&(((((aF 0x8020138550368280438c2cd5cf74e8d08062878cb58970888a7128938d78956547d669881971b79c81e8a1 57982283136 qS ro rg)&&(aF jk fo ic a3 a3))&&((aF jx kh fo a3 a3)&&(rG.all (fun a=>ro.contains a))))&&((aF 0x7807c18c584388280440e60664774b6c970868a6126537576d569471671a 58888249398 nx (B 2031) rG)&&(f7 58888249398 10 14 (B 2031))))&&((aF 0x8050168580338220450c4cd6517cf4ce1d06865c774b8c964874a4d26177956968187996dd85b7da8dc8a1 pu jw rl rh)&&(aF 0x89080c84f7918cd7ce59c51855b49d5d94da7de82358a4c654950b4875c85845c05434c5501482 og kd rp rg))))&&(((((aF 0x7807c18c584388280440e4864c75cb54958850a7927d38d78558148967987d98dd85b81a89c8a0 qn ic a3 a3)&&(rE.all (fun a=>rp.contains a)))&&((aF 0x4805815c55434c250440d40e7868878cb8497c880a5135947988198dd85b89a7dc 53700403200 ig rE rv)&&(aF 0x8508310218c1cd2112cf28e2504864c750b5c958854a55759559469d69b71a8238218a0 ic fo ri rg)))&&((aF 0x1817823034846057c83494ca64b60c64d8ce44f5d07517927d38148d581669785a75b8dc8a0 ik ic rj ri)&&(aF 0x403414c56431c27c44cc44d5d174f2ce8d05c64c748b6095c878a4d251769581665875969d85c7de8df823 qJ jw rj rh)))&&((aF 0x7807c18458038c288418c1cd25120f2ce29020b2097927d38178d58548967987d98dd85b81a89c863821 ey ic a3 a3)&&(rv.all (fun a=>rj.contains a)))))&&((((((((aF 0xc01013cc40d8468878cb7898087ca7927d38d78558148966d871985e89f 64440483840 fq rE rv)&&(aF 0x10058188540328270440c54d85124e6d08865c78cb8498c874a7127137976d58946167197dd79a7de89f823 60144222208 qR ru rh))&&((rE.all (fun a=>ru.contains a))&&(aF nd fc lh rO rE)))&&((aF 0x89080c84f7d18cd78e69865d2061cb0800455124d7 fc fc rU rO)&&(f7 fc 10 14 rU)))&&((aF 0x15000c04f1110cd08e11c0180db15d05909a16201e0611230df0a010a0060c914b0470881440435d64d5 kf kd rh rg)&&(aF 0x3c04413453033824042462c75525d36d875985e8df ov kf rg rh)))&&(((((aF 0x8508318c1cd2112cf24e29024b20951751569d69b823821 455 kf rh rh)&&(aF 0x3c04413423033844058468c77c878980a88b40d44e7928938d48557d681785881989a79b8dc7dd lq 455 rg rh))&&((aF 0x3473cb38944840a3065575156dd69b05f0e30a116012201e39138f085083 qe 49932 rg ri)&&(rt.all (fun a=>rg.contains a))))&&((aF 0x71928188740d11f5931807862438492c58cb69c20480a3900a2516 kh ey rt rt)&&(aF 0x1c14c74df18048649e2435495612c55cb5e369c20450a3900a2816502808 fo ey rt rt)))&&((aF 0x69060c6cf71174d64e81c79885b89d8d97da8e27e381f20a20b207084085081516517513 oq kl rk rg)&&(aF 0x20080138350468578730948a60b78c7cd80e7cf4d06517928538147d57d66d779889981a85b7dc7dd8df8a1 lg 455 rl rh))))&&(((((aF 0x68260875a6ce72065474500b0d112305760024c29e1d26c34213557047d6641 la lg rk rl)&&(aF 0x3404413823c33044057c68c780884978a88b44c40d8d28938148557d679789879981a85b8dc7dd fk ja rg rh))&&((aF 0x6d060c74f71164d68e75c75b8628e124a2c90c41435565d5 gi fk rk rg)&&(rz.all (fun a=>rk.contains a))))&&((aF gb 37590282275 io rt rz)&&(aF 0x2401811c52032822c484c78d7d180f88e8d020624720b2896d261365769571475681885979d89b8da7dc8de89f8238a1 60144451640 io rt rz)))&&((f7 dw 11 14 rt)&&(aF 0x58010128588340270450c40d21180f6905c62878c974a5937956167197db89f ib nx rG rG))))&&(((((f7 ib 10 14 rG)&&(aF 0x1801c12052832422c448c4cd51158f54e5d060664768b7096c874a5575947987d981d89b85a8dc iw lh rF rE))&&((f7 iw 10 14 rF)&&(aF 0x28b28959759535941d45b39a3dc3188a38a13d140f105103 gy ey rz rt)))&&((aF 0x1c02812c52431822044cc58d5d154f48e5105865075cb5494c848a6527137576d56146967d88998dd85b79a81c89e81f kq gy rr rz)&&(aF 0x1400c510344c3d140f2c624b2895d25575957586dd71b8de8638a1 nh ff rr rr)))&&((aF 0x8408018827837c48c52462072883cc38d40e7928937d48558168d76d869971a85e il ea sc rr)&&(aF 0x3c08412456c35426c444c8cd2d174f5ce2508c67c77cb6494c884a7d27938d76157d475665889985d71b85a8de81f ii ea rZ rr)))))&&((((((((aF 0xc10c53cd3d124724b5535576d96dd85f863 lz ff rr rr)&&(aF 0xc01010c51033cc40d3d140f84688778b7c98088ca7d28d38578958147966d87196dd71b89e89f8a38a1 gp gc rr rH))&&((aF 0x1401010c544c40d3d12c628724b8d28938577958147d68587d979d8db81a89c89f qv rf rh rh)&&(aF 0x8408017858c38827c43cc38d3d140e24620724b2888d28938577957d48166d86996dd71a qz jh rp rh)))&&((rr.all (fun a=>rp.contains a))&&(aF gu ii il rx rr)))&&((aF 0x54284825a6ce0e03d45c58cb8dd8d15e33c00c685824c55e6d26c354984f58488a89c8905a24c17c77d97cd4df mo lg rm rl)&&(aF gu 47256354860 js rL rE)))&&(((((aF 0xc03c12456c354284424c44d2d174f5ce8d08468c728b70958888a5525d35976958166d871985d79c85e89f pw 5326100 rm rh)&&(aF 0xc03c12456c35428443cc1d164f4ce7d06c66476cb60948878a5525576958166dd8dc85e863 qC jw rm rh))&&((aF 0x401c14c26433447c534628758870940a88b7cc88d5ce74f4508d18d28938d46157d679765871971a75c85d89e8e0 7720989 kp rL ry)&&(aF 0x3401c56434c27c444c1cd2d174f5ce8d02c660948878a5d269581675885c8de 61218459648 io rL ry)))&&((aF 0x5428480da24e3e06d45c58cb5dd8d16c03c655884c25e0d258488a59c8904c17c74d97cd mm lg rm rl)&&(aF 0x1803014856037821842cc44d5d174f8ce4902068c750b68980878a8d25d36557d47d669875985a85c8df8a0 fs ja rq rh)))&&((aF 0x8400c63cc2526d855e80108738d21369951f88210840e29471a5a054384928458a8968c58cb8d7 gp fs rm rq)&&(rL.all (fun a=>rm.contains a)))))&&(((((aF 0x3004413453834023c418c2cd1d120f28e2504865c74cb50958854a51559475969b71a8df8218a0 gz ja rg rh)&&(aF 0x8828488da78e7d428524b25d1918631d71000c629810c89e0527036c928f655404356341647 oh lg rp rl))&&((rx.all (fun a=>rp.contains a))&&(aF 0x8578c7cd81184f8ce89020b51769d jn jn rB rx)))&&((aF 0x3cc6d85a255e4a15e34df52058a4865495cb4c75085845404835c54c1502 lp fk rg rg)&&(aF 0x10140d2877928938d78558147d67987d98dd85b81a89c89f qt ja rh rh)))&&((aF 0x401011037c688780878984a8cb88c84d80e7cf7908d18527938148957d68d77987d981a85b89c8dd7de89f8a1 me 455 rh rh)&&(aF 0x4010134c40d7c68878cb84980878a8927938d78558147d67987d98dd85b81a89c7de89f kr ja rh rh))))&&(((((aF 0x3003c13823434444052472ca5535d66d975c85f8e2 kn md rg rh)&&(aF 0x5d048c50f5914cd54e75c69b8e282158a4865495cb4c75085c44805035854c1542 jt kn rn rg))&&((aF fz gf jt rm rn)&&(aF 0x6501cc04f7d14cd4ce29811b89d59959a2a219e0211a349f1e02c61495c7488140541542513 oc qe rj rg)))&&((aF 0x6d90c124754d3df85371810028658c41e89284f56169d08520b5113a38178905a280e520 re oc rm rj)&&(rB.all (fun a=>rg.contains a))))&&((rB.all (fun a=>rm.contains a))&&(aF 0x4805014c55c354258438d39138f20720b20955351769969d69b81f823821 lz ff rx rr)))))&&((((((((rx.all (fun a=>rm.contains a))&&(aF jy em em rI rx))&&((aF pf pk ja a3 a3)&&(aF nf rd gz a3 a3)))&&((aF 0x10128740d59371989f ph ic a3 a3)&&(aF jb ol jl a3 a3)))&&((aF 0x34744b3893c840a3063534573d539441631269b82138f083 oi ol a3 a3)&&(aF 0x15000c04f11108d0ce11c01809b15d0d905a8e27e181f14a0060c910b0470880430815d64d5513 jq oi a3 a3)))&&(((((aF 0x2d774b8dd3cc0c02526c685855e3d00c46d684a55c2623cd0c18535472596df21468881a mw jq a3 a3)&&(aF 0x2420c86da54e3e08540c524b6dd8515633d728010671858c41e8922438905a21c14cd4df 7340060 pu rm rl))&&((aF 0xc08412455436c23c43cc88d29158f70e8467c77cb4c964888a5527938576147988d97dd85b7da89c85e81f 31138631709 jh rm rh)&&(aF 0x4805015424c35845c53063873c834940a44b3cd3ce5535546996da81f860 gf ju rn rh)))&&((aF fz jt gf rm rn)&&(aF jy ff ff rK rr)))&&((aF 0x2c02812451831c220444c40d3d140e5c658754b4894c850a8d28938577957d48167587196dd71a8de89f8638a0 24696156183 js rJ rE)&&(aF 0x4805815c55434c250440d40e2872887928938d78557d481671971a ff ff rC rr))))&&(((((aF 0x8c07c184588378280444c3d140f40e2c624b2892885d25575955947586dd71b71a85e8a38218a0 nh ff rP rr)&&(aF 0x3404413c530338240444c3cd7c68c784b78980888a8d28537977d58148968587997dd8db81a89c fu ic a3 a3))&&((aF 0x38240528b71d1118a359730010328971b40f8a1595404341 kq fu a3 a3)&&(rh.all (fun a=>a==dn||rP.contains a))))&&((sQ.all (dn::sl).contains)&&(rh.all (fun a=>a==dp||rC.contains a))))&&((sl.all (dp::sf).contains)&&(rh.all (fun a=>a==bL||rJ.contains a)))))&&(((((sf.all (bL::[aN]).contains)&&(rh.all (fun a=>a==aN||rK.contains a)))&&(([aN].all (aN::[]).contains)&&(aF mt fa ea rq rh)))&&((aF 0x3c08460cc2526d855e3417c77d33828088145498554448ca1502d675c5e25cb8d7 ii fa rm rq)&&(aF 0x8318c1cd2d120f24e29051569b821 mq gc rB rH)))&&((aF 0x4805415055834c25c418c24d21128f1ce2d04865874cb5c954850a6126d369771565475685f8238a18a0 37581109475 io rt rz)&&(aF 0x38d69981f10a0060c914b087048513 fv fk rg rg)))))=true:=by decide +kernel
lemma a5:(((((((((((aF 0x3003063c10c724d5536d985f2423c80ce5546da86040440a44544b mq fs rq rq)&&(rN.all (fun a=>rg.contains a)))&&((rN.all (fun a=>rq.contains a))&&(aF gb fv gi rA ry)))&&((aF kc kf kf rg rh)&&(aF 0x3c044138530334240424c2cd21118f1ce2908468c780b7897c888a7928d38178557d48968588197dd79b8da89c ik ic a3 a3)))&&((rg.all (fun a=>a==dp||rA.contains a))&&([dn,dp,bR,dh].all (dp::sV).contains)))&&(((((rg.all (fun a=>a==dn||rN.contains a))&&(sV.all (dn::[bR,dh]).contains))&&((rg.all (fun a=>a==dh||rt.contains a))&&([bR,dh].all (dh::[bR]).contains)))&&((rg.all (fun a=>a==bR||rB.contains a))&&([bR].all (bR::[]).contains)))&&((aF 0x3004817853031826043cc54d85124e6d08465c78cb7898c874a5527d77d46567987d981d85b8da8dc85e8a3 61218459705 fd rm rg)&&(rm.all (fun a=>a==63||rI.contains a)))))&&(((((sh.all (63::so).contains)&&(rm.all (fun a=>a==dx||rB.contains a)))&&((so.all (dx::sp).contains)&&(rm.all (fun a=>a==dt||rL.contains a))))&&((sp.all (dt::[dm]).contains)&&(rm.all (fun a=>a==dm||rx.contains a))))&&(([dm].all (dm::[]).contains)&&(aF 0x1400c110510344c3cd41140f2c624728b2898d28538977958147d67586d971d71b89e89f8a38a1 ld gf rY rx))))&&(((((aF jk mx qN a3 a3)&&(aF pt ob jq a3 a3))&&((aF 0x5c74cb54958850a48675971a15f0630e11200a201e04d1510cf08e11000c141102 60144451584 ic rn ri)&&(aF 0x5c74cb54950858a4867598df14d0510cf08e11000c 11714604 ic rn ri)))&&((aF 0x2d028c18f21124d1ce21c2d829b1dd19925a1e221e2e126329f1a024a1c62091cb1441401430850815d65d25d5517513 mu kl ri rg)&&(aF 0x5910100708d0df1530d888078680c85e8d215b5838c950f5615d589d2855cb21111c58a6905a209a808520 iy jo rh rj)))&&((aF 0x2402812c51831c22043cc40d40e5465875cb4894c850a8528938d77957d48166d871971a89f8a0 dv em rp rn)&&(rV.all (fun a=>rp.contains a)))))&&((((((((aF 0x8518c1cd21124f2ce29051769d823 ig ig rA rv)&&(aF 0x38080150568320444c8cd5d174f50e2d074684754b6c96886ca5d279361575689971b8de8a1 je qs rC rr))&&((aF 0xc00811023cc38d40e2462072888528138d77958947d67988998dd85b7da81c85e fv gz a3 a3)&&(aF 0x81108551720b69d3a37cc0404d21c665835e39008451620a69c82280e84f fs fv a3 a3)))&&((aF 0x407c16453431c24c47cc78d6117cf18e4906468c774b6097485ca7928536d77d56147d68d881969d81b8dc85e89f qQ kf rj rh)&&(rj.all (fun a=>a==63||rC.contains a))))&&(([63,4032,dx,dm].all (63::su).contains)&&(rj.all (fun a=>a==dx||rA.contains a))))&&(((((su.all (dx::s4).contains)&&(rj.all (fun a=>a==4032||rv.contains a)))&&((s4.all (4032::[dm]).contains)&&(rj.all (fun a=>a==dm||rV.contains a))))&&((aF 0x1802012c52431c228438d51369981f dv dv rl rj)&&(rJ.all (fun a=>rl.contains a))))&&((aF 0x4805015c54c354258438d38f20720955351569969b81f821 pn fo rg rg)&&(rM.all (fun a=>rg.contains a)))))&&(((((aF 0x4805014c55435c258448c5cd51154f4ce5904864c75cb54950858a51351769969d81f823 pp ig rD rv)&&(aF 0x8548c4cd51154f5ce5904864c75cb54950858a51769d823 pp ig rA rv))&&((sK.all (dh::sl).contains)&&(rg.all (fun a=>a==bL||rD.contains a))))&&((rg.all (fun a=>a==aN||rM.contains a))&&(aF 0x4c03456431c27c45cc74f2ce8d04864c75cb60948878a51269581669885c81e jr fb ro rg)))&&((rF.all (fun a=>ro.contains a))&&(rC.all (fun a=>rj.contains a)))))&&(((((aF 0x18148560378230448c2cd5d174f8ce5d04cb6497c84ca6126535576d585475671b89a8638a1 it md rq rh)&&(rP.all (fun a=>rq.contains a)))&&((sj.all (dn::sG).contains)&&(sG.all (dp::sL).contains)))&&((rh.all (fun a=>a==dh||rF.contains a))&&(sL.all (dh::[bL]).contains)))&&(([bL].all (bL::[]).contains)&&(aF 0x8c58cb8dd78078679839080451608a21c6a27c17c77d968280884384985b qc fo a3 a3)))))&&((((((((aF 0x4d95015475cd49f5934988008468cc89259b68358974f8a171551d08568b09182311720458a69021a382508 7518027776 qQ rn rj)&&(aF 0x4864c750854958a5cb pe ic rn ri))&&((aF nf 12247086 fb rn rg)&&(aF 0x1c07c13456434c27c42cc8cd74f5ce8d078760948878a7928938d77155947d685971a85c81f gv fb ro rg)))&&((aF 0x59154548b51d4e310c0c05520c609805e3c43ca39c3628418478193ce2425540c80da8606c3 62292467712 gv rn ro)&&(aF 0x3004414053433c238440d39138f40e2c728b2892885d359759559475971d71b71a8df8a38a18a0 199728 qR rg rh)))&&((aF 0x4805815c25034c454530640744838934a3cb3ce44f5545d571975a75b89f8e08e1 13847808 ic rg ri)&&(aF 0x1802412c52831c22043cd40f40e2872097928538d78957d48167988998dd81b85a7dc81f8218a0 jr ix rg rg)))&&(((((aF 0x18020108738d51369981f2432842c5 gc fs a3 a3)&&(aF 0x24b2895575953593dd41b39a45c3188638a141140f0c5103 fq ol a3 a3))&&((aF 0x1802012c51c324228438d38f24720951351569969b81f821 pu kf ri rh)&&(a3.all (fun a=>a==4032||ri.contains a))))&&(([63,4032,dx,dm,dn,dp,bL,dh].all (4032::sr).contains)&&(a3.all (fun a=>a==63||rh.contains a))))&&((sr.all (63::sv).contains)&&(a3.all (fun a=>a==dx||rg.contains a)))))&&(((((sv.all (dx::sI).contains)&&(a3.all (fun a=>a==dm||rp.contains a)))&&((sI.all (dm::sj).contains)&&(a3.all (fun a=>a==dn||rq.contains a))))&&((a3.all (fun a=>a==dp||rj.contains a))&&(a3.all (fun a=>a==dh||ro.contains a))))&&((a3.all (fun a=>a==bL||rl.contains a))&&(aF 0x4864c75cb54950858a jp dv a3 a3))))&&(((((rn.all (fun a=>a==dn||rY.contains a))&&([dn,dp,bL,bR,aN,dh].all (dn::sH).contains))&&((rn.all (fun a=>a==dp||rO.contains a))&&(sH.all (dp::se).contains)))&&((rn.all (fun a=>a==dh||rU.contains a))&&(se.all (dh::si).contains)))&&((rn.all (fun a=>a==bR||rL.contains a))&&(si.all (bR::sf).contains)))))&&((((((((rn.all (fun a=>a==bL||rZ.contains a))&&(rn.all (fun a=>a==aN||sc.contains a)))&&((rU.all (fun a=>rn.contains a))&&(aF 0x4864c75cb54950858a pe ic a3 a3)))&&((aF 0x5403c12458436c284450c38d21180f68e6d048650748b78960854a5926d35578957148566d869971d7db81c89e863 ec iw rl rg)&&(aF 0x88270829a40e1205948c574b7806068436c97c1647 ec ec ru rl)))&&((aF 0x1510c509710b05d02310c2402122861d829e25084481688a7dc04d6c16937c708e5428080cf gl ec rp ru)&&(aF 0x3804414053033423c450c5cd59148f4ce5505c654748b4c958850a8128d38977957d48568588197dd89b79a8dc gl iw rn rg)))&&(((((aF kc ke ic a3 a3)&&(aF 0x4423083da4203548c578b85d4118a37d778025829e1d288328989b40f12105589c6567c17d9 qO pu rg rl))&&((aF 0x3cc6d82a225e1a12e31df2200c0552 ij fk rg rg)&&(aF 0x1c07c14c57c334264428c88d59164f40e7102c68c75cb4c958874a5d27938d575461681989b71a85f gj oa ru rg)))&&((rK.all (fun a=>ru.contains a))&&(aF 0x8014108508350c5cd4914cf54e5908068c778b7c984888a8527938178d57d489669875969d69b8de85f863821 lp gc rx rH)))&&((aF 0x8403c12455436c254480c38d21150f68e6d078680778b48960884a7d26938176956546568986d985d71a8de89f821 49392312366 jh rm rh)&&(aF jy gj qb rI rx))))&&(((((aF 0x2402812051c31822c484c88d8117cf78e8d054658750b4c94885ca7d28d37978958548166d871969d71b71a81e85f8a38218a0 54761041971 js rF rE)&&(aF 0x801010c220628724838c40d3ce8128938547957d68d76987196da85e860 gm gj rP rI))&&((aF 0x8d738c08081220669851e3500447d61ca65c4e23ce0c28542486da560855 gm gj rj ru)&&(aF 0xc108578c84d8117cf8ce8907867c78cb84980888a7928538177d58d48967987d98dd85b81a89c85f823 gv iy rh rh)))&&(([dt,dm,dn,dp,bR,aN,dh].all (dp::sw).contains)&&(sw.all (dn::sF).contains)))&&((sF.all (dh::sO).contains)&&(rh.all (fun a=>a==bR||rI.contains a)))))&&(((((sO.all (bR::sT).contains)&&(sT.all (aN::sp).contains))&&((aF 0x8604c1120d815e3874133d945f29425a2e07157615e2 gm gm rg rj)&&(aF 0x7807c18c584388280440e4864c75cb54958850a71a gj oa rg rg)))&&((aF 0x89078c8cf8517cd80e75b2a219e2e12631df2202c91435d5 26172458496 kl rp rg)&&(aF 0x20008680c51269839e08120738d51369981f2c21488ce5d475a4601432c944f5d575b8e12c414a8d05d675c462 fk fs rl rq)))&&((aF 0x8c284879a88e7d47456cb61d7117a36576000c610c0526c328f1d5704356641 qm fk rp rl)&&(aF 0x7d980178788d85f8d381808008610c0de1528db50314958f5615d55dd68580b71151c20408a0906a2816382 lw jo rp rj)))))=true:=by decide +kernel
lemma b8:(((((((((((rp.all (fun a=>a==aN||rE.contains a))&&(sS.all (aN::[bR]).contains))&&((rp.all (fun a=>a==bR||rx.contains a))&&(aF 0x69060c70f75164d6ce21c19829b2dd1d925a0a201e12116305f0e05044805835c54c1542 mv ec rh rp)))&&((aF 0xc02416c58435423c424c1cd6517cf4ce1d07c628770b8895888527d36177958548966d87198db8da89f821 gl mv rm rh)&&(aF ga gl mv rq rh)))&&((aF 0x5c05815454834c250444c40d3d140e8c688784b7897c880a55251355759485881979d8db89a7dc 20406153216 ic a3 a3)&&(aF ga ma jl a3 a3)))&&(((((aF fp 6030807 ow a3 a3)&&(aF 0x50080168268320438558688770870940b4cc7cd64e80f8907d17936146157978596da81d8df kp 6030807 a3 a3))&&((aF 0x4cb6497c834a0466535576d58543d60d20590dd61b79a31c0188637a13a209e04d0110cf08e01014c0c5004 mh kp a3 a3)&&(aF 0x401c67cc4d265835e1422c88ce5d475a46084f1442ca4505d675c8e28d1 46171074603 mh a3 a3)))&&((a3.all (fun a=>a==aN||ru.contains a))&&([63,dx,dt,dm,dn,dp,bR,aN,dh].all (aN::sk).contains)))&&((sk.all (dn::sq).contains)&&(sq.all (dp::sx).contains))))&&(((((sx.all (dh::sJ).contains)&&(a3.all (fun a=>a==bR||rm.contains a)))&&((sJ.all (bR::sh).contains)&&(sh.all (dx::sZ).contains)))&&((sZ.all (63::sp).contains)&&(a3.all (fun a=>a==dt||rn.contains a))))&&((aF pt ny gv ro ro)&&(aF 0x2c05c17458c374244418c48d61178f2ce1901c64c764b7c95c848a7d25536d78558d47966d88d969d81b8dc7de8a1 ov jw ro rh))))&&(((((aF 0x6006416857436c270418c1cd2112cf24e29024b2096126536d7695754716823821 iy ix ri rg)&&(aF 0x2c774b5c944814a8c65d36d73d40d685275935a05c7d88df32002244d090141 fb iy ro ri))&&((aF jx jo fb ro ro)&&(aF fz nz iy rj ri)))&&((aF 0x8020650c81269839e1412c75cd8d375945f80e81454f8551442ca8d045675c5e2 57996435456 nz ro rj)&&(ro.all (fun a=>a==63||rF.contains a))))&&((ro.all (fun a=>a==dx||rt.contains a))&&(ro.all (fun a=>a==dt||rU.contains a)))))&&((((((((ro.all (fun a=>a==dm||sd.contains a))&&(f7 dy 12 14 ro))&&((f7 lh 10 14 rE)&&(aF jj lx ey rz rt)))&&((aF 0x61074c68f71164d6ce19c2d821b29d1d925a7a28de8212090041400834965d2515 mb ey rz rt)&&(aF 0x61070c6cf75168d64e7a281f00a1060c914b087048496513 os qO rk rg)))&&((aF 0x10028670c41259889e64d65368e69410328958f71541b8a1751757 qr fs ru rq)&&(rz.all (fun a=>ru.contains a))))&&(((((f7 oe 10 14 rz)&&(f7 il 10 14 sc))&&((aF 0x4805015c55434c258438d20769981f ea ea rV rr)&&(aF 0xc110508348c54d59150f4ce5d024728b2096126d371769565475671d85f8a3821 fc jm rA ry)))&&((aF 0x5c05815454834c250444c40d3d140e2c628724b2888d28938577957d48167587196dd71a ea il rC rr)&&(aF 0x4cb6490487ca3466535576d50d48563d26dd15a8dc45886312041e04d0d114f08e11008c002 9961510 mu rj ri)))&&((aF 0x4cb6497c834a0466535576d58543d60d26dd8da45c1588633a209e04d0d114f08e31000c004 37590138880 mu rj ri)&&(aF 0x1c04c16457c33424c420c50d69180f5102c65c774b8c968864a75275361779569461665871d89b8de8df8a3 li mv rj rh))))&&(((((aF 0x4c04815c558354250448c4cd5d150f58e5501c62892887d27938d789585481665871b71a8a18a0 ku ff rB rr)&&(aF 0x4803017824831846054c63477c830934a64b58c40d88e4cf7115128938147957d66976987198da8db89f860 ek ea rq rh))&&((aF ga 30072227584 js rD rE)&&(aF 0x4805815454c35c250440d3d140f40e4865074cb5895485ca5d35975155947196dd71b71a89f8638a18a0 7456512 fo rg rg)))&&((aF 0x28728b2898937d78d581485679241935d45b39a3dc31885f8a33cd411101105103 gp oo a3 a3)&&(sg.all (bL::sA).contains)))&&((sA.all (dn::sS).contains)&&(sS.all (bR::[aN]).contains))))&&(((((aF 0x4804c15855035425c418c1cd29120f24e2d04864c75cb54950858a71d69b8a3821 en ek ri rg)&&(aF 0x28b59771d8a304d1110cf08e15000c fa en ri ri))&&((aF mt ea fa rj ri)&&(aF 0x7808018c57c388284438d38f40e7868878cb8098487ca7928538d78957d48167987d98dd85b81a89c81f8218a0 55834787892 ig rJ rv)))&&((sK.all (bL::sy).contains)&&(sy.all (dp::sD).contains)))&&((sD.all (dh::[aN]).contains)&&(aF 0x1c03456434c27c42cc74f5ce8d060948878a69581685c es es rj rh)))))&&((((((((rj.all (fun a=>a==dt||rO.contains a))&&(aF nd nt ev ru rj))&&((f7 nt 11 14 rM)&&(rM.all (fun a=>ru.contains a))))&&((aF 0x6826c524b0dd3d18635570c02466d83cc85e5526c36441ca05c3507e24d6 469878528 ig rR rv)&&(aF 0x3500444d61ca65c7e2 np ig rR rv)))&&((aF 0xc110324728960c6cd68e70f6507516127136946556d675785f8a1 pd ic a3 a3)&&(f7 ib 10 14 rR)))&&(((((f7 nt 11 14 rK)&&(f7 nt 11 14 ru))&&((f7 gf 9 14 rx)&&(aF 0x10c58f71128d88e11c01849b01d19979a09e5210a321f10a1465c900b0070880404c34d24d7 ec fc rX rO)))&&((aF my ec ec rW rX)&&(f7 ec 10 14 rW)))&&((f7 er 11 14 rL)&&(f7 em 10 14 rB))))&&(((((f7 ec 10 14 rX)&&(f7 em 10 14 rI))&&((f7 er 11 14 rm)&&(f7 ea 10 14 rr)))&&((aF 0x7807c680c8528d889e8c164768d6d375971f8828c888e0d415a1208436c984f5db5a114a89045c44574b8d1 ec fc ry rA)&&(f7 ec 10 14 ry)))&&((f7 ii 10 14 rZ)&&(aF 0x75060c64f71168d6ce2dc1981db29d21925a8e27e181f14a00604910b0870c85c44804c35855015425d6515513 jm fc rD rO))))&&(((((f7 jm 10 14 rD)&&(aF 0xc004610c0d215809e8417c788d0938d981f24280828e8542da54358f5db58488a45c5c58cb fa ea rH rr))&&((f7 fa 10 14 rH)&&(aF 0x38d69981f2075844805435c55014c2 li fc rJ rO)))&&((f7 li 10 14 rJ)&&(aF 0x8005013832046858465473883c93ca6cb78c48d80e78f8506117d27d57d66578d88db8dc89e ly md rl rh)))&&((aF ms fl fl rl rg)&&(aF 0x3003c140534338244460c6cd71164f68e75024728b6126d371765569475685f8a3 gx dv a3 a3)))))&&((((((((aF 0x8d73cc0c08522466d855e3d00c455624a6dc8623cd0c18532476d955f814 em jp a3 a3)&&(aF 0x10328960c64d68e70f6d07516126536946d571675771b8a1 369100182 ic ri ri))&&((f7 ea 10 14 rV)&&(aF 0x6106cc74f71164d68e6dc7587a285e8e118a2462c90040c01434965525d5 gy ey rk rg)))&&((aF 0x18160530378248448c28d71140f88e59064b2897c84ca6126537577158d47566dd85a8638a1 im fq rv rv)&&(aF my im im rQ rv)))&&((aF 0x65060c6cf71174d68e7dc79885b89d8d981a1ca1cb0440454d64d7 19629416448 kl rk rg)&&(aF 0x21108569738b51d82318c6122907161cd65324f6d5 ra mx a3 a3)))&&(((((aF 0x4c75cb54950848a58661c7a2310004 pg oo a3 a3)&&(aF 0x71060c6cf75164d68e lc it rk rg))&&((aF 0x7808018c58438827c438d40e60668774b6c970864a7928938d78557d481671971a 41439879206 qS rg rg)&&(rD.all (fun a=>rl.contains a))))&&((rD.all (fun a=>rg.contains a))&&(aF gb 40802344998 gy rt rz)))&&((sj.all (dp::sW).contains)&&(sW.all (dn::sL).contains))))&&(((((aF 0x1802011c22432c428560c68d64e6cf7507115135d681f8e2 qp ex rk rg)&&(aF jb 20719939584 ic rj ri))&&((aF 0x4cb6497c834a0467558d445615285a3dc0d83a209e10c qu ic rj ri)&&(rQ.all (fun a=>rk.contains a))))&&((rQ.all (fun a=>rj.contains a))&&(f7 oj 11 14 rQ)))&&((f7 fc 10 14 rO)&&(f7 fc 10 14 rA))))&&(((((aF fz 54774414528 qZ rj ri)&&(aF 0x6126537576d5694716 55616683251 py rj rj))&&((aF 0x1802411c22832042c52872483cd3ce40f7928537d48958168d779889985a81b7dc8dd81f8a08a1 6442451334 jw ri rh)&&(rv.all (fun a=>ri.contains a))))&&((f7 px 12 14 rv)&&(f7 ea 10 14 rC)))&&((f7 ev 11 14 rj)&&(aF 0xc01013cc40d5465875cb4895084ca8528938d77958147d66d871985e89f ln er rq rm)))))=true:=by decide +kernel
lemma b9:(((((((((((f7 ln 11 14 (B 3999))&&((B 3999).all (fun a=>rq.contains a)))&&((aF 0x1c02c128518324220464c74d71160f6ce6902c628720b2897d28d38977958548168d889981d7db79a85c81e85f8238a1 gx em rS rB)&&(f7 gx 10 14 rS)))&&((f7 ld 9 14 rY)&&(f7 ln 11 14 rN)))&&((aF 0x5400c16c53c32428445cc6cd75174f2ce8d04c674764b6c97487ca5126d369765575481681885971d8db7da89c89e85f823 en il rT rr)&&(f7 en 10 14 rT)))&&(((((f7 ln 11 14 rP)&&(f7 ln 11 14 rq))&&((aF 0x8c07c18458837828042cc1cd25128f18e21024628b2092885d25575955947586dd71b71a85e8a38218a0 ld ju rp rh)&&(aF 0x48030160548378218458c40d71118f88e29050688768b78980880a4d28136575957d489665871971b8da8dc89e821 30541987840 fq rD rv)))&&((aF 0x7c08418c588378280484c88d8d180f7ce7901c62472892884d25535955946586d971b71a89e81f8a18a0 ku ff rN rr)&&(aF 0xc010108510310284c88d8117cf78e8d07c68c778b88984880a8928138578d57d47968d87997dd81b89a85c81e85f8a38218a0 lv fq rM rv)))&&((aF 0x4805015454c35c258438d3d138f4865c74cb50954858a6126936d765575471681f863821 477216768 fo rg rg)&&(aF 0x38d69981f207081513 lv oi a3 a3))))&&(((((sg.all (aN::sB).contains)&&(sB.all (dn::sC).contains))&&((sC.all (bR::[bL]).contains)&&(aF 0x6d00cc84f85154d24e11889b89d59929a2a209e82126351f22014620b5c75840405035454c15c24d25d5517 ej ez rm rg)))&&((aF 0x60c6120c12476cd3d355985f68e69454f6d5710716751757 jv it rq rq)&&(aF 0x4c704b7c934864a4c649301779531461601915d8db45a15c05879f0e33e00e230d091090105 mi jt rq rn)))&&((aF 0x10328960c64d68e70f6d07517927d38148958568d7 jf jl a3 a3)&&(aF pf ia iu a3 a3))))&&(((((aF 0x2c52d718019228429638d20109350769981f502214243255 fk fv a3 a3)&&(aF 0x5c05815454834c25042cc28d25118f1ce2108c688784b7897c880a5525135575947987d98dd85b81a89c8de89f8638a0 20406076608 ic a3 a3))&&((aF 0x5005815c54834c254420c28d2d118f1ce2508068878cb7897c884a4d25535155948987998dd7db85a81c85e81f8a18a0 24702092736 qN a3 a3)&&(aF 0x8088cb0c08466d83cc25e55288a7c7 ij fk a3 a3)))&&((aF 0x2c75d37598df14d0510cf08e11000c ke ic ri ri)&&(su.all (dm::sM).contains)))&&((sM.all (dx::[4032]).contains)&&([4032].all (4032::[]).contains))))&&((((((((aF 0x3003414053c338244428b59771d8a3 fa en a3 a3)&&(aF 0x10360c64d75170f68e6d02897927d38d7895814856 ec mv rh rh))&&((aF 0xc10c518c24d1d12cf20e2902c724b6126d36577556947167596dd85f863 qo jh rh rh)&&([63,dn,bL,bR,aN].all (63::sg).contains)))&&((sg.all (dn::si).contains)&&(aF 0x4804c15c550354258418c1cd2d120f24e29069b821 qj ei a3 a3)))&&((aF 0x7d17858d780b85d8a304c7920860d811e3500447d638a3dc36264d0c18536876d93df84e0c26d46c855a3e054f6c9 55616679936 gv rp ro)&&(aF 0x8c07c184588378280444c3d140f40e7466476cb70960868a6d265371769575461671869d71b71a85e8a38218a0 lc ju rp rh)))&&(((((aF 0x6d060c70f75164d68e86224a0c4556 kd kd rk rg)&&(aF 0x6407416857036c260474c68d6d160f70e6507c68c780b88984878a6926d37176556147568d881985d79b89a7dc 9814708224 jw rk rh))&&((aF 0x7807c18828438048c56066477086c968a74b40e7927d38148558968d78a0 mb ic rk ri)&&(aF 0x64774b6c970868a60659405f1630e11200a201e40e lw iy rk ri)))&&((aF 0x6476cb74970868a6065575948638a03d140e0c5102 503441280 qX rk ri)&&(aF 0x71060c74f6516cd68e11c01815b05d0d909a8e17e32c91cb5d54d7 mi it rk rg)))&&((aF 0x3003c13423834444053063873c834940a44b60c6cd64e68f7507115535545d66d96da85f8608e2 29444126400 ex rk rg)&&(rW.all (fun a=>rm.contains a)))))&&(((((rS.all (fun a=>rq.contains a))&&(aF jz ko ey rz rt))&&((aF jz ko ey rk rg)&&(aF 0x71060c74f6516cd68e65b65d8e17e32c91cb1430455d54d7 jv it rk rg)))&&((rk.all (fun a=>a==bL||ry.contains a))&&(rk.all (fun a=>a==aN||rz.contains a))))&&((sA.all (aN::[dn,bR]).contains)&&(rk.all (fun a=>a==dn||rS.contains a)))))&&((((([dn,bR].all (dn::[bR]).contains)&&(rk.all (fun a=>a==bR||rW.contains a)))&&((aF 0x60130518378248474d2cf8ce5d060664774b6497c84ca7926938d77d58148166d985a7dc8a0 7635468288 ja rq rh)&&(rS.all (fun a=>rk.contains a))))&&((rk.all (fun a=>a==dp||rQ.contains a))&&(aF 0x38734b4493c840a3060930571550d411601269969d69b81f8238213cd3910c1085 31625170973 fe rk rk)))&&(([dn,dp,bL,bR,aN].all (aN::sP).contains)&&(sP.all (dn::sU).contains)))))&&((((((((sU.all (dp::sC).contains)&&(sC.all (bL::[bR]).contains))&&((f7 qh 13 14 rk)&&(f7 dy 12 14 rn)))&&((rA.all (fun a=>rg.contains a))&&(rA.all (fun a=>rj.contains a))))&&(([dp].all (dp::[]).contains)&&(aF 0x48030118578348260450c38d21180f48e69058668728b88960870a4d26977d565669869971d8db7de81f8a3 jg jd rl rg)))&&(((((aF 0x4803064c13475423c824e0d46da86058440a5c544b jg jg rm rl)&&(aF 0xc08467c780878988a8cb3cc5526d8 fa fa rp ri))&&((aF pf ly ju rh rh)&&(sM.all (4032::[dx]).contains)))&&(([dx].all (dx::[]).contains)&&(aF 0x5005815424834c45c58068878487897ca8cb84c7cd78e80f8908d17928938148557d68d76987196da85e89f860 qk gg a3 a3)))&&((aF 0xc10c53cd3d14865474cb5c950858a5d35576d96dd85f863 13962051597 iu a3 a3)&&(aF 0xc23c825a54e8606d410540b29d5918a371730631848c5493db58a41c3473594cd 26850201600 fk a3 a3))))&&(((((aF 0xc01018468878087897ca8cb3cc40d7927d38148558968d76d871985e89f 31146233885 gg a3 a3)&&(aF mz ek fa a3 a3))&&(([63,4032,dx,dt,dm,dn,bL,bR].all (63::sn).contains)&&(sn.all (dx::ss).contains)))&&((ss.all (4032::sE).contains)&&(sE.all (dt::sR).contains)))&&((sR.all (dm::sB).contains)&&(aF ga qi eb a3 a3))))&&(((((aF 0x6006417456c36827047867c78cb84980888a 56720834560 ix rg rg)&&(aF 0x24b5576dd86304d0d114f08e11000c 201327372 mu ri ri))&&((aF 0x3004413853434023c418c2cd2111cf28e2504865c750b4c958854a55355759559475969d69b71a8df8238218a0 249660 fb ri rg)&&(aF mz ej ez ri rg)))&&((aF 0x2807018851034025841cc64d7d170f64e4d02c67478cb8897c85ca8d26137977957548d67d869981d7db81c89e863 fb iy ru rh)&&(aF fp pc pm a3 a3)))&&((aF 0x4804c15455035c258418c1cd25120f2ce29020b2096126536d7695754716863821 ix iy rn rh)&&(aF 0x4053173cb35d3a334c7006126c665869e7160ca05c0a265354751f3ce0c26d424855a260849 ox qq rh ru)))))&&((((((((aF 0x68020138580350460c18d61178f68e49064664b7c94ca7127178957588db8de pc ox rl rh)&&([dt,dp,bL,aN,dh].all (bL::sN).contains))&&((sN.all (dt::sy).contains)&&(aF 0x3004414053433823c460c74d71164f68e6d02c728b2897928d38977d58148566d96dd71b89f863 nv fm a3 a3)))&&((aF 0x50738b68980a0863576557d60527d941d71b81a89c1183e38a10de40f14c103 216320 mu rl ri)&&(aF 0x68239a70528b41d1118a359760031840328911b70f8a1595641359 kr fk rl rl)))&&((aF 0x18048648c20150708d39369981f50238824354954f2c45ca15045675c8e25c544b 56908533813 nz rl rj)&&(rH.all (fun a=>rl.contains a))))&&(((((aF 0x400c134c3cd4c65475cb48950858a6526d37576156947167d88598dd79b81a89c7de85f 220533 jn rT rx)&&(aF 0x1802012821c32442c528724838d40e40f51359459569971a71b81f8a08a1 1365 455 ri rh))&&((ri.all (fun a=>a==dn||rT.contains a))&&([dn,bL,aN,dh].all (dn::sY).contains)))&&((ri.all (fun a=>a==dh||rG.contains a))&&(sY.all (dh::sf).contains)))&&((ri.all (fun a=>a==bL||rH.contains a))&&(ri.all (fun a=>a==aN||rR.contains a)))))&&((((([dn,bL,bR,aN,dh].all (dn::se).contains)&&(ri.all (fun a=>a==bR||rX.contains a)))&&((f7 el 12 14 ri)&&(aF 0x5c574b8dd48060679858470a89c38d50109368781921f80881a5436c985b ix gv ro ro)))&&((aF 0x8020138550368280438c2cd5cf74e8d02064c96487ca69265375769561479669b85c81e821 158080 qR rl rh)&&(aF 0x48030118560348278450c38d21168f48e81058680728b70978888a4d28176557d681879989d89b7da8dc8a1 jl fq rK rH)))&&((aF 0x2802c12051832421c458c5cd51148f54e4d01c620724b2897127536976156d46568988d981d79b85a7dc81e81f8a38a1 mw fq rI rH)&&(aF 0x21138551708b69d82318c1801d03444d604a65c7e208d20151338769981f20e20224f243 np ig rF rv))))&&(((((sf.all (aN::[bL]).contains)&&(aF ms fl fl ru rh))&&(([4032,bL,bR,aN,dh].all (4032::se).contains)&&(se.all (bL::sX).contains)))&&((sX.all (bR::sD).contains)&&(sD.all (aN::[dh]).contains)))&&(([dh].all (dh::[]).contains)&&(aF 0x7807c18c584388280440e60664774b6c970868a594 pv eh a3 a3)))))=true:=by decide +kernel
lemma H0:((((aF 0x60c7920c12476cd8533d955f68e81410328970f89541b5a17108967518d7 im jl a3 a3)&&(aF 0x2c71885d349475961a45f3633e132042239e141002 14114112 24702092736 a3 a3))&&(aF 0x39021c19825b2dd1d929a0a201e0e116305f120516 ib nv a3 a3))&&((aF 0x3802016835048053466494ca7cb44c7cd80e74f5d08d15d27158978d87d981a8db89c79d8e1 ox pc a3 a3)&&(aF 0x8c58d774b8dd40c88011270659829e3507c405664a4dc1e238d80109368751921f50269480881a8438556c985b 42530242599 ox a3 a3)))=true:=by decide +kernel
lemma i6:((((((((d9 qR 131074 10400 255 0 0 4 Nn)&&(d9 ig 131330 26788 qI 0 0 7 No))&&((d9 1573254 1048834 524420 511 0 0 4 Ma)&&(d9 gz 4358168 10551328 ie 0 0 5 Mb)))&&((d9 fu 4295102465 35433496612 ie 0 0 6 Mc)&&(d9 fo 4325394 8986656 ie 0 0 6 Md)))&&((d9 jm 13170282496 53351628800 eu eo 0x8e3925962 10 Me)&&(d9 qS 4325394 8989856 nq 32 32 7 Mf)))&&(((((d9 ic 33034 25220 ie 0 0 5 Cf)&&(d9 nx 6442582290 51539700900 eg fh 0x9228a2 10 Mg))&&((d9 jw 5243152 1028 255 0 0 4 Mh)&&(d9 kl 268566528 52076544000 255 0 0 4 Mi)))&&((d9 kd 285249536 134283264 255 0 0 4 Mm)&&(d9 js 15037661184 17182580736 fg 2080 2211 8 Mj)))&&((d9 fq qL qg fg fj 0x228e1 8 Mk)&&(d9 lh 15037792256 51550707712 eu fh 0x9618a1 10 Ml))))&&(((((d9 49932 33032 16900 511 0 0 4 Mn)&&(d9 ey 6442582272 34359765120 ie 32 34 7 Mo))&&((d9 ja 5243154 525444 ie 32 33 6 Mp)&&(d9 io qP qw fg fj 0x218e3 8 Mq)))&&((d9 ff qK 17180393476 qI 0 0 7 Mt)&&(d9 gc 6442455360 1073766528 ie 0 0 6 Bp)))&&((d9 rf 4227098 2695168 ie 0 0 5 Ch)&&(d9 jh 2151944211 18254209024 ep 32 33 7 Ci))))&&(((((d9 il 15037661210 17182580740 dq fr 0x229638a2 10 Bq)&&(d9 ow 4624409 10551328 nq 32 32 6 Bs))&&((d9 5326100 5243152 82948 65535 32 32 5 Bt)&&(d9 gi 4580180288 qx ie 32 34 7 Bu)))&&((d9 kp 4585685312 qx nq 32 32 8 Bv)&&(d9 io qP qw fg 32 32 8 Bw)))&&((d9 jn 12885065752 51539689508 fg 32 35 8 By)&&(d9 md 6442451283 18253612164 ep fh 0x8638e1 8 Bz))))=true:=by decide +kernel
lemma i7:((((((((d9 gf 12890177560 17182048260 ep eo 0x922864924 9 Cc)&&(d9 jl 5275928 2180612 fg fj 0x21861 7 Cg))&&((d9 ju 6447694098 17180394628 ep fh 0x8638e1 8 Cj)&&(d9 qN 37195 25220 ep 32 32 6 Cz)))&&((d9 iu qM 1073741956 qI 0 0 5 Da)&&(d9 je qM 35433482404 fg 32 32 6 Db)))&&((d9 jo 6442582034 51539697700 ep 0 0 7 Dc)&&(d9 qs qK 17180483588 fg 32 32 8 Dg)))&&(((((d9 ix 5374224 8473636 ep fj 0x218e1 8 Du)&&(d9 iw 5406746 11100196 eu eo 0x8e48238a4 9 Iq))&&((d9 iw 5406746 11100196 eu fh 0x8238a4 9 Ir)&&(d9 oa 15032549642 34359765668 ed eo 0x8a09238e4 9 Dv)))&&((d9 qb 15033597962 34370773028 ed fh 0x921862 9 Dx)&&(d9 jf 13153337624 17381197316 fg 2080 2147 8 Ee)))&&((d9 ec qD qy eu 32 32 9 Ef)&&(d9 ec qD qy eu fj 0x22921 9 Eg))))&&(((((d9 oe 15300853786 17414840324 ed fr 0x239628a5 10 Ep)&&(d9 ql 12884939072 18253694464 fg 0 0 8 Eu))&&((d9 ib 268599576 qY eg fj 0x248a2 10 Ff)&&(d9 qX 268566784 637627520 0x7ffffff 32 33 6 Fh)))&&((d9 it 6442455363 1073766532 ep fj 0x22861 7 Fj)&&(d9 oj 6727668051 18354365572 ee 0x20820820820820820 0x269248639649a68a4 11 Fp)))&&((d9 qZ 268468506 234972804 eg fj 0x228a0 9 Fq)&&(d9 py 2152075347 52622339232 dr 2080 2080 10 Fr))))&&(((((d9 px 6727799123 53250976932 nr iz 0x278639269e3 12 Fs)&&(d9 qh 15323140443 18491205252 kg 32 32 13 Gq))&&((d9 jd qA qf eu fr 0x248a08a3 9 Bb)&&(d9 jd qA qf eu fj 0x208a3 9 Bc)))&&((d9 qU 285380953 qY ee 32 32 11 He)&&(d9 pm 4358168 10554912 ep 32 32 6 Hn)))&&((d9 qq 6710886418 17280622596 ep 32 32 7 Hl)&&(d9 fq qL qg fg fj 0x21863 8 Hw))))=true:=by decide +kernel
lemma oV:(d9 14646775 5640531 ng ee fh 0x8228a2 9 If)=true:=by decide +kernel
lemma b5:(((((((j5 dw fw ft dr)&&((j5 dy gq gn dz)&&(j5 ea lf kt dq)))&&(j5 er ml lj dr))&&((j5 em qE qa ed)&&(j5 fd mr lu dq)))&&((((j5 dv iv gw ed)&&((j5 fb qH qF ep)&&(j5 ev nl lk ee)))&&((j5 ek oz ou dq)&&(j5 es nm lm dq)))&&((j5 fl qG po dq)&&(j5 c4 gk jc ds))))&&((((j5 ex nj lr dq)&&((j5 ei kx ks dr)&&(j5 ez mj mf dq)))&&(j5 en pa od dq))&&((j5 ef iq ji du)&&(j5 ej oy ot dq))))&&((((j5 fe ni mg dq)&&((j5 eb ir ip et)&&(j5 gg qB qT eg)))&&((j5 el kv kk du)&&(j5 fm pl ng eg)))&&((j5 ew nn ll dq)&&(j5 eh ky km dr))))=true:=by decide +kernel
lemma e5:((((((((((b4 dw eo 0x8a28e39a6 11 Mr)&&(b4 dy 32 33 12 Ms))&&(b4 ea fj 0x228a2 10 Mu))&&(b4 dy 32 33 12 Mv))&&((((b4 dy 32 33 12 Bo)&&(b4 er 32 32 11 Br))&&(b4 er gr 0x249a28a69629a4 11 Bx))&&(b4 em eo 0x9618e1963 10 Ca)))&&((((b4 er 32 32 11 Cb)&&(b4 em 32 32 10 Cd))&&(b4 er 32 32 11 Ce))&&(b4 ea 32 33 9 Ck)))&&((((b4 ea 32 32 9 Cl)&&(b4 ea 32 33 9 Cm))&&(b4 ea 32 33 9 Cn))&&(b4 ea fj 0x218e4 9 Co)))&&(((((((b4 fd fj 0x22924 9 Cp)&&(b4 fd 32 32 9 Cq))&&(b4 fd 2080 2210 9 Cr))&&(b4 fd 32 33 9 Cs))&&((((b4 fd fh 0x923922 9 Ct)&&(b4 er rc rb 11 Cu))&&(b4 dy 32 32 12 Cv))&&(b4 dy 32 33 12 Cw)))&&((((b4 dy 32 33 12 Cx)&&(b4 dy 32 34 12 Cy))&&(b4 em fj 0x208a2 9 Dd))&&(b4 dv 32 33 9 De)))&&((((b4 dv 32 33 9 Df)&&(b4 dv 32 32 9 Dh))&&(b4 dv fh 0x8e38a3 9 Di))&&(b4 fb 2080 2145 8 Dj))))&&(((((((b4 fb 32 32 8 Dk)&&(b4 fb 32 32 8 Dl))&&(b4 fb 2080 2144 8 Is))&&(b4 fb 2080 2145 8 It))&&((((b4 dv 32 32 9 Dm)&&(b4 dv 32 32 9 Dn))&&(b4 dv fh 0x862924 9 Do))&&(b4 dv fh 0x8228a4 9 En)))&&((((b4 dv fy 0x9218e38a38e38e1 9 Ih)&&(b4 dv gr 0x218e38a38e38e1 9 Ii))&&(b4 dy fy 0x8a38e39679a4965 12 Dp))&&(b4 dy 32 32 12 Dq)))&&((((b4 dy 32 33 12 Dr)&&(b4 dw 32 32 10 Ds))&&(b4 dw 32 32 10 Dt))&&(b4 dw 32 32 10 Dw))))&&(((((((b4 dw 32 32 10 Dy)&&(b4 dw 32 33 10 Dz))&&(b4 dw 32 32 10 Ea))&&(b4 dw 32 32 10 Eb))&&((((b4 dw eo 0x8a49638a4 10 Ec)&&(b4 dw 2080 2080 10 Ed))&&(b4 dw 32 32 10 Eh))&&(b4 dw 32 33 10 Ei)))&&((((b4 dw 32 32 10 Ej)&&(b4 dw 32 32 10 Ek))&&(b4 dw 32 32 10 El))&&(b4 dw fy 0x8e49238a48e4924 10 Em)))&&((((b4 dy gr 0x238e39e29a48e1 12 Eo)&&(b4 ev 32 32 11 Eq))&&(b4 ev 32 32 11 Er))&&(b4 ev 32 32 11 Es))))=true:=by decide +kernel
lemma e6:((((((((((b4 ev 32 32 11 Et)&&(b4 ek 32 32 9 Ev))&&(b4 ek 32 33 9 Ew))&&(b4 ek 32 32 9 Ex))&&((((b4 ek 2080 2274 9 Ey)&&(b4 es 32 33 9 Ez))&&(b4 es 32 32 9 Fa))&&(b4 es 32 33 9 Fb)))&&((((b4 es 32 33 9 Fc)&&(b4 es 2080 2148 9 Fd))&&(b4 ev kz 0x8618629a69a5963961 11 Fe))&&(b4 fl fr 0x228238a3 9 Fg)))&&((((b4 c4 eo 0x924924964 14 Fi)&&(b4 ex fr 0x22863862 9 Fk))&&(b4 ex 32 33 9 Fl))&&(b4 ex fh 0x8a3922 9 Fm)))&&(((((((b4 ex 32 33 9 Fn)&&(b4 ex fj 0x23922 9 Fo))&&(b4 ei 32 32 10 Ft))&&(b4 ei 32 32 10 Fu))&&((((b4 ez 32 32 9 Fv)&&(b4 ez 32 33 9 Fw))&&(b4 ez 32 33 9 Fx))&&(b4 ez 32 32 9 Fy)))&&((((b4 ez fj 0x23862 9 Fz)&&(b4 ei 2080 2080 10 Ga))&&(b4 ei 2080 2145 10 Gb))&&(b4 en fr 0x228628a2 8 In)))&&((((b4 en eo 0x7e28a28a2 8 Bd)&&(b4 en fr qW 8 Bg))&&(b4 en fr qW 8 Bh))&&(b4 ei gr 0x228e0821924922 10 Il))))&&(((((((b4 ei eo 0x821924922 10 Im)&&(b4 c4 fr 0x25963925 14 Gc))&&(b4 ef 32 33 12 Gd))&&(b4 ef 32 33 12 Ge))&&((((b4 ef 32 32 12 Gf)&&(b4 ef 32 33 12 Gg))&&(b4 ef 32 33 12 Gh))&&(b4 ej 32 32 9 Gi)))&&((((b4 ej 32 33 9 Gj)&&(b4 ej fh 0x862921 9 Io))&&(b4 ej fh 0x862922 9 Ip))&&(b4 fe 32 33 9 Gk)))&&((((b4 fe 32 33 9 Gl)&&(b4 fe fj 0x228e2 9 Gm))&&(b4 fe fh 0x8e2922 9 Gn))&&(b4 fe fj 0x22922 9 Go))))&&(((((((b4 ef gh qV 12 Gp)&&(b4 eb 32 32 10 Gr))&&(b4 eb 32 32 10 Gs))&&(b4 eb 2080 2080 10 Gt))&&((((b4 eb 32 32 10 Gu)&&(b4 eb 32 33 10 Gv))&&(b4 eb 32 32 10 Gw))&&(b4 eb 32 32 10 Gx)))&&((((b4 eb 32 33 10 Gy)&&(b4 gg iz 0x208a18628a2 8 Ba))&&(b4 gg iz 0x218a18628a2 8 Be))&&(b4 gg eo 0x8a18628a2 8 Bf)))&&((((b4 eb 0x820820820820 0x8619248a4861 10 Gz)&&(b4 c4 fy 0x9e89a5924965963 14 Ha))&&(b4 el 32 33 12 Hb))&&(b4 el 32 33 12 Hc))))=true:=by decide +kernel
lemma j8:(((((((b4 el 32 33 12 Hd)&&((b4 el 32 32 12 Hf)&&(b4 el 32 33 12 Hg)))&&(b4 fm 32 32 8 Hh))&&((b4 fm 32 33 8 Hi)&&(b4 fm fh 0x8628e2 8 Hj)))&&((((b4 fm 32 32 8 Hk)&&((b4 fm 32 32 8 Hm)&&(b4 fm fj 0x218a2 8 Ho)))&&((b4 ew 32 33 9 Hp)&&(b4 ew fr 0x208a2924 9 Hq)))&&((b4 ew 32 33 9 Hr)&&(b4 ew 32 32 9 Hs))))&&((((b4 ew 2080 2340 9 Ht)&&((b4 el kz 0x8a38a28e39679a48a2 12 Hu)&&(b4 eh 2080 2145 10 Hv)))&&((b4 fl 32 32 9 Hx)&&(b4 fl 32 32 9 Hy)))&&((b4 fl 32 33 9 Hz)&&(b4 fl eo 0x8e38e3921 9 Ia))))&&((((b4 eh 2080 2080 10 Ib)&&((b4 eh 32 32 10 Ic)&&(b4 eh 32 32 10 Id)))&&((b4 eh iz 0x218249248e2 10 Ij)&&(b4 eh eo 0x8249248e2 10 Ik)))&&((b4 c4 fy 0x9e49a4923926963 14 Ie)&&(b4 c4 fx pb 14 Ig))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma n6:(((((((a6 qR 131074 10400 255 0 0 4 [] Nn rh)&&(a6 ig 131330 26788 qI 0 0 7 [] No rv))&&(a6 1573254 1048834 524420 511 0 0 4 [] Ma rh))&&(a6 gz 4358168 10551328 ie 0 0 5 [] Mb a3))&&((((a6 fu 4295102465 35433496612 ie 0 0 6 [] Mc rl)&&(a6 fo 4325394 8986656 ie 0 0 6 [] Md rg))&&(a6 qS 4325394 8989856 nq 32 32 7 [] Mf rg))&&(a6 ic 33034 25220 ie 0 0 5 [] Cf a3)))&&((((a6 jw 5243152 1028 255 0 0 4 [] Mh rh)&&(a6 kl 268566528 52076544000 255 0 0 4 [] Mi rg))&&(a6 kd 285249536 134283264 255 0 0 4 [] Mm rg))&&(a6 js 15037661184 17182580736 fg 2080 2211 8 [] Mj rE)))&&((((a6 fq qL qg fg fj 0x228e1 8 [] Mk rv)&&(a6 lh 15037792256 51550707712 eu fh 0x9618a1 10 [] Ml rE))&&(a6 49932 33032 16900 511 0 0 4 [] Mn ri))&&(a6 ey 6442582272 34359765120 ie 32 34 7 [] Mo rt)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma n7:(((((((a6 ja 5243154 525444 ie 32 33 6 [] Mp rh)&&(a6 io qP qw fg fj 0x218e3 8 [] Mq rz))&&(a6 dy gq gn dz 32 33 12 [] Ms sd))&&(a6 ff qK 17180393476 qI 0 0 7 [] Mt rr))&&((((a6 ea lf kt dq fj 0x228a2 10 [] Mu rr)&&(a6 dy gq gn dz 32 33 12 [] Mv sc))&&(a6 dy gq gn dz 32 33 12 [aN] Bo rZ))&&(a6 gc 6442455360 1073766528 ie 0 0 6 [] Bp rH)))&&((((a6 rf 4227098 2695168 ie 0 0 5 [] Ch rh)&&(a6 jh 2151944211 18254209024 ep 32 33 7 [] Ci rh))&&(a6 er ml lj dr 32 32 11 [] Br rx))&&(a6 ow 4624409 10551328 nq 32 32 6 [] Bs a3)))&&((((a6 5326100 5243152 82948 65535 32 32 5 [] Bt rh)&&(a6 gi 4580180288 qx ie 32 34 7 [] Bu ry))&&(a6 kp 4585685312 qx nq 32 32 8 [] Bv ry))&&(a6 io qP qw fg 32 32 8 [] Bw ry)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t6:(((((a6 jn 12885065752 51539689508 fg 32 35 8 [] By rx)&&(a6 em qE qa ed eo 0x9618e1963 10 [] Ca rB))&&((a6 er ml lj dr 32 32 11 sp Cb rB)&&((a6 em qE qa ed 32 32 10 [] Cd rx)&&(a6 er ml lj dr 32 32 11 so Ce rI))))&&((a6 jl 5275928 2180612 fg fj 0x21861 7 [] Cg a3)&&((a6 ju 6447694098 17180394628 ep fh 0x8638e1 8 [] Cj rh)&&(a6 ea lf kt dq 32 33 9 [] Ck rK))))&&((a6 ea lf kt dq 32 32 9 [aN] Cl rJ)&&((a6 ea lf kt dq 32 33 9 sf Cm rC)&&(a6 ea lf kt dq 32 33 9 sl Cn rP))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma n8:(((((((a6 fd mr lu dq fj 0x22924 9 [] Cp rB)&&(a6 fd mr lu dq 32 32 9 [bR] Cq rt))&&(a6 fd mr lu dq 2080 2210 9 [bR,dh] Cr rN))&&(a6 fd mr lu dq 32 33 9 sV Cs rA))&&((((a6 dy gq gn dz 32 32 12 sf Cv rL)&&(a6 dy gq gn dz 32 33 12 si Cw rU))&&(a6 dy gq gn dz 32 33 12 se Cx rO))&&(a6 dy gq gn dz 32 34 12 sH Cy rY)))&&((((a6 qN 37195 25220 ep 32 32 6 [] Cz a3)&&(a6 iu qM 1073741956 qI 0 0 5 [] Da a3))&&(a6 je qM 35433482404 fg 32 32 6 [] Db a3))&&(a6 jo 6442582034 51539697700 ep 0 0 7 [] Dc rj)))&&((((a6 em qE qa ed fj 0x208a2 9 [] Dd rn)&&(a6 dv iv gw ed 32 33 9 [dm] De rv))&&(a6 dv iv gw ed 32 33 9 s4 Df rA))&&(a6 qs qK 17180483588 fg 32 32 8 [] Dg rr)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma n9:(((((((a6 dv iv gw ed 32 32 9 su Dh rC)&&(a6 dv iv gw ed fh 0x8e38a3 9 [63,4032,dx,dm] Di rj))&&(a6 fb qH qF ep 2080 2145 8 [] Dj rM))&&(a6 fb qH qF ep 32 32 8 [aN] Dk rD))&&((((a6 fb qH qF ep 32 32 8 sf Dl rA)&&(a6 fb qH qF ep 2080 2144 8 sl Is rt))&&(a6 fb qH qF ep 2080 2145 8 sK It rg))&&(a6 dv iv gw ed 32 32 9 [] Dm ro)))&&((((a6 dv iv gw ed 32 32 9 [] Dn rq)&&(a6 ix 5374224 8473636 ep fj 0x218e1 8 [] Du rg))&&(a6 dv iv gw ed fh 0x8228a4 9 [] En rg))&&(a6 dy gq gn dz 32 32 12 sp Dq rt)))&&((((a6 dy gq gn dz 32 33 12 so Dr rF)&&(a6 iw 5406746 11100196 eu eo 0x8e48238a4 9 [] Iq rB))&&(a6 iw 5406746 11100196 eu fh 0x8238a4 9 [bR] Ir rg))&&(a6 dw fw ft dr 32 32 10 [] Ds rp)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o2:(((((((a6 dw fw ft dr 32 32 10 [dm] Dt rn)&&(a6 oa 15032549642 34359765668 ed eo 0x8a09238e4 9 [] Dv rg))&&(a6 dw fw ft dr 32 32 10 sp Dw rK))&&(a6 dw fw ft dr 32 32 10 sT Dy rI))&&((((a6 dw fw ft dr 32 33 10 sO Dz rF)&&(a6 dw fw ft dr 32 32 10 sF Ea rP))&&(a6 dw fw ft dr 32 32 10 sw Eb rC))&&(a6 dw fw ft dr 2080 2080 10 sZ Ed rg)))&&((((a6 jf 13153337624 17381197316 fg 2080 2147 8 [] Ee rx)&&(a6 ec qD qy eu 32 32 9 [] Ef rx))&&(a6 dw fw ft dr 32 32 10 sh Eh rm))&&(a6 dw fw ft dr 32 33 10 sJ Ei ro)))&&((((a6 dw fw ft dr 32 32 10 sx Ej rj)&&(a6 dw fw ft dr 32 32 10 sq Ek rq))&&(a6 dw fw ft dr 32 32 10 sk El ru))&&(a6 ev nl lk ee 32 32 11 [] Eq rV)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o3:(((((((a6 ev nl lk ee 32 32 11 [dm] Er rO)&&(a6 ev nl lk ee 32 32 11 sp Es rA))&&(a6 ev nl lk ee 32 32 11 so Et rC))&&(a6 ek oz ou dq 32 32 9 [] Ev rM))&&((((a6 ek oz ou dq 32 33 9 [aN] Ew rB)&&(a6 ek oz ou dq 32 32 9 sA Ex rD))&&(a6 es nm lm dq 32 33 9 [] Ez rK))&&(a6 es nm lm dq 32 32 9 [aN] Fa rF)))&&((((a6 es nm lm dq 32 33 9 sD Fb rC)&&(a6 es nm lm dq 32 33 9 sy Fc rJ))&&(a6 ib 268599576 qY eg fj 0x248a2 10 [] Ff rR))&&(a6 fl qG po dq fr 0x228238a3 9 [] Fg rg)))&&((((a6 qX 268566784 637627520 0x7ffffff 32 33 6 [] Fh ri)&&(a6 it 6442455363 1073766532 ep fj 0x22861 7 [] Fj rg))&&(a6 ex nj lr dq fr 0x22863862 9 [] Fk rD))&&(a6 ex nj lr dq 32 33 9 [bL] Fl rt)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o4:(((((((a6 ex nj lr dq fh 0x8a3922 9 sL Fm rN)&&(a6 ex nj lr dq 32 33 9 sW Fn rA))&&(a6 py 2152075347 52622339232 dr 2080 2080 10 [] Fr rj))&&(a6 ei kx ks dr 32 32 10 [] Ft ru))&&((((a6 ei kx ks dr 32 32 10 [aN] Fu rl)&&(a6 ez mj mf dq 32 32 9 [] Fv rD))&&(a6 ez mj mf dq 32 33 9 [bL] Fw rB))&&(a6 ez mj mf dq 32 33 9 sC Fx rN)))&&((((a6 ez mj mf dq 32 32 9 sB Fy rM)&&(a6 ez mj mf dq fj 0x23862 9 sg Fz rg))&&(a6 ei kx ks dr 2080 2080 10 sf Ga rm))&&(a6 ei kx ks dr 2080 2145 10 si Gb rq)))&&((((a6 en pa od dq fr 0x228628a2 8 [] In ri)&&(a6 en pa od dq eo 0x7e28a28a2 8 [4032] Bd rg))&&(a6 en pa od dq fr qW 8 sM Bg rp))&&(a6 en pa od dq fr qW 8 su Bh a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o5:(((((((a6 ei kx ks dr gr 0x228e0821924922 10 sg Il rh)&&(a6 ei kx ks dr eo 0x821924922 10 [63,dn,bL,bR,aN] Im a3))&&(a6 ef iq ji du 32 33 12 [] Gd rW))&&(a6 ef iq ji du 32 33 12 [bR] Ge ry))&&((((a6 ef iq ji du 32 32 12 sC Gf rQ)&&(a6 ef iq ji du 32 33 12 sU Gg rS))&&(a6 ef iq ji du 32 33 12 sP Gh rz))&&(a6 ej oy ot dq 32 32 9 [] Gi rq)))&&((((a6 ej oy ot dq 32 33 9 [dn,bR] Gj rz)&&(a6 ej oy ot dq fh 0x862921 9 sA Io ry))&&(a6 fe ni mg dq 32 33 9 [] Gk rz))&&(a6 fe ni mg dq 32 33 9 [aN] Gl ry)))&&((((a6 fe ni mg dq fj 0x228e2 9 sf Gm rQ)&&(a6 fe ni mg dq fh 0x8e2922 9 sl Gn rS))&&(a6 qh 15323140443 18491205252 kg 32 32 13 [] Gq rk))&&(a6 jd qA qf eu fr 0x248a08a3 9 [] Bb rA)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o6:(((((((a6 jd qA qf eu fj 0x208a3 9 [dp] Bc rg)&&(a6 eb ir ip et 32 32 10 [] Gr rl))&&(a6 eb ir ip et 32 32 10 [bL] Gs rm))&&(a6 eb ir ip et 2080 2080 10 sC Gt rq))&&((((a6 eb ir ip et 32 32 10 sB Gu rp)&&(a6 eb ir ip et 32 33 10 sR Gv rn))&&(a6 eb ir ip et 32 32 10 sE Gw ri))&&(a6 eb ir ip et 32 32 10 ss Gx rg)))&&((((a6 eb ir ip et 32 33 10 sn Gy rh)&&(a6 gg qB qT eg iz 0x208a18628a2 8 [] Ba rg))&&(a6 gg qB qT eg iz 0x218a18628a2 8 [dx] Be ri))&&(a6 el kv kk du 32 33 12 [] Hb rR)))&&((((a6 el kv kk du 32 33 12 [aN] Hc rH)&&(a6 el kv kk du 32 33 12 sf Hd rX))&&(a6 qU 285380953 qY ee 32 32 11 [] He rG))&&(a6 el kv kk du 32 32 12 si Hf rG)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma n5:(((((((a6 el kv kk du 32 33 12 se Hg rT)&&(a6 fm pl ng eg 32 32 8 [] Hh ru))&&(a6 fm pl ng eg 32 33 8 [aN] Hi ro))&&(a6 pm 4358168 10554912 ep 32 32 6 [] Hn a3))&&((((a6 fm pl ng eg fh 0x8628e2 8 sD Hj rj)&&(a6 fm pl ng eg 32 32 8 sy Hk rn))&&(a6 qq 6710886418 17280622596 ep 32 32 7 [] Hl ru))&&(a6 fm pl ng eg 32 32 8 sN Hm rl)))&&((((a6 ew nn ll dq 32 33 9 [] Hp rR)&&(a6 ew nn ll dq fr 0x208a2924 9 [] Hq rl))&&(a6 ew nn ll dq 32 33 9 sf Hr rG))&&(a6 ew nn ll dq 32 32 9 sY Hs rT)))&&((((a6 eh ky km dr 2080 2145 10 [] Hv ro)&&(a6 fq qL qg fg fj 0x21863 8 [] Hw rH))&&(a6 fl qG po dq 32 32 9 [bL] Hx rK))&&(a6 fl qG po dq 32 32 9 sf Hy rI)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z6:((((a6 fl qG po dq 32 33 9 si Hz rF)&&((a6 eh ky km dr 2080 2080 10 [dh] Ib ru)&&(a6 eh ky km dr 32 32 10 sD Ic rm)))&&((a6 eh ky km dr 32 32 10 sX Id rl)&&(a6 eh ky km dr iz 0x218249248e2 10 se Ij ri)))&&((a6 eh ky km dr eo 0x8249248e2 10 [4032,bL,bR,aN,dh] Ik a3)&&(a6 14646775 5640531 ng ee fh 0x8228a2 9 [] If a3)))=true:=by decide +kernel
lemma s0:V qR rh 4:=e7 (N (H (H i6))) a4 (H (H n6))
lemma q9:V ig rv 7:=e7 (O (H (H i6))) a4 (F (H n6))
abbrev tY:=H (H a8)
lemma pZ:V 56707203072 ry 7:=Z (N (H tY)) q9
lemma oZ:V 40349204480 rl 4:=Z (O (H tY)) s0
lemma pA:V 1573254 rh 4:=e7 (N (F (H i6))) a4 (E (H n6))
lemma pB:V 22900899840 rl 4:=Z (N (F tY)) pA
lemma z8:d4 gz 5:=u8 (O (F (H i6))) a4 (G (H n6))
lemma N1:d4 ja 5:=e0 (Z (O (F tY)) (c9 z8))
lemma W3:d4 oo 5:=e0 (Z (N (E tY)) (c9 N1))
lemma pC:d4 14176800768 5:=e0 (Z (O (E tY)) (c9 W3))
lemma Mw:V fu rl 6:=e7 (N (E (H i6))) a4 (H (F n6))
lemma Mx:V qd rl 6:=Z (N (G tY)) Mw
lemma v9:V fo rg 6:=e7 (O (E (H i6))) a4 (F (F n6))
lemma H3:V ey rg 6:=Z (O (G tY)) v9
abbrev tp:=F (H a8)
lemma pD:V lx rk 6:=Z (N (H tp)) H3
set_option maxHeartbeats 0 in
lemma oW:a6 jm 13170282496 53351628800 eu eo 0x8e3925962 10 [] Me ry=true:=by decide +kernel
abbrev uK:=N (F tp)
lemma My:V jm ry 10:=e7 (N (G (H i6))) (J pZ (J (d0 (O (H tp)) oZ) (J (d0 (O (H tp)) pB) (J (b7 3823 pC) (J (d0 (O (H tp)) Mx) (J (d0 uK pD) a4)))))) oW
lemma Mz:V fc sd 10:=Z (O (F tp)) My
lemma pE:U c4 sd 14 sd:=g3 g1 g4 (N (E tp)) Mz
lemma pF:V ig rG 7:=Z (O (E tp)) q9
lemma Na:V np rG 7:=Z (N (G tp)) q9
lemma pG:V fo ro 6:=Z (O (G tp)) v9
lemma Nb:V qS rg 7:=e7 (O (G (H i6))) (J v9 a4) (E (F n6))
abbrev tZ:=E (H a8)
lemma pH:V 57982283136 ro 7:=Z (N (H tZ)) Nb
lemma q8:d4 ic 5:=u8 (N (H (F i6))) a4 (G (F n6))
lemma C2:d4 fo 5:=e0 (Z (O (H tZ)) (c9 q8))
lemma Kb:d4 kh 5:=e0 (Z (N (F tZ)) (c9 C2))
set_option maxHeartbeats 0 in
lemma oX:a6 nx 6442582290 51539700900 eg fh 0x9228a2 10 [] Mg rG=true:=by decide +kernel
lemma Nc:V nx rG 10:=e7 (O (H (F i6))) (J pF (J Na (J (d0 (O (F tZ)) pH) (J (b7 2045 Kb) a4)))) oX
lemma pI:V 58888249398 (B 2031) 10:=Z (N (E tZ)) Nc
lemma pJ:U c4 (B 2031) 14 (B 2031):=g3 g1 g4 (O (E tZ)) pI
lemma u4:V jw rh 4:=e7 (N (F (F i6))) a4 (H (E n6))
lemma Nd:V pu rl 4:=Z (N (G tZ)) u4
lemma N2:V kl rg 4:=e7 (O (F (F i6))) a4 (F (E n6))
lemma W6:V kd rg 4:=e7 (N (E (F i6))) a4 (E (E n6))
lemma R7:V og rp 4:=Z (O (G tZ)) W6
abbrev tA:=G (H a8)
lemma Kc:d4 qn 5:=e0 (Z (N (H tA)) (c9 q8))
lemma H4:V js rE 8:=e7 (O (E (F i6))) (J (d0 (O (H tA)) R7) (J (b7 3039 Kc) a4)) (G (E n6))
lemma pK:V 53700403200 rE 7:=Z (N (F tA)) q9
lemma s7:V ic ri 6:=Z (O (F tA)) v9
lemma W4:V ik rj 6:=Z (N (E tA)) s7
lemma Nf:V qJ rj 4:=Z (O (E tA)) u4
lemma G5:d4 ey 5:=e0 (Z (N (G tA)) (c9 q8))
lemma H5:V fq rv 8:=e7 (N (G (F i6))) (J (d0 (O (G tA)) W4) (J (d0 (O (G tA)) Nf) (J (b7 3965 G5) a4))) (H (G n6))
abbrev tR:=H (F a8)
lemma pL:V 64440483840 rE 8:=Z (N (H tR)) H5
lemma pM:V 60144222208 ru 4:=Z (O (H tR)) s0
lemma W5:V lh rE 10:=e7 (O (G (F i6))) (J H4 (J pK (J pL (J (d0 (N (F tR)) pM) a4)))) (F (G n6))
lemma z9:V fc rO 10:=Z (O (F tR)) W5
lemma Ng:V fc rU 10:=Z (N (E tR)) z9
lemma pN:U c4 rU 14 rU:=g3 g1 g4 (O (E tR)) Ng
lemma A0:V kf rh 4:=Z (N (G tR)) W6
lemma H6:V ov rg 4:=Z (O (G tR)) A0
abbrev tB:=F (F a8)
lemma C7:V 455 rh 4:=Z (N (H tB)) A0
lemma N3:V lq rg 4:=Z (O (H tB)) C7
lemma pO:V 49932 ri 4:=e7 (N (H (E i6))) a4 (E (G n6))
lemma Nh:V qe rg 4:=Z (N (F tB)) pO
lemma C8:V ey rt 7:=e7 (O (H (E i6))) (J (d0 (O (F tB)) Nh) a4) (G (G n6))
lemma pP:V kh rt 7:=Z (N (E tB)) C8
lemma Ni:V fo rt 7:=Z (O (E tB)) C8
lemma W7:V oq rk 4:=Z (N (G tB)) N2
lemma H7:V lg rl 4:=Z (O (G tB)) C7
abbrev tw:=E (F a8)
lemma C9:V la rk 4:=Z (N (H tw)) H7
lemma A3:V ja rh 6:=e7 (N (F (E i6))) (J u4 a4) (H (H n7))
lemma H8:V fk rg 6:=Z (O (H tw)) A3
lemma N4:V gi rk 6:=Z (N (F tw)) H8
abbrev uL:=O (F tw)
lemma W8:V io rz 8:=e7 (O (F (E i6))) (J (d0 uL W7) (J (d0 uL C9) (J (d0 uL N4) a4))) (F (H n7))
lemma pQ:V 37590282275 rt 8:=Z (N (E tw)) W8
lemma pR:V 60144451640 rt 8:=Z (O (E tw)) W8
set_option maxHeartbeats 0 in
lemma oY:a6 dw fw ft dr eo 0x8a28e39a6 11 [] Mr rt=true:=by decide +kernel
abbrev ti:=H (H b5)
lemma Nj:V dw rt 11:=e7 (b6 ti (H (H (H e5)))) (J (d0 (O (F tB)) H6) (J (d0 (O (F tB)) N3) (J pP (J Ni (J pQ (J pR a4)))))) oY
lemma pS:U c4 rt 14 rt:=g3 g1 g4 (N (G tw)) Nj
lemma Nk:V ib rG 10:=Z (O (G tw)) Nc
abbrev ua:=G (F a8)
lemma pT:U c4 rG 14 rG:=g3 g1 g4 (N (H ua)) Nk
lemma Nl:V iw rF 10:=Z (O (H ua)) W5
lemma pU:U c4 rF 14 rF:=g3 g1 g4 (N (F ua)) Nl
abbrev tg:=F (H b5)
lemma pV:U dy sd 12 []:=c0 (b6 (N tg) (F (H (H e5)))) (J Mz a4) (E (H n7))
lemma t7:V ff rr 7:=e7 (N (E (E i6))) a4 (G (H n7))
lemma W9:V gy rz 7:=Z (O (F ua)) C8
lemma pW:V kq rr 7:=Z (N (E ua)) W9
lemma pX:V nh rr 7:=Z (O (E ua)) t7
lemma H9:V ea rr 10:=e7 (b6 (O tg) (E (H (H e5)))) (J t7 (J pW (J pX a4))) (H (F n7))
lemma Nm:V il sc 10:=Z (N (G ua)) H9
lemma pY:U dy sc 12 []:=c0 (b6 (N tg) (G (H (H e5)))) (J Nm a4) (F (F n7))
lemma Iu:V ii rZ 10:=Z (O (G ua)) H9
lemma Vo:U dy rZ 12 [aN]:=c0 (b6 (N tg) (H (F (H e5)))) (J Iu a4) (E (F n7))
abbrev tS:=H (E a8)
lemma Vp:V lz rr 7:=Z (N (H tS)) t7
lemma K9:V gc rH 6:=e7 (O (E (E i6))) a4 (G (F n7))
lemma Vq:V gp rr 6:=Z (O (H tS)) K9
lemma Jc:V rf rh 5:=e7 (N (G (E i6))) a4 (H (E n7))
lemma Jd:V qv rh 5:=Z (N (F tS)) Jc
lemma B8:V jh rh 7:=e7 (O (G (E i6))) (J Jd a4) (F (E n7))
lemma Jw:V qz rp 7:=Z (O (F tS)) B8
set_option maxHeartbeats 0 in
lemma Ty:a6 il 15037661210 17182580740 dq fr 0x229638a2 10 [] Bq rr=true:=by decide +kernel
lemma S1:V il rr 10:=e7 (N (H (G i6))) (J t7 (J Vp (J Vq (J (d0 (N (E tS)) R7) (J (d0 (N (E tS)) Jw) a4))))) Ty
lemma Vr:V ii rx 10:=Z (O (E tS)) S1
abbrev uM:=E (H b5)
lemma Vs:U er rx 11 []:=c0 (b6 uM (F (F (H e5)))) (J Vr a4) (E (E n7))
lemma L1:d4 ow 6:=u8 (O (H (G i6))) (J z8 a4) (G (E n7))
lemma L2:V mo rm 4:=Z (N (G tS)) H7
lemma Vt:V 47256354860 rL 8:=Z (O (G tS)) H4
lemma Vu:V 5326100 rh 5:=e7 (N (F (G i6))) (J u4 a4) (H (G n7))
abbrev tq:=F (E a8)
lemma Iv:V pw rm 5:=Z (N (H tq)) Vu
lemma Iw:V qC rm 4:=Z (O (H tq)) u4
lemma F5:V gi ry 7:=e7 (O (F (G i6))) (J (d0 uK C9) a4) (F (G n7))
lemma Vv:V kp ry 8:=e7 (N (E (G i6))) (J F5 a4) (E (G n7))
lemma Vw:V 7720989 rL 8:=Z (N (F tq)) Vv
lemma Vx:V io ry 8:=e7 (O (E (G i6))) (J F5 a4) (G (G n7))
lemma Vy:V 61218459648 rL 8:=Z (O (F tq)) Vx
lemma L3:V mm rm 4:=Z (N (E tq)) H7
lemma F7:V fs rq 6:=Z (O (E tq)) A3
lemma S8:V gp rm 6:=Z (N (G tq)) F7
set_option maxHeartbeats 0 in
lemma Tz:a6 er ml lj dr gr 0x249a28a69629a4 11 [dm] Bx rL=true:=by decide +kernel
abbrev uE:=O (G tq)
lemma Vz:U er rL 11 [dm]:=c0 (b6 uM (E (F (H e5)))) (J (b7 3575 L1) (J (d0 uE L2) (J Vt (J (d0 uE Iv) (J (d0 uE Iw) (J Vw (J Vy (J (d0 uE L3) (J (d0 uE S8) a4))))))))) Tz
abbrev tr:=E (E a8)
lemma L5:V gz rg 6:=Z (N (H tr)) A3
lemma S2:V oh rp 4:=Z (O (H tr)) H7
abbrev uH:=N (F tr)
lemma Ix:V jn rx 8:=e7 (N (G (G i6))) (J (d0 uH S2) a4) (N (H t6))
lemma Wa:V jn rB 8:=Z (O (F tr)) Ix
lemma Wb:V lp rg 6:=Z (N (E tr)) H8
lemma Iy:V qt rh 6:=Z (O (E tr)) A3
lemma L6:V me rh 4:=Z (N (G tr)) C7
lemma Iz:V kr rh 6:=Z (O (G tr)) A3
set_option maxHeartbeats 0 in
lemma Ua:a6 md 6442451283 18253612164 ep fh 0x8638e1 8 [] Bz rh=true:=by decide +kernel
lemma S3:V md rh 8:=e7 (O (G (G i6))) (J Iy (J L6 (J C7 (J Iz a4)))) Ua
abbrev th:=G (E a8)
lemma F6:V kn rg 8:=Z (N (H th)) S3
lemma S4:V jt rn 8:=Z (O (H th)) F6
lemma Ja:V gf rm 8:=Z (N (F th)) S4
lemma S5:V oc rj 4:=Z (O (F th)) Nh
lemma S6:V re rm 4:=Z (N (E th)) S5
abbrev ub:=G (H b5)
abbrev uF:=O (E th)
lemma S7:V em rB 10:=e7 (b6 (N ub) (G (F (H e5)))) (J (d0 uF L5) (J (d0 (N (G th)) L3) (J Wa (J (d0 uF Wb) (J (d0 (N (G th)) Ja) (J (d0 (N (G th)) S6) a4)))))) (O (H t6))
lemma Wc:U er rB 11 sp:=c0 (b6 uM (H (E (H e5)))) (J S7 a4) (N (F t6))
lemma Wd:V lz rx 7:=Z (O (G th)) t7
set_option maxHeartbeats 0 in
lemma Ub:a6 gf 12890177560 17182048260 ep eo 0x922864924 9 [] Cc rx=true:=by decide +kernel
abbrev tx:=H (G a8)
abbrev uN:=N (H tx)
lemma S9:V gf rx 9:=e7 (N (H (H i7))) (J (d0 uH S2) (J (d0 uN L3) (J (d0 uN L2) (J Wd (J (d0 uN S8) (J (d0 uH R7) a4)))))) Ub
lemma We:V em rx 10:=e7 (b6 (N ub) (F (E (H e5)))) (J S9 a4) (N (O (F t6)))
lemma Jb:V em rI 10:=Z (O (H tx)) We
lemma Wf:U er rI 11 so:=c0 (b6 uM (E (E (H e5)))) (J Jb a4) (O (O (F t6)))
lemma F8:d4 pk 5:=e0 (Z (N (F tx)) (c9 N1))
lemma T0:d4 rd 5:=e0 (Z (O (F tx)) (c9 z8))
lemma z7:d4 ph 5:=e0 (Z (N (E tx)) (c9 q8))
lemma x9:d4 jl 7:=u8 (O (H (H i7))) (J F8 (J T0 (J z7 a4))) (N (E t6))
lemma T1:d4 ol 7:=e0 (Z (O (E tx)) (c9 x9))
lemma T2:d4 oi 7:=e0 (Z (N (G tx)) (c9 T1))
lemma B7:d4 jq 7:=e0 (Z (O (G tx)) (c9 T2))
abbrev uc:=F (G a8)
lemma T3:d4 mw 7:=e0 (Z (N (H uc)) (c9 B7))
lemma Wg:V 7340060 rm 4:=Z (O (H uc)) Nd
lemma Wh:V 31138631709 rm 7:=Z (N (F uc)) B8
lemma F9:V ju rh 8:=e7 (N (F (H i7))) (J A3 (J u4 (J L6 (J Iy a4)))) (N (O (E t6)))
lemma T4:V gf rn 8:=Z (O (F uc)) F9
lemma Wi:V jt rm 8:=Z (N (E uc)) T4
lemma Je:V ff rK 7:=Z (O (E uc)) t7
lemma Wj:U ea rK 9 []:=c0 (b6 (O tg) (G (E (H e5)))) (J Je a4) (O (O (E t6)))
lemma Wk:V 24696156183 rJ 8:=Z (N (G uc)) H4
lemma Wl:U ea rJ 9 [aN]:=c0 (b6 (O tg) (H (G (H e5)))) (J Wk a4) (N (G t6))
lemma Jf:V ff rC 7:=Z (O (G uc)) t7
lemma Wm:U ea rC 9 sf:=c0 (b6 (O tg) (F (G (H e5)))) (J Jf a4) (N (O (G t6)))
abbrev td:=E (G a8)
lemma Wn:V nh rP 7:=Z (N (H td)) t7
lemma Wo:U ea rP 9 sl:=c0 (b6 (O tg) (E (G (H e5)))) (J Wn a4) (O (O (G t6)))
lemma u0:d4 fu 5:=e0 (Z (O (H td)) (c9 q8))
lemma Jg:d4 kq 5:=e0 (Z (N (F td)) (c9 u0))
set_option maxHeartbeats 0 in
lemma Uc:a6 ea lf kt dq fj 0x218e4 9 sQ Co rh=true:=by decide +kernel
lemma Wp:U ea rh 9 sQ:=c0 (b6 (O tg) (G (G (H e5)))) (J L6 (J (b7 4094 Jg) (J B8 a4))) Uc
lemma Wq:U ea rh 9 sl:=c8 dn (O (F td)) Wo (c7 (N (E td)) Wp)
lemma Wr:U ea rh 9 sf:=c8 dp (O (E td)) Wm (c7 (N (G td)) Wq)
abbrev s5:=G (G a8)
abbrev uG:=N (H s5)
lemma Ws:U ea rh 9 [aN]:=c8 bL (O (G td)) Wl (c7 uG Wr)
abbrev tH:=N (F s5)
lemma Wt:U ea rh 9 []:=c8 aN (O (H s5)) Wj (c7 tH Ws)
lemma T5:V ea rh 9:=j0 Wt
lemma Jh:V fa rq 9:=Z (O (F s5)) T5
lemma Wu:V ii rm 9:=Z (N (E s5)) Jh
lemma Wv:V mq rB 6:=Z (O (E s5)) K9
lemma Ww:U fd rB 9 []:=c0 (b6 (O ub) (H (H (F e5)))) (J (d0 uF N3) (J (d0 uF H6) (J Wv a4))) (H (H n8))
lemma Wx:V 37581109475 rt 8:=Z (N (G s5)) W8
lemma Wy:U fd rt 9 [bR]:=c0 (b6 (O ub) (F (H (F e5)))) (J Wx a4) (F (H n8))
lemma G0:V fv rg 6:=Z (O (G s5)) H8
abbrev tj:=H (H a5)
lemma Wz:V mq rq 6:=Z (N (H tj)) F7
lemma Xa:U fd rN 9 [bR,dh]:=c0 (b6 (O ub) (E (H (F e5)))) (J (d0 (O (H tj)) G0) (J (d0 (N (F tj)) Wz) a4)) (E (H n8))
lemma Ji:V fv rA 7:=Z (O (F tj)) F5
lemma Xb:U fd rA 9 sV:=c0 (b6 (O ub) (G (H (F e5)))) (J Ji a4) (G (H n8))
lemma L7:V kf rg 4:=Z (N (E tj)) A0
lemma T6:d4 ik 5:=e0 (Z (O (E tj)) (c9 q8))
set_option maxHeartbeats 0 in
lemma Ud:a6 fd mr lu dq fh 0x923922 9 [dn,dp,bR,dh] Ct rg=true:=by decide +kernel
lemma Xc:U fd rg 9 [dn,dp,bR,dh]:=c0 (b6 (O ub) (H (F (F e5)))) (J G0 (J L7 (J (b7 4091 T6) (J N3 a4)))) Ud
lemma Xd:U fd rg 9 sV:=c8 dp (N (G tj)) Xb (c7 (O (G tj)) Xc)
abbrev tc:=F (H a5)
lemma Xe:U fd rg 9 [bR,dh]:=c8 dn (N (H tc)) Xa (c7 (O (H tc)) Xd)
lemma Xf:U fd rg 9 [bR]:=c8 dh (N (F tc)) Wy (c7 (O (F tc)) Xe)
abbrev uO:=O (E tc)
lemma Xg:U fd rg 9 []:=c8 bR (N (E tc)) Ww (c7 uO Xf)
lemma Xh:V fd rg 9:=j0 Xg
lemma Xi:V 61218459705 rm 9:=Z (N (G tc)) Xh
set_option maxHeartbeats 0 in
lemma Ue:a6 er ml lj dr rc rb 11 sh Cu rm=true:=by decide +kernel
lemma Xj:U er rm 11 sh:=c0 (b6 uM (F (F (F e5)))) (J L2 (J Ja (J S8 (J (b7 3583 z8) (J (b7 3583 T3) (J Iv (J S6 (J Iw (J L3 (J Wg (J Wh (J Wi (J Wu (J Xi a4)))))))))))))) Ue
abbrev te:=E (H a5)
lemma Xk:U er rm 11 so:=c8 63 (O (G tc)) Wf (c7 (N (H te)) Xj)
lemma Xl:U er rm 11 sp:=c8 dx (O (H te)) Wc (c7 (N (F te)) Xk)
lemma Xm:U er rm 11 [dm]:=c8 dt (O (F te)) Vz (c7 (N (E te)) Xl)
abbrev uQ:=N (G te)
lemma Xn:U er rm 11 []:=c8 dm (O (E te)) Vs (c7 uQ Xm)
lemma L8:V er rm 11:=j0 Xn
lemma Xo:U dy rL 12 sf:=c0 (b6 (N tg) (E (F (F e5)))) (J (d0 uE L8) a4) (H (F n8))
lemma Xp:U dy rU 12 si:=c0 (b6 (N tg) (G (F (F e5)))) (J Ng a4) (F (F n8))
lemma Xq:U dy rO 12 se:=c0 (b6 (N tg) (H (E (F e5)))) (J z9 a4) (E (F n8))
lemma Jj:V ld rY 9:=Z (O (G te)) S9
lemma Xr:U dy rY 12 sH:=c0 (b6 (N tg) (F (E (F e5)))) (J Jj a4) (G (F n8))
lemma B9:d4 qN 6:=u8 (O (F (H i7))) (J q8 a4) (H (E n8))
abbrev ud:=G (H a5)
lemma C0:d4 mx 6:=e0 (Z (N (H ud)) (c9 B9))
lemma y0:d4 iu 5:=u8 (N (E (H i7))) a4 (F (E n8))
lemma T7:d4 je 6:=u8 (O (E (H i7))) (J y0 a4) (E (E n8))
lemma T8:d4 ob 7:=e0 (Z (O (H ud)) (c9 B7))
lemma Xs:V 60144451584 rn 6:=Z (N (F ud)) s7
lemma Xt:V 11714604 rn 6:=Z (O (F ud)) s7
lemma G1:V mu ri 4:=Z (N (E ud)) N2
lemma Jk:V jo rj 7:=e7 (N (G (H i7))) a4 (G (E n8))
lemma T9:V iy rh 7:=Z (O (E ud)) Jk
lemma Xu:V em rn 9:=e7 (b6 (N ub) (E (E (F e5)))) (J Xs (J Xt (J T4 a4))) (H (G n8))
lemma Jl:V dv rp 9:=Z (N (G ud)) Xu
lemma Xv:U dv rV 9 []:=m1 [] (d0 (O (G ud)) Jl)
abbrev tI:=H (F b5)
lemma Xw:U dv rv 9 [dm]:=c0 (b6 tI (G (E (F e5)))) (J q9 a4) (F (G n8))
abbrev tJ:=H (F a5)
lemma Xx:V ig rA 7:=Z (N (H tJ)) q9
lemma Xy:U dv rA 9 s4:=c0 (b6 tI (H (G (F e5)))) (J Xx a4) (E (G n8))
lemma Xz:V qs rr 8:=e7 (O (G (H i7))) (J t7 a4) (G (G n8))
lemma Ya:V je rC 8:=Z (O (H tJ)) Xz
lemma Yb:U dv rC 9 su:=c0 (b6 tI (F (G (F e5)))) (J Ya a4) (H (H n9))
lemma L9:d4 fv 5:=e0 (Z (N (F tJ)) (c9 z8))
lemma u3:d4 fs 5:=e0 (Z (O (F tJ)) (c9 L9))
lemma Jm:V qQ rj 4:=Z (N (E tJ)) A0
lemma Yc:U dv rj 9 [63,4032,dx,dm]:=c0 (b6 tI (E (G (F e5)))) (J (b7 3967 u3) (J W4 (J (b7 3967 G5) (J (b7 3967 L9) a4)))) (F (H n9))
lemma Yd:U dv rj 9 su:=c8 63 (O (E tJ)) Yb (c7 (N (G tJ)) Yc)
abbrev tC:=F (F a5)
lemma Ye:U dv rj 9 s4:=c8 dx (O (G tJ)) Xy (c7 (N (H tC)) Yd)
lemma Yf:U dv rj 9 [dm]:=c8 4032 (O (H tC)) Xw (c7 (N (F tC)) Ye)
lemma Yg:U dv rj 9 []:=c8 dm (O (F tC)) Xv (c7 uQ Yf)
lemma U0:V dv rj 9:=j0 Yg
lemma U1:V dv rl 9:=Z (N (E tC)) U0
lemma Yh:U dv rJ 9 []:=m1 [] (d0 (O (E tC)) U1)
lemma M0:V pn rg 6:=Z (N (G tC)) v9
abbrev tK:=F (F b5)
lemma Yi:U fb rM 8 []:=c0 (b6 (N tK) (G (G (F e5)))) (J (d0 (O (G tC)) v9) (J (d0 (O (G tC)) M0) a4)) (E (H n9))
abbrev tm:=E (F a5)
lemma Yj:V pp rD 7:=Z (N (H tm)) q9
lemma Yk:U fb rD 8 [aN]:=c0 (b6 (N tK) (H (H (E e5)))) (J Yj a4) (G (H n9))
lemma Yl:V pp rA 7:=Z (O (H tm)) q9
lemma Ym:U fb rA 8 sf:=c0 (b6 (N tK) (F (H (E e5)))) (J Yl a4) (H (F n9))
lemma oS:U fb rt 8 sl:=c0 (b6 (N tK) (E (H (E e5)))) (J Ni (J (d0 (O (F tB)) M0) a4)) (F (F n9))
lemma oT:U fb rg 8 sK:=c0 (b6 (N tK) (G (H (E e5)))) (J M0 (J v9 a4)) (E (F n9))
lemma Yn:U fb rg 8 sl:=c8 dh (N (F tc)) oS (c7 (N (F tm)) oT)
lemma Yo:U fb rg 8 sf:=c8 dp (N (G tj)) Ym (c7 (N (G td)) Yn)
lemma Yp:U fb rg 8 [aN]:=c8 bL (O (F tm)) Yk (c7 uG Yo)
lemma Yq:U fb rg 8 []:=c8 aN (N (E tm)) Yi (c7 tH Yp)
lemma C1:V fb rg 8:=j0 Yq
lemma Yr:V jr ro 8:=Z (O (E tm)) C1
lemma Jn:V dv ro 9:=e7 (b6 tI (H (F (E e5)))) (J Yr a4) (G (F n9))
lemma Ys:U dv rF 9 [bL]:=m1 [bL] (d0 (N (G tm)) Jn)
lemma Yt:U dv rC 9 sL:=m1 sL (d0 (O (G tm)) U0)
abbrev tb:=G (F a5)
lemma Jo:V it rq 8:=Z (N (H tb)) S3
lemma Jp:V dv rq 9:=e7 (b6 tI (F (F (E e5)))) (J Jo a4) (H (E n9))
lemma Yu:U dv rP 9 sG:=m1 sG (d0 (O (H tb)) Jp)
set_option maxHeartbeats 0 in
lemma Uf:a6 dv iv gw ed fh 0x862924 9 sj Do rh=true:=by decide +kernel
lemma Yv:U dv rh 9 sj:=c0 (b6 tI (E (F (E e5)))) (J C7 (J A0 (J (b7 4094 T7) (J (b7 4094 B7) a4)))) Uf
lemma Yw:U dv rh 9 sG:=c8 dn (O (F td)) Yu (c7 (N (F tb)) Yv)
lemma Yx:U dv rh 9 sL:=c8 dp (O (E td)) Yt (c7 (O (F tb)) Yw)
lemma Yy:U dv rh 9 [bL]:=c8 dh (N (E tb)) Ys (c7 (O (E tb)) Yx)
abbrev uI:=N (G tb)
lemma Yz:U dv rh 9 []:=c8 bL (O (G td)) Yh (c7 uI Yy)
lemma Jq:V dv rh 9:=j0 Yz
lemma Jr:d4 qc 5:=e0 (Z (O (G tb)) (c9 C2))
abbrev ue:=H (E a5)
lemma Za:V 7518027776 rn 4:=Z (N (H ue)) Jm
lemma Zb:V pe rn 6:=Z (O (H ue)) s7
lemma Zc:V 12247086 rn 8:=Z (N (F ue)) C1
lemma G2:V gv ro 8:=Z (O (F ue)) C1
lemma Zd:V 62292467712 rn 8:=Z (N (E ue)) G2
lemma bU:U dv rl 9 []:=m1 [] U1
lemma bV:U dv ro 9 [bL]:=m1 [bL] Jn
lemma bW:U dv rj 9 sL:=m1 sL U0
lemma bX:U dv rq 9 sG:=m1 sG Jp
lemma bY:U dv rp 9 sj:=m1 sj Jl
lemma Zs:V 199728 rg 4:=Z (O (E ue)) s0
lemma Zt:V 13847808 rg 6:=Z (N (G ue)) s7
lemma G3:V ix rg 8:=e7 (N (H (F i7))) (J M0 (J Zs (J Zt a4))) (F (E n9))
lemma U5:V jr rg 8:=Z (O (G ue)) G3
lemma bZ:V dv rg 9:=e7 (b6 tI (G (F (E e5)))) (J L7 (J G0 (J H8 (J U5 a4)))) (E (E n9))
lemma cA:U dv rg 9 sI:=m1 sI bZ
lemma cB:U dv rh 9 sv:=m1 sv Jq
abbrev tf:=F (E a5)
lemma y3:d4 gc 5:=e0 (Z (N (H tf)) (c9 u3))
lemma U9:d4 fq 7:=e0 (Z (O (H tf)) (c9 T1))
lemma Lu:V pu ri 4:=Z (N (F tf)) A0
set_option maxHeartbeats 0 in
lemma Vh:a6 dv iv gw ed fy 0x9218e38a38e38e1 9 sr Ih ri=true:=by decide +kernel
lemma oE:U dv ri 9 sr:=c0 (b6 tI (H (E (E e5)))) (J (b7 4093 B7) (J (b7 4093 u0) (J (b7 4093 y3) (J (b7 4093 y0) (J (b7 4093 u3) (J (b7 4093 T7) (J (b7 4093 G5) (J (b7 4093 T6) (J (b7 4093 U9) (J Lu a4)))))))))) Vh
set_option maxHeartbeats 0 in
lemma Vi:a6 dv iv gw ed gr 0x218e38a38e38e1 9 [63,4032,dx,dm,dn,dp,bL,dh] Ii a3=true:=by decide +kernel
lemma oF:U dv a3 9 [63,4032,dx,dm,dn,dp,bL,dh]:=c0 (b6 tI (F (E (E e5)))) (J (c9 B7) (J (c9 u0) (J (c9 y3) (J (c9 y0) (J (c9 u3) (J (c9 T7) (J (c9 G5) (J (c9 T6) (J (c9 U9) a4))))))))) Vi
abbrev uR:=O (F tf)
lemma cC:U dv a3 9 sr:=c8 4032 uR oE (c7 (N (E tf)) oF)
lemma cD:U dv a3 9 sv:=c8 63 (O (E tf)) cB (c7 (N (G tf)) cC)
abbrev ta:=E (E a5)
abbrev uS:=O (G tf)
lemma cE:U dv a3 9 sI:=c8 dx uS cA (c7 (N (H ta)) cD)
lemma cF:U dv a3 9 sj:=c8 dm (O (H ta)) bY (c7 (N (F ta)) cE)
lemma cG:U dv a3 9 sG:=c8 dn (O (F ta)) bX (c7 (N (F tb)) cF)
lemma cH:U dv a3 9 sL:=c8 dp (N (E ta)) bW (c7 (O (F tb)) cG)
lemma cI:U dv a3 9 [bL]:=c8 dh (O (E ta)) bV (c7 (O (E tb)) cH)
abbrev uT:=N (G ta)
lemma cJ:U dv a3 9 []:=c8 bL uT bU (c7 uI cI)
lemma V0:d4 dv 9:=e0 (j0 cJ)
lemma C3:d4 jp 9:=e0 (Z (O (G ta)) (c9 V0))
set_option maxHeartbeats 0 in
lemma Ug:a6 dy gq gn dz fy 0x8a38e39679a4965 12 [dn,dp,bL,bR,aN,dh] Dp rn=true:=by decide +kernel
lemma Ze:U dy rn 12 [dn,dp,bL,bR,aN,dh]:=c0 (b6 (N tg) (E (E (E e5)))) (J (b7 4087 C0) (J (b7 4087 L1) (J (b7 4087 T8) (J (b7 4087 Jr) (J Za (J Zb (J S4 (J Zc (J Zd (J (b7 4087 C3) a4)))))))))) Ug
abbrev ts:=G (E a5)
lemma Zf:U dy rn 12 sH:=c8 dn (N (H ts)) Xr (c7 (O (H ts)) Ze)
lemma Zg:U dy rn 12 se:=c8 dp (N (F ts)) Xq (c7 (O (F ts)) Zf)
lemma Zh:U dy rn 12 si:=c8 dh (N (E ts)) Xp (c7 (O (E ts)) Zg)
lemma Zi:U dy rn 12 sf:=c8 bR (N (G ts)) Xo (c7 (O (G ts)) Zh)
abbrev uf:=H (G a5)
lemma Zj:U dy rn 12 [aN]:=c8 bL (N (H uf)) Vo (c7 uG Zi)
lemma Zk:U dy rn 12 []:=c8 aN (O (H uf)) pY (c7 tH Zj)
lemma Js:V dy rn 12:=j0 Zk
lemma Zl:U dy rU 12 [dm]:=m1 [dm] (d0 (N (F uf)) Js)
lemma Zm:U dy rt 12 sp:=c0 (b6 (N tg) (G (E (E e5)))) (J Nj a4) (G (E n9))
lemma Zn:U dy rF 12 so:=c0 (b6 (N tg) (H (G (E e5)))) (J Nl a4) (H (G n9))
lemma U2:d4 pe 5:=e0 (Z (O (F uf)) (c9 q8))
lemma oP:U iw rB 9 []:=c0 (O (H (F i7))) (J (d0 uF H6) (J (d0 uF L5) (J (b7 3579 U2) (J (d0 uF C1) (J (d0 (N (G th)) S6) (J (b7 3579 T0) a4)))))) (F (G n9))
lemma oQ:U iw rg 9 [bR]:=c0 (N (F (F i7))) (J H6 (J L5 (J (b7 4091 U2) (J C1 a4)))) (E (G n9))
lemma oR:U iw rg 9 []:=c8 bR (N (E tc)) oP (c7 uO oQ)
lemma Jt:V iw rg 9:=j0 oR
lemma U3:V ec rl 9:=Z (N (E uf)) Jt
lemma U4:V ec ru 9:=Z (O (E uf)) U3
lemma Zo:V gl rp 9:=Z (N (G uf)) U4
lemma Zp:U dw rp 10 []:=c0 (b6 ti (F (G (E e5)))) (J Zo a4) (G (G n9))
lemma Zq:V gl rn 9:=Z (O (G uf)) Jt
lemma Zr:U dw rn 10 [dm]:=c0 (b6 ti (E (G (E e5)))) (J Zq a4) (H (H o2))
abbrev tT:=F (G a5)
lemma v7:d4 ke 5:=e0 (Z (N (H tT)) (c9 q8))
lemma Ju:V qO rg 4:=Z (O (H tT)) Nd
lemma Zu:V ij rg 6:=Z (N (F tT)) H8
abbrev uW:=b7 4091 v7
lemma Jv:V oa rg 9:=e7 (O (F (F i7))) (J N3 (J (b7 4091 q8) (J uW (J H6 (J U5 (J Zu a4)))))) (F (H o2))
lemma U6:V gj ru 9:=Z (O (F tT)) Jv
lemma Zv:U dw rK 10 sp:=c0 (b6 ti (G (G (E e5)))) (J (d0 (N (E tT)) U6) a4) (E (H o2))
lemma Zw:V lp rx 6:=Z (O (E tT)) K9
lemma Zx:V 49392312366 rm 7:=Z (N (G tT)) B8
lemma Uh:a6 qb 15033597962 34370773028 ed fh 0x921862 9 [] Dx rx=true:=by decide +kernel
lemma Zy:V qb rx 9:=e7 (N (E (F i7))) (J Zw (J (d0 uN Zx) (J (d0 uH Jw) (J (d0 uN L2) a4)))) Uh
lemma Jx:V gj rI 9:=Z (O (G tT)) Zy
lemma Zz:U dw rI 10 sT:=c0 (b6 ti (H (H (G e5)))) (J Jx a4) (G (H o2))
abbrev tU:=E (G a5)
lemma aA:V 54761041971 rF 8:=Z (N (H tU)) H4
lemma aB:U dw rF 10 sO:=c0 (b6 ti (F (H (G e5)))) (J aA a4) (H (F o2))
lemma aC:V gm rP 9:=Z (O (H tU)) Jx
lemma aD:U dw rP 10 sF:=c0 (b6 ti (E (H (G e5)))) (J aC a4) (F (F o2))
lemma M1:V gm rj 9:=Z (N (F tU)) U6
lemma aE:U dw rC 10 sw:=c0 (b6 ti (G (H (G e5)))) (J (d0 (O (G tm)) M1) a4) (E (F o2))
lemma Jy:V gv rh 7:=Z (O (F tU)) T9
set_option maxHeartbeats 0 in
lemma Ui:a6 dw fw ft dr eo 0x8a49638a4 10 [dt,dm,dn,dp,bR,aN,dh] Ec rh=true:=by decide +kernel
lemma aG:U dw rh 10 [dt,dm,dn,dp,bR,aN,dh]:=c0 (b6 ti (H (F (G e5)))) (J Jc (J B8 (J (b7 4094 C0) (J A0 (J Jd (J Jy a4)))))) Ui
lemma aH:U dw rh 10 sw:=c8 dp (O (E td)) aE (c7 (N (E tU)) aG)
lemma aI:U dw rh 10 sF:=c8 dn (O (F td)) aD (c7 (O (E tU)) aH)
lemma aJ:U dw rh 10 sO:=c8 dh (N (E tb)) aB (c7 (N (G tU)) aI)
abbrev ug:=G (G a5)
lemma aK:U dw rh 10 sT:=c8 bR (O (G tU)) Zz (c7 (N (H ug)) aJ)
lemma aL:U dw rh 10 sp:=c8 aN (O (H s5)) Zv (c7 (O (H ug)) aK)
lemma aM:V gm rg 9:=Z (N (F ug)) M1
lemma Jz:V gj rg 9:=Z (O (F ug)) Jv
lemma aO:U dw rg 10 sZ:=c0 (b6 ti (F (F (G e5)))) (J aM (J Jz a4)) (G (F o2))
lemma aP:V 26172458496 rp 4:=Z (N (E ug)) N2
lemma M2:V fk rl 6:=Z (O (E ug)) F7
lemma Ka:V qm rp 6:=Z (N (G ug)) M2
lemma aQ:V jf rx 8:=e7 (O (E (F i7))) (J (d0 uH aP) (J (d0 uH Ka) a4)) (H (E o2))
lemma aR:U ec rx 9 []:=c0 (N (G (F i7))) (J aQ a4) (F (E o2))
lemma aS:U ec rE 9 [bR]:=m1 [bR] (d0 (N (F tR)) U4)
lemma aT:V lw rp 7:=Z (O (G ug)) Jk
set_option maxHeartbeats 0 in
lemma Uj:a6 ec qD qy eu fj 0x22921 9 sS Eg rp=true:=by decide +kernel
lemma aU:U ec rp 9 sS:=c0 (O (G (F i7))) (J aT (J S2 (J Ka a4))) Uj
abbrev uh:=H (H b8)
lemma aV:U ec rp 9 [bR]:=c8 aN (N (H uh)) aS (c7 (O (H uh)) aU)
lemma aW:U ec rp 9 []:=c8 bR (N (F uh)) aR (c7 uO aV)
lemma aX:V ec rp 9:=j0 aW
lemma G4:V mv rh 9:=Z (O (F uh)) aX
lemma aY:V gl rm 9:=Z (N (E uh)) G4
lemma aZ:U dw rm 10 sh:=c0 (b6 ti (E (F (G e5)))) (J aY a4) (E (E o2))
lemma bA:U dw ro 10 sJ:=c0 (b6 ti (G (F (G e5)))) (J G2 a4) (G (E o2))
lemma bB:U dw rj 10 sx:=c0 (b6 ti (H (E (G e5)))) (J M1 a4) (H (G o2))
lemma bC:V gl rq 9:=Z (O (E uh)) G4
lemma bD:U dw rq 10 sq:=c0 (b6 ti (F (E (G e5)))) (J bC a4) (F (G o2))
lemma bE:U dw ru 10 sk:=c0 (b6 ti (E (E (G e5)))) (J U6 a4) (E (G o2))
lemma bF:d4 20406153216 5:=e0 (Z (N (G uh)) (c9 q8))
lemma M3:d4 ma 7:=e0 (Z (O (G uh)) (c9 x9))
abbrev tD:=F (H b8)
lemma Kd:d4 6030807 6:=e0 (Z (N (H tD)) (c9 L1))
lemma bG:d4 kp 6:=e0 (Z (O (H tD)) (c9 Kd))
lemma M4:d4 mh 6:=e0 (Z (N (F tD)) (c9 bG))
lemma bH:d4 46171074603 6:=e0 (Z (O (F tD)) (c9 M4))
set_option maxHeartbeats 0 in
lemma Uk:a6 dw fw ft dr fy 0x8e49238a48e4924 10 [63,dx,dt,dm,dn,dp,bR,aN,dh] Em a3=true:=by decide +kernel
lemma bI:U dw a3 10 [63,dx,dt,dm,dn,dp,bR,aN,dh]:=c0 (b6 ti (G (E (G e5)))) (J (c9 bF) (J (c9 z8) (J (c9 C2) (J (c9 L1) (J (c9 Kb) (J (c9 M3) (J (c9 C0) (J (c9 Kc) (J (c9 L9) (J (c9 bH) a4)))))))))) Uk
lemma bJ:U dw a3 10 sk:=c8 aN (N (E tD)) bE (c7 (O (E tD)) bI)
lemma bK:U dw a3 10 sq:=c8 dn (O (F ta)) bD (c7 (N (G tD)) bJ)
lemma bM:U dw a3 10 sx:=c8 dp (N (E ta)) bB (c7 (O (G tD)) bK)
abbrev tu:=E (H b8)
lemma bN:U dw a3 10 sJ:=c8 dh (O (E ta)) bA (c7 (N (H tu)) bM)
lemma bO:U dw a3 10 sh:=c8 bR (O (H tu)) aZ (c7 (N (F tu)) bN)
lemma bP:U dw a3 10 sZ:=c8 dx uS aO (c7 (O (F tu)) bO)
lemma bQ:U dw a3 10 sp:=c8 63 (O (E tf)) aL (c7 (N (E tu)) bP)
lemma bS:U dw a3 10 [dm]:=c8 dt (O (E tu)) Zr (c7 (N (E te)) bQ)
lemma bT:U dw a3 10 []:=c8 dm (O (H ta)) Zp (c7 uQ bS)
lemma U7:d4 dw 10:=e0 (j0 bT)
lemma U8:V ny ro 8:=Z (N (G tu)) G2
lemma cK:V ov ro 4:=Z (O (G tu)) u4
abbrev ui:=G (H b8)
lemma G6:V iy ri 8:=Z (N (H ui)) G3
lemma Ke:V fb ro 8:=Z (O (H ui)) G6
lemma cL:V jo ro 8:=Z (N (F ui)) Ke
lemma V1:V nz rj 8:=Z (O (F ui)) G6
lemma cM:V 57996435456 ro 8:=Z (N (E ui)) V1
set_option maxHeartbeats 0 in
lemma Ul:a6 dy gq gn dz gr 0x238e39e29a48e1 12 sh Eo ro=true:=by decide +kernel
lemma cN:U dy ro 12 sh:=c0 (b6 (N tg) (H (G (G e5)))) (J (b7 2047 U7) (J U8 (J (b7 2047 M3) (J (b7 2047 u0) (J (b7 2047 C3) (J cK (J cL (J cM (J Ke a4))))))))) Ul
lemma cO:U dy ro 12 so:=c8 63 (O (E ui)) Zn (c7 (N (H te)) cN)
lemma cP:U dy ro 12 sp:=c8 dx (N (G ui)) Zm (c7 (N (F te)) cO)
lemma cQ:U dy ro 12 [dm]:=c8 dt (O (G ui)) Zl (c7 (N (E te)) cP)
abbrev uj:=H (F b8)
lemma cR:U dy ro 12 []:=c8 dm (N (H uj)) pV (c7 uQ cQ)
lemma cS:V dy ro 12:=j0 cR
lemma cT:U c4 ro 14 ro:=g3 g1 g4 (O (H uj)) cS
lemma cU:U c4 rE 14 rE:=g3 g1 g4 (N (F uj)) W5
lemma cV:V lx rz 7:=Z (O (F uj)) C8
lemma cW:V mb rz 7:=Z (N (E uj)) C8
lemma V2:V os rk 4:=Z (O (E uj)) Ju
lemma Kf:V qr ru 6:=Z (N (G uj)) F7
set_option maxHeartbeats 0 in
lemma Um:a6 oe 15300853786 17414840324 ed fr 0x239628a5 10 [] Ep rz=true:=by decide +kernel
lemma Kg:V oe rz 10:=e7 (N (H (E i7))) (J (d0 uL W7) (J cV (J cW (J (d0 uL V2) (J (d0 (O (G uj)) Kf) a4))))) Um
abbrev uk:=F (F b8)
lemma cX:U c4 rz 14 rz:=g3 g1 g4 (N (H uk)) Kg
lemma cY:U c4 sc 14 sc:=g3 g1 g4 (O (H uk)) Nm
lemma Kh:V ea rV 10:=Z (N (F uk)) H9
lemma cZ:U ev rV 11 []:=c0 (b6 (O tK) (F (G (G e5)))) (J Kh a4) (G (G o2))
lemma dA:U ev rO 11 [dm]:=c0 (b6 (O tK) (E (G (G e5)))) (J z9 a4) (H (H o3))
lemma V3:V fc rA 10:=Z (O (F uk)) My
lemma dB:U ev rA 11 sp:=c0 (b6 (O tK) (G (G (G e5)))) (J V3 a4) (F (H o3))
lemma Ki:V ea rC 10:=Z (N (E uk)) S1
lemma dC:U ev rC 11 so:=c0 (b6 (O tK) (H (H (H e6)))) (J Ki a4) (E (H o3))
lemma Kj:V 9961510 rj 4:=Z (O (E uk)) G1
lemma dD:V 37590138880 rj 4:=Z (N (G uk)) G1
lemma dE:V li rj 9:=Z (O (G uk)) G4
set_option maxHeartbeats 0 in
lemma Un:a6 ql 12884939072 18253694464 fg 0 0 8 [] Eu rM=true:=by decide +kernel
lemma dF:V ql rM 8:=e7 (O (H (E i7))) a4 Un
abbrev tV:=E (F b5)
lemma dG:U ek rM 9 []:=c0 (b6 (N tV) (F (H (H e6)))) (J dF a4) (G (H o3))
abbrev tW:=E (F b8)
lemma Kk:V ku rB 7:=Z (N (H tW)) t7
lemma dH:U ek rB 9 [aN]:=c0 (b6 (N tV) (E (H (H e6)))) (J Kk a4) (H (F o3))
lemma Kl:V ek rq 9:=Z (O (H tW)) T5
lemma dI:U ek rN 9 sS:=m1 sS (d0 (N (F tj)) Kl)
lemma dJ:V 30072227584 rD 8:=Z (N (F tW)) H4
lemma dK:U ek rD 9 sA:=c0 (b6 (N tV) (G (H (H e6)))) (J dJ a4) (F (F o3))
lemma Km:V 7456512 rg 6:=Z (O (F tW)) v9
lemma Bi:d4 gp 5:=e0 (Z (N (E tW)) (c9 W3))
set_option maxHeartbeats 0 in
lemma Uo:a6 ek oz ou dq 2080 2274 9 sg Ey rg=true:=by decide +kernel
lemma dL:U ek rg 9 sg:=c0 (b6 (N tV) (H (F (H e6)))) (J Km (J (b7 4091 Bi) a4)) Uo
lemma dM:U ek rg 9 sA:=c8 bL (O (F tm)) dK (c7 (O (E tW)) dL)
lemma dN:U ek rg 9 sS:=c8 dn (N (H tc)) dI (c7 (N (G tW)) dM)
lemma dO:U ek rg 9 [aN]:=c8 bR (N (E tc)) dH (c7 (O (G tW)) dN)
lemma dP:U ek rg 9 []:=c8 aN (N (E tm)) dG (c7 tH dO)
lemma Kn:V ek rg 9:=j0 dP
abbrev tL:=G (F b8)
lemma Ko:V en ri 9:=Z (N (H tL)) Kn
lemma M5:V fa ri 9:=Z (O (H tL)) Ko
lemma dQ:V ea rj 9:=Z (N (F tL)) M5
lemma dR:U es rK 9 []:=c0 (b6 (O tV) (F (F (H e6)))) (J Je a4) (E (F o3))
lemma dS:U es rF 9 [aN]:=c0 (b6 (O tV) (E (F (H e6)))) (J (d0 (N (G tm)) U8) a4) (G (F o3))
lemma dT:U es rC 9 sD:=c0 (b6 (O tV) (G (F (H e6)))) (J Jf a4) (H (E o3))
lemma dU:V 55834787892 rJ 7:=Z (O (F tL)) q9
lemma dV:U es rJ 9 sy:=c0 (b6 (O tV) (H (E (H e6)))) (J dU a4) (F (E o3))
set_option maxHeartbeats 0 in
lemma Up:a6 es nm lm dq 2080 2148 9 sK Fd rh=true:=by decide +kernel
lemma dW:U es rh 9 sK:=c0 (b6 (O tV) (F (E (H e6)))) (J L6 (J Jy a4)) Up
lemma dX:U es rh 9 sy:=c8 bL (O (G td)) dV (c7 (N (E tL)) dW)
lemma dY:U es rh 9 sD:=c8 dp (O (E td)) dT (c7 (O (E tL)) dX)
lemma dZ:U es rh 9 [aN]:=c8 dh (N (E tb)) dS (c7 (N (G tL)) dY)
lemma eA:U es rh 9 []:=c8 aN (O (H s5)) dR (c7 tH dZ)
lemma eB:V es rh 9:=j0 eA
lemma eC:V es rj 9:=Z (O (G tL)) eB
set_option maxHeartbeats 0 in
lemma Uq:a6 ev nl lk ee kz 0x8618629a69a5963961 11 sh Fe rj=true:=by decide +kernel
lemma eD:U ev rj 11 sh:=c0 (b6 (O tK) (E (E (H e6)))) (J (b7 3967 C3) (J (b7 3967 u3) (J (b7 3967 T8) (J (b7 3967 C2) (J (b7 3967 Jr) (J Kj (J S5 (J dD (J V1 (J dE (J dQ (J eC a4)))))))))))) Uq
lemma eE:U ev rj 11 so:=c8 63 (O (E tJ)) dC (c7 (N (H te)) eD)
lemma eF:U ev rj 11 sp:=c8 dx (O (G tJ)) dB (c7 (N (F te)) eE)
abbrev ul:=H (E b8)
lemma eG:U ev rj 11 [dm]:=c8 dt (N (H ul)) dA (c7 (N (E te)) eF)
lemma eH:U ev rj 11 []:=c8 dm (O (F tC)) cZ (c7 uQ eG)
lemma Kp:V ev rj 11:=j0 eH
lemma V4:V nt ru 11:=Z (O (H ul)) Kp
lemma eI:U c4 rM 14 rM:=g3 g1 g4 (N (F ul)) (d0 (O (F ul)) V4)
lemma eJ:V 469878528 rR 7:=Z (N (E ul)) q9
lemma Kq:V np rR 7:=Z (O (E ul)) q9
lemma M9:d4 pd 5:=e0 (Z (N (G ul)) (c9 q8))
lemma Kr:V ib rR 10:=e7 (N (F (E i7))) (J eJ (J Kq (J (b7 3069 M9) a4))) (E (E o3))
lemma eK:U c4 rR 14 rR:=g3 g1 g4 (O (G ul)) Kr
abbrev um:=F (E b8)
lemma eL:U c4 rK 14 rK:=g3 g1 g4 (N (H um)) (d0 (N (E tT)) V4)
lemma eM:U c4 ru 14 ru:=g3 g1 g4 (O (H um)) V4
lemma eN:U c4 rx 14 rx:=g3 g1 g4 (N (F um)) S9
lemma V5:V ec rX 10:=Z (O (F um)) z9
lemma Ks:V ec rW 10:=Z (N (E um)) V5
lemma eO:U c4 rW 14 rW:=g3 g1 g4 (O (E um)) Ks
lemma eP:U c4 rL 14 rL:=g3 g1 g4 (N (G um)) (d0 uE L8)
lemma eQ:U c4 rB 14 rB:=g3 g1 g4 (O (G um)) S7
abbrev uo:=E (E b8)
lemma eR:U c4 rX 14 rX:=g3 g1 g4 (N (H uo)) V5
lemma eS:U c4 rI 14 rI:=g3 g1 g4 (O (H uo)) Jb
lemma eT:U c4 rm 14 rm:=g3 g1 g4 (N (F uo)) L8
lemma eU:U c4 rr 14 rr:=g3 g1 g4 (O (F uo)) H9
lemma Kt:V ec ry 10:=Z (N (E uo)) V3
lemma eV:U c4 ry 14 ry:=g3 g1 g4 (O (E uo)) Kt
lemma eW:U c4 rZ 14 rZ:=g3 g1 g4 (N (G uo)) Iu
lemma eX:V jm rD 10:=Z (O (G uo)) z9
abbrev uq:=G (E b8)
lemma eY:U c4 rD 14 rD:=g3 g1 g4 (N (H uq)) eX
lemma Ku:V fa rH 10:=Z (O (H uq)) H9
lemma eZ:U c4 rH 14 rH:=g3 g1 g4 (N (F uq)) Ku
lemma fA:V li rJ 10:=Z (O (F uq)) z9
lemma fB:U c4 rJ 14 rJ:=g3 g1 g4 (N (E uq)) fA
lemma fC:V ly rl 8:=Z (O (E uq)) S3
abbrev tM:=G (F b5)
lemma fD:V fl rg 9:=e7 (b6 (N tM) (G (E (H e6)))) (J (b7 4091 z7) (J L5 (J uW (J G3 (J Km a4))))) (G (E o3))
lemma Kv:V fl rl 9:=Z (N (G uq)) fD
lemma G7:d4 gx 9:=e0 (Z (O (G uq)) (c9 V0))
abbrev ur:=H (G b8)
lemma G8:d4 em 9:=e0 (Z (N (H ur)) (c9 C3))
lemma fE:V 369100182 ri 6:=Z (O (H ur)) s7
lemma fF:V qX ri 6:=e7 (O (F (E i7))) (J G1 a4) (H (G o3))
abbrev Bj:=k6 c4 gk Fi rl
noncomputable abbrev Tq:=z4 c4 gk jc ds eo
abbrev Vk:List h7:=[⟨0,Nat.sub 0x924924964 (f1 Bj),Bj⟩]
lemma Ur:Vk.all (Tq 14)=true:=by decide +kernel
lemma fG:U c4 rl 14 rl:=D1 (b6 (O tM) (H (G (H e6)))) (J U3 (J fC (J Kv (J U1 (J (b7 3839 G7) (J (b7 3839 G8) a4)))))) Ur
lemma fH:U c4 rV 14 rV:=g3 g1 g4 (N (F ur)) Kh
lemma M6:V gy rk 6:=Z (O (F ur)) H3
lemma Kw:V im rv 8:=Z (N (E ur)) H5
lemma fI:V im rQ 8:=Z (O (E ur)) Kw
lemma fJ:V 19629416448 rk 4:=Z (N (G ur)) N2
lemma Kx:d4 ra 6:=e0 (Z (O (G ur)) (c9 C0))
abbrev tX:=F (G b8)
lemma V6:d4 pg 5:=e0 (Z (N (H tX)) (c9 W3))
lemma M7:V it rg 7:=e7 (N (E (E i7))) (J (b7 4091 y3) (J (b7 4091 u3) (J Ju a4))) (F (G o3))
lemma Ky:V lc rk 7:=Z (O (H tX)) M7
lemma fK:V 41439879206 rg 7:=Z (N (F tX)) Nb
abbrev uU:=H (E b5)
lemma fL:U ex rD 9 []:=c0 (b6 uU (F (G (H e6)))) (J (d0 (O (F tX)) Mx) (J (b7 3835 B7) (J (b7 3835 u3) (J (d0 (N (E tX)) fK) (J (d0 (O (F tX)) Mw) a4))))) (E (G o3))
lemma fM:V 40802344998 rt 7:=Z (O (E tX)) W9
lemma fN:U ex rt 9 [bL]:=c0 (b6 uU (E (G (H e6)))) (J fM a4) (G (G o3))
lemma fO:U ex rN 9 sL:=c0 (b6 uU (G (G (H e6)))) (J (d0 (O (H tj)) G0) (J (d0 (O (H tj)) L7) (J (b7 4027 u0) (J (d0 (N (F tj)) F7) a4)))) (H (H o4))
lemma fP:U ex rA 9 sW:=c0 (b6 uU (H (H (F e6)))) (J Ji a4) (F (H o4))
set_option maxHeartbeats 0 in
lemma Us:a6 ex nj lr dq fj 0x23922 9 sj Fo rg=true:=by decide +kernel
lemma fQ:U ex rg 9 sj:=c0 (b6 uU (F (H (F e6)))) (J G0 (J L7 (J (b7 4091 u0) a4))) Us
lemma fR:U ex rg 9 sW:=c8 dp (N (G tj)) fP (c7 (N (G tX)) fQ)
lemma fS:U ex rg 9 sL:=c8 dn (N (H tc)) fO (c7 (O (G tX)) fR)
lemma fT:U ex rg 9 [bL]:=c8 dh (N (F tc)) fN (c7 (O (E tb)) fS)
lemma fU:U ex rg 9 []:=c8 bL (O (F tm)) fL (c7 uI fT)
lemma Kz:V ex rg 9:=j0 fU
abbrev tk:=E (G b8)
lemma La:V qp rk 9:=Z (N (H tk)) Kz
lemma fV:V 20719939584 rj 6:=Z (O (H tk)) s7
lemma Ll:V qu rj 6:=Z (N (F tk)) s7
set_option maxHeartbeats 0 in
lemma Ut:a6 oj 6727668051 18354365572 ee 0x20820820820820820 0x269248639649a68a4 11 [] Fp rQ=true:=by decide +kernel
abbrev uJ:=O (F tk)
lemma Lb:V oj rQ 11:=e7 (O (E (E i7))) (J (d0 uJ M6) (J fI (J (d0 uJ fJ) (J (d0 (N (E tk)) Jm) (J (b7 3951 Kx) (J (b7 3951 V6) (J (d0 uJ Ky) (J (d0 uJ La) (J (d0 (N (E tk)) fV) (J (d0 (N (E tk)) Ll) (J (d0 uJ V2) a4))))))))))) Ut
lemma fW:U c4 rQ 14 rQ:=g3 g1 g4 (O (E tk)) Lb
lemma fX:U c4 rO 14 rO:=g3 g1 g4 (N (G tk)) z9
lemma fY:U c4 rA 14 rA:=g3 g1 g4 (O (G tk)) V3
set_option maxHeartbeats 0 in
lemma Uu:a6 qZ 268468506 234972804 eg fj 0x228a0 9 [] Fq ri=true:=by decide +kernel
lemma fZ:V qZ ri 9:=e7 (N (G (E i7))) (J G6 (J fE (J s7 a4))) Uu
abbrev ut:=G (G b8)
lemma gA:V 54774414528 rj 9:=Z (N (H ut)) fZ
lemma gB:V py rj 10:=e7 (O (G (E i7))) (J M1 (J gA a4)) (E (H o4))
lemma gC:V 55616683251 rj 10:=Z (O (H ut)) gB
lemma To:V 6442451334 ri 4:=Z (N (F ut)) u4
set_option maxHeartbeats 0 in
lemma Uv:a6 px 6727799123 53250976932 nr iz 0x278639269e3 12 [] Fs rv=true:=by decide +kernel
lemma gD:V px rv 12:=e7 (N (H (G i7))) (J H5 (J (d0 (O (G tA)) Nf) (J (b7 3965 G5) (J q9 (J Kw (J (d0 (O (G tA)) gC) (J (d0 (O (F ut)) To) a4))))))) Uv
lemma gE:U c4 rv 14 rv:=g3 g1 g4 (N (E ut)) gD
lemma gF:U c4 rC 14 rC:=g3 g1 g4 (O (E ut)) Ki
lemma gG:U c4 rj 14 rj:=g3 g1 g4 (N (G ut)) Kp
lemma M8:V ln rq 11:=Z (O (G ut)) L8
abbrev uu:=H (H b9)
lemma gH:U c4 (B 3999) 14 (B 3999):=g3 g1 g4 (N (H uu)) (d0 (O (H uu)) M8)
lemma Lc:V gx rS 10:=Z (N (F uu)) S7
lemma gI:U c4 rS 14 rS:=g3 g1 g4 (O (F uu)) Lc
lemma gJ:U c4 rY 14 rY:=g3 g1 g4 (N (E uu)) Jj
lemma gK:U c4 rN 14 rN:=g3 g1 g4 (O (E uu)) (d0 (N (F tj)) M8)
lemma Ld:V en rT 10:=Z (N (G uu)) S1
lemma gL:U c4 rT 14 rT:=g3 g1 g4 (O (G uu)) Ld
abbrev uv:=F (H b9)
lemma gM:U c4 rP 14 rP:=g3 g1 g4 (N (H uv)) (d0 (O (H tb)) M8)
lemma gN:U c4 rq 14 rq:=g3 g1 g4 (O (H uv)) M8
lemma gO:V ld rp 8:=Z (N (F uv)) F9
abbrev tE:=F (E b5)
lemma gP:U ei ru 10 []:=c0 (b6 (N tE) (E (H (F e6)))) (J U4 a4) (G (H o4))
lemma gQ:U ei rl 10 [aN]:=c0 (b6 (N tE) (G (H (F e6)))) (J U3 a4) (H (F o4))
lemma gR:V 30541987840 rD 8:=Z (O (F uv)) H5
lemma gS:U ez rD 9 []:=c0 (b6 (O tE) (H (F (F e6)))) (J gR a4) (F (F o4))
lemma gT:U ez rB 9 [bL]:=c0 (b6 (O tE) (F (F (F e6)))) (J Kk a4) (E (F o4))
lemma gU:V ku rN 7:=Z (N (E uv)) t7
lemma gV:U ez rN 9 sC:=c0 (b6 (O tE) (E (F (F e6)))) (J gU a4) (G (F o4))
lemma gW:V lv rM 8:=Z (O (E uv)) H5
lemma gX:U ez rM 9 sB:=c0 (b6 (O tE) (G (F (F e6)))) (J gW a4) (H (E o4))
lemma gY:V 477216768 rg 6:=Z (N (G uv)) v9
lemma gZ:d4 lv 7:=e0 (Z (O (G uv)) (c9 T2))
lemma hE:U ez rg 9 sg:=c0 (b6 (O tE) (H (E (F e6)))) (J gY (J (b7 4091 gZ) (J (b7 4091 Bi) a4))) (F (E o4))
abbrev tN:=E (H b9)
lemma hH:U ez rg 9 sB:=c8 aN (N (E tm)) gX (c7 (N (H tN)) hE)
lemma hI:U ez rg 9 sC:=c8 dn (N (H tc)) gV (c7 (O (H tN)) hH)
lemma hJ:U ez rg 9 [bL]:=c8 bR (N (E tc)) gT (c7 (N (F tN)) hI)
lemma hQ:U ez rg 9 []:=c8 bL (O (F tm)) gS (c7 uI hJ)
lemma Le:V ez rg 9:=j0 hQ
lemma Lf:V ej rm 9:=Z (O (F tN)) Le
lemma hU:U ei rm 10 sf:=c0 (b6 (N tE) (F (E (F e6)))) (J Lf (J (b7 3583 G7) a4)) (E (E o4))
lemma Lg:V jv rq 8:=Z (N (E tN)) Jo
lemma hV:V mi rq 8:=Z (O (E tN)) S4
lemma hW:U ei rq 10 si:=c0 (b6 (N tE) (E (E (F e6)))) (J Lg (J hV a4)) (G (E o4))
lemma V7:d4 jf 7:=e0 (Z (N (G tN)) (c9 x9))
lemma v8:d4 ia 5:=e0 (Z (O (G tN)) (c9 y0))
abbrev uw:=G (H b9)
lemma C4:d4 fk 5:=e0 (Z (N (H uw)) (c9 L9))
lemma hX:d4 20406076608 5:=e0 (Z (O (H uw)) (c9 q8))
lemma hY:d4 24702092736 6:=e0 (Z (N (F uw)) (c9 B9))
lemma G9:d4 ij 5:=e0 (Z (O (F uw)) (c9 C4))
lemma Lq:V ke ri 6:=Z (N (E uw)) s7
lemma oK:U en ri 8 []:=c0 (b6 (E (E b5)) (G (E (F e6)))) (J (b7 4093 v8) (J (b7 4093 C4) (J (b7 4093 u0) (J Lq (J (b7 4093 G9) a4))))) (H (G o4))
lemma Tg:U en rg 8 [4032]:=c0 (b6 (E (E b5)) (H (G (F e6)))) (J (b7 4091 v8) (J (b7 4091 C4) (J (b7 4091 u0) (J uW (J (b7 4091 G9) (J F6 a4)))))) (F (G o4))
lemma Tk:U en rp 8 sM:=c0 (b6 (E (E b5)) (F (G (F e6)))) (J (b7 4063 v8) (J (b7 4063 C4) (J (b7 4063 v7) (J (b7 4063 G9) (J (b7 4063 u0) a4))))) (E (G o4))
lemma Tl:U en a3 8 su:=c0 (b6 (E (E b5)) (E (G (F e6)))) (J (c9 v8) (J (c9 C4) (J (c9 u0) (J (c9 v7) (J (c9 G9) a4))))) (G (G o4))
lemma Th:U en a3 8 sM:=c8 dm (O (H ta)) Tk (c7 (O (E uw)) Tl)
lemma oL:U en a3 8 [4032]:=c8 dx uS Tg (c7 (N (G uw)) Th)
lemma oM:U en a3 8 []:=c8 4032 uR oK (c7 (O (G uw)) oL)
lemma hZ:d4 en 8:=e0 (j0 oM)
abbrev ux:=H (F b9)
lemma N0:d4 fa 8:=e0 (Z (N (H ux)) (c9 hZ))
lemma Lz:V ec rh 9:=Z (O (H ux)) G4
lemma Ly:V qo rh 7:=Z (N (F ux)) B8
lemma oI:U ei rh 10 sg:=c0 (b6 (N tE) (G (G (F e6)))) (J (b7 4094 V7) (J (b7 4094 z7) (J (b7 4094 v8) (J (b7 4094 M9) (J (b7 4094 N0) (J (b7 4094 G7) (J Lz (J Iz (J Ly a4))))))))) (H (H o5))
lemma oJ:U ei a3 10 [63,dn,bL,bR,aN]:=c0 (b6 (N tE) (H (H (E e6)))) (J (c9 V7) (J (c9 z7) (J (c9 v8) (J (c9 M9) (J (c9 N0) (J (c9 G7) a4)))))) (F (H o5))
lemma iA:U ei a3 10 sg:=c8 63 (O (E tf)) oI (c7 (O (F ux)) oJ)
lemma iB:U ei a3 10 si:=c8 dn (O (F ta)) hW (c7 (N (E ux)) iA)
lemma iC:U ei a3 10 sf:=c8 bR (O (H tu)) hU (c7 (O (G ts)) iB)
lemma iD:U ei a3 10 [aN]:=c8 bL uT gQ (c7 uG iC)
lemma iE:U ei a3 10 []:=c8 aN (N (E tD)) gP (c7 tH iD)
lemma Lh:d4 ei 10:=e0 (j0 iE)
lemma Li:d4 qj 10:=e0 (Z (O (E ux)) (c9 Lh))
lemma iH:V 55616679936 rp 8:=Z (N (G ux)) G2
lemma iI:V lc rp 8:=Z (O (G ux)) F9
abbrev Bk:=k6 c4 gk Gc rp
noncomputable abbrev Tr:=z4 c4 gk jc ds fr
abbrev Vl:List h7:=[⟨0,Nat.sub 0x25963925 (f1 Bk),Bk⟩]
lemma Uw:Vl.all (Tr 14)=true:=by decide +kernel
lemma iJ:U c4 rp 14 rp:=D1 (b6 (O tM) (F (H (E e6)))) (J gO (J (b7 4063 G8) (J (b7 4063 Li) (J iH (J iI a4))))) Uw
abbrev tO:=G (E b5)
lemma iK:U ef rW 12 []:=c0 (b6 (N tO) (E (H (E e6)))) (J Ks a4) (E (H o5))
lemma iM:U ef ry 12 [bR]:=c0 (b6 (N tO) (G (H (E e6)))) (J Kt a4) (G (H o5))
lemma iN:U ef rQ 12 sC:=c0 (b6 (N tO) (H (F (E e6)))) (J Lb a4) (H (F o5))
lemma iO:U ef rS 12 sU:=c0 (b6 (N tO) (F (F (E e6)))) (J Lc a4) (F (F o5))
lemma iP:U ef rz 12 sP:=c0 (b6 (N tO) (E (F (E e6)))) (J Kg a4) (E (F o5))
abbrev uy:=F (F b9)
lemma iQ:V kd rk 4:=Z (N (H uy)) W6
lemma iR:V 9814708224 rk 4:=Z (O (H uy)) u4
lemma iS:V mb rk 6:=Z (N (F uy)) s7
lemma iT:V lw rk 8:=Z (O (F uy)) G6
lemma iU:V 503441280 rk 6:=Z (N (E uy)) fF
lemma iV:V mi rk 7:=Z (O (E uy)) M7
lemma iW:V 29444126400 rk 9:=Z (N (G uy)) Kz
lemma iX:U ej rW 9 []:=m1 [] (d0 (O (G uy)) Lf)
lemma iY:V ej rq 9:=e7 (b6 (O tO) (G (F (E e6)))) (J Lg a4) (G (F o5))
abbrev tn:=E (F b9)
lemma iZ:U ej rS 9 [bR]:=m1 [bR] (d0 (N (H tn)) iY)
lemma jA:V ko rz 7:=Z (O (H tn)) C8
lemma jB:U ej rz 9 [dn,bR]:=c0 (b6 (O tO) (H (E (E e6)))) (J jA a4) (H (E o5))
lemma Lj:V ko rk 6:=Z (N (F tn)) H3
lemma Lk:V jv rk 7:=Z (O (F tn)) M7
lemma oN:U ej ry 9 sA:=c0 (b6 (O tO) (F (E (E e6)))) (J F5 (J (d0 uK C9) (J (d0 uK Lj) (J (d0 uK Lk) a4)))) (F (E o5))
lemma Vj:a6 ej oy ot dq fh 0x862922 9 sg Ip rk=true:=by decide +kernel
lemma oO:U ej rk 9 sg:=c0 (b6 (O tO) (E (E (E e6)))) (J N4 (J C9 (J Lj (J Lk a4)))) Vj
lemma jC:U ej rk 9 sA:=c8 bL (N (E tn)) oN (c7 (O (E tW)) oO)
lemma jD:U ej rk 9 [dn,bR]:=c8 aN (O (E tn)) jB (c7 (N (G tn)) jC)
abbrev tF:=G (F b9)
lemma jE:U ej rk 9 [bR]:=c8 dn (O (G tn)) iZ (c7 (N (H tF)) jD)
lemma jF:U ej rk 9 []:=c8 bR (O (H tF)) iX (c7 uO jE)
lemma jG:V ej rk 9:=j0 jF
abbrev uV:=H (G b5)
lemma jH:U fe rz 9 []:=c0 (b6 uV (G (E (E e6)))) (J W9 a4) (E (E o5))
lemma jI:U fe ry 9 [aN]:=c0 (b6 uV (H (G (E e6)))) (J F5 a4) (G (E o5))
lemma jJ:U fe rQ 9 sf:=c0 (b6 uV (F (G (E e6)))) (J (d0 uJ M6) (J (b7 3951 V6) (J (d0 (N (E tk)) Ll) a4))) (H (G o5))
lemma jK:V 7635468288 rq 6:=Z (N (F tF)) A3
lemma jL:U fe rS 9 sl:=c0 (b6 uV (E (G (E e6)))) (J (d0 (O (F tF)) N4) (J (d0 (O (F tF)) C9) (J (d0 (N (H tn)) jK) (J (b7 4015 V6) a4)))) (F (G o5))
set_option maxHeartbeats 0 in
lemma Ux:a6 fe ni mg dq fj 0x22922 9 sQ Go rk=true:=by decide +kernel
lemma jM:U fe rk 9 sQ:=c0 (b6 uV (G (G (E e6)))) (J N4 (J C9 (J M6 a4))) Ux
lemma jN:U fe rk 9 sl:=c8 dn (O (G tn)) jL (c7 (N (E td)) jM)
lemma jO:U fe rk 9 sf:=c8 dp (N (E tF)) jJ (c7 (N (G td)) jN)
lemma jP:U fe rk 9 [aN]:=c8 bL (N (E tn)) jI (c7 uG jO)
lemma jQ:U fe rk 9 []:=c8 aN (O (E tn)) jH (c7 tH jP)
lemma jR:V fe rk 9:=j0 jQ
lemma jS:V 31625170973 rk 9:=Z (O (E tF)) jR
abbrev Tp:=k6 ef iq Gp rk
noncomputable abbrev Ts:=z4 ef iq ji du gh
abbrev R9:=r7 du gh qV 12 [dn,dp,bL,bR,aN] ef Tp
abbrev R8:=R9.flatMap (fun s=>r9 ef du gh 11 (true,s))
noncomputable abbrev R6:=Ax ef iq ji du gh 11
set_option maxHeartbeats 0 in
lemma Sg:(R8.take 11).all (R6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sh:(R8.drop 11).all (R6)=true:=by decide +kernel
lemma Sy:R8.all (R6)=true:=Np Sg Sh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uy:R9.all (Ts 12)=true:=Y0 ef iq ji du gh 9 R9 (by decide +kernel) Sy
lemma jT:U ef rk 12 [dn,dp,bL,bR,aN]:=c0 (b6 (N tO) (H (H (G e6)))) (J La (J W7 (J M6 (J (b7 4079 M9) (J (b7 4079 Kx) (J Ky (J V2 (J iQ (J iR (J iS (J iT (J iU (J iV (J iW (J jG (J jS a4)))))))))))))))) Uy
lemma jU:U ef rk 12 sP:=c8 aN (O (E tn)) iP (c7 (N (G tF)) jT)
lemma jV:U ef rk 12 sU:=c8 dn (O (G tn)) iO (c7 (O (G tF)) jU)
abbrev tP:=H (E b9)
lemma jW:U ef rk 12 sC:=c8 dp (N (E tF)) iN (c7 (N (H tP)) jV)
lemma jX:U ef rk 12 [bR]:=c8 bL (N (E tn)) iM (c7 (O (H tP)) jW)
lemma jY:U ef rk 12 []:=c8 bR (O (H tF)) iK (c7 uO jX)
lemma jZ:V ef rk 12:=j0 jY
lemma kA:V qh rk 13:=e7 (O (H (G i7))) (J jZ a4) (E (G o5))
lemma kB:U c4 rk 14 rk:=g3 g1 g4 (N (F tP)) kA
lemma kC:U c4 rn 14 rn:=g3 g1 g4 (O (F tP)) Js
lemma Td:U jd rA 9 []:=c0 (N (F (G i7))) (J (b7 3963 y3) (J (d0 (N (E tP)) H3) (J (d0 (N (E tP)) F6) (J (d0 (O (E tP)) W4) (J (d0 (O (E tP)) S5) a4))))) (G (G o5))
lemma Te:U jd rg 9 [dp]:=c0 (O (F (G i7))) (J (b7 4091 y3) (J H3 (J F6 a4))) (H (H o6))
lemma Tf:U jd rg 9 []:=c8 dp (N (G tj)) Td (c7 (N (G tP)) Te)
lemma kD:V jd rg 9:=j0 Tf
lemma V8:V jg rl 9:=Z (O (G tP)) kD
abbrev tv:=N (F (G b5))
lemma kE:U eb rl 10 []:=c0 (b6 tv (F (H (G e6)))) (J V8 a4) (F (H o6))
abbrev uz:=F (E b9)
lemma Lm:V jg rm 9:=Z (N (H uz)) V8
lemma kF:U eb rm 10 [bL]:=c0 (b6 tv (E (H (G e6)))) (J Lm a4) (E (H o6))
lemma kG:U eb rq 10 sC:=c0 (b6 tv (G (H (G e6)))) (J Jh (J Kl a4)) (G (H o6))
lemma kH:V fa rp 9:=Z (O (H uz)) M5
lemma kI:U eb rp 10 sB:=c0 (b6 tv (H (F (G e6)))) (J kH a4) (H (F o6))
lemma kJ:U eb rn 10 sR:=c0 (b6 tv (F (F (G e6)))) (J T4 a4) (F (F o6))
lemma kK:U eb ri 10 sE:=c0 (b6 tv (E (F (G e6)))) (J M5 a4) (E (F o6))
lemma kL:U eb rg 10 ss:=c0 (b6 tv (G (F (G e6)))) (J Kn a4) (G (F o6))
lemma kM:V ly rh 8:=Z (N (F uz)) F9
lemma kN:U eb rh 10 sn:=c0 (b6 tv (H (E (G e6)))) (J kM a4) (H (E o6))
lemma Ta:U gg rg 8 []:=c0 (b6 (O (F (G b5))) (F (E (G e6)))) (J (b7 4091 v8) (J (b7 4091 u3) (J (b7 4091 y0) (J (b7 4091 M4) (J (b7 4091 B9) (J (b7 4091 y3) (J M7 a4))))))) (F (E o6))
lemma Ti:U gg ri 8 [dx]:=c0 (b6 (O (F (G b5))) (E (E (G e6)))) (J (b7 4093 v8) (J (b7 4093 u3) (J (b7 4093 y0) (J (b7 4093 M4) (J (b7 4093 B9) (J (b7 4093 y3) (J s7 a4))))))) (E (E o6))
lemma Sx:a6 gg qB qT eg eo 0x8a18628a2 8 sM Bf a3=true:=by decide +kernel
lemma Tj:U gg a3 8 sM:=c0 (b6 (O (F (G b5))) (G (E (G e6)))) (J (c9 v8) (J (c9 u3) (J (c9 y0) (J (c9 M4) (J (c9 B9) (J (c9 y3) a4)))))) Sx
lemma Tb:U gg a3 8 [dx]:=c8 4032 uR Ti (c7 (O (F uz)) Tj)
lemma Tc:U gg a3 8 []:=c8 dx uS Ta (c7 (N (E uz)) Tb)
lemma Ln:d4 gg 8:=e0 (j0 Tc)
lemma Lo:d4 qk 8:=e0 (Z (O (E uz)) (c9 Ln))
lemma kO:d4 13962051597 5:=e0 (Z (N (G uz)) (c9 y0))
lemma kP:d4 26850201600 5:=e0 (Z (O (G uz)) (c9 C4))
abbrev uA:=E (E b9)
lemma kQ:d4 31146233885 8:=e0 (Z (N (H uA)) (c9 Ln))
lemma kR:d4 ek 8:=e0 (Z (O (H uA)) (c9 N0))
set_option maxHeartbeats 0 in
lemma Uz:a6 eb ir ip et 0x820820820820 0x8619248a4861 10 [63,4032,dx,dt,dm,dn,bL,bR] Gz a3=true:=by decide +kernel
lemma kS:U eb a3 10 [63,4032,dx,dt,dm,dn,bL,bR]:=c0 (b6 tv (H (G (G e6)))) (J (c9 Lo) (J (c9 N0) (J (c9 Jg) (J (c9 x9) (J (c9 kO) (J (c9 kP) (J (c9 kQ) (J (c9 kR) a4)))))))) Uz
lemma kT:U eb a3 10 sn:=c8 63 (O (E tf)) kN (c7 (N (F uA)) kS)
lemma kU:U eb a3 10 ss:=c8 dx uS kL (c7 (O (F uA)) kT)
lemma kV:U eb a3 10 sE:=c8 4032 uR kK (c7 (N (E uA)) kU)
lemma kW:U eb a3 10 sR:=c8 dt (O (E tu)) kJ (c7 (O (E uA)) kV)
lemma kX:U eb a3 10 sB:=c8 dm (O (H ta)) kI (c7 (N (G uA)) kW)
lemma kY:U eb a3 10 sC:=c8 dn (O (F ta)) kG (c7 (O (H tN)) kX)
lemma kZ:U eb a3 10 [bL]:=c8 bR (O (H tu)) kF (c7 (N (F tN)) kY)
lemma lA:U eb a3 10 []:=c8 bL uT kE (c7 uI kZ)
lemma lB:d4 eb 10:=e0 (j0 lA)
lemma Lp:d4 qi 10:=e0 (Z (O (G uA)) (c9 lB))
abbrev uB:=G (E b9)
lemma lC:V 56720834560 rg 8:=Z (N (H uB)) G3
abbrev Bl:=k6 c4 gk Ha rg
noncomputable abbrev Tt:=z4 c4 gk jc ds fy
abbrev Vm:List h7:=[⟨0,Nat.sub 0x9e89a5924965963 (f1 Bl),Bl⟩]
set_option maxHeartbeats 0 in
lemma Va:Vm.all (Tt 14)=true:=by decide +kernel
lemma lD:U c4 rg 14 rg:=D1 (b6 (O tM) (F (G (G e6)))) (J (b7 4091 Lp) (J F6 (J U5 (J G3 (J Jz (J (b7 4091 C3) (J lC (J (b7 4091 M3) (J uW (J (b7 4091 B9) a4)))))))))) Va
abbrev ty:=E (G b5)
lemma lE:U el rR 12 []:=c0 (b6 (N ty) (E (G (G e6)))) (J Kr a4) (G (E o6))
lemma lF:U el rH 12 [aN]:=c0 (b6 (N ty) (G (G (G e6)))) (J Ku a4) (H (G o6))
lemma lG:U el rX 12 sf:=c0 (b6 (N ty) (H (H j8))) (J V5 a4) (F (G o6))
lemma lH:V qU rG 11:=e7 (N (E (G i7))) (J Nk a4) (E (G o6))
lemma lI:U el rG 12 si:=c0 (b6 (N ty) (N (F (H j8)))) (J lH a4) (G (G o6))
lemma lJ:U el rT 12 se:=c0 (b6 (N ty) (O (F (H j8)))) (J Ld a4) (H (H n5))
lemma lK:V 201327372 ri 4:=Z (O (H uB)) G1
lemma Lr:V 249660 ri 8:=Z (N (F uB)) C1
lemma lL:V ej ri 9:=Z (O (F uB)) Le
lemma lM:V fb ru 7:=Z (N (E uB)) T9
lemma lN:U fm ru 8 []:=c0 (b6 (O ty) (E (H j8))) (J lM a4) (F (H n5))
lemma lO:U fm ro 8 [aN]:=c0 (b6 (O ty) (N (G (H j8)))) (J pG a4) (E (H n5))
lemma V9:d4 pm 6:=u8 (O (E (G i7))) (J z8 a4) (G (H n5))
lemma W0:d4 pc 6:=e0 (Z (O (E uB)) (c9 V9))
lemma lP:U fm rj 8 sD:=c0 (b6 (O ty) (O (G (H j8)))) (J (b7 3967 N1) (J Kj (J (b7 3967 C2) (J (b7 3967 W0) a4)))) (H (F n5))
lemma lQ:V ix rn 7:=Z (N (G uB)) T9
lemma lR:U fm rn 8 sy:=c0 (b6 (O ty) (H (F j8))) (J lQ a4) (F (F n5))
lemma lS:V qq ru 7:=e7 (N (G (G i7))) (J Kf a4) (E (F n5))
lemma Ls:V ox rh 7:=Z (O (G uB)) lS
abbrev tQ:=H (G b9)
lemma lT:V pc rl 7:=Z (N (H tQ)) Ls
lemma lU:U fm rl 8 sN:=c0 (b6 (O ty) (N (F (F j8)))) (J lT a4) (G (F n5))
set_option maxHeartbeats 0 in
lemma Vb:a6 fm pl ng eg fj 0x218a2 8 [dt,dp,bL,aN,dh] Ho a3=true:=by decide +kernel
lemma lV:U fm a3 8 [dt,dp,bL,aN,dh]:=c0 (b6 (O ty) (O (F (F j8)))) (J (c9 C2) (J (c9 N1) (J (c9 W0) a4))) Vb
lemma lW:U fm a3 8 sN:=c8 bL uT lU (c7 (O (H tQ)) lV)
lemma lX:U fm a3 8 sy:=c8 dt (O (E tu)) lR (c7 (N (F tQ)) lW)
lemma lY:U fm a3 8 sD:=c8 dp (N (E ta)) lP (c7 (O (E tL)) lX)
lemma lZ:U fm a3 8 [aN]:=c8 dh (O (E ta)) lO (c7 (N (G tL)) lY)
lemma mA:U fm a3 8 []:=c8 aN (N (E tD)) lN (c7 tH lZ)
lemma Lt:d4 fm 8:=e0 (j0 mA)
lemma W1:d4 nv 8:=e0 (Z (O (F tQ)) (c9 Lt))
abbrev tG:=G (G b5)
lemma mB:U ew rR 9 []:=c0 (b6 (N tG) (N (E (F j8)))) (J Kq a4) (H (E n5))
lemma mC:V 216320 rl 4:=Z (N (E tQ)) G1
lemma mD:V kr rl 6:=Z (O (E tQ)) M2
lemma mE:V 56908533813 rl 8:=Z (N (G tQ)) V1
lemma mF:V ew rl 9:=e7 (b6 (N tG) (O (E (F j8)))) (J H7 (J mC (J mD (J M2 (J mE a4))))) (F (E n5))
lemma mG:U ew rH 9 [aN]:=m1 [aN] (d0 (O (G tQ)) mF)
lemma mH:U ew rG 9 sf:=c0 (b6 (N tG) (N (G (F j8)))) (J Na a4) (E (E n5))
abbrev tz:=F (G b9)
lemma mI:V 220533 rT 8:=Z (N (H tz)) Ix
lemma mJ:U ew rT 9 sY:=c0 (b6 (N tG) (O (G (F j8)))) (J mI a4) (G (E n5))
lemma mK:V 1365 ri 4:=Z (O (H tz)) C7
set_option maxHeartbeats 0 in
lemma Vc:a6 ew nn ll dq 2080 2340 9 [dn,bL,aN,dh] Ht ri=true:=by decide +kernel
lemma mL:U ew ri 9 [dn,bL,aN,dh]:=c0 (b6 (N tG) (H (E j8))) (J Lu (J mK a4)) Vc
lemma mM:U ew ri 9 sY:=c8 dn (N (F tz)) mJ (c7 (O (F tz)) mL)
lemma mN:U ew ri 9 sf:=c8 dh (N (E tz)) mH (c7 (O (E tz)) mM)
lemma mO:U ew ri 9 [aN]:=c8 bL (N (G tz)) mG (c7 uG mN)
lemma mP:U ew ri 9 []:=c8 aN (O (G tz)) mB (c7 tH mO)
lemma mQ:V ew ri 9:=j0 mP
set_option maxHeartbeats 0 in
lemma Vd:a6 el kv kk du kz 0x8a38a28e39679a48a2 12 [dn,bL,bR,aN,dh] Hu ri=true:=by decide +kernel
lemma mR:U el ri 12 [dn,bL,bR,aN,dh]:=c0 (b6 (N ty) (N (F (E j8)))) (J Ko (J (b7 4093 G7) (J (b7 4093 V7) (J (b7 4093 G9) (J lK (J Lq (J G6 (J Lr (J lL (J M5 (J (b7 4093 W1) (J mQ a4)))))))))))) Vd
abbrev uC:=E (G b9)
lemma mS:U el ri 12 se:=c8 dn (N (F tz)) lJ (c7 (N (H uC)) mR)
lemma mT:U el ri 12 si:=c8 dh (N (E tz)) lI (c7 (O (E ts)) mS)
lemma mU:U el ri 12 sf:=c8 bR (O (H uC)) lG (c7 (O (G ts)) mT)
lemma mV:U el ri 12 [aN]:=c8 bL (N (G tz)) lF (c7 uG mU)
lemma mW:U el ri 12 []:=c8 aN (O (G tz)) lE (c7 tH mV)
lemma mX:V el ri 12:=j0 mW
lemma mY:U c4 ri 14 ri:=g3 g1 g4 (N (F uC)) mX
lemma mZ:V ix ro 8:=Z (O (F uC)) G2
lemma nA:U eh ro 10 []:=c0 (b6 (O tG) (O (F (E j8)))) (J U8 (J mZ a4)) (H (G n5))
lemma nB:U fl rJ 9 []:=m1 [] (d0 (O (E tC)) Kv)
lemma nC:V 158080 rl 4:=Z (N (E uC)) s0
lemma Lv:V fq rH 8:=e7 (O (G (G i7))) (J (d0 (O (G tQ)) nC) (J (d0 (O (G tQ)) M2) (J K9 a4))) (F (G n5))
lemma nD:V jl rK 8:=Z (O (E uC)) Lv
lemma nE:U fl rK 9 [bL]:=c0 (b6 (N tM) (N (E (E j8)))) (J nD a4) (E (G n5))
lemma nF:V mw rI 8:=Z (N (G uC)) Lv
lemma nG:U fl rI 9 sf:=c0 (b6 (N tM) (O (E (E j8)))) (J nF a4) (G (G n5))
lemma nH:V np rF 7:=Z (O (G uC)) q9
lemma nI:U fl rF 9 si:=c0 (b6 (N tM) (N (G (E j8)))) (J nH a4) (H z6)
lemma Ve:a6 fl qG po dq eo 0x8e38e3921 9 se Ia rh=true:=by decide +kernel
lemma nJ:U fl rh 9 se:=c0 (b6 (N tM) (O (G (E j8)))) (J (b7 4094 T3) (J u4 (J (b7 4094 T0) (J (b7 4094 z7) (J (b7 4094 v7) (J (b7 4094 F8) a4)))))) Ve
lemma nK:U fl rh 9 si:=c8 dh (N (E tb)) nI (c7 (O (E ts)) nJ)
lemma nL:U fl rh 9 sf:=c8 bR (O (G tU)) nG (c7 (O (G ts)) nK)
abbrev uD:=G (G b9)
lemma nM:U fl rh 9 [bL]:=c8 aN (O (H s5)) nE (c7 (N (H uD)) nL)
lemma nN:U fl rh 9 []:=c8 bL (O (G td)) nB (c7 uI nM)
lemma nO:V fl rh 9:=j0 nN
lemma nP:V fl ru 9:=Z (O (H uD)) nO
lemma nQ:U eh ru 10 [dh]:=c0 (b6 (O tG) (H (G j8))) (J nP (J (b7 3071 G8) a4)) (N (F z6))
lemma nR:U eh rm 10 sD:=c0 (b6 (O tG) (N (F (G j8)))) (J Lm a4) (O (F z6))
lemma nS:U eh rl 10 sX:=c0 (b6 (O tG) (O (F (G j8)))) (J V8 a4) (N (E z6))
lemma oG:U eh ri 10 se:=c0 (b6 (O tG) (N (E (G j8)))) (J (b7 4093 x9) (J (b7 4093 V9) (J (b7 4093 v7) (J (b7 4093 z7) (J (b7 4093 F8) (J (b7 4093 G8) (J Lr a4))))))) (O (E z6))
lemma oH:U eh a3 10 [4032,bL,bR,aN,dh]:=c0 (b6 (O tG) (O (E (G j8)))) (J (c9 x9) (J (c9 V9) (J (c9 v7) (J (c9 z7) (J (c9 F8) (J (c9 G8) a4)))))) (N (G z6))
lemma nT:U eh a3 10 se:=c8 4032 uR oG (c7 (N (F uD)) oH)
lemma nU:U eh a3 10 sX:=c8 bL uT nS (c7 (O (F uD)) nT)
lemma nV:U eh a3 10 sD:=c8 bR (O (H tu)) nR (c7 (N (E uD)) nU)
lemma nW:U eh a3 10 [dh]:=c8 aN (N (E tD)) nQ (c7 (O (E uD)) nV)
lemma nX:U eh a3 10 []:=c8 dh (O (E ta)) nA (c7 (N (G uD)) nW)
lemma Lw:d4 eh 10:=e0 (j0 nX)
lemma Lx:d4 pv 10:=e0 (Z (O (G uD)) (c9 Lw))
abbrev Bm:=k6 c4 gk Ie rh
noncomputable abbrev Tu:=z4 c4 gk jc ds fy
abbrev Vn:List h7:=[⟨0,Nat.sub 0x9e49a4923926963 (f1 Bm),Bm⟩]
set_option maxHeartbeats 0 in
lemma Vf:Vn.all (Tu 14)=true:=by decide +kernel
lemma nY:U c4 rh 14 rh:=D1 (b6 (O tM) (N (G (G j8)))) (J (b7 4094 Lx) (J F9 (J Ls (J G4 (J (b7 4094 U7) (J T5 (J Jq (J Ly (J Lz (J (b7 4094 C0) a4)))))))))) Vf
lemma nZ:d4 im 7:=e0 (Z (H H0) (c9 x9))
lemma oA:d4 14114112 6:=e0 (Z (F H0) (c9 hY))
lemma oB:d4 14646775 9:=u8 oV (J Kd (J oA (J C0 (J Lt a4)))) (O (G z6))
lemma oC:d4 ib 8:=e0 (Z (E H0) (c9 W1))
lemma Tm:d4 ox 6:=e0 (Z (N (G H0)) (c9 W0))
lemma Tn:d4 42530242599 6:=e0 (Z (O (G H0)) (c9 Tm))
abbrev Bn:=k6 c4 gk Ig (B 4095)
noncomputable abbrev Tv:=z4 c4 gk jc ds fx
abbrev S0:List h7:=[⟨0,Nat.sub pb (f1 Bn),Bn⟩]
abbrev q7:=S0.flatMap (fun s=>r9 c4 ds fx 13 (true,s))
noncomputable abbrev q6:=Ax c4 gk jc ds fx 13
set_option maxHeartbeats 0 in
lemma Si:(q7.take 2).all (q6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sj:((q7.drop 2).take 1).all (q6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sk:((q7.drop 3).take 3).all (q6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sl:((q7.drop 6).take 5).all (q6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sm:((q7.drop 11).take 5).all (q6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sn:((q7.drop 16).take 5).all (q6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma So:((q7.drop 21).take 3).all (q6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sp:((q7.drop 24).take 5).all (q6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sq:((q7.drop 29).take 6).all (q6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sr:((q7.drop 35).take 4).all (q6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sa:((q7.drop 39).take 5).all (q6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sb:(q7.drop 44).all (q6)=true:=by decide +kernel
lemma Sz:q7.all (q6)=true:=Np Si (u5 Sj (u5 Sk (u5 Sl (u5 Sm (u5 Sn (u5 So (u5 Sp (u5 Sq (u5 Sr (u5 Sa Sb))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vg:S0.all (Tv 14)=true:=Y0 c4 gk jc ds fx 11 S0 (by decide +kernel) Sz
lemma oD:U c4 (B 4095) 14 (B 4095):=D1 (b6 (O tM) (O (G (G j8)))) (J (b7 4095 T2) (J (b7 4095 M3) (J (b7 4095 T1) (J (b7 4095 nZ) (J (b7 4095 U9) (J (b7 4095 T3) (J (b7 4095 x9) (J (b7 4095 T8) (J (b7 4095 Lo) (J (b7 4095 oB) (J (b7 4095 oC) (J (b7 4095 W1) (J (b7 4095 Lh) (J (b7 4095 Li) (J (b7 4095 Lx) (J (b7 4095 Lp) (J (b7 4095 V0) (J (b7 4095 U7) (J (b7 4095 U2) (J (b7 4095 hX) (J (b7 4095 Tn) (J (b7 4095 C3) (J (b7 4095 F8) (J (b7 4095 Lw) a4)))))))))))))))))))))))) Vg
abbrev Rk:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ro:d9 c4 f9 jc ds 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ql:(r7 ds 0 0 14 [] c4 (k6 c4 f9 [] a3)).all (fun s=>Rk.any (fun m=>s.ws.map I.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qp:d4 c4 14:=Qn Ro g1 Ql (J pE (J pJ (J pN (J pS (J pT (J pU (J cT (J cU (J cX (J cY (J eI (J eK (J eL (J eM (J eN (J eO (J eP (J eQ (J eR (J eS (J eT (J eU (J eV (J eW (J eY (J eZ (J fB (J fG (J fH (J fW (J fX (J fY (J gE (J gF (J gG (J gH (J gI (J gJ (J gK (J gL (J gM (J gN (J iJ (J kB (J kC (J lD (J mY (J nY (J oD a4)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,R3 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(15323271515:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,i8 c4 (W2 c4) (g0 v6 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Rq i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g0 v6 i=0
      . exact Or.inl hx0
      . by_cases hx1:g0 v6 i=c4
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Qt Av (Nat.le_of_not_lt h))
 have hfin:g0 (E9 C.gates v6) C.output=f9:=by
  rw [← Rp,g0,Qy,List.map_map]
  congr 1;unfold v6;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=J3 (nu2:=1) (Qz C.gates hF D4.1 D4.2.1 12 v6 (W2 c4) Av Sf hinv C.output hfin) hs (by rw [Nu];exact hN)
 rw [← D4.2.2] at hb
 exact Qp hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Sw (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (15323271515:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125012__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def R4:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[2,10]⟩,⟨.or,[5,8]⟩,⟨.or,[0,6]⟩,⟨.or,[4,14]⟩,⟨.or,[3,11]⟩,⟨.or,[12,15]⟩,⟨.and,[13,17]⟩,⟨.or,[11,18]⟩,⟨.or,[9,16]⟩,⟨.not,[19]⟩,⟨.or,[15,20]⟩,⟨.and,[12,22]⟩,⟨.or,[13,14]⟩,⟨.and,[21,24]⟩,⟨.or,[23,25]⟩],26⟩
theorem Sv:PEqualNP.MetaComplexity.FanInTwo R4:=by
 intro g hg
 simp only [R4,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125012__k15_aux
open PEqualNP.Outside.V_meta_125012__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125012__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15323271515 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15323271515 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨R4, Sv, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Sw C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
