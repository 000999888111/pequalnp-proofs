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
namespace PEqualNP.Outside.V_meta_124715__k14_aux
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def j0:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>j0 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,j0 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,j0 k (nu - 1) (insert z av))
def l4:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>l4 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,l4 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,l4 u (un - 1) (insert z av0) av)
def Ag (e:Bool) (A:Finset α) (z:α):Prop :=
 match e with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def p0 (e:Bool) (s:Finset α) (z:α) (s':Finset α):Prop:=∃ A rest:Finset α,Ag bop uop e A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def h9:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (p0 bop uop false s z s'/\h9 nu zs s') \/
   (0 < nu/\p0 bop uop true s z s'/\h9 (nu - 1) zs s')
variable {bop uop goal}
theorem y7 {k e nu2:ℕ} {av:Finset α} (h:j0 bop uop goal k e av) (f:e<=nu2) :
  j0 bop uop goal k nu2 av:=by
 induction k generalizing e nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip f)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,i,z,hz,ih tail f⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem H6 {k n e nu2:ℕ} {av:Finset α} (h:j0 bop uop goal k e av)
  (i:k<=n) (f:e<=nu2):j0 bop uop goal n nu2 av:=by
 have h1:j0 bop uop goal k nu2 av:=y7 h f
 induction i with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem A5 {k nu:ℕ} {f av2:Finset α} (h:j0 bop uop goal k nu f) (e:f ⊆ av2) :
  j0 bop uop goal k nu av2:=by
 induction k generalizing nu f av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,j,z,hz,tail⟩ | ⟨i,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,e ha,b,e hb,j,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
  . exact Or.inr (Or.inr ⟨i,a,e ha,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
theorem M3 {u un:ℕ} {e j av2:Finset α}
  (h:l4 bop uop u un e j) (f:av2 ⊆ j):l4 bop uop u un e av2:=by
 induction u generalizing un e with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,k,z,hz,tail⟩ | ⟨i,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,k,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨i,a,ha,z,hz,ih tail⟩)
theorem X7 {u un m mn:ℕ} {av0 av:Finset α}
  (hr:l4 bop uop u un av0 av) (hb:j0 bop uop goal m mn av) :
  j0 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using y7 (A5 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem W1 {u un:ℕ} {e av:Finset α} (h:l4 bop uop u un e av) :
 l4 bop uop (u+1) un e av:=Or.inl h
theorem W3 {u un:ℕ} {e av:Finset α} (h:l4 bop uop u un e av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (j:a≠b) (hz:z ∈ bop a b) :
  l4 bop uop (u+1) un e (insert z av):=by
 induction u generalizing un e with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,j,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,i,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,i,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨f,x,hx,w,hw,ih tail⟩)
theorem W4 {u un:ℕ} {e av:Finset α} (h:l4 bop uop u un e av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  l4 bop uop (u+1) (un+1) e (insert z av):=by
 induction u generalizing un e with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have i:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [i] using ih tail⟩)
theorem V8 {u un:ℕ} {j s s':Finset α} {z:α} {h:Bool}
  (hr:l4 bop uop u un j s) (hs:p0 bop uop h s z s') :
  l4 bop uop (u+1) (un+h.toNat) j s':=by
 rcases hs with ⟨A,rest,i,_,e,rfl⟩
 have f:rest ⊆ s:=e ▸ Finset.subset_union_right
 cases h with
 | false =>
  rcases i with ⟨a,b,k,rfl,hz⟩
  have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  simpa using M3 (W3 hr ha hb k hz) (Finset.insert_subset_insert z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  simpa using M3 (W4 hr ha hz) (Finset.insert_subset_insert z f)
theorem V9 {e nu2:ℕ} {zs:List α} {s:Finset α}
  (h:h9 bop uop goal e zs s) (j:e<=nu2) :
  h9 bop uop goal nu2 zs s:=by
 induction zs generalizing e nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨i,f⟩ | ⟨hpos,i,f⟩⟩
  . exact ⟨s',Or.inl ⟨i,ih f j⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,i,ih f (by omega)⟩⟩
theorem X5 {k nu:ℕ} {av:Finset α} (h:j0 bop uop goal k nu av) :
  ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,h9 bop uop goal nu zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,V9 l (by omega)⟩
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
theorem V2 {nu:ℕ} {zs:List α} {s:Finset α} (h:h9 bop uop goal nu zs s) :
  j0 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,j,_,e,rfl⟩,i⟩ | ⟨k,⟨A,rest,j,_,e,rfl⟩,i⟩⟩
  . have hb:=ih i
    have f:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right)
    rcases j with ⟨a,b,l,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,e ▸ Finset.mem_union_left _ (by simp),
     b,e ▸ Finset.mem_union_left _ (by simp),l,z,hz,A5 hb f⟩)
  . have hb:=ih i
    have f:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right)
    rcases j with ⟨a,rfl,hz⟩
    exact Or.inr (Or.inr ⟨k,a,e ▸ Finset.mem_union_left _ (by simp),z,hz,A5 hb f⟩)
theorem m7 {nu:ℕ} {zs:List α} {s:Finset α} (h:h9 bop uop goal nu zs s) :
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
theorem Hy (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:h9 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
theorem Hz (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:h9 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
theorem M8 (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:h9 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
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
def D4 (e:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop:=∃ A rest:Finset ℕ,Ag bop uop e A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def l7:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (D4 bop uop false ls s z s'/\l7 nu z zs s') \/
   (0 < nu/\D4 bop uop true ls s z s'/\l7 (nu - 1) z zs s')
variable {bop uop goal}
theorem m3 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:l7 bop uop goal nu ls zs s) :
  h9 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,f,_,hz,hs,hs'⟩,e⟩ | ⟨i,⟨A,rest,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',Or.inr ⟨i,⟨A,rest,f,hz,hs,hs'⟩,ih e⟩⟩
theorem Ie {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:l7 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  l7 bop uop goal 0 ls zs s:=by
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
lemma Jf {q p:Bool} {s0 s1 i3:Finset ℕ} {z1 z2:ℕ}
  (h1:p0 bop uop q s0 z1 s1) (h2:p0 bop uop p s1 z2 i3)
  (a1:¬ D4 bop uop p z1 s1 z2 i3) :
  (∃ s' ⊆ s0,p0 bop uop q s' z1 i3) \/
  (z2 < z1/\∃ sm,p0 bop uop p s0 z2 sm/\p0 bop uop q sm z1 i3):=by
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
lemma Id (e:List ℕ) {xs ys:List ℕ} (h:B2 xs ys) :
  B2 (e++xs) (e++ys):=by
 induction e with
 | nil=>exact h
 | cons a e ih=>exact Or.inr ⟨rfl,ih⟩
lemma Jr:∀ (t:ℕ) (P:List ℕ->Prop),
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
def q0 (f:ℕ->ℕ->Finset ℕ) (e:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (p0 f e false s0 z sm/\q0 f e un zs sm s) \/
   (0 < un/\p0 f e true s0 z sm/\q0 f e (un - 1) zs sm s)
lemma Ip {u1 u2:ℕ} {p q:List ℕ} {s0 s1 i3:Finset ℕ}
  (h1:q0 bop uop u1 p s0 s1) (h2:q0 bop uop u2 q s1 i3) :
  q0 bop uop (u1+u2) (p++q) s0 i3:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Jg {un:ℕ} {e:Bool} {p:List ℕ} {s0 s1 i3:Finset ℕ} {z:ℕ}
  (h1:q0 bop uop un p s0 s1) (h2:p0 bop uop e s1 z i3) :
  q0 bop uop (un+e.toNat) (p++[z]) s0 i3:=by
 apply Ip h1
 cases e with
 | false=>exact ⟨i3,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨i3,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Hr {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:q0 bop uop u1 p s0 s1) (h2:h9 bop uop goal u2 q s1) :
  h9 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Ia {un:ℕ} {p:List ℕ} {f s0 s:Finset ℕ}
  (l:s0 ⊆ f) (h:q0 bop uop un p s0 s) :
  l4 bop uop p.length un f s:=by
 have go:∀ (p:List ℕ) (u e un1:ℕ) (s1 i3:Finset ℕ),
   l4 bop uop u e f s1->q0 bop uop un1 p s1 i3 ->
   l4 bop uop (u+p.length) (e+un1) f i3:=by
  intro p;induction p with
  | nil =>
   intro u e un1 s1 i3 hr i
   rcases i with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u e un1 s1 i3 hr i
   rcases i with ⟨sm,⟨k,j⟩ | ⟨hpos,k,j⟩⟩
   . have hr':=V8 hr k
     have res:=ih (u+1) e un1 sm i3 (by simpa using hr') j
     simpa [length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=V8 hr k
     have res:=ih (u+1) (e+1) (un1 - 1) sm i3 (by simpa using hr') j
     have m:(e+1)+(un1 - 1)=e+un1:=by omega
     rw [m] at res;simpa [length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s l h
lemma Ht:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (h s:Finset ℕ),
  q0 bop uop un (L++[z1]) h s ->
  ∃ (i:Bool) (e:ℕ) (f:Finset ℕ),
   e+i.toNat=un/\q0 bop uop e L h f/\p0 bop uop i f z1 s:=by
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
lemma In {k t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (a2:∀ zs,zs.length < t->∀ s ⊆ av0,¬ h9 bop uop goal k zs s)
  (a1:∀ ys,ys.length=t->(∃ s' ⊆ av0,h9 bop uop goal k ys s')->¬ B2 ys full_zs) :
  ∀ (o:List ℕ) (p:List ℕ) (h f:ℕ) (s:Finset ℕ),
   h+f<=k ->
   p++o=full_zs ->
   full_zs.length=t ->
   q0 bop uop h p s0 s ->
   h9 bop uop goal f o s ->
   l7 bop uop goal f (p.getLastD 0) o s:=by
 intro o;induction o with
 | nil=>intro p h f s _ _ _ _ al;exact al
 | cons z2 o ih =>
  intro p h f s hsum j x n al;have r:∀ (m:Bool) (i:ℕ) (s_next:Finset ℕ),
    m.toNat+i<=f ->
    p0 bop uop m s z2 s_next ->
    h9 bop uop goal i o s_next ->
    D4 bop uop m (p.getLastD 0) s z2 s_next /\
    l7 bop uop goal i z2 o s_next:=by
   intro m i s_next hnu2 q e;have ai:D4 bop uop m (p.getLastD 0) s z2 s_next:=by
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
      Ht prev_rev.reverse h z1 s0 s (hp ▸ n)
     rcases Jf ao q hnot with ⟨s',hs'sub,l⟩ | ⟨av,sm,ac,ab⟩
     . have ah:l4 bop uop prev_rev.reverse.length u_prev av0 s' :=
        M3 (Ia hs0 u) hs'sub
       have v:h9 bop uop goal (isU1.toNat+i) (z1::o) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨l,by simpa using e⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,l,by simpa using e⟩⟩
       have ak:j0 bop uop goal (1+o.length) (isU1.toNat+i) s':=by
        simpa [Nat.add_comm] using V2 v
       have af:j0 bop uop goal (prev_rev.reverse.length+(1+o.length)) k av0 :=
        y7 (X7 ah ak) (by omega)
       obtain ⟨zs',hzs'_le,s_w,ap,ag⟩:=X5 af;have aj:zs'.length < t:=by
        rw [<- j,hp] at x;simp only [length_append,length_cons,length_nil] at x;omega
       exact a2 zs' aj s_w ap ag
     . let ys:=prev_rev.reverse++(z2::z1::o)
       have z:h9 bop uop goal (m.toNat+(isU1.toNat+i)) (z2::z1::o) s_prev:=by
        have h1:h9 bop uop goal (isU1.toNat+i) (z1::o) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨ab,by simpa using e⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,ab,by simpa using e⟩⟩
        cases m with
        | false=>exact ⟨sm,Or.inl ⟨ac,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,ac,by simpa using h1⟩⟩
       have ae:h9 bop uop goal k ys s0 :=
        V9 (Hr u z) (by omega)
       have aa:ys.length=t:=by
        rw [<- j,hp] at x;simp only [ys,length_append,length_cons,length_nil] at x ⊢;omega
       have ar:B2 ys full_zs:=by
        have an:full_zs=prev_rev.reverse++(z1::z2::o):=by rw [<- j,hp];simp
        rw [an];exact Id prev_rev.reverse (Or.inl av)
       exact a1 ys aa ⟨s0,hs0,ae⟩ ar
   have hreach':q0 bop uop (h+m.toNat) (p++[z2]) s0 s_next:=Jg n q;have heq':(p++[z2])++o=full_zs:=by simpa [List.append_assoc] using j
   have hlast':(p++[z2]).getLastD 0=z2:=by simp
   have htl_por:=ih (p++[z2]) (h+m.toNat) i s_next (by omega) heq' x hreach' e
   rw [hlast'] at htl_por;exact ⟨ai,htl_por⟩
  rcases al with ⟨s_next,⟨q,e⟩ | ⟨aq,q,e⟩⟩
  . obtain ⟨am,ad⟩:=r false f s_next (by simp) q e
    exact ⟨s_next,Or.inl ⟨am,ad⟩⟩
  . obtain ⟨am,ad⟩:=r true (f - 1) s_next (by simp;omega) q e
    exact ⟨s_next,Or.inr ⟨aq,am,ad⟩⟩
theorem Jj {k nu:ℕ} {j:Finset ℕ} (h:j0 bop uop goal k nu j) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ j,l7 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,p,s0,hs0,l⟩:=X5 h;have n:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ j,h9 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,l⟩
 let t:=Nat.find n
 have m:t<=k:=le_trans (Nat.find_min' n ⟨zs0,rfl,s0,hs0,l⟩) p;have i:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ j,h9 bop uop goal nu zs s:=Nat.find_spec n;have f:∀ zs,zs.length < t->∀ s ⊆ j,¬ h9 bop uop goal nu zs s:=by
  intro zs q s hs o;exact Nat.find_min n q ⟨zs,rfl,s,hs,o⟩
 obtain ⟨zs,e,⟨s,hs,o⟩,hlex_min⟩ :=
  Jr t (fun xs=>∃ s ⊆ j,h9 bop uop goal nu xs s) i
 refine ⟨zs,e ▸ m,s,hs,?_⟩;have hpor:=In hs f hlex_min zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ o
 simpa using hpor
end Por
section Lists
theorem Ni {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [<- List.take_append_drop c L,all_append,h1,h2];rfl
theorem Ny {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
theorem o6 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Ni L f c h1 h2
theorem g2 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Ny L f s c h1 h2
theorem a9 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Nk {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem G7 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Aa {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma g7 (a b:ℕ):land a b=a&&&b:=rfl
lemma g8 (a b:ℕ):lor a b=a|||b:=rfl
lemma q1 (a b:ℕ):xor a b=a^^^b:=rfl
theorem c8 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a5 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma I0 (x l:ℕ):a5 x l=(x/64^l) % 64:=by
 unfold a5;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma n1 (x:ℕ):a5 x 0=x % 64:=by rw [I0];simp
lemma n0 (x l:ℕ):a5 x (l+1)=a5 (x/64) l:=by
 rw [I0,I0,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma r6 (x y l:ℕ):a5 (x&&&y) l=a5 x l&&&a5 y l:=by
 unfold a5;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma n2 (x y l:ℕ):a5 (x|||y) l=a5 x l|||a5 y l:=by
 unfold a5;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma M4:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a5 x l+a5 y l < 64) ->
  x+y < 64^L/\∀ l < L,a5 (x+y) l=a5 x l+a5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:x % 64+y % 64 < 64:=by simpa [n1] using e 0 (Nat.zero_lt_succ L)
  have f:∀ l < L,a5 (x/64) l+a5 (y/64) l < 64:=fun l hl=>by
   simpa [n0] using e (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [n1,n1,n1,i]
    | succ l=>rw [n0,n0,n0,j];exact h l (Nat.lt_of_succ_lt_succ hl)
lemma k4:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a5 y l<=a5 x l) ->
  x - y < 64^L/\∀ l < L,a5 (x - y) l=a5 x l - a5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have p:x=0:=by simp at hx;omega
  have o:y=0:=by simp at hy;omega
  subst p o;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy n;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:y % 64<=x % 64:=by simpa [n1] using n 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,a5 (y/64) l<=a5 (x/64) l:=fun l hl=>by
   simpa [n0] using n (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have hge_div:y/64<=x/64:=by
   by_contra m
   have q:x/64 < y/64:=Nat.lt_of_not_le m
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,a5 b l<=a5 a l)->b<=a:=by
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
def e7:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*e7 L
def j9 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j9 K rest
lemma r4:∀ (L x:ℕ),x < 64^L ->
  (x&&&e7 L=e7 L<->∀ l < L,32<=a5 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [e7]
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
  rw [f];unfold e7;have hm:(32+64*e7 L) % 64=32:=by omega
  have hd:(32+64*e7 L)/64=e7 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [n1];exact h0
    | succ l=>rw [n0];exact k l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [n1] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [n0] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma H0 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  j9 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a5 (j9 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j9],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=h p (by simp)
  obtain ⟨hlt,e⟩:=ih (fun q hq=>h q (List.mem_cons_of_mem _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold j9;refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [n1];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [n0];have f:((32+K - p.2)+64*j9 K rest)/64=j9 K rest:=by omega
     rw [f];simpa [List.getD_cons_succ] using e l (Nat.lt_of_succ_lt_succ hl)
lemma r3 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Q0 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma I3 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Jw {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Ix {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Ji {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Jx {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Ke {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma q2 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def l9:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*l9 n
lemma N4 (L:ℕ):l9 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold l9;rw [Nat.pow_succ,Nat.mul_comm];omega
lemma C9 (L l:ℕ) (hl:l < L):a5 (l9 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold l9
  cases l with
  | zero=>rw [n1];omega
  | succ l =>
   rw [n0];have e:(1+64*l9 L)/64=l9 L:=by omega
   rw [e];exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma Hs (L:ℕ):e7 L=32*l9 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold e7 l9;rw [ih];omega
lemma Iz (L:ℕ):shiftRight (e7 L) 5=l9 L:=by
 change (e7 L)>>>5=l9 L;rw [Nat.shiftRight_eq_div_pow,Hs];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma D8 (x y l:ℕ):a5 (x^^^y) l=a5 x l^^^a5 y l:=by
 unfold a5;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Y4 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma W8:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a5 x l=a5 y l)->x=y:=by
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
lemma Kf {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Ko {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma N7 (a b:ℕ):a<=a|||b:=by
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
lemma N3 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact N7 (a&&&b) a
lemma W9 (a b:ℕ):a&&&b<=b:=by
 rw [Nat.and_comm];exact N3 b a
end BitPacked
section MaskOps
def d5 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f1 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def i7 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Z6 (M a b:ℕ):d5 M a b=d5 M b a:=by
 simp [d5,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma p9 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma q5 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma D5 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma w6 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma W5 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:i7 M' av (a&&&M')) (hb:i7 M' av (b&&&M'))
  (hz:z ∈ d5 M a b) :
  i7 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ d5 M' a' b'):=by
 simp only [d5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [p9] at h0 h1 ⊢
       rcases ha with ha0 | j | f
       . simp [ha0] at h0
       . left;rw [j,Nat.and_comm,p9];simpa [Nat.and_self] using hb
       . rcases hb with i | h | e
         . simp [i] at h0
         . left;rw [h,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [q5] at h0 h1 ⊢
       rcases ha with ha0 | j | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [j,Nat.or_comm,w6 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with i | h | e
         . left;rw [i,Nat.or_zero];exact Or.inr (Or.inr f)
         . rw [h,w6 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma W6 {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:i7 M' av (a&&&M')) (hz:z ∈ f1 M a) :
  i7 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ f1 M' a'):=by
 simp only [f1,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [D5 e]
 rcases ha with ha0 | h | f
 . left;right;left;simp [ha0]
 . left;left;simp [h]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',f,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def e9 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma r5 (M' w:ℕ):e9 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold e9;simp
theorem V1 {M M' target:ℕ} (v:M'&&&M=M')
  (ad:target&&&M'≠0) (ac:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   h9 (d5 M) (f1 M) target nu zs s ->
   (∀ w ∈ s,i7 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>e9 M' w=true)).card<=zs.length /\
    j0 (d5 M') (f1 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av y i;change s={target} at y;subst y;have af:e9 M' target=false:=by
   cases h:e9 M' target
   . rfl
   . rcases (r5 M' target).mp h with h0 | h1
     . exact absurd h0 ad
     . exact absurd h1 ac
  have ag:({target}:Finset ℕ).filter (fun w=>e9 M' w=true)=∅:=by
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
    have f:∀ w ∈ rest,i7 M' av (w&&&M'):=fun w hw =>
     i w (hs ▸ Finset.mem_union_right _ hw)
    have o:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have u:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=i a o;have hb_inv:=i b u;have e:(s.filter (fun w=>e9 M' w=true)).card ≤
      (rest.filter (fun w=>e9 M' w=true)).card +
      (if e9 M' a=true then 1 else 0)+(if e9 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union];have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>e9 M' w=true))
      (rest.filter (fun w=>e9 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>e9 M' w=true)).card ≤
       (if e9 M' a=true then 1 else 0)+(if e9 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton];split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>e9 M' w=true)).card =
      (rest.filter (fun w=>e9 M' w=true)).card+(if e9 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert];split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>a1 (Finset.mem_filter.mp hm).1)]
     . simp
    have p:e9 M' a=true->e9 M' b=true->e9 M' z=true:=by
     intro k n;rw [r5] at k n ⊢;simp only [d5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [p9]
       rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [q5]
       rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases q:e9 M' a=true\/e9 M' b=true\/e9 M' z=true
    . have j:i7 M' av (z&&&M'):=by
       rcases q with k | n | hfz
       . rcases (r5 M' a).mp k with h0 | h1
         . simp only [d5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [p9,h0];left;simp
           . rw [q5,h0,Nat.zero_or];exact hb_inv
         . simp only [d5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [p9,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [q5,h1,Nat.or_comm,w6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r5 M' b).mp n with h0 | h1
         . simp only [d5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [p9,h0];left;simp
           . rw [q5,h0,Nat.or_zero];exact ha_inv
         . simp only [d5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [p9,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [q5,h1,w6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r5 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,i7 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z rest) av r hinv';refine ⟨m',?_,hb'⟩;simp only [length_cons]
      cases k:e9 M' a <;> cases n:e9 M' b
      . simp only [k,n,false_eq_true,↓reduceIte] at e hcard_s';omega
      . simp only [k,n,false_eq_true,↓reduceIte] at e hcard_s';omega
      . simp only [k,n,false_eq_true,↓reduceIte] at e hcard_s';omega
      . have hfz:=p k n
        simp only [k,n,hfz,↓reduceIte] at e hcard_s';omega
    . push Not at q
      obtain ⟨k,n,hfz⟩:=q;have hfa':e9 M' a=false:=Bool.eq_false_iff.mpr k;have hfb':e9 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':e9 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',false_eq_true,↓reduceIte,Nat.add_zero] at e hcard_s'
      rcases W5 av ha_inv hb_inv hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,i7 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) av r hinv';exact ⟨m',by simp only [length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,i7 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) (insert (z&&&M') av) r hinv';exact ⟨m'+1,by simp only [length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have a1:z ∉ rest:=fun hm=>t (hs ▸ Finset.mem_union_right _ hm)
    have f:∀ w ∈ rest,i7 M' av (w&&&M'):=fun w hw =>
     i w (hs ▸ Finset.mem_union_right _ hw)
    have o:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=i a o;have aa:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1);have l:e9 M' z=e9 M' a:=by
     rw [aa,Bool.eq_iff_iff,r5,r5,D5 v];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [<- Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [<- Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have e:(s.filter (fun w=>e9 M' w=true)).card ≤
      (rest.filter (fun w=>e9 M' w=true)).card+(if e9 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton];have hu:=Finset.card_union_le (if e9 M' a=true then {a} else ∅)
      (rest.filter (fun w=>e9 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>e9 M' w=true)).card =
      (rest.filter (fun w=>e9 M' w=true)).card+(if e9 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,l];split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>a1 (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases k:e9 M' a=true
    . have j:i7 M' av (z&&&M'):=by
       rcases (r5 M' z).mp (l ▸ k) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,i7 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av r hinv';exact ⟨m',by simp only [length_cons];omega,y7 hb' (by omega)⟩
    . rcases W6 v av ha_inv hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,i7 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av r hinv';exact ⟨m',by simp only [length_cons];omega,y7 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z rest,i7 M' (insert (z&&&M') av) (w&&&M'):=by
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
def u0:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*u0 l
theorem P1 (l:List Bool) (i:ℕ):(u0 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [u0]
 | cons b l ih =>
  cases i with
  | zero=>simp only [u0,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,<- ih i]
   congr 1;simp only [u0];cases b
   . simp
   . simp;omega
lemma J3 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [Bool.not_false,beq_iff_eq];apply Nat.eq_of_testBit_eq;intro k
   rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [Bool.not_true,beq_eq_false_iff_ne];intro h0
   have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def p7 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) pairs
def p6 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) pairs
lemma Qf (pairs:List (ℕ×ℕ)) (w:ℕ):p7 pairs w=u0 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (p7 tl w))) (Nat.mul 2 (p7 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw [J3,ih,List.map_cons,u0];cases w.testBit pq.1 <;> simp
lemma Qe (pairs:List (ℕ×ℕ)) (w:ℕ):p6 pairs w=u0 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (p6 tl w))) (Nat.mul 2 (p6 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw [J3,ih,List.map_cons,u0];cases w.testBit pq.2 <;> simp
lemma Y2 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma q4 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p7 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [Qf,P1,Y2]
lemma q3 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p6 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [Qe,P1,Y2]
lemma Of (pairs:List (ℕ×ℕ)) (a b:ℕ):p7 pairs (a&&&b)=p7 pairs a&&&p7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,q4,q4,q4];split_ifs <;> simp
lemma Pd (pairs:List (ℕ×ℕ)) (a b:ℕ):p7 pairs (a|||b)=p7 pairs a|||p7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,q4,q4,q4];split_ifs <;> simp
lemma Od (pairs:List (ℕ×ℕ)) (a b:ℕ):p6 pairs (a&&&b)=p6 pairs a&&&p6 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,q3,q3,q3];split_ifs <;> simp
lemma Ol (pairs:List (ℕ×ℕ)) (a b:ℕ):p6 pairs (a|||b)=p6 pairs a|||p6 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,q3,q3,q3];split_ifs <;> simp
lemma Og {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  p7 pairs (M^^^a)=(2^pairs.length - 1)^^^p7 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,q4,q4]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Oe {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  p6 pairs (M^^^a)=(2^pairs.length - 1)^^^p6 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,q3,q3]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def E0 (M target:ℕ) (e:List ℕ):List (ℕ×ℕ):=(e.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p=>(e.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def P2 (pq:ℕ×ℕ):Bool:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def r9 (M target:ℕ) (e:List ℕ):List (ℕ×ℕ) :=
 let pos:=e.filter fun b=>M.testBit b&&target.testBit b
 let neg:=e.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>P2 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!P2 (p,q)).map fun q=>(p,q))
lemma N2 (M target:ℕ) (e:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ r9 M target e<->pq ∈ E0 M target e:=by
 simp only [r9,E0,mem_append,List.mem_flatMap,mem_map,List.mem_filter];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:P2 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma O3 (M target:ℕ) (e:List ℕ) :
  ∀ pq ∈ r9 M target e,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq f;rw [N2] at f;simp only [E0,List.mem_flatMap,mem_map,List.mem_filter,and_eq_true,Bool.not_eq_true'] at f
 rcases f with ⟨p,⟨_,k,i⟩,q,⟨_,j,h⟩,rfl⟩
 exact ⟨k,i,j,h⟩
end Encoding
structure E where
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
 ws:List E
 deriving DecidableEq
inductive m0 where
 | nil:m0
 | cons:E->ℕ->m0->m0
inductive c9 where
 | nil:c9
 | cons:E->ℕ->ℕ->c9->c9
inductive c4 where
 | nil:c4
 | cons:E->Bool->ℕ->c4->c4
section FastEval
def e4 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def G3 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
theorem a7 (n:ℕ) (f:ℕ->Bool):e4 n f=f n:=rfl
theorem x9 {α:Type} (n:ℕ) (f:ℕ->α):G3 n f=f n:=rfl
theorem c6 (x y:Bool):Bool.rec y true x=(x||y):=by cases x <;> rfl
lemma n4 (x y:Bool):(if x=true then true else y)=(x||y):=by cases x <;> rfl
lemma f5 {c t:Bool} (h:Bool.rec false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma f7 {c t:Bool} (hc:c=true) (ht:t=true) :
 Bool.rec false t c=true:=by rw [hc];exact ht
def g6 (ls a b s:ℕ):Bool:=Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def x8 (ls a s:ℕ):Bool:=Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
theorem Oh (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):g6 ls a b s=true:=by
 unfold g6;simp only [c8]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Nt (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):x8 ls a s=true:=by
 unfold x8;simp only [c8]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem m8 (ls a b s:ℕ):g6 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold g6;simp only [c8]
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
def d0 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a8 (d:Bool) (ws:List E):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (d0 d w) ih) ws
theorem x4 (d:Bool):a8 d []=0:=rfl
theorem m4 (d:Bool) (w:E) (ws:List E):a8 d (w::ws)=(d0 d w)|||a8 d ws:=rfl
theorem w7 (d:Bool) (l1 l2:List E):a8 d (l1++l2)=a8 d l1|||a8 d l2:=by
 induction l1 with
 | nil=>simp [x4]
 | cons x xs ih=>simp [m4,ih,Nat.or_assoc]
theorem N9 (d:Bool) (l:List E):a8 d l.reverse=a8 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [List.reverse_cons,w7,ih,m4,m4,x4,Nat.or_zero,Nat.or_comm]
theorem k6 (d:Bool) (ws:List E) (r:ℕ) :
  (a8 d ws).testBit r=ws.any (fun w=>(d0 d w).testBit r):=by
 induction ws with
 | nil=>simp [x4]
 | cons w ws ih=>simp [m4,ih]
def X (ws:List E):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def Y (ws:List E):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def B5 (d:Bool):List E->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=B5 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,i3::_=>lor (d0 d w2) i3::rest
  | _,[]=>[0]
theorem Lp (d:Bool):∀ ws:List E,
  B5 d ws=match ws with | []=>[] | _::tl=>a8 d tl::B5 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold B5
   simp only [ih];rfl
theorem l3 (ws:List E):X ws=a8 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (X ws)=lor w.s0 (a8 false ws);rw [ih]
theorem k0 (ws:List E):Y ws=a8 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (Y ws)=lor w.s1 (a8 true ws);rw [ih]
def p5:List E->m0
 | []=>.nil
 | w::tl=>.cons w (X tl) (p5 tl)
def d4:List E->c9
 | []=>.nil
 | w::tl=>.cons w (Y tl) (X tl) (d4 tl)
noncomputable def B1 (l:m0):List E:=m0.rec (motive:=fun _=>List E) [] (fun w _ _ ih=>w::ih) l
noncomputable def i5 (l:c9):List E:=c9.rec (motive:=fun _=>List E) [] (fun w _ _ _ ih=>w::ih) l
theorem N1 (ws:List E):B1 (p5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::B1 (p5 tl)=w::tl;rw [ih]
theorem j6 (ws:List E):i5 (d4 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::i5 (d4 tl)=w::tl;rw [ih]
def Q8 (ws:List E) (k:ℕ->c9->Bool):Bool:=List.rec (motive:=fun _=>(ℕ->ℕ->c9->Bool)->Bool) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun suf0 suf1 tl=>let nsuf0:=lor w.s0 suf0;let nsuf1:=lor w.s1 suf1;k nsuf0 nsuf1 (.cons w suf1 suf0 tl)) ws (fun suf0 _ l2=>k suf0 l2)
theorem Z9 (ws:List E) (k:ℕ->c9->Bool) :
  Q8 ws k=k (X ws) (d4 ws):=by
 have go:∀ (l:List E) (k2:ℕ->ℕ->c9->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->c9->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let f:=lor w.s0 suf0;
      let e:=lor w.s1 suf1;
       k f e (.cons w suf1 suf0 tl))
    l k2=k2 (X l) (Y l) (d4 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [a7];rfl
 exact go ws (fun suf0 _ l2=>k suf0 l2)
def f0 (pz e:ℕ):List E->c4
 | []=>.nil
 | w::tl=>.cons w (beq (land (sub pz w.c) e) e) (Y tl) (f0 pz e tl)
noncomputable def m5 (l:c4):List E:=c4.rec (motive:=fun _=>List E) [] (fun w _ _ _ ih=>w::ih) l
theorem m9 (pz e:ℕ) (ws:List E):m5 (f0 pz e ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::m5 (f0 pz e tl)=w::tl;rw [ih]
def Af (pz e:ℕ) (ws:List E) (k:ℕ->c4->Bool):Bool:=List.rec (motive:=fun _=>(ℕ->ℕ->c4->Bool)->Bool) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun suf0 suf1 tl=>let nsuf0:=lor w.s0 suf0;let nsuf1:=lor w.s1 suf1;Bool.rec (k nsuf0 nsuf1 (.cons w false suf1 tl)) (k nsuf0 nsuf1 (.cons w true suf1 tl)) (beq (land (sub pz w.c) e) e)) ws (fun suf0 _ l1k=>k suf0 l1k)
theorem Z5 (pz e:ℕ) (ws:List E) (k:ℕ->c4->Bool) :
  Af pz e ws k=k (X ws) (f0 pz e ws):=by
 have go:∀ (l:List E) (k2:ℕ->ℕ->c4->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->c4->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let i:=lor w.s0 suf0;
      let f:=lor w.s1 suf1;
      Bool.rec
       (k i f (.cons w false suf1 tl))
       (k i f (.cons w true suf1 tl))
       (beq (land (sub pz w.c) e) e))
    l k2=k2 (X l) (Y l) (f0 pz e l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih]
   cases h:beq (land (sub pz w.c) e) e <;> simp only [f0,X,Y,h]
 exact go ws (fun suf0 _ l1k=>k suf0 l1k)
def J1 (ws:List E) (k:ℕ->m0->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->m0->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun suf0 tl=>let ns:=lor w.s0 suf0;k ns (.cons w suf0 tl))
  ws k
theorem I6 (ws:List E):∀ k,J1 ws k=k (X ws) (p5 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change J1 tl _=_;rw [ih];simp only [a7];rfl
def f4:List E->ℕ
 | []=>0
 | w::tl=>w.s1|||f4 tl
def f8:List E->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f4 tl)|||f8 tl
lemma H7 (l1 l2:List E):f4 (l1++l2)=f4 l1|||f4 l2:=by
 induction l1 with
 | nil=>simp [f4]
 | cons w tl ih=>simp [f4,ih,Nat.or_assoc]
lemma O9 (l1 l2:List E):f8 (l1++l2)=(f4 l1&&&f4 l2)|||f8 l1|||f8 l2:=by
 induction l1 with
 | nil=>simp [f4,f8]
 | cons w tl ih =>
  simp only [List.cons_append,f8,f4,H7,ih];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases w.s1.testBit r <;> cases (f4 tl).testBit r <;> cases (f4 l2).testBit r <;> cases (f8 tl).testBit r <;> cases (f8 l2).testBit r <;> rfl
lemma O5 (l:List E):f4 l.reverse=f4 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,H7,ih];simp [f4,Nat.or_comm]
lemma Y8 (l:List E):f8 l.reverse=f8 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [List.reverse_cons,O9,O5,ih];simp only [f4,f8,Nat.or_zero,Nat.and_zero];rw [Nat.and_comm,Nat.or_comm]
lemma Y9 (ws:List E) (r:ℕ) :
  (f4 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f4]
 | cons w tl ih=>simp [f4,ih]
lemma G8 (ws:List E) (r:ℕ) :
  (f8 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [f8,Nat.testBit_lor,Nat.testBit_land,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h
  rcases mem_cons.mp f with rfl | hw1' <;> rcases mem_cons.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f4 tl).testBit r=true:=by
     rw [Y9,List.any_eq_true];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f4 tl).testBit r=true:=by
     rw [Y9,List.any_eq_true];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def u3 (ws:List E) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=List.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma y8 (ws:List E):∀ s d k,
  u3 ws s d k=k (s|||f4 ws) (d|||(s&&&f4 ws)|||f8 ws):=by
 induction ws with
 | nil=>intro s d k;simp [u3,f4,f8]
 | cons w tl ih =>
  intro s d k;change u3 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw [ih]
  congr 1
  . simp only [f4,g8,Nat.or_assoc]
  . simp only [f4,f8,g8,g7]
    apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f4 tl).testBit r <;> cases (f8 tl).testBit r <;> rfl
noncomputable def Z7 (ws:c9) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=c9.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Kh (ws:c9):∀ s d k,Z7 ws s d k=u3 (i5 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def B4 (e:ℕ) (w:E):Bool:=beq (land e w.s0) 0||beq (land e w.a0) 0
def v6 (e:ℕ) (w:E):ℕ:=if beq (land e w.s0) 0 then (if beq (land e w.a0) 0 then w.s1 else w.a0) else w.s0
def m6 (e:ℕ):List E->ℕ
 | []=>0
 | w::tl=>v6 e w|||m6 e tl
lemma N5 (e:ℕ) (l1 l2:List E) :
  m6 e (l1++l2)=m6 e l1|||m6 e l2:=by
 induction l1 with
 | nil=>simp [m6]
 | cons w tl ih=>simp [m6,ih,Nat.or_assoc]
lemma X4 (e:ℕ) (l:List E):m6 e l.reverse=m6 e l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,N5,ih];simp [m6,Nat.or_comm]
lemma Jm (e:ℕ) (ws:List E) (r:ℕ) :
  (m6 e ws).testBit r=ws.any (fun w=>(v6 e w).testBit r):=by
 induction ws with
 | nil=>simp [m6]
 | cons w tl ih=>simp [m6,ih]
def n3 (e:ℕ) (ws:List E) (f:ℕ) (k:ℕ->Bool):Bool:=List.rec (motive:=fun _=>ℕ->Bool) k (fun w _ ih f=>Bool.rec (Bool.rec false (ih (lor f w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor f w.a0)) (ih (lor f w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws f
lemma O7 (e:ℕ) (ws:List E):∀ f k,
  n3 e ws f k=(ws.all (B4 e)&&k (f|||m6 e ws)):=by
 induction ws with
 | nil=>intro f k;simp [n3,m6]
 | cons w tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (n3 e tl (lor f w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (n3 e tl (lor f w.a0) k) (n3 e tl (lor f w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [c8,ih,all_cons,B4,v6,m6,g8,Nat.or_assoc]
  cases beq (land e w.s0) 0 <;> cases beq (land e w.a0) 0 <;> simp
noncomputable def E4 (e:ℕ) (ws:c9) (f:ℕ) (k:ℕ->Bool):Bool:=c9.rec (motive:=fun _=>ℕ->Bool) k (fun w _ _ _ ih f=>Bool.rec (Bool.rec false (ih (lor f w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor f w.a0)) (ih (lor f w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws f
lemma Kg (e:ℕ) (ws:c9):∀ f k,E4 e ws f k=n3 e (i5 ws) f k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (E4 e tl (lor f w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (E4 e tl (lor f w.a0) k) (E4 e tl (lor f w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [ih];rfl
def p4 (e:ℕ) (ws:List E):Bool:=u3 ws 0 0 fun _ d=>let once:=xor e d;n3 once ws 0 fun cov=>beq cov e
lemma O8 (e:ℕ) (ws:List E) :
  p4 e ws=(ws.all (B4 (e^^^f8 ws))&&beq (m6 (e^^^f8 ws) ws) e):=by
 unfold p4;rw [y8,O7];simp [q1]
noncomputable def H3 (l i h f:ℕ) (j k:List E) (e:c9):Bool :=
 u3 j h 0 fun s1 d1 =>
 u3 k s1 d1 fun i3 d2 =>
 Z7 e i3 d2 fun _ d3 =>
  let once:=xor l d3;
   let go (cov0:ℕ):Bool :=
    n3 once j cov0 fun c1 =>
    n3 once k c1 fun c2 =>
    E4 once e c2 fun c3=>beq c3 l
   Bool.rec
    (Bool.rec false (go i) (beq (land once f) 0))
    (Bool.rec (go f) (go h) (beq (land once f) 0))
    (beq (land once i) 0)
def y0 (f e j k h i:ℕ):Bool:=let L9:=lor e j;Bool.rec (Bool.rec (let o1:=lor e k;Bool.rec (beq (lor o1 i) f) true (beq (lor o1 h) f)) true (beq (lor L9 i) f)) true (beq (lor L9 h) f)
def g1 (f h e:List E):List E:=f.reverse++(h.reverse++e)
lemma G9 (i:ℕ) (nw:E) (f h:List E) (e:c9) :
  H3 i nw.s0 nw.s1 nw.a0 f h e =
   p4 i (nw::g1 f h (i5 e)):=by
 unfold H3;rw [y8,y8,Kh,y8,O8];have j :
   ((((0|||(nw.s1&&&f4 f)|||f8 f) |||
    ((nw.s1|||f4 f)&&&f4 h)|||f8 h) |||
    (((nw.s1|||f4 f)|||f4 h)&&&f4 (i5 e))|||f8 (i5 e))) =
   f8 (nw::g1 f h (i5 e)):=by
  simp only [g1,f8,f4,O9,H7,Y8,O5,g7,g8];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land,Nat.zero_testBit]
  cases nw.s1.testBit r <;> cases (f4 f).testBit r <;> cases (f8 f).testBit r <;>
  cases (f4 h).testBit r <;> cases (f8 h).testBit r <;>
  cases (f4 (i5 e)).testBit r <;> cases (f8 (i5 e)).testBit r <;> rfl
 rw [show xor i _=i^^^f8 (nw::g1 f h (i5 e)) from congrArg (i^^^·) j]
 set once:=i^^^f8 (nw::g1 f h (i5 e))
 simp only [c8,Kg,O7,g1,all_cons,all_append,all_reverse,
  B4,v6,m6,N5,X4,g8,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 simp [Nat.or_assoc]
noncomputable def Z2 (ws:c4) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=c4.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Jz (ws:c4):∀ s d k,Z2 ws s d k=u3 (m5 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
noncomputable def z3 (e:ℕ) (ws:c4) (f:ℕ) (k:ℕ->Bool):Bool:=c4.rec (motive:=fun _=>ℕ->Bool) k (fun w _ _ _ ih f=>Bool.rec (Bool.rec false (ih (lor f w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor f w.a0)) (ih (lor f w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws f
lemma Jy (e:ℕ) (ws:c4):∀ f k,z3 e ws f k=n3 e (m5 ws) f k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (z3 e tl (lor f w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (z3 e tl (lor f w.a0) k) (z3 e tl (lor f w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [ih];rfl
noncomputable def G5 (j m k l:ℕ) (e:E) (h i:List E) (f:c4):Bool :=
 u3 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 u3 i s1 d1 fun i3 d2 =>
 Z2 f i3 d2 fun _ d3 =>
 let once:=xor j d3;
  let go (cov0:ℕ):Bool :=
   Bool.rec
    (Bool.rec false
     (n3 once h (lor cov0 e.s0) fun c1 =>
      n3 once i c1 fun c2 =>
      z3 once f c2 fun c3=>beq c3 j)
     (beq (land once e.a0) 0))
    (Bool.rec
     (n3 once h (lor cov0 e.a0) fun c1 =>
      n3 once i c1 fun c2 =>
      z3 once f c2 fun c3=>beq c3 j)
     (n3 once h (lor cov0 e.s1) fun c1 =>
      n3 once i c1 fun c2 =>
      z3 once f c2 fun c3=>beq c3 j)
     (beq (land once e.a0) 0))
    (beq (land once e.s0) 0)
  Bool.rec
   (Bool.rec false (go m) (beq (land once l) 0))
   (Bool.rec (go l) (go k) (beq (land once l) 0))
   (beq (land once m) 0)
lemma w3 (j:ℕ) (nw e:E) (h i:List E) (f:c4) :
  G5 j nw.s0 nw.s1 nw.a0 e h i f =
   p4 j (nw::e::g1 h i (m5 f)):=by
 unfold G5;rw [y8,y8,Jz,y8,O8];have k :
   ((((land nw.s1 e.s1|||(lor nw.s1 e.s1&&&f4 h)|||f8 h) |||
    ((lor nw.s1 e.s1|||f4 h)&&&f4 i)|||f8 i) |||
    (((lor nw.s1 e.s1|||f4 h)|||f4 i)&&&f4 (m5 f))|||f8 (m5 f))) =
   f8 (nw::e::g1 h i (m5 f)):=by
  simp only [g1,f8,f4,O9,H7,Y8,O5,g7,g8];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f4 h).testBit r <;>
  cases (f8 h).testBit r <;> cases (f4 i).testBit r <;> cases (f8 i).testBit r <;>
  cases (f4 (m5 f)).testBit r <;> cases (f8 (m5 f)).testBit r <;> rfl
 rw [show xor j _=j^^^f8 (nw::e::g1 h i (m5 f)) from congrArg (j^^^·) k]
 set once:=j^^^f8 (nw::e::g1 h i (m5 f))
 simp only [c8,Jy,O7,g1,all_cons,all_append,all_reverse,
  B4,v6,m6,N5,X4,g8,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 cases beq (land once e.s0) 0 <;> cases beq (land once e.a0) 0 <;>
 simp [Nat.or_assoc]
def z6 (z:ℕ) (ws:List E):Bool:=List.rec (motive:=fun _=>Bool) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
theorem Pe (z:ℕ) (ws:List E):z6 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (z6 z xs) true (beq z x.tt)=_;rw [c8,ih,List.map_cons,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def q7 (e z:ℕ) (ws:List E):Bool:=Bool.rec (Bool.rec (Bool.rec true false (z6 z ws)) false (beq z e)) false (beq z 0)
def k7 (z:ℕ) (ws:List E):Bool:=Bool.rec (Bool.rec true false (z6 z ws)) false (beq z 0)
def k8 (e z:ℕ) (ws:List E):Bool:=Bool.rec (Bool.rec true false (z6 z ws)) false (beq z e)
theorem Y3 {e z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map E.tt) :
  q7 e z ws=true:=by
 unfold q7;simp only [c8,Pe];have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:beq z e=false:=by
  cases h:beq z e
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map E.tt).contains z=false:=by
  cases h:(ws.map E.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,false_eq_true,↓reduceIte]
theorem Ib {e z:ℕ} {ws:List E} (h:q7 e z ws=true) :
  k7 z ws=true:=by
 unfold q7 at h;unfold k7;simp only [c8] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:z6 z ws <;> simp_all
theorem Ij {e z:ℕ} {ws:List E} (h:q7 e z ws=true) :
  k8 e z ws=true:=by
 unfold q7 at h;unfold k8;simp only [c8] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:z6 z ws <;> simp_all
def e2 (xs e:List E) (k:List E->Bool):Bool:=List.rec (motive:=fun _=>List E->Bool) (fun e=>k e) (fun x _ ih e=>ih (x::e)) xs e
theorem j3 (xs:List E):∀ e k,e2 xs e k=k (xs.reverse++e):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro e k;change e2 xs (x::e) k=_;rw [ih];simp
def r8 (target:ℕ) (ws:List E):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (beq a.tt target) (fun _ _ _=>false) t) ws
theorem Z3 (target:ℕ) (ws:List E):r8 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [r8];rfl
  | cons _ _=>simp [r8]
def t0 (nb:Bool) (target e:ℕ) (ws:List E):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt target)) (fun b t2 _=>List.rec (motive:=fun _=>Bool) (Bool.rec (beq (lor a.tt b.tt) target) true (beq (land a.tt b.tt) target)) (fun _ _ _=>false) t2) t) ws
def v7 (nb:Bool) (f target e:ℕ) (ws:List E):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt target)) (fun b t2 _=>List.rec (motive:=fun _=>Bool) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) target) true (beq (land a.tt nbw) target)) true (beq (lor na b.tt) target)) true (beq (land na b.tt) target)) true (beq aob e)) true (beq ab e)) nb) true (beq aob target)) true (beq ab target)) true (beq b.tt target)) true (beq a.tt target)) (fun c t3 _=>List.rec (motive:=fun _=>Bool) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) target) true (beq (lor (land b.tt c.tt) a.tt) target)) true (beq (land (lor a.tt c.tt) b.tt) target)) true (beq (lor (land a.tt c.tt) b.tt) target)) true (beq (land aob c.tt) target)) true (beq (lor ab c.tt) target)) true (beq (lor aob c.tt) target)) true (beq (land ab c.tt) target)) true (beq c.tt target)) true (beq b.tt target)) true (beq a.tt target)) (fun _ _ _=>false) t3) t2) t) ws
def f9 (ws:List E):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
theorem t8 (ws:List E):f9 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change f9 _+1=_+1;rw [ih]
def i0 (e tt i j h f l:ℕ) (a b:E) (k:E->Bool):Bool:=Nat.rec (motive:=fun _=>Bool) false (fun tt _=>Nat.rec (motive:=fun _=>Bool) false (fun i _=>Nat.rec (motive:=fun _=>Bool) false (fun j _=>Nat.rec (motive:=fun _=>Bool) false (fun h _=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>Nat.rec (motive:=fun _=>Bool) false (fun l _=>Nat.rec (motive:=fun _=>Bool) false (fun x _=>Nat.rec (motive:=fun _=>Bool) false (fun y _=>Nat.rec (motive:=fun _=>Bool) false (fun zc _=>Nat.rec (motive:=fun _=>Bool) false (fun znc _=>k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩) (add (xor e zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add l 1)) (add f 1)) (add h 1)) (add j 1)) (add i 1)) (add tt 1)
def i1 (e tt i j h f l:ℕ) (a b:E) (k:E->Bool):Bool:=Nat.rec (motive:=fun _=>Bool) false (fun tt _=>Nat.rec (motive:=fun _=>Bool) false (fun i _=>Nat.rec (motive:=fun _=>Bool) false (fun j _=>Nat.rec (motive:=fun _=>Bool) false (fun h _=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>Nat.rec (motive:=fun _=>Bool) false (fun l _=>Nat.rec (motive:=fun _=>Bool) false (fun x _=>Nat.rec (motive:=fun _=>Bool) false (fun y _=>Nat.rec (motive:=fun _=>Bool) false (fun zc _=>Nat.rec (motive:=fun _=>Bool) false (fun znc _=>k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩) (add (xor e zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add l 1)) (add f 1)) (add h 1)) (add j 1)) (add i 1)) (add tt 1)
def Q3 (j k e ls pz:ℕ) (f:Bool) (h:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (l i:List E):Bool :=
 let tt:=xor j a.tt;
 Bool.rec false
  (let pz0:=sub pz a.c;
   Bool.rec false
    (Bool.rec false
     (let baseZ0:=lor (lor (X l) (X i)) a.a0;
      Nat.rec (motive:=fun _=>Bool) false (fun tt _ =>
      Nat.rec (motive:=fun _=>Bool) false (fun zlo _ =>
      Nat.rec (motive:=fun _=>Bool) false (fun zhi _ =>
       e2 l i fun r =>
        let nw:E:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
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
     (q7 j tt ws))
    (beq (land pz0 e) e))
  (x8 ls a.tt tt)
def z5 (j k i f ls pz:ℕ) (e:Bool) (h:ℕ->ℕ->List E->Bool) (ws:List E):List E->List E->Bool:=fun rem pre=>List.rec (motive:=fun _=>List E->Bool) (fun _=>false) (fun a post ih pre=>Bool.rec (ih (a::pre)) true (Bool.rec false (Q3 j k i ls pz e h ws a pre post) (beq (lor f a.s1) k))) rem pre
noncomputable def D3 (o f e pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E) (a b:E) (l h:ℕ) (k n:List E) (i:m0) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;Bool.rec false (Bool.rec false (let za0:=xor zs1 zs0;i0 e tt zlo zhi zs0 zs1 za0 a b fun nw=>e2 n (B1 i) fun m=>e2 k m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pz0 _=>j nw.tt pz0 (nw::r)) (add pz0 1)) (k7 tt ws)) (beq (lor (lor l h) zs0) o)) (beq (land pz0 f) f)
noncomputable def D6 (k p f e pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E) (a b:E) (n h:ℕ) (l o:List E) (i:m0) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;Bool.rec false (Bool.rec false (let za0:=xor zs1 zs0;i1 e tt zlo zhi zs0 zs1 za0 a b fun nw=>e2 o (B1 i) fun m=>e2 l m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pz0 _=>j nw.tt pz0 (nw::r)) (add pz0 1)) (k8 k tt ws)) (beq (lor (lor n h) zs0) p)) (beq (land pz0 f) f)
noncomputable def D7 (k l h e ls pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E)
  (m:m0) (i:List E) (f:ℕ):Bool :=
 m0.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a _ rest ih i f =>
   Bool.rec (ih (a::i) (lor f a.s0)) true (m0.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 post ih2 mid pm0 =>
      Bool.rec (Bool.rec (ih2 (b::mid) (lor pm0 b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (D6 k l h e pz j ws a b pm0 suf0 i mid post tt) (g6 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (D3 l h e pz j ws a b pm0 suf0 i mid post tt) (g6 ls a.tt b.tt tt)))
     rest [] f))
  m i f
noncomputable def A8 (t q e f i sz pz:ℕ) (h:ℕ->ℕ->List E->Bool) (ws:List E)
  (n:Bool) (a b:E) (x s:ℕ) (u v:List E) (l:m0) (tt j o p:ℕ):Bool :=
 let zs1:=xor o p;
 let zs0:=land o zs1;
 let baseZ:=lor (lor x s) zs0;
  let mkC (k:E->List E->Bool):Bool :=
   Bool.rec false
    (let za0:=xor zs1 zs0;
     Bool.rec
      (i0 f tt o p zs0 zs1 za0 a b fun nw =>
       e2 v (B1 l) fun m=>e2 u m fun r=>k nw r)
      (i1 f tt o p zs0 zs1 za0 a b fun nw =>
       e2 v (B1 l) fun m=>e2 u m fun r=>k nw r)
      n)
    (Bool.rec (k7 tt ws) (k8 t tt ws) n)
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
noncomputable def H8 (l m e f h sz ls pz:ℕ) (k:ℕ->ℕ->List E->Bool) (ws:List E) (n:m0) (j:List E) (i:ℕ):Bool:=m0.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false) (fun a _ rest ih j i=>Bool.rec (ih (a::j) (lor i a.s0)) true (m0.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false) (fun b suf0 post ih2 mid pm0=>Bool.rec (Bool.rec (ih2 (b::mid) (lor pm0 b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;A8 l m e f h sz pz k ws true a b pm0 suf0 j mid post tt pz0 zlo zhi) (beq (land pz0 e) e)) (g6 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;A8 l m e f h sz pz k ws false a b pm0 suf0 j mid post tt pz0 zlo zhi) (beq (land pz0 e) e)) (g6 ls a.tt b.tt tt))) rest [] i)) n j i
noncomputable def x5 (ls:ℕ)
  (e f:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c9->ℕ->Bool)
  (l2:c9):Bool :=
 let inFree (a:E) (pre:List E) (rem:c9) (pre1 pre0:ℕ):Bool :=
  c9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f a b pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (e a b pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt)))
   rem [] pre1 pre0
 let inLt (a:E) (pre:List E) (rem:c9) (pre1 pre0:ℕ):Bool :=
  c9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (f a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
      (Bool.rec (f a b pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt)) true (e a b pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt)))
      (beq b.tt ls)))
   rem [] pre1 pre0
 let inGt (a:E) (pre:List E) (rem:c9) (pre1 pre0:ℕ):Bool :=
  c9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f a b pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (e a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
       false (ble b.tt ls))
      (e a b pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt))
      (beq b.tt ls)))
   rem [] pre1 pre0
 let inLtNE (a:E) (pre:List E) (rem:c9) (pre1 pre0:ℕ):Bool :=
  c9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (f a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)))
   rem [] pre1 pre0
 let inGtNE (a:E) (pre:List E) (rem:c9) (pre1 pre0:ℕ):Bool :=
  c9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f a b pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (e a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
      false (ble b.tt ls)))
   rem [] pre1 pre0
 Bool.rec
  (c9.rec (motive:=fun _=>Bool) false
   (fun a _ _ rest _ =>
    Bool.rec
     (c9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ rest ih pre pre1 pre0 =>
       Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
         (Bool.rec
          (inGt a pre rest pre1 pre0) (inLt a pre rest pre1 pre0) (ble a.tt ls))
         (inFree a pre rest pre1 pre0)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (c9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ rest2 ih pre pre1 pre0 =>
        Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec
          (inGtNE a2 pre rest2 pre1 pre0) (inLtNE a2 pre rest2 pre1 pre0) (ble a2.tt ls)))
       rest [a] a.s1 a.s0) true (inFree a [] rest 0 0))
     (beq a.tt ls))
   l2)
  (c9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ rest ih pre pre1 pre0 =>
    Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (inFree a pre rest pre1 pre0))
   l2 [] 0 0)
  (beq ls 0)
noncomputable def E1 (ls:ℕ)
  (e f:E->Bool->E->Bool->ℕ->ℕ->List E->List E->c4->ℕ->Bool)
  (l1:c4):Bool :=
 let inFree (a:E) (ka:Bool) (pre:List E) (rem:c4) (pre1:ℕ):Bool :=
  c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (f a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (e a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
   rem [] pre1
 let inLt (a:E) (ka:Bool) (pre:List E) (rem:c4) (pre1:ℕ):Bool :=
  c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (f a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      (Bool.rec (f a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt)) true (e a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
      (beq b.tt ls)))
   rem [] pre1
 let inGt (a:E) (ka:Bool) (pre:List E) (rem:c4) (pre1:ℕ):Bool :=
  c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (f a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (e a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
       false (ble b.tt ls))
      (e a ka b kb pm1 suf1 pre mid post (land a.tt b.tt))
      (beq b.tt ls)))
   rem [] pre1
 let inLtNE (a:E) (ka:Bool) (pre:List E) (rem:c4) (pre1:ℕ):Bool :=
  c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (f a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls)))
   rem [] pre1
 let inGtNE (a:E) (ka:Bool) (pre:List E) (rem:c4) (pre1:ℕ):Bool :=
  c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (f a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (e a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      false (ble b.tt ls)))
   rem [] pre1
 Bool.rec
  (c4.rec (motive:=fun _=>Bool) false
   (fun a ka _ rest _ =>
    Bool.rec
     (c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
      (fun a ka _ rest ih pre pre1 =>
       Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (Bool.rec
         (Bool.rec
          (inGt a ka pre rest pre1) (inLt a ka pre rest pre1) (ble a.tt ls))
         (inFree a ka pre rest pre1)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
       (fun a2 ka2 _ rest2 ih pre pre1 =>
        Bool.rec (ih (a2::pre) (lor pre1 a2.s1)) true (Bool.rec
          (inGtNE a2 ka2 pre rest2 pre1) (inLtNE a2 ka2 pre rest2 pre1) (ble a2.tt ls)))
       rest [a] a.s1) true (inFree a ka [] rest 0))
     (beq a.tt ls))
   l1)
  (c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun a ka _ rest ih pre pre1 =>
    Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (inFree a ka pre rest pre1))
   l1 [] 0)
  (beq ls 0)
noncomputable def D9 (e:ℕ) (i:ℕ->ℕ->List E->Bool) (ws:List E) (a b:E) (j k:List E) (h:c4) (tt f:ℕ):Bool:=Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;let za0:=xor zs1 zs0;i0 e tt zlo zhi zs0 zs1 za0 a b fun nw=>e2 k (m5 h) fun m=>e2 j m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>i nw.tt f (nw::r)) (add f 1)) (k7 tt ws)
noncomputable def E3 (j e:ℕ) (i:ℕ->ℕ->List E->Bool) (ws:List E) (a b:E) (k l:List E) (h:c4) (tt f:ℕ):Bool:=Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;let za0:=xor zs1 zs0;i1 e tt zlo zhi zs0 zs1 za0 a b fun nw=>e2 l (m5 h) fun m=>e2 k m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>i nw.tt f (nw::r)) (add f 1)) (k8 j tt ws)
noncomputable def y9 (q h f:ℕ) (l:ℕ->ℕ->List E->Bool) (ws:List E) (a b e:E) (i:ℕ) (o p:List E) (j:c4) (tt t n s k:ℕ):Bool:=let pzk:=sub t e.c;Bool.rec false (let zs0:=land n k;let za0:=xor k zs0;Bool.rec false (Bool.rec false (Bool.rec false (i0 f tt n s zs0 k za0 a b fun nw=>e2 p (m5 j) fun m=>e2 o m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzk _=>l nw.tt pzk (nw::e::r)) (add pzk 1)) (k7 tt ws)) (G5 q zs0 k za0 e o p j)) (y0 q i zs0 za0 e.s0 e.a0)) (beq (land pzk h) h)
noncomputable def z4 (n s h f:ℕ) (l:ℕ->ℕ->List E->Bool) (ws:List E) (a b e:E) (i:ℕ) (p q:List E) (j:c4) (tt u o t k:ℕ):Bool:=let pzk:=sub u e.c;Bool.rec false (let zs0:=land o k;let za0:=xor k zs0;Bool.rec false (Bool.rec false (Bool.rec false (i1 f tt o t zs0 k za0 a b fun nw=>e2 q (m5 j) fun m=>e2 p m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzk _=>l nw.tt pzk (nw::e::r)) (add pzk 1)) (k8 n tt ws)) (G5 s zs0 k za0 e p q j)) (y0 s i zs0 za0 e.s0 e.a0)) (beq (land pzk h) h)
noncomputable def O4 (l f e:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E) (a b:E) (p q:List E) (i:c4) (tt o k n h:ℕ):Bool:=let pzab:=sub (sub o a.c) b.c;Bool.rec false (let zs0:=land k h;Bool.rec false (Bool.rec false (let za0:=xor h zs0;i0 e tt k n zs0 h za0 a b fun nw=>e2 q (m5 i) fun m=>e2 p m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzab _=>j nw.tt pzab (nw::a::b::r)) (add pzab 1)) (k7 tt ws)) (beq (lor l zs0) l)) (beq (land pzab f) f)
noncomputable def O6 (k n f e:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E) (a b:E) (q s:List E) (i:c4) (tt p l o h:ℕ):Bool:=let pzab:=sub (sub p a.c) b.c;Bool.rec false (let zs0:=land l h;Bool.rec false (Bool.rec false (let za0:=xor h zs0;i1 e tt l o zs0 h za0 a b fun nw=>e2 s (m5 i) fun m=>e2 q m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzab _=>j nw.tt pzab (nw::a::b::r)) (add pzab 1)) (k8 k tt ws)) (beq (lor n zs0) n)) (beq (land pzab f) f)
noncomputable def D1 (n f e pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E) (a b:E) (l h:ℕ) (k m:List E) (i:c4) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (D9 e j ws a b k m i tt pz0) (beq (lor (lor l h) (xor (land a.lo b.lo) (land a.hi b.hi))) n)) (beq (land pz0 f) f)
noncomputable def D2 (k o f e pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E) (a b:E) (m h:ℕ) (l n:List E) (i:c4) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (E3 k e j ws a b l n i tt pz0) (beq (lor (lor m h) (xor (lor a.lo b.lo) (lor a.hi b.hi))) o)) (beq (land pz0 f) f)
noncomputable def u8 (k f e pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E) (a b h:E) (o l:ℕ) (m n:List E) (i:c4) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let other1:=lor o l;let baseZ:=lor other1 zs1;Bool.rec (Bool.rec false (y9 k f e j ws a b h other1 m n i tt pz0 zlo zhi zs1) (beq (lor baseZ h.s1) k)) true (Bool.rec false (D9 e j ws a b m n i tt pz0) (beq baseZ k))) (beq (land pz0 f) f)
noncomputable def u9 (k l f e pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E) (a b h:E) (p m:ℕ) (n o:List E) (i:c4) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let other1:=lor p m;let baseZ:=lor other1 zs1;Bool.rec (Bool.rec false (z4 k l f e j ws a b h other1 n o i tt pz0 zlo zhi zs1) (beq (lor baseZ h.s1) l)) true (Bool.rec false (E3 k e j ws a b n o i tt pz0) (beq baseZ l))) (beq (land pz0 f) f)
noncomputable def o8 (k f e pz:ℕ) (j:Bool) (i:ℕ->ℕ->List E->Bool) (ws:List E) (a:E) (ka:Bool) (b:E) (kb:Bool) (o n:ℕ) (l m:List E) (h:c4) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let other1:=lor o n;let baseZ:=lor other1 zs1;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (O4 k f e i ws a b l m h tt pz0 zlo zhi zs1) j) true (Bool.rec false (Bool.rec false (y9 k f e i ws a b b other1 l m h tt pz0 zlo zhi zs1) (beq (lor baseZ b.s1) k)) kb)) true (Bool.rec false (Bool.rec false (y9 k f e i ws a b a other1 l m h tt pz0 zlo zhi zs1) (beq (lor baseZ a.s1) k)) ka)) true (Bool.rec false (D9 e i ws a b l m h tt pz0) (beq baseZ k))) (beq (land pz0 f) f)
noncomputable def o9 (j l f e pz:ℕ) (k:Bool) (i:ℕ->ℕ->List E->Bool) (ws:List E) (a:E) (ka:Bool) (b:E) (kb:Bool) (p o:ℕ) (m n:List E) (h:c4) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let other1:=lor p o;let baseZ:=lor other1 zs1;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (O6 j l f e i ws a b m n h tt pz0 zlo zhi zs1) k) true (Bool.rec false (Bool.rec false (z4 j l f e i ws a b b other1 m n h tt pz0 zlo zhi zs1) (beq (lor baseZ b.s1) l)) kb)) true (Bool.rec false (Bool.rec false (z4 j l f e i ws a b a other1 m n h tt pz0 zlo zhi zs1) (beq (lor baseZ a.s1) l)) ka)) true (Bool.rec false (E3 j e i ws a b m n h tt pz0) (beq baseZ l))) (beq (land pz0 f) f)
noncomputable def P0 (i j f e ls pz:ℕ) (h:ℕ->ℕ->List E->Bool) (ws:List E) (l1:c4):Bool :=
 let doA (a:E) (ka:Bool) (b:E) (kb:Bool) (pm1 suf1:ℕ) (pre mid:List E) (post:c4) (tt:ℕ):Bool :=
  Bool.rec
   (Bool.rec
    (D1 j f e pz h ws a b pm1 suf1 pre mid post tt)
    (u8 j f e pz h ws a b b pm1 suf1 pre mid post tt)
    kb)
   (Bool.rec
    (u8 j f e pz h ws a b a pm1 suf1 pre mid post tt)
    (o8 j f e pz false h ws a true b true pm1 suf1 pre mid post tt)
    kb)
   ka
 let doO (a:E) (ka:Bool) (b:E) (kb:Bool) (pm1 suf1:ℕ) (pre mid:List E) (post:c4) (tt:ℕ):Bool :=
  Bool.rec
   (Bool.rec
    (D2 i j f e pz h ws a b pm1 suf1 pre mid post tt)
    (u9 i j f e pz h ws a b b pm1 suf1 pre mid post tt)
    kb)
   (Bool.rec
    (u9 i j f e pz h ws a b a pm1 suf1 pre mid post tt)
    (o9 i j f e pz false h ws a true b true pm1 suf1 pre mid post tt)
    kb)
   ka
 let inFree (a:E) (ka:Bool) (pre:List E) (rem:c4) (pre1:ℕ):Bool :=
  c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec
     (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true
      (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt)))
     true
     (doA a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
   rem [] pre1
 let inLt (a:E) (ka:Bool) (pre:List E) (rem:c4) (pre1:ℕ):Bool :=
  c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (doO a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      (Bool.rec (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt)) true (doA a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
      (beq b.tt ls)))
   rem [] pre1
 let inGt (a:E) (ka:Bool) (pre:List E) (rem:c4) (pre1:ℕ):Bool :=
  c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (doA a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
       false (ble b.tt ls))
      (doA a ka b kb pm1 suf1 pre mid post (land a.tt b.tt))
      (beq b.tt ls)))
   rem [] pre1
 let inLtNE (a:E) (ka:Bool) (pre:List E) (rem:c4) (pre1:ℕ):Bool :=
  c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (doO a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls)))
   rem [] pre1
 let inGtNE (a:E) (ka:Bool) (pre:List E) (rem:c4) (pre1:ℕ):Bool :=
  c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (doA a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      false (ble b.tt ls)))
   rem [] pre1
 Bool.rec
  (c4.rec (motive:=fun _=>Bool) false
   (fun a ka _ rest _ =>
    Bool.rec
     (c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
      (fun a ka _ rest ih pre pre1 =>
       Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (Bool.rec
         (Bool.rec
          (inGt a ka pre rest pre1) (inLt a ka pre rest pre1) (ble a.tt ls))
         (inFree a ka pre rest pre1)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
       (fun a2 ka2 _ rest2 ih pre pre1 =>
        Bool.rec (ih (a2::pre) (lor pre1 a2.s1)) true (Bool.rec
          (inGtNE a2 ka2 pre rest2 pre1) (inLtNE a2 ka2 pre rest2 pre1) (ble a2.tt ls)))
       rest [a] a.s1) true (inFree a ka [] rest 0))
     (beq a.tt ls))
   l1)
  (c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun a ka _ rest ih pre pre1 =>
    Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (inFree a ka pre rest pre1))
   l1 [] 0)
  (beq ls 0)
noncomputable def B6 (j k f e i ls pz:ℕ) (h:ℕ->ℕ->List E->Bool) (ws:List E) (l:c4):Bool:=Bool.rec (P0 j k f e ls pz h ws l) (E1 ls (o8 k f e pz true h ws) (o9 j k f e pz true h ws) l) (beq i k)
noncomputable def E9 (i j f e ls pz:ℕ) (h:ℕ->ℕ->List E->Bool) (ws:List E) (l2:c9):Bool :=
 let bOneG (isOr:Bool) (a b:E) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List E) (post:c9) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let zs0:=land zlo zs1;
  let base0:=lor (lor pm0 suf0) zs0;
   Bool.rec (Bool.rec (Bool.rec false
     (let pzb:=sub pz0 b.c;
      Bool.rec false
       (Bool.rec false
        (let za0:=xor zs1 zs0;
         Bool.rec
          (i0 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e2 mid (i5 post) fun m=>e2 pre m fun r=>h tt pzb (nw::b::r))
          (i1 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e2 mid (i5 post) fun m=>e2 pre m fun r=>h tt pzb (nw::b::r))
          isOr)
        (Bool.rec (k7 tt ws) (k8 i tt ws) isOr))
       (beq (land pzb f) f))
     (beq (lor base0 b.s0) j)) true (Bool.rec false
     (let pza:=sub pz0 a.c;
      Bool.rec false
       (Bool.rec false
        (let za0:=xor zs1 zs0;
         Bool.rec
          (i0 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e2 mid (i5 post) fun m=>e2 pre m fun r=>h tt pza (nw::a::r))
          (i1 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e2 mid (i5 post) fun m=>e2 pre m fun r=>h tt pza (nw::a::r))
          isOr)
        (Bool.rec (k7 tt ws) (k8 i tt ws) isOr))
       (beq (land pza f) f))
     (beq (lor base0 a.s0) j))) true (let other1:=lor pm1 suf1;
     Bool.rec false
      (let za0:=xor zs1 zs0;
       Bool.rec false
        (Bool.rec false
         (Bool.rec false
          (Bool.rec
           (i0 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            e2 mid (i5 post) fun m=>e2 pre m fun r=>h tt pz0 (nw::r))
           (i1 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            e2 mid (i5 post) fun m=>e2 pre m fun r=>h tt pz0 (nw::r))
           isOr)
          (Bool.rec (k7 tt ws) (k8 i tt ws) isOr))
         (H3 j zs0 zs1 za0 pre mid post))
        (Bool.rec (beq (lor other1 za0) j) true (beq (lor other1 zs0) j)))
      (beq (lor other1 zs1) j))
 let doAnd (a b:E) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List E) (post:c9) (tt:ℕ):Bool :=
  let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 pm0 suf0 pre mid post tt pz0 zlo zhi)
    (beq (land pz0 f) f)
 let doOr (a b:E) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List E) (post:c9) (tt:ℕ):Bool :=
  let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 pm0 suf0 pre mid post tt pz0 zlo zhi)
    (beq (land pz0 f) f)
 x5 ls doAnd doOr l2
noncomputable def F0 (l j e f ls pz:ℕ) (i:Bool) (h:ℕ->ℕ->List E->Bool) (ws:List E) (l2:c9):Bool :=
 let bOneG (isOr:Bool) (a b:E) (pm1 suf1:ℕ) (pre mid:List E) (post:c9) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let baseZ:=lor (lor pm1 suf1) zs1;
   let mkC (k:E->List E->Bool):Bool :=
    Bool.rec false
     (let zs0:=land zlo zs1;
      let za0:=xor zs1 zs0;
       Bool.rec
        (i0 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
         e2 mid (i5 post) fun m=>e2 pre m fun r=>k nw r)
        (i1 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
         e2 mid (i5 post) fun m=>e2 pre m fun r=>k nw r)
        isOr)
     (Bool.rec (k7 tt ws) (k8 l tt ws) isOr)
   Bool.rec (Bool.rec (Bool.rec (let pzab:=sub (sub pz0 a.c) b.c;
     Bool.rec false
      (mkC fun nw r =>
       Bool.rec
        (h tt pzab (nw::a::b::r))
        (Bool.rec false (h tt pzab (nw::a::b::r)) (p4 j (nw::a::b::r)))
        i)
      (beq (land pzab e) e)) true (Bool.rec false
     (let pzb:=sub pz0 b.c;
      Bool.rec false (mkC fun nw r=>h tt pzb (nw::b::r)) (beq (land pzb e) e))
     (beq (lor baseZ b.s1) j))) true (Bool.rec false
     (let pza:=sub pz0 a.c;
      Bool.rec false (mkC fun nw r=>h tt pza (nw::a::r)) (beq (land pza e) e))
     (beq (lor baseZ a.s1) j))) true (Bool.rec false (mkC fun nw r=>h tt pz0 (nw::r)) (beq baseZ j))
 let doAnd (a b:E) (pm1 suf1 _ _:ℕ) (pre mid:List E) (post:c9) (tt:ℕ):Bool :=
  let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 let doOr (a b:E) (pm1 suf1 _ _:ℕ) (pre mid:List E) (post:c9) (tt:ℕ):Bool :=
  let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 x5 ls doAnd doOr l2
noncomputable def I1 (i target j h e nk:ℕ) (f:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool:=let sz:=f9 ws;let maxNext:=succ nk;Bool.rec (Bool.rec false (J1 ws fun wsCut0 l0=>Bool.rec false (Bool.rec (H8 i j h e maxNext sz ls pz f ws l0 [] 0) (D7 i j h e ls pz f ws l0 [] 0) (beq sz (succ maxNext))) (beq wsCut0 j)) (ble sz (succ maxNext))) true (r8 target ws)
noncomputable def I7 (h target k f e nk:ℕ) (i j:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool:=let sz:=f9 ws;let maxNext:=succ nk;Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (Q8 ws fun wsCut0 l2=>Bool.rec (z5 h k f wsCut0 ls pz true i ws ws []) true (F0 h k f e ls pz (beq (succ (succ sz)) maxNext) j ws l2)) (Af pz f ws fun wsCut0 l1k=>Bool.rec (z5 h k f wsCut0 ls pz true i ws ws []) true (B6 h k f e wsCut0 ls pz j ws l1k)) (beq (succ sz) maxNext)) (Q8 ws fun wsCut0 l2=>Bool.rec (z5 h k f wsCut0 ls pz false i ws ws []) true (E9 h k f e ls pz j ws l2)) (beq sz maxNext)) (J1 ws fun wsCut0 l0=>Bool.rec false (D7 h k f e ls pz i ws l0 [] 0) (beq wsCut0 k)) (beq sz (succ maxNext))) (ble sz (succ maxNext))) true (r8 target ws)
noncomputable def t6 (h target e i f:ℕ):ℕ->(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool):=let laneOnes:=shiftRight f 5;Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool)) (fun _ _ ws=>r8 target ws,fun _ _ ws=>r8 target ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool)) (fun _ _ ws=>t0 false target e ws,fun _ _ ws=>t0 true target e ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool)) (fun _ _ ws=>v7 false h target e ws,fun _ _ ws=>v7 true h target e ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool)) (fun ih0 ih1=>(I1 h target i f laneOnes (succ (succ k2)) ih0,I7 h target i f laneOnes (succ (succ k2)) ih0 ih1)) ih) k1) k)
noncomputable def i6 (h target e i f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List E):Bool:=if nb then (t6 h target e i f k).2 ls pz ws else (t6 h target e i f k).1 ls pz ws
theorem H1 (h target f i e k:ℕ) :
  t6 h target f i e (k+3) =
   (I1 h target i e (shiftRight e 5) (k+2)
    (t6 h target f i e (k+2)).1,
    I7 h target i e (shiftRight e 5) (k+2)
    (t6 h target f i e (k+2)).1
    (t6 h target f i e (k+2)).2):=by
 rfl
def x7 (h:ℕ) (e f:Bool) (ls pz:ℕ) (c:List E):List h7:=if e then (if beq (a8 false c) h then [⟨ls,pz,c⟩] else []) else if f then (if p4 h c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def i8 (l i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb j:ℕ) (r k:List E) (h:Bool):List h7 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !g6 ls a.tt b.tt tt then [] else
 let pz0:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land pz0 f) f then [] else
 if !(if h then k8 l tt ws else k7 tt ws) then [] else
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
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
 let other:=lor j (a8 d k)
 let baseZ:=lor other (if d then zs1 else zs0)
 (if ble (sub sz 1) e&&beq baseZ i &&
   (!(d&&beq sz e)||(beq (lor other zs0) i||beq (lor other za0) i))
  then x7 i false (d&&beq sz e) tt pz0 (nw::r) else []) ++
 (let pza:=sub pz0 a.c
  if ble sz e&&beq (land pza f) f &&
   ((d&&beq sz e)||beq (lor baseZ sa) i) &&
   (!(d&&beq (succ sz) e)||y0 i other zs0 za0 a.s0 a.a0)
  then x7 i (d&&beq sz e) (d&&beq (succ sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=sub pz0 b.c
  if ble sz e&&beq (land pzb f) f &&
   ((d&&beq sz e)||beq (lor baseZ sb) i) &&
   (!(d&&beq (succ sz) e)||y0 i other zs0 za0 b.s0 b.a0)
  then x7 i (d&&beq sz e) (d&&beq (succ sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=sub (sub pz0 a.c) b.c
  if ble (succ sz) e&&beq (land pzab f) f
  then x7 i (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt pzab (nw::a::b::r) else [])
def i9 (h i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (j:List E) :
  List E->List E->ℕ->List h7
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=d0 d b
  let r:=g1 j mid post
  i8 h i f d e sz ls pz ws a b sa sb pmCut r post false ++
  i8 h i f d e sz ls pz ws a b sa sb pmCut r post true ++
  i9 h i f d e sz ls pz ws a sa j post (b::mid) (lor pmCut sb)
def h8 (h i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List h7
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=d0 d a
  i9 h i f d e sz ls pz ws a sa pre rest [] preCut ++
  h8 h i f d e sz ls pz ws rest (a::pre) (lor preCut sa)
def A7 (i j e:ℕ) (f sz ls pz:ℕ) (ws:List E) (a:E) (h:ℕ) (r k:List E):List h7 :=
 let tt:=xor i a.tt
 if !x8 ls a.tt tt then [] else
 let pz0:=sub pz a.c
 if !beq (land pz0 e) e then [] else
 if !q7 i tt ws then [] else
 let zlo:=xor j a.lo
 let zhi:=xor j a.hi
 let nw:E:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor h (a8 false k)) a.a0
 (if ble sz f&&beq baseZ0 j then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=sub pz0 a.c
  if ble (succ sz) f&&beq (land pza e) e&&beq (lor baseZ0 a.s0) j
  then [⟨tt,pza,nw::a::r⟩] else [])
def t1 (h i f:ℕ) (e sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List h7
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  A7 h i f e sz ls pz ws a preCut0 (pre.reverse++post) post ++
  t1 h i f e sz ls pz ws post (a::pre) (lor preCut0 a.s0)
def k3 (f h e nk:ℕ) (p:Bool×h7):List (Bool×h7) :=
 let sz:=f9 p.2.ws
 let maxNext:=succ nk
 if !p.1||beq sz (succ maxNext) then
  if beq (a8 false p.2.ws) h then
   (h8 f h e false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (h8 f h e true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (t1 f h e maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma j7 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma j8 (i:ℕ) (e h:Bool) (ls pz:ℕ) (c:List E) (f:h7->Bool) :
  (x7 i e h ls pz c).any f =
   if e then (beq (a8 false c) i&&f ⟨ls,pz,c⟩)
   else if h then (p4 i c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold x7;cases e <;> cases h <;> cases beq (a8 false c) i <;> cases p4 i c <;> simp
lemma G6 (nw a b:E) (f h e:List E) :
  a8 false (nw::a::b::g1 f h e) =
   lor (X (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g1,l3,m4,w7,N9,d0,c8,g8];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (a8 false f).testBit r <;> cases (a8 false h).testBit r <;> cases (a8 false e).testBit r <;> rfl
lemma w4 (nw a:E) (f h e:List E) :
  a8 false (nw::a::g1 f h e) =
   lor (lor (lor (lor (X f) (X h)) (X e)) nw.s0) a.s0:=by
 simp only [g1,l3,m4,w7,N9,d0,c8,g8];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (a8 false f).testBit r <;> cases (a8 false h).testBit r <;> cases (a8 false e).testBit r <;> rfl
theorem Jh (p o f e ls pz:ℕ) (m:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (n:ℕ) (q r i:List E) :
  (Bool.rec false
   (D3 o f (shiftRight f 5) pz m ws a b n (X i) q r (p5 i) (land a.tt b.tt))
   (g6 ls a.tt b.tt (land a.tt b.tt))) =
  (i8 p o f false e (succ e) ls pz ws a b a.s0 b.s0 n (g1 q r i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold D3 i0 i8 g1;simp only [a7,c8,j3,N1,l3,j8,Bool.false_and,false_eq_true,↓reduceIte];have l:ble (sub (succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1<=e;omega)
 have k:ble (succ e) e=false:=by
  cases h:ble (succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:ble (succ (succ e)) e=false:=by
  cases h:ble (succ (succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases g6 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,false_eq_true]
   cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
   . simp
   . simp only [↓reduceIte,Bool.not_true,false_eq_true]
     cases k7 (land a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,Bool.not_true,false_eq_true,l,k,j,
        Bool.true_and,Bool.false_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true,
        any_append,any_nil,Bool.or_false,j7,j8]
       cases beq (lor (lor n (a8 false i)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) o <;> simp
theorem Jo (m p f e ls pz:ℕ) (n:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (o:ℕ) (q r i:List E) :
  (Bool.rec false
   (D6 m p f (shiftRight f 5) pz n ws a b o (X i) q r (p5 i) (lor a.tt b.tt))
   (g6 ls a.tt b.tt (lor a.tt b.tt))) =
  (i8 m p f false e (succ e) ls pz ws a b a.s0 b.s0 o (g1 q r i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold D6 i1 i8 g1;simp only [a7,c8,j3,N1,l3,j8,Bool.false_and,false_eq_true,↓reduceIte];have l:ble (sub (succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1<=e;omega)
 have k:ble (succ e) e=false:=by
  cases h:ble (succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:ble (succ (succ e)) e=false:=by
  cases h:ble (succ (succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases g6 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,false_eq_true]
   cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
   . simp
   . simp only [↓reduceIte,Bool.not_true,false_eq_true]
     cases k8 m (lor a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,Bool.not_true,false_eq_true,l,k,j,
        Bool.true_and,Bool.false_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true,
        any_append,any_nil,Bool.or_false,j7,j8]
       cases beq (lor (lor o (a8 false i)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) p <;> simp
theorem H2 (i n e f ls pz:ℕ) (h:ℕ->ℕ->List E->Bool) (ws:List E) :
  ∀ o j m,
   D7 i n e (shiftRight e 5) ls pz h ws (p5 o) j m =
    (h8 i n e false f (succ f) ls pz ws o j m).any (fun s=>h s.ls s.pz s.ws):=by
 have p:∀ a j o l k,
   m0.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
    (fun b suf0 post ih2 l k =>
     Bool.rec (Bool.rec (ih2 (b::l) (lor k b.s0)) true (e4 (lor a.tt b.tt) fun tt=>Bool.rec false (D6 i n e (shiftRight e 5) pz h ws a b k suf0 j l post tt) (g6 ls a.tt b.tt tt))) true (e4 (land a.tt b.tt) fun tt=>Bool.rec false (D3 n e (shiftRight e 5) pz h ws a b k suf0 j l post tt) (g6 ls a.tt b.tt tt)))
    (p5 o) l k =
   (i9 i n e false f (succ f) ls pz ws a a.s0 j o l k).any (fun s=>h s.ls s.pz s.ws):=by
  intro a j o;induction o with
  | nil=>intro _ _;rfl
  | cons b post ih =>
   intro l k
   change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e4 (lor a.tt b.tt) fun tt=>Bool.rec false (D6 i n e (shiftRight e 5) pz h ws a b k (X post) j l (p5 post) tt) (g6 ls a.tt b.tt tt))) true (e4 (land a.tt b.tt) fun tt=>Bool.rec false (D3 n e (shiftRight e 5) pz h ws a b k (X post) j l (p5 post) tt) (g6 ls a.tt b.tt tt))=_
   rw [c6,c6,ih];simp only [i9,d0,any_append];rw [Bool.or_assoc]
   congr 1
   . rw [a7];simpa only [g1,List.append_assoc] using Jh i n e f ls pz h ws a b k j l post
   . congr 1
     rw [a7];simpa only [g1,List.append_assoc] using Jo i n e f ls pz h ws a b k j l post
 intro o;induction o with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro j m
  conv_lhs=>unfold D7
  change Bool.rec (motive:=fun _=>Bool) (D7 i n e (shiftRight e 5) ls pz h ws (p5 rest) (a::j) (lor m a.s0)) true _=_;rw [c6,ih];simp only [h8,d0,any_append]
  congr 1
  exact p a j rest [] m
theorem Y1 (j q e f sz ls pz:ℕ) (k:ℕ->ℕ->List E->Bool) (ws:List E)
  (x:sz<=f) :
  ∀ v l o,
   H8 j q e (shiftRight e 5) f sz ls pz k ws (p5 v) l o =
    (h8 j q e false f sz ls pz ws v l o).any (fun s=>k s.ls s.pz s.ws):=by
 have u:ble (sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1<=f;omega)
 have t:ble sz f=true:=Nat.ble_eq.mpr x;have r:∀ (i:Bool) (a b:E) (m:ℕ) (l n h:List E),
   (Bool.rec false
    (e4 (sub pz (if i then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
     Bool.rec false
      (e4 (if i then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
       e4 (if i then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
        A8 j q e (shiftRight e 5) f sz pz k ws i a b m (X h) l n (p5 h)
         (if i then lor a.tt b.tt else land a.tt b.tt) pz0 zlo zhi)
      (beq (land pz0 e) e))
    (g6 ls a.tt b.tt (if i then lor a.tt b.tt else land a.tt b.tt))) =
   (i8 j q e false f sz ls pz ws a b a.s0 b.s0 m (g1 l n h) h i).any (fun s=>k s.ls s.pz s.ws):=by
  intro i a b m l n h;unfold A8 i0 i1 i8 g1;simp only [a7,c8,n4,j3,c6,N1,l3,u,t,
   Bool.false_and,Bool.true_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true]
  cases i <;> simp only [↓reduceIte,false_eq_true]
  . cases g6 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,Bool.not_true,false_eq_true]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,Bool.not_true,false_eq_true]
        cases k7 (land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,Bool.not_true,false_eq_true,any_append,j7,j8,Bool.or_assoc]
          have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc]
          congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
  . cases g6 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only [↓reduceIte,Bool.not_true,false_eq_true]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
      . simp
      . simp only [↓reduceIte,Bool.not_true,false_eq_true]
        cases k8 j (lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,Bool.not_true,false_eq_true,any_append,j7,j8,Bool.or_assoc]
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
  conv_lhs=>unfold H8
  change Bool.rec (motive:=fun _=>Bool) (H8 j q e (shiftRight e 5) f sz ls pz k ws (p5 rest) (a::l) (lor o a.s0)) true _=_;rw [c6,ih];simp only [h8,d0,any_append]
  congr 1
  clear ih;have y:∀ p n m,
    m0.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 h ih2 n m =>
      Bool.rec (Bool.rec (ih2 (b::n) (lor m b.s0)) true (e4 (lor a.tt b.tt) fun tt =>
        Bool.rec false
         (e4 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun pz0 =>
          Bool.rec false
           (e4 (lor a.lo b.lo) fun zlo=>e4 (lor a.hi b.hi) fun zhi =>
            A8 j q e (shiftRight e 5) f sz pz k ws true a b m suf0 l n h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (g6 ls a.tt b.tt tt))) true (e4 (land a.tt b.tt) fun tt =>
        Bool.rec false
         (e4 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
          Bool.rec false
           (e4 (land a.lo b.lo) fun zlo=>e4 (land a.hi b.hi) fun zhi =>
            A8 j q e (shiftRight e 5) f sz pz k ws false a b m suf0 l n h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (g6 ls a.tt b.tt tt)))
     (p5 p) n m =
    (i9 j q e false f sz ls pz ws a a.s0 l p n m).any (fun s=>k s.ls s.pz s.ws):=by
   intro p;induction p with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro n m;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e4 (lor a.tt b.tt) _)) true (e4 (land a.tt b.tt) _)=_;rw [c6,c6,ih2];simp only [i9,d0,any_append,List.append_assoc]
    congr 1
    . rw [a7]
      have hF:=r false a b m l n h;simp only [false_eq_true,↓reduceIte,g1,List.append_assoc] at hF;exact hF
    . congr 1
      rw [a7];have hT:=r true a b m l n h;simp only [false_eq_true,↓reduceIte,g1,List.append_assoc] at hT;exact hT
  exact y rest [] o
theorem O2 (k o i j f sz ls pz:ℕ) (e:Bool)
  (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (u:sz<=f) (v:e=ble (succ sz) f) :
  ∀ q l,
   z5 k o i j ls pz e m ws q l=true ->
    (t1 k o i f sz ls pz ws q l (X l)).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=Nat.ble_eq.mpr u;intro q;induction q with
 | nil=>intro _ h;cases h
 | cons a post ih =>
  intro l h;change Bool.rec (motive:=fun _=>Bool) (z5 k o i j ls pz e m ws post (a::l)) true _=true at h;rw [c6,or_eq_true] at h;simp only [t1,any_append,or_eq_true]
  rcases h with h1 | h2
  . left
    unfold A7;simp only [Q3,a7,c8,j3,c6,l3] at h1
    by_cases hw:beq (lor j a.s1) o=true
    . simp only [hw,↓reduceIte,a7,c8] at h1
      by_cases hp:x8 ls a.tt (xor k a.tt)=true
      . simp only [hp,↓reduceIte,a7,c8] at h1
        by_cases hg:beq (land (sub pz a.c) i) i=true
        . simp only [hg,↓reduceIte,a7,c8] at h1
          by_cases hf:q7 k (xor k a.tt) ws=true
          . simp only [hf,↓reduceIte,a7,c8,n4,j3,c6,l3,or_eq_true] at h1
            simp only [hp,hg,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,
             j7,List.any_cons,any_nil,Bool.or_false,p,Bool.true_and,
             ← v,l3,or_eq_true]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (a8 false l) (a8 false post)) a.a0) o=true
              . simp only [hb,↓reduceIte] at hd;exact and_eq_true_iff.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:e=true
              . simp only [ha,↓reduceIte,a7,c8] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) i) i=true
                . simp only [n,↓reduceIte,a7,c8] at hk
                  by_cases r:beq (lor (lor (lor (a8 false l) (a8 false post)) a.a0) a.s0) o=true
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
    have t:X (a::l)=lor (X l) a.s0:=by
     change a.s0|||X l=X l|||a.s0;exact Nat.or_comm _ _
    rw [<- t];exact ih (a::l) h2
noncomputable abbrev C4 (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c9->ℕ->Bool) (a:E) (pre:List E) (l:c9) (mid:List E) (pm1 pm0:ℕ):Bool :=
 c9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (e4 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (e4 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
noncomputable abbrev F9 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c9->ℕ->Bool) (a:E) (pre:List E) (l:c9) (mid:List E) (pm1 pm0:ℕ):Bool :=
 c9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
    (e4 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (Bool.rec (e4 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (e4 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
noncomputable abbrev F8 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c9->ℕ->Bool) (a:E) (pre:List E) (l:c9) (mid:List E) (pm1 pm0:ℕ):Bool :=
 c9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (e4 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec
    (Bool.rec (e4 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (e4 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
noncomputable abbrev F2 (ls:ℕ) (doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c9->ℕ->Bool) (a:E) (pre:List E) (l:c9) (mid:List E) (pm1 pm0:ℕ):Bool :=
 c9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (e4 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
noncomputable abbrev F1 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c9->ℕ->Bool) (a:E) (pre:List E) (l:c9) (mid:List E) (pm1 pm0:ℕ):Bool :=
 c9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (e4 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (e4 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
noncomputable abbrev J4 (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c9->ℕ->Bool) (l:c9) (pre:List E) (pre1 pre0:ℕ):Bool :=
 c9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (C4 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
noncomputable abbrev J5 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c9->ℕ->Bool) (l:c9) (pre:List E) (pre1 pre0:ℕ):Bool :=
 c9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
    (Bool.rec (F8 ls doAnd doOr a pre rest [] pre1 pre0) (F9 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (C4 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
noncomputable abbrev J6 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c9->ℕ->Bool) (l:c9) (pre:List E) (pre1 pre0:ℕ):Bool :=
 c9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (F1 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (F2 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
theorem O1 (v a1 n k sz ls pz:ℕ) (t:ℕ->ℕ->List E->Bool) (ws:List E)
  (q u:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c9->ℕ->Bool)
  (aa:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   g6 ls a.tt b.tt (land a.tt b.tt)=true ->
   q a b (lor (Y e) (Y f)) (Y post) (lor (X e) (X f)) (X post) e f (d4 post) (land a.tt b.tt)=true ->
   (i8 v a1 n true k sz ls pz ws a b a.s1 b.s1 (lor (Y e) (Y f)) (g1 e f post) post false).any (fun s=>t s.ls s.pz s.ws)=true)
  (ai:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   g6 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (Y e) (Y f)) (Y post) (lor (X e) (X f)) (X post) e f (d4 post) (lor a.tt b.tt)=true ->
   (i8 v a1 n true k sz ls pz ws a b a.s1 b.s1 (lor (Y e) (Y f)) (g1 e f post) post true).any (fun s=>t s.ls s.pz s.ws)=true) :
  x5 ls q u (d4 ws)=true ->
   (h8 v a1 n true k sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true:=by
 have l:∀ (x:E) (xs:List E),lor (Y xs) x.s1=Y (x::xs):=fun x xs=>by
  change Y xs|||x.s1=x.s1|||Y xs;exact Nat.or_comm _ _
 have r:∀ (x:E) (xs:List E),lor (X xs) x.s0=X (x::xs):=fun x xs=>by
  change X xs|||x.s0=x.s0|||X xs;exact Nat.or_comm _ _
 have j:∀ (e f:List E) (b:E),lor (lor (Y e) (Y f)) b.s1=lor (Y e) (Y (b::f)):=fun e f b=>by
  change (Y e|||Y f)|||b.s1=Y e|||(b.s1|||Y f);rw [Nat.or_assoc,Nat.or_comm (Y f) b.s1]
 have o:∀ (e f:List E) (b:E),lor (lor (X e) (X f)) b.s0=lor (X e) (X (b::f)):=fun e f b=>by
  change (X e|||X f)|||b.s0=X e|||(b.s0|||X f);rw [Nat.or_assoc,Nat.or_comm (X f) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra hle;have:=Nat.ble_eq.mpr (Nat.le_of_not_lt hle);rw [this] at h;cases h
 unfold x5;dsimp only;have ab:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   (ls=0\/a.tt=ls) ->
   C4 q u a e (d4 m) f (lor (Y e) (Y f)) (lor (X e) (X f))=true ->
   (i9 v a1 n true k sz ls pz ws a a.s1 e m f (lor (Y e) (Y f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p an h
   change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e4 (lor a.tt b.tt) fun tt=>u a b (lor (Y e) (Y f)) (Y post) (lor (X e) (X f)) (X post) e f (d4 post) tt)) true (e4 (land a.tt b.tt) fun tt=>q a b (lor (Y e) (Y f)) (Y post) (lor (X e) (X f)) (X post) e f (d4 post) tt)=true at h
   rw [c6,c6,a7,a7,or_eq_true,or_eq_true] at h;simp only [i9,d0,c8,any_append,or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left;exact aa a b e f post p (m8 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact ai a b e f post p (m8 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) an h3
 have au:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   F9 ls q u a e (d4 m) f (lor (Y e) (Y f)) (lor (X e) (X f))=true ->
   (i9 v a1 n true k sz ls pz ws a a.s1 e m f (lor (Y e) (Y f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f p h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [c6,or_eq_true] at h;simp only [i9,d0,c8,any_append,or_eq_true]
   rcases h with h1 | h2
   . simp only [c6,a7,c8,n4] at h1
     by_cases af:beq b.tt ls=true
     . simp only [af,↓reduceIte,a7,or_eq_true] at h1
       have ap:b.tt=ls:=Nat.beq_eq.mp af
       rcases h1 with ar | aq
       . left;left;exact aa a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl ap)))) ar
       . left;right;exact ai a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl ap)))) aq
     . simp only [af,false_eq_true,↓reduceIte,a7,c8] at h1
       cases hble:ble (lor a.tt b.tt) ls
       . simp only [hble,false_eq_true,↓reduceIte,a7,c8] at h1
         left;right;exact ai a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hble))))) h1
       . simp only [hble,↓reduceIte] at h1;cases h1
   . right;rw [j,o] at h2;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have av:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls < a.tt ->
   F8 ls q u a e (d4 m) f (lor (Y e) (Y f)) (lor (X e) (X f))=true ->
   (i9 v a1 n true k sz ls pz ws a a.s1 e m f (lor (Y e) (Y f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p aj h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true at h;rw [c6,c6,or_eq_true,or_eq_true] at h;simp only [i9,d0,c8,any_append,or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left
     simp only [c6,a7,c8,n4] at h1
     by_cases af:beq b.tt ls=true
     . simp only [af,↓reduceIte,a7] at h1
       exact aa a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl (Nat.beq_eq.mp af))))) h1
     . simp only [af,false_eq_true,↓reduceIte,a7,c8] at h1
       cases hb1:ble b.tt ls
       . simp only [hb1,false_eq_true,↓reduceIte] at h1
         cases hb2:ble (land a.tt b.tt) ls
         . simp only [hb2,false_eq_true,↓reduceIte] at h1
           exact aa a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hb2))))) h1
         . simp only [hb2,↓reduceIte] at h1;cases h1
       . simp only [hb1,↓reduceIte] at h1;cases h1
   . left;right
     rw [a7] at h2;have z:ls < lor a.tt b.tt:=lt_of_lt_of_le aj (N7 a.tt b.tt);exact ai a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z)))) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) aj h3
 have al:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   F2 ls u a e (d4 m) f (lor (Y e) (Y f)) (lor (X e) (X f))=true ->
   (i9 v a1 n true k sz ls pz ws a a.s1 e m f (lor (Y e) (Y f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f p h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [c6,or_eq_true] at h;simp only [i9,d0,c8,any_append,or_eq_true]
   rcases h with h1 | h2
   . simp only [c6,a7,c8,n4] at h1
     cases hble:ble (lor a.tt b.tt) ls
     . simp only [hble,false_eq_true,↓reduceIte,a7,c8] at h1
       left;right;exact ai a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hble))))) h1
     . simp only [hble,↓reduceIte] at h1;cases h1
   . right;rw [j,o] at h2;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have am:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls < a.tt ->
   F1 ls q u a e (d4 m) f (lor (Y e) (Y f)) (lor (X e) (X f))=true ->
   (i9 v a1 n true k sz ls pz ws a a.s1 e m f (lor (Y e) (Y f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p aj h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true at h;rw [c6,c6,or_eq_true,or_eq_true] at h;simp only [i9,d0,c8,any_append,or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left
     simp only [c6,a7,c8,n4] at h1
     cases hb1:ble b.tt ls
     . simp only [hb1,false_eq_true,↓reduceIte,a7,c8] at h1
       cases hb2:ble (land a.tt b.tt) ls
       . simp only [hb2,false_eq_true,↓reduceIte] at h1
         exact aa a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hb2))))) h1
       . simp only [hb2,↓reduceIte] at h1;cases h1
     . simp only [hb1,↓reduceIte] at h1;cases h1
   . left;right
     rw [a7] at h2;have z:ls < lor a.tt b.tt:=lt_of_lt_of_le aj (N7 a.tt b.tt);exact ai a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z)))) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) aj h3
 have ac:∀ m e,
   ws=e.reverse++m ->
   ls=0 ->
   J4 q u (d4 m) e (Y e) (X e)=true ->
   (h8 v a1 n true k sz ls pz ws m e (Y e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons a rest ih =>
   intro e p an h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [c6,or_eq_true] at h;simp only [h8,d0,c8,any_append,or_eq_true]
   rcases h with h1 | h2
   . left
     have ae:Y e=lor (Y e) (Y []):=by change Y e=Y e|||0;simp
     have ak:X e=lor (X e) (X []):=by change X e=X e|||0;simp
     rw [ae,ak] at h1;rw [ae];exact ab a e rest [] (by simpa using p) (Or.inl an) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using p) an h2
 have ad:∀ m e,
   ws=e.reverse++m ->
   J5 ls q u (d4 m) e (Y e) (X e)=true ->
   (h8 v a1 n true k sz ls pz ws m e (Y e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a rest ih =>
   intro e p h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [c6,or_eq_true] at h;simp only [h8,d0,c8,any_append,or_eq_true]
   rcases h with h1 | h2
   . left
     have ae:Y e=lor (Y e) (Y []):=by change Y e=Y e|||0;simp
     have ak:X e=lor (X e) (X []):=by change X e=X e|||0;simp
     rw [ae,ak] at h1;rw [ae];rw [c8] at h1
     by_cases ag:beq a.tt ls=true
     . simp only [ag,↓reduceIte] at h1
       exact ab a e rest [] (by simpa using p) (Or.inr (Nat.beq_eq.mp ag)) h1
     . simp only [ag,false_eq_true,↓reduceIte] at h1
       rw [c8] at h1
       cases hble:ble a.tt ls
       . simp only [hble,false_eq_true,↓reduceIte] at h1
         exact av a e rest [] (by simpa using p) (i _ _ hble) h1
       . simp only [hble,↓reduceIte] at h1
         exact au a e rest [] (by simpa using p) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have ah:∀ m e,
   ws=e.reverse++m ->
   J6 ls q u (d4 m) e (Y e) (X e)=true ->
   (h8 v a1 n true k sz ls pz ws m e (Y e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a2 rest2 ih =>
   intro e p h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [c6,or_eq_true] at h;simp only [h8,d0,c8,any_append,or_eq_true]
   rcases h with h1 | h2
   . left
     have ae:Y e=lor (Y e) (Y []):=by change Y e=Y e|||0;simp
     have ak:X e=lor (X e) (X []):=by change X e=X e|||0;simp
     rw [ae,ak] at h1;rw [ae];rw [c8] at h1
     cases hble:ble a2.tt ls
     . simp only [hble,false_eq_true,↓reduceIte] at h1
       exact am a2 e rest2 [] (by simpa using p) (i _ _ hble) h1
     . simp only [hble,↓reduceIte] at h1
       exact al a2 e rest2 [] (by simpa using p) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 intro h;rw [c8] at h
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte] at h
   exact ac ws [] rfl (Nat.beq_eq.mp h0) h
 . simp only [h0,false_eq_true,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a rest =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true at h;rw [c8] at h
    by_cases ag:beq a.tt ls=true
    . simp only [ag,↓reduceIte] at h;rw [c6,or_eq_true] at h
      simp only [h8,d0,c8,any_append,or_eq_true]
      rcases h with h1 | h2
      . left
        exact ab a [] rest [] rfl (Or.inr (Nat.beq_eq.mp ag)) h1
      . right
        have aw:Y [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have ax:X [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have ao:lor 0 a.s1=Y [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [<- aw,<- ax] at h2;rw [ao];exact ah rest [a] rfl h2
    . simp only [ag,false_eq_true,↓reduceIte] at h
      exact ad (a::rest) [] rfl h
theorem M6 (aa ac p k sz ls pz:ℕ) (z:ℕ->ℕ->List E->Bool) (ws:List E)
  (b1:(ws.map E.tt).Nodup)
  (t a1:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c9->ℕ->Bool)
  (ag:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   (i8 aa ac p true k sz ls pz ws a b a.s1 b.s1 (lor (Y e) (Y f)) (g1 e f post) post false).any (fun s=>z s.ls s.pz s.ws)=true ->
   g6 ls a.tt b.tt (land a.tt b.tt)=true /\
   t a b (lor (Y e) (Y f)) (Y post) (lor (X e) (X f)) (X post) e f (d4 post) (land a.tt b.tt)=true)
  (av:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   (i8 aa ac p true k sz ls pz ws a b a.s1 b.s1 (lor (Y e) (Y f)) (g1 e f post) post true).any (fun s=>z s.ls s.pz s.ws)=true ->
   g6 ls a.tt b.tt (lor a.tt b.tt)=true /\
   a1 a b (lor (Y e) (Y f)) (Y post) (lor (X e) (X f)) (X post) e f (d4 post) (lor a.tt b.tt)=true) :
  (h8 aa ac p true k sz ls pz ws ws [] 0).any (fun s=>z s.ls s.pz s.ws)=true ->
   x5 ls t a1 (d4 ws)=true:=by
 have l:∀ (x:E) (xs:List E),lor (Y xs) x.s1=Y (x::xs):=fun x xs=>by
  change Y xs|||x.s1=x.s1|||Y xs;exact Nat.or_comm _ _
 have v:∀ (x:E) (xs:List E),lor (X xs) x.s0=X (x::xs):=fun x xs=>by
  change X xs|||x.s0=x.s0|||X xs;exact Nat.or_comm _ _
 have j:∀ (e f:List E) (b:E),lor (lor (Y e) (Y f)) b.s1=lor (Y e) (Y (b::f)):=fun e f b=>by
  change (Y e|||Y f)|||b.s1=Y e|||(b.s1|||Y f);rw [Nat.or_assoc,Nat.or_comm (Y f) b.s1]
 have q:∀ (e f:List E) (b:E),lor (lor (X e) (X f)) b.s0=lor (X e) (X (b::f)):=fun e f b=>by
  change (X e|||X f)|||b.s0=X e|||(b.s0|||X f);rw [Nat.or_assoc,Nat.or_comm (X f) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=Nat.ble_eq.mp hb;omega
 unfold x5;dsimp only;have ah:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   (i9 aa ac p true k sz ls pz ws a a.s1 e m f (lor (Y e) (Y f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   C4 t a1 a e (d4 m) f (lor (Y e) (Y f)) (lor (X e) (X f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f u h;simp only [i9,d0,c8,any_append,or_eq_true] at h
   change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e4 (lor a.tt b.tt) fun tt=>a1 a b (lor (Y e) (Y f)) (Y post) (lor (X e) (X f)) (X post) e f (d4 post) tt)) true (e4 (land a.tt b.tt) fun tt=>t a b (lor (Y e) (Y f)) (Y post) (lor (X e) (X f)) (X post) e f (d4 post) tt)=true
   rw [c6,c6,a7,a7,or_eq_true,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left;exact (ag a b e f post u h1).2
   . right;left;simpa only [a7] using (av a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) h3
 have ba:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (i9 aa ac p true k sz ls pz ws a a.s1 e m f (lor (Y e) (Y f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   F9 ls t a1 a e (d4 m) f (lor (Y e) (Y f)) (lor (X e) (X f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r af h;simp only [i9,d0,c8,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [c6,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [c6,a7,c8,n4];have ⟨o,ad⟩:=ag a b e f post u h1;have hpor':=(m8 _ _ _ _).mp o;have ak:land a.tt b.tt<=ls:=le_trans (N3 a.tt b.tt) af
     have b2:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact h | omega
     simp only [Nat.beq_eq.mpr b2,↓reduceIte,false_eq_true,or_eq_true,a7,ad,true_or,or_true]
   . left
     simp only [c6,a7,c8,n4];have ⟨o,ad⟩:=av a b e f post u h2
     by_cases ap:beq b.tt ls=true
     . simp only [ap,↓reduceIte,false_eq_true,or_eq_true,a7,ad,true_or,or_true]
     . have ab:b.tt≠ls:=fun he=>ap (Nat.beq_eq.mpr he)
       have hpor':=(m8 _ _ _ _).mp o;have aj:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
       simp only [ap,i _ _ aj,↓reduceIte,false_eq_true,or_eq_true,a7,c8,ad,true_or,or_true]
   . right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r af h3
 have bb:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls ->
   (i9 aa ac p true k sz ls pz ws a a.s1 e m f (lor (Y e) (Y f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   F8 ls t a1 a e (d4 m) f (lor (Y e) (Y f)) (lor (X e) (X f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r h;simp only [i9,d0,c8,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true;rw [c6,c6,or_eq_true,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [c6,a7,c8,n4];have ⟨o,ad⟩:=ag a b e f post u h1
     by_cases ap:beq b.tt ls=true
     . simp only [ap,↓reduceIte,false_eq_true,or_eq_true,a7,ad,true_or,or_true]
     . have ab:b.tt≠ls:=fun he=>ap (Nat.beq_eq.mpr he)
       have hpor':=(m8 _ _ _ _).mp o;have aj:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
       have ar:ls < b.tt:=lt_of_lt_of_le aj (W9 a.tt b.tt);simp only [ap,i _ _ ar,i _ _ aj,↓reduceIte,false_eq_true,or_eq_true,a7,c8,ad,true_or,or_true]
   . right;left;simpa only [a7] using (av a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r h3
 have ay:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ m,b.tt≠ls) ->
   (i9 aa ac p true k sz ls pz ws a a.s1 e m f (lor (Y e) (Y f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   F2 ls a1 a e (d4 m) f (lor (Y e) (Y f)) (lor (X e) (X f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r af am h;have ab:b.tt≠ls:=am b (by simp)
   simp only [i9,d0,c8,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [c6,or_eq_true]
   rcases h with (h1 | h2) | h3
   . exfalso
     have hpor':=(m8 _ _ _ _).mp (ag a b e f post u h1).1;have ak:land a.tt b.tt<=ls:=le_trans (N3 a.tt b.tt) af
     rcases hpor' with h | h | h | h <;> first | exact n h | exact r h | exact ab h | omega
   . left
     simp only [c6,a7,c8,n4];have ⟨o,ad⟩:=av a b e f post u h2;have hpor':=(m8 _ _ _ _).mp o;have aj:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
     simp only [i _ _ aj,↓reduceIte,false_eq_true,or_eq_true,a7,c8,ad,true_or,or_true]
   . right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r af (fun x hx=>am x (by simp [hx])) h3
 have az:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->(∀ b ∈ m,b.tt≠ls) ->
   (i9 aa ac p true k sz ls pz ws a a.s1 e m f (lor (Y e) (Y f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   F1 ls t a1 a e (d4 m) f (lor (Y e) (Y f)) (lor (X e) (X f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r am h;have ab:b.tt≠ls:=am b (by simp)
   simp only [i9,d0,c8,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true;rw [c6,c6,or_eq_true,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [c6,a7,c8,n4];have ⟨o,ad⟩:=ag a b e f post u h1;have hpor':=(m8 _ _ _ _).mp o;have aj:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
     have ar:ls < b.tt:=lt_of_lt_of_le aj (W9 a.tt b.tt);simp only [i _ _ ar,i _ _ aj,↓reduceIte,false_eq_true,or_eq_true,a7,c8,ad,true_or,or_true]
   . right;left;simpa only [a7] using (av a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r (fun x hx=>am x (by simp [hx])) h3
 have ai:∀ m e,
   ws=e.reverse++m ->
   (h8 aa ac p true k sz ls pz ws m e (Y e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   J4 t a1 (d4 m) e (Y e) (X e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a rest ih =>
   intro e u h;simp only [h8,d0,c8,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [c6,or_eq_true]
   rcases h with h1 | h2
   . left
     have an:Y e=lor (Y e) (Y []):=by change Y e=Y e|||0;simp
     have aw:X e=lor (X e) (X []):=by change X e=X e|||0;simp
     rw [an] at h1;rw [an,aw];exact ah a e rest [] (by simpa using u) h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using u) h2
 have al:∀ m e,
   ws=e.reverse++m ->
   ls≠0 ->
   (h8 aa ac p true k sz ls pz ws m e (Y e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   J5 ls t a1 (d4 m) e (Y e) (X e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons a rest ih =>
   intro e u n h;simp only [h8,d0,c8,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [c6,or_eq_true]
   rcases h with h1 | h2
   . left
     have an:Y e=lor (Y e) (Y []):=by change Y e=Y e|||0;simp
     have aw:X e=lor (X e) (X []):=by change X e=X e|||0;simp
     rw [an] at h1;rw [an,aw];rw [c8]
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
   (h8 aa ac p true k sz ls pz ws m e (Y e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   J6 ls t a1 (d4 m) e (Y e) (X e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 rest2 ih =>
   intro e u n am h;have ao:a2.tt≠ls:=am a2 (by simp)
   have ae:∀ x ∈ rest2,x.tt≠ls:=fun x hx=>am x (by simp [hx])
   simp only [h8,d0,c8,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [c6,or_eq_true]
   rcases h with h1 | h2
   . left
     have an:Y e=lor (Y e) (Y []):=by change Y e=Y e|||0;simp
     have aw:X e=lor (X e) (X []):=by change X e=X e|||0;simp
     rw [an] at h1;rw [an,aw]
     cases hble:ble a2.tt ls
     . simp only [hble,false_eq_true,↓reduceIte]
       exact az a2 e rest2 [] (by simpa using u) n ao ae h1
     . simp only [hble,↓reduceIte]
       exact ay a2 e rest2 [] (by simpa using u) n ao (Nat.ble_eq.mp hble) ae h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using u) n ae h2
 intro h;rw [c8]
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte]
   exact ai ws [] rfl h
 . simp only [h0,false_eq_true,↓reduceIte]
   have n:ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a rest =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true;rw [c8]
    by_cases aq:beq a.tt ls=true
    . simp only [aq,↓reduceIte];rw [c6,or_eq_true]
      simp only [h8,d0,c8,any_append,or_eq_true] at h
      rcases h with h1 | h2
      . left
        exact ah a [] rest [] rfl h1
      . right
        have bc:Y [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have bd:X [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have b0:lor 0 a.s1=Y [a]:=by change 0|||a.s1=a.s1|||0;simp
        have ax:a.tt ∉ rest.map E.tt:=(List.nodup_cons.mp b1).1;have ae:∀ x ∈ rest,x.tt≠ls:=fun x hx he =>
         ax (mem_map.mpr ⟨x,hx,he.trans (Nat.beq_eq.mp aq).symm⟩)
        rw [b0] at h2;rw [<- bc,<- bd];exact au rest [a] rfl n ae h2
    . simp only [aq,false_eq_true,↓reduceIte]
      exact al (a::rest) [] rfl n h
theorem X0 (pz h ls:ℕ)
  (n p:E->Bool->E->Bool->ℕ->ℕ->List E->List E->c4->ℕ->Bool)
  (o q:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c9->ℕ->Bool)
  (hA:∀ a b j e f post tt,
   n a (beq (land (sub pz a.c) h) h) b (beq (land (sub pz b.c) h) h) j (Y post) e f (f0 pz h post) tt =
   o a b j (Y post) (lor (X e) (X f)) (X post) e f (d4 post) tt)
  (hO:∀ a b j e f post tt,
   p a (beq (land (sub pz a.c) h) h) b (beq (land (sub pz b.c) h) h) j (Y post) e f (f0 pz h post) tt =
   q a b j (Y post) (lor (X e) (X f)) (X post) e f (d4 post) tt)
  (ws:List E) :
  E1 ls n p (f0 pz h ws)=x5 ls o q (d4 ws):=by
 have m:∀ (x:E) (xs:List E),lor (X xs) x.s0=X (x::xs):=fun x xs=>by
  change X xs|||x.s0=x.s0|||X xs;exact Nat.or_comm _ _
 have l:∀ (e f:List E) (b:E),lor (lor (X e) (X f)) b.s0=lor (X e) (X (b::f)):=fun e f b=>by
  change (X e|||X f)|||b.s0=X e|||(b.s0|||X f);rw [Nat.or_assoc,Nat.or_comm (X f) b.s0]
 have aa:∀ e:List E,X e=lor (X e) (X []):=fun e=>by change X e=X e|||0;simp
 have ad:∀ a:E,a.s0=X [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let ck (w:E):=beq (land (sub pz w.c) h) h
 let iF (a:E) (ka:Bool) (e:List E) (k:c4):=c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (Bool.rec (ih (b::f) (lor j b.s1)) true (p a ka b kb j suf1 e f post (lor a.tt b.tt))) true (n a ka b kb j suf1 e f post (land a.tt b.tt))) k
 let iL (a:E) (ka:Bool) (e:List E) (k:c4):=c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (ih (b::f) (lor j b.s1)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (p a ka b kb j suf1 e f post tt) false (ble tt ls)) (Bool.rec (p a ka b kb j suf1 e f post (lor a.tt b.tt)) true (n a ka b kb j suf1 e f post (land a.tt b.tt))) (beq b.tt ls))) k
 let iG (a:E) (ka:Bool) (e:List E) (k:c4):=c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (Bool.rec (ih (b::f) (lor j b.s1)) true (p a ka b kb j suf1 e f post (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb j suf1 e f post tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb j suf1 e f post (land a.tt b.tt)) (beq b.tt ls))) k
 let z (a:E) (ka:Bool) (e:List E) (k:c4):=c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (ih (b::f) (lor j b.s1)) true (let tt:=lor a.tt b.tt;Bool.rec (p a ka b kb j suf1 e f post tt) false (ble tt ls))) k
 let a1 (a:E) (ka:Bool) (e:List E) (k:c4):=c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (Bool.rec (ih (b::f) (lor j b.s1)) true (p a ka b kb j suf1 e f post (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb j suf1 e f post tt) false (ble tt ls)) false (ble b.tt ls))) k
 have r:∀ a e k f j,iF a (ck a) e (f0 pz h k) f j=C4 o q a e (d4 k) f j (lor (X e) (X f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [iF,ck,f0,d4,C4] at ih ⊢;rw [hA,hO,l,ih (b::f) (lor j b.s1)];rfl
 have ab:∀ a e k f j,iL a (ck a) e (f0 pz h k) f j=F9 ls o q a e (d4 k) f j (lor (X e) (X f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [iL,ck,f0,d4,F9] at ih ⊢;rw [hA,hO,l,ih (b::f) (lor j b.s1)];rfl
 have ac:∀ a e k f j,iG a (ck a) e (f0 pz h k) f j=F8 ls o q a e (d4 k) f j (lor (X e) (X f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [iG,ck,f0,d4,F8] at ih ⊢;rw [hA,hO,l,ih (b::f) (lor j b.s1)];rfl
 have v:∀ a e k f j,z a (ck a) e (f0 pz h k) f j=F2 ls q a e (d4 k) f j (lor (X e) (X f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [z,ck,f0,d4,F2] at ih ⊢;rw [hO,l,ih (b::f) (lor j b.s1)];rfl
 have y:∀ a e k f j,a1 a (ck a) e (f0 pz h k) f j=F1 ls o q a e (d4 k) f j (lor (X e) (X f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [a1,ck,f0,d4,F1] at ih ⊢;rw [hA,hO,l,ih (b::f) (lor j b.s1)];rfl
 have u:∀ k e i,c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false) (fun a ka _ rest ih e i=>Bool.rec (ih (a::e) (lor i a.s1)) true (iF a ka e rest [] i)) (f0 pz h k) e i=J4 o q (d4 k) e i (X e):=by
  intro k;induction k with | nil=>intro _ _;rfl | cons a rest ih=>intro e i;dsimp only [f0,d4,J4];rw [r,m,<- aa e,ih (a::e) (lor i a.s1)]
 have t:∀ k e i,c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false) (fun a ka _ rest ih e i=>Bool.rec (ih (a::e) (lor i a.s1)) true (Bool.rec (Bool.rec (iG a ka e rest [] i) (iL a ka e rest [] i) (ble a.tt ls)) (iF a ka e rest [] i) (beq a.tt ls))) (f0 pz h k) e i=J5 ls o q (d4 k) e i (X e):=by
  intro k;induction k with | nil=>intro _ _;rfl | cons a rest ih=>intro e i;dsimp only [f0,d4,J5];rw [ac,ab,r,m,<- aa e,ih (a::e) (lor i a.s1)]
 have s:∀ k e i,c4.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false) (fun a2 ka2 _ rest2 ih e i=>Bool.rec (ih (a2::e) (lor i a2.s1)) true (Bool.rec (a1 a2 ka2 e rest2 [] i) (z a2 ka2 e rest2 [] i) (ble a2.tt ls))) (f0 pz h k) e i=J6 ls o q (d4 k) e i (X e):=by
  intro k;induction k with | nil=>intro _ _;rfl | cons a2 rest2 ih=>intro e i;dsimp only [f0,d4,J6];rw [y,v,m,<- aa e,ih (a2::e) (lor i a2.s1)]
 unfold E1 x5;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a rest=>change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=_;have hF:=r a [] rest [] 0;dsimp only [iF,ck] at hF;rw [t (a::rest) [] 0,s rest [a] a.s1,hF,<- ad a];rfl
 . exact u ws [] 0
lemma Ig (n f e pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (ka:Bool) (b:E) (kb:Bool) (l h:ℕ) (k m:List E) (i:c4) (tt:ℕ) :
  Bool.rec
   (Bool.rec
    (D1 n f e pz j ws a b l h k m i tt)
    (u8 n f e pz j ws a b b l h k m i tt)
    kb)
   (Bool.rec
    (u8 n f e pz j ws a b a l h k m i tt)
    (o8 n f e pz false j ws a true b true l h k m i tt)
    kb)
   ka =
  o8 n f e pz false j ws a ka b kb l h k m i tt:=by
 cases ka <;> cases kb <;> simp [D1,u8,o8,c8,n4]
lemma Iq (k o f e pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (ka:Bool) (b:E) (kb:Bool) (m h:ℕ) (l n:List E) (i:c4) (tt:ℕ) :
  Bool.rec
   (Bool.rec
    (D2 k o f e pz j ws a b m h l n i tt)
    (u9 k o f e pz j ws a b b m h l n i tt)
    kb)
   (Bool.rec
    (u9 k o f e pz j ws a b a m h l n i tt)
    (o9 k o f e pz false j ws a true b true m h l n i tt)
    kb)
   ka =
  o9 k o f e pz false j ws a ka b kb m h l n i tt:=by
 cases ka <;> cases kb <;> simp [D2,u9,o9,c8,n4]
lemma X2 (j k f e l ls pz:ℕ) (i:ℕ->ℕ->List E->Bool) (ws:List E) :
  B6 j k f e l ls pz i ws (f0 pz f ws) =
  E1 ls
   (o8 k f e pz (beq l k) i ws)
   (o9 j k f e pz (beq l k) i ws)
   (f0 pz f ws):=by
 unfold B6
 cases h:beq l k
 . change P0 j k f e ls pz i ws (f0 pz f ws)=_
   have h1:P0 j k f e ls pz i ws (f0 pz f ws) =
    E1 ls
     (fun a ka b kb pm1 suf1 pre mid post tt =>
      Bool.rec
       (Bool.rec
        (D1 k f e pz i ws a b pm1 suf1 pre mid post tt)
        (u8 k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
       (Bool.rec
        (u8 k f e pz i ws a b a pm1 suf1 pre mid post tt)
        (o8 k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka)
     (fun a ka b kb pm1 suf1 pre mid post tt =>
      Bool.rec
       (Bool.rec
        (D2 j k f e pz i ws a b pm1 suf1 pre mid post tt)
        (u9 j k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
       (Bool.rec
        (u9 j k f e pz i ws a b a pm1 suf1 pre mid post tt)
        (o9 j k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka)
     (f0 pz f ws):=rfl
   rw [h1];have hA:(fun a ka b kb pm1 suf1 pre mid post tt =>
     Bool.rec
      (Bool.rec
       (D1 k f e pz i ws a b pm1 suf1 pre mid post tt)
       (u8 k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
      (Bool.rec
       (u8 k f e pz i ws a b a pm1 suf1 pre mid post tt)
       (o8 k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka) =
     o8 k f e pz false i ws:=by
    funext a ka b kb pm1 suf1 pre mid post tt;exact Ig ..
   have hO:(fun a ka b kb pm1 suf1 pre mid post tt =>
     Bool.rec
      (Bool.rec
       (D2 j k f e pz i ws a b pm1 suf1 pre mid post tt)
       (u9 j k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
      (Bool.rec
       (u9 j k f e pz i ws a b a pm1 suf1 pre mid post tt)
       (o9 j k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka) =
     o9 j k f e pz false i ws:=by
    funext a ka b kb pm1 suf1 pre mid post tt;exact Iq ..
   rw [hA,hO]
 . rfl
abbrev f3 (guard:ℕ) (isOr:Bool) (a b:E):E :=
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
noncomputable abbrev w9 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E) (isOr:Bool) (a b:E) (pre mid post:List E):Bool :=
 e4 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (e4 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e4 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e4 (xor zlo zhi) fun zs1 =>
    e4 (land zlo zs1) fun zs0 =>
    e4 (lor (lor (lor (X pre) (X mid)) (X post)) zs0) fun base0 =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     Bool.rec (Bool.rec (Bool.rec false (e4 (sub pz0 b.c) fun pzb=>Bool.rec false (Bool.rec false (e4 (xor zs1 zs0) fun za0=>Bool.rec (i0 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e2 mid (i5 (d4 post)) fun m=>e2 pre m fun r=>next tt pzb (nw::b::r)) (i1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e2 mid (i5 (d4 post)) fun m=>e2 pre m fun r=>next tt pzb (nw::b::r)) isOr) (Bool.rec (k7 tt ws) (k8 cell tt ws) isOr)) (beq (land pzb guard) guard)) (beq (lor base0 b.s0) m60)) true (Bool.rec false (e4 (sub pz0 a.c) fun pza=>Bool.rec false (Bool.rec false (e4 (xor zs1 zs0) fun za0=>Bool.rec (i0 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e2 mid (i5 (d4 post)) fun m=>e2 pre m fun r=>next tt pza (nw::a::r)) (i1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e2 mid (i5 (d4 post)) fun m=>e2 pre m fun r=>next tt pza (nw::a::r)) isOr) (Bool.rec (k7 tt ws) (k8 cell tt ws) isOr)) (beq (land pza guard) guard)) (beq (lor base0 a.s0) m60))) true (e4 (lor (lor (Y pre) (Y mid)) (Y post)) fun other1=>Bool.rec false (e4 (xor zs1 zs0) fun za0=>Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec (i0 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e2 mid (i5 (d4 post)) fun m=>e2 pre m fun r=>next tt pz0 (nw::r)) (i1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e2 mid (i5 (d4 post)) fun m=>e2 pre m fun r=>next tt pz0 (nw::r)) isOr) (Bool.rec (k7 tt ws) (k8 cell tt ws) isOr)) (H3 m60 zs0 zs1 za0 pre mid (d4 post))) (Bool.rec (beq (lor other1 za0) m60) true (beq (lor other1 zs0) m60))) (beq (lor other1 zs1) m60)))
   (beq (land pz0 guard) guard)
noncomputable abbrev x0 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E) (isOr:Bool) (a b:E) (pre mid post:List E):Bool :=
 e4 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (e4 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e4 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e4 (xor zlo zhi) fun zs1 =>
    e4 (lor (lor (lor (Y pre) (Y mid)) (Y post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:E->List E->Bool):Bool :=
      Bool.rec false (e4 (land zlo zs1) fun zs0=>e4 (xor zs1 zs0) fun za0=>Bool.rec (i0 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e2 mid (i5 (d4 post)) fun m=>e2 pre m fun r=>k nw r) (i1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e2 mid (i5 (d4 post)) fun m=>e2 pre m fun r=>k nw r) isOr) (Bool.rec (k7 tt ws) (k8 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (e4 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (p4 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (Bool.rec false (e4 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (e4 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
theorem Nv (o l e f sz ls pz:ℕ) (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (ag:succ sz=f) :
  B6 o l e (shiftRight e 5) (X ws) ls pz m ws (f0 pz e ws)=true ->
   (h8 o l e true f sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have a1:ble (sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1<=f;omega)
 have z:ble sz f=true:=Nat.ble_eq.mpr (by omega)
 have y:ble (succ sz) f=true:=Nat.ble_eq.mpr (by omega)
 have ab:beq sz f=false:=by cases h:beq sz f with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have aa:beq (succ sz) f=true:=Nat.beq_eq.mpr ag;have a2:beq (succ (succ sz)) f=false:=by cases h:beq (succ (succ sz)) f with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (p:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   g6 ls a.tt b.tt (if p then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if p then o9 o l e (shiftRight e 5) pz (beq (X ws) l) m ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (Y j) (Y k)) (Y i) j k (f0 pz e i) (lor a.tt b.tt)
    else o8 l e (shiftRight e 5) pz (beq (X ws) l) m ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (Y j) (Y k)) (Y i) j k (f0 pz e i) (land a.tt b.tt))=true ->
   (i8 o l e true f sz ls pz ws a b a.s1 b.s1 (lor (Y j) (Y k)) (g1 j k i) i p).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro p a b j k i t n h
  cases p <;> (
   simp only [o8,o9,false_eq_true,↓reduceIte] at n h;obtain ⟨ah,h⟩:=f5 h;rw [c6,c6,c6,or_eq_true,or_eq_true,or_eq_true] at h;unfold i8;simp only [false_eq_true,↓reduceIte,n,ah,Bool.not_true,a1,z,y,ab,aa,a2,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    k0,any_append,j7,j8,or_eq_true]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f5 h1
     first | unfold D9 at h1 | unfold E3 at h1
     obtain ⟨hf,h1⟩:=f5 h1;simp only [k0] at hb
     (first | unfold i0 at h1 | unfold i1 at h1)
     simp only [j3,m9] at h1;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j7,j8,or_eq_true];left;left;left;exact and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f5 h2;obtain ⟨hb,h2⟩:=f5 h2
     simp only [k0] at hb
     first | unfold y9 at h2 | unfold z4 at h2
     obtain ⟨af,h2⟩:=f5 h2;obtain ⟨u,h2⟩:=f5 h2;simp only [k0] at u;obtain ⟨r,h2⟩:=f5 h2;obtain ⟨hf,h2⟩:=f5 h2
     (first | unfold i0 at h2 | unfold i1 at h2);simp only [j3,m9] at h2
     simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j7,j8,or_eq_true]
     first
     | (have hd:=w3 l (f3 e false a b) a j k (f0 pz e i);simp only [f3,false_eq_true,↓reduceIte,m9] at hd;rw [hd] at r)
     | (have hd:=w3 l (f3 e true a b) a j k (f0 pz e i);simp only [f3,false_eq_true,↓reduceIte,m9] at hd;rw [hd] at r)
     left;left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨af,hb⟩,u⟩,and_eq_true_iff.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f5 h3;obtain ⟨hb,h3⟩:=f5 h3
     simp only [k0] at hb
     first | unfold y9 at h3 | unfold z4 at h3
     obtain ⟨ae,h3⟩:=f5 h3;obtain ⟨u,h3⟩:=f5 h3;simp only [k0] at u;obtain ⟨r,h3⟩:=f5 h3;obtain ⟨hf,h3⟩:=f5 h3
     (first | unfold i0 at h3 | unfold i1 at h3);simp only [j3,m9] at h3
     simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j7,j8,or_eq_true]
     first
     | (have hd:=w3 l (f3 e false a b) b j k (f0 pz e i);simp only [f3,false_eq_true,↓reduceIte,m9] at hd;rw [hd] at r)
     | (have hd:=w3 l (f3 e true a b) b j k (f0 pz e i);simp only [f3,false_eq_true,↓reduceIte,m9] at hd;rw [hd] at r)
     left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨ae,hb⟩,u⟩,and_eq_true_iff.mpr ⟨r,h3⟩⟩
   . obtain ⟨ad,h4⟩:=f5 h4
     have x:X ws=l:=Nat.beq_eq.mp ad
     first | unfold O4 at h4 | unfold O6 at h4
     obtain ⟨v,h4⟩:=f5 h4;obtain ⟨ac,h4⟩:=f5 h4;obtain ⟨hf,h4⟩:=f5 h4
     conv at ac=>arg 1;arg 1;rw [<- x]
     (first | unfold i0 at h4 | unfold i1 at h4);simp only [j3,m9] at h4
     simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j7,j8,or_eq_true]
     first
     | (have hc:=(G6 (f3 e false a b) a b j k i).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [<- t] at hc;rw [hc] at ac)
     | (have hc:=(G6 (f3 e true a b) a b j k i).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [<- t] at hc;rw [hc] at ac)
     right;exact and_eq_true_iff.mpr ⟨v,and_eq_true_iff.mpr ⟨ac,h4⟩⟩)
 rw [X2];rw [X0 pz e ls _ _
  (fun a b pm1 suf1 _ _ j k i tt=>o8 l e (shiftRight e 5) pz (beq (X ws) l) m ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) pm1 suf1 j k (f0 pz e (i5 i)) tt)
  (fun a b pm1 suf1 _ _ j k i tt=>o9 o l e (shiftRight e 5) pz (beq (X ws) l) m ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) pm1 suf1 j k (f0 pz e (i5 i)) tt)
  (fun a b pm1 j k i tt=>by simp only [j6])
  (fun a b pm1 j k i tt=>by simp only [j6])
  ws]
 exact O1 o l e f sz ls pz m ws _ _
  (fun a b j k i t n h=>q false a b j k i t n (by simpa only [j6,false_eq_true,↓reduceIte] using h))
  (fun a b j k i t n h=>q true a b j k i t n (by simpa only [j6,↓reduceIte] using h))
theorem Nu (o q f e ls pz:ℕ) (m:ℕ->ℕ->List E->Bool) (ws:List E) :
  E9 o q f (shiftRight f 5) ls pz m ws (d4 ws)=true ->
   (h8 o q f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:ble (sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1<=e;omega)
 have u:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have t:ble (succ e) e=false:=by cases h:ble (succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have y:beq e e=true:=Nat.beq_eq.mpr rfl;have x:beq (succ e) e=false:=by cases h:beq (succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   g6 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   w9 o q f pz m ws n a b j k i=true ->
   (i8 o q f true e e ls pz ws a b a.s1 b.s1 (lor (Y j) (Y k)) (g1 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [w9,false_eq_true,↓reduceIte] at l h;rw [a7] at h;obtain ⟨ab,h⟩:=f5 h;rw [a7,a7,a7,a7,a7,c6,c6,or_eq_true,or_eq_true] at h;unfold i8;simp only [false_eq_true,↓reduceIte,l,ab,Bool.not_true,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    k0,any_append,any_nil,j7,j8,or_eq_true]
   rcases h with h1 | h2 | h3
   . rw [a7] at h1;obtain ⟨hb,h1⟩:=f5 h1;simp only [k0] at hb;rw [a7] at h1
     obtain ⟨z,h1⟩:=f5 h1;simp only [k0] at z;obtain ⟨a1,h1⟩:=f5 h1;obtain ⟨hf,h1⟩:=f5 h1
     (first | unfold i0 at h1 | unfold i1 at h1);simp only [a7,j3,j6] at h1
     simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,j7,j8,or_eq_true,Bool.or_false]
     first
     | (have hd:=G9 q (f3 f false a b) j k (d4 i);simp only [f3,false_eq_true,↓reduceIte,j6] at hd;rw [hd] at a1)
     | (have hd:=G9 q (f3 f true a b) j k (d4 i);simp only [f3,false_eq_true,↓reduceIte,j6] at hd;rw [hd] at a1)
     rw [c6] at z;left;left;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨hb,z⟩,and_eq_true_iff.mpr ⟨a1,h1⟩⟩
   . obtain ⟨r,h2⟩:=f5 h2;rw [a7] at h2
     obtain ⟨aa,h2⟩:=f5 h2;obtain ⟨hf,h2⟩:=f5 h2;rw [a7] at h2;(first | unfold i0 at h2 | unfold i1 at h2);simp only [a7,j3,j6] at h2;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,j7,j8,or_eq_true,Bool.or_false]
     first
     | (have hc:=(w4 (f3 f false a b) a j k i).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     | (have hc:=(w4 (f3 f true a b) a j k i).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     left;right;exact and_eq_true_iff.mpr ⟨aa,and_eq_true_iff.mpr ⟨r,h2⟩⟩
   . obtain ⟨r,h3⟩:=f5 h3;rw [a7] at h3
     obtain ⟨a2,h3⟩:=f5 h3;obtain ⟨hf,h3⟩:=f5 h3;rw [a7] at h3;(first | unfold i0 at h3 | unfold i1 at h3);simp only [a7,j3,j6] at h3;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,j7,j8,or_eq_true,Bool.or_false]
     first
     | (have hc:=(w4 (f3 f false a b) b j k i).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     | (have hc:=(w4 (f3 f true a b) b j k i).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     right;exact and_eq_true_iff.mpr ⟨a2,and_eq_true_iff.mpr ⟨r,h3⟩⟩)
 unfold E9;exact O1 o q f e e ls pz m ws _ _
  (fun a b j k i hws l h=>p false a b j k i hws l (by simpa only [w9,a7,false_eq_true,↓reduceIte] using h))
  (fun a b j k i hws l h=>p true a b j k i hws l (by simpa only [w9,a7,↓reduceIte] using h))
theorem Nw (m q f e sz ls pz:ℕ) (k:ℕ->ℕ->List E->Bool) (ws:List E)
  (hsz:succ sz < e) :
  F0 m q f (shiftRight f 5) ls pz (beq (succ (succ sz)) e) k ws (d4 ws)=true ->
   (h8 m q f true e sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have v:ble (sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1<=e;omega)
 have u:ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have t:ble (succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:beq (succ sz) e=false:=by cases h:beq (succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (l:Bool) a b n o i,
   ws=n.reverse++a::(o.reverse++b::i) ->
   g6 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   x0 m q f e sz pz k ws l a b n o i=true ->
   (i8 m q f true e sz ls pz ws a b a.s1 b.s1 (lor (Y n) (Y o)) (g1 n o i) i l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b n o i _ j h
  cases l <;> (
   simp only [x0,false_eq_true,↓reduceIte] at j h;rw [a7] at h;obtain ⟨a2,h⟩:=f5 h;rw [a7,a7,a7,a7,c6,c6,c6,or_eq_true,or_eq_true,or_eq_true] at h;unfold i8;simp only [false_eq_true,↓reduceIte,j,a2,Bool.not_true,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    k0,any_append,j7,j8,or_eq_true]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f5 h1;obtain ⟨hf,h1⟩:=f5 h1
     simp only [k0] at hb;rw [a7,a7] at h1;(first | unfold i0 at h1 | unfold i1 at h1);simp only [a7,j3,j6] at h1;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j7,j8,or_eq_true]
     left;left;left;exact and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f5 h2;simp only [k0] at hb;rw [a7] at h2;obtain ⟨a1,h2⟩:=f5 h2;obtain ⟨hf,h2⟩:=f5 h2
     rw [a7,a7] at h2;(first | unfold i0 at h2 | unfold i1 at h2);simp only [a7,j3,j6] at h2;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j7,j8,or_eq_true]
     left;left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨a1,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f5 h3;simp only [k0] at hb;rw [a7] at h3;obtain ⟨z,h3⟩:=f5 h3;obtain ⟨hf,h3⟩:=f5 h3
     rw [a7,a7] at h3;(first | unfold i0 at h3 | unfold i1 at h3);simp only [a7,j3,j6] at h3;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j7,j8,or_eq_true]
     left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨z,hb⟩,h3⟩
   . rw [a7] at h4;obtain ⟨r,h4⟩:=f5 h4;obtain ⟨hf,h4⟩:=f5 h4
     rw [a7,a7] at h4;(first | unfold i0 at h4 | unfold i1 at h4);simp only [a7,j3,j6] at h4;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j7,j8,or_eq_true];right;rw [and_eq_true];refine ⟨r,?_⟩
     cases hc:beq (succ (succ sz)) e
     . simp only [hc,false_eq_true,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨aa,h4⟩:=f5 h4;exact and_eq_true_iff.mpr ⟨aa,h4⟩)
 unfold F0;exact O1 m q f e sz ls pz k ws _ _
  (fun a b n o i hws j h=>p false a b n o i hws j (by simpa only [x0,a7,false_eq_true,↓reduceIte] using h))
  (fun a b n o i hws j h=>p true a b n o i hws j (by simpa only [x0,a7,↓reduceIte] using h))
theorem Nd (i target k j f k2:ℕ) (p:Bool×h7) :
  i6 i target k j f (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (r8 target p.2.ws||(k3 i j f (succ (succ k2)) p).any
    (fun q=>i6 i target k j f (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases hnb:p.1
 . unfold i6 k3
   simp only [hnb,false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,H1];unfold I1;simp only [a7,c6,I6,l3,or_eq_true];intro h
   rcases h with hg | e
   . exact Or.inl hg
   . right
     obtain ⟨m,e⟩:=f5 e;obtain ⟨l,e⟩:=f5 e;simp only [l,↓reduceIte,List.any_map,Function.comp_def]
     cases hsz:beq (f9 p.2.ws) (succ (succ (succ (succ k2))))
     . rw [hsz] at e
       have s:f9 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=Nat.ble_eq.mp m;have hne:f9 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw [Nat.beq_eq.mpr he] at hsz;cases hsz
        omega
       rw [Y1 i j f (succ (succ (succ k2))) (f9 p.2.ws) p.2.ls p.2.pz _ p.2.ws s] at e;exact e
     . rw [hsz] at e
       rw [Nat.beq_eq.mp hsz];rw [H2 i j f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold i6 k3
   simp only [hnb,↓reduceIte,Bool.not_true,Bool.false_or,H1];unfold I7;simp only [a7,c6,I6,Z9,Z5,l3,or_eq_true];intro h
   rcases h with hg | e
   . exact Or.inl hg
   . right
     obtain ⟨m,e⟩:=f5 e;have hle_all:f9 p.2.ws<=succ (succ (succ (succ k2))):=Nat.ble_eq.mp m
     cases hszT:beq (f9 p.2.ws) (succ (succ (succ (succ k2))))
     . rw [hszT] at e
       simp only [hszT,↓reduceIte,false_eq_true,any_append,List.any_map,Function.comp_def,or_eq_true];have hneT:f9 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw [Nat.beq_eq.mpr he] at hszT;cases hszT
       cases hsz0:beq (f9 p.2.ws) (succ (succ (succ k2)))
       . rw [hsz0] at e
         have hne0:f9 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw [Nat.beq_eq.mpr he] at hsz0;cases hsz0
         cases hsz1:beq (succ (f9 p.2.ws)) (succ (succ (succ k2)))
         . rw [hsz1] at e
           rw [or_eq_true] at e;have hne1:succ (f9 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw [Nat.beq_eq.mpr he] at hsz1;cases hsz1
           have r:succ (f9 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases e with hb | hu
           . left;exact Nw i j f (succ (succ (succ k2))) (f9 p.2.ws) p.2.ls p.2.pz _ p.2.ws r hb
           . right;exact O2 i j f (a8 false p.2.ws) (succ (succ (succ k2))) (f9 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw [hsz1] at e
           rw [or_eq_true] at e;have n:succ (f9 p.2.ws)=succ (succ (succ k2)):=Nat.beq_eq.mp hsz1
           rcases e with hb | hu
           . left;exact Nv i j f (succ (succ (succ k2))) (f9 p.2.ws) p.2.ls p.2.pz _ p.2.ws n (by simpa [l3] using hb)
           . right;exact O2 i j f (a8 false p.2.ws) (succ (succ (succ k2))) (f9 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw [hsz0] at e
         rw [or_eq_true] at e;have o:f9 p.2.ws=succ (succ (succ k2)):=Nat.beq_eq.mp hsz0
         rcases e with hb | hu
         . left;rw [o];exact Nu i j f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have t:false=ble (succ (f9 p.2.ws)) (succ (succ (succ k2))):=by
            cases hb2:ble (succ (f9 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=Nat.ble_eq.mp hb2;omega
           exact O2 i j f (a8 false p.2.ws) (succ (succ (succ k2))) (f9 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) t p.2.ws [] hu
     . rw [hszT] at e
       obtain ⟨l,e⟩:=f5 e;simp only [hszT,l,↓reduceIte,List.any_map,Function.comp_def];rw [Nat.beq_eq.mp hszT];rw [H2 i j f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
theorem o7 (i target f l e k2:ℕ) (ps:List (Bool×h7))
  (k:ps.all (fun p=>!r8 target p.2.ws)=true)
  (j:(ps.flatMap (k3 i l e (succ (succ k2)))).all
   (fun q=>!i6 i target f l e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!i6 i target f l e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at k j ⊢;intro p hp;have hg:r8 target p.2.ws=false:=by simpa using k p hp
 rw [Bool.not_eq_true']
 cases h:i6 i target f l e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso
   have m:=Nd i target f l e k2 p h;rw [hg,Bool.false_or,List.any_eq_true] at m;obtain ⟨q,hq,n⟩:=m;have hm:q ∈ ps.flatMap (k3 i l e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩
   have:=j q hm
   simp [n] at this
theorem W0 (h target f k e k2:ℕ) (rs:List h7)
  (j:rs.all (fun s=>!r8 target s.ws)=true)
  (i:(rs.flatMap (fun s=>k3 h k e (succ (succ k2)) (true,s))).all
   (fun q=>!i6 h target f k e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!i6 h target f k e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=o7 h target f k e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using j)
  (by simpa [List.flatMap_map,Function.comp] using i)
 simpa [List.all_map,Function.comp] using h1
def e8 (ws:List E):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def u4 (h e f k:ℕ) (l:List E):Bool:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub f (e8 l)) e) e&&beq (a8 (!beq l.length (k+1)) l) h&&(if beq l.length k then p4 h l else true)
end FastEval
section Soundness
def E6 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,a5 x l<=1/\(a5 x l=1->P l)
structure c7 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=p7 pairs w.tt
 hhi:w.hi=p6 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:E6 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:E6 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=l9 lanes.length^^^w.c
lemma l6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c7 M pairs lanes w) :
  E6 w.c lanes.length (fun l=>e9 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q2 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,n2];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Q0 i f;refine ⟨h1,fun he=>(r5 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (h ha)
 . exact Or.inr (e hb)
lemma l8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c7 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,q4,q3];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma l5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c7 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,q4,q3];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma t4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c7 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_xor,q4,q3];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Kd {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c7 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_xor,Nat.testBit_land]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Oj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c7 M pairs lanes a) (hb:c7 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  c7 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,l9 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [p9,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Of]
 . rw [ha.hhi,hb.hhi,Od]
 . refine ⟨q2 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [n2];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Q0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [p9]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨r3 ha.hb.1,fun l hl=>?_⟩
   rw [r6];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=I3 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [p9,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Pf {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c7 M pairs lanes a) (hb:c7 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  c7 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,l9 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q5,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Pd]
 . rw [ha.hhi,hb.hhi,Ol]
 . refine ⟨r3 ha.ha.1,fun l hl=>?_⟩
   rw [r6];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=I3 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q5,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q2 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [n2];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Q0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q5]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,w6 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,w6 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Ok {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (i:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (e:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:c7 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  c7 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub;simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢;revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Og (fun pq h=>(i pq h).1)]
 . rw [ha.hhi,Oe (fun pq h=>(i pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,q4,q3]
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
   dsimp only;rw [D5 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩;have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [D5 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
 . exact ha.hnc
lemma Ln {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E} {pz:ℕ}
  (s:∀ p ∈ lanes,p.1≠0)
  (ha:c7 M pairs lanes a) (hb:c7 M pairs lanes b)
  (i:pz < 64^lanes.length)
  (f:∀ l < lanes.length,32<=a5 pz l)
  (q:∀ l < lanes.length,a5 pz l<=62)
  (m:Bool) :
  (if m then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have j:∀ (w:E),c7 M pairs lanes w->∀ l < lanes.length,¬(a5 w.a l=1/\a5 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩;have v:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact s _ v (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ Y4 (N4 _) (l6 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ Y4 (N4 _) (l6 hb).1;have r:a.c < 64^lanes.length:=(l6 ha).1;have hbc_lt:b.c < 64^lanes.length:=(l6 hb).1
 have hadd:=M4 lanes.length pz (a.c&&&b.c) i (r3 r) (fun l hl=>by
  rw [r6];have:=q l hl;have:=((l6 ha).2 l hl).1;have:=((l6 hb).2 l hl).1
  have:=(I3 (by omega:a5 a.c l<=1) (by omega:a5 b.c l<=1)).1;omega)
 cases m <;> simp only [↓reduceIte,false_eq_true,g7,g8]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have k:d < 64^lanes.length:=q2 (r3 ha.ha.1) (r3 hb.ha.1);have h:zc < 64^lanes.length:=q2 (q2 ha.ha.1 hb.ha.1) (r3 ha.hb.1);have e:∀ l < lanes.length,a5 d l<=1/\a5 d l+a5 (a.c&&&b.c) l=a5 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=j a ha l hl;have h6:=j b hb l hl;have hbit:=Kf h1 h2 h3 h4 h5 h6;have o:a5 a.nc l=1^^^(a5 a.a l|||a5 a.b l):=by
     rw [ha.hnc,ha.hc,D8,C9 _ _ hl,n2]
    have n:a5 b.nc l=1^^^(a5 b.a l|||a5 b.b l):=by
     rw [hb.hnc,hb.hc,D8,C9 _ _ hl,n2]
    have u:a5 a.c l=a5 a.a l|||a5 a.b l:=by rw [ha.hc,n2]
    have t:a5 b.c l=a5 b.a l|||a5 b.b l:=by rw [hb.hc,n2]
    simpa [d,zc,n2,r6,o,n,u,t] using hbit
   have hsub1:=k4 lanes.length pz d i k (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have hsub2:=k4 lanes.length (pz+(a.c&&&b.c)) zc hadd.1 h (fun l hl=>by
    rw [hadd.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact W8 lanes.length _ _ hsub1.1 hsub2.1 (fun l hl=>by
    change a5 (pz - d) l=a5 (pz+(a.c&&&b.c) - zc) l;rw [hsub1.2 l hl,hsub2.2 l hl,hadd.2 l hl]
    have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have k:d < 64^lanes.length:=q2 (r3 ha.hb.1) (r3 hb.hb.1);have h:zc < 64^lanes.length:=q2 (r3 ha.ha.1) (q2 ha.hb.1 hb.hb.1);have e:∀ l < lanes.length,a5 d l<=1/\a5 d l+a5 (a.c&&&b.c) l=a5 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=j a ha l hl;have h6:=j b hb l hl;have hbit:=Ko h1 h2 h3 h4 h5 h6;have o:a5 a.nc l=1^^^(a5 a.a l|||a5 a.b l):=by
     rw [ha.hnc,ha.hc,D8,C9 _ _ hl,n2]
    have n:a5 b.nc l=1^^^(a5 b.a l|||a5 b.b l):=by
     rw [hb.hnc,hb.hc,D8,C9 _ _ hl,n2]
    have u:a5 a.c l=a5 a.a l|||a5 a.b l:=by rw [ha.hc,n2]
    have t:a5 b.c l=a5 b.a l|||a5 b.b l:=by rw [hb.hc,n2]
    simpa [d,zc,n2,r6,o,n,u,t] using hbit
   have hsub1:=k4 lanes.length pz d i k (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have hsub2:=k4 lanes.length (pz+(a.c&&&b.c)) zc hadd.1 h (fun l hl=>by
    rw [hadd.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact W8 lanes.length _ _ hsub1.1 hsub2.1 (fun l hl=>by
    change a5 (pz - d) l=a5 (pz+(a.c&&&b.c) - zc) l;rw [hsub1.2 l hl,hsub2.2 l hl,hadd.2 l hl]
    have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Ih {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c7 M pairs lanes a) (hb:c7 M pairs lanes b) (e:Bool) :
  ∀ l < lanes.length,
   let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a5 (a.c&&&b.c) l<=a5 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,false_eq_true,r6,n2]
 . exact Ix h1 h2 h3 h4
 . exact Ji h1 h2 h3 h4
lemma Oa (M p q a b z:ℕ) (hz:z ∈ d5 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [d5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Oi (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ f1 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [f1,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma A9 (M p q a b z:ℕ) (hz:z ∈ d5 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [d5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Nl (M p q a b z:ℕ) (hz:z ∈ d5 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [d5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma A3 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List E} (f:∀ w ∈ ws,c7 M pairs lanes w)
  (h:h9 (d5 M) (f1 M) target nu zs (ws.map E.tt).toFinset) :
  a8 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [k6,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have i:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Hy (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    i (Oa M pairs[r].1 pairs[r].2) (Oi M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [l5 (f w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d0 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at e;rw [l5 (f w hw)] at e;simp [hr] at e
lemma M9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (f:∀ w ∈ ws,c7 M pairs lanes w)
  (h:h9 (d5 M) (f1 M) target 0 zs (ws.map E.tt).toFinset) :
  a8 false ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [k6,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have i:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩;obtain ⟨t,ht,hd⟩:=Hz (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    i (A9 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l8 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d0 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at e;rw [l8 (f w hw)] at e;simp [hr] at e
lemma y6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List E} (j:(ws.map E.tt).Nodup)
  (i:∀ w ∈ ws,c7 M pairs lanes w)
  (h:h9 (d5 M) (f1 M) target nu zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  a8 false ws=2^pairs.length - 1:=by
 have hcard_le:=m7 h;rw [List.toFinset_card_of_nodup j,List.length_map,hc] at hcard_le;have f:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r;rw [k6,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have l:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩;obtain ⟨t,ht,hd⟩:=M8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    l (A9 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup j,List.length_map,hc,f])
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l8 (i w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d0 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at e;rw [l8 (i w hw)] at e;simp [hr] at e
theorem M1 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),h9 (d5 M) (f1 M) target nu zs s->s.card=zs.length ->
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
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have hpr:=hp _ (List.getElem_mem hr);obtain ⟨w,hw,hd⟩:=M8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (A9 M pairs[r].1 pairs[r].2) q j
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases A9 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases A9 M pairs[r].1 pairs[r].2 a b w hz a2 with h1 | h2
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
                rcases Nl M pairs[r].1 pairs[r].2 a b w hz a1 with h1 | h2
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
    have hpr:=hp _ (List.getElem_mem hr);obtain ⟨w,hw,hd⟩:=M8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (A9 M pairs[r].1 pairs[r].2) q j
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [ag,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma W2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List E) (j:∀ w ∈ ws,c7 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map E.tt).toFinset) (hS:S ⊆ (ws.map E.tt).toFinset) (l:Disjoint R S)
  (t:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  p4 (2^pairs.length - 1) ws=true:=by
 rw [O8,and_eq_true]
 set m60:=2^pairs.length - 1
 set once:=m60^^^f8 ws
 have q:∀ w ∈ ws,land once w.s0≠0->w.tt ∈ R:=by
  intro w hw s;have v:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra hno;push Not at hno
   apply s;apply Nat.eq_of_testBit_eq;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (hno r)
   rw [g7,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=v;rw [Nat.testBit_land,and_eq_true] at e;have hws0:=e.2;rw [l8 (j w hw)] at hws0;split_ifs at hws0 with hr;rw [and_eq_true,Bool.not_eq_true'] at hws0;have h:w.s1.testBit r=true:=by rw [l5 (j w hw)];simp [hr,hws0.1,hws0.2]
  have i:(f8 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hr,decide_true] at ho
   cases hd:(f8 ws).testBit r <;> simp [hd] at ho ⊢
  rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
  . obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
    have hw'_s1:w'.s1.testBit r=true:=by rw [l5 (j w' hw')];simp [hr,f,k]
    have heq:=G8 ws r i w hw w' hw' h hw'_s1;exact heq ▸ hu
  . exfalso
    obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l5 (j w' hw')];simp [hr,f,k]
    have heq:=G8 ws r i w hw w' hw' h hw'_s1;rw [<- heq,hws0.1] at f;cases f
 have p:∀ w ∈ ws,land once w.a0≠0->w.tt ∈ S:=by
  intro w hw s;have v:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra hno;push Not at hno
   apply s;apply Nat.eq_of_testBit_eq;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (hno r)
   rw [g7,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=v;rw [Nat.testBit_land,and_eq_true] at e;have hwa0:=e.2;rw [t4 (j w hw)] at hwa0;split_ifs at hwa0 with hr;rw [and_eq_true,Bool.not_eq_true'] at hwa0;have h:w.s1.testBit r=true:=by rw [l5 (j w hw)];simp [hr,hwa0.1,hwa0.2]
  have i:(f8 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hr,decide_true] at ho
   cases hd:(f8 ws).testBit r <;> simp [hd] at ho ⊢
  rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
  . exfalso
    obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l5 (j w' hw')];simp [hr,f,k]
    have heq:=G8 ws r i w hw w' hw' h hw'_s1;rw [<- heq,hwa0.1] at f;cases f
  . obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
    have hw'_s1:w'.s1.testBit r=true:=by rw [l5 (j w' hw')];simp [hr,f,k]
    have heq:=G8 ws r i w hw w' hw' h hw'_s1;exact heq ▸ hu
 constructor
 . rw [List.all_eq_true];intro w hw
   unfold B4;rw [or_eq_true]
   by_cases h1:land once w.s0=0
   . exact Or.inl (Nat.beq_eq.mpr h1)
   . right;apply Nat.beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp l (q w hw h1) (p w hw h2)
 . rw [Nat.beq_eq];apply Nat.eq_of_testBit_eq;intro r
   rw [Jm,Nat.testBit_two_pow_sub_one]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,List.any_eq_true]
     rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
       refine ⟨w,hw,?_⟩;have m:beq (land once w.a0) 0=true:=Nat.beq_eq.mpr (by
        by_contra s;exact Finset.disjoint_left.mp l hu (p w hw s))
       unfold v6;simp only [m,↓reduceIte]
       by_cases n:beq (land once w.s0) 0=true
       . simp only [n,↓reduceIte];rw [l5 (j w hw)];simp [hr,f,k]
       . simp only [n,false_eq_true,↓reduceIte];rw [l8 (j w hw)];simp [hr,f,k]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
       refine ⟨w,hw,?_⟩;have n:beq (land once w.s0) 0=true:=Nat.beq_eq.mpr (by
        by_contra s;exact Finset.disjoint_right.mp l hu (q w hw s))
       unfold v6;simp only [n,↓reduceIte]
       by_cases m:beq (land once w.a0) 0=true
       . simp only [m,↓reduceIte];rw [l5 (j w hw)];simp [hr,f,k]
       . simp only [m,false_eq_true,↓reduceIte];rw [t4 (j w hw)];simp [hr,f,k]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(v6 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,o⟩:=List.any_eq_true.mp ha
       unfold v6 at o;split_ifs at o
       . rw [l5 (j w hw)] at o;simp [hr] at o
       . rw [t4 (j w hw)] at o;simp [hr] at o
       . rw [l8 (j w hw)] at o;simp [hr] at o
lemma M5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List E} (j:(ws.map E.tt).Nodup)
  (i:∀ w ∈ ws,c7 M pairs lanes w)
  (h:h9 (d5 M) (f1 M) target nu zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  p4 (2^pairs.length - 1) ws=true:=by
 have hcard_le:=m7 h;rw [List.toFinset_card_of_nodup j,List.length_map,hc] at hcard_le
 by_cases htight:zs.length+1=k
 . have hcut0:=y6 hp j i h (Nat.le_refl _) (by omega)
   refine W2 ws i (ws.map E.tt).toFinset ∅ (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have hbit:=congrArg (fun x=>x.testBit r) hcut0;rw [k6,Nat.testBit_two_pow_sub_one] at hbit
   simp only [hr,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,e⟩:=hbit;change w.s0.testBit r=true at e;rw [l8 (i w hw)] at e;simp only [hr,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at e
   exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have l:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,f,m⟩ :=
    M1 hp zs nu (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup j,List.length_map,hc,l])
   exact W2 ws i R S hR hS f m
lemma Jn {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw:E} {r:List E} (v:((nw::r).map E.tt).Nodup)
  (t:∀ w ∈ nw::r,c7 M pairs lanes w)
  (h:h9 (d5 M) (f1 M) target nu zs ((nw::r).map E.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (a8 true r) nw.s0) (2^pairs.length - 1) ||
   beq (lor (a8 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have hcard_le:=m7 h;rw [List.toFinset_card_of_nodup v,List.length_map,hc] at hcard_le;have n:∃ R S:Finset ℕ,R ⊆ ((nw::r).map E.tt).toFinset/\S ⊆ ((nw::r).map E.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have hcut0:=y6 hp v t h (Nat.le_refl _) (by omega)
    refine ⟨((nw::r).map E.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have hbit:=congrArg (fun x=>x.testBit i) hcut0;rw [k6,Nat.testBit_two_pow_sub_one] at hbit
    simp only [hi,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,j⟩:=hbit;change w.s0.testBit i=true at j;rw [l8 (t w hw)] at j;simp only [hi,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at j
    exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),j.1,j.2⟩
  . exact M1 hp zs nu _ h (by rw [List.toFinset_card_of_nodup v,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,s,q⟩:=n;have hwf_nw:=t nw (by simp)
 have e:∀ w ∈ r,c7 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have p:∀ i,pairs.length<=i->(a8 true r).testBit i=false:=fun i hi=>by
  rw [k6];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l5 (e w hw)];simp [show ¬ i < pairs.length by omega]
 rw [or_eq_true,Nat.beq_eq,Nat.beq_eq]
 by_cases o:nw.tt ∈ R
 . left;apply Nat.eq_of_testBit_eq;intro i
   rw [g8,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,or_eq_true]
     rcases q i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
       rcases mem_cons.mp hw with rfl | f
       . right;rw [l8 hwf_nw];simp [hi,m,l]
       . left;rw [k6,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l5 (e w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
       rcases mem_cons.mp hw with rfl | f
       . exact absurd hu (Finset.disjoint_left.mp s o)
       . left;rw [k6,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l5 (e w f)];simp [hi,m,l]
   . simp only [hi,decide_false,p i (Nat.le_of_not_lt hi),Bool.false_or]
     rw [l8 hwf_nw];simp [hi]
 . right;apply Nat.eq_of_testBit_eq;intro i
   rw [g8,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,or_eq_true]
     rcases q i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
       rcases mem_cons.mp hw with rfl | f
       . exact absurd hu o
       . left;rw [k6,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l5 (e w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
       rcases mem_cons.mp hw with rfl | f
       . right;rw [t4 hwf_nw];simp [hi,m,l]
       . left;rw [k6,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l5 (e w f)];simp [hi,m,l]
   . simp only [hi,decide_false,p i (Nat.le_of_not_lt hi),Bool.false_or]
     rw [t4 hwf_nw];simp [hi]
lemma X8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw kw:E} {r:List E} (v:((nw::kw::r).map E.tt).Nodup)
  (q:∀ w ∈ nw::kw::r,c7 M pairs lanes w)
  (h:h9 (d5 M) (f1 M) target nu zs ((nw::kw::r).map E.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  y0 (2^pairs.length - 1) (a8 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have hcard_le:=m7 h;rw [List.toFinset_card_of_nodup v,List.length_map,hc] at hcard_le;have o:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map E.tt).toFinset/\S ⊆ ((nw::kw::r).map E.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have hcut0:=y6 hp v q h (Nat.le_refl _) (by omega)
    refine ⟨((nw::kw::r).map E.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have hbit:=congrArg (fun x=>x.testBit i) hcut0;rw [k6,Nat.testBit_two_pow_sub_one] at hbit
    simp only [hi,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,j⟩:=hbit;change w.s0.testBit i=true at j;rw [l8 (q w hw)] at j;simp only [hi,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at j
    exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),j.1,j.2⟩
  . exact M1 hp zs nu _ h (by rw [List.toFinset_card_of_nodup v,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,f,z⟩:=o;have hwf_nw:=q nw (by simp)
 have hwf_kw:=q kw (by simp)
 have l:∀ w ∈ r,c7 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have y:∀ i,pairs.length<=i->(a8 true r).testBit i=false:=fun i hi=>by
  rw [k6];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l5 (l w hw)];simp [show ¬ i < pairs.length by omega]
 have e:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (a8 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 a1 a2 aa ab;apply Nat.eq_of_testBit_eq;intro i;rw [g8,g8,Nat.testBit_lor,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,or_eq_true]
    rcases z i hi with ⟨u,hu,n,m⟩ | ⟨u,hu,n,m⟩
    . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
      rcases mem_cons.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (a2 rfl)
        . left;right;simp only [↓reduceIte,false_eq_true];rw [l8 hwf_nw];simp [hi,n,m]
      . rcases mem_cons.mp hw' with rfl | p
        . cases b2;· exact absurd hu (ab rfl)
          . right;simp only [↓reduceIte,false_eq_true];rw [l8 hwf_kw];simp [hi,n,m]
        . left;left;rw [k6,List.any_eq_true];refine ⟨w,p,?_⟩
          change w.s1.testBit i=true;rw [l5 (l w p)];simp [hi,n,m]
    . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
      rcases mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,false_eq_true];rw [t4 hwf_nw];simp [hi,n,m]
        . exact absurd hu (a1 rfl)
      . rcases mem_cons.mp hw' with rfl | p
        . cases b2;· right;simp only [↓reduceIte,false_eq_true];rw [t4 hwf_kw];simp [hi,n,m]
          . exact absurd hu (aa rfl)
        . left;left;rw [k6,List.any_eq_true];refine ⟨w,p,?_⟩
          change w.s1.testBit i=true;rw [l5 (l w p)];simp [hi,n,m]
  . simp only [hi,decide_false,y i (Nat.le_of_not_lt hi),Bool.false_or]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,false_eq_true]
    . rw [t4 hwf_nw,t4 hwf_kw];simp [hi]
    . rw [t4 hwf_nw,l8 hwf_kw];simp [hi]
    . rw [l8 hwf_nw,t4 hwf_kw];simp [hi]
    . rw [l8 hwf_nw,l8 hwf_kw];simp [hi]
 unfold y0;simp only [a7,c6,or_eq_true,Nat.beq_eq]
 by_cases s:nw.tt ∈ R <;> by_cases t:kw.tt ∈ R
 . left;exact e true true (fun _=>Finset.disjoint_left.mp f s) (by simp) (fun _=>Finset.disjoint_left.mp f t) (by simp)
 . right;left;exact e true false (fun _=>Finset.disjoint_left.mp f s) (by simp) (by simp) (fun _=>t)
 . right;right;left;exact e false true (by simp) (fun _=>s) (fun _=>Finset.disjoint_left.mp f t) (by simp)
 . right;right;right;exact e false false (by simp) (fun _=>s) (by simp) (fun _=>t)
lemma N0 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (j:(ws.map E.tt).Nodup)
  (h:h9 (d5 M) (f1 M) target nb.toNat zs (ws.map E.tt).toFinset) (t:zs.length<=1) :
  t0 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=G7 j h;simp [t0,c6,ha]
 | cons z zs =>
  have p:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [length_cons] at t;omega)
  subst p
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,v,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,rest,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z rest={target} at f
    have k:z ∉ rest:=fun hm=>i (hs ▸ Finset.mem_union_right _ hm);have m:rest=∅:=by
     have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem k,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=target:=Finset.singleton_injective (by simpa using f)
    subst l;have hs':(ws.map E.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup j,hs',Finset.card_pair v]
    match ws,o,hs' with
    | [x,y],_,hs' =>
     have e:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have q:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=e ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=e ▸ by simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy;have r:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp j).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [d5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [t0,c6,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only [t0,c6,or_eq_true,Nat.beq_eq,g7];left;rw [h1,h2,Nat.and_comm,<- he]
       . simp only [t0,c6,or_eq_true,Nat.beq_eq,g8];right;rw [h1,h2,Nat.or_comm,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z rest={target} at f;have k:z ∉ rest:=fun hm=>i (hs ▸ Finset.mem_union_right _ hm);have m:rest=∅:=by
      have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem k,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=target:=Finset.singleton_injective (by simpa using f)
     subst l;have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=G7 j hs';simp only [f1,Finset.mem_filter,Finset.mem_singleton] at hz;have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [<- Nat.xor_assoc] using this.symm
     simp [t0,c6,hx,u]
lemma X1 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (bg:(ws.map E.tt).Nodup) (ap:∀ w ∈ ws,w.tt&&&M=w.tt) (bf:target≠0) (be:target≠M)
  (h:h9 (d5 M) (f1 M) target nb.toNat zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  v7 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha;simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_xor] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length<=1
 . have hr1:=N0 bg h h1
   cases ws with
   | nil=>simp [t0] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [v7,t0] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [t0,c6,or_eq_true,Nat.beq_eq] at hr1;simp only [v7,a7,c6,or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [t0] at hr1
 . have an:zs.length=2:=by omega
   have hcard_ws:=m7 h;rw [List.toFinset_card_of_nodup bg,List.length_map,an] at hcard_ws
   match zs,an with
   | [z1,z2],_ =>
    have bm:∃ isU1 isU2 s1 i3,
      isU1.toNat+isU2.toNat<=nb.toNat /\
      p0 (d5 M) (f1 M) isU1 (ws.map E.tt).toFinset z1 s1 /\
      p0 (d5 M) (f1 M) isU2 s1 z2 i3/\i3={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨i3,⟨ao,ah⟩ | ⟨bo,ao,ah⟩⟩⟩ | ⟨bp,hs1,⟨i3,⟨ao,ah⟩ | ⟨bo,ao,ah⟩⟩⟩⟩
     . exact ⟨false,false,s1,i3,by simp,hs1,ao,ah⟩
     . exact ⟨false,true,s1,i3,by simp;omega,hs1,ao,ah⟩
     . exact ⟨true,false,s1,i3,by simp;omega,hs1,ao,ah⟩
     . exact ⟨true,true,s1,i3,by cases nb <;> simp at bp bo,hs1,ao,ah⟩
    obtain ⟨isU1,isU2,s1,i3,a2,⟨A1,rest1,s,b2,hs0,rfl⟩,⟨A2,rest2,o,b1,hs1,rfl⟩,ah⟩:=bm;have bk:z2 ∉ rest2:=fun hm=>b1 (hs1 ▸ Finset.mem_union_right _ hm);have bl:rest2=∅:=by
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
       simp only [d5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m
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
       simp only [d5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at ag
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
       obtain ⟨w,hw,ab⟩:=a1;simp only [d5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m;have al:target=z1&&&w\/target=z1|||w:=by
        rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m.1
        . rcases m.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [v7,a7,c6,or_eq_true,Nat.beq_eq,g7,g8]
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
        simp only [v7,a7,c6,or_eq_true,Nat.beq_eq,g7,g8,q1]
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
        obtain ⟨w,hw,ab⟩:=a1;simp only [d5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m;have al:target=z1&&&w\/target=z1|||w:=by
         rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact m.1
         . rcases m.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [v7,a7,c6,or_eq_true,Nat.beq_eq,g7,g8,q1]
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
       simp only [d5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at ag m;have al:target=z1&&&c\/target=z1|||c:=by
        rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m.1
        . rcases m.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [v7,a7,c6,or_eq_true,Nat.beq_eq,g7,g8];have bh:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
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
def g0 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a5 w.c l).sum
lemma Io {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (f:(ws.map E.tt).Nodup) (h:∀ w ∈ ws,c7 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  g0 ws l<=((ws.map E.tt).toFinset.filter (fun t=>e9 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [g0]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp f;have hwf_w:=h w (by simp)
  have e:∀ x ∈ rest,c7 M pairs lanes x:=fun x hx=>h x (List.mem_cons_of_mem _ hx);have iht:=ih hnd'.2 e;have ⟨hc1,j⟩:=(l6 hwf_w).2 l hl;simp only [g0,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have i:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>e9 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:e9 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem i];unfold g0 at iht;omega
  . have k:a5 w.c l=0:=by
     by_contra hne;exact hf (j (by omega))
    simp only [hf,k,Nat.zero_add];exact iht
def p3 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a5 pz l<=62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu<=1 /\
   l4 (d5 M_l) (f1 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,i7 M_l av (w.tt&&&M_l)) /\
   a5 pz l+lb_l+g0 ws l=32+u+k
lemma Iy {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k e nu2 pz:ℕ} {ws:List E}
  (h:p3 avM_fn lanes k nu2 pz ws) (hle:e<=nu2) :
  p3 avM_fn lanes k e pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,f⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,f⟩
lemma A4 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (q:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j0 (d5 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List E}
  (a1:(ws.map E.tt).Nodup) (v:∀ w ∈ ws,c7 M pairs lanes w)
  (i:p3 avM_fn lanes k nu pz ws)
  (y:h9 (d5 M) (f1 M) target nu zs (ws.map E.tt).toFinset) (hle:zs.length<=k) :
  pz&&&e7 lanes.length=e7 lanes.length:=by
 rw [r4 lanes.length pz i.1];intro l hl;have r:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨e,n,j,hlb1,z⟩:=q _ r;obtain ⟨_,u,un,av,x,o,f,heq⟩:=i.2 l hl;have h:∀ t ∈ (ws.map E.tt).toFinset,i7 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);exact f w hw
 obtain ⟨m,hm_le,s⟩:=V1 e n j zs nu (ws.map E.tt).toFinset av y h;have hb_all:=X7 o s;have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact z (H6 hb_all (by omega) x)
 have hfc:=Io a1 v hl;omega
lemma Ik {j m i:ℕ} {d:Bool} {e sz ls pz:ℕ} {ws l:List E} {a b:E} :
  ∀ (l1 k:List E) (accCut:ℕ) (f:List E) (c:h7),
   (c ∈ i8 j m i d e sz ls pz ws a b (d0 d a) (d0 d b)
      (lor accCut (a8 d l1)) (g1 l (l1.reverse++k) f) f false \/
    c ∈ i8 j m i d e sz ls pz ws a b (d0 d a) (d0 d b)
      (lor accCut (a8 d l1)) (g1 l (l1.reverse++k) f) f true) ->
   c ∈ i9 j m i d e sz ls pz ws a (d0 d a) l (l1++(b::f)) k accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro k accCut f c hc;simp only [List.nil_append,i9,mem_append,List.reverse_nil,x4,g8,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro k accCut f c hc;simp only [List.cons_append,i9,mem_append];right;apply ih (y::k) (lor accCut (d0 d y)) f c;simpa [List.reverse_cons,List.append_assoc,m4,g8,Nat.or_assoc] using hc
lemma Il {i k h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 j:List E) (accCut:ℕ) (l1 e:List E) (c:h7),
   (c ∈ i8 i k h d f sz ls pz ws a b (d0 d a) (d0 d b)
      (lor (lor accCut (a8 d l0)) (a8 d l1)) (g1 (l0.reverse++j) l1.reverse e) e false \/
    c ∈ i8 i k h d f sz ls pz ws a b (d0 d a) (d0 d b)
      (lor (lor accCut (a8 d l0)) (a8 d l1)) (g1 (l0.reverse++j) l1.reverse e) e true) ->
   c ∈ h8 i k h d f sz ls pz ws (l0++(a::(l1++(b::e)))) j accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro j accCut l1 e c hc;simp only [List.nil_append,h8,mem_append,List.reverse_nil,x4,g8,Nat.or_zero] at hc ⊢;left;exact Ik l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro j accCut l1 e c hc;simp only [List.cons_append,h8,mem_append];right;apply ih (y::j) (lor accCut (d0 d y)) l1 e c;simpa [List.reverse_cons,List.append_assoc,m4,g8,Nat.or_assoc] using hc
lemma Js {j k h:ℕ} {e sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 i:List E) (accCut:ℕ) (f:List E) (c:h7),
   c ∈ A7 j k h e sz ls pz ws a (lor accCut (a8 false l0)) ((l0.reverse++i).reverse++f) f ->
   c ∈ t1 j k h e sz ls pz ws (l0++(a::f)) i accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro i accCut f c hc;simp only [List.nil_append,t1,mem_append,List.reverse_nil,x4,g8,Nat.or_zero] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro i accCut f c hc;simp only [List.cons_append,t1,mem_append];right;apply ih (y::i) (lor accCut y.s0) f c;simpa [List.reverse_cons,List.append_assoc,m4,d0,g8,Nat.or_assoc] using hc
lemma Y5 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):g0 l1 l=g0 l2 l :=
 (hp.map _).sum_eq
lemma Hx {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List E} {a b nw:E} (j:Bool)
  (i:c7 M pairs lanes a) (m:c7 M pairs lanes b)
  (p:nw.tt=if j then a.tt|||b.tt else a.tt&&&b.tt)
  (ab:nw.c=(if j then a.a&&&b.a else a.a|||b.a)|||(if j then a.b|||b.b else a.b&&&b.b))
  (ak:nw.tt ∈ d5 M a.tt b.tt)
  (s:ws.Perm (a::b::r))
  (ad:p3 avM_fn lanes (k+1) nu pz ws)
  (ah:∀ l < lanes.length,32<=a5 pz l)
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
  p3 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a5 pz0 l<=62 /\
   a5 pz0 l+a5 nw.c l=a5 pz l+a5 (a.c&&&b.c) l):=by
 have hac_bl:=l6 i;have hbc_bl:=l6 m;have af:a.c&&&b.c < 64^lanes.length:=r3 hac_bl.1;have aj:nw.c < 64^lanes.length:=by
  rw [ab];cases j <;> simp only [↓reduceIte,false_eq_true]
  . exact q2 (q2 i.ha.1 m.ha.1) (r3 i.hb.1)
  . exact q2 (r3 i.ha.1) (q2 i.hb.1 m.hb.1)
 have t:∀ l < lanes.length,a5 nw.c l<=1:=by
  intro l hl;rw [ab];have h1:=(i.ha.2 l hl).1;have h2:=(i.hb.2 l hl).1;have h3:=(m.ha.2 l hl).1;have h4:=(m.hb.2 l hl).1
  cases j <;> simp only [↓reduceIte,false_eq_true,r6,n2]
  . exact Jx h1 h2 h3 h4
  . exact Ke h1 h2 h3 h4
 have ac:∀ l < lanes.length,a5 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [r6];have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1;exact (I3 h1 h2).1
 have hadd:=M4 lanes.length pz (a.c&&&b.c) ad.1 af (fun l hl=>by
  have:=(ad.2 l hl).1;have:=ac l hl;omega)
 have hsub0:=k4 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 aj (fun l hl=>by
  rw [hadd.2 l hl];have:=ah l hl;have:=t l hl;omega)
 have hcl:=Ih i m j;have e:∀ l < lanes.length,a5 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=a5 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a5 ((pz+(a.c&&&b.c)) - nw.c) l+a5 nw.c l=a5 pz l+a5 (a.c&&&b.c) l:=by
  intro l hl;rw [hsub0.2 l hl,hadd.2 l hl];have h62:=(ad.2 l hl).1;have h32:=ah l hl;have hcz:=t l hl;have hle_cz:a5 (a.c&&&b.c) l<=a5 nw.c l:=by rw [ab];exact hcl l hl
  omega
 have h:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu<=1 /\
    l4 (d5 M_l) (f1 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),i7 M_l av' (w.tt&&&M_l)) /\
    a5 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g0 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,v,aa,f,ag⟩:=ad.2 l hl;have o:a ∈ ws:=s.mem_iff.mpr (by simp)
  have n:b ∈ ws:=s.mem_iff.mpr (by simp)
  have a2:∀ x ∈ r,x ∈ ws:=fun x hx=>s.mem_iff.mpr (by simp [hx])
  have hsum_ws:g0 ws l=a5 a.c l+a5 b.c l+g0 r l:=by
   rw [Y5 s l];simp only [g0,List.map_cons,List.sum_cons];omega
  have hsum_nwr:g0 (nw::r) l=a5 nw.c l+g0 r l:=by
   simp only [g0,List.map_cons,List.sum_cons]
  have ⟨_,_,ae⟩:=e l hl;have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases q:a5 a.c l=0/\a5 b.c l=0
  . rcases W5 av (f a o) (f b n) ak with a1 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,v,W1 aa,?_,?_⟩
      . intro w hw;simp only [mem_cons] at hw
        rcases hw with rfl | am | al | ao
        . exact a1
        . rw [am];exact f a o
        . rw [al];exact f b n
        . exact f w (a2 w ao)
      . have aq:a5 (a.c&&&b.c) l=0:=by rw [r6,q.1,q.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,v,W3 aa ha' hb' hab' hz',?_,?_⟩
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
      . have aq:a5 (a.c&&&b.c) l=0:=by rw [r6,q.1,q.2];rfl
        omega
  . have ap:a5 a.c l=1\/a5 b.c l=1:=by omega
    have a1:i7 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases ap with hca | hcb
     . rcases (r5 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [p];cases j <;> simp only [↓reduceIte,false_eq_true]
         . rw [p9,h0];left;simp
         . rw [q5,h0,Nat.zero_or];exact f b n
       . rw [p];cases j <;> simp only [↓reduceIte,false_eq_true]
         . rw [p9,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact f b n
         . rw [q5,h1,Nat.or_comm,w6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (r5 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [p];cases j <;> simp only [↓reduceIte,false_eq_true]
         . rw [p9,h0];left;simp
         . rw [q5,h0,Nat.or_zero];exact f a o
       . rw [p];cases j <;> simp only [↓reduceIte,false_eq_true]
         . rw [p9,h1,Nat.and_assoc,Nat.and_self];exact f a o
         . rw [q5,h1,w6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,v,aa,?_,?_⟩
    . intro w hw;simp only [mem_cons] at hw
      rcases hw with rfl | am | al | ao
      . exact a1
      . rw [am];exact f a o
      . rw [al];exact f b n
      . exact f w (a2 w ao)
    . have hrel:=(Jw hca1 hcb1).2 ap
      rw [r6] at ae;omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases z <;> cases y
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=k4 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hcb:=(hbc_bl.2 l hl).1;rw [hsb.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),?_⟩
   have an:g0 (nw::b::r) l=a5 b.c l+g0 (nw::r) l:=by
    simp only [g0,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [an];omega
 . have hsa:=k4 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hca:=(hac_bl.2 l hl).1;rw [hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),?_⟩
   have an:g0 (nw::a::r) l=a5 a.c l+g0 (nw::r) l:=by
    simp only [g0,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [an];omega
 . have hsa:=k4 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=k4 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1;rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have an:g0 (nw::a::b::r) l=a5 a.c l+a5 b.c l+g0 (nw::r) l:=by
    simp only [g0,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [an];omega
lemma Ic {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (t:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (aa:c7 M pairs lanes a)
  (y:nw.tt=M^^^a.tt) (ab:nw.c=a.c)
  (v:nw.tt ∈ f1 M a.tt)
  (s:ws.Perm (a::r))
  (j:p3 avM_fn lanes (k+1) 1 pz ws)
  (h:∀ l < lanes.length,32<=a5 pz l)
  (m:Bool) :
  let pz0:=pz - a.c
  let pz':=if m then pz0 - a.c else pz0
  let cws:=if m then nw::a::r else nw::r
  p3 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a5 pz0 l<=62/\a5 pz0 l=a5 pz l - a5 a.c l):=by
 have hac_bl:=l6 aa;have hsub0:=k4 lanes.length pz a.c j.1 hac_bl.1 (fun l hl=>by
  have:=h l hl;have:=(hac_bl.2 l hl).1;omega)
 have f:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0<=1 /\
    l4 (d5 M_l) (f1 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),i7 M_l av' (w.tt&&&M_l)) /\
    a5 (pz - a.c) l+lb_l+g0 (nw::r) l=32+u'+k:=by
  intro l hl;have a2:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,ac,q,e,ad⟩:=j.2 l hl;have i:a ∈ ws:=s.mem_iff.mpr (by simp)
  have o:∀ x ∈ r,x ∈ ws:=fun x hx=>s.mem_iff.mpr (by simp [hx])
  have hsum_ws:g0 ws l=a5 a.c l+g0 r l:=by
   rw [Y5 s l];simp only [g0,List.map_cons,List.sum_cons]
  have hsum_nwr:g0 (nw::r) l=a5 a.c l+g0 r l:=by
   simp only [g0,List.map_cons,List.sum_cons,ab]
  have hca1:=(hac_bl.2 l hl).1;have h32:=h l hl;rw [hsub0.2 l hl]
  by_cases hca0:a5 a.c l=0
  . rcases W6 (t _ a2) av (e a i) v with n | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,W1 q,?_,by omega⟩
      intro w hw;simp only [mem_cons] at hw
      rcases hw with rfl | z | a1
      . exact n
      . rw [z];exact e a i
      . exact e w (o w a1)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,W4 q ha' hz',?_,by omega⟩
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
  . have hca1':a5 a.c l=1:=by omega
    have n:i7 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [y,D5 (t _ a2)]
     rcases (r5 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
 . have hsa:=k4 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=h l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=f l hl;have h62:=(j.2 l hl).1;have h32:=h l hl;have hca:=(hac_bl.2 l hl).1;rw [hsa.2 l hl,hsub0.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g0 (nw::a::r) l=a5 a.c l+g0 (nw::r) l:=by
    simp only [g0,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq';omega
theorem M7 {M:ℕ} {pairs lanes:List (ℕ×ℕ)}
  (i f sz ls pz:ℕ) (e:Bool) (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (a2:∀ w ∈ ws,c7 M pairs lanes w)
  (aa:sz<=f) (ad:e=ble (succ sz) f) :
  ∀ p l,
   ws=l.reverse++p ->
   (t1 M (2^pairs.length - 1) i f sz ls pz ws p l (X l)).any (fun s=>m s.ls s.pz s.ws)=true ->
    z5 M (2^pairs.length - 1) i (X ws) ls pz e m ws p l=true:=by
 have t:ble sz f=true:=Nat.ble_eq.mpr aa;intro p;induction p with
 | nil=>intro _ _ h;cases h
 | cons a post ih =>
  intro l y h;simp only [t1,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (z5 M (2^pairs.length - 1) i (X ws) ls pz e m ws post (a::l)) true _=true;rw [c6,or_eq_true]
  rcases h with h1 | h2
  . left
    unfold A7 at h1
    cases hp':x8 ls a.tt (xor M a.tt)
    . simp only [hp',Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only [hp',hg',Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h1
    cases hf':q7 M (xor M a.tt) ws
    . simp only [hp',hg',hf',Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h1
    simp only [hp',hg',hf',Bool.not_true,false_eq_true,↓reduceIte,any_append,j7,List.any_cons,any_nil,Bool.or_false,t,Bool.true_and,<- ad,l3,or_eq_true] at h1;simp only [Q3,a7,c8,n4,j3,c6,l3]
    have n:beq (lor (a8 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have u:a ∈ ws:=y ▸ by simp
     have hwf_a:=a2 a u;have ab:∀ r,pairs.length<=r->(a8 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [Nat.testBit_lor,k6,l5 hwf_a];have h1:ws.any (fun w=>(d0 false w).testBit r)=false:=by
       simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [l8 (a2 w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have k:∀ (x:ℕ),lor (lor (a8 false l) (a8 false post)) a.a0=x ->
       (x=2^pairs.length - 1\/lor x a.s0=2^pairs.length - 1) ->
       lor (a8 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx v;apply Nat.eq_of_testBit_eq;intro r;rw [g8,Nat.testBit_two_pow_sub_one]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have q:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw [Nat.testBit_lor,Nat.testBit_two_pow_sub_one];simp [hr]
         . rw [<- g8,v,Nat.testBit_two_pow_sub_one];simp [hr]
        rw [<- hx] at q;have o:a8 false ws|||a.s1=((a8 false l|||a8 false post)|||a.a0)|||a.s0:=by
         rw [y,w7,N9,m4,<- Kd hwf_a];apply Nat.eq_of_testBit_eq;intro j;simp only [Nat.testBit_lor,d0,c8]
         cases (a8 false l).testBit j <;> cases (a8 false post).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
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
    have a1:X (a::l)=lor (X l) a.s0:=by
     change a.s0|||X l=X l|||a.s0;exact Nat.or_comm _ _
    rw [<- a1] at h2;exact ih (a::l) (by simpa [List.reverse_cons,List.append_assoc] using y) h2
lemma G4 {L pz δ c:ℕ}
  (k:pz < 64^L) (h:∀ l < L,32<=a5 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,a5 δ l<=1)
  (i:c < 64^L) (j:∀ l < L,a5 c l<=1)
  (h1:beq (land (sub pz δ) (e7 L)) (e7 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (e7 L)) (e7 L)=true) :
  beq (land (sub pz c) (e7 L)) (e7 L)=true:=by
 have hsub1:=k4 L pz δ k hδ_lt (fun l hl=>by have:=h l hl;have:=hδ_le l hl;omega)
 have f:∀ l < L,32<=a5 (pz - δ) l :=
  (r4 L (pz - δ) hsub1.1).mp (by simpa [g7,Nat.beq_eq] using h1)
 have hsub2:=k4 L (pz - δ) c hsub1.1 i (fun l hl=>by have:=f l hl;have:=j l hl;omega)
 have e:∀ l < L,32<=a5 (pz - δ - c) l :=
  (r4 L (pz - δ - c) hsub2.1).mp (by simpa [g7,Nat.beq_eq] using h2)
 have hsubc:=k4 L pz c k i (fun l hl=>by have:=h l hl;have:=j l hl;omega)
 exact Nat.beq_eq.mpr ((r4 L (pz - c) hsubc.1).mpr fun l hl=>by
  have hA:=hsub1.2 l hl;have hB:=hsub2.2 l hl;have hC:=hsubc.2 l hl;have hG:=e l hl;omega)
lemma W7 {L x1 y1 x2 y2:ℕ}
  (j:x1 < 64^L/\∀ l < L,a5 x1 l<=1)
  (h:y1 < 64^L/\∀ l < L,a5 y1 l<=1)
  (i:x2 < 64^L/\∀ l < L,a5 x2 l<=1)
  (f:y2 < 64^L/\∀ l < L,a5 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,a5 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have e:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have k:(64:ℕ)^L=2^(6*L):=by rw [Nat.pow_mul]
  rw [k] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(e x1 y1 j.1 h.1).1;have h2:=(e x2 y2 i.1 f.1).1;refine ⟨(e _ _ h1 h2).2,fun l hl=>?_⟩;simp only [g8,g7,n2,r6];have a1:=j.2 l hl;have b1:=h.2 l hl;have a2:=i.2 l hl;have b2:=f.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p <;> interval_cases q <;> interval_cases r <;> interval_cases s <;> decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma I2 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {w:E} (hw:c7 M pairs lanes w) :
  w.nc < 64^lanes.length/\∀ l < lanes.length,a5 w.nc l<=1:=by
 have hc:=l6 hw;have h1:l9 lanes.length < 64^lanes.length:=N4 lanes.length;have e:(64:ℕ)^lanes.length=2^(6*lanes.length):=by rw [Nat.pow_mul]
 rw [hw.hnc];refine ⟨by rw [e];exact Nat.xor_lt_two_pow (e ▸ h1) (e ▸ hc.1),fun l hl=>?_⟩
 rw [D8,C9 lanes.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases a5 w.c l <;> decide
lemma V7 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List E} {a b:E} (e:Bool)
  (i:∀ w ∈ ws,c7 M pairs lanes w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (X ws) (land (if e then lor a.lo b.lo else land a.lo b.lo)
   (xor (if e then lor a.lo b.lo else land a.lo b.lo)
        (if e then lor a.hi b.hi else land a.hi b.hi)))=2^pairs.length - 1) :
  X ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;have ha':=i a ha;have hb':=i b hb;have hws_r:=congrArg (fun x=>x.testBit r) h;rw [g8,g7,q1,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_xor] at hws_r;rw [<- hws_r]
 cases hb_ws:(X ws).testBit r
 . simp only [Bool.false_or]
   have k:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r <;> simp_all
    have f:(X ws).testBit r=true:=by
     rw [l3,k6,List.any_eq_true];exact ⟨a,ha,ht⟩
    rw [f] at hb_ws;cases hb_ws
   have j:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r <;> simp_all
    have f:(X ws).testBit r=true:=by
     rw [l3,k6,List.any_eq_true];exact ⟨b,hb,ht⟩
    rw [f] at hb_ws;cases hb_ws
   rw [ha'.hs0,ha'.hs1,Nat.testBit_land,Nat.testBit_xor] at k;rw [hb'.hs0,hb'.hs1,Nat.testBit_land,Nat.testBit_xor] at j
   cases e <;> simp only [false_eq_true,↓reduceIte,g7,g8,Nat.testBit_land,Nat.testBit_lor] <;>
   cases hal:a.lo.testBit r <;> cases hah:a.hi.testBit r <;> cases hbl:b.lo.testBit r <;> cases hbh:b.hi.testBit r <;> simp_all
 . simp
theorem Kb {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (e sz ls pz:ℕ)
  (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (al:(ws.map E.tt).Nodup) (aj:∀ w ∈ ws,c7 M pairs lanes w)
  (n:pz < 64^lanes.length) (q:∀ l < lanes.length,32<=a5 pz l)
  (ak:succ sz=e) :
  (h8 M (2^pairs.length - 1) (e7 lanes.length) true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   B6 M (2^pairs.length - 1) (e7 lanes.length) (shiftRight (e7 lanes.length) 5) (X ws) ls pz m ws (f0 pz (e7 lanes.length) ws)=true:=by
 let guard:=e7 lanes.length
 let m60:=2^pairs.length - 1
 have af:ble (sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1<=e;omega)
 have ae:ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have ad:ble (succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have ai:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have ah:beq (succ sz) e=true:=Nat.beq_eq.mpr ak;have ag:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have y:∀ (r:Bool) a b i j f,
   ws=i.reverse++a::(j.reverse++b::f) ->
   (i8 M m60 guard true e sz ls pz ws a b a.s1 b.s1 (lor (Y i) (Y j)) (g1 i j f) f r).any (fun s=>m s.ls s.pz s.ws)=true ->
   g6 ls a.tt b.tt (if r then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if r then o9 M m60 guard (shiftRight guard 5) pz (beq (X ws) m60) m ws
    a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard)
    (lor (Y i) (Y j)) (Y f) i j (f0 pz guard f) (lor a.tt b.tt)
    else o8 m60 guard (shiftRight guard 5) pz (beq (X ws) m60) m ws
    a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard)
    (lor (Y i) (Y j)) (Y f) i j (f0 pz guard f) (land a.tt b.tt))=true:=by
  intro r a b i j f v h;have u:a ∈ ws:=v ▸ by simp
  have t:b ∈ ws:=v ▸ by simp
  have hwf_a:=aj a u;have hwf_b:=aj b t;have p:a.c < 64^lanes.length/\∀ l < lanes.length,a5 a.c l<=1 :=
   ⟨(l6 hwf_a).1,fun l hl=>((l6 hwf_a).2 l hl).1⟩
  have o:b.c < 64^lanes.length/\∀ l < lanes.length,a5 b.c l<=1 :=
   ⟨(l6 hwf_b).1,fun l hl=>((l6 hwf_b).2 l hl).1⟩
  have hδ_and:=W7
   ⟨hwf_a.ha.1,fun l hl=>(hwf_a.ha.2 l hl).1⟩ (I2 hwf_b)
   ⟨hwf_b.ha.1,fun l hl=>(hwf_b.ha.2 l hl).1⟩ (I2 hwf_a)
  have hδ_or:=W7
   ⟨hwf_a.hb.1,fun l hl=>(hwf_a.hb.2 l hl).1⟩ (I2 hwf_b)
   ⟨hwf_b.hb.1,fun l hl=>(hwf_b.hb.2 l hl).1⟩ (I2 hwf_a)
  cases r <;> (
   unfold i8 at h;simp only [false_eq_true,↓reduceIte,af,ae,ad,ai,ah,ag,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,k0] at h
   first
   | (
    cases k:g6 ls a.tt b.tt (land a.tt b.tt)
    . simp only [k,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
    . simp only [k,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k7 (land a.tt b.tt) ws
    . simp only [k,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [k,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j7,j8,or_eq_true] at h)
   | (
    cases k:g6 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [k,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
    . simp only [k,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k8 M (lor a.tt b.tt) ws
    . simp only [k,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [k,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j7,j8,or_eq_true] at h)
   refine ⟨k,?_⟩;simp only [o8,o9,false_eq_true,↓reduceIte];apply f7 hgd;rw [c6,c6,c6,or_eq_true,or_eq_true,or_eq_true]
   rcases h with ((h1 | h2) | h3) | h4
   . left
     obtain ⟨hb,hn⟩:=and_eq_true_iff.mp h1;simp only [<- k0] at hb;apply f7 hb
     first | unfold D9 | unfold E3
     apply f7 hf
     (first | unfold i0 | unfold i1);simp only [j3,m9];exact hn
   . right;left
     obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h2;obtain ⟨h1'',ac⟩:=and_eq_true_iff.mp h1';obtain ⟨ab,hb⟩:=and_eq_true_iff.mp h1'';obtain ⟨a1,hn⟩:=and_eq_true_iff.mp h2';have an:beq (land (sub pz a.c) guard) guard=true:=by
      first
      | exact G4 n q hδ_and.1 hδ_and.2 p.1 p.2 hgd ab
      | exact G4 n q hδ_or.1 hδ_or.2 p.1 p.2 hgd ab
     apply f7 an;simp only [<- k0] at hb;apply f7 hb
     first | unfold y9 | unfold z4
     apply f7 ab;simp only [<- k0] at ac;apply f7 ac
     first
     | (have hd:=w3 m60 (f3 guard false a b) a i j (f0 pz guard f);simp only [f3,false_eq_true,↓reduceIte,m9] at hd;rw [<- hd] at a1)
     | (have hd:=w3 m60 (f3 guard true a b) a i j (f0 pz guard f);simp only [f3,false_eq_true,↓reduceIte,m9] at hd;rw [<- hd] at a1)
     apply f7 a1;apply f7 hf;(first | unfold i0 | unfold i1);simp only [j3,m9];exact hn
   . right;right;left
     obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h3;obtain ⟨h1'',ac⟩:=and_eq_true_iff.mp h1';obtain ⟨aa,hb⟩:=and_eq_true_iff.mp h1'';obtain ⟨a1,hn⟩:=and_eq_true_iff.mp h2';have am:beq (land (sub pz b.c) guard) guard=true:=by
      first
      | exact G4 n q hδ_and.1 hδ_and.2 o.1 o.2 hgd aa
      | exact G4 n q hδ_or.1 hδ_or.2 o.1 o.2 hgd aa
     apply f7 am;simp only [<- k0] at hb;apply f7 hb
     first | unfold y9 | unfold z4
     apply f7 aa;simp only [<- k0] at ac;apply f7 ac
     first
     | (have hd:=w3 m60 (f3 guard false a b) b i j (f0 pz guard f);simp only [f3,false_eq_true,↓reduceIte,m9] at hd;rw [<- hd] at a1)
     | (have hd:=w3 m60 (f3 guard true a b) b i j (f0 pz guard f);simp only [f3,false_eq_true,↓reduceIte,m9] at hd;rw [<- hd] at a1)
     apply f7 a1;apply f7 hf;(first | unfold i0 | unfold i1);simp only [j3,m9];exact hn
   . right;right;right
     obtain ⟨z,h2'⟩:=and_eq_true_iff.mp h4;obtain ⟨x,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(G6 (f3 guard false a b) a b i j f).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [<- v] at hc;rw [<- hc] at x;have hws_eq:=V7 false aj u t (Nat.beq_eq.mp x);have a2:beq (X ws) m60=true:=Nat.beq_eq.mpr hws_eq;apply f7 a2;unfold O4;apply f7 z;rw [hws_eq] at x;apply f7 x)
     | (have hc:=(G6 (f3 guard true a b) a b i j f).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [<- v] at hc;rw [<- hc] at x;have hws_eq:=V7 true aj u t (Nat.beq_eq.mp x);have a2:beq (X ws) m60=true:=Nat.beq_eq.mpr hws_eq;apply f7 a2;unfold O6;apply f7 z;rw [hws_eq] at x;apply f7 x)
     apply f7 hf;(first | unfold i0 | unfold i1);simp only [j3,m9];exact hn)
 change _->B6 M m60 guard (shiftRight guard 5) (X ws) ls pz m ws (f0 pz guard ws)=true;rw [X2];rw [X0 pz guard ls _ _
  (fun a b pm1 suf1 _ _ i j f tt=>o8 m60 guard (shiftRight guard 5) pz (beq (X ws) m60) m ws a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard) pm1 suf1 i j (f0 pz guard (i5 f)) tt)
  (fun a b pm1 suf1 _ _ i j f tt=>o9 M m60 guard (shiftRight guard 5) pz (beq (X ws) m60) m ws a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard) pm1 suf1 i j (f0 pz guard (i5 f)) tt)
  (fun a b pm1 i j f tt=>by simp only [j6])
  (fun a b pm1 i j f tt=>by simp only [j6])
  ws]
 exact M6 M m60 guard e sz ls pz m ws al _ _
  (fun a b i j f v h=>by have ⟨hp,hd⟩:=y false a b i j f v h;exact ⟨hp,by simpa only [j6,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b i j f v h=>by have ⟨hp,hd⟩:=y true a b i j f v h;exact ⟨hp,by simpa only [j6,↓reduceIte] using hd⟩)
theorem Ka (m q f e ls pz:ℕ) (n:ℕ->ℕ->List E->Bool) (ws:List E)
  (ab:(ws.map E.tt).Nodup) :
  (h8 m q f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   E9 m q f (shiftRight f 5) ls pz n ws (d4 ws)=true:=by
 have v:ble (sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1<=e;omega)
 have u:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have t:ble (succ e) e=false:=by cases h:ble (succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have y:beq e e=true:=Nat.beq_eq.mpr rfl;have x:beq (succ e) e=false:=by cases h:beq (succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (i8 m q f true e e ls pz ws a b a.s1 b.s1 (lor (Y k) (Y l)) (g1 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   g6 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   w9 m q f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold i8 at h;simp only [false_eq_true,↓reduceIte,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,k0] at h
   first
   | (
    cases j:g6 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k7 (land a.tt b.tt) ws
    . simp only [j,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [j,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,j7,j8,or_eq_true,Bool.or_false] at h)
   | (
    cases j:g6 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k8 m (lor a.tt b.tt) ws
    . simp only [j,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [j,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,j7,j8,or_eq_true,Bool.or_false] at h)
   refine ⟨j,?_⟩;simp only [w9,false_eq_true,↓reduceIte];rw [a7];apply f7 hgd;rw [a7,a7,a7,a7,a7,c6,c6,or_eq_true,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h1;obtain ⟨hb,z⟩:=and_eq_true_iff.mp h1';obtain ⟨a1,hn⟩:=and_eq_true_iff.mp h2';rw [a7];simp only [<- k0] at hb;apply f7 hb;rw [a7];simp only [<- k0] at z;rw [<- c6] at z;apply f7 z
     first
     | (have hd:=G9 q (f3 f false a b) k l (d4 i);simp only [f3,false_eq_true,↓reduceIte,j6] at hd;rw [<- hd] at a1)
     | (have hd:=G9 q (f3 f true a b) k l (d4 i);simp only [f3,false_eq_true,↓reduceIte,j6] at hd;rw [<- hd] at a1)
     apply f7 a1;apply f7 hf;(first | unfold i0 | unfold i1);simp only [a7,j3,j6];exact hn
   . right;left
     obtain ⟨aa,h2'⟩:=and_eq_true_iff.mp h2;obtain ⟨r,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(w4 (f3 f false a b) a k l i).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [<- hc] at r)
     | (have hc:=(w4 (f3 f true a b) a k l i).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [<- hc] at r)
     apply f7 r;rw [a7];apply f7 aa;apply f7 hf;rw [a7]
     (first | unfold i0 | unfold i1);simp only [a7,j3,j6];exact hn
   . right;right
     obtain ⟨a2,h2'⟩:=and_eq_true_iff.mp h3;obtain ⟨r,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(w4 (f3 f false a b) b k l i).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [<- hc] at r)
     | (have hc:=(w4 (f3 f true a b) b k l i).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [<- hc] at r)
     apply f7 r;rw [a7];apply f7 a2;apply f7 hf;rw [a7]
     (first | unfold i0 | unfold i1);simp only [a7,j3,j6];exact hn)
 unfold E9;exact M6 m q f e e ls pz n ws ab _ _
  (fun a b k l i hws h=>by
   have ⟨hp,hd⟩:=p false a b k l i hws h;exact ⟨hp,by simpa only [w9,a7,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b k l i hws h=>by
   have ⟨hp,hd⟩:=p true a b k l i hws h;exact ⟨hp,by simpa only [w9,a7,↓reduceIte] using hd⟩)
theorem Kc (k q f e sz ls pz:ℕ) (l:ℕ->ℕ->List E->Bool) (ws:List E)
  (a2:(ws.map E.tt).Nodup) (hsz:succ sz < e) :
  (h8 k q f true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   F0 k q f (shiftRight f 5) ls pz (beq (succ (succ sz)) e) l ws (d4 ws)=true:=by
 have v:ble (sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1<=e;omega)
 have u:ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have t:ble (succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:beq (succ sz) e=false:=by cases h:beq (succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (m:Bool) a b n o j,
   ws=n.reverse++a::(o.reverse++b::j) ->
   (i8 k q f true e sz ls pz ws a b a.s1 b.s1 (lor (Y n) (Y o)) (g1 n o j) j m).any (fun s=>l s.ls s.pz s.ws)=true ->
   g6 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   x0 k q f e sz pz l ws m a b n o j=true:=by
  intro m a b n o j _ h
  cases m <;> (
   unfold i8 at h;simp only [false_eq_true,↓reduceIte,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,k0] at h
   first
   | (
    cases i:g6 ls a.tt b.tt (land a.tt b.tt)
    . simp only [i,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [i,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k7 (land a.tt b.tt) ws
    . simp only [i,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [i,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j7,j8,or_eq_true] at h)
   | (
    cases i:g6 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [i,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [i,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k8 k (lor a.tt b.tt) ws
    . simp only [i,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [i,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j7,j8,or_eq_true] at h)
   refine ⟨i,?_⟩;simp only [x0,false_eq_true,↓reduceIte];rw [a7];apply f7 hgd;rw [a7,a7,a7,a7,c6,c6,c6,or_eq_true,or_eq_true,or_eq_true]
   rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=and_eq_true_iff.mp h1
     simp only [<- k0] at hb;apply f7 hb;apply f7 hf;rw [a7,a7]
     (first | unfold i0 | unfold i1);simp only [a7,j3,j6];exact hn
   . right;left;obtain ⟨h1',hn⟩:=and_eq_true_iff.mp h2;obtain ⟨a1,hb⟩:=and_eq_true_iff.mp h1'
     simp only [<- k0] at hb;apply f7 hb;rw [a7];apply f7 a1;apply f7 hf;rw [a7,a7]
     (first | unfold i0 | unfold i1);simp only [a7,j3,j6];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=and_eq_true_iff.mp h3;obtain ⟨z,hb⟩:=and_eq_true_iff.mp h1'
     simp only [<- k0] at hb;apply f7 hb;rw [a7];apply f7 z;apply f7 hf;rw [a7,a7]
     (first | unfold i0 | unfold i1);simp only [a7,j3,j6];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=and_eq_true_iff.mp h4
     rw [a7];apply f7 r;apply f7 hf;rw [a7,a7]
     (first | unfold i0 | unfold i1);simp only [a7,j3,j6]
     cases hc:beq (succ (succ sz)) e
     . simp only [hc,false_eq_true,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨aa,hn⟩:=and_eq_true_iff.mp h2';exact f7 aa hn)
 unfold F0;exact M6 k q f e sz ls pz l ws a2 _ _
  (fun a b n o j hws h=>by
   have ⟨hp,hd⟩:=p false a b n o j hws h;exact ⟨hp,by simpa only [x0,a7,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b n o j hws h=>by
   have ⟨hp,hd⟩:=p true a b n o j hws h;exact ⟨hp,by simpa only [x0,a7,↓reduceIte] using hd⟩)
theorem Jv {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (i k:ℕ) (nb:Bool) (e:h7)
  (p:(e.ws.map E.tt).Nodup) (o:∀ w ∈ e.ws,c7 M pairs lanes w)
  (j:e.pz < 64^lanes.length) (n:∀ l < lanes.length,32<=a5 e.pz l)
  (s:e.ws.length<=k+4) :
  (r8 target e.ws||(k3 M (2^pairs.length - 1) (e7 lanes.length) (k+2) (nb,e)).any
   (fun q=>i6 M target i (2^pairs.length - 1) (e7 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   i6 M target i (2^pairs.length - 1) (e7 lanes.length) (k+3) nb e.ls e.pz e.ws=true:=by
 have m:ble (f9 e.ws) (succ (succ (k+2)))=true:=by
  rw [t8];exact Nat.ble_eq.mpr s
 cases nb
 . unfold i6 k3
   simp only [false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,H1];unfold I1;simp only [a7,c6,c8,n4,I6,l3,m,↓reduceIte,or_eq_true];intro h
   rcases h with hg | f
   . exact Or.inl hg
   . right
     cases hc:beq (a8 false e.ws) (2^pairs.length - 1)
     . simp [hc] at f
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,false_eq_true] at f ⊢
       cases hsz:beq (f9 e.ws) (succ (succ (k+2)))
       . simp only [hsz,↓reduceIte,false_eq_true]
         have x:f9 e.ws<=succ (k+2):=by
          rw [t8] at hsz ⊢;have hne:e.ws.length≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at hsz;cases hsz
          omega
         rw [Y1 M (2^pairs.length - 1) (e7 lanes.length) (succ (k+2)) (f9 e.ws) e.ls e.pz _ e.ws x];exact f
       . simp only [hsz,↓reduceIte]
         rw [Nat.beq_eq.mp hsz] at f;rw [H2 M (2^pairs.length - 1) (e7 lanes.length) (succ (k+2)) e.ls e.pz _ e.ws];exact f
 . unfold i6 k3
   simp only [↓reduceIte,Bool.not_true,Bool.false_or,H1];unfold I7;simp only [a7,c6,c8,n4,I6,Z9,Z5,l3,m,↓reduceIte,or_eq_true];intro h
   rcases h with hg | f
   . exact Or.inl hg
   . right
     cases hszT:beq (f9 e.ws) (succ (succ (k+2)))
     . simp only [hszT,↓reduceIte,false_eq_true,any_append,List.any_map,Function.comp_def,or_eq_true] at f ⊢
       have r:f9 e.ws≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at hszT;cases hszT
       rw [t8] at r
       cases hsz0:beq (f9 e.ws) (succ (k+2))
       . simp only [hsz0,↓reduceIte,false_eq_true]
         have hne0:e.ws.length≠k+3:=fun he=>by rw [t8,Nat.beq_eq.mpr he] at hsz0;cases hsz0
         cases hsz1:beq (succ (f9 e.ws)) (succ (k+2))
         . simp only [hsz1,↓reduceIte,false_eq_true,or_eq_true]
           have hne1:succ e.ws.length≠k+3:=fun he=>by rw [t8,Nat.beq_eq.mpr he] at hsz1;cases hsz1
           have v:succ (f9 e.ws) < succ (k+2):=by rw [t8];omega
           rcases f with hb | hu
           . left;exact Kc M (2^pairs.length - 1) (e7 lanes.length) (succ (k+2)) (f9 e.ws) e.ls e.pz _ e.ws p v hb
           . right;rw [<- l3];exact M7 (e7 lanes.length) (succ (k+2)) (f9 e.ws) e.ls e.pz true _ e.ws o (by rw [t8];omega) (Nat.ble_eq.mpr (by rw [t8];omega)).symm e.ws [] rfl hu
         . simp only [hsz1,↓reduceIte,or_eq_true]
           have t:succ (f9 e.ws)=succ (k+2):=Nat.beq_eq.mp hsz1
           rcases f with hb | hu
           . left;rw [<- l3];exact Kb (succ (k+2)) (f9 e.ws) e.ls e.pz _ e.ws p o j n t hb
           . right;rw [<- l3];exact M7 (e7 lanes.length) (succ (k+2)) (f9 e.ws) e.ls e.pz true _ e.ws o (by rw [t8];omega) (Nat.ble_eq.mpr (by rw [t8];omega)).symm e.ws [] rfl hu
       . simp only [hsz0,↓reduceIte,or_eq_true]
         have u:f9 e.ws=succ (k+2):=Nat.beq_eq.mp hsz0
         rcases f with hb | hu
         . left;rw [u] at hb;exact Ka M (2^pairs.length - 1) (e7 lanes.length) (succ (k+2)) e.ls e.pz _ e.ws p hb
         . right
           have y:false=ble (succ (f9 e.ws)) (succ (k+2)):=by
            cases hb2:ble (succ (f9 e.ws)) (succ (k+2))
            . rfl
            . have:=Nat.ble_eq.mp hb2;omega
           rw [<- l3];exact M7 (e7 lanes.length) (succ (k+2)) (f9 e.ws) e.ls e.pz false _ e.ws o (by omega) y e.ws [] rfl hu
     . simp only [hszT,↓reduceIte] at f ⊢
       cases hc:beq (a8 false e.ws) (2^pairs.length - 1)
       . simp [hc] at f
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,false_eq_true] at f ⊢
         rw [Nat.beq_eq.mp hszT] at f;rw [H2 M (2^pairs.length - 1) (e7 lanes.length) (succ (k+2)) e.ls e.pz _ e.ws];exact f
lemma Lq {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (ax:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j0 (d5 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (ci:(ws.map E.tt).Nodup) (cd:∀ w ∈ ws,c7 M pairs lanes w)
  (bl:p3 avM_fn lanes (k+3) nb.toNat pz ws)
  (ba:l7 (d5 M) (f1 M) target nb.toNat ls zs (ws.map E.tt).toFinset)
  (bj:zs.length<=k+3) (dl:ws.map E.tt≠[target]) :
  ∃ (c:h7) (nb':Bool),
   (if !nb||beq ws.length (k+4) then
     a8 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ h8 M (2^pairs.length - 1) (e7 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ h8 M (2^pairs.length - 1) (e7 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ t1 M (2^pairs.length - 1) (e7 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c7 M pairs lanes w) /\
    p3 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    l7 (d5 M) (f1 M) target nb'.toNat c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=m3 ba
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=G7 ci ba;exact absurd (by simp [hx]) dl
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=e7 lanes.length
  have b2:∀ l < lanes.length,32<=a5 pz l :=
   (r4 lanes.length pz bl.1).mp (A4 ax ci cd bl htr bj)
  have hle':zs'.length<=k+2:=by simp only [length_cons] at bj;omega
  have ai:∀ (cw:ℕ) (rest:Finset ℕ) (htl_tr:h9 (d5 M) (f1 M) target cw zs' (insert z rest))
    (bx bz:Bool) (dd cpz:ℕ) (cws:List E),
    (cws.map E.tt).Nodup->(∀ w ∈ cws,c7 M pairs lanes w) ->
    (cws.map E.tt).toFinset=insert z rest ->
    (bx=true->cws.length=k+3)->(bz=true->cws.length=k+2) ->
    ⟨dd,cpz,cws⟩ ∈ x7 m60 bx bz dd cpz cws:=by
   intro cw rest htl_tr bx bz dd cpz cws hnc n ak hT hS;unfold x7;cases bx
   . simp only [false_eq_true,↓reduceIte]
     cases bz
     . simp
     . have hd:=M5 hp hnc n (ak ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=y6 hp hnc n (ak ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases ba with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,cv,rfl,hz⟩,bc,b0,hs,rfl⟩,y⟩ |
            ⟨di,⟨A,rest,⟨a_tt,rfl,hz⟩,bc,b0,hs,rfl⟩,y⟩⟩
  . have htl_tr:=m3 y
    have bo:z ∉ rest:=fun hm=>b0 (hs ▸ Finset.mem_union_right _ hm);have htr_card:=m7 htl_tr;rw [Finset.card_insert_of_notMem bo] at htr_card;have be:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have cu:b_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,bt,rfl⟩:=mem_map.mp be;obtain ⟨wb,bs,rfl⟩:=mem_map.mp cu;have cx:wa≠wb:=fun he=>cv (congrArg E.tt he);have go:∀ {d:Bool} {nu_out:ℕ} {a b:E} {l0 l1 post:List E},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map E.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ d5 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      l7 (d5 M) (f1 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,c7 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->a8 d cws=m60) ->
      ∃ c ∈ h8 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c7 M pairs lanes w) /\
        p3 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        l7 (d5 M) (f1 M) target nu_out c.ls zs' (c.ws.map E.tt).toFinset:=by
     intro d nu_out a b l0 l1 post cs bi cl hz' ca aj ct;have htl_tr_out:=m3 aj
     let r:=l0++l1++post
     have q:ws.Perm (a::b::r):=by
      rw [bi];have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle;have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have al:((a::b::r).map E.tt).Nodup:=(q.map E.tt).nodup_iff.mp ci;have aw:a.tt ∉ r.map E.tt:=fun hm=>(List.nodup_cons.mp al).1 (List.mem_cons_of_mem _ hm);have br:b.tt ∉ r.map E.tt:=(List.nodup_cons.mp (List.nodup_cons.mp al).2).1
     have ap:(r.map E.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp al).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp al).1 (by simp [he])
     have cp:ws.length=r.length+2:=by simpa using q.length_eq
     have a2:c7 M pairs lanes a:=cd a (q.mem_iff.mpr (by simp))
     have ao:c7 M pairs lanes b:=cd b (q.mem_iff.mpr (by simp))
     have an:∀ w ∈ r,c7 M pairs lanes w:=fun w hw=>cd w (q.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz';have ce:q7 M z ws=true :=
      Y3 hz_props.2.1 hz_props.2.2 (fun hm=>b0 (List.mem_toFinset.mpr hm))
     have cr:g6 ls a.tt b.tt z=true:=Oh ls a.tt b.tt z ca;have cz:∃ isOr:Bool,z=if isOr then a.tt|||b.tt else a.tt&&&b.tt:=by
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
     let znc:=l9 lanes.length^^^zc
     let nw:E:=⟨z,zlo,zhi,zs0,zs1,za0,za,zb,zc,znc⟩
     have ac:c7 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,false_eq_true] at ag zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst ag;exact Oj a2 ao
      . subst ag;exact Pf a2 ao
     have ah:∀ v,v ∈ r.map E.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v;have bq:(ws.map E.tt).toFinset=insert a.tt (insert b.tt (r.map E.tt).toFinset):=by
       ext x;simp [(q.map E.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map E.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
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
     have hli:=Hx (nw:=nw) isOr a2 ao ag rfl hz' q (Iy bl cs) b2 e af;have hstep_inv:=hli.1;have hpz0_lt:=hli.2.1;have bn:∃ cws cpz,
       cws=(match e,af with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match e,af with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,c7 M pairs lanes w) /\
       (cws.map E.tt).toFinset=insert z rest/\cws.length<=k+3:=by
      have am:z ∉ r.map E.tt:=fun hm=>bo (ah z |>.mp hm).1;have bf:z≠a.tt:=fun he=>b0 (cl ▸ by simp [he])
      have cf:z≠b.tt:=fun he=>b0 (cl ▸ by simp [he])
      cases hka:e <;> cases hkb:af
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        have hb':b.tt ∉ rest:=by simpa [af] using hkb
        have m:((nw::r).map E.tt).Nodup:=List.nodup_cons.mpr ⟨am,ap⟩;have ab:((nw::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have f:(nw::r).length<=k+3:=by
         rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup m,ab,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::r,pz0,rfl,rfl,m,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact ac;exact an w hw,ab,f⟩
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        have hb':b.tt ∈ rest:=by simpa [af] using hkb
        have m:((nw::b::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,cf,am],List.nodup_cons.mpr ⟨br,ap⟩⟩
        have ab:((nw::b::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have f:(nw::b::r).length<=k+3:=by
         rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup m,ab,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,m,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact ac;rcases mem_cons.mp hw with rfl | hw;exact ao;exact an w hw,ab,f⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        have hb':b.tt ∉ rest:=by simpa [af] using hkb
        have m:((nw::a::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,bf,am],List.nodup_cons.mpr ⟨aw,ap⟩⟩
        have ab:((nw::a::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have f:(nw::a::r).length<=k+3:=by
         rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup m,ab,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,m,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact ac;rcases mem_cons.mp hw with rfl | hw;exact a2;exact an w hw,ab,f⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        have hb':b.tt ∈ rest:=by simpa [af] using hkb
        have m:((nw::a::b::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,bf,cf,am],List.nodup_cons.mpr ⟨by simp [hab',aw],List.nodup_cons.mpr ⟨br,ap⟩⟩⟩
        have ab:((nw::a::b::r).map E.tt).toFinset=insert z rest:=by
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
         rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup m,ab,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,m,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact ac;rcases mem_cons.mp hw with rfl | hw;exact a2;rcases mem_cons.mp hw with rfl | hw;exact ao;exact an w hw,ab,f⟩
     obtain ⟨cws,cpz,ad,a1,hnc,n,ak,f⟩:=bn;have hstep_inv':p3 avM_fn lanes (k+2) nu_out cpz cws:=by rw [ad,a1];exact hstep_inv
     have o:cpz&&&gd=gd:=A4 ax hnc n hstep_inv' (ak ▸ htl_tr_out) hle';have az:pz0&&&gd=gd:=by
      rw [r4 lanes.length pz0 hpz0_lt];intro l hl;have h32c:=(r4 lanes.length cpz hstep_inv'.1).mp o l hl;have hsub_le:a5 cpz l<=a5 pz0 l:=by
       rw [a1];have hac_bl:=l6 a2;have hbc_bl:=l6 ao;have db:∀ j < lanes.length,31<=a5 pz0 j:=by
        intro j hj;have hq:a5 pz0 j+a5 nw.c j=a5 pz j+a5 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=b2 j hj
        have:=(l6 ac).2 j hj |>.1
        omega
       cases e <;> cases af
       . exact le_refl _
       . rw [(k4 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=db j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(k4 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=db j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=k4 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=db j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=k4 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=db j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have cn:a8 d cws=m60:=ct cws hnc n ak;have ae:lor (lor (lor 0 (a8 d l0)) (a8 d l1)) (a8 d post)=a8 d r:=by
      simp [r,w7,Nat.or_assoc]
     have cy:⟨z,cpz,cws⟩ ∈ i8 M m60 gd d (k+3) ws.length ls pz ws a b (d0 d a) (d0 d b)
       (lor (lor 0 (a8 d l0)) (a8 d l1)) r post isOr:=by
      unfold i8;have hpor':g6 ls a.tt b.tt (if isOr then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,false_eq_true] at ag ⊢ <;> simpa [g7,g8,<- ag] using cr
      have hfr':(if isOr then k8 M z ws else k7 z ws)=true:=by
       cases isOr <;> simp only [↓reduceIte,false_eq_true]
       . exact Ib ce
       . exact Ij ce
      have d3:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(ax p hp).2.1 (by rw [h0,Nat.and_zero])
      have c3:(if isOr then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=pz0:=by
       have h1:=Ln d3 a2 ao bl.1 b2 (fun l hl=>(bl.2 l hl).1) isOr;simpa [pz0,nw,zc,za,zb] using h1
      have bm:beq (land pz0 gd) gd=true:=Nat.beq_eq.mpr az;simp only [hpor',c3,bm,Bool.not_true,false_eq_true,↓reduceIte];have ar:lor (lor (lor (lor 0 (a8 d l0)) (a8 d l1)) (a8 d post)) (if d then zs1 else zs0) =
        d0 d nw|||a8 d r:=by
       rw [ae,g8,Nat.or_comm];cases d <;> rfl
      have bd:(⟨if isOr then lor a.tt b.tt else land a.tt b.tt,
        if isOr then lor a.lo b.lo else land a.lo b.lo,
        if isOr then lor a.hi b.hi else land a.hi b.hi,
        land (if isOr then lor a.lo b.lo else land a.lo b.lo) (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi)),
        xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi)) (land (if isOr then lor a.lo b.lo else land a.lo b.lo) (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi))),
        if isOr then land a.a b.a else lor a.a b.a,
        if isOr then lor a.b b.b else land a.b b.b,
        lor (if isOr then land a.a b.a else lor a.a b.a) (if isOr then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if isOr then land a.a b.a else lor a.a b.a) (if isOr then lor a.b b.b else land a.b b.b))⟩:E)=nw:=by
       have df:gd>>>5=l9 lanes.length:=Iz lanes.length
       cases isOr <;> simp only [↓reduceIte,false_eq_true] at ag ⊢ <;> simp [nw,ag,zlo,zhi,zs1,zs0,za0,za,zb,zc,znc,df,g7,g8,q1]
      have d1:(if isOr then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases isOr <;> simp [ag]
      have c1:land (if isOr then lor a.lo b.lo else land a.lo b.lo)
        (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases isOr <;> rfl
      have c2:xor (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi))
        (land (if isOr then lor a.lo b.lo else land a.lo b.lo) (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases isOr <;> rfl
      have bw:lor (lor (lor (lor 0 (a8 d l0)) (a8 d l1)) (a8 d post))
        (if d then xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi)
         else land (if isOr then lor a.lo b.lo else land a.lo b.lo) (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi))) =
        d0 d nw|||a8 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,g7,g8,q1] using ar
      rw [bd,d1,bw,ae,c2,c1];simp only [hfr',Bool.not_true,false_eq_true,↓reduceIte,mem_append]
      cases hka:e <;> cases hkb:af <;> simp only [hka,hkb] at ad a1
      . subst ad;subst a1
        left;left;left;have aa:ble (sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at f;omega)
        have u:beq (d0 d nw|||a8 d r) m60=true:=by simpa [Nat.beq_eq,m4] using cn
        have de:(!(d&&beq ws.length (k+3))||(beq (lor (a8 d r) nw.s0) m60||beq (lor (a8 d r) nw.a0) m60))=true:=by
         cases hcd:d&&beq ws.length (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,cg⟩:=and_eq_true_iff.mp hcd;have hlen0':=Nat.beq_eq.mp cg;exact Jn hp hnc n (ak ▸ htl_tr_out) hle' (by simp;omega)
        simp only [aa,u,de,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out false (d&&beq ws.length (k+3)) z pz0 (nw::r) hnc n ak (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst ad;subst a1
        left;right;have aa:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:beq (land (sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:beq (lor (d0 d nw|||a8 d r) (d0 d b)) m60=true:=by
         rw [Nat.beq_eq,g8,<- cn,m4,m4];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d0 d nw).testBit i <;> cases (a8 d r).testBit i <;> cases (d0 d b).testBit i <;> rfl
        have cj:(!(d&&beq (succ ws.length) (k+3))||y0 m60 (a8 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases hcd:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,b1⟩:=and_eq_true_iff.mp hcd;have hlen1':=Nat.beq_eq.mp b1;exact X8 hp hnc n (ak ▸ htl_tr_out) hle' (by simp;omega)
        simp only [aa,aq,u,cj,Bool.or_true,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc n ak
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst ad;subst a1
        left;left;right;have aa:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:beq (land (sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:beq (lor (d0 d nw|||a8 d r) (d0 d a)) m60=true:=by
         rw [Nat.beq_eq,g8,<- cn,m4,m4];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d0 d nw).testBit i <;> cases (a8 d r).testBit i <;> cases (d0 d a).testBit i <;> rfl
        have cj:(!(d&&beq (succ ws.length) (k+3))||y0 m60 (a8 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases hcd:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,b1⟩:=and_eq_true_iff.mp hcd;have hlen1':=Nat.beq_eq.mp b1;exact X8 hp hnc n (ak ▸ htl_tr_out) hle' (by simp;omega)
        simp only [aa,aq,u,cj,Bool.or_true,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc n ak
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst ad;subst a1
        right;have aa:ble (succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:beq (land (sub (sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr o;simp only [aa,aq,Bool.and_self,↓reduceIte]
        exact ai nu_out rest htl_tr_out (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc n ak
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
     have bv:⟨z,cpz,cws⟩ ∈ h8 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have ck:⟨z,cpz,cws⟩ ∈ h8 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Il l0 [] 0 l1 post ⟨z,cpz,cws⟩;have dg:g1 (l0.reverse++[]) l1.reverse post=r:=by simp [g1,r]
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
    . have bh:a8 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp av with cm | bb
       . cases nb with
         | false=>exact M9 hp cd htr
         | true=>simp at cm
       . exact y6 hp ci cd htr bj (Nat.beq_eq.mp bb)
      have t:l7 (d5 M) (f1 M) target 0 z zs' (insert z rest):=by
       rcases Bool.or_eq_true_iff.mp av with cm | bb
       . cases nb with
         | false=>simpa using y
         | true=>simp at cm
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp bb
         have hwr:ws.length<=rest.card+2:=by
          rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup ci,hs];have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest;have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have d2:(insert z rest).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem bo];omega
         exact Ie y d2
      have au:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,c7 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->a8 false cws=m60:=fun cws _ n ak =>
       M9 hp n (ak ▸ m3 t)
      obtain ⟨l0,l1,post,bi | bi⟩:=Aa bt bs cx
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) bi hs hz ay t au
        exact ⟨c,false,by simp [av,bh,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) bi (by rw [hs,Finset.pair_comm]) (Z6 M wa.tt wb.tt ▸ hz) (by tauto) t au
        exact ⟨c,false,by simp [av,bh,hc,m60,gd],rest_ex⟩
    . have dj:nb=true:=by
       cases nb with
       | false=>simp at av
       | true=>rfl
      subst dj;have bg:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact av (by simp [hb])
      obtain ⟨l0,l1,post,bi | bi⟩:=Aa bt bs cx
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) bi hs hz ay y (fun _ _ n ak=>A3 hp n (ak ▸ htl_tr))
        exact ⟨c,true,by simp [bg,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) bi (by rw [hs,Finset.pair_comm]) (Z6 M wa.tt wb.tt ▸ hz) (by tauto) y (fun _ _ n ak=>A3 hp n (ak ▸ htl_tr))
        exact ⟨c,true,by simp [bg,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at di
    | true =>
     have t:l7 (d5 M) (f1 M) target 0 z zs' (insert z rest):=by simpa using y
     have htl_tr0:=m3 t;have bo:z ∉ rest:=fun hm=>b0 (hs ▸ Finset.mem_union_right _ hm);have htr_card:=m7 htl_tr0;rw [Finset.card_insert_of_notMem bo] at htr_card
     have be:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,ch,rfl⟩:=mem_map.mp be;have hz_props:=Finset.mem_filter.mp hz;have bk:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1;have co:ws.length<=k+3:=by
      rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup ci,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have ce:q7 M z ws=true :=
      Y3 hz_props.2.1 hz_props.2.2 (fun hm=>b0 (List.mem_toFinset.mpr hm))
     have cq:x8 ls a.tt z=true:=Nt ls a.tt z (by
      rcases bc with h0 | hm | dc
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr dc))
     obtain ⟨l0,post,bi⟩:=List.append_of_mem ch
     let r:=l0++post
     have q:ws.Perm (a::r):=by rw [bi];exact List.perm_middle
     have bu:((a::r).map E.tt).Nodup:=(q.map E.tt).nodup_iff.mp ci;have aw:a.tt ∉ r.map E.tt:=(List.nodup_cons.mp bu).1;have ap:(r.map E.tt).Nodup:=(List.nodup_cons.mp bu).2;have cp:ws.length=r.length+1:=by simpa using q.length_eq
     have a2:c7 M pairs lanes a:=cd a ch;have an:∀ w ∈ r,c7 M pairs lanes w:=fun w hw=>cd w (q.mem_iff.mpr (by simp [hw]))
     let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have ac:c7 M pairs lanes nw:=by
      subst bk;exact Ok (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(ax p h).1) a2
     have ah:∀ v,v ∈ r.map E.tt<->v ∈ rest/\v≠a.tt:=by
      intro v;have bq:(ws.map E.tt).toFinset=insert a.tt (r.map E.tt).toFinset:=by
       ext x;simp [(q.map E.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map E.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [<- bq,<- hs]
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
     have hli:=Ic (nw:=nw) (fun p h=>(ax p h).1) a2 bk rfl hz q bl b2 e;have hstep_inv:=hli.1;have hpz0_lt:=hli.2.1;have am:z ∉ r.map E.tt:=fun hm=>bo (ah z |>.mp hm).1;have bf:z≠a.tt:=fun he=>b0 (hs ▸ by simp [he])
     let cws:=if e then nw::a::r else nw::r
     let cpz:=if e then (pz - a.c) - a.c else pz - a.c
     have m:(cws.map E.tt).Nodup:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,false_eq_true]
      . exact List.nodup_cons.mpr ⟨am,ap⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,bf,am],List.nodup_cons.mpr ⟨aw,ap⟩⟩
     have n:∀ w ∈ cws,c7 M pairs lanes w:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,false_eq_true]
      . intro w hw;rcases mem_cons.mp hw with rfl | hw;exact ac;exact an w hw
      . intro w hw;rcases mem_cons.mp hw with rfl | hw;exact ac;rcases mem_cons.mp hw with rfl | hw;exact a2;exact an w hw
     have ak:(cws.map E.tt).toFinset=insert z rest:=by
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
      rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup m,ak,Finset.card_insert_of_notMem bo];omega
     have o:cpz&&&gd=gd:=A4 ax m n hstep_inv (ak ▸ htl_tr0) hle';have az:(pz - a.c)&&&gd=gd:=by
      rw [r4 lanes.length (pz - a.c) hpz0_lt];intro l hl;have h32c:=(r4 lanes.length cpz hstep_inv.1).mp o l hl
      cases hka:e <;> simp only [cpz,hka,↓reduceIte,false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=l6 a2
        have hsa:=k4 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=b2 j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have bp:a8 false cws=m60:=M9 hp n (ak ▸ htl_tr0);have ae:lor (lor 0 (a8 false l0)) (a8 false post)=a8 false r:=by
      simp [r,w7]
     have dk:⟨z,cpz,cws⟩ ∈ A7 M m60 gd (k+3) ws.length ls pz ws a (lor 0 (a8 false l0)) r post:=by
      unfold A7;have hpor':x8 ls a.tt (xor M a.tt)=true:=by simpa [q1,<- bk] using cq
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr az;have hfr':q7 M (xor M a.tt) ws=true:=by simpa [q1,<- bk] using ce
      simp only [hpor',Bool.not_true,false_eq_true,↓reduceIte,hpz0',hfr',mem_append];have bd:(⟨xor M a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:E)=nw:=by
       simp [nw,bk,q1]
      have ar:lor (lor (lor 0 (a8 false l0)) (a8 false post)) a.a0 =
        d0 false nw|||a8 false r:=by
       rw [ae,g8,Nat.or_comm];rfl
      rw [bd,ar,show xor M a.tt=z from bk.symm]
      cases hka:e <;> simp only [cws,cpz,hka,↓reduceIte,false_eq_true] at m n ak f o bp ⊢
      . left
        have aa:ble ws.length (k+3)=true:=Nat.ble_eq.mpr co;have u:beq (d0 false nw|||a8 false r) m60=true:=by simpa [Nat.beq_eq,m4] using bp
        simp [aa,u]
      . right
        have aa:ble (succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:beq (lor (d0 false nw|||a8 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,g8,<- bp,m4,m4];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor];change ((d0 false nw).testBit i||(a8 false r).testBit i||(d0 false a).testBit i) =
             ((d0 false nw).testBit i||((d0 false a).testBit i||(a8 false r).testBit i))
         cases (d0 false nw).testBit i <;> cases (a8 false r).testBit i <;> cases (d0 false a).testBit i <;> rfl
        simp only [aa,aq,u,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have cc:⟨z,cpz,cws⟩ ∈ t1 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have ck:⟨z,cpz,cws⟩ ∈ t1 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply Js l0 [] 0 post ⟨z,cpz,cws⟩;simpa [r] using dk
      rwa [<- bi] at ck
     have cb:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [cb,cc,m60,gd],zs',hle',m,n,hstep_inv,ak ▸ t⟩
theorem X6 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (a2:target≠0) (a1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j0 (d5 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,c7 M pairs lanes w) ->
   p3 avM_fn lanes k nb.toNat pz ws ->
   l7 (d5 M) (f1 M) target nb.toNat ls zs (ws.map E.tt).toFinset ->
   zs.length<=k ->
   i6 M target (M^^^target) (2^pairs.length - 1) (e7 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws h _ _ e f;have aa:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst aa;obtain ⟨x,rfl,hx⟩:=G7 h e
  cases nb <;> simp [i6,t6,x9,Z3,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws h _ _ e f
   cases nb
   . unfold i6 t6;simp only [x9,false_eq_true,↓reduceIte];exact N0 h (m3 e) f
   . unfold i6 t6;simp only [x9,↓reduceIte];exact N0 h (m3 e) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws h y _ e f
    cases nb
    . unfold i6 t6;simp only [x9,false_eq_true,↓reduceIte];exact X1 h (fun w hw=>(y w hw).sub) a2 a1 (m3 e) f
    . unfold i6 t6;simp only [x9,↓reduceIte];exact X1 h (fun w hw=>(y w hw).sub) a2 a1 (m3 e) f
   | succ k =>
    intro nb ls pz zs ws h y o e f;have q:ws.length<=k+4:=by
     have hc:=m7 (m3 e);rw [List.toFinset_card_of_nodup h,List.length_map] at hc;omega
    have m:∀ l < lanes.length,32<=a5 pz l :=
     (r4 lanes.length pz o.1).mp (A4 t h y o (m3 e) f)
    apply Jv (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     h y o.1 m q
    rw [or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [Z3,hg]
    . right
      obtain ⟨c,nb',n,zs',hle',hnc,u,j,i⟩:=Lq hp t h y o e f hg;unfold k3;simp only [t8]
      by_cases s:(!nb||beq ws.length (k+4))=true
      . simp only [s,↓reduceIte] at n ⊢
        obtain ⟨r,rfl,z⟩:=n;have v:beq (a8 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr r;simp only [v,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true];exact ⟨c,z,ih false c.ls c.pz zs' c.ws hnc u j i hle'⟩
      . simp only [s,false_eq_true,↓reduceIte,any_append,List.any_map,Function.comp_def,or_eq_true,List.any_eq_true] at n ⊢
        rcases n with ⟨rfl,z⟩ | ⟨rfl,ab⟩
        . left;exact ⟨c,z,ih true c.ls c.pz zs' c.ws hnc u j i hle'⟩
        . right;exact ⟨c,ab,ih false c.ls c.pz zs' c.ws hnc u j i hle'⟩
def v2 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*v2 tt rest
def v3 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*v3 tt rest
lemma Is (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  E6 (v2 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [v2],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold v2;have e:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n1];simp only [List.getD_cons_zero];have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*v2 tt rest) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [Nat.beq_eq,g7] using he
    | succ l =>
     rw [n0];have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*v2 tt rest)/64 =
       v2 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma It (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  E6 (v3 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [v3],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold v3;have e:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n1];simp only [List.getD_cons_zero];have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*v3 tt rest) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [Nat.beq_eq,g7] using he
    | succ l =>
     rw [n0];have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*v3 tt rest)/64 =
       v3 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma E2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (j:∀ w ∈ ws,c7 M pairs lanes w) (f:ws.length<=63) :
  e8 ws < 64^lanes.length /\
  ∀ l < lanes.length,a5 (e8 ws) l=g0 ws l/\g0 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [e8,g0,I0],by simp [g0]⟩⟩
 | cons w rest ih =>
  have hwf_w:=j w (by simp)
  have h:∀ x ∈ rest,c7 M pairs lanes x:=fun x hx=>j x (List.mem_cons_of_mem _ hx);have ⟨i,e⟩:=ih h (by simp only [length_cons] at f;omega)
  have hc_bl:=l6 hwf_w;have hadd:=M4 lanes.length w.c (e8 rest) hc_bl.1 i (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(e l hl).1;have:=(e l hl).2
   simp only [length_cons] at f;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩;change a5 (w.c+e8 rest) l=a5 w.c l+g0 rest l /\
   a5 w.c l+g0 rest l<=rest.length+1
  rw [hadd.2 l hl,(e l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(e l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i2:ℕ:=36
def Z:ℕ:=68719476735
def g9:ℕ:=30943165728
lemma Nm:Z=2^i2 - 1:=by decide +kernel
lemma w8 (r:ℕ):Z.testBit r=decide (r < i2):=by
 rw [Nm,Nat.testBit_two_pow_sub_one]
def Ab:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Pu (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def v8:List (List Bool):=Ab.map Pu
def a4:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def C2 (M:ℕ):Finset ℕ:=(a4.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def c5 (M k:ℕ):Prop:=¬ j0 (d5 M) (f1 M) (g9&&&M) k 1 (C2 M)
def B3 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (p7 pairs w.tt)&&beq w.hi (p6 pairs w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (v2 w.tt lanes)&&beq w.b (v3 w.tt lanes)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (l9 lanes.length) w.c)
def C3 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=p7 pairs w
 let hi:=p6 pairs w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=v2 w lanes
 let b:=v3 w lanes
 let c:=lor a b
 let nc:=xor (l9 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def r7:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then r7 xs acc else r7 xs (x::acc)
lemma H9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:B3 M pairs lanes w=true):c7 M pairs lanes w:=by
 unfold B3 at h;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,g7,g8,q1] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Is w.tt lanes
 . rw [hb];exact It w.tt lanes
def step (w:List Bool) (g:Gate):List Bool:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f6 (E:List (List Bool)) (i:ℕ):ℕ:=u0 (E.map fun w=>w.getD i false)
theorem Ki (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem t5 (E:List (List Bool)) (i r:ℕ) :
  (f6 E i).testBit r=(E.getD r []).getD i false:=by
 rw [f6,P1,Ki]
theorem P9 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_mem h
theorem P8 {E:List (List Bool)} {r:ℕ} (h:E.length<=r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Kk {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Kj {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Z0 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>step w g)).getD r []=if r < E.length then step (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem Q4 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f6 (E.map (fun w=>step w g)) i=f6 E i:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [t5,t5,Z0]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Kk (by rw [hl _ (P9 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [P8 (Nat.le_of_not_lt h)]
theorem Ls {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L<=i):f6 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [t5,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (P9 h)];exact hi)
 . rw [P8 (Nat.le_of_not_lt h)];rfl
theorem Nz {E:List (List Bool)} (hN:E.length=i2) (i r:ℕ) (hr:i2<=r) :
  (f6 E i).testBit r=false:=by
 rw [t5,P8 (by omega)];rfl
lemma Z8 {x:ℕ} (hx:∀ r,i2<=r->x.testBit r=false):x&&&Z=x:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,w8]
 by_cases h:r < i2 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Ac {x:ℕ} (hx:∀ r,i2<=r->x.testBit r=false):x|||Z=Z:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,w8]
 by_cases h:r < i2 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def Q6 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem v5 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=i2) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i2->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (i2<=r->z.testBit r=false)) :
  f6 (E.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [t5,Z0]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Kj (w:=E.getD r []) (g:=g)
   rw [hl _ (P9 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Ae:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def t7 (gs:List Gate):ℕ:=(gs.filter fun g=>Ae g.op).length
lemma Hu (C:Circuit):t7 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold t7 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem Lu {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=i2) (av:Finset ℕ) (e:∀ i,i7 Z av (f6 E i))
  (g:Gate) (hg:Q6 g) :
  ∃ z,(i7 Z av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ d5 Z a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ f1 Z a)) /\
   f6 (E.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨o,n⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at o;simp only at n;have hi:=Nz hN;have l:∀ r,i2<=r->Z.testBit r=false:=fun r hr=>by rw [w8];simp;omega
 have hmk':∀ r,r < i2->Z.testBit r=true:=fun r hr=>by rw [w8];simp;omega
 match inputs,n with
 | [],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨Z,Or.inl (Or.inr (Or.inl rfl)),v5 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],l r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),v5 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨Z,Or.inl (Or.inr (Or.inl rfl)),v5 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],l r⟩
 | [i],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨f6 E i,Or.inl (e i),v5 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [t5,GateOp.eval],hi i r⟩
  . refine ⟨f6 E i,Or.inl (e i),v5 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [t5,GateOp.eval],hi i r⟩
  . refine ⟨Z^^^f6 E i,?_,v5 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | m
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:Z^^^f6 E i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:Z^^^f6 E i=Z
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f6 E i,m,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,t5,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,l r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨f6 E i&&&f6 E j,?_,v5 hl hN _ _ ?_⟩
    . by_cases k:f6 E i&&&f6 E j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f6 E i&&&f6 E j=Z
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with v | u | t
          . simp [v] at k
          . left;rw [u,Nat.and_comm,Z8 (hi j)];exact e j
          . rcases e j with s | q | p
            . simp [s] at k
            . left;rw [q,Z8 (hi i)];exact e i
            . by_cases he:f6 E i=f6 E j
              . left;rw [he,Nat.and_self];exact e j
              . exact Or.inr (Or.inl ⟨_,t,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [t5,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨f6 E i|||f6 E j,?_,v5 hl hN _ _ ?_⟩
    . by_cases k:f6 E i|||f6 E j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f6 E i|||f6 E j=Z
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with v | u | t
          . left;rw [v,Nat.zero_or];exact e j
          . rw [u,Nat.or_comm,Ac (hi j)] at f;exact absurd rfl f
          . rcases e j with s | q | p
            . left;rw [s,Nat.or_zero];exact e i
            . rw [q,Ac (hi i)] at f;exact absurd rfl f
            . by_cases he:f6 E i=f6 E j
              . left;rw [he,Nat.or_self];exact e j
              . exact Or.inr (Or.inl ⟨_,t,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [t5,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨Z^^^f6 E i,?_,v5 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | m
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:Z^^^f6 E i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:Z^^^f6 E i=Z
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f6 E i,m,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,t5,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,l r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def E7 (gs:List Gate) (E:List (List Bool)):List (List Bool):=gs.foldl (fun E g=>E.map (fun w=>step w g)) E
theorem Nf (gs:List Gate) :
  ∀ E,E7 gs E=E.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro E;simp [E7]
 | cons g gs ih=>intro E;show E7 gs (E.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Ng (h:ℕ) (gs:List Gate) (hg:∀ g ∈ gs,Q6 g)
  (q:h≠0) (p:h≠Z) :
  ∀ (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),(∀ w ∈ E,w.length=L)->E.length=i2 ->
   (∀ i,i7 Z av (f6 E i))->∀ o,f6 (E7 gs E) o=h ->
   j0 (d5 Z) (f1 Z) h gs.length (t7 gs) av:=by
 induction gs with
 | nil =>
  intro L E av _ _ e o ho
  rcases (ho ▸ e o) with h0 | h1 | m
  . exact absurd h0 q
  . exact absurd h1 p
  . exact m
 | cons g gs ih =>
  intro L E av hl hN e o ho;obtain ⟨z,hz,j⟩:=Lu hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,n,rfl⟩:=mem_map.mp hw;simp [step,hl w0 n]
  have hN':(E.map (fun w=>step w g)).length=i2:=by simp [hN]
  have f:t7 gs<=t7 (g::gs):=by
   unfold t7;rw [List.filter_cons];split_ifs <;> simp
  rw [length_cons]
  rcases hz with r | ⟨a,ha,b,hb,s,hz⟩ | ⟨l,a,ha,hz⟩
  . have hinv':∀ i,i7 Z av (f6 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [j];exact r
     . rw [Q4 hl g hi];exact e i
    exact Or.inl (y7 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,i7 Z (insert z av) (f6 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [j];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [Q4 hl g hi]
       rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,s,z,hz,
     y7 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,i7 Z (insert z av) (f6 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [j];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [Q4 hl g hi]
       rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:t7 (g::gs)=t7 gs+1:=by
     unfold t7;rw [List.filter_cons,if_pos (by simp [Ae,l])];simp
    have k:t7 (g::gs) - 1=t7 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     k.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Pg:v8.length=i2:=by decide +kernel
lemma Ad:∀ w ∈ v8,w.length=12:=by decide +kernel
lemma X9:g9≠0/\g9≠Z/\g9&&&Z=g9:=by decide +kernel
lemma Oc:(List.range 12).all (fun i =>
 let x:=f6 v8 i
 beq x 0||beq x Z||(a4.map (fun u=>land u Z)).contains x)=true:=by decide +kernel
def H5 (i j w:Nat):Nat:=G3 (Nat.pow 2 i) fun pi=>G3 (Nat.pow 2 j) fun pj=>Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma eO (i j w:Nat):H5 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold H5;rw [x9,x9,J3,J3];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Je (i j w k:Nat) :
  (H5 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [eO]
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
def k5:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>H5 i j (k5 xs w)
def O0:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (O0 xs)
theorem D0 (xs:List (Nat×Nat)) (w k:Nat) :
  (k5 xs w).testBit k=w.testBit (O0 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Je i j _ k).trans (ih _)
theorem Jb (xs:List (Nat×Nat)):Function.Injective (k5 xs):=by
 intro x y eq;apply Nat.eq_of_testBit_eq;intro k;obtain ⟨j,rfl⟩:=(O0 xs).surjective k;simpa only [D0] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Ja (xs:List (Nat×Nat)) (a b:Nat) :
  k5 xs (a&&&b)=k5 xs a&&&k5 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [D0,Nat.testBit_land]
theorem Jk (xs:List (Nat×Nat)) (a b:Nat) :
  k5 xs (a|||b)=k5 xs a|||k5 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [D0,Nat.testBit_lor]
theorem Jc (xs:List (Nat×Nat)) (a b:Nat) :
  k5 xs (a^^^b)=k5 xs a^^^k5 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [D0,Nat.testBit_xor]
theorem Iu (xs:List (Nat×Nat)):k5 xs 0=0:=by
 apply Nat.eq_of_testBit_eq;intro j;simp [D0]
theorem V5 (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  j0 (d5 m) (f1 m) g k nu s ->
  j0 (d5 (k5 xs m)) (f1 (k5 xs m))
   (k5 xs g) k nu (s.image (k5 xs)):=by
 let f:=k5 xs
 have fi:Function.Injective f:=Jb xs;have z0:f 0=0:=Iu xs;have i {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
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
      . exact Finset.mem_insert.mpr (Or.inl (Ja xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Jk xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,i pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Jc xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def j5 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def N (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=¬ j0 (d5 M) (f1 M) (g9&&&M) k 1 (j5 M A)
def x6:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::x6 xs (am/2) else x6 xs (am/2)
def B (am:ℕ):List ℕ:=x6 a4 am
theorem Iw {M k:ℕ} (h:c5 M k):N M a4 k:=h
theorem X3 {M k:ℕ} (h:N M a4 k):c5 M k:=h
theorem Nj {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):j5 M A ⊆ j5 M A':=by
 intro x hx;simp only [j5,Finset.mem_filter,List.mem_toFinset,mem_map] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem V6 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':N M A' k):N M A k :=
 fun hb=>h' (A5 hb (Nj h))
theorem Im {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':N M A' k):N M A k :=
 V6 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem H4 (L:List ℕ):∀ (am a:ℕ),a ∈ x6 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [x6] at ha
 | cons x xs ih =>
  intro am a ha;simp only [x6] at ha;split_ifs at ha
  . rcases mem_cons.mp ha with rfl | h'
    . exact mem_cons.mpr (Or.inl rfl)
    . exact mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Hw (am:ℕ) {M k:ℕ} (h:c5 M k):N M (B am) k :=
 V6 (fun a ha=>H4 a4 am a ha) h
def a3 (M:ℕ) (A:List ℕ) (K:ℕ) (e:List ℕ):Prop:=∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ j5 M A->(∀ r ∈ e,r&&&M ∈ S)->¬ l7 (d5 M) (f1 M) (g9&&&M) 1 0 zs S
theorem M0 {M K:ℕ} {A:List ℕ} (h:a3 M A K []) :
  N M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Jj hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
theorem Ju (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:a3 M A' K req) (h2:a3 M A K (w::req)):a3 M A K req:=by
 intro zs S i hS e f
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S i hS ?_ f
   intro r hr
   rcases mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact e r hr'
 . refine h1 zs S i ?_ e f
   intro x hx;have hxA:=hS hx;simp only [j5,Finset.mem_filter,List.mem_toFinset,mem_map] at hxA ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=List.all_eq_true.mp hA a ha
   simp only [or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | h
   . exact absurd hx hw
   . exact h
def E8 (M:ℕ) (e:List ℕ) (l:List E):Bool:=e.all (fun r=>(l.map E.tt).contains (land r M))
def k9 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=r9 M target (List.range i2)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (r7 raw []).map (C3 pairs lanes)
def v0 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (e:List E)
  (A:List ℕ):Bool :=
 let pairs:=r9 M target (List.range i2)
 beq (land M Z) M &&
 beq target (land g9 M)&&!beq target 0&&!beq target M &&
 beq ngoal (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq guard (e7 lanes.length) &&
 beq binit (j9 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g9 p.1) 0&&!beq (land g9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map E.tt).Nodup &&
 e.all (B3 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map E.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def a6 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=r9 M target (List.range i2)
 beq (land M Z) M &&
 beq target (land g9 M)&&!beq target 0&&!beq target M &&
 beq ngoal (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq guard (e7 lanes.length) &&
 beq binit (j9 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g9 p.1) 0&&!beq (land g9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
theorem Jp (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (e:List E)
  (A:List ℕ) :
  v0 M target ngoal m60 guard binit K lanes e A =
   (a6 M target ngoal m60 guard binit K lanes &&
   decide (e.map E.tt).Nodup &&
   e.all (B3 M (r9 M target (List.range i2)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map E.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem Y7:∀ (xs e:List ℕ) (y:ℕ),y ∈ r7 xs e<->y ∈ xs\/y ∈ e:=by
 intro xs
 induction xs with
 | nil=>intro e y;simp [r7]
 | cons x xs ih =>
  intro e y
  by_cases hc:e.contains x=true
  . have hx:x ∈ e:=List.contains_iff_mem.mp hc
    rw [r7,if_pos hc,ih,mem_cons];constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [r7,if_neg hc,ih,mem_cons,mem_cons]
    tauto
theorem Jq:∀ (xs e:List ℕ),e.Nodup->(r7 xs e).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro e h;rw [r7];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro e h
  by_cases hc:e.contains x=true
  . rw [r7,if_pos hc];exact ih e h
  . rw [r7,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Pt (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(C3 pairs lanes w).tt=w:=rfl
theorem Nb (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (C3 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Pt]
theorem Z4 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (k9 M target lanes A).map E.tt =
   r7 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Nb _ _ _
theorem Lt {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  B3 M pairs lanes (C3 pairs lanes y)=true:=by
 unfold B3 C3;simp only [hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem Z1 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ k9 M target lanes A) :
  ∃ x ∈ A,w=C3 (r9 M target (List.range i2)) lanes (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only [k9,mem_map] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Y7 _ [] y).mp hy;simp only [List.not_mem_nil,or_false,List.mem_filter,mem_map,and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem N8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a6 M target ngoal m60 guard binit K lanes=true) :
  v0 M target ngoal m60 guard binit K lanes (k9 M target lanes A) A=true:=by
 rw [Jp,h,Bool.true_and];simp only [and_eq_true,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Z4];exact Jq _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=Z1 hw;exact Lt (by rw [g7,g7,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((k9 M target lanes A).map E.tt).contains (land x M))=true
   rw [Z4]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr;apply (Y7 _ _ _).mpr;left;simp only [List.mem_filter,mem_map,and_eq_true,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=Z1 hw;exact List.contains_iff_mem.mpr (mem_map.mpr ⟨x,hx,rfl⟩)
theorem F {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Nk ha hl
theorem Iv {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:a3 M A K req'):a3 M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp e r hr))) hpor
theorem Hq {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K) :
  a3 M A K req:=by
 intro zs S f hS _ e;exact h (A5 (H6 (V2 (m3 e)) f (le_refl 1)) hS)
theorem Y6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (ag:v0 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (am:∀ l ∈ inpw.sublists.filter (fun l=>E8 M req l&&u4 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ l7 (d5 M) (f1 M) target 1 0 zs (l.map E.tt).toFinset) :
  a3 M A K req:=by
 unfold v0 at ag;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,g7,q1,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at ag
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a2,i⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=ag
 have be:target≠0:=fun he=>by simp [he] at ht0_b
 have bd:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=r9 M target (List.range i2)
 have k:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=O3 M target (List.range i2)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j0 (d5 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (j5 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨a1,aw⟩,htp1⟩,au⟩,_⟩:=hL_chk p hp;have t:target&&&p.1=g9&&&p.1:=by
   rw [i,Nat.and_assoc,Nat.and_comm M p.1,a1]
  refine ⟨a1,?_,?_,au,?_⟩
  . rw [t];intro he;simp [he] at aw
  . rw [t];intro he;simp [he] at htp1
  . rw [t];exact hL p hp
 have m:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S j al ax y;rw [<- i] at y
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have aj:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist;have v:(l.map E.tt).Nodup:=by
  have aq:(l.map E.tt).Sublist (inpw.map E.tt):=List.Sublist.map E.tt List.filter_sublist;exact hnd_inpw.sublist aq
 have f:∀ w ∈ l,c7 M pairs lanes w:=fun w hw =>
  H9 (hwf_inpw w (List.mem_filter.mp hw).1)
 have af:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,bb⟩,rfl⟩;exact bb
  . intro b0
    have hx_av:=al b0;simp only [j5,Finset.mem_filter,List.mem_toFinset,mem_map] at hx_av
    rcases hx_av with ⟨⟨u,z,rfl⟩,b2,b1⟩
    rcases hcov_inpw u z with (h0 | h1) | o
    . exact absurd h0 b2
    . exact absurd h1 b1
    . obtain ⟨w,ao,ae⟩:=mem_map.mp o
      exact ⟨w,⟨ao,ae.symm ▸ b0⟩,ae⟩
 have hpor':l7 (d5 M) (f1 M) target 1 0 zs (l.map E.tt).toFinset:=af ▸ y;have htr':=m3 hpor';have ad:l.length<=K+1:=by
  have:=m7 htr'
  rw [List.toFinset_card_of_nodup v,List.length_map] at this;omega
 have hbi:=H0 K lanes (by omega)
  (fun p hp=>⟨(m p hp).1,by have:=(m p hp).2;omega⟩)
 have hsc:=E2 f (by omega)
 have hsub_bi:=k4 lanes.length (j9 K lanes) (e8 l) hbi.1 hsc.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=m _ o
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have ak:p3 (fun M'=>j5 M' A) lanes K 1 (binit - e8 l) l:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=s _ o;have hlb:=m _ o;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,j5 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;have ab:w ∈ inpw:=(List.mem_filter.mp hw).1;obtain ⟨u,z,ap⟩:=mem_map.mp (hsub_inpw w ab);have ba:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- ap,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [ba]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have ar:(binit - e8 l)&&&guard=guard:=by
  rw [hguard];exact A4 (avM_fn:=fun M'=>j5 M' A) s v f ak htr' j
 have bl:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=A3 k f htr';rw [hl,x4] at h1;have ai:0 < pairs.length:=by
     have ay:∃ b < i2,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply be;apply Nat.eq_of_testBit_eq;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i2
      . by_cases aa:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' aa)
        . have av:M.testBit b=false:=Bool.eq_false_iff.mpr aa
          rw [i,Nat.testBit_land,av,Bool.and_false]
      . have aa:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) a2
         rw [Nat.testBit_land,w8] at this;simp [hb'] at this;exact this
        rw [i,Nat.testBit_land,aa,Bool.and_false]
     have az:∃ b < i2,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply bd;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < i2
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
         rw [Nat.testBit_land,w8] at this;simp [hb'] at this;exact this
        rw [i,Nat.testBit_land,aa,Bool.and_false]
     obtain ⟨p,au,bj,bi⟩:=ay;obtain ⟨q,bh,bg,bf⟩:=az;have o:(p,q) ∈ pairs:=by
      simp only [pairs,N2,E0,List.mem_flatMap,mem_map,List.mem_filter,List.mem_range,
       and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨au,bj,bi⟩,q,⟨bh,bg,bf⟩,rfl⟩
     exact List.length_pos_of_mem o
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt ai) (by decide)
    omega
  . rfl
 have bk:u4 m60 guard binit K l=true:=by
  unfold u4;simp only [bl,Bool.not_false,Bool.true_and,and_eq_true,Nat.ble_eq,Nat.beq_eq,g7];refine ⟨⟨⟨ad,ar⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:beq l.length (K+1)
    . simp only [Bool.not_false];exact A3 k f htr'
    . simp only [Bool.not_true];exact y6 k v f htr' j (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact M5 k v f htr' j h
    . rfl
 have ah:E8 M req l=true:=by
  simp only [E8,List.all_eq_true,g7,List.contains_iff_mem];intro r hr;have hrS:=ax r hr;rw [<- af] at hrS;exact List.mem_toFinset.mp hrS
 have ac:l ∈ inpw.sublists.filter (fun l=>E8 M req l&&u4 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨aj,by simp [ah,bk]⟩
 exact am l ac zs j hpor'
theorem If {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A:List ℕ}
  (ae:v0 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (ac:u4 m60 guard binit K inpw=true ->
   !i6 M target ngoal m60 guard K true 0 (sub binit (e8 inpw)) inpw=true) :
  a3 M A K A:=by
 unfold v0 at ae;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,g7,q1,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at ae
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a2,k⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=ae
 have aw:target≠0:=fun he=>by simp [he] at ht0_b
 have av:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=r9 M target (List.range i2)
 have i:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=O3 M target (List.range i2)
 have j:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j0 (d5 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (j5 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z,ao⟩,htp1⟩,am⟩,_⟩:=hL_chk p hp;have t:target&&&p.1=g9&&&p.1:=by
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
 have f:∀ w ∈ inpw,c7 M pairs lanes w:=fun w hw=>H9 (hwf_inpw w hw);have aj:(inpw.map E.tt).toFinset=S:=by
  rw [<- ak]
  ext x;simp only [l,List.mem_toFinset,mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,b0⟩,rfl⟩;exact b0
  . intro au
    have hx_av:=ag au;simp only [j5,Finset.mem_filter,List.mem_toFinset,mem_map] at hx_av
    rcases hx_av with ⟨⟨u,s,rfl⟩,ay,ax⟩
    rcases hcov_inpw u s with (h0 | h1) | r
    . exact absurd h0 ay
    . exact absurd h1 ax
    . obtain ⟨w,ai,ad⟩:=mem_map.mp r
      exact ⟨w,⟨ai,ad.symm ▸ au⟩,ad⟩
 have hpor':l7 (d5 M) (f1 M) target 1 0 zs (inpw.map E.tt).toFinset:=aj ▸ v;have htr':=m3 hpor';have ab:inpw.length<=K+1:=by
  have:=m7 htr'
  rw [List.toFinset_card_of_nodup hnd_inpw,List.length_map] at this;omega
 have hbi:=H0 K lanes (by omega)
  (fun p hp=>⟨(o p hp).1,by have:=(o p hp).2;omega⟩)
 have hsc:=E2 f (by omega)
 have hsub_bi:=k4 lanes.length (j9 K lanes) (e8 inpw) hbi.1 hsc.1 (fun idx e=>by
  have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=o _ r
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have a1:p3 (fun M'=>j5 M' A) lanes K 1 (binit - e8 inpw) inpw:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=j _ r;have hlb:=o _ r;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,j5 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;obtain ⟨u,s,y⟩:=mem_map.mp (hsub_inpw w hw);have az:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- y,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [az]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,s,rfl⟩),h0,h1⟩))
 have al:(binit - e8 inpw)&&&guard=guard:=by
  rw [hguard];exact A4 (avM_fn:=fun M'=>j5 M' A) j hnd_inpw f a1 htr' m
 have bf:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=A3 i f htr';rw [hl,x4] at h1;have af:0 < pairs.length:=by
     have aq:∃ b < i2,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply aw;apply Nat.eq_of_testBit_eq;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i2
      . by_cases aa:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' aa)
        . have an:M.testBit b=false:=Bool.eq_false_iff.mpr aa
          rw [k,Nat.testBit_land,an,Bool.and_false]
      . have aa:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) a2
         rw [Nat.testBit_land,w8] at this;simp [hb'] at this;exact this
        rw [k,Nat.testBit_land,aa,Bool.and_false]
     have ar:∃ b < i2,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply av;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < i2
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
         rw [Nat.testBit_land,w8] at this;simp [hb'] at this;exact this
        rw [k,Nat.testBit_land,aa,Bool.and_false]
     obtain ⟨p,am,bd,bc⟩:=aq;obtain ⟨q,bb,ba,b2⟩:=ar;have r:(p,q) ∈ pairs:=by
      simp only [pairs,N2,E0,List.mem_flatMap,mem_map,List.mem_filter,List.mem_range,
       and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨am,bd,bc⟩,q,⟨bb,ba,b2⟩,rfl⟩
     exact List.length_pos_of_mem r
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt af) (by decide)
    omega
  . rfl
 have be:u4 m60 guard binit K inpw=true:=by
  unfold u4;simp only [bf,Bool.not_false,Bool.true_and,and_eq_true,Nat.ble_eq,Nat.beq_eq,g7];refine ⟨⟨⟨ab,al⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:beq inpw.length (K+1)
    . simp only [Bool.not_false];exact A3 i f htr'
    . simp only [Bool.not_true];exact y6 i hnd_inpw f htr' m (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact M5 i hnd_inpw f htr' m h
    . rfl
 have h1:=X6 (avM_fn:=fun M'=>j5 M' A) aw av i j K true 0
  (binit - e8 inpw) zs inpw hnd_inpw f a1 hpor' m
 rw [<- hngoal,<- hm60,<- hguard] at h1;have h2:=ac be;change !i6 M target ngoal m60 guard K true 0 (binit - e8 inpw) inpw=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem V3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (f:a6 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (e:([⟨0,sub binit (e8 (k9 M target lanes A)),k9 M target lanes A⟩]:List h7).all
   (fun s=>!i6 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a3 M A K A :=
 If (N8 f) hL (fun _=>by simpa using e)
theorem Ii {K m:ℕ}
  (f:a4.all (fun x=>(land x Z==x)&&(x != 0)&&(x != Z))=true)
  (h:a3 Z (B m) K (B m)) (zs:List ℕ) (hk:zs.length<=K) :
  ¬ l7 (d5 Z) (f1 Z) g9 1 0 zs (B m).toFinset:=by
 have e {x:ℕ} (hx:x ∈ B m):x&&&Z=x/\x≠0/\x≠Z:=by
  have hp:=List.all_eq_true.mp f x (H4 a4 m x hx);simpa [and_eq_true,g7,and_assoc] using hp
 have ht:g9&&&Z=g9:=X9.2.2;rw [<- ht];apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx;have hp:=e hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(e hx).1];exact List.mem_toFinset.mpr hx
theorem b3 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':N M A' k):N M A k:=Im h h'
theorem b5 (am:ℕ) {M k:ℕ} (h:c5 M k):N M (B am) k:=Hw am h
theorem b8 {M k:ℕ} (h:c5 M k):N M a4 k:=h
theorem e3 {M k:ℕ} (h:N M a4 k):c5 M k:=h
theorem g4 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:a3 M A' K req) (h2:a3 M A K (w::req)):a3 M A K req:=Ju w hA h1 h2
theorem g3 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:a3 M A K req'):a3 M A K req:=Iv e h
theorem y3 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K):a3 M A K req:=Hq req h
theorem r0 {M K:ℕ} {A:List ℕ} (h:a3 M A K []):N M A K:=M0 h
theorem j1 {a b:Bool} (h:(a&&b)=true):a=true:=(and_eq_true a b ▸ h).1
theorem j2 {a b:Bool} (h:(a&&b)=true):b=true:=(and_eq_true a b ▸ h).2
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=j1 (j1 (j1 h))
theorem J {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=j2 (j1 (j1 h))
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=j2 (j1 h)
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=j2 h
def J0 (M:ℕ) (A:List ℕ):List ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma V0 {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ J0 M A<->x ∈ j5 M A:=by
 simp only [J0,j5,List.mem_filter,mem_map,Finset.mem_filter,List.mem_toFinset,
  and_eq_true,Bool.not_eq_true',Nat.beq_eq,g7]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def U (n:ℕ):List (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::U (n/4096)
def O (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool:=beq (k5 xs M) M'&&beq (k5 xs (land g9 M)) (land g9 M')&&(J0 M A).all (fun x=>(J0 M' A').contains (k5 xs x))
theorem V {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:O xs M M' A A'=true)
  (h:N M' A' k):N M A k:=by
 unfold O at e;simp only [and_eq_true,Nat.beq_eq,g7,List.all_eq_true,List.contains_iff_mem] at e;obtain ⟨⟨hM,hT⟩,h12⟩:=e;intro hb;have hb':=V5 xs M (g9&&&M) k 1 (j5 M A) hb;rw [hM,hT] at hb';apply h;apply A5 hb';intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact V0.mp (h12 x (V0.mpr hx))
lemma N6:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(x6 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [List.nodup_cons] at e;unfold x6;split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun f=>e.1 (H4 xs (m/2) x f),N6 xs (m/2) e.2⟩
  . exact N6 xs (m/2) e.2
def d9 (M_sub K_sub K:ℕ) (A:List ℕ):Bool:=beq (land M_sub Z) M_sub&&!beq (land g9 M_sub) 0&&!beq (land g9 M_sub) M_sub&&ble K ((A.filter (fun u=>e9 M_sub u)).length+K_sub)
theorem e5 {M_sub K_sub K m:ℕ}
  (r:a4.all (fun x=>(land x Z==x)&&(x != 0)&&(x != Z))=true)
  (a2:a4.Nodup)
  (e:d9 M_sub K_sub K (B m)=true)
  (hL:N M_sub (B m) K_sub) :
  a3 Z (B m) K (B m):=by
 unfold d9 at e;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,g7] at e;obtain ⟨⟨⟨n,q⟩,ht1_b⟩,hlen_ge⟩:=e;have a1:g9&&&M_sub≠0:=fun h=>by simp [h] at q
 have z:g9&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:g9&&&Z=g9:=X9.2.2;have j {x:ℕ} (hx:x ∈ B m):x&&&Z=x/\x≠0/\x≠Z:=by
  have hp:=List.all_eq_true.mp r x (H4 a4 m x hx);simpa [and_eq_true,g7,and_assoc] using hp
 intro zs S hzs_le l y o;rw [ht] at o;have v:S=(B m).toFinset:=by
  ext x
  constructor
  . intro hx
    have hav:=l hx;simp only [j5,Finset.mem_filter,List.mem_toFinset,mem_map] at hav
    rcases hav with ⟨⟨u,hu,rfl⟩,_,_⟩
    rw [(j hu).1];exact List.mem_toFinset.mpr hu
  . intro hx
    have hu:=List.mem_toFinset.mp hx;have hr:=y x hu
    rwa [(j hu).1] at hr
 subst v;have htr:=m3 o;have k:∀ t ∈ (B m).toFinset,i7 M_sub (j5 M_sub (B m)) (t&&&M_sub):=by
  intro t p;have hu:=List.mem_toFinset.mp p
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,aa⟩:=V1 n a1 z zs 1 (B m).toFinset (j5 M_sub (B m)) htr k;have s:(B m).Nodup:=N6 a4 m a2;have i:((B m).toFinset.filter (fun w=>e9 M_sub w=true)) =
   ((B m).filter (fun w=>e9 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>e9 M_sub w=true)).card =
   ((B m).filter (fun w=>e9 M_sub w)).length:=by
  rw [i,List.toFinset_card_of_nodup (s.filter _)]
 have f:mc<=K_sub:=by omega
 exact hL (H6 aa f (le_refl 1))
def A6 (f e K:ℕ) (h:List ℕ) (M:ℕ) :
  List E->List ℕ->ℕ->ℕ->ℕ->List E->List h7
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List h7) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List h7) [] [⟨0,pz,l⟩]
      (Bool.rec
       (Bool.rec true (p4 f l) (beq len K))
       (beq (a8 false l) f)
       (beq len (K+1))))
    (!acc.isEmpty&&beq cut1 f)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List h7) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List h7)
       (Bool.rec (motive:=fun _=>List h7) []
        (A6 f e K h M ws sufsTl len pz cut1 acc)
        (beq (lor cut1 suf) f))
       []
       (h.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List h7) []
       (G3 (sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List h7) []
         (G3 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List h7) []
           (A6 f e K h M ws sufsTl (succ len) pz' cut1' (w::acc))
           (beq (lor cut1' suf) f))
         (beq (land pz' e) e))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def q6 (j f h K:ℕ) (i:List ℕ) (M:ℕ) (e:List E):List h7:=A6 j f K i M e (B5 true e) 0 h 0 []
lemma Lr (l1 l2:List E):e8 (l1++l2)=e8 l1+e8 l2:=by
 induction l1 with
 | nil=>simp [e8]
 | cons w ws ih=>change w.c+e8 (ws++l2)=(w.c+e8 ws)+e8 l2;omega
lemma Nh {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c7 M pairs lanes w) (r:ℕ) (hr:pairs.length<=r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,q4,q3];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma M2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List E} (e:∀ w ∈ ws,c7 M pairs lanes w) (r:ℕ) (hr:pairs.length<=r) :
  (a8 d ws).testBit r=false:=by
 rw [k6];simp only [List.any_eq_false];intro w hw;have h1:=Nh (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(e w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma V4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (f:∀ w ∈ ws,c7 M pairs lanes w) (h:a8 false ws=2^pairs.length - 1) :
  a8 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,k6,List.any_eq_true] at hf;obtain ⟨w,hw,e⟩:=hf;rw [k6,List.any_eq_true];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,Nat.testBit_land,and_eq_true] at e
   exact e.2
 . have i:pairs.length<=r:=by omega
   rw [M2 f r i,Nat.testBit_two_pow_sub_one];simp [hr]
lemma U8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List E} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,c7 M pairs lanes w) (f:∀ w ∈ ws,c7 M pairs lanes w)
  (e:a8 true (l1++l2)=2^pairs.length - 1) :
  lor (a8 true l1) (a8 true ws)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;change ((a8 true l1)|||(a8 true ws)).testBit r=_;rw [Nat.testBit_lor]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,w7,Nat.testBit_lor,or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [k6,List.any_eq_true] at h2
     obtain ⟨w,hw,l⟩:=h2;have k:(a8 true ws).testBit r=true:=by
      rw [k6,List.any_eq_true];exact ⟨w,i.subset hw,l⟩
     rw [k,Bool.or_true]
 . have j:pairs.length<=r:=by omega
   rw [M2 h r j,M2 f r j,Nat.testBit_two_pow_sub_one];simp [hr]
lemma Ir {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K<=15) (f:∀ p ∈ lanes,1<=p.2/\p.2<=16+K)
  {p q:List E} (h:∀ w ∈ p,c7 M pairs lanes w) (j:∀ w ∈ q,c7 M pairs lanes w)
  (l:(p++q).length<=K+1)
  (hg:(j9 K lanes - e8 (p++q))&&&e7 lanes.length=e7 lanes.length) :
  (j9 K lanes - e8 p)&&&e7 lanes.length=e7 lanes.length:=by
 have hbi:=H0 K lanes (by omega)
  (fun r hr=>⟨(f r hr).1,by have:=(f r hr).2;omega⟩)
 have i:∀ w ∈ p++q,c7 M pairs lanes w:=fun w hw=>by
  rcases mem_append.mp hw with hp | hq
  . exact h w hp
  . exact j w hq
 have hsc_pq:=E2 i (by omega)
 have hsc_p:=E2 h (by simp at l;omega)
 have hsub_pq:=k4 lanes.length (j9 K lanes) (e8 (p++q)) hbi.1 hsc_pq.1 (fun idx e=>by
  have k:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ k
  rw [hbi.2 idx e,(hsc_pq.2 idx e).1];have:=(hsc_pq.2 idx e).2;omega)
 have hsub_p:=k4 lanes.length (j9 K lanes) (e8 p) hbi.1 hsc_p.1 (fun idx e=>by
  have k:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ k
  rw [hbi.2 idx e,(hsc_p.2 idx e).1];have:=(hsc_p.2 idx e).2;simp at l;omega)
 rw [r4 lanes.length _ hsub_pq.1] at hg;rw [r4 lanes.length _ hsub_p.1];intro idx e;have h1:=hg idx e;rw [hsub_pq.2 idx e,(hsc_pq.2 idx e).1] at h1;rw [hsub_p.2 idx e,(hsc_p.2 idx e).1];have hle_sl:g0 p idx<=g0 (p++q) idx:=by
  clear h1 hsub_pq hsub_p hsc_pq hsc_p hbi hg i h j l
  induction p with
  | nil=>simp [g0]
  | cons w ws ih=>simp only [List.cons_append,g0];exact Nat.add_le_add_left ih _
 omega
lemma U9 {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {ao:List ℕ}
  (aq:K<=15) (ag:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws acc l2:List E),
   l2.Sublist ws ->
   ((acc.reverse++ws).map E.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,c7 M pairs lanes w) ->
   E8 M ao (acc.reverse++l2)=true ->
   u4 (2^pairs.length - 1) (e7 lanes.length) (j9 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,j9 K lanes - e8 (acc.reverse++l2),acc.reverse++l2⟩:h7) ∈
    A6 (2^pairs.length - 1) (e7 lanes.length) K ao M ws (B5 true ws)
     acc.length (j9 K lanes - e8 acc.reverse) (a8 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 e _ n _ z
  cases e
  simp only [List.append_nil] at n z ⊢;unfold u4 at z;simp only [and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,g7] at z;obtain ⟨⟨⟨⟨au,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=z;have v:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at au
   | cons _ _=>rfl
  have an:a8 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact V4 n hnc
  unfold A6;have af:(!acc.isEmpty&&beq (a8 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [v,an]
  have ae:Bool.rec
    (Bool.rec true (p4 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
    (beq (a8 false acc.reverse) (2^pairs.length - 1))
    (beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [c8,false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [c8,↓reduceIte]
       have ap:acc.length=K:=Nat.beq_eq.mp h2;simp [ap] at hdj;exact hdj
   . simp only [c8,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [af];change (⟨0,j9 K lanes - e8 acc.reverse,acc.reverse⟩:h7) ∈
   Bool.rec (motive:=fun _=>List h7) [] [⟨0,j9 K lanes - e8 acc.reverse,acc.reverse⟩]
    (Bool.rec
     (Bool.rec true (p4 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
     (beq (a8 false acc.reverse) (2^pairs.length - 1))
     (beq acc.length (K+1)))
  rw [ae];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 e a1 n a2 z;have f:∀ x ∈ acc.reverse,c7 M pairs lanes x:=fun x hx=>n x (List.mem_append_left _ hx);have ai:c7 M pairs lanes w:=n w (List.mem_append_right _ (List.mem_cons_self))
  have i:∀ x ∈ ws,c7 M pairs lanes x:=fun x hx=>n x (List.mem_append_right _ (List.mem_cons_of_mem _ hx));have aj:∀ x ∈ acc.reverse++l2,c7 M pairs lanes x:=fun x hx=>by
   rcases mem_append.mp hx with ha | hl
   . exact f x ha
   . exact n x (List.mem_append_right _ (e.subset hl))
  have hok_u:=z;unfold u4 at hok_u;simp only [and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,g7] at hok_u;have h:a8 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact V4 aj hnc
  rw [Lp true (w::ws)];unfold A6;simp only [mem_append]
  cases e with
  | cons _ hsub' =>
   left;have q:ao.any (fun r=>beq (land r M) w.tt)=false:=by
    cases hr_any:ao.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso
      obtain ⟨r,ak,al⟩:=List.any_eq_true.mp hr_any;have hreq_all:=List.all_eq_true.mp a2 r ak;rw [List.contains_iff_mem] at hreq_all;have aa:land r M=w.tt:=Nat.beq_eq.mp al;rw [aa] at hreq_all;rw [List.map_append,List.nodup_append] at a1
      obtain ⟨hnd1,ah,am⟩:=a1;rw [List.map_cons,List.nodup_cons] at ah;rw [List.map_append,mem_append] at hreq_all
      rcases hreq_all with u | y
      . exact am w.tt u w.tt (List.mem_cons_self) rfl
      . exact ah.1 ((List.Sublist.map E.tt hsub').subset y)
   have j:lor (a8 true acc.reverse) (a8 true ws)=2^pairs.length - 1 :=
    U8 hsub' f i h
   simp only [q,j,Nat.beq_refl,c8,false_eq_true,↓reduceIte];have hnd':((acc.reverse++ws).map E.tt).Nodup:=by
    have o:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact a1.sublist (o.map E.tt)
   have hwf':∀ x ∈ acc.reverse++ws,c7 M pairs lanes x:=fun x hx=>by
    rcases mem_append.mp hx with ha | ar
    . exact f x ha
    . exact i x ar
   exact ih acc l2 hsub' hnd' hwf' a2 z
  | cons_cons _ hsub' =>
   rename_i l2';right;have m:ble (succ acc.length) (K+1)=true:=by
    apply Nat.ble_eq.mpr;have hl:=hok_u.1.1.1.2;simp only [length_append,List.length_reverse,length_cons] at hl;omega
   have l:(w::acc).reverse++l2'=acc.reverse++(w::l2'):=by simp
   have ac:e8 (w::acc).reverse=e8 acc.reverse+w.c:=by
    rw [List.reverse_cons,Lr];change e8 acc.reverse+(w.c+0)=_;omega
   have ad:sub (j9 K lanes - e8 acc.reverse) w.c =
     j9 K lanes - e8 (w::acc).reverse:=by
    rw [ac];exact Nat.sub_sub _ _ _
   have k:∀ x ∈ (w::acc).reverse,c7 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact f x ha
    . exact ai
   have hwf_l2':∀ x ∈ l2',c7 M pairs lanes x:=fun x hx=>i x (hsub'.subset hx);have s:(j9 K lanes - e8 (w::acc).reverse)&&&e7 lanes.length =
     e7 lanes.length:=by
    apply Ir aq ag k hwf_l2'
    . rw [l];exact hok_u.1.1.1.2
    . rw [l];exact hok_u.1.1.2
   have t:lor (a8 true acc.reverse) w.s1=a8 true (w::acc).reverse:=by
    rw [List.reverse_cons,w7];change (a8 true acc.reverse)|||w.s1=(a8 true acc.reverse)|||(w.s1|||0);simp
   have j:lor (a8 true (w::acc).reverse) (a8 true ws)=2^pairs.length - 1:=by
    apply U8 hsub' k i;rw [l];exact h
   simp only [m,c8,↓reduceIte,x9,ad,g7,s,Nat.beq_refl,t,j];have hnd':(((w::acc).reverse++ws).map E.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using a1
   have hwf':∀ x ∈ (w::acc).reverse++ws,c7 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using n
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [l];exact a2) (by rw [l];exact z)
   simpa [l] using hres
theorem Jl {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (t:v0 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (ab:(q6 m60 guard binit K req M inpw).all
   (fun s=>!i6 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a3 M A K req:=by
 have hchk0:=t;unfold v0 at t;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,g7,q1,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at t
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ae⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,k⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=t
 have ak:target≠0:=fun he=>by simp [he] at ht0_b
 have aj:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=r9 M target (List.range i2)
 have a2:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=O3 M target (List.range i2)
 have i:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j0 (d5 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (j5 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨o,ag⟩,htp1⟩,al⟩,_⟩:=k p hp;have j:target&&&p.1=g9&&&p.1:=by
   rw [ae,Nat.and_assoc,Nat.and_comm M p.1,o]
  refine ⟨o,?_,?_,al,?_⟩
  . rw [j];intro he;simp [he] at ag
  . rw [j];intro he;simp [he] at htp1
  . rw [j];exact hL p hp
 have f:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(k p hp).1.2,(k p hp).2⟩;have n:∀ w ∈ inpw,c7 M pairs lanes w:=fun w hw=>H9 (hwf_inpw w hw);apply Y6 hchk0 hL;intro l hl zs z hpor';obtain ⟨m,v⟩:=List.mem_filter.mp hl
 have h:l.Sublist inpw:=List.mem_sublists.mp m;obtain ⟨a1,af⟩:=and_eq_true _ _ ▸ v;have q:(⟨0,binit - e8 l,l⟩:h7) ∈ q6 m60 guard binit K req M inpw:=by
  unfold q6;rw [hm60,hguard,hbinit];have h1:=U9 hK15 f inpw [] l h
   (by simpa using hnd_inpw) (by simpa using n)
   (by simpa using a1) (by simpa [hm60,hguard,hbinit] using af)
  simpa [e8,a8] using h1
 have x:∀ w ∈ l,c7 M pairs lanes w:=fun w hw=>n w (h.subset hw);have y:(l.map E.tt).Nodup:=hnd_inpw.sublist (h.map E.tt);have htr':=m3 hpor';have hcard_l:l.length<=K+1:=by
  have:=m7 htr'
  rw [List.toFinset_card_of_nodup y,List.length_map] at this;omega
 have hbi:=H0 K lanes (by omega)
  (fun p hp=>⟨(f p hp).1,by have:=(f p hp).2;omega⟩)
 have hsc:=E2 x (by omega)
 have hsub_bi:=k4 lanes.length (j9 K lanes) (e8 l) hbi.1 hsc.1 (fun idx e=>by
  have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ r
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have aa:p3 (fun M'=>j5 M' A) lanes K 1 (binit - e8 l) l:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=i _ r;have hlb:=f _ r;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,j5 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;obtain ⟨u,ac,ad⟩:=mem_map.mp (hsub_inpw w (h.subset hw));have ah:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- ad,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [ah]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,ac,rfl⟩),h0,h1⟩))
 have h1:=X6 (avM_fn:=fun M'=>j5 M' A) ak aj a2 i K true 0
  (binit - e8 l) zs l y x aa hpor' z
 rw [<- hngoal,<- hm60,<- hguard] at h1;have h2:=List.all_eq_true.mp ab ⟨0,binit - e8 l,l⟩ q;change !i6 M target ngoal m60 guard K true 0 (binit - e8 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem f2 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (f:a6 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (e:(q6 m60 guard binit K req M (k9 M target lanes A)).all
   (fun s=>!i6 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a3 M A K req :=
 Jl (N8 f) hL e
theorem d6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (f:a6 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (e:(q6 m60 guard binit K [] M (k9 M target lanes A)).all
   (fun s=>!i6 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  N M A K :=
 M0 (f2 f hL e)
theorem p8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (f:a6 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,c5 p.1 (p.2 - 1))
  (e:(q6 m60 guard binit K [] M (k9 M target lanes a4)).all
   (fun s=>!i6 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  c5 M K :=
 X3 (d6 f (fun p hp=>Iw (hL p hp)) e)
theorem Hv {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {e:List E}
  (hI:e=k9 M target lanes A)
  (h:a6 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (f:([⟨0,sub binit (e8 e),e⟩]:List h7).all
   (fun s=>!i6 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a3 M A K A:=by
 subst hI;exact V3 h hL f
theorem Jd {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {f:List E}
  (hI:f=k9 M target lanes A)
  (h:a6 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (e:(q6 m60 guard binit K [] M f).all
   (fun s=>!i6 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  N M A K:=by
 subst hI;exact d6 h hL e
noncomputable abbrev J2 (cell target ngoal m60 guard k:ℕ) (s:h7):Bool :=
 !i6 cell target ngoal m60 guard k true s.ls s.pz s.ws
noncomputable abbrev Q5 (cell target ngoal m60 guard k:ℕ) (q:Bool×h7):Bool :=
 !i6 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
noncomputable abbrev b4 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (q6 M60 GD BI K req M (k9 M T L A)).all (J2 M T NG M60 GD K)
theorem Kp {K m60 ngoal:ℕ} {n:List ℕ}
  (v:a6 Z g9 ngoal m60 0 0 K []=true)
  (q:a4.all (fun x=>(land x Z==x)&&(x != 0)&&(x != Z))=true)
  (u:(q6 m60 0 0 K [] Z (k9 Z g9 [] a4)).all
   (fun s=>n.any (fun m=>s.ws.map E.tt==B m))=true)
  (t:∀ m ∈ n,a3 Z (B m) K (B m)) :
  c5 Z K:=by
 have hchkA:=N8 (A:=a4) v;have hchk0:=hchkA;unfold v0 at hchkA;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,g7,q1,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=r9 Z g9 (List.range i2)
 have j:∀ w ∈ k9 Z g9 [] a4,c7 Z pairs [] w :=
  fun w hw=>H9 (hwf_inpw w hw)
 apply X3;apply M0;apply Y6 hchk0 a9;intro l hl zs hz hp;obtain ⟨f,k⟩:=List.mem_filter.mp hl;have p:l.Sublist (k9 Z g9 [] a4):=List.mem_sublists.mp f;obtain ⟨o,r⟩:=and_eq_true _ _ ▸ k;have i:(⟨0,0 - e8 l,l⟩:h7) ∈
   q6 m60 0 0 K [] Z (k9 Z g9 [] a4):=by
  unfold q6;have h1:=U9 (lanes:=[]) hK15 (fun _ h=>by cases h)
   (k9 Z g9 [] a4) [] l p
   (by simpa using hnd_inpw) (by simpa using j)
   (by simpa using o) (by simpa [hm60,e7,j9] using r)
  rw [hm60];simpa [e8,a8,e7,j9] using h1
 have h:=List.all_eq_true.mp u ⟨0,0 - e8 l,l⟩ i;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Ii q (t m hm) zs hz hp
abbrev aF (x:ℕ):=O (U x)
abbrev aN:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev bL:=0x820820820820820820820820820820820820820820820
abbrev bR:=34905131040
abbrev dh:=49404373888
abbrev dm:=0xfffffffffffffffffffffffff
abbrev dn:=8726282760
abbrev dp:=67645734912
abbrev dq:=0xffffffffffffffff
abbrev dr:=4363141380
abbrev ds:=0x7ffffffffffffffffffffffff
abbrev dt:=0x7fffffffffffffff
abbrev du:=17452565520
abbrev dv:=65498505085
abbrev dw:=16515072
abbrev dx:=36517757568
abbrev dy:=50478382016
abbrev dz:=12886616320
abbrev ea:=49404185518
abbrev eb:=1090785345
abbrev ec:=49404182574
abbrev ed:=0x7ffffffff
abbrev ee:=30943165728
abbrev ef:=0xfffffffffffffff
abbrev eg:=0x820820820820820
abbrev eh:=37776311007
abbrev ei:=36516134946
abbrev ej:=1864128
abbrev ek:=49404185472
abbrev el:=0xfffffffff
abbrev em:=64356331520
abbrev en:=61203521145
abbrev eo:=16110121920
abbrev ep:=0x820820820820820820
abbrev er:=2181570690
abbrev es:=48318569280
abbrev et:=30064975136
abbrev eu:=15032443776
abbrev ev:=13958697792
abbrev ew:=0x20820820820
abbrev ex:=65498505024
abbrev ey:=47244643072
abbrev ez:=40812150822
abbrev fa:=35433529949
abbrev fb:=0x820820820820
abbrev fc:=87360
abbrev fd:=63265308672
abbrev fe:=40812308864
abbrev ff:=258048
abbrev fg:=12249984
abbrev fh:=0xffffffffffffffffffffffff
abbrev fj:=45108169344
abbrev fk:=45108166698
abbrev fl:=37591761600
abbrev fm:=12886620416
abbrev fo:=0xfffffffffffffffffffffffffffffffffffffff
abbrev fp:=49392315264
abbrev fq:=40802347392
abbrev fr:=16110120960
abbrev fs:=0x820820820
abbrev ft:=0x7fffffffffffffffffffffffffffffffffff
abbrev fu:=0x1801c12022432842c5
abbrev fv:=10119552
abbrev fw:=45108341376
abbrev fx:=44023585344
abbrev fy:=36517708430
abbrev fz:=15036112896
abbrev ga:=12886477088
abbrev gb:=0x3fffffffffffff
abbrev gc:=0x1411444865c75085494ca58b44d4505935d675975c8df8e2
abbrev gf:=0x407c11c23436444c57c67877c830960a48b78c80d7ce7cf6905118128537947d56d67d765889989a89b89d85e8df
abbrev gg:=9052194
abbrev gh:=0x7808c17c28038848457868478c87c988a80b78c80d84e8cf8907d17927d38148558968d775975a75b8df8e08e1
abbrev gi:=0x3003c138240344434530640738844934a3cb48c54d50e58f5d04d17928538148958d67d76d971b75c85f8a18e2
abbrev gj:=0x401411431447c68c780878984a88b34c44d44f4508d28938147d579685789885981a8db7dc79d85e85f8a18e2
abbrev gk:=0x1814826033047854c864934a7cb78c7cd5ce74f4508d17927d35947158d68977987d98da8db89c81d8a08e1
abbrev gl:=0xfffff
abbrev gm:=60129545728
abbrev gn:=53700403250
abbrev gp:=45108338730
abbrev gq:=1056964608
abbrev gr:=14380470
abbrev gu:=0x820820
abbrev gv:=0x20820
abbrev gw:=68719472640
abbrev gx:=64424759100
abbrev gy:=62292233856
abbrev gz:=52613352561
abbrev gW:=51266908160
abbrev gX:=46182170667
abbrev gY:=15036055552
abbrev gZ:=13962104832
abbrev hE:=0x20820820
abbrev hH:=0x1401431448c67c780878984a88b44c44f4505d25d55d68987d981a8db79c85d85e8a18e2
abbrev hJ:=1597824
abbrev hQ:=0x401c634c4d26587de
abbrev hU:=9318435
abbrev hV:=0xc00813c638734830940a44b84c80d7ce78f8908d15525138588197da79b89c8dd
abbrev hW:=65514495869
abbrev hX:=48330365760
abbrev hY:=45097331328
abbrev hZ:=37776293888
abbrev ia:=36517708416
abbrev ib:=36517707790
abbrev ic:=35433513561
abbrev ie:=26580037632
abbrev ig:=25770007584
abbrev ii:=12886474784
abbrev ij:=9963904
abbrev ik:=9850917
abbrev il:=158080
abbrev im:=13110450
abbrev io:=0x1411431444865c75084c954a58b44d44f4505935d575975b75c8df8e18e2
abbrev ip:=7518056448
abbrev iq:=6444048384
abbrev ir:=3223634624
abbrev it:=0xffffffff
abbrev iu:=0x3ffff
abbrev iv:=47256354816
abbrev iw:=46182173376
abbrev ix:=44023582761
abbrev iy:=40812306432
abbrev iz:=11814088704
abbrev iA:=11717376
abbrev iB:=0x8238a2924924924924
abbrev iC:=0x20820820820820820
abbrev iD:=6124992
abbrev iE:=10385856
abbrev iH:=9054336
abbrev iI:=66572251070
abbrev iJ:=62292233914
abbrev iK:=47244823296
abbrev iM:=42960158760
abbrev iN:=38654855424
abbrev iO:=36515627136
abbrev iP:=35433529920
abbrev iQ:=1714432
abbrev iR:=12886487296
abbrev iS:=12886477056
abbrev iT:=0xa269a69a79e79a69258a18e28e3924a28a28a28a28a28
abbrev iU:=0x8e38a18628a38a2
abbrev iV:=153920
abbrev iW:=104000
abbrev iX:=0x41041040000041040000000001000000041041041041
abbrev iY:=0x41041000040000040040041041000041001041040041
abbrev iZ:=0x41000041041040001000040040001001000001041041
abbrev ja:=0x40001000000000040000000000000000041041041041
abbrev jb:=0x40000001041001001040000000040041041000041000
abbrev jc:=0x40000001040041000000000000001000041000000001
abbrev jd:=0x1040000000000000000040000000041000041000000
abbrev je:=87381
abbrev jf:=13110400
abbrev jg:=11012736
abbrev jh:=0x20820820820820
abbrev ji:=0x40000001000000000001000040040000040000040
abbrev jj:=9666072576
abbrev jk:=0x1041001001001001000000040041040000001000
abbrev jl:=0x41041040001000000040001041041041041041
abbrev jm:=53700406400
abbrev jn:=47256174636
abbrev jo:=46182346795
abbrev jp:=45108166656
abbrev jq:=26843649625
abbrev jr:=12848241
abbrev js:=0x7927d38148558968d77987d981a85b89c8dd
abbrev jt:=0x7867c780884988a8cb7987d981a85b89c8dd
abbrev ju:=0x10228840e59471a8a0
abbrev jv:=9963942
abbrev jw:=9853248
abbrev jx:=9701733
abbrev jy:=5975328
abbrev jz:=1864135
abbrev jA:=9586944
abbrev jB:=7190208
abbrev jC:=4981952
abbrev jD:=1863680
abbrev jE:=13847860
abbrev jF:=11184768
abbrev jG:=10535552
abbrev jH:=0x1422c848c4cd5ce54f59051175a8e0
abbrev jI:=0x1414865c750854958a4cb44d7598df
abbrev jJ:=0xc12473cd7928538147d58968d76d9
abbrev jK:=278720
abbrev jL:=70912
abbrev jM:=66588503936
abbrev jN:=66572251008
abbrev jO:=62292471482
abbrev jP:=61203287673
abbrev jQ:=60129545784
abbrev jR:=59070447040
abbrev jS:=57996438912
abbrev jT:=55834791220
abbrev jU:=54774414528
abbrev jV:=54774411315
abbrev jW:=53687296050
abbrev jX:=50478189504
abbrev jY:=49404370944
abbrev jZ:=48330365805
abbrev kc:=48330362925
abbrev kd:=45097159296
abbrev ke:=42960322560
abbrev kf:=39728601408
abbrev kg:=37776310272
abbrev kh:=37590282275
abbrev kk:=36507271808
abbrev kl:=35444277853
abbrev km:=34359788060
abbrev kn:=33294251968
abbrev ko:=32220243840
abbrev kp:=31138633536
abbrev kq:=30943162368
abbrev kr:=30070218016
abbrev ks:=30064975104
abbrev kt:=30064971040
abbrev ku:=28360310784
abbrev kv:=27924104832
abbrev kx:=27917289088
abbrev ky:=26843547200
abbrev kz:=9439524
abbrev kA:=8405142
abbrev kB:=8405120
abbrev kC:=3994560
abbrev kD:=3728256
abbrev kE:=1585408
abbrev kF:=8590458912
abbrev kG:=4296681728
abbrev kH:=13844532
abbrev kI:=13315250
abbrev kJ:=10226151
abbrev kK:=10117158
abbrev kL:=0x249228638e38e49248e38a1
abbrev kM:=0x20820820820820820820820
abbrev kN:=0x8e38248618a2924924924
abbrev kO:=0x820820820820820820820
abbrev kP:=0x7ffffff
abbrev kQ:=9320640
abbrev kR:=667680
abbrev kS:=B 4093
abbrev kT:=B 4091
abbrev kU:=B 4094
abbrev kV:=B 3069
abbrev kW:=B 3071
abbrev kX:=B 4063
abbrev kY:=B 4029
abbrev kZ:=B 3839
abbrev la:=B 3967
abbrev lc:=B 2047
abbrev ld:=B 2045
abbrev lf:=B 3581
abbrev lg:=B 3837
abbrev lh:=B 3965
abbrev li:=B 4079
abbrev lj:=B 4031
abbrev lk:=B 4087
abbrev ll:=B 3583
abbrev lm:=B 3055
abbrev ln:=B 4030
abbrev lp:=B 3966
abbrev lq:=B 3935
abbrev lr:=B 3838
abbrev lu:=B 3582
abbrev lv:=B 3063
abbrev lw:=B 3039
abbrev lx:=B 3053
abbrev ly:=[dr,dn,bR]
abbrev lz:=[4032,ff,dw,dp,dr,dn,bR]
abbrev lA:=[ff,dw,dp,dr,dn,bR]
abbrev lB:=[dw,dp,dr,dn,bR]
abbrev lC:=[4032,ff,dw,dp]
abbrev lD:=[dn,bR]
abbrev lE:=[er,dr,dn,bR]
abbrev lF:=[dr,dn,du,bR]
abbrev lG:=[dp,dr,dn,bR]
abbrev lH:=[4032,dw,dp]
abbrev lI:=[dn,du,bR]
abbrev lJ:=[dw,dp]
lemma e0:a4.all (fun x=>(Nat.land x Z==x)&&(x != 0)&&(x != Z))=true:=by decide +kernel
lemma e6:a4.Nodup:=by decide +kernel
abbrev Ho:List (ℕ×ℕ):=[]
abbrev Hp:List (ℕ×ℕ):=[]
abbrev Gh:List (ℕ×ℕ):=[]
abbrev Gi:List (ℕ×ℕ):=[]
abbrev Gj:List (ℕ×ℕ):=[]
abbrev Gk:=[(ej,6),(1835463,4)]
abbrev Gl:=[(fz,6),(gZ,6),(iz,6),(ip,6)]
abbrev At:List (ℕ×ℕ):=[]
abbrev He:List (ℕ×ℕ):=[]
abbrev Aj:=[(ei,5)]
abbrev Dz:=[(ej,6),(ev,6),(eu,6),(kC,7),(fr,8),(29120,4),(ev,7)]
abbrev Ea:=[(ej,6),(ev,6),(eu,6),(kC,7),(fr,8),(29120,4)]
abbrev Gm:List (ℕ×ℕ):=[]
abbrev Gn:=[(fc,4)]
abbrev Go:=[(11182122,5)]
abbrev Dd:=[(kz,4)]
abbrev Df:=[(jx,6)]
abbrev Dw:=[(gm,5),(104025,4),(gz,6),(jq,6),(fx,6),(ix,6),(jP,8)]
abbrev Az:=[(jf,5)]
abbrev Ef:=[(gm,5),(gz,5),(jq,6),(fx,6),(jQ,7)]
abbrev Eg:=[(gm,5),(gz,5),(jq,6),(fx,6)]
abbrev Gp:=[(ej,6)]
abbrev Gq:List (ℕ×ℕ):=[]
abbrev Du:=[(kH,6),(im,6),(91542,5),(jv,6),(kK,6),(kI,7),(jE,7),(fv,6),(il,5),(91520,5)]
abbrev Eb:=[(kH,6),(im,6),(91542,5),(jv,6),(kK,6),(kI,7),(jE,7),(fv,6),(hJ,5),(il,5)]
abbrev Ec:=[(kH,6),(im,6),(91542,5),(jv,6),(kK,6),(kI,7),(jE,7),(fv,6)]
abbrev Gr:=[(fv,6),(iA,5),(jF,5),(kD,5)]
abbrev Gs:=[(91542,5),(gr,9),(iA,5),(jF,5),(kD,5),(12247086,7),(15208122,7),(15974460,7),(fg,7)]
abbrev Gt:List (ℕ×ℕ):=[]
abbrev Gu:=[(fv,8)]
abbrev Gv:=[(fg,9)]
abbrev Gw:List (ℕ×ℕ):=[]
abbrev Gx:=[(fj,8)]
abbrev Gy:=[(ek,9)]
abbrev Gz:=[(fg,9)]
abbrev Ha:=[(ek,9)]
abbrev Hb:List (ℕ×ℕ):=[]
abbrev Hc:=[(fg,7),(ey,5),(il,5),(ij,5),(iH,5),(fp,8),(fj,6),(hY,6)]
abbrev Hd:=[(jD,5),(hJ,5)]
abbrev Ak:=[(iM,5),(10740039690,5),(45108338688,7),(45097328682,7),(10737459210,5),(ke,5)]
abbrev Al:=[(kz,5),(ij,5),(38654708004,5),(ey,5),(fj,6),(47244643116,7),(jv,7),(ec,9),(kd,5),(jg,5)]
abbrev Am:=[(ek,9)]
abbrev An:List (ℕ×ℕ):=[]
abbrev Av:=[(gg,4)]
abbrev Ao:=[(gm,5),(jf,5),(kx,4),(kv,6)]
abbrev Ap:=[(ek,9)]
abbrev Aq:=[(ek,9)]
abbrev Ar:=[(ij,5),(ey,5),(fj,6),(11537196,5),(12061614,7)]
abbrev As:=[(iJ,10)]
abbrev Au:=[(1331520,4)]
abbrev Aw:=[(13312050,5),(jW,6)]
abbrev Ax:=[(gm,5),(fc,5),(iW,4),(ky,4),(kp,8),(61203521088,8)]
abbrev Ay:=[(ex,10)]
abbrev Ba:=[(ey,5),(kd,5),(il,5),(iK,7),(fq,7)]
abbrev Bb:=[(fp,9)]
abbrev Bc:=[(ex,10)]
abbrev Bd:=[(fx,6),(iV,5),(ev,7)]
abbrev Be:=[(es,9)]
abbrev Bf:=[(ex,10)]
abbrev Bg:=[(es,9)]
abbrev Bh:=[(ex,10)]
abbrev Dx:=[(ey,5),(gm,5),(55834787892,6),(jT,7),(jQ,7),(51539610672,5)]
abbrev Dy:=[(ey,5),(gm,5),(jT,7)]
abbrev Bi:=[(fc,5)]
abbrev Bj:=[(en,9),(ey,5),(ev,6),(iV,5),(es,8),(gx,9),(120669,7)]
abbrev Bk:=[(dv,11)]
abbrev Bl:=[(102260736,5),(579477504,5),(620908544,5),(637689856,5),(647495680,5),(851968000,5),(369188864,5),(352407552,5),(ey,5),(gm,5),(eo,9),(en,9),(16510910,10),(dh,10),(jO,11),(ea,10),(hW,12),(iI,11),(49073541120,8),(gr,9),(120669,7),(kC,7),(fx,6),(eu,6),(ev,6),(11983680,7),(jE,7),(15208122,7),(12061614,7),(24966,5)]
abbrev Bm:=[(jf,5)]
abbrev Bn:=[(fc,5),(jC,4)]
abbrev Bo:=[(fc,5),(jf,5),(jC,4),(14380416,8),(iD,8),(91520,5)]
abbrev Bp:=[(14646720,10)]
abbrev Bq:=[(hU,6)]
abbrev Br:=[(gn,8),(hU,6),(52613550129,6)]
abbrev Bs:=[(32212379520,8)]
abbrev Bv:=[(jC,4),(108160,4),(iW,4)]
abbrev Bt:=[(kp,8),(jC,4),(ky,4),(kx,4),(iD,8),(6817408,4),(28998108864,7),(28998219456,9),(ko,9),(kv,6),(jB,7),(27917395584,6)]
abbrev Bu:=[(fc,5)]
abbrev Bw:=[(jB,7)]
abbrev Bx:=[(jf,5),(jB,7),(iW,4)]
abbrev By:=[(im,7),(iW,4),(jf,5),(jC,4),(6817408,4),(108160,4),(7190235,8),(14683704,6),(15711936,9),(jr,6),(jB,7)]
abbrev Bz:=[(gy,9),(ex,10),(59993190400,11),(kn,11),(15711995,11),(ku,6),(en,9)]
abbrev Ca:=[(fd,9)]
abbrev Cb:=[(fd,9)]
abbrev Cc:=[(fd,9)]
abbrev Cd:List (ℕ×ℕ):=[]
abbrev Ce:=[(jm,6),(kQ,6)]
abbrev Cf:=[(47256177408,6),(40812153216,6),(15036056448,6)]
abbrev Cg:=[(ek,8)]
abbrev Ch:=[(61083746304,6),(ku,6),(54539059200,6),(28998217728,8),(62159818752,8),(62292467712,8),(869216256,6),(55630049280,8),(64356089856,9),(fd,8)]
abbrev Ci:=[(em,11)]
abbrev Cj:=[(fk,6)]
abbrev Ck:=[(gp,9),(jj,5),(9663713289,5),(iz,7),(ix,7),(gX,7)]
abbrev Cl:=[(gY,5),(ey,5),(iK,7),(fz,7),(fw,9)]
abbrev Cm:=[(46182349504,10),(dh,10)]
abbrev Cn:=[(jw,6),(iz,6),(fr,8),(jD,5),(iw,7),(hX,9),(dh,10)]
abbrev Dq:=[(ej,6),(fx,6),(es,8),(dh,10),(eo,9),(iV,5),(iw,7),(es,9)]
abbrev Dr:=[(ej,6),(fx,6),(es,8),(dh,10),(eo,9),(iV,5),(iw,7)]
abbrev Co:=[(ej,7),(fr,8),(10737459840,5),(jj,5),(eu,7),(ev,7),(ip,7)]
abbrev Cp:=[(eo,10),(hX,10)]
abbrev Dv:=[(il,5),(hJ,5),(iH,5),(ij,5),(jg,5),(iq,5),(gY,5),(jp,5),(eu,7),(fz,7),(hY,6),(ek,9)]
abbrev Ed:=[(il,5),(hJ,5),(iH,5),(ij,5),(jg,5),(iq,5),(gY,5),(jp,5),(eu,7),(fz,7),(hY,6),(fw,9)]
abbrev Ee:=[(il,5),(hJ,5),(iH,5),(ij,5),(jg,5),(iq,5),(gY,5),(jp,5),(eu,7),(fz,7),(hY,6)]
abbrev Cq:=[(fk,8)]
abbrev Cr:=[(ez,7),(40802189350,5),(jn,7),(11534380,5)]
abbrev Cs:=[(fk,8)]
abbrev Ct:=[(ez,7),(ei,5),(jn,7),(iM,5)]
abbrev Cu:=[(fw,9)]
abbrev Cv:=[(ej,7),(kQ,6),(hJ,5),(jD,5),(il,5),(iV,5),(jA,5),(10117120,5),(jw,7)]
abbrev Cw:=[(fe,9)]
abbrev Cx:=[(il,5),(10117120,5),(jA,5),(hJ,5),(iN,5),(iq,5),(fq,7),(iy,7)]
abbrev Cy:=[(eu,7),(fg,7),(iv,7),(fe,9)]
abbrev Do:=[(fp,8),(fg,7),(fv,6),(eu,6),(iA,5),(jF,5),(kD,5),(hY,6),(iv,6),(iy,6),(fq,6),(jY,8),(fz,7),(hJ,5),(gY,5)]
abbrev Dp:=[(fp,8),(fg,7),(fv,6),(eu,6),(iA,5),(jF,5),(kD,5),(hY,6),(iv,6),(iy,6),(fq,6),(jY,8)]
abbrev Ds:=[(ej,6),(jw,6),(ip,6),(ev,6),(gZ,6),(fx,6),(es,8),(fr,8),(hX,9),(eo,9),(kf,6),(dh,10),(ev,7),(gZ,7)]
abbrev Dt:=[(ej,6),(jw,6),(ip,6),(ev,6),(gZ,6),(fx,6),(es,8),(fr,8),(hX,9),(eo,9),(kf,6),(dh,10)]
abbrev Cz:=[(gW,11)]
abbrev Da:=[(jn,7),(ik,6),(gZ,7),(39728599077,6),(ix,6)]
abbrev Db:=[(kc,10)]
abbrev Dc:=[(ec,9)]
abbrev De:=[(fc,5),(jx,6),(jr,6)]
abbrev Dg:=[(gz,6),(fx,6),(jP,8)]
abbrev Dh:=[(ev,7),(fc,5),(es,9),(iV,5),(20805,5),(gz,6),(56908537205,9),(48318385005,8),(en,10),(39728449893,6)]
abbrev Di:=[(dv,12)]
abbrev Dj:=[(ij,5),(il,5),(6442475904,4),(hJ,5),(iN,5),(fq,7),(fv,8),(jA,5)]
abbrev Dk:=[(fe,10)]
abbrev Dl:=[(iA,6)]
abbrev Dm:=[(eu,6),(ek,9),(fw,9),(ey,5),(iA,6),(fp,9),(fg,9),(42960161280,5)]
abbrev Dn:=[(dh,11)]
lemma b7:((((((((((aF 0x6006416c270374468560664770874968a6cb48c4cd54e58f5d05115945d575a75b75c8608a18e2 102260736 gg li kU)&&(aF 0x6006416826c37047456066476886c970a74b 579477504 gg li kU))&&(aF 0x1446066476886c974a70b4506126536946d571675775c8e2 620908544 fc li kS))&&(aF 0x401446466076886c974a70b34c4506126536946d571675765875c7de8e2 637689856 fc li kS))&&((((aF 0x401421446466077486c968a70b4cc48d5ce54f5105916126537146d575669775a75c7de8e08e2 647495680 fc li kS)&&(aF 0x4014214364660774868970a6cb4cc48d5ce50f5905516126536d475571669775a75b7de8e08e1 851968000 fc li kS))&&(aF 0x406466076886c970a74b34c6126536946d57167576587de 369188864 fc li kS))&&(aF 0x6066476886c970a74b6126536946d5716757 352407552 fc li kS)))&&((((aF 0xc00c11421442462472c82ca84c78d8ce7cf8108917d28538947958d68177987d981a85b89c8dd85e85f8e08e2 ey fc kS kS)&&(aF 0xc00c11422462472c884c78d8ce7cf8908117d28538147958968d77987d98da85b89c81d85e85f gm fc kS kS))&&(aF 0x2401c11822832c42052862482c92ca84c7cd78e88f8d08118927d38548d58167978d87d989a81b79c85d81e8e08e18e2 ev ik a4 a4))&&(aF 0x2401811c22832c42052862472882c984c78d7ce88f8d08118928537948d58167d78d889985a81b7dc79d81e8df8a08e1 eu ik a4 a4)))&&((((aF 0x400c11021c62472884cc54d58e48f5105d15525536586d971a7de85f8a0 1835463 104025 a4 a4)&&(aF 0x2405413c26c484548730860a78b50d6908116567d789d kC jz a4 a4))&&(aF hV fz ej a4 a4))&&(aF 0x5404c14825835c45055864c75485c950a48b84c7cd78e88f8d08118927d38548d58167977987d981a85b89c8dd85e8608a18e2 gZ ik a4 a4)))&&(((((((aF 0x4805015425835c44c54865475885c94ca50b38d3ce40f4507928138548958d67d77988d97da81b85c89d iz ik a4 a4)&&(aF jt ip ej a4 a4))&&(aF 0x1817824836043057c84c964a34b60c64d88e58f7107117927d38148156968978da89b75c860 ev ez lj kU))&&(a4.all (fun a=>a==eb||lj.contains a)))&&(((([eb].all (eb::[]).contains)&&(aF 0x30178248318460540788858970b60c44d8ce5cf7107516127537d47557166577988d981a7db89c81d8df860 gz je a4 a4))&&(aF 0xc02415426c33c48452464c864934a7cb84c7cd5ce74f4508d16d26536d46158567976da79c81d81e8608e2 11182122 je a4 a4))&&(aF 0x1807814821836043051c67c74c878964a34b64c88d58e60f7107117928535547d56d66178588197da79b7dc79d89e8df860 jq 11448363 a4 a4)))&&((((aF 0x1801c12422032842c53ce7927d38548158968d77987d981a85b89c8dd860 fx ik a4 a4)&&(aF 0x30148260318478548638750868950a80b78c44d5ce74f8108d17928d38d46555d67d775975a75c85d81f8e2 kz fc a4 a4))&&(aF 0x10210328828940e40f7927d38948158568d77987d985a89b81c8dd gz jx kY kY))&&(aF 0xc22483ce7927d38548158968d77987d981a85b89c8dd860 ix ik a4 a4)))&&((((aF 0xc11022472883cd40e7928538947d58168d77987d981a85b89c8dd85f8a0 jP kJ kY kY)&&(kY.all (fun a=>kS.contains a)))&&(aF 0x401421431c62c82c94cc48d5ce50f5905515545d565875a75b7de8e08e1 jf fc kS kS))&&(kV.all (fun a=>kS.contains a)))))&&(((((((aF 0xc10c22472483cd3ce7928537d48158968d779881985a7db89c8dd jQ im kV kV)&&(kS.all (fun a=>a==du||kV.contains a)))&&([eb,du].all (du::[eb]).contains))&&(kS.all (fun a=>a==eb||kY.contains a)))&&((((aF 0x2002812c21831c42452c624880c88d8ce78f7d08518d27d385481589679785889979a8db7dc81d 55834787892 ej a4 a4)&&(aF 0x2002812c21831c42452c624850c58d5ce48f4d05515d255469871975a75b81e89f8e08e1 kH ej a4 a4))&&(aF 0x3404014423033843c54063873c834944a30b4cc58d5ce48f5105515d25535545d665871975a71b75c7de89f8e08a18e2 im ej a4 a4))&&(aF hQ 91542 je a4 a4)))&&((((aF 0x3403814423033c440538644740834930a3cb4cc50d5ce48f5505915925535945d565869975a75b75c7de81f8e08e18e2 jv ej a4 a4)&&(aF 0x2001c12c21832442852c62882892ca50c4cd5ce48f5505915d25945955d669875a75b75c81e8e08e18e2 kK ej a4 a4))&&(aF gk kI iD a4 a4))&&(aF 0x30148260318478548638750868950a80b78c44d5ce74f8108d18135947158977988d981a8db89c7dd8a08e1 jE iD a4 a4)))&&((((aF 0x401441c62ca34c4504d25d665875c7de8e2 il fc kS kS)&&(aF 0x1801814826033047851c64c864934a7cb7cc78d5ce74f4508d14d26955d681765875c85d8e2 iH fc la kS))&&(aF 0x21319928d2df24120651251858c5de54028b39759d4114233c569470e5a06c228959571b88f421403716110 91520 iH kS la))&&(aF 0x3003813c24034443453063c740844934a38b48c50d54e58f5d04d15d35d45d55d66996da71b75c81f8608a18e2 hJ gg kT kU))))&&(((((((aF 0x800811443863073483c944a40b34c38d5125135d669869975c81e81f8e2 il fc kT kS)&&(a4.all (fun a=>a==ff||kT.contains a)))&&([4032,ff].all (ff::[4032]).contains))&&(a4.all (fun a=>a==4032||kS.contains a)))&&(((([4032].all (4032::[]).contains)&&(aF io jw ej a4 a4))&&(aF 0x1814823036047854c834964a7cb78c7cd5ce44f7508d161265359475571689771a89b81d8e1 13372659 jz a4 a4))&&(aF 0x3c00c15426c324484538654750868950a80b44c84d5ce74f8108d18d27538d46155d67978586d975a85c7dd81e8e2 iA je a4 a4)))&&((((aF 0x2400c15426c33c48451c66c74c864934a7cb7cc84d5ce74f4508d16d26536d46157d67976586da79c81d85e81f8e2 jF je a4 a4)&&(aF 0x2400c13c26c35448451c66c73486494ca7cb34c3cd68f5108116d26536946156d679765871b89d7de85f8a1 kD je a4 a4))&&(aF 0xc03c15422436c484554638750850968a80b84c44d5ce80f7508d18128d38d45d56567d78d885981a7db8dc79d7de8608e2 12247086 jz a4 a4))&&(aF 0xc02415423c36c48452464c834964a7cb84c7cd5ce44f7508d16d26535947557168978d87d96da85b8dc79d8e08a1 15208122 jz a4 a4)))&&((((aF 0xc03c15422436c484554638750850968a80b84c44d5ce80f7508d16d27535946957168977188596da79d81e8df8a1 15974460 jz a4 a4)&&(aF jJ ek ek lf lh))&&(aF jH fg fg lg ld))&&(aF 0x401421441c62c82ca4cc48d5ce54f5105915945d665875a75c7de8e08e2 ij fc kS kS))))=true:=by decide +kernel
lemma b6:((((((((((aF fu iH gg kS kU)&&(aF 0x401411444c65c750854948a58b34c44d4505d259365875975c7de8df8e2 fp fr a4 a4))&&(aF fu fj fk kS kU))&&(aF 0x1c01812422032842c534c3ce7d27938548158968d77987d981a85b89c8dd7de860 hY ik a4 a4))&&((((kS.all (fun a=>a==er||lh.contains a))&&(lE.all (er::ly).contains))&&(kS.all (fun a=>a==dr||lg.contains a)))&&(ly.all (dr::lD).contains)))&&((((kS.all (fun a=>a==dn||lf.contains a))&&(lD.all (dn::[bR]).contains))&&(kS.all (fun a=>a==bR||ld.contains a)))&&([bR].all (bR::[]).contains)))&&((((aF 0x4803014826031847855c64477887492ca8cb50c38d48e68f7908114d26558167d765869975c85d81e81f8e2 kz fc lc kS)&&(aF 0x1405c14427438c42c52c648730860978a44c50d68f8105d26557d675885c8de ij gg lc kU))&&(aF 0x7803017824831846058c64476085c92ca74b80c38d78e50f6106917d27938147956966578588197da79b81c79d89e85f8e0 38654708004 fc lc kS))&&(aF 0x1408c14425c37442c52c678730848960a44c80d50f6905d28536d68d87d981a85b7dc79d89f ey gg lc kU)))&&(((((((aF 0x1405c14428c37442c52c648730878960a44c50d80f6905d27d565675889b8de fj fk lc kU)&&(aF 0x800c11033863c730840934a44b50c54d48e58f4d05d15126986d971b81e85f8a1 jD fc kT kS))&&(aF 0x1817823034846053062478483c954a6cb60c6cd8ce44f5d07517928538148d58166977597da85c8df8a08e1 47244643116 ej lc kT))&&(aF 0x1814823036047854c834964a7cb78c7cd5ce44f7508d15d56968177987d981a8db8dc85d8e2 jv ej lc kT))&&((((aF 0x7808c17c28038848452c72c82c944d44e44f7928538d47d589681775975a75b81f8608e1 iM ei kX kU)&&(aF 0x7807c18028838c48452892ca40f4505955d671b75c8e18e2 10740039690 ei kX kU))&&(aF gh 45108338688 ez kX kU))&&(aF 0x7807c18c28038848452c82c948c4cd5ce50f5905515545d575a75b8608e1 45097328682 ez kX kU)))&&((((aF 0x7807c18028838c48452892ca48c4cd50e58f5d05515d55d671b75c8e18e2 10737459210 ei kX kU)&&(aF gh ke ei kX kU))&&(aF 0x1c07c13427c36444c578730878960a48b80d80f6905117928538147d56d67d789989b89d8df ec gp lc kX))&&(aF 0x1408c14425c37442c52c678730848960a44c80d50f6905d28536d67588998de kd ei lc kU)))&&((((aF 0x1405c14427438c42c52c648730860978a44c50d68f8105d26557d68d87d981a71b89c79d8a1 jg ei lc kU)&&(ld.all (fun a=>lc.contains a)))&&(aF 0xc00c124624784c78d80e7cf8908d17d28538147958968d77987d981a85b89c8dd85e85f kx iW kV kV))&&(aF 0x1814826033047854c864934a7cb78c7cd5ce74f4508d16955d681775c85d8e2 gg fc a4 a4))))&&(((((((aF 0x401011021031c628728828934c40d40e40f7d28937948158568d78988597da79b81c8dd85e81f8a08a1 jW hU kT kT)&&(aF 0x7e34e23601df05e6614d159058e28d10c70f1d71d64d42d31527556457447022410c06c329d2dc1da2192d81db24b20a187 kv jW kW kT))&&(kV.all (fun a=>kW.contains a)))&&(aF ju ek gy lg kV))&&((((aF 0xc03c15426c324484554638750868950a80b84c44d5ce74f8108d16d28536d46156167977588d985a8db79c7dd85e81f8e2 11537196 je a4 a4)&&(aF 0x1480c908710a00b04675a75961d5ce54f50d5904914cc0140d51531160570920a00e105f12216301e142141005 12061614 kC a4 a4))&&(aF ju iJ ea kS kS))&&(aF 0xc024684c7cd80e78f8908d17927d38148558968d78587d981a79b89c8dd ky iW kV kV)))&&((((aF 0x1c04c13424c36447c548730848960a78b50d50f6908115536d68576d989d85f 1331520 29120 a4 a4)&&(aF gk 13312050 5592384 a4 a4))&&(aF 0x1814826037843054c86497ca34b78c7cd58e70f8908916958168177987d981a75b8dc89d8a1 kp gn kW kT))&&(aF 0xc02415426c33c48452464c864934a7cb3cc58e70f8918527d35d47558968d77587d98da8db89c81d8de860 61203521088 gn kW kT)))&&((((aF 0x3001817823034846053c624784830954a6cb44c6cd8ce60f5d07518d28538147958166976d87597da85c7de8a08e1 iK ej lc kT)&&(aF 0x7807c18428838c48052482892ca78c7cd88e8cf8108517927d38d48158568977987d981a85b89c8dd8608a18e2 fq im ld kV))&&(ld.all (fun a=>kS.contains a)))&&(aF hQ ex jN ld ld))))&&(((((((aF 0x1814826037843054c86497ca34b5ce74f8d069581685c iV gg lj kU)&&(kY.all (fun a=>lj.contains a)))&&(aF 0xc01422462c884c7cd8ce78f8908115525d46d875a ex ex lf kY))&&(aF 0x400c11421c62472c87cc84d8ce78f8908114d25535d46586d975a85e85f es fp lg ld))&&((((aF 0x1442ca4505d675c8e2 iV fc kS kS)&&(aF gc es fr a4 a4))&&(aF 0x30178248318460578638780850980a68b60c44d8ce5cf6907517926938945958167177597da7db8dc8df860 jT iD a4 a4))&&(aF 0x10789359928d71f40140671289810c59e28014b8d78dd15128859471a40e8a010210989559b28f72140340a71689c110 51539610672 iH kW la)))&&(((([du].all (du::[]).contains)&&([eb,dr,dn,du,bR].all (eb::lF).contains))&&(lF.all (dr::lI).contains))&&(lI.all (dn::[du,bR]).contains)))&&(((([du,bR].all (bR::[du]).contains)&&(aF hQ iI dv kS kS))&&(aF 0x1411442c72ca44d4506127536946d565671771975c8df8e2 49073541120 fr a4 a4))&&(aF 0x2466d884c3d20de54020b69d8113970a350520a69c0908165223842476d90cd85355f3c120969b50f0953a180308e814 11983680 13372659 a4 a4))))=true:=by decide +kernel
lemma c0:((((((((((aF 0x1e32e22a019f25e22135135034e30d3cc0571561140130d20951851c42c224120028321d25c19a2992d81db28b20a248247246 24966 ke kS kX)&&((B 4077).all (fun a=>li.contains a)))&&((B 4077).all (fun a=>kS.contains a)))&&(aF 0x400810c21c62072484cc50d54e48f5905d15125536586996da7de81f860 jC iW kV kV))&&((((aF 0x6066476886c970a74b 59993190400 jR lm kV)&&(aF 0x401c64cc48d50e54f5905d16587de 6817408 iW kV kV))&&(aF 0x1c07c17c23436444c52068077c838968a50b68c88d64e40f7105916528538947156d67178988d985a75c7de 28998108864 kh kW kT))&&(aF 0x10110210328728828940d40e40f7928937d48158568d779885989a7db81c8dd81f8608a1 52613550129 hU kT kT)))&&((((aF 0x2405410c26c33c48452065076c868938a80b38c58d3ce70f8915125546557d78187d985a75b89c8dd8de860 28998219456 jV kW kT)&&(aF 0x401c14c26437c43451c648860978a30b7cc78d58e70f8908914d26958168177987d981a75b8dc89d7de8a1 32212379520 gn kW kT))&&(aF hQ 108160 iW kV kV))&&(aF fu kQ hU kT kT)))&&((((aF 0x6c85493c70ca84b54651b39909c81d51808e58f40d1108910cc0944d51130567d70527e189f16215e043004 27917395584 kQ kW kT)&&(aF 0xc03c15426c324484524640758870988b84c44d5ce74f8908d16d28536d46157167977588d985a8db89c7dd7de8e0 14683704 je kW kS))&&(aF 0x30148260318478540758870988b78c44d5ce74f8908d17928d38d46558967d77987d98da8db89c81d81f8e1 jr je kW kS))&&(aF 0x6407c17c21c33444c560678764860930a48b70c88d88e70f5916d28537946157166176988197da81b89c79d8df860 ku hU kW kT)))&&(((((((lx.all (fun a=>kV.contains a))&&(lx.all (fun a=>lm.contains a)))&&(lx.all (fun a=>kW.contains a)))&&(lx.all (fun a=>kS.contains a)))&&((((aF 0x1437867c78088c988a84b78c7cd80e84f8908d15d57987d981a8db89c85d fd gy lw kV)&&(aF 0x6066476886c970a74b60c64d68e6cf710751 fd gy lm kV))&&(aF 0xc11434865475085c958a4cb48c5cd50e4cf5905517928538148d58967d779885981a8db89c7dd8df8e1 fd gy lv kV))&&(aF 0x5406c10c22433c484548660754848930a78b58c70d3ce58f8915d27538547958968d77586da75b7dd85e8e0 61083746304 hU kW kT)))&&((((aF 0x7c06416421c33444c57866077c878930a48b88c70d70e88f5918d27537548d58186997db85e 54539059200 hU kW kT)&&(aF 0xc05412426c33c484524650768938a80b3cc58d70f8915526557d78587d981a75b89c8dd8de 28998217728 gn kW kT))&&(aF 0xc06c12425433c48456c66476484c934a7cb3cc70d70e58f8918527537d45d58968d77586997db81d8de81f 62159818752 gn kW kT))&&(aF 0xc05412426c33c48456c64876c860930a78b3cc58d3ce70f8915525546557d76da81d85e860 62292467712 gn kW kT)))&&((((aF 0x806812028033845056866476487c934a4cb38c70d70e88f5915127537548d58186d97da85b89c8dd85e81f 869216256 jm kW kT)&&(aF 0x8006812033845057c664768864934a4cb88c70d70f5918d27537558586d985f 55630049280 jU kW kT))&&(aF 0x5402410c23c36c484548648754830960a78b50c54d3ce6908115d27938548157568d77988d985a81b8dc7dd7de8e2 47256177408 hU kZ kT))&&(aF 0x7c01c11c23436444c57867877c830960a48b80c7cd78e78f6905118d28d38d48d57568588197da79b79c8dd89e85f 40812153216 hU kZ kT))))&&(((((((aF 0x1c07c17c23436444c578778830960a48b78c80d7ce7cf6905117928538147d56d67d789989a89b89d8df860 15036056448 hU kZ kT)&&(aF 0x1026066477086c968a74b60c64d68e6cf71075159471a8a0 64356089856 jX kW kZ))&&(aF 0x59460670868a6c964774b1028a040e fd ek kW kZ))&&(kW.all (fun a=>a==dw||lv.contains a)))&&(((([dw,gq,dp].all (dw::[gq,dp]).contains)&&(kW.all (fun a=>a==gq||lm.contains a)))&&([gq,dp].all (gq::[dp]).contains))&&(kW.all (fun a=>a==dp||lw.contains a))))&&(((([dp].all (dp::[]).contains)&&(aF 0x7c07818028838c48457867c78088c984a88b7cc78d80e84f8908d17927d38148958d685765871b75c7de8e18e2 jj ei kX kU))&&(aF 0x7c07818028838c48451c62892ca4cc48d50e58f5d05515d55d665871b75c8e18e2 9663713289 ei kX kU))&&(aF 0x8007817c28838c48457c68077888c984a88b78c7cd80e84f8908d18127937d48958d685769869971b75c7de81f8e18e2 iz ez kX kU)))&&((((aF 0x7c07818c28038848451c62c82c94cc48d5ce50f5905515545d565875a75b8608e1 ix ez kX kU)&&(aF 0x7807c18028c38848452c944f5d575b gX gX kX kU))&&(aF fu 46182349504 jo kX kX))&&(aF 0x400c21037c678784888980a8cb4cc48d54e58f5105d17927d38948158568d77987d985a89b81c8dd7de8a08a1 gY fc kX kS))))&&(((((((aF 0x1401410c21431448c67878487c980a88b88c8cd7ce78f8508118128937948d57d68578588198da89b79c7dd7de85f8a08a18e2 ey fc kX kS)&&(aF 0xc00811421443c638744830934a40b84c80d8ce78f7d08918528937d47958d68177987d981a85b89c8dd85e81f8e08e2 iK ej kX kT))&&(aF hV fz ej kX kT))&&(aF fu fw gp kX kX))&&((((aF 0xc11034865475085894ca5cb3cd40f5935956d971b85f8a1 jD fc lk kS)&&(aF 0x4805415025c35844c54865c75084c958a54b3cd44f7928538148d58967d76d975b85f8e1 iw gX lk kU))&&(aF gc hX eo a4 a4))&&(aF jI dh dh lk kS)))&&((((aF fu iw gX kS kU)&&([dw,dp,eb].all (eb::lJ).contains))&&(aF gi 10737459840 ei kT kU))&&(aF 0x3403c13824034443053c640738844930a34b40c44d40f4507d28538148958d67976586d971b75c85e89f8e18e2 jj ei kT kU)))&&((((aF gi eu ez kT kU)&&(aF 0x3403c13824034443053c640738844930a34b4cc54d50e58f5d04917d28538148958d67976586d971b75c ev ez kT kU))&&(aF jt ip ej kT kT))&&(aF gc hX eo kT kT))))=true:=by decide +kernel
lemma b9:((((((((((aF 0x1411431447868c78087c984a88b44d44f4507928938148d57d685779885981a89b8dc7dd kf ej a4 a4)&&(aF 0x401c14c26437c43451c648860978a30b34c5ce74f8d04d269581665885c7de il gg la kU))&&(aF 0x1801813026034847851c63486494ca7cb34c68f5108116526136946d56d685771b89d7de8a1 hJ fc la kS))&&(aF 0x401c13426437c44c51c630860978a48b34c68f8105114d27558d665885c7de ij gg la kU))&&((((aF 0x401c13426437c44c51c630860978a48b34c68f8105114d27558d67d879981a71b89c8dd8a1 jg ei la kU)&&(aF 0x7807813021834846057c67873487894ca64b80c80d80f5106918527d38147957966d789885981a7db79c79d8de89f iq fc la kS))&&(aF gf gY gg la kU))&&(aF gf jp ei la kU)))&&((((aF 0x401c17c24c36443451c678848960a30b64c60d88e58f7107117d27938148156968978da89b75c860 eu ez la kU)&&(aF 0x3004817823031846053c654784830930a6cb34c4cd7ce48f5506517d251381479585669779885989a7db81c81d85e89f8e0 fz ej la kT))&&(lh.all (fun a=>la.contains a)))&&(lq.all (fun a=>la.contains a))))&&((((lq.all (fun a=>kX.contains a))&&(la.all (fun a=>a==dp||lq.contains a)))&&([4032,dp].all (dp::[4032]).contains))&&(la.all (fun a=>a==4032||lh.contains a))))&&(((((((aF jI dh dh lc la)&&(aF 0x1802412021c32842c53cd7928538147d58968d76d9 fk fj lu lh))&&(aF 0x20008138250368480520730848960a78b48c50d3ce54f6d08517928138545d57568d76996da75b89d8df860 40802189350 ei kZ kU))&&(aF jJ jn ez kU kU))&&((((aF 0x8068580438150320251e6e38623df56126021261751631321519468c7516d074d60f2ce25871d21c6d919b29a2c624a207 218157056 ei kZ kU)&&(aF 0x51a50250e8de5d87402c614c45255b54354f8e245c5c42ca75015615d4455d14d94c14cd 11534380 218157056 kZ kZ))&&(lr.all (fun a=>kU.contains a)))&&(lr.all (fun a=>kZ.contains a))))&&((((aF fu fk fj lp lh)&&(aF 0xc10c22472483cd3ce7928537d48158968d76d96da81f860 iM ei kU kU))&&(kU.all (fun a=>a==er||lp.contains a)))&&([er,dr,dn].all (er::[dr,dn]).contains)))&&((((kU.all (fun a=>a==dr||lr.contains a))&&([dr,dn].all (dr::[dn]).contains))&&(kU.all (fun a=>a==dn||lu.contains a)))&&([dn].all (dn::[]).contains))))&&(((((((aF 0xc05413c22436c484524648730860a78b3cc50d6908115526567d76d889d85e fw ec ll kU)&&(aF 0x801443863473083c944a40b5125d669875c81e8e2 iV fc kT kS))&&(aF 0x3003813423c34044453063473883c940a44b38d51369981f jA gg kT kU))&&(aF 0x800811421443863074483c934a40b50c48d5ce54f4d05915925d35d45d669869975a75c81e81f8e08e2 10117120 fc kT kS))&&((((aF io jw ej kT kT)&&(aF 0x7801813027836044857c63487c964a4cb80c80f6905118d28d57568587d981a79b79c8dd89e fe iE kZ kT))&&(aF 0x3003c13823434044453063473883c940a44b3cd7928538147d58968d76d9 iv ez kT kU))&&(aF 0x3003813423c34044453063473883c940a44b38d7928137d48558968d77987d981a85b89c8dd81f iN gg kT kU)))&&((((aF 0x3003813c24034443453063c740844934a38b48c50d54e58f5d04d17928138548958d67d77987d981a85b89c8dd81f8608a18e2 iq gg kT kU)&&(aF gj fq ej kT kT))&&(aF hH iy ej kT kT))&&(aF 0x5404815c24c35845054c654750848958a5cb84c78d8ce7cf8908117d28538147958968d77d88598da79b89c81d iv ik a4 a4)))&&((((aF hH iy ej a4 a4)&&(aF gj fq ej a4 a4))&&(aF 0x1401442c62ca44c4505d25d675875c8de8e2 jY fr a4 a4))&&(a4.all (fun a=>a==er||la.contains a)))))&&((((((([4032,ff,dw,dp,er,dr,dn,bR].all (er::lz).contains)&&(lz.all (4032::lA).contains))&&(lA.all (ff::lB).contains))&&(a4.all (fun a=>a==dw||lk.contains a)))&&((((lB.all (dw::lG).contains)&&(a4.all (fun a=>a==dp||kX.contains a)))&&(lG.all (dp::ly).contains))&&(a4.all (fun a=>a==dr||kZ.contains a))))&&((((a4.all (fun a=>a==dn||ll.contains a))&&(a4.all (fun a=>a==bR||lc.contains a)))&&(aF 0x4817821836043054864c77c84c964a34b60c58d88e64f7107117925138147d56968978998da8db75c8608e2 gZ ez lj kU))&&([4032,ff,dw,dp,eb].all (eb::lC).contains)))&&((((lC.all (ff::lH).contains)&&(lH.all (4032::lJ).contains))&&(lJ.all (dw::[dp]).contains))&&(aF 0x6066476886c970a74b gW dy a4 a4))))=true:=by decide +kernel
lemma d7:((((((((((a4.all (fun a=>a==du||kW.contains a))&&(d9 gw 11 13 (B 4095)))&&(d9 ec 8 13 kU))&&(d9 ea 9 13 kS))&&((((d9 iE 8 13 kT)&&(d9 dh 9 13 lk))&&(d9 gW 10 13 li))&&(d9 gp 8 13 kX)))&&((((d9 dy 10 13 lj)&&(d9 dh 9 13 la))&&(d9 fe 8 13 kZ))&&(d9 fw 8 13 ll)))&&((((d9 em 10 13 kW)&&(d9 ec 8 13 lc))&&(aF js 39728599077 ik a4 a4))&&(ln.all (fun a=>kU.contains a))))&&(((((((ln.all (fun a=>lj.contains a))&&(d9 jZ 10 13 ln))&&(d9 es 8 13 kY))&&(d9 iE 8 13 (B 4027)))&&(((((B 4027).all (fun a=>kT.contains a))&&(d9 dy 10 13 (B 4023)))&&(d9 gW 10 13 (B 4015)))&&(d9 jo 9 13 (B 3999))))&&(((((B 3999).all (fun a=>kX.contains a))&&(d9 fk 7 13 lp))&&(d9 fj 7 13 lh))&&(d9 iE 8 13 (B 3963))))&&(((((B 3963).all (fun a=>kT.contains a))&&(d9 dh 9 13 (B 3959)))&&((B 3959).all (fun a=>lk.contains a)))&&(d9 gW 10 13 (B 3951)))))&&(((((((d9 gp 8 13 lq)&&(d9 ec 8 13 lr))&&(d9 fg 8 13 lg))&&(d9 iE 8 13 (B 3835)))&&(((((B 3835).all (fun a=>kT.contains a))&&(d9 fe 8 13 (B 3831)))&&((B 3831).all (fun a=>kZ.contains a)))&&(d9 gW 10 13 (B 3823))))&&((((d9 fe 8 13 (B 3807))&&((B 3807).all (fun a=>kZ.contains a)))&&(d9 fk 7 13 lu))&&(d9 fw 8 13 lf)))&&((((lf.all (fun a=>ll.contains a))&&(d9 fw 8 13 (B 3579)))&&((B 3579).all (fun a=>ll.contains a)))&&(d9 fw 8 13 (B 3575)))))&&((((((((B 3575).all (fun a=>ll.contains a))&&(d9 gW 10 13 (B 3567)))&&(d9 gp 8 13 (B 3551)))&&((B 3551).all (fun a=>kX.contains a)))&&((((aF ju iJ ea kU kU)&&(d9 iJ 9 13 (B 3070)))&&((B 3070).all (fun a=>kU.contains a)))&&(d9 gy 8 13 kV)))&&((((d9 em 10 13 (B 3067))&&((B 3067).all (fun a=>kW.contains a)))&&(d9 fd 8 13 lv))&&(d9 fd 8 13 lm)))&&((((d9 fd 8 13 lw)&&(d9 ec 8 13 (B 2046)))&&((B 2046).all (fun a=>lc.contains a)))&&(d9 fv 7 13 ld))))=true:=by decide +kernel
lemma g5:((((((((d9 iE 8 13 (B 2043))&&((B 2043).all (fun a=>kT.contains a)))&&((d9 ec 8 13 (B 2039))&&((B 2039).all (fun a=>lc.contains a))))&&((d9 gW 10 13 (B 2031))&&(d9 gp 8 13 (B 2015))))&&(((B 2015).all (fun a=>kX.contains a))&&((aF 0x1c01812422832c42054c64875485895ca50b64c60d6ce70f7506916126537147556966d77d879985a89b8dc81d8a08e1 20805 ei kS kU)&&(aF 0x10210328828940e40f59459571a71b8a08a1 jr jx kY kY))))&&(((((aF js 56908537205 14114165 kY kY)&&(aF 0xc12473cd7928538147d58968d77987d981a85b89c8dd85f 48318385005 kJ kY kY))&&((aF 0x1560121130970550d40a201e15f0e31210602ca2c720b2090c408108508375c75969d69b45044d39138f 39728449893 jr kY kY)&&(d9 hW 12 13 (B 4013))))&&(((B 4013).all (fun a=>kY.contains a))&&(aF hQ iI dv lh kY)))&&((d9 iI 11 13 (B 3949))&&(((B 3949).all (fun a=>lh.contains a))&&(aF 0x1807813021834846051c67c73487894ca64b34c80d80f5106917928538147d57d66d785889981a79b7dc7dd89e8df 6442475904 29120 a4 a4)))))&&(((((aF 0x30030118260348478538638768950a80b34c64f4d07d16526136946d56d685771b89d7de8a1 hJ fc kZ kS)&&(aF 0x30030178248318460538678780850980a68b44c60d8ce5cf6907516127537d475579665765885a75b7dc85e8df8a0 iN fc kZ kS))&&((aF 0x7801813027834846057c63487c94ca64b80c80f5106918d26536946155d67578587d981a79b85c79d89e8e1 fq ej kZ kT)&&(aF jH fv fv lg ld)))&&((aF 0x30030148260318478538648750868950a80b44c78d5ce74f8108d17928d38d46557967d775875975a75c85d81e8e2 jA fc kZ kS)&&(lg.all (fun a=>kS.contains a))))&&((lg.all (fun a=>kZ.contains a))&&((d9 jS 10 13 (B 3821))&&((B 3821).all (fun a=>lg.contains a))))))&&(((((aF 0x3c030138234340444524624734c3cd5525536d86d985e85f iA jx lf kY)&&(aF 0xc00c11422462472c884c78d8ce7cf8908115525535d46d86d975a7de85f fp es lf kY))&&((aF 0x1802411c22032842c52072483cd3ce7928537d48158968d76d96da81f860 42960161280 ei kS kU)&&(lf.all (fun a=>kS.contains a))))&&((d9 jM 11 13 (B 3565))&&((B 3565).all (fun a=>lf.contains a))))&&((aF 0x6006417426c37046852c848c4cd5ce54f5905117987d98da85b89c81d8e0 10119590 fe ld lg)&&((d9 10119590 9 13 (B 2029))&&((B 2029).all (fun a=>ld.contains a))))))=true:=by decide +kernel
lemma n5:(((((((a6 gg 663584 8388610 255 0 0 4 Ho)&&(a6 fc jL 16448 255 0 0 4 Hp))&&(a6 ej kE jK gl 0 0 5 Gh))&&(a6 ik 1183776 8667141 gl 0 0 5 Gi))&&((((a6 104025 70656 33369 iu 0 0 3 Gj)&&(a6 jz kE 278727 ed 2080 2208 6 Gk))&&(a6 fr 12886487040 3223633920 el gu 0x861861 7 Gl))&&(a6 29120 12544 16576 511 0 0 3 At)))&&((((a6 ei 524320 36515610626 255 0 0 4 He)&&(a6 ez 4296540192 36515610630 gl 32 33 6 Aj))&&(a6 eo iR ir dt ew 0x219208628a2 8 Dz))&&(a6 eo iR ir dt fs 0x9208628a2 8 Ea)))&&((((a6 fc jL 16448 255 0 0 3 Gm)&&(a6 je jL 16469 gl 32 32 4 Gn))&&(a6 11448363 kR 10780683 ed 32 32 5 Go))&&(a6 jx 1050912 8650821 gl 32 33 5 Dd)))=true:=by decide +kernel
lemma n6:(((((((a6 kJ 1575200 8650951 ed 32 33 7 Df)&&(a6 en ig ic dq ew 0x208a28a2923 8 Dw))&&(a6 im 4721696 8388754 gl 32 33 6 Az))&&(a6 en ig ic dq hE 0x218a28e3 8 Ef))&&((((a6 en ig ic dq gu 0x8a28e3 8 Eg)&&(a6 iD 5846272 jK it 32 32 6 Gp))&&(a6 fv iQ kB iu 0 0 5 Gq))&&(a6 gr jy kA ef eg iU 8 Du)))&&((((a6 gr jy kA ef eg iU 8 Eb)&&(a6 gr jy kA ef fb 0x8a18628a38a2 8 Ec))&&(a6 fg iQ jG el gu 0x861860 6 Gr))&&(a6 16510910 jy 10535582 dm jh 0x228a28a4924824 9 Gs)))&&((((a6 fv iQ kB iu 0 0 7 Gt)&&(a6 fg iQ jG el 32 32 8 Gu))&&(a6 dh dz dx dq 32 32 9 Gv))&&(a6 fj 8590460928 ia iu 0 0 7 Gw)))=true:=by decide +kernel
lemma n7:(((((((a6 ek iS ia el 32 32 8 Gx)&&(a6 dh dz dx dq 32 32 9 Gy))&&(a6 dh dz dx dq 32 32 9 Gz))&&(a6 dh dz dx dq 32 32 9 Ha))&&((((a6 fk kF 36517707786 iu 0 0 5 Hb)&&(a6 dh dz dx dq fb 0x8e3864924922 9 Hc))&&(a6 ej kE jK gl 2080 2145 6 Hd))&&(a6 gp 8590598176 36517740554 ed fs 0x8e38618e3 8 Ak)))&&((((a6 ea ga fy dt eg 0x9248228a3924924 9 Al)&&(a6 ea ga fy dt 32 32 9 Am))&&(a6 iW 70656 33344 511 0 0 3 An))&&(a6 hU kR 8650755 gl 32 33 5 Av)))&&((((a6 gy 25774525440 ia el gu 0x8a48e3 8 Ao)&&(a6 ea ga fy dt 32 32 9 Ap))&&(a6 ea ga fy dt 32 32 9 Aq))&&(a6 ea ga fy dt hE 0x22923924 9 Ar)))=true:=by decide +kernel
lemma n8:(((((((a6 jO 25774730272 36517741210 dm 32 32 10 As)&&(a6 5592384 5313792 278592 iu 32 32 4 Au))&&(a6 gn 17184792608 36515610642 ed 2080 2146 7 Aw))&&(a6 ex ks iP gb fs 0x861965924 9 Ax))&&((((a6 dv et fa dm 32 32 10 Ay)&&(a6 fp 12885043456 kk el hE 0x218638e3 8 Ba))&&(a6 jN 30064979200 kk gb 32 32 9 Bb))&&(a6 dv et fa dm 32 32 10 Bc)))&&((((a6 es 12885039360 iP el gv 0x218e2 8 Bd)&&(a6 ex ks iP gb 32 32 9 Be))&&(a6 dv et fa dm 32 32 10 Bf))&&(a6 dv et fa dm 32 33 10 Bg)))&&((((a6 dv et fa dm 32 32 10 Bh)&&(a6 gx kt km dt fs 0x8e18628e3 8 Dx))&&(a6 gx kt km dt gv 0x218e3 8 Dy))&&(a6 120669 jL 49757 it 32 33 6 Bi)))=true:=by decide +kernel
lemma n9:(((((((a6 dv et fa dm ew 0x23862964961 10 Bj)&&(a6 hW kr kl fo 32 32 11 Bk))&&(a6 Z ee eh aN bL iT 13 Bl))&&(a6 14380416 5975296 kB kP 32 34 7 Bm))&&((((a6 iD 5846272 jK it 2080 2274 7 Bn)&&(a6 14646720 5979392 8667328 0x3ffffffffffff fs 0x921865924 9 Bo))&&(a6 jR 21480815872 37589631168 fh 32 32 10 Bp))&&(a6 kh kR 37589614595 ed 32 32 6 Bq)))&&((((a6 jV 17184796704 37589614611 dq gv 0x228a0 8 Br)&&(a6 ko 30070613248 2149630592 ef 32 32 8 Bs))&&(a6 jB 4797440 2392768 el gv 0x228a2 6 Bv))&&(a6 kn 30070617344 ir ds ep 0x9239218639a29a69a2 10 Bt)))&&((((a6 je jL 16469 gl 32 32 5 Bu)&&(a6 7190235 4797440 2392795 ef 32 32 7 Bw))&&(a6 15711936 4930560 10781376 0xffffffffffffff gv 0x24863 8 Bx))&&(a6 15711995 4930592 10781403 ds iC 0x239219229a69a59a3 10 By)))=true:=by decide +kernel
lemma o2:(((((((a6 Z ee eh aN ew 0x249e28a28e4 13 Bz)&&(a6 em ie hZ dm 32 33 10 Ca))&&(a6 em ie hZ dm 32 33 10 Cb))&&(a6 em ie hZ dm 32 33 10 Cc))&&((((a6 jm 17184795648 36515610752 it 0 0 5 Cd)&&(a6 jU 17184799744 37589614784 dt 2080 2145 7 Ce))&&(a6 ek iS ia el gv 0x21861 7 Cf))&&(a6 jX iS 37591712448 gb 32 32 8 Cg)))&&((((a6 em ie hZ dm eg 0x8a18a48a28a4924 10 Ch)&&(a6 gw kq kg ft 32 32 11 Ci))&&(a6 gX kF 37591711755 kP 32 32 6 Cj))&&(a6 jo 8590602272 37591744523 ef fs 0x8a28a4920 9 Ck)))&&((((a6 dh dz dx dq hE 0x208a2924 9 Cl)&&(a6 dy fm fl ds 2080 2080 10 Cm))&&(a6 dy fm fl ds ew 0x20863962924 10 Cn))&&(a6 dy fm fl ds fb 0x863961822924 10 Dq)))=true:=by decide +kernel
lemma o4:(((((((a6 dy fm fl ds ew 0x23961822924 10 Dr)&&(a6 eo iR ir dt ew 0x228a2924862 9 Co))&&(a6 dy fm fl ds 2080 2080 10 Cp))&&(a6 dh dz dx dq ep iB 9 Dv))&&((((a6 dh dz dx dq ep iB 9 Ed)&&(a6 dh dz dx dq iC 0x238a2924924924924 9 Ee))&&(a6 ec ii ib ed 32 32 8 Cq))&&(a6 ec ii ib ed gu 0x8e18e1 8 Cr)))&&((((a6 ec ii ib ed 32 32 8 Cs)&&(a6 ec ii ib ed gu 0x8e18e1 8 Ct))&&(a6 dh dz dx dq 32 32 9 Cu))&&(a6 iE 1718528 8667328 ed jh 0x218e38e38e38a1 8 Cv)))&&((((a6 dh dz dx dq 32 32 9 Cw)&&(a6 fe kG iO ed fb 0x8618e38e38e3 8 Cx))&&(a6 dh dz dx dq gu 0x8228a2 9 Cy))&&(a6 dh dz dx dq kM kL 9 Do)))=true:=by decide +kernel
lemma o5:(((((((a6 dh dz dx dq ep 0x8638e38e49248e38a1 9 Dp)&&(a6 dy fm fl ds kO kN 10 Ds))&&(a6 dy fm fl ds ep 0x8248618a2924924924 10 Dt))&&(a6 gw kq kg ft 32 32 11 Cz))&&((((a6 kc 12886085664 35444277261 ef hE 0x238e28e2 9 Da)&&(a6 jZ 12886087968 35444277837 fh 32 32 10 Db))&&(a6 ea ga fy dt 32 32 9 Dc))&&(a6 14114165 5446944 8667221 dt gv 0x228a3 8 De)))&&((((a6 en ig ic dq gv 0x218e3 9 Dg)&&(a6 dv et fa dm eg 0x9618e29669a29a4 11 Dh))&&(a6 hW kr kl fo 32 32 12 Di))&&(a6 fe kG iO ed fb 0x9218a4925924 9 Dj)))&&((((a6 jS 21480811776 iO 0x7fffffffffffff 32 32 10 Dk)&&(a6 fg iQ jG el 32 34 8 Dl))&&(a6 dh dz dx dq fb 0x961864961864 10 Dm))&&(a6 jM 30070746368 dx fh 32 32 11 Dn)))=true:=by decide +kernel
lemma L9:b4 gg 663584 8388610 255 0 0 4 [] Ho kU=true:=by decide +kernel
lemma s0:N gg kU 4:=d6 (G (G n5)) a9 L9
lemma s1:N 102260736 li 4:=V (G (G (G b7))) s0
lemma i3:N 579477504 li 4:=V (J (G (G b7))) s0
lemma gP:b4 fc jL 16448 255 0 0 4 [] Hp kS=true:=by decide +kernel
lemma i4:N fc kS 4:=d6 (J (G n5)) a9 gP
lemma gQ:N 620908544 li 4:=V (H (G (G b7))) i4
lemma gR:N 637689856 li 4:=V (I (G (G b7))) i4
lemma gS:N 647495680 li 4:=V (G (J (G b7))) i4
lemma gT:N 851968000 li 4:=V (J (J (G b7))) i4
lemma gU:N 369188864 li 4:=V (H (J (G b7))) i4
lemma gV:N 352407552 li 4:=V (I (J (G b7))) i4
lemma y4:N ey kS 4:=V (G (H (G b7))) i4
lemma y5:N gm kS 4:=V (J (H (G b7))) i4
lemma eP:b4 ej kE jK gl 0 0 5 [] Gh a4=true:=by decide +kernel
lemma m1:c5 ej 5:=p8 (H (G n5)) a9 eP
lemma eQ:b4 ik 1183776 8667141 gl 0 0 5 [] Gi a4=true:=by decide +kernel
lemma u5:c5 ik 5:=p8 (I (G n5)) a9 eQ
lemma C5:c5 ev 5:=e3 (V (H (H (G b7))) (b8 u5))
lemma C6:c5 eu 5:=e3 (V (I (H (G b7))) (b8 u5))
lemma eR:b4 104025 70656 33369 iu 0 0 3 [] Gj a4=true:=by decide +kernel
lemma Hf:c5 104025 3:=p8 (G (J n5)) a9 eR
lemma fN:c5 1835463 3:=e3 (V (G (I (G b7))) (b8 Hf))
lemma eS:b4 jz kE 278727 ed 2080 2208 6 [] Gk a4=true:=by decide +kernel
lemma G0:c5 jz 6:=p8 (J (J n5)) (F m1 (F fN a9)) eS
lemma K7:c5 kC 6:=e3 (V (J (I (G b7))) (b8 G0))
lemma fO:c5 fz 5:=e3 (V (H (I (G b7))) (b8 m1))
lemma T1:c5 gZ 5:=e3 (V (I (I (G b7))) (b8 u5))
abbrev ma:=G (J b7)
lemma Hg:c5 iz 5:=e3 (V (G ma) (b8 u5))
lemma T2:c5 ip 5:=e3 (V (J ma) (b8 m1))
lemma eT:b4 fr 12886487040 3223633920 el gu 0x861861 7 [] Gl a4=true:=by decide +kernel
lemma u6:c5 fr 7:=p8 (H (J n5)) (F fO (F T1 (F Hg (F T2 a9)))) eT
lemma Qq:b4 29120 12544 16576 511 0 0 3 [] At a4=true:=by decide +kernel
lemma J8:c5 29120 3:=p8 (I (J n5)) a9 Qq
lemma fM:b4 ei 524320 36515610626 255 0 0 4 [] He kU=true:=by decide +kernel
lemma m2:N ei kU 4:=d6 (G (H n5)) a9 fM
lemma Qg:b4 ez 4296540192 36515610630 gl 32 33 6 [] Aj kU=true:=by decide +kernel
lemma q8:N ez kU 6:=d6 (J (H n5)) (F m2 a9) Qg
lemma J9:N ev lj 6:=V (H ma) q8
lemma Tx:b4 eo iR ir dt ew 0x219208628a2 8 [] Dz lj=true:=by decide +kernel
lemma eF:a3 eo lj 8 []:=f2 (H (H n5)) (F (b5 4031 m1) (F (b5 4031 C5) (F (b5 4031 C6) (F (b5 4031 K7) (F (b5 4031 u6) (F (b5 4031 J8) (F J9 a9))))))) Tx
lemma Ty:b4 eo iR ir dt fs 0x9208628a2 8 [eb] Ea a4=true:=by decide +kernel
lemma eG:a3 eo a4 8 [eb]:=f2 (I (H n5)) (F (b8 m1) (F (b8 C5) (F (b8 C6) (F (b8 K7) (F (b8 u6) (F (b8 J8) a9)))))) Ty
abbrev mb:=J (J b7)
lemma eH:a3 eo a4 8 []:=g4 eb (I ma) eF (g3 (G mb) eG)
lemma C7:c5 eo 8:=e3 (r0 eH)
lemma eU:b4 fc jL 16448 255 0 0 3 [] Gm a4=true:=by decide +kernel
lemma T3:c5 fc 3:=p8 (G (I n5)) a9 eU
lemma eV:b4 je jL 16469 gl 32 32 4 [] Gn a4=true:=by decide +kernel
lemma A0:c5 je 4:=p8 (J (I n5)) (F T3 a9) eV
lemma Hh:c5 gz 4:=e3 (V (J mb) (b8 A0))
lemma fP:c5 11182122 4:=e3 (V (H mb) (b8 A0))
lemma eW:b4 11448363 kR 10780683 ed 32 32 5 [] Go a4=true:=by decide +kernel
lemma fQ:c5 11448363 5:=p8 (H (I n5)) (F fP a9) eW
lemma T4:c5 jq 5:=e3 (V (I mb) (b8 fQ))
lemma u7:c5 fx 5:=e3 (V (G (H (J b7))) (b8 u5))
lemma cG:c5 kz 3:=e3 (V (J (H (J b7))) (b8 T3))
lemma Tb:b4 jx 1050912 8650821 gl 32 33 5 [] Dd kY=true:=by decide +kernel
lemma F7:N jx kY 5:=d6 (I (I n5)) (F (b5 4029 cG) a9) Tb
lemma T0:N gz kY 5:=V (H (H (J b7))) F7
lemma Fx:c5 ix 5:=e3 (V (I (H (J b7))) (b8 u5))
lemma Td:b4 kJ 1575200 8650951 ed 32 33 7 [] Df kY=true:=by decide +kernel
lemma Fz:N kJ kY 7:=d6 (G (G n6)) (F F7 a9) Td
abbrev lK:=I (J b7)
lemma Ga:N jP kY 7:=V (G lK) Fz
lemma Tu:b4 en ig ic dq ew 0x208a28a2923 8 [] Dw kY=true:=by decide +kernel
abbrev ml:=b5 4029 u7
lemma dZ:a3 en kY 8 []:=f2 (J (G n6)) (F (b3 (J lK) y5) (F (b5 4029 Hf) (F T0 (F (b5 4029 T4) (F ml (F (b5 4029 Fx) (F Ga a9))))))) Tu
lemma B7:N jf kS 4:=V (H lK) i4
lemma Qw:b4 im 4721696 8388754 gl 32 33 6 [] Az kV=true:=by decide +kernel
abbrev lQ:=b3 (I lK) B7
lemma R5:N im kV 6:=d6 (H (G n6)) (F lQ a9) Qw
abbrev lR:=G (H b7)
lemma Ew:N jQ kV 6:=V (G lR) R5
lemma Ud:b4 en ig ic dq hE 0x218a28e3 8 [eb] Ef kV=true:=by decide +kernel
abbrev lZ:=b3 (I lK) y5
lemma eM:a3 en kV 8 [eb]:=f2 (I (G n6)) (F lZ (F (b5 3069 Hh) (F (b5 3069 T4) (F (b5 3069 u7) (F Ew a9))))) Ud
lemma Ue:b4 en ig ic dq gu 0x8a28e3 8 [eb,du] Eg kS=true:=by decide +kernel
lemma eN:a3 en kS 8 [eb,du]:=f2 (G (J n6)) (F y5 (F (b5 4093 Hh) (F (b5 4093 T4) (F (b5 4093 u7) a9)))) Ue
lemma eA:a3 en kS 8 [eb]:=g4 du (J lR) eM (g3 (H lR) eN)
lemma eB:a3 en kS 8 []:=g4 eb (I lR) dZ (g3 (G mb) eA)
lemma T5:N en kS 8:=r0 eB
lemma fR:c5 55834787892 5:=e3 (V (G (J (H b7))) (b8 m1))
lemma T6:c5 kH 5:=e3 (V (J (J (H b7))) (b8 m1))
lemma eX:b4 iD 5846272 jK it 32 32 6 [] Gp a4=true:=by decide +kernel
lemma T7:c5 iD 6:=p8 (J (J n6)) (F m1 a9) eX
lemma T8:c5 im 5:=e3 (V (H (J (H b7))) (b8 m1))
lemma K8:c5 91542 4:=e3 (V (I (J (H b7))) (b8 A0))
lemma T9:c5 jv 5:=e3 (V (G (H (H b7))) (b8 m1))
lemma U0:c5 kK 5:=e3 (V (J (H (H b7))) (b8 m1))
lemma U1:c5 kI 6:=e3 (V (H (H (H b7))) (b8 T7))
lemma K9:c5 jE 6:=e3 (V (I (H (H b7))) (b8 T7))
lemma eY:b4 fv iQ kB iu 0 0 5 [] Gq a4=true:=by decide +kernel
lemma C8:c5 fv 5:=p8 (H (J n6)) a9 eY
lemma L7:N il kS 4:=V (G (I (H b7))) i4
lemma F6:N iH la 4:=V (J (I (H b7))) i4
lemma Gf:N 91520 kS 4:=V (H (I (H b7))) F6
lemma Ts:b4 gr jy kA ef eg iU 8 [] Du kS=true:=by decide +kernel
lemma dT:a3 gr kS 8 []:=f2 (I (J n6)) (F (b5 4093 T6) (F (b5 4093 T8) (F (b5 4093 K8) (F (b5 4093 T9) (F (b5 4093 U0) (F (b5 4093 U1) (F (b5 4093 K9) (F (b5 4093 C8) (F L7 (F Gf a9)))))))))) Ts
lemma L8:N hJ kT 4:=V (I (I (H b7))) s0
abbrev lS:=G (I b7)
lemma S8:N il kT 4:=V (G lS) i4
lemma Tz:b4 gr jy kA ef eg iU 8 [4032] Eb kT=true:=by decide +kernel
lemma eI:a3 gr kT 8 [4032]:=f2 (G (H n6)) (F (b5 4091 T6) (F (b5 4091 T8) (F (b5 4091 K8) (F (b5 4091 T9) (F (b5 4091 U0) (F (b5 4091 U1) (F (b5 4091 K9) (F (b5 4091 C8) (F L8 (F S8 a9)))))))))) Tz
lemma Ua:b4 gr jy kA ef fb 0x8a18628a38a2 8 [4032,ff] Ec a4=true:=by decide +kernel
lemma eJ:a3 gr a4 8 [4032,ff]:=f2 (J (H n6)) (F (b8 T6) (F (b8 T8) (F (b8 K8) (F (b8 T9) (F (b8 U0) (F (b8 U1) (F (b8 K9) (F (b8 C8) a9)))))))) Ua
lemma dU:a3 gr a4 8 [4032]:=g4 ff (J lS) eI (g3 (H lS) eJ)
abbrev md:=J (I b7)
lemma dV:a3 gr a4 8 []:=g4 4032 (I lS) dT (g3 (G md) dU)
lemma Hi:c5 gr 8:=e3 (r0 dV)
lemma U2:c5 jw 5:=e3 (V (J md) (b8 m1))
lemma fS:c5 13372659 6:=e3 (V (H md) (b8 G0))
lemma L1:c5 iA 4:=e3 (V (I md) (b8 A0))
lemma L2:c5 jF 4:=e3 (V (G (H (I b7))) (b8 A0))
lemma L4:c5 kD 4:=e3 (V (J (H (I b7))) (b8 A0))
lemma fT:c5 12247086 6:=e3 (V (H (H (I b7))) (b8 G0))
lemma Hj:c5 15208122 6:=e3 (V (I (H (I b7))) (b8 G0))
lemma fU:c5 15974460 6:=e3 (V (G (I (I b7))) (b8 G0))
lemma eZ:b4 fg iQ jG el gu 0x861860 6 [] Gr a4=true:=by decide +kernel
lemma G1:c5 fg 6:=p8 (H (H n6)) (F C8 (F L1 (F L2 (F L4 a9)))) eZ
lemma fA:b4 16510910 jy 10535582 dm jh 0x228a28a4924824 9 [] Gs a4=true:=by decide +kernel
lemma fV:c5 16510910 9:=p8 (I (H n6)) (F K8 (F Hi (F L1 (F L2 (F L4 (F fT (F Hj (F fU (F G1 a9))))))))) fA
lemma fB:b4 fv iQ kB iu 0 0 7 [] Gt ld=true:=by decide +kernel
lemma U3:N fv ld 7:=d6 (G (I n6)) a9 fB
lemma fC:b4 fg iQ jG el 32 32 8 [] Gu ld=true:=by decide +kernel
lemma Hk:N fg ld 8:=d6 (J (I n6)) (F U3 a9) fC
lemma fD:b4 dh dz dx dq 32 32 9 [] Gv ld=true:=by decide +kernel
lemma fW:a3 dh ld 9 []:=f2 (H (I n6)) (F Hk a9) fD
lemma fE:b4 fj 8590460928 ia iu 0 0 7 [] Gw lh=true:=by decide +kernel
lemma L5:N fj lh 7:=d6 (I (I n6)) a9 fE
lemma fF:b4 ek iS ia el 32 32 8 [] Gx lh=true:=by decide +kernel
lemma L6:N ek lh 8:=d6 (G (G n7)) (F L5 a9) fF
lemma U4:N ek lf 8:=V (J (I (I b7))) L6
lemma fG:b4 dh dz dx dq 32 32 9 [bR] Gy lf=true:=by decide +kernel
lemma fX:a3 dh lf 9 [bR]:=f2 (J (G n7)) (F U4 a9) fG
lemma Hl:N fg lg 8:=V (H (I (I b7))) Hk
lemma fH:b4 dh dz dx dq 32 32 9 lD Gz lg=true:=by decide +kernel
lemma fY:a3 dh lg 9 lD:=f2 (H (G n7)) (F Hl a9) fH
lemma fI:b4 dh dz dx dq 32 32 9 ly Ha lh=true:=by decide +kernel
lemma fZ:a3 dh lh 9 ly:=f2 (I (G n7)) (F L6 a9) fI
lemma U5:N ij kS 4:=V (I (I (I b7))) i4
lemma gA:N iH kS 4:=V (G (G (G b6))) s0
lemma U6:c5 fp 7:=e3 (V (J (G (G b6))) (b8 u6))
lemma fJ:b4 fk kF 36517707786 iu 0 0 5 [] Hb kU=true:=by decide +kernel
lemma U7:N fk kU 5:=d6 (G (J n7)) a9 fJ
lemma Hm:N fj kS 5:=V (H (G (G b6))) U7
lemma C1:c5 hY 5:=e3 (V (I (G (G b6))) (b8 u5))
set_option maxHeartbeats 0 in
lemma fK:b4 dh dz dx dq fb 0x8e3864924922 9 lE Hc kS=true:=by decide +kernel
lemma gB:a3 dh kS 9 lE:=f2 (J (J n7)) (F (b5 4093 G1) (F y4 (F L7 (F U5 (F gA (F (b5 4093 U6) (F Hm (F (b5 4093 C1) a9)))))))) fK
abbrev lP:=J (G b6)
lemma gC:a3 dh kS 9 ly:=g4 er (G lP) fZ (g3 (J lP) gB)
lemma gD:a3 dh kS 9 lD:=g4 dr (H lP) fY (g3 (I lP) gC)
abbrev lO:=H (G b6)
lemma gE:a3 dh kS 9 [bR]:=g4 dn (G lO) fX (g3 (J lO) gD)
lemma gF:a3 dh kS 9 []:=g4 bR (H lO) fW (g3 (I lO) gE)
lemma G2:N dh kS 9:=r0 gF
lemma gG:N kz lc 4:=V (G (I (G b6))) i4
lemma gH:N ij lc 4:=V (J (I (G b6))) s0
lemma gI:N 38654708004 lc 4:=V (H (I (G b6))) i4
lemma gJ:N ey lc 4:=V (I (I (G b6))) s0
lemma gK:N fj lc 5:=V (G (G (J b6))) U7
lemma Hn:N jD kT 4:=V (J (G (J b6))) i4
lemma fL:b4 ej kE jK gl 2080 2145 6 [] Hd kT=true:=by decide +kernel
lemma q9:N ej kT 6:=d6 (H (J n7)) (F Hn (F L8 a9)) fL
lemma gL:N 47244643116 lc 6:=V (H (G (J b6))) q9
lemma gM:N jv lc 6:=V (I (G (J b6))) q9
lemma gN:N iM kX 4:=V (G (J (J b6))) m2
lemma gO:N 10740039690 kX 4:=V (J (J (J b6))) m2
lemma Ug:N 45108338688 kX 6:=V (H (J (J b6))) q8
lemma Uh:N 45097328682 kX 6:=V (I (J (J b6))) q8
lemma Ui:N 10737459210 kX 4:=V (G (H (J b6))) m2
lemma Eh:N ke kX 4:=V (J (H (J b6))) m2
lemma Qh:b4 gp 8590598176 36517740554 ed fs 0x8e38618e3 8 [] Ak kX=true:=by decide +kernel
lemma z7:N gp kX 8:=d6 (I (J n7)) (F gN (F gO (F Ug (F Uh (F Ui (F Eh a9)))))) Qh
lemma J7:N ec lc 8:=V (H (H (J b6))) z7
lemma Ei:N kd lc 4:=V (I (H (J b6))) m2
abbrev lW:=I (J b6)
lemma Uj:N jg lc 4:=V (G lW) m2
lemma Qi:b4 ea ga fy dt eg 0x9248228a3924924 9 [] Al lc=true:=by decide +kernel
lemma Uk:N ea lc 9:=d6 (G (H n7)) (F gG (F gH (F gI (F gJ (F gK (F gL (F gM (F J7 (F Ei (F Uj a9)))))))))) Qi
lemma Ul:a3 ea ld 9 []:=y3 [] (b3 (J lW) Uk)
lemma Qj:b4 ea ga fy dt 32 32 9 [bR] Am lf=true:=by decide +kernel
lemma Um:a3 ea lf 9 [bR]:=f2 (J (H n7)) (F U4 a9) Qj
lemma Qk:b4 iW 70656 33344 511 0 0 3 [] An kV=true:=by decide +kernel
lemma v9:N iW kV 3:=d6 (H (H n7)) a9 Qk
lemma Ej:N kx kV 3:=V (H lW) v9
lemma Vb:c5 gg 3:=e3 (V (I lW) (b8 T3))
lemma Qs:b4 hU kR 8650755 gl 32 33 5 [] Av kT=true:=by decide +kernel
lemma t9:N hU kT 5:=d6 (I (H n7)) (F (b5 4091 Vb) a9) Qs
lemma El:N jW kT 5:=V (G (G (H b6))) t9
lemma Gg:N kv kW 5:=V (J (G (H b6))) El
lemma Ql:b4 gy 25774525440 ia el gu 0x8a48e3 8 [] Ao kV=true:=by decide +kernel
abbrev lN:=H (G (H b6))
lemma B8:N gy kV 8:=d6 (G (I n7)) (F lZ (F lQ (F Ej (F (b3 lN Gg) a9)))) Ql
lemma Un:N ek lg 8:=V (I (G (H b6))) B8
lemma Qm:b4 ea ga fy dt 32 32 9 lD Ap lg=true:=by decide +kernel
lemma Uo:a3 ea lg 9 lD:=f2 (J (I n7)) (F Un a9) Qm
lemma Qn:b4 ea ga fy dt 32 32 9 ly Aq lh=true:=by decide +kernel
lemma Up:a3 ea lh 9 ly:=f2 (H (I n7)) (F L6 a9) Qn
lemma Uq:c5 11537196 4:=e3 (V (G (J (H b6))) (b8 A0))
lemma Ge:c5 12061614 6:=e3 (V (J (J (H b6))) (b8 K7))
set_option maxHeartbeats 0 in
lemma Qo:b4 ea ga fy dt hE 0x22923924 9 lE Ar kS=true:=by decide +kernel
lemma Ur:a3 ea kS 9 lE:=f2 (I (I n7)) (F U5 (F y4 (F Hm (F (b5 4093 Uq) (F (b5 4093 Ge) a9))))) Qo
lemma Us:a3 ea kS 9 ly:=g4 er (G lP) Up (g3 (J lP) Ur)
lemma Ut:a3 ea kS 9 lD:=g4 dr (H lP) Uo (g3 (I lP) Us)
lemma Uu:a3 ea kS 9 [bR]:=g4 dn (G lO) Um (g3 (J lO) Ut)
lemma Uv:a3 ea kS 9 []:=g4 bR (H lO) Ul (g3 (I lO) Uu)
lemma R4:N ea kS 9:=r0 Uv
lemma Uw:N iJ kS 9:=V (H (J (H b6))) R4
lemma Qp:b4 jO 25774730272 36517741210 dm 32 32 10 [] As kS=true:=by decide +kernel
lemma Ux:N jO kS 10:=d6 (G (G n8)) (F Uw a9) Qp
lemma Ek:N ky kV 3:=V (I (J (H b6))) v9
lemma Uy:c5 1331520 3:=e3 (V (G (H (H b6))) (b8 J8))
lemma Qr:b4 5592384 5313792 278592 iu 32 32 4 [] Au a4=true:=by decide +kernel
lemma Uz:c5 5592384 4:=p8 (J (G n8)) (F Uy a9) Qr
lemma Va:c5 13312050 4:=e3 (V (J (H (H b6))) (b8 Uz))
lemma Qt:b4 gn 17184792608 36515610642 ed 2080 2146 7 [] Aw kT=true:=by decide +kernel
lemma z8:N gn kT 7:=d6 (H (G n8)) (F (b5 4091 Va) (F El a9)) Qt
lemma Em:N kp kW 7:=V (H (H (H b6))) z8
lemma Vc:N 61203521088 kW 7:=V (I (H (H b6))) z8
set_option maxHeartbeats 0 in
lemma Qu:b4 ex ks iP gb fs 0x861965924 9 [] Ax kV=true:=by decide +kernel
lemma En:N ex kV 9:=d6 (I (G n8)) (F lZ (F (b3 (I lK) i4) (F v9 (F Ek (F (b3 lN Em) (F (b3 lN Vc) a9)))))) Qu
lemma Qv:b4 dv et fa dm 32 32 10 [] Ay kV=true:=by decide +kernel
lemma Vd:a3 dv kV 10 []:=f2 (G (J n8)) (F En a9) Qv
abbrev me:=I (H b6)
lemma Ve:N iK lc 6:=V (G me) q9
lemma Vf:N fq ld 6:=V (J me) R5
lemma Qx:b4 fp 12885043456 kk el hE 0x218638e3 8 [] Ba ld=true:=by decide +kernel
lemma Eo:N fp ld 8:=d6 (J (J n8)) (F (b3 (H me) y4) (F (b3 (J lW) Ei) (F (b3 (H me) L7) (F (b3 (J lW) Ve) (F Vf a9))))) Qx
lemma Qy:b4 jN 30064979200 kk gb 32 32 9 [] Bb ld=true:=by decide +kernel
lemma Vg:N jN ld 9:=d6 (H (J n8)) (F Eo a9) Qy
lemma Vh:N ex ld 9:=V (I me) Vg
lemma Qz:b4 dv et fa dm 32 32 10 [du] Bc ld=true:=by decide +kernel
lemma Vi:a3 dv ld 10 [du]:=f2 (I (J n8)) (F Vh a9) Qz
abbrev lT:=G (I b6)
lemma Ep:N iV lj 4:=V (G lT) s0
lemma Ra:b4 es 12885039360 iP el gv 0x218e2 8 [] Bd kY=true:=by decide +kernel
lemma F3:N es kY 8:=d6 (G (H n8)) (F ml (F (b3 (J lT) Ep) (F (b3 (J lT) J9) a9))) Ra
lemma Rb:b4 ex ks iP gb 32 32 9 [] Be kY=true:=by decide +kernel
lemma Eq:N ex kY 9:=d6 (J (H n8)) (F F3 a9) Rb
lemma Vj:N ex lf 9:=V (H lT) Eq
lemma Rc:b4 dv et fa dm 32 32 10 [du,bR] Bf lf=true:=by decide +kernel
lemma Vk:a3 dv lf 10 [du,bR]:=f2 (H (H n8)) (F Vj a9) Rc
lemma Vl:N es lg 8:=V (I lT) Eo
lemma Rd:b4 dv et fa dm 32 33 10 lI Bg lg=true:=by decide +kernel
lemma Vm:a3 dv lg 10 lI:=f2 (I (H n8)) (F Vl a9) Rd
lemma Re:b4 dv et fa dm 32 32 10 lF Bh kY=true:=by decide +kernel
lemma Vn:a3 dv kY 10 lF:=f2 (G (I n8)) (F Eq a9) Re
lemma R6:N iV kS 4:=V (G (J (I b6))) i4
lemma F4:c5 es 7:=e3 (V (J (J (I b6))) (b8 u6))
lemma Er:c5 jT 6:=e3 (V (H (J (I b6))) (b8 T7))
lemma dI:N 51539610672 kW 4:=V (I (J (I b6))) F6
lemma Tv:b4 gx kt km dt fs 0x8e18628e3 8 [] Dx kV=true:=by decide +kernel
lemma eC:a3 gx kV 8 []:=f2 (J (I n8)) (F (b3 (I lK) y4) (F lZ (F (b5 3069 fR) (F (b5 3069 Er) (F Ew (F (b3 lN dI) a9)))))) Tv
lemma Tw:b4 gx kt km dt gv 0x218e3 8 [du] Dy kS=true:=by decide +kernel
lemma eD:a3 gx kS 8 [du]:=f2 (H (I n8)) (F y4 (F y5 (F (b5 4093 Er) a9))) Tw
abbrev lX:=H (I b6)
lemma eE:a3 gx kS 8 []:=g4 du (J lR) eC (g3 (G lX) eD)
lemma Vo:N gx kS 8:=r0 eE
lemma Rf:b4 120669 jL 49757 it 32 33 6 [] Bi kS=true:=by decide +kernel
lemma Es:N 120669 kS 6:=d6 (I (I n8)) (F i4 a9) Rf
set_option maxHeartbeats 0 in
lemma Rg:b4 dv et fa dm ew 0x23862964961 10 [eb,dr,dn,du,bR] Bj kS=true:=by decide +kernel
lemma Vp:a3 dv kS 10 [eb,dr,dn,du,bR]:=f2 (G (G n9)) (F T5 (F y4 (F (b5 4093 C5) (F R6 (F (b5 4093 F4) (F Vo (F Es a9))))))) Rg
lemma Vq:a3 dv kS 10 lF:=g4 eb (I lR) Vn (g3 (J lX) Vp)
lemma Vr:a3 dv kS 10 lI:=g4 dr (H lP) Vm (g3 (H lX) Vq)
lemma Vs:a3 dv kS 10 [du,bR]:=g4 dn (G lO) Vk (g3 (I lX) Vr)
lemma Vt:a3 dv kS 10 [du]:=g4 bR (H lO) Vi (g3 (G (I (I b6))) Vs)
lemma Vu:a3 dv kS 10 []:=g4 du (J lR) Vd (g3 (G lX) Vt)
lemma Et:N dv kS 10:=r0 Vu
lemma Rh:b4 hW kr kl fo 32 32 11 [] Bk kS=true:=by decide +kernel
lemma Vv:N hW kS 11:=d6 (J (G n9)) (F Et a9) Rh
lemma Vw:N iI kS 10:=V (J (I (I b6))) Et
lemma Vx:c5 49073541120 7:=e3 (V (H (I (I b6))) (b8 u6))
lemma dF:c5 11983680 6:=e3 (V (I (I (I b6))) (b8 fS))
abbrev lM:=G (G c0)
lemma dG:N 24966 kS 4:=V (G lM) Eh
def R0:List E:=[⟨63,0xfff000000000000000000007f,0xf01e007803e003c00f001e007807801f000f007807803e003c00f000101080422102041020109f,0xfff0000000000000000000060,0xf01e007803e003c00f001e007807801f000f007807803e003c00ffff10108042210204102010e0,0xf01e007803e003c00f001e007807801f000f007807803e003c00f0001010804221020410201080,jl,0,jl,0x41041000000001040041041001040000000000000000⟩,⟨0x3f000,0x7fffffffffffff80000000000000000000000001ffffe00000,0x1800800400600060008003000400600000000000000000c000c001001800410004020078c1800800,0x7fffffffffffff80000000000000000000000001873e600000,0x1800800400600060008003000400607fffffffffffff80c000c0010018004100040201873e600800,0x1800800400600060008003000400600000000000000000c000c00100180041000402000000000800,jd,0,jd,0x40001041041041041041001041041000041000041041⟩,⟨0xfc0000,0xffffffffff800000000000000000000000000000000001fffe0000000000,0xe00300380180038007000000000000030003800e0060030007000e006000800401dc388002080020,0xffffffffff80000000000000000000000000000000000023c60000000000,0xe0030038018003800700ffffffffff830003800e0060030007000e00600080040023c68002080020,0xe00300380180038007000000000000030003800e0060030007000e00600080040000008002080020,jb,0,jb,0x1041040000040040001041041001000000041000041⟩,⟨0xfc0000000,0x7fffffffff8000000000000000000000000000000000000000000000000ffff800000000000000000,0x6001c003800e001c006006000e000c006006001c003800c00ee0e400000810208100040,0x7fffffffff800000000000000000000000000000000000000000000000011f1800000000000000000,0x7fffffffffe001c003800e001c006006000e000c006006001c003800c0011f1c00000810208100040,0x6001c003800e001c006006000e000c006006001c003800c000000400000810208100040,iX,0,iX,0x1041000001041041040041041000000000000⟩,⟨0x41041041,0x7ff80000000000000000000000000000fe00000,0x1211522488a84248449112422488a88a5212491528800250249049214a1220208884408000e612101,0x7ff800000000000000000000000000001800000,0x1211522488a84248449112422488a88a5212491528fffa50249049214a12202088844080001812101,0x1211522488a84248449112422488a88a5212491528800250249049214a12202088844080000012101,iY,0,iY,0x41001041001001000000041000040000001000⟩,⟨0x82082082,0x7ff80000000fff800000000000000000000000000fe03f0000000,0x202284481140848089022484491100048424822000288c80490092029024404111000c60330024202,0x7ff80000000fff8000000000000000000000000003800c0000000,0x20228448114084808902248449117ffc8424822fffa88c804900920290244041110003800c0024202,0x202284481140848089022484491100048424822000288c80490092029024404111000000000024202,jk,0,jk,0x41040000040040040040041041001000001041040041⟩,⟨0x104104104,0x1fff80000003fff0001fff8000000000000000000000003fff000000f803e1f000000000f80,0x8408800002080210000010800002100040004001001004800500000080001800603002840800884,0x1fff80000003fff0001fff8000000000000000000000003fff000000e00381c000000000700,0x84089fff82080213fff0109fff8210004000400100100480053fff008000e00381c002840800704,0x8408800002080210000010800002100040004001001004800500000080000000000002840800004,ji,0,ji,0x41001041040041041041040041001001041001041001⟩,⟨0x208208208,0xffe00000000000000000000000000000000000000000000000000000ff0000000000000000000,0x4548001162151015202c4129026215212881148252132129022a045425401f0222088105081048408,0xffe00000000000000000000000000000000000000000000000000000e00000000000000000000,0x4548fff162151015202c4129026215212881148252132129022a04542540e00222088105081048408,0x4548001162151015202c4129026215212881148252132129022a04542540000222088105081048408,ja,0,ja,0x1040041041041001041041041041041000000000000⟩,⟨0x410410410,0x7fff0000000001fffc000fffe0000000000ffff0000000001fffc000000f00003c1e0001c0000f000,0x1000400200000008000000400400100000004004002000000080001000004020000400001010,0x7fff0000000001fffc000fffe0000000000ffff0000000001fffc000000e0000381c000180000e000,0x7fff0100040021fffc008fffe0040040010ffff0040040021fffc008000e0000381c000180000e010,0x1000400200000008000000400400100000004004002000000080000000000000000000000010,iZ,0,iZ,0x41000000001040041001001040040041040000000⟩,⟨fs,0x7ffe000000000000000007fff00000000007ffe0000000fff00007c000001e0001f007f,0x80020020000012002400800100040000008200880440000104020800008808440110218000180060,0x7ffe000000000000000007fff00000000007ffe0000000fff000038000000600007001f,0x8002002007fff200240080010004007fff82008804407fff0402080fff880838011020600007001f,0x80020020000012002400800100040000008200880440000104020800008808000110200000000000,jc,0,jc,0x1041040001000041041041041040041000041041040⟩]
set_option maxHeartbeats 0 in
lemma Pw:R0=k9 Z ee Bl (B 4077):=by rfl
noncomputable abbrev Qb:=J2 Z ee eh aN bL
abbrev R2:List h7:=[⟨0,Nat.sub iT (e8 R0),R0⟩]
abbrev e1:=R2.flatMap (fun s=>k3 Z aN bL 12 (true,s))
noncomputable abbrev j4:=Q5 Z ee eh aN bL 12
noncomputable abbrev d8:=Q5 Z ee eh aN bL 11
set_option maxHeartbeats 0 in
lemma Ph:(e1.take 1).all (j4)=true:=by decide +kernel
abbrev v4:=((e1.drop 1).take 1).flatMap (k3 Z aN bL 11)
set_option maxHeartbeats 0 in
lemma Mc:(v4.take 3).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Md:((v4.drop 3).take 2).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Me:((v4.drop 5).take 1).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mf:((v4.drop 6).take 1).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mg:((v4.drop 7).take 1).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mh:((v4.drop 8).take 11).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mi:((v4.drop 19).take 5).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mj:(v4.drop 24).all (d8)=true:=by decide +kernel
lemma Nn:v4.all (d8)=true:=o6 Mc (g2 Md (g2 Me (g2 Mf (g2 Mg (g2 Mh (g2 Mi Mj))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pi:((e1.drop 1).take 1).all (j4)=true:=o7 Z ee eh aN bL 9 ((e1.drop 1).take 1) (by decide +kernel) Nn
abbrev B0:=((e1.drop 2).take 1).flatMap (k3 Z aN bL 11)
set_option maxHeartbeats 0 in
lemma Ml:(B0.take 5).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mm:((B0.drop 5).take 15).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mn:((B0.drop 20).take 3).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mo:((B0.drop 23).take 10).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mp:(B0.drop 33).all (d8)=true:=by decide +kernel
lemma No:B0.all (d8)=true:=o6 Ml (g2 Mm (g2 Mn (g2 Mo Mp)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pj:((e1.drop 2).take 1).all (j4)=true:=o7 Z ee eh aN bL 9 ((e1.drop 2).take 1) (by decide +kernel) No
abbrev I8:=((e1.drop 3).take 1).flatMap (k3 Z aN bL 11)
set_option maxHeartbeats 0 in
lemma Mq:(I8.take 5).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mr:((I8.drop 5).take 11).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ms:(I8.drop 16).all (d8)=true:=by decide +kernel
lemma Np:I8.all (d8)=true:=o6 Mq (g2 Mr Ms)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pk:((e1.drop 3).take 1).all (j4)=true:=o7 Z ee eh aN bL 9 ((e1.drop 3).take 1) (by decide +kernel) Np
abbrev E5:=((e1.drop 4).take 1).flatMap (k3 Z aN bL 11)
set_option maxHeartbeats 0 in
lemma Mt:(E5.take 7).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mu:((E5.drop 7).take 7).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mv:((E5.drop 14).take 8).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mw:(E5.drop 22).all (d8)=true:=by decide +kernel
lemma Nq:E5.all (d8)=true:=o6 Mt (g2 Mu (g2 Mv Mw))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pl:((e1.drop 4).take 1).all (j4)=true:=o7 Z ee eh aN bL 9 ((e1.drop 4).take 1) (by decide +kernel) Nq
set_option maxHeartbeats 0 in
lemma Pm:((e1.drop 5).take 2).all (j4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pn:((e1.drop 7).take 1).all (j4)=true:=by decide +kernel
abbrev Q1:=((e1.drop 8).take 1).flatMap (k3 Z aN bL 11)
set_option maxHeartbeats 0 in
lemma Mx:(Q1.take 19).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma My:(Q1.drop 19).all (d8)=true:=by decide +kernel
lemma Nr:Q1.all (d8)=true:=o6 Mx My
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Po:((e1.drop 8).take 1).all (j4)=true:=o7 Z ee eh aN bL 9 ((e1.drop 8).take 1) (by decide +kernel) Nr
abbrev Q2:=((e1.drop 9).take 1).flatMap (k3 Z aN bL 11)
set_option maxHeartbeats 0 in
lemma Mz:(Q2.take 16).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Na:(Q2.drop 16).all (d8)=true:=by decide +kernel
lemma Ns:Q2.all (d8)=true:=o6 Mz Na
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pp:((e1.drop 9).take 1).all (j4)=true:=o7 Z ee eh aN bL 9 ((e1.drop 9).take 1) (by decide +kernel) Ns
set_option maxHeartbeats 0 in
lemma Pq:((e1.drop 10).take 1).all (j4)=true:=by decide +kernel
abbrev P3:=((e1.drop 11).take 1).flatMap (k3 Z aN bL 11)
set_option maxHeartbeats 0 in
lemma Kq:(P3.take 13).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kr:(P3.drop 13).all (d8)=true:=by decide +kernel
lemma Lv:P3.all (d8)=true:=o6 Kq Kr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Om:((e1.drop 11).take 1).all (j4)=true:=o7 Z ee eh aN bL 9 ((e1.drop 11).take 1) (by decide +kernel) Lv
set_option maxHeartbeats 0 in
lemma On:((e1.drop 12).take 1).all (j4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oo:((e1.drop 13).take 1).all (j4)=true:=by decide +kernel
abbrev P4:=((e1.drop 14).take 1).flatMap (k3 Z aN bL 11)
set_option maxHeartbeats 0 in
lemma Ks:(P4.take 7).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kt:(P4.drop 7).all (d8)=true:=by decide +kernel
lemma Lw:P4.all (d8)=true:=o6 Ks Kt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Op:((e1.drop 14).take 1).all (j4)=true:=o7 Z ee eh aN bL 9 ((e1.drop 14).take 1) (by decide +kernel) Lw
abbrev x3:=((e1.drop 15).take 1).flatMap (k3 Z aN bL 11)
set_option maxHeartbeats 0 in
lemma Ku:(x3.take 2).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kv:((x3.drop 2).take 4).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kw:((x3.drop 6).take 3).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kx:((x3.drop 9).take 13).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ky:((x3.drop 22).take 4).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kz:((x3.drop 26).take 8).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma La:(x3.drop 34).all (d8)=true:=by decide +kernel
lemma Lx:x3.all (d8)=true:=o6 Ku (g2 Kv (g2 Kw (g2 Kx (g2 Ky (g2 Kz La)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oq:((e1.drop 15).take 1).all (j4)=true:=o7 Z ee eh aN bL 9 ((e1.drop 15).take 1) (by decide +kernel) Lx
abbrev I4:=((e1.drop 16).take 1).flatMap (k3 Z aN bL 11)
set_option maxHeartbeats 0 in
lemma Lb:(I4.take 5).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lc:((I4.drop 5).take 10).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ld:(I4.drop 15).all (d8)=true:=by decide +kernel
lemma Ly:I4.all (d8)=true:=o6 Lb (g2 Lc Ld)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Os:((e1.drop 16).take 1).all (j4)=true:=o7 Z ee eh aN bL 9 ((e1.drop 16).take 1) (by decide +kernel) Ly
abbrev P5:=((e1.drop 17).take 1).flatMap (k3 Z aN bL 11)
set_option maxHeartbeats 0 in
lemma Le:(P5.take 16).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lf:(P5.drop 16).all (d8)=true:=by decide +kernel
lemma Lz:P5.all (d8)=true:=o6 Le Lf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ot:((e1.drop 17).take 1).all (j4)=true:=o7 Z ee eh aN bL 9 ((e1.drop 17).take 1) (by decide +kernel) Lz
abbrev I5:=((e1.drop 18).take 1).flatMap (k3 Z aN bL 11)
set_option maxHeartbeats 0 in
lemma Lg:(I5.take 17).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lh:((I5.drop 17).take 10).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Li:(I5.drop 27).all (d8)=true:=by decide +kernel
lemma Ma:I5.all (d8)=true:=o6 Lg (g2 Lh Li)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ou:((e1.drop 18).take 1).all (j4)=true:=o7 Z ee eh aN bL 9 ((e1.drop 18).take 1) (by decide +kernel) Ma
set_option maxHeartbeats 0 in
lemma Ov:((e1.drop 19).take 11).all (j4)=true:=by decide +kernel
abbrev P6:=((e1.drop 30).take 1).flatMap (k3 Z aN bL 11)
set_option maxHeartbeats 0 in
lemma Lj:(P6.take 12).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lk:(P6.drop 12).all (d8)=true:=by decide +kernel
lemma Mb:P6.all (d8)=true:=o6 Lj Lk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ow:((e1.drop 30).take 1).all (j4)=true:=o7 Z ee eh aN bL 9 ((e1.drop 30).take 1) (by decide +kernel) Mb
set_option maxHeartbeats 0 in
lemma Ox:((e1.drop 31).take 1).all (j4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oy:((e1.drop 32).take 1).all (j4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oz:((e1.drop 33).take 1).all (j4)=true:=by decide +kernel
abbrev P7:=((e1.drop 34).take 1).flatMap (k3 Z aN bL 11)
set_option maxHeartbeats 0 in
lemma Ll:(P7.take 14).all (d8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lm:(P7.drop 14).all (d8)=true:=by decide +kernel
lemma Mk:P7.all (d8)=true:=o6 Ll Lm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pa:((e1.drop 34).take 1).all (j4)=true:=o7 Z ee eh aN bL 9 ((e1.drop 34).take 1) (by decide +kernel) Mk
set_option maxHeartbeats 0 in
lemma Pb:((e1.drop 35).take 3).all (j4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pc:(e1.drop 38).all (j4)=true:=by decide +kernel
lemma Pz:e1.all (j4)=true:=o6 Ph (g2 Pi (g2 Pj (g2 Pk (g2 Pl (g2 Pm (g2 Pn (g2 Po (g2 Pp (g2 Pq (g2 Om (g2 On (g2 Oo (g2 Op (g2 Oq (g2 Os (g2 Ot (g2 Ou (g2 Ov (g2 Ow (g2 Ox (g2 Oy (g2 Oz (g2 Pa (g2 Pb Pc))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ri:R2.all (Qb 13)=true:=W0 Z ee eh aN bL 10 R2 (by decide +kernel) Pz
lemma Vy:a3 Z (B 4077) 13 (B 4077):=Hv Pw (H (G n9)) (F (b3 (J lM) s1) (F (b3 (J lM) i3) (F (b3 (J lM) gQ) (F (b3 (J lM) gR) (F (b3 (J lM) gS) (F (b3 (J lM) gT) (F (b3 (J lM) gU) (F (b3 (J lM) gV) (F (b3 (H lM) y4) (F (b3 (H lM) y5) (F (b5 4077 C7) (F (b3 (H lM) T5) (F (b5 4077 fV) (F (b3 (H lM) G2) (F (b3 (H lM) Ux) (F (b3 (H lM) R4) (F (b3 (H lM) Vv) (F (b3 (H lM) Vw) (F (b5 4077 Vx) (F (b5 4077 Hi) (F (b3 (H lM) Es) (F (b5 4077 K7) (F (b5 4077 u7) (F (b5 4077 C6) (F (b5 4077 C5) (F (b5 4077 dF) (F (b5 4077 K9) (F (b5 4077 Hj) (F (b5 4077 Ge) (F (b3 (H lM) dG) a9)))))))))))))))))))))))))))))) Ri
lemma F5:N jC kV 3:=V (I lM) v9
lemma Rj:b4 14380416 5975296 kB kP 32 34 7 [] Bm kV=true:=by decide +kernel
lemma Vz:N 14380416 kV 7:=d6 (I (G n9)) (F lQ a9) Rj
lemma Rk:b4 iD 5846272 jK it 2080 2274 7 [] Bn kV=true:=by decide +kernel
lemma Eu:N iD kV 7:=d6 (G (J n9)) (F (b3 (I lK) i4) (F F5 a9)) Rk
set_option maxHeartbeats 0 in
lemma Rl:b4 14646720 5979392 8667328 0x3ffffffffffff fs 0x921865924 9 [] Bo kV=true:=by decide +kernel
lemma Wa:N 14646720 kV 9:=d6 (J (J n9)) (F (b3 (I lK) i4) (F lQ (F F5 (F Vz (F Eu (F (b3 (I lK) Gf) a9)))))) Rl
lemma Rm:b4 jR 21480815872 37589631168 fh 32 32 10 [] Bp kV=true:=by decide +kernel
lemma Wb:N jR kV 10:=d6 (H (J n9)) (F Wa a9) Rm
lemma Wc:N 59993190400 lm 10:=V (G (J (G c0))) Wb
lemma Ev:N 6817408 kV 3:=V (J (J (G c0))) v9
lemma Rn:b4 kh kR 37589614595 ed 32 32 6 [] Bq kT=true:=by decide +kernel
lemma Wd:N kh kT 6:=d6 (I (J n9)) (F t9 a9) Rn
lemma We:N 28998108864 kW 6:=V (H (J (G c0))) Wd
lemma Wf:N 52613550129 kT 5:=V (I (J (G c0))) t9
lemma Ro:b4 jV 17184796704 37589614611 dq gv 0x228a0 8 [] Br kT=true:=by decide +kernel
lemma Wg:N jV kT 8:=d6 (G (H n9)) (F z8 (F t9 (F Wf a9))) Ro
lemma Wh:N 28998219456 kW 8:=V (G (H (G c0))) Wg
lemma Wi:N 32212379520 kW 7:=V (J (H (G c0))) z8
lemma Rp:b4 ko 30070613248 2149630592 ef 32 32 8 [] Bs kV=true:=by decide +kernel
lemma Wj:N ko kV 8:=d6 (J (H n9)) (F (b3 lN Wi) a9) Rp
lemma Ey:N 108160 kV 3:=V (H (H (G c0))) v9
lemma Rs:b4 jB 4797440 2392768 el gv 0x228a2 6 [] Bv kV=true:=by decide +kernel
lemma K0:N jB kV 6:=d6 (H (H n9)) (F F5 (F Ey (F v9 a9))) Rs
lemma R7:N kQ kT 5:=V (I (H (G c0))) t9
lemma dK:N 27917395584 kW 5:=V (G (I (G c0))) R7
lemma Rq:b4 kn 30070617344 ir ds ep 0x9239218639a29a69a2 10 [] Bt kV=true:=by decide +kernel
lemma Wk:N kn kV 10:=d6 (I (H n9)) (F (b3 lN Em) (F F5 (F Ek (F Ej (F Eu (F Ev (F (b3 lN We) (F (b3 lN Wh) (F Wj (F (b3 lN Gg) (F K0 (F (b3 lN dK) a9)))))))))))) Rq
lemma Rr:b4 je jL 16469 gl 32 32 5 [] Bu kS=true:=by decide +kernel
lemma Ex:N je kS 5:=d6 (G (I n9)) (F i4 a9) Rr
lemma Rt:b4 7190235 4797440 2392795 ef 32 32 7 [] Bw kV=true:=by decide +kernel
lemma Wl:N 7190235 kV 7:=d6 (J (I n9)) (F K0 a9) Rt
lemma Wm:N 14683704 kW 5:=V (J (I (G c0))) Ex
lemma Ru:b4 15711936 4930560 10781376 0xffffffffffffff gv 0x24863 8 [] Bx kV=true:=by decide +kernel
lemma Wn:N 15711936 kV 8:=d6 (H (I n9)) (F lQ (F K0 (F v9 a9))) Ru
lemma Wo:N jr kW 5:=V (H (I (G c0))) Ex
set_option maxHeartbeats 0 in
lemma Rv:b4 15711995 4930592 10781403 ds iC 0x239219229a69a59a3 10 [] By kV=true:=by decide +kernel
lemma Wp:N 15711995 kV 10:=d6 (I (I n9)) (F R5 (F v9 (F lQ (F F5 (F Ev (F Ey (F Wl (F (b3 lN Wm) (F Wn (F (b3 lN Wo) (F K0 a9))))))))))) Rv
lemma Fc:N ku kW 5:=V (I (I (G c0))) t9
abbrev Ah:=k9 Z ee Bz lx
noncomputable abbrev Qc:=J2 Z ee eh aN ew
abbrev Uf:List h7:=[⟨0,Nat.sub 0x249e28a28e4 (e8 Ah),Ah⟩]
set_option maxHeartbeats 0 in
lemma Rw:Uf.all (Qc 13)=true:=by decide +kernel
abbrev lU:=G (J c0)
lemma Wq:a3 Z lx 13 lx:=V3 (G (G o2)) (F (b3 (G lU) B8) (F (b3 (G lU) En) (F (b3 (J lU) Wc) (F (b3 (G lU) Wk) (F (b3 (G lU) Wp) (F (b3 (H lU) Fc) (F (b3 (I lU) T5) a9))))))) Rw
lemma Ez:N fd lw 8:=V (G (J (J c0))) B8
lemma Rx:b4 em ie hZ dm 32 33 10 [] Ca lw=true:=by decide +kernel
lemma Wr:a3 em lw 10 []:=f2 (J (G o2)) (F Ez a9) Rx
lemma Fa:N fd lm 8:=V (J (J (J c0))) B8
lemma Ry:b4 em ie hZ dm 32 33 10 [dp] Cb lm=true:=by decide +kernel
lemma Ws:a3 em lm 10 [dp]:=f2 (H (G o2)) (F Fa a9) Ry
lemma Fb:N fd lv 8:=V (H (J (J c0))) B8
lemma Rz:b4 em ie hZ dm 32 33 10 [gq,dp] Cc lv=true:=by decide +kernel
lemma Wt:a3 em lv 10 [gq,dp]:=f2 (I (G o2)) (F Fb a9) Rz
lemma Wu:N 61083746304 kW 5:=V (I (J (J c0))) t9
lemma Wv:N 54539059200 kW 5:=V (G (H (J c0))) t9
lemma Ww:N 28998217728 kW 7:=V (J (H (J c0))) z8
lemma Wx:N 62159818752 kW 7:=V (H (H (J c0))) z8
lemma Wy:N 62292467712 kW 7:=V (I (H (J c0))) z8
lemma Sa:b4 jm 17184795648 36515610752 it 0 0 5 [] Cd kT=true:=by decide +kernel
lemma Fd:N jm kT 5:=d6 (G (J o2)) a9 Sa
lemma Wz:N 869216256 kW 5:=V (G (I (J c0))) Fd
lemma Sb:b4 jU 17184799744 37589614784 dt 2080 2145 7 [] Ce kT=true:=by decide +kernel
lemma Xa:N jU kT 7:=d6 (J (J o2)) (F Fd (F R7 a9)) Sb
lemma Xb:N 55630049280 kW 7:=V (J (I (J c0))) Xa
lemma Xc:N 47256177408 kZ 5:=V (H (I (J c0))) t9
lemma Xd:N 40812153216 kZ 5:=V (I (I (J c0))) t9
lemma Xe:N 15036056448 kZ 5:=V (G (G (H c0))) t9
lemma Sc:b4 ek iS ia el gv 0x21861 7 [] Cf kZ=true:=by decide +kernel
lemma Fe:N ek kZ 7:=d6 (H (J o2)) (F Xc (F Xd (F Xe a9))) Sc
lemma Sd:b4 jX iS 37591712448 gb 32 32 8 [] Cg kZ=true:=by decide +kernel
lemma Xf:N jX kZ 8:=d6 (I (J o2)) (F Fe a9) Sd
lemma Xg:N 64356089856 kW 8:=V (J (G (H c0))) Xf
lemma dJ:N fd kW 7:=V (H (G (H c0))) Fe
set_option maxHeartbeats 0 in
lemma Se:b4 em ie hZ dm eg 0x8a18a48a28a4924 10 [dw,gq,dp] Ch kW=true:=by decide +kernel
lemma Xh:a3 em kW 10 [dw,gq,dp]:=f2 (G (H o2)) (F Wu (F Fc (F Wv (F Ww (F Wx (F Wy (F Wz (F Xb (F Xg (F dJ a9)))))))))) Se
lemma Xi:a3 em kW 10 [gq,dp]:=g4 dw (I (G (H c0))) Wt (g3 (G (J (H c0))) Xh)
lemma Xj:a3 em kW 10 [dp]:=g4 gq (J (J (H c0))) Ws (g3 (H (J (H c0))) Xi)
abbrev mf:=H (H c0)
lemma Xk:a3 em kW 10 []:=g4 dp (I (J (H c0))) Wr (g3 (G mf) Xj)
lemma R8:N em kW 10:=r0 Xk
lemma Sf:b4 gw kq kg ft 32 32 11 [] Ci kW=true:=by decide +kernel
lemma Xl:a3 gw kW 11 []:=f2 (J (H o2)) (F R8 a9) Sf
lemma Xm:N jj kX 4:=V (J mf) m2
lemma Xn:N 9663713289 kX 4:=V (H mf) m2
lemma Xo:N iz kX 6:=V (I mf) q8
lemma Xp:N ix kX 6:=V (G (I (H c0))) q8
lemma Sg:b4 gX kF 37591711755 kP 32 32 6 [] Cj kU=true:=by decide +kernel
lemma R9:N gX kU 6:=d6 (H (H o2)) (F U7 a9) Sg
lemma Xq:N gX kX 6:=V (J (I (H c0))) R9
lemma Sh:b4 jo 8590602272 37591744523 ef fs 0x8a28a4920 9 [] Ck kX=true:=by decide +kernel
lemma Ff:N jo kX 9:=d6 (I (H o2)) (F z7 (F Xm (F Xn (F Xo (F Xp (F Xq a9)))))) Sh
lemma Xr:N 46182349504 kX 9:=V (H (I (H c0))) Ff
lemma Xs:N gY kX 4:=V (I (I (H c0))) i4
lemma Xt:N ey kX 4:=V (G (G (I c0))) i4
lemma Xu:N iK kX 6:=V (J (G (I c0))) q9
lemma Xv:N fz kX 6:=V (H (G (I c0))) q9
lemma Fg:N fw kX 8:=V (I (G (I c0))) z7
lemma Si:b4 dh dz dx dq hE 0x208a2924 9 [] Cl kX=true:=by decide +kernel
lemma Fh:N dh kX 9:=d6 (G (I o2)) (F Xs (F Xt (F Xu (F Xv (F Fg a9))))) Si
lemma Sj:b4 dy fm fl ds 2080 2080 10 [] Cm kX=true:=by decide +kernel
lemma Xw:a3 dy kX 10 []:=f2 (J (I o2)) (F Xr (F Fh a9)) Sj
lemma Xx:N jD lk 4:=V (G (J (I c0))) i4
lemma Xy:N iw lk 6:=V (J (J (I c0))) R9
lemma S0:c5 hX 8:=e3 (V (H (J (I c0))) (b8 C7))
lemma K1:N dh lk 9:=V (I (J (I c0))) G2
set_option maxHeartbeats 0 in
lemma Sk:b4 dy fm fl ds ew 0x20863962924 10 [dp] Cn lk=true:=by decide +kernel
lemma Xz:a3 dy lk 10 [dp]:=f2 (H (I o2)) (F (b5 4087 U2) (F (b5 4087 Hg) (F (b5 4087 u6) (F Xx (F Xy (F (b5 4087 S0) (F K1 a9))))))) Sk
lemma Fi:N iw kS 6:=V (G (H (I c0))) R9
lemma To:b4 dy fm fl ds fb 0x863961822924 10 lJ Dq kY=true:=by decide +kernel
lemma dP:a3 dy kY 10 lJ:=f2 (I (I o2)) (F (b5 4029 m1) (F ml (F (b5 4029 F4) (F (b3 (J lK) G2) (F (b5 4029 C7) (F (b3 (J lK) R6) (F (b3 (J lK) Fi) (F F3 a9)))))))) To
lemma Tp:b4 dy fm fl ds ew 0x23961822924 10 [dw,dp,eb] Dr kS=true:=by decide +kernel
lemma dQ:a3 dy kS 10 [dw,dp,eb]:=f2 (G (G o4)) (F (b5 4093 m1) (F (b5 4093 u7) (F (b5 4093 F4) (F G2 (F (b5 4093 C7) (F R6 (F Fi a9))))))) Tp
lemma Ya:a3 dy kS 10 lJ:=g4 eb (I lR) dP (g3 (J (H (I c0))) dQ)
lemma Yb:N 10737459840 kT 4:=V (H (H (I c0))) m2
lemma Yc:N jj kT 4:=V (I (H (I c0))) m2
lemma Fj:N eu kT 6:=V (G (I (I c0))) q8
lemma Yd:N ev kT 6:=V (J (I (I c0))) q8
lemma Ye:N ip kT 6:=V (H (I (I c0))) q9
lemma Sl:b4 eo iR ir dt ew 0x228a2924862 9 [] Co kT=true:=by decide +kernel
lemma Fk:N eo kT 9:=d6 (J (G o4)) (F q9 (F (b5 4091 u6) (F Yb (F Yc (F Fj (F Yd (F Ye a9))))))) Sl
lemma Yf:N hX kT 9:=V (I (I (I c0))) Fk
lemma Sm:b4 dy fm fl ds 2080 2080 10 lH Cp kT=true:=by decide +kernel
lemma Yg:a3 dy kT 10 lH:=f2 (H (G o4)) (F Fk (F Yf a9)) Sm
lemma Fl:c5 kf 5:=e3 (V (G (G (G b9))) (b8 m1))
lemma S1:N il la 4:=V (J (G (G b9))) s0
lemma K2:N hJ la 4:=V (H (G (G b9))) i4
lemma S2:N ij la 4:=V (I (G (G b9))) s0
lemma S3:N jg la 4:=V (G (J (G b9))) m2
lemma S4:N iq la 4:=V (J (J (G b9))) i4
lemma K3:N gY la 4:=V (H (J (G b9))) s0
lemma S5:N jp la 4:=V (I (J (G b9))) m2
abbrev lL:=H (G b9)
lemma S6:N eu la 6:=V (G lL) q8
lemma K4:N fz la 6:=V (J lL) q9
lemma Tt:b4 dh dz dx dq ep iB 9 [] Dv lh=true:=by decide +kernel
lemma dW:a3 dh lh 9 []:=f2 (I (G o4)) (F (b3 (H lL) S1) (F (b3 (H lL) K2) (F (b3 (H lL) F6) (F (b3 (H lL) S2) (F (b3 (H lL) S3) (F (b3 (H lL) S4) (F (b3 (H lL) K3) (F (b3 (H lL) S5) (F (b3 (H lL) S6) (F (b3 (H lL) K4) (F (b5 3965 C1) (F L6 a9)))))))))))) Tt
lemma Ub:b4 dh dz dx dq ep iB 9 [4032] Ed lq=true:=by decide +kernel
abbrev mg:=I (G b9)
lemma eK:a3 dh lq 9 [4032]:=f2 (G (J o4)) (F (b3 (I lL) S1) (F (b3 (I lL) K2) (F (b3 (I lL) F6) (F (b3 (I lL) S2) (F (b3 (I lL) S3) (F (b3 (I lL) S4) (F (b3 (I lL) K3) (F (b3 (I lL) S5) (F (b3 (I lL) S6) (F (b3 (I lL) K4) (F (b5 3935 C1) (F (b3 (G mg) Fg) a9)))))))))))) Ub
set_option maxHeartbeats 0 in
lemma Uc:b4 dh dz dx dq iC 0x238a2924924924924 9 [4032,dp] Ee la=true:=by decide +kernel
lemma eL:a3 dh la 9 [4032,dp]:=f2 (J (J o4)) (F S1 (F K2 (F F6 (F S2 (F S3 (F S4 (F K3 (F S5 (F S6 (F K4 (F (b5 3967 C1) a9))))))))))) Uc
lemma dX:a3 dh la 9 [4032]:=g4 dp (J mg) eK (g3 (H mg) eL)
lemma dY:a3 dh la 9 []:=g4 4032 (I mg) dW (g3 (G md) dX)
lemma Fm:N dh la 9:=r0 dY
lemma Yh:N dh lc 9:=V (G (G (J b9))) Fm
lemma Yi:a3 dh lc 9 []:=y3 [] Yh
lemma Fn:N fk lu 7:=V (J (G (J b9))) L5
lemma Sn:b4 ec ii ib ed 32 32 8 [] Cq lu=true:=by decide +kernel
lemma Yj:a3 ec lu 8 []:=f2 (H (J o4)) (F Fn a9) Sn
lemma Yk:N 40802189350 kZ 4:=V (H (G (J b9))) m2
lemma S7:N jn kU 6:=V (I (G (J b9))) q8
abbrev lV:=J (J b9)
lemma dL:N 218157056 kZ 4:=V (G lV) m2
lemma dM:N 11534380 kZ 4:=V (J lV) dL
lemma So:b4 ec ii ib ed gu 0x8e18e1 8 [dn] Cr lr=true:=by decide +kernel
lemma Yl:a3 ec lr 8 [dn]:=f2 (I (J o4)) (F (b3 (H lV) q8) (F (b3 (I lV) Yk) (F (b3 (H lV) S7) (F (b3 (I lV) dM) a9)))) So
lemma Fo:N fk lp 7:=V (G (H (J b9))) L5
lemma Sp:b4 ec ii ib ed 32 32 8 [dr,dn] Cs lp=true:=by decide +kernel
lemma Ym:a3 ec lp 8 [dr,dn]:=f2 (G (H o4)) (F Fo a9) Sp
lemma Yn:N iM kU 4:=V (J (H (J b9))) m2
lemma Sq:b4 ec ii ib ed gu 0x8e18e1 8 [er,dr,dn] Ct kU=true:=by decide +kernel
lemma Yo:a3 ec kU 8 [er,dr,dn]:=f2 (J (H o4)) (F q8 (F m2 (F S7 (F Yn a9)))) Sq
lemma Yp:a3 ec kU 8 [dr,dn]:=g4 er (H (H (J b9))) Ym (g3 (I (H (J b9))) Yo)
lemma Yq:a3 ec kU 8 [dn]:=g4 dr (G (I (J b9))) Yl (g3 (J (I (J b9))) Yp)
lemma Yr:a3 ec kU 8 []:=g4 dn (H (I (J b9))) Yj (g3 (I (I (J b9))) Yq)
lemma K5:N ec kU 8:=r0 Yr
lemma B9:N fw ll 8:=V (G (G (H b9))) K5
lemma Sr:b4 dh dz dx dq 32 32 9 [] Cu ll=true:=by decide +kernel
lemma Ys:N dh ll 9:=d6 (H (H o4)) (F B9 a9) Sr
lemma Yt:a3 dh ll 9 [bR]:=y3 [bR] Ys
lemma Yu:N iV kT 4:=V (J (G (H b9))) i4
lemma Fp:N jA kT 4:=V (H (G (H b9))) s0
lemma Fq:N 10117120 kT 4:=V (I (G (H b9))) i4
lemma Yv:N jw kT 6:=V (G (J (H b9))) q9
lemma Ss:b4 iE 1718528 8667328 ed jh 0x218e38e38e38a1 8 [] Cv kT=true:=by decide +kernel
lemma C0:N iE kT 8:=d6 (I (H o4)) (F q9 (F R7 (F L8 (F Hn (F S8 (F Yu (F Fp (F Fq (F Yv a9))))))))) Ss
lemma K6:N fe kZ 8:=V (J (J (H b9))) C0
lemma Su:b4 dh dz dx dq 32 32 9 [] Cw kZ=true:=by decide +kernel
lemma Yw:N dh kZ 9:=d6 (G (I o4)) (F K6 a9) Su
lemma Yx:a3 dh kZ 9 lD:=y3 lD Yw
lemma Yy:a3 dh kX 9 ly:=y3 ly Fh
lemma Yz:a3 dh lk 9 lG:=y3 lG K1
lemma Za:N iv kT 6:=V (H (J (H b9))) q8
lemma Zb:N iN kT 4:=V (I (J (H b9))) s0
lemma Zc:N iq kT 4:=V (G (H (H b9))) s0
lemma Zd:N fq kT 6:=V (J (H (H b9))) q9
lemma Ze:N iy kT 6:=V (H (H (H b9))) q9
lemma Sv:b4 fe kG iO ed fb 0x8618e38e38e3 8 [] Cx kT=true:=by decide +kernel
lemma Zf:N fe kT 8:=d6 (J (I o4)) (F S8 (F Fq (F Fp (F L8 (F Zb (F Zc (F Zd (F Ze a9)))))))) Sv
lemma Sw:b4 dh dz dx dq gu 0x8228a2 9 [] Cy kT=true:=by decide +kernel
lemma Zg:N dh kT 9:=d6 (H (I o4)) (F Fj (F (b5 4091 G1) (F Za (F Zf a9)))) Sw
lemma Zh:a3 dh kT 9 lB:=y3 lB Zg
lemma Zi:a3 dh kS 9 lA:=y3 lA G2
lemma Fr:c5 iv 5:=e3 (V (I (H (H b9))) (b8 u5))
lemma Fs:c5 iy 5:=e3 (V (G (I (H b9))) (b8 m1))
lemma Ft:c5 fq 5:=e3 (V (J (I (H b9))) (b8 m1))
lemma Fu:c5 jY 7:=e3 (V (H (I (H b9))) (b8 u6))
lemma Tm:b4 dh dz dx dq kM kL 9 lz Do la=true:=by decide +kernel
lemma dN:a3 dh la 9 lz:=f2 (I (I o4)) (F (b5 3967 U6) (F (b5 3967 G1) (F (b5 3967 C8) (F (b5 3967 C6) (F (b5 3967 L1) (F (b5 3967 L2) (F (b5 3967 L4) (F (b5 3967 C1) (F (b5 3967 Fr) (F (b5 3967 Fs) (F (b5 3967 Ft) (F (b5 3967 Fu) (F K4 (F K2 (F K3 a9))))))))))))))) Tm
set_option maxHeartbeats 0 in
lemma Tn:b4 dh dz dx dq ep 0x8638e38e49248e38a1 9 [4032,ff,dw,dp,er,dr,dn,bR] Dp a4=true:=by decide +kernel
lemma dO:a3 dh a4 9 [4032,ff,dw,dp,er,dr,dn,bR]:=f2 (G (G o5)) (F (b8 U6) (F (b8 G1) (F (b8 C8) (F (b8 C6) (F (b8 L1) (F (b8 L2) (F (b8 L4) (F (b8 C1) (F (b8 Fr) (F (b8 Fs) (F (b8 Ft) (F (b8 Fu) a9)))))))))))) Tn
abbrev mh:=G (I b9)
lemma Zj:a3 dh a4 9 lz:=g4 er (I (I (H b9))) dN (g3 (G mh) dO)
lemma Zk:a3 dh a4 9 lA:=g4 4032 (I lS) Zi (g3 (J mh) Zj)
lemma Zl:a3 dh a4 9 lB:=g4 ff (J lS) Zh (g3 (H mh) Zk)
abbrev mi:=J (I b9)
lemma Zm:a3 dh a4 9 lG:=g4 dw (I mh) Yz (g3 (G mi) Zl)
lemma Zn:a3 dh a4 9 ly:=g4 dp (J mi) Yy (g3 (H mi) Zm)
lemma Zo:a3 dh a4 9 lD:=g4 dr (I mi) Yx (g3 (I lP) Zn)
lemma Zp:a3 dh a4 9 [bR]:=g4 dn (G (H (I b9))) Yt (g3 (J lO) Zo)
lemma Zq:a3 dh a4 9 []:=g4 bR (J (H (I b9))) Yi (g3 (I lO) Zp)
lemma Fv:c5 dh 9:=e3 (r0 Zq)
lemma Fw:N gZ lj 6:=V (H (H (I b9))) q8
set_option maxHeartbeats 0 in
lemma Tq:b4 dy fm fl ds kO kN 10 lC Ds lj=true:=by decide +kernel
lemma dR:a3 dy lj 10 lC:=f2 (J (G o5)) (F (b5 4031 m1) (F (b5 4031 U2) (F (b5 4031 T2) (F (b5 4031 C5) (F (b5 4031 T1) (F (b5 4031 u7) (F (b5 4031 F4) (F (b5 4031 u6) (F (b5 4031 S0) (F (b5 4031 C7) (F (b5 4031 Fl) (F (b5 4031 Fv) (F J9 (F Fw a9)))))))))))))) Tq
lemma Tr:b4 dy fm fl ds ep 0x8248618a2924924924 10 [4032,ff,dw,dp,eb] Dt a4=true:=by decide +kernel
lemma dS:a3 dy a4 10 [4032,ff,dw,dp,eb]:=f2 (H (G o5)) (F (b8 m1) (F (b8 U2) (F (b8 T2) (F (b8 C5) (F (b8 T1) (F (b8 u7) (F (b8 F4) (F (b8 u6) (F (b8 S0) (F (b8 C7) (F (b8 Fl) (F (b8 Fv) a9)))))))))))) Tr
lemma Zr:a3 dy a4 10 lC:=g4 eb (I ma) dR (g3 (I (H (I b9))) dS)
lemma Zs:a3 dy a4 10 lH:=g4 ff (J lS) Yg (g3 (G (I (I b9))) Zr)
lemma Zt:a3 dy a4 10 lJ:=g4 4032 (I lS) Ya (g3 (J (I (I b9))) Zs)
lemma Zu:a3 dy a4 10 [dp]:=g4 dw (I mh) Xz (g3 (H (I (I b9))) Zt)
lemma Zv:a3 dy a4 10 []:=g4 dp (J mi) Xw (g3 (G mf) Zu)
lemma S9:c5 dy 10:=e3 (r0 Zv)
lemma z9:c5 gW 10:=e3 (V (I (I (I b9))) (b8 S9))
lemma Sx:b4 gw kq kg ft 32 32 11 [du] Cz a4=true:=by decide +kernel
lemma Zw:a3 gw a4 11 [du]:=f2 (I (G o5)) (F (b8 z9) a9) Sx
lemma Zx:a3 gw a4 11 []:=g4 du (G (G (G d7))) Xl (g3 (G lX) Zw)
lemma Zy:c5 gw 11:=e3 (r0 Zx)
lemma Zz:a3 Z (B 4095) 13 (B 4095):=e5 e0 e6 (J (G (G d7))) (b5 4095 Zy)
lemma aA:a3 Z kU 13 kU:=e5 e0 e6 (H (G (G d7))) K5
lemma aB:a3 Z kS 13 kS:=e5 e0 e6 (I (G (G d7))) R4
lemma aC:a3 Z kT 13 kT:=e5 e0 e6 (G (J (G d7))) C0
lemma aD:a3 Z lk 13 lk:=e5 e0 e6 (J (J (G d7))) K1
lemma aE:a3 Z li 13 li:=e5 e0 e6 (H (J (G d7))) (b5 4079 z9)
lemma aG:a3 Z kX 13 kX:=e5 e0 e6 (I (J (G d7))) z7
lemma aH:a3 Z lj 13 lj:=e5 e0 e6 (G (H (G d7))) (b5 4031 S9)
lemma aI:a3 Z la 13 la:=e5 e0 e6 (J (H (G d7))) Fm
lemma aJ:a3 Z kZ 13 kZ:=e5 e0 e6 (H (H (G d7))) K6
lemma aK:a3 Z ll 13 ll:=e5 e0 e6 (I (H (G d7))) B9
lemma aL:a3 Z kW 13 kW:=e5 e0 e6 (G (I (G d7))) R8
lemma aM:a3 Z lc 13 lc:=e5 e0 e6 (J (I (G d7))) J7
lemma aO:c5 39728599077 5:=e3 (V (H (I (G d7))) (b8 u5))
set_option maxHeartbeats 0 in
lemma Sy:b4 kc 12886085664 35444277261 ef hE 0x238e28e2 9 [] Da ln=true:=by decide +kernel
lemma aP:N kc ln 9:=d6 (G (J o5)) (F (b3 (I (I (G d7))) S7) (F (b5 4030 u5) (F (b3 (G (G (J d7))) Fw) (F (b5 4030 aO) (F (b5 4030 Fx) a9))))) Sy
lemma Sz:b4 jZ 12886087968 35444277837 fh 32 32 10 [] Db ln=true:=by decide +kernel
lemma aQ:N jZ ln 10:=d6 (J (J o5)) (F aP a9) Sz
lemma aR:a3 Z ln 13 ln:=e5 e0 e6 (J (G (J d7))) aQ
lemma aS:a3 Z kY 13 kY:=e5 e0 e6 (H (G (J d7))) F3
lemma aT:a3 Z (B 4027) 13 (B 4027):=e5 e0 e6 (I (G (J d7))) (b3 (G (J (J d7))) C0)
lemma aU:a3 Z (B 4023) 13 (B 4023):=e5 e0 e6 (J (J (J d7))) (b5 4023 S9)
lemma aV:a3 Z (B 4015) 13 (B 4015):=e5 e0 e6 (H (J (J d7))) (b5 4015 z9)
lemma aW:a3 Z (B 3999) 13 (B 3999):=e5 e0 e6 (I (J (J d7))) (b3 (G (H (J d7))) Ff)
lemma aX:a3 Z lp 13 lp:=e5 e0 e6 (J (H (J d7))) Fo
lemma aY:a3 Z lh 13 lh:=e5 e0 e6 (H (H (J d7))) L5
lemma aZ:a3 Z (B 3963) 13 (B 3963):=e5 e0 e6 (I (H (J d7))) (b3 (G (I (J d7))) C0)
lemma bA:a3 Z (B 3959) 13 (B 3959):=e5 e0 e6 (J (I (J d7))) (b3 (H (I (J d7))) K1)
lemma bB:a3 Z (B 3951) 13 (B 3951):=e5 e0 e6 (I (I (J d7))) (b5 3951 z9)
lemma bC:a3 Z lq 13 lq:=e5 e0 e6 (G (G (H d7))) (b3 (G mg) z7)
lemma bD:a3 Z lr 13 lr:=e5 e0 e6 (J (G (H d7))) (b3 (H lV) K5)
lemma bE:a3 Z lg 13 lg:=e5 e0 e6 (H (G (H d7))) Hl
lemma bF:a3 Z (B 3835) 13 (B 3835):=e5 e0 e6 (I (G (H d7))) (b3 (G (J (H d7))) C0)
lemma bG:a3 Z (B 3831) 13 (B 3831):=e5 e0 e6 (J (J (H d7))) (b3 (H (J (H d7))) K6)
lemma bH:a3 Z (B 3823) 13 (B 3823):=e5 e0 e6 (I (J (H d7))) (b5 3823 z9)
lemma bI:a3 Z (B 3807) 13 (B 3807):=e5 e0 e6 (G (H (H d7))) (b3 (J (H (H d7))) K6)
lemma bJ:a3 Z lu 13 lu:=e5 e0 e6 (H (H (H d7))) Fn
abbrev mj:=I (H d7)
lemma bK:a3 Z lf 13 lf:=e5 e0 e6 (I (H (H d7))) (b3 (G mj) B9)
lemma bM:a3 Z (B 3579) 13 (B 3579):=e5 e0 e6 (J mj) (b3 (H mj) B9)
lemma bN:a3 Z (B 3575) 13 (B 3575):=e5 e0 e6 (I mj) (b3 (G (G (I d7))) B9)
lemma bO:a3 Z (B 3567) 13 (B 3567):=e5 e0 e6 (J (G (I d7))) (b5 3567 z9)
lemma bP:a3 Z (B 3551) 13 (B 3551):=e5 e0 e6 (H (G (I d7))) (b3 (I (G (I d7))) z7)
lemma Ta:b4 ea ga fy dt 32 32 9 [] Dc kU=true:=by decide +kernel
lemma bQ:N ea kU 9:=d6 (H (J o5)) (F K5 a9) Ta
lemma bS:N iJ kU 9:=V (G (J (I d7))) bQ
lemma bT:a3 Z (B 3070) 13 (B 3070):=e5 e0 e6 (J (J (I d7))) (b3 (H (J (I d7))) bS)
lemma bU:a3 Z kV 13 kV:=e5 e0 e6 (I (J (I d7))) B8
lemma bV:a3 Z (B 3067) 13 (B 3067):=e5 e0 e6 (G (H (I d7))) (b3 (J (H (I d7))) R8)
lemma bW:a3 Z lv 13 lv:=e5 e0 e6 (H (H (I d7))) Fb
lemma bX:a3 Z lm 13 lm:=e5 e0 e6 (I (H (I d7))) Fa
lemma bY:a3 Z lw 13 lw:=e5 e0 e6 (G (I (I d7))) Ez
lemma bZ:a3 Z (B 2046) 13 (B 2046):=e5 e0 e6 (J (I (I d7))) (b3 (H (I (I d7))) J7)
lemma cA:a3 Z ld 13 ld:=e5 e0 e6 (I (I (I d7))) U3
lemma cB:a3 Z (B 2043) 13 (B 2043):=e5 e0 e6 (j1 (G (G g5))) (b3 (j2 (G (G g5))) C0)
lemma cC:a3 Z (B 2039) 13 (B 2039):=e5 e0 e6 (j1 (J (G g5))) (b3 (j2 (J (G g5))) J7)
lemma cD:a3 Z (B 2031) 13 (B 2031):=e5 e0 e6 (j1 (H (G g5))) (b5 2031 z9)
lemma cE:a3 Z (B 2015) 13 (B 2015):=e5 e0 e6 (j2 (H (G g5))) (b3 (j1 (I (G g5))) z7)
lemma cF:N 20805 kS 4:=V (j1 (j2 (I (G g5)))) m2
lemma Fy:N jr kY 5:=V (j2 (j2 (I (G g5)))) F7
lemma Tc:b4 14114165 5446944 8667221 dt gv 0x228a3 8 [] De kY=true:=by decide +kernel
lemma cH:N 14114165 kY 8:=d6 (I (J o5)) (F (b3 (J lK) i4) (F F7 (F Fy a9))) Tc
lemma cI:N 56908537205 kY 8:=V (j1 (G (J g5))) cH
lemma cJ:N 48318385005 kY 7:=V (j2 (G (J g5))) Fz
set_option maxHeartbeats 0 in
lemma Te:b4 en ig ic dq gv 0x218e3 9 [] Dg kY=true:=by decide +kernel
lemma cK:N en kY 9:=d6 (G (H o5)) (F T0 (F ml (F Ga a9))) Te
lemma dH:N 39728449893 kY 5:=V (j1 (J (J g5))) Fy
def Ai:List E:=[⟨61,0x7c00000001f,0xe71c78738f0e38084410822f,0x7c000000010,0xe71c78738f0e3fc844108230,0xe71c78738f0e380844108220,0x41041,0,0x41041,0x41041041000000⟩,⟨0x3d000,0x3ffff8000000003ff8000,0xc108000003030430109e60100,0x3ffff8000000002198000,0xc1083ffffb03043010a198100,0xc108000003030430108000100,0x40040040000000,0,0x40040040000000,0x1001001041041⟩,⟨0xf40000000,0xffffc00000000003ffc000000,0x2060840c1843632084010,0xffffc000000000009cc000000,0xffffe060840c18409ce084010,0x2060840c1840002084010,0x1040040,0,0x1040040,0x41041040001001⟩,⟨0x100004104,0xfc00000001f8003c0001e0,0x452001020921401000ca20122,0xfc00000001f800300000c0,0x452fc10209215f90030a200c2,0x4520010209214010000a20002,0x1000040000000,0,0x1000040000000,0x40041001041041⟩,⟨0x200008208,0x1f00000000000007c0000000,0xa80c9214524285281c1442884,0x1f0000000000000600000000,0xa9fc921452428528601442884,0xa80c921452428528001442884,0x40001041040040,0,0x40001041040040,0x1040000001001⟩,⟨0x400010410,0xfe00007f000fe003800700e00,0x41040020800200800100208,0xfe00007f000fe003000600c00,0xfe41047f208fe203000600c08,0x41040020800200000000008,0x40040001041001,0,0x40040001041001,0x1001040000040⟩,⟨0x800020820,0x3f8007f0007c00380701f,0x4080081002422004010,0x3f8007f0007c00180300f,0x3fc087f8107e42180300f,0x4080081002420000000,0x1000041,0,0x1000041,0x41041040041000⟩]
set_option maxHeartbeats 0 in
lemma Px:Ai=k9 dv et Dh kY:=by rfl
noncomputable abbrev Qd:=J2 dv et fa dm eg
abbrev R3:=q6 dm eg 0x9618e29669a29a4 11 [] dv Ai
abbrev R1:=R3.flatMap (fun s=>k3 dv dm eg 10 (true,s))
noncomputable abbrev Q9:=Q5 dv et fa dm eg 10
set_option maxHeartbeats 0 in
lemma Pr:(R1.take 24).all (Q9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ps:(R1.drop 24).all (Q9)=true:=by decide +kernel
lemma Qa:R1.all (Q9)=true:=o6 Pr Ps
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tf:R3.all (Qd 11)=true:=W0 dv et fa dm eg 8 R3 (by decide +kernel) Qa
lemma Gb:N dv kY 11:=Jd Px (J (H o5)) (F (b3 (J lT) J9) (F (b3 (J lK) i4) (F F3 (F (b3 (J lT) Ep) (F (b3 (J lK) cF) (F T0 (F cI (F cJ (F cK (F dH a9)))))))))) Tf
lemma Tg:b4 hW kr kl fo 32 32 12 [] Di kY=true:=by decide +kernel
lemma cL:N hW kY 12:=d6 (H (H o5)) (F Gb a9) Tg
lemma cM:a3 Z (B 4013) 13 (B 4013):=e5 e0 e6 (j2 (J (J g5))) (b3 (j1 (H (J g5))) cL)
lemma cN:N iI lh 11:=V (j2 (H (J g5))) Gb
lemma cO:a3 Z (B 3949) 13 (B 3949):=e5 e0 e6 (j1 (I (J g5))) (b3 (j1 (j2 (I (J g5)))) cN)
lemma cP:c5 6442475904 3:=e3 (V (j2 (j2 (I (J g5)))) (b8 J8))
lemma cQ:N hJ kZ 4:=V (j1 (G (H g5))) i4
lemma cR:N iN kZ 4:=V (j2 (G (H g5))) i4
lemma cS:N fq kZ 6:=V (j1 (J (H g5))) q9
lemma cT:N fv lg 7:=V (j2 (J (H g5))) U3
lemma cU:N jA kZ 4:=V (j1 (H (H g5))) i4
set_option maxHeartbeats 0 in
lemma Th:b4 fe kG iO ed fb 0x9218a4925924 9 [] Dj lg=true:=by decide +kernel
abbrev lY:=I (H g5)
lemma Gc:N fe lg 9:=d6 (I (H o5)) (F (b3 (j2 (H (H g5))) U5) (F (b3 (j2 (H (H g5))) L7) (F (b5 3837 cP) (F (b3 (j1 lY) cQ) (F (b3 (j1 lY) cR) (F (b3 (j1 lY) cS) (F cT (F (b3 (j1 lY) cU) a9)))))))) Th
lemma Ti:b4 jS 21480811776 iO 0x7fffffffffffff 32 32 10 [] Dk lg=true:=by decide +kernel
lemma cV:N jS lg 10:=d6 (G (I o5)) (F Gc a9) Ti
lemma cW:a3 Z (B 3821) 13 (B 3821):=e5 e0 e6 (j1 (j2 lY)) (b3 (j2 (j2 lY)) cV)
lemma Gd:N iA lf 5:=V (j1 (G (I g5))) F7
lemma cX:N fp lf 8:=V (j2 (G (I g5))) F3
set_option maxHeartbeats 0 in
lemma Tj:b4 fg iQ jG el 32 34 8 [] Dl lf=true:=by decide +kernel
lemma cY:N fg lf 8:=d6 (J (I o5)) (F Gd a9) Tj
lemma cZ:N 42960161280 kS 4:=V (j1 (J (I g5))) m2
set_option maxHeartbeats 0 in
lemma Tk:b4 dh dz dx dq fb 0x961864961864 10 [] Dm lf=true:=by decide +kernel
lemma dA:N dh lf 10:=d6 (H (I o5)) (F (b5 3581 C6) (F U4 (F (b3 (G mj) B9) (F (b3 (j2 (J (I g5))) y4) (F Gd (F cX (F cY (F (b3 (j2 (J (I g5))) cZ) a9)))))))) Tk
lemma Tl:b4 jM 30070746368 dx fh 32 32 11 [] Dn lf=true:=by decide +kernel
lemma dB:N jM lf 11:=d6 (I (I o5)) (F dA a9) Tl
lemma dC:a3 Z (B 3565) 13 (B 3565):=e5 e0 e6 (j1 (H (I g5))) (b3 (j2 (H (I g5))) dB)
lemma dD:N 10119590 ld 9:=V (j1 (I (I g5))) Gc
lemma dE:a3 Z (B 2029) 13 (B 2029):=e5 e0 e6 (j1 (j2 (I (I g5)))) (b3 (j2 (j2 (I (I g5)))) dD)
abbrev Nx:List ℕ:=[2015,2029,2031,2039,2043,2045,2046,2047,3039,3053,3055,3063,3067,3069,3070,3071,3551,3565,3567,3575,3579,3581,3582,3583,3807,3821,3823,3831,3835,3837,3838,3839,3935,3949,3951,3959,3963,3965,3966,3967,3999,4013,4015,4023,4027,4029,4030,4031,4063,4077,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ob:a6 Z g9 eh aN 0 0 13 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kn:(q6 aN 0 0 13 [] Z (k9 Z g9 [] a4)).all (fun s=>Nx.any (fun m=>s.ws.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lo:c5 Z 13:=Kp Ob e0 Kn (F cE (F dE (F cD (F cC (F cB (F cA (F bZ (F aM (F bY (F Wq (F bX (F bW (F bV (F bU (F bT (F aL (F bP (F dC (F bO (F bN (F bM (F bK (F bJ (F aK (F bI (F cW (F bH (F bG (F bF (F bE (F bD (F aJ (F bC (F cO (F bB (F bA (F aZ (F aY (F aX (F aI (F aW (F cM (F aV (F aU (F aT (F aS (F aR (F aH (F aG (F Vy (F aE (F aD (F aC (F aB (F aA (F Zz a9))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev I9:List (Nat×Nat):=[(2,3),(2,1),(3,4),(2,5),(3,32),(5,33),(2,31),(1,34),(4,35),(0,30),(20,21),(21,19),(20,22),(19,23),(14,15),(15,13),(14,16),(13,17),(1,26),(2,27),(4,25),(5,28),(3,29),(0,24),(5,8),(4,9),(3,7),(2,10),(1,11),(0,6)]
abbrev w5:Nat:=3031497126
lemma Y0:w5≠0/\w5≠Z:=by decide +kernel
lemma Jt:u0 (Ab.map (fun p=>(w5:ℕ).testBit (6*p.1.val+p.2.val)))=w5:=by decide +kernel
lemma Nc:k5 I9 Z=Z:=by decide +kernel
lemma Km:k5 I9 w5=g9&&&Z:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kl:(C2 Z).image (k5 I9)=C2 Z:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Q6 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(3031497126:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,i7 Z (C2 Z) (f6 v8 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Oc i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f6 v8 i=0
      . exact Or.inl hx0
      . by_cases hx1:f6 v8 i=Z
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Ls Ad (Nat.le_of_not_lt h))
 have hfin:f6 (E7 C.gates v8) C.output=w5:=by
  rw [← Jt,f6,Nf,List.map_map]
  congr 1;unfold v8;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=H6 (nu2:=1) (Ng w5 C.gates hF Y0.1 Y0.2 12 v8 (C2 Z) Ad Pg hinv C.output hfin) hs (by rw [Hu];exact hN)
 have moved:=V5 I9 Z w5 13 1 (C2 Z) hb
 rw [Nc,Km,Kl] at moved
 exact Lo moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Py (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (3031497126:ℕ).testBit (6*u.val+v.val)) C):14 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124715__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Q7:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.and,[2,11]⟩,⟨.and,[3,9]⟩,⟨.or,[4,7]⟩,⟨.or,[10,12]⟩,⟨.or,[5,15]⟩,⟨.or,[2,11]⟩,⟨.or,[8,13]⟩,⟨.or,[0,16]⟩,⟨.not,[16]⟩,⟨.or,[1,19]⟩,⟨.or,[17,18]⟩,⟨.and,[14,21]⟩,⟨.and,[20,22]⟩,⟨.or,[23,24]⟩],25⟩
theorem Pv:PEqualNP.MetaComplexity.FanInTwo Q7:=by
 intro g hg
 simp only [Q7,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124715__k14_aux
open PEqualNP.Outside.V_meta_124715__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124715__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3031497126 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3031497126 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨Q7, Pv, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Py C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
