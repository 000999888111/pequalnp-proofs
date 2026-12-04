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
namespace PEqualNP.Outside.V_meta_124724__k15_aux
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def j6:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>j6 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,j6 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,j6 k (nu - 1) (insert z av))
def l7:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>l7 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,l7 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,l7 u (un - 1) (insert z av0) av)
def Bi (e:Bool) (A:Finset α) (z:α):Prop :=
 match e with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def p0 (e:Bool) (s:Finset α) (z:α) (s':Finset α):Prop:=∃ A rest:Finset α,Bi bop uop e A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i4:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (p0 bop uop false s z s'/\i4 nu zs s') \/
   (0 < nu/\p0 bop uop true s z s'/\i4 (nu - 1) zs s')
variable {bop uop goal}
theorem A5 {k e nu2:ℕ} {av:Finset α} (h:j6 bop uop goal k e av) (f:e<=nu2) :
  j6 bop uop goal k nu2 av:=by
 induction k generalizing e nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip f)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,i,z,hz,ih tail f⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem R6 {k n e nu2:ℕ} {av:Finset α} (h:j6 bop uop goal k e av)
  (i:k<=n) (f:e<=nu2):j6 bop uop goal n nu2 av:=by
 have h1:j6 bop uop goal k nu2 av:=A5 h f
 induction i with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem G5 {k nu:ℕ} {f av2:Finset α} (h:j6 bop uop goal k nu f) (e:f ⊆ av2) :
  j6 bop uop goal k nu av2:=by
 induction k generalizing nu f av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,j,z,hz,tail⟩ | ⟨i,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,e ha,b,e hb,j,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
  . exact Or.inr (Or.inr ⟨i,a,e ha,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
theorem P1 {u un:ℕ} {e j av2:Finset α}
  (h:l7 bop uop u un e j) (f:av2 ⊆ j):l7 bop uop u un e av2:=by
 induction u generalizing un e with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,k,z,hz,tail⟩ | ⟨i,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,k,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨i,a,ha,z,hz,ih tail⟩)
theorem Ae {u un m mn:ℕ} {av0 av:Finset α}
  (hr:l7 bop uop u un av0 av) (hb:j6 bop uop goal m mn av) :
  j6 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using A5 (G5 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem Y8 {u un:ℕ} {e av:Finset α} (h:l7 bop uop u un e av) :
 l7 bop uop (u+1) un e av:=Or.inl h
theorem Z0 {u un:ℕ} {e av:Finset α} (h:l7 bop uop u un e av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (j:a≠b) (hz:z ∈ bop a b) :
  l7 bop uop (u+1) un e (insert z av):=by
 induction u generalizing un e with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,j,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,i,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,i,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨f,x,hx,w,hw,ih tail⟩)
theorem Z1 {u un:ℕ} {e av:Finset α} (h:l7 bop uop u un e av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  l7 bop uop (u+1) (un+1) e (insert z av):=by
 induction u generalizing un e with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have i:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [i] using ih tail⟩)
theorem Y6 {u un:ℕ} {j s s':Finset α} {z:α} {h:Bool}
  (hr:l7 bop uop u un j s) (hs:p0 bop uop h s z s') :
  l7 bop uop (u+1) (un+h.toNat) j s':=by
 rcases hs with ⟨A,rest,i,_,e,rfl⟩
 have f:rest ⊆ s:=e ▸ Finset.subset_union_right
 cases h with
 | false =>
  rcases i with ⟨a,b,k,rfl,hz⟩
  have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  simpa using P1 (Z0 hr ha hb k hz) (Finset.insert_subset_insert z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  simpa using P1 (Z1 hr ha hz) (Finset.insert_subset_insert z f)
theorem Y7 {e nu2:ℕ} {zs:List α} {s:Finset α}
  (h:i4 bop uop goal e zs s) (j:e<=nu2) :
  i4 bop uop goal nu2 zs s:=by
 induction zs generalizing e nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨i,f⟩ | ⟨hpos,i,f⟩⟩
  . exact ⟨s',Or.inl ⟨i,ih f j⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,i,ih f (by omega)⟩⟩
theorem Ac {k nu:ℕ} {av:Finset α} (h:j6 bop uop goal k nu av) :
  ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,i4 bop uop goal nu zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,Y7 l (by omega)⟩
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
theorem Jv {nu:ℕ} {zs:List α} {s:Finset α} (h:i4 bop uop goal nu zs s) :
  j6 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,j,_,e,rfl⟩,i⟩ | ⟨k,⟨A,rest,j,_,e,rfl⟩,i⟩⟩
  . have hb:=ih i
    have f:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right)
    rcases j with ⟨a,b,l,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,e ▸ Finset.mem_union_left _ (by simp),
     b,e ▸ Finset.mem_union_left _ (by simp),l,z,hz,G5 hb f⟩)
  . have hb:=ih i
    have f:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right)
    rcases j with ⟨a,rfl,hz⟩
    exact Or.inr (Or.inr ⟨k,a,e ▸ Finset.mem_union_left _ (by simp),z,hz,G5 hb f⟩)
theorem n0 {nu:ℕ} {zs:List α} {s:Finset α} (h:i4 bop uop goal nu zs s) :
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
theorem Ju (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i4 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
theorem Jw (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i4 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
theorem P6 (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i4 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,e,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=n0 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) rest;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];simp only [length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih j hcard'
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases k a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . have i:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=n0 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) rest;simp only [Finset.card_singleton,length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def G7 (e:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop:=∃ A rest:Finset ℕ,Bi bop uop e A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def l9:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (G7 bop uop false ls s z s'/\l9 nu z zs s') \/
   (0 < nu/\G7 bop uop true ls s z s'/\l9 (nu - 1) z zs s')
variable {bop uop goal}
theorem m9 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:l9 bop uop goal nu ls zs s) :
  i4 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,f,_,hz,hs,hs'⟩,e⟩ | ⟨i,⟨A,rest,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',Or.inr ⟨i,⟨A,rest,f,hz,hs,hs'⟩,ih e⟩⟩
theorem Kb {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:l9 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  l9 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,k,l,e,hs,rfl⟩,j⟩ | ⟨_,⟨A,rest,k,_,e,hs,rfl⟩,j⟩⟩
  . have i:z ∉ rest:=fun hm=>e (hs ▸ Finset.mem_union_right _ hm)
    have ht:=n0 (m9 j);rw [Finset.card_insert_of_notMem i] at ht
    rcases k with ⟨a,b,m,rfl,hz⟩
    have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];rw [hs] at hc;simp only [length_cons] at hc;omega
    exact ⟨insert z rest,Or.inl ⟨⟨{a,b},rest,⟨a,b,m,rfl,hz⟩,l,e,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ rest:=fun hm=>e (hs ▸ Finset.mem_union_right _ hm)
    have ht:=n0 (m9 j);rw [Finset.card_insert_of_notMem i] at ht
    rcases k with ⟨a,rfl,_⟩
    have hu:=Finset.card_union_le ({a}:Finset ℕ) rest;rw [hs] at hc;simp only [Finset.card_singleton,length_cons] at hu hc;omega
lemma Ld {q p:Bool} {s0 s1 h7:Finset ℕ} {z1 z2:ℕ}
  (h1:p0 bop uop q s0 z1 s1) (h2:p0 bop uop p s1 z2 h7)
  (a1:¬ G7 bop uop p z1 s1 z2 h7) :
  (∃ s' ⊆ s0,p0 bop uop q s' z1 h7) \/
  (z2 < z1/\∃ sm,p0 bop uop p s0 z2 sm/\p0 bop uop q sm z1 h7):=by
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
def E0:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\E0 xs ys)
 | _,_=>False
lemma Ka (e:List ℕ) {xs ys:List ℕ} (h:E0 xs ys) :
  E0 (e++xs) (e++ys):=by
 induction e with
 | nil=>exact h
 | cons a e ih=>exact Or.inr ⟨rfl,ih⟩
lemma Lp:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ E0 ys xs:=by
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
def q3 (f:ℕ->ℕ->Finset ℕ) (e:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (p0 f e false s0 z sm/\q3 f e un zs sm s) \/
   (0 < un/\p0 f e true s0 z sm/\q3 f e (un - 1) zs sm s)
lemma Ko {u1 u2:ℕ} {p q:List ℕ} {s0 s1 h7:Finset ℕ}
  (h1:q3 bop uop u1 p s0 s1) (h2:q3 bop uop u2 q s1 h7) :
  q3 bop uop (u1+u2) (p++q) s0 h7:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Le {un:ℕ} {e:Bool} {p:List ℕ} {s0 s1 h7:Finset ℕ} {z:ℕ}
  (h1:q3 bop uop un p s0 s1) (h2:p0 bop uop e s1 z h7) :
  q3 bop uop (un+e.toNat) (p++[z]) s0 h7:=by
 apply Ko h1
 cases e with
 | false=>exact ⟨h7,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨h7,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Jn {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:q3 bop uop u1 p s0 s1) (h2:i4 bop uop goal u2 q s1) :
  i4 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Jx {un:ℕ} {p:List ℕ} {f s0 s:Finset ℕ}
  (l:s0 ⊆ f) (h:q3 bop uop un p s0 s) :
  l7 bop uop p.length un f s:=by
 have go:∀ (p:List ℕ) (u e un1:ℕ) (s1 h7:Finset ℕ),
   l7 bop uop u e f s1->q3 bop uop un1 p s1 h7 ->
   l7 bop uop (u+p.length) (e+un1) f h7:=by
  intro p;induction p with
  | nil =>
   intro u e un1 s1 h7 hr i
   rcases i with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u e un1 s1 h7 hr i
   rcases i with ⟨sm,⟨k,j⟩ | ⟨hpos,k,j⟩⟩
   . have hr':=Y6 hr k
     have res:=ih (u+1) e un1 sm h7 (by simpa using hr') j
     simpa [length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Y6 hr k
     have res:=ih (u+1) (e+1) (un1 - 1) sm h7 (by simpa using hr') j
     have m:(e+1)+(un1 - 1)=e+un1:=by omega
     rw [m] at res;simpa [length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s l h
lemma Jp:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (h s:Finset ℕ),
  q3 bop uop un (L++[z1]) h s ->
  ∃ (i:Bool) (e:ℕ) (f:Finset ℕ),
   e+i.toNat=un/\q3 bop uop e L h f/\p0 bop uop i f z1 s:=by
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
lemma Km {k t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (a2:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i4 bop uop goal k zs s)
  (a1:∀ ys,ys.length=t->(∃ s' ⊆ av0,i4 bop uop goal k ys s')->¬ E0 ys full_zs) :
  ∀ (o:List ℕ) (p:List ℕ) (h f:ℕ) (s:Finset ℕ),
   h+f<=k ->
   p++o=full_zs ->
   full_zs.length=t ->
   q3 bop uop h p s0 s ->
   i4 bop uop goal f o s ->
   l9 bop uop goal f (p.getLastD 0) o s:=by
 intro o;induction o with
 | nil=>intro p h f s _ _ _ _ al;exact al
 | cons z2 o ih =>
  intro p h f s hsum j x n al;have r:∀ (m:Bool) (i:ℕ) (s_next:Finset ℕ),
    m.toNat+i<=f ->
    p0 bop uop m s z2 s_next ->
    i4 bop uop goal i o s_next ->
    G7 bop uop m (p.getLastD 0) s z2 s_next /\
    l9 bop uop goal i z2 o s_next:=by
   intro m i s_next hnu2 q e;have ai:G7 bop uop m (p.getLastD 0) s z2 s_next:=by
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
      Jp prev_rev.reverse h z1 s0 s (hp ▸ n)
     rcases Ld ao q hnot with ⟨s',hs'sub,l⟩ | ⟨av,sm,ac,ab⟩
     . have ah:l7 bop uop prev_rev.reverse.length u_prev av0 s' :=
        P1 (Jx hs0 u) hs'sub
       have v:i4 bop uop goal (isU1.toNat+i) (z1::o) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨l,by simpa using e⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,l,by simpa using e⟩⟩
       have ak:j6 bop uop goal (1+o.length) (isU1.toNat+i) s':=by
        simpa [Nat.add_comm] using Jv v
       have af:j6 bop uop goal (prev_rev.reverse.length+(1+o.length)) k av0 :=
        A5 (Ae ah ak) (by omega)
       obtain ⟨zs',hzs'_le,s_w,ap,ag⟩:=Ac af;have aj:zs'.length < t:=by
        rw [<- j,hp] at x;simp only [length_append,length_cons,length_nil] at x;omega
       exact a2 zs' aj s_w ap ag
     . let ys:=prev_rev.reverse++(z2::z1::o)
       have z:i4 bop uop goal (m.toNat+(isU1.toNat+i)) (z2::z1::o) s_prev:=by
        have h1:i4 bop uop goal (isU1.toNat+i) (z1::o) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨ab,by simpa using e⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,ab,by simpa using e⟩⟩
        cases m with
        | false=>exact ⟨sm,Or.inl ⟨ac,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,ac,by simpa using h1⟩⟩
       have ae:i4 bop uop goal k ys s0 :=
        Y7 (Jn u z) (by omega)
       have aa:ys.length=t:=by
        rw [<- j,hp] at x;simp only [ys,length_append,length_cons,length_nil] at x ⊢;omega
       have ar:E0 ys full_zs:=by
        have an:full_zs=prev_rev.reverse++(z1::z2::o):=by rw [<- j,hp];simp
        rw [an];exact Ka prev_rev.reverse (Or.inl av)
       exact a1 ys aa ⟨s0,hs0,ae⟩ ar
   have hreach':q3 bop uop (h+m.toNat) (p++[z2]) s0 s_next:=Le n q;have heq':(p++[z2])++o=full_zs:=by simpa [List.append_assoc] using j
   have hlast':(p++[z2]).getLastD 0=z2:=by simp
   have htl_por:=ih (p++[z2]) (h+m.toNat) i s_next (by omega) heq' x hreach' e
   rw [hlast'] at htl_por;exact ⟨ai,htl_por⟩
  rcases al with ⟨s_next,⟨q,e⟩ | ⟨aq,q,e⟩⟩
  . obtain ⟨am,ad⟩:=r false f s_next (by simp) q e
    exact ⟨s_next,Or.inl ⟨am,ad⟩⟩
  . obtain ⟨am,ad⟩:=r true (f - 1) s_next (by simp;omega) q e
    exact ⟨s_next,Or.inr ⟨aq,am,ad⟩⟩
theorem Lh {k nu:ℕ} {j:Finset ℕ} (h:j6 bop uop goal k nu j) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ j,l9 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,p,s0,hs0,l⟩:=Ac h;have n:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ j,i4 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,l⟩
 let t:=Nat.find n
 have m:t<=k:=le_trans (Nat.find_min' n ⟨zs0,rfl,s0,hs0,l⟩) p;have i:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ j,i4 bop uop goal nu zs s:=Nat.find_spec n;have f:∀ zs,zs.length < t->∀ s ⊆ j,¬ i4 bop uop goal nu zs s:=by
  intro zs q s hs o;exact Nat.find_min n q ⟨zs,rfl,s,hs,o⟩
 obtain ⟨zs,e,⟨s,hs,o⟩,hlex_min⟩ :=
  Lp t (fun xs=>∃ s ⊆ j,i4 bop uop goal nu xs s) i
 refine ⟨zs,e ▸ m,s,hs,?_⟩;have hpor:=Km hs f hlex_min zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ o
 simpa using hpor
end Por
section Lists
theorem Oa {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [<- List.take_append_drop c L,all_append,h1,h2];rfl
theorem Ol {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
theorem x8 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Oa L f c h1 h2
theorem j1 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Ol L f s c h1 h2
theorem b5 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Oc {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem K4 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Ba {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma h9 (a b:ℕ):land a b=a&&&b:=rfl
lemma i0 (a b:ℕ):lor a b=a|||b:=rfl
lemma q5 (a b:ℕ):xor a b=a^^^b:=rfl
theorem d7 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b4 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma L9 (x l:ℕ):b4 x l=(x/64^l) % 64:=by
 unfold b4;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma n4 (x:ℕ):b4 x 0=x % 64:=by rw [L9];simp
lemma n3 (x l:ℕ):b4 x (l+1)=b4 (x/64) l:=by
 rw [L9,L9,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma t4 (x y l:ℕ):b4 (x&&&y) l=b4 x l&&&b4 y l:=by
 unfold b4;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma n5 (x y l:ℕ):b4 (x|||y) l=b4 x l|||b4 y l:=by
 unfold b4;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma P2:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b4 x l+b4 y l < 64) ->
  x+y < 64^L/\∀ l < L,b4 (x+y) l=b4 x l+b4 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:x % 64+y % 64 < 64:=by simpa [n4] using e 0 (Nat.zero_lt_succ L)
  have f:∀ l < L,b4 (x/64) l+b4 (y/64) l < 64:=fun l hl=>by
   simpa [n3] using e (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [n4,n4,n4,i]
    | succ l=>rw [n3,n3,n3,j];exact h l (Nat.lt_of_succ_lt_succ hl)
lemma k7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b4 y l<=b4 x l) ->
  x - y < 64^L/\∀ l < L,b4 (x - y) l=b4 x l - b4 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have p:x=0:=by simp at hx;omega
  have o:y=0:=by simp at hy;omega
  subst p o;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy n;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:y % 64<=x % 64:=by simpa [n4] using n 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,b4 (y/64) l<=b4 (x/64) l:=fun l hl=>by
   simpa [n3] using n (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have hge_div:y/64<=x/64:=by
   by_contra m
   have q:x/64 < y/64:=Nat.lt_of_not_le m
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b4 b l<=b4 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64<=a % 64:=by simpa [n4] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [n3] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [n4,n4,n4,i]
  | succ l=>rw [n3,n3,n3,j];exact f l (Nat.lt_of_succ_lt_succ hl)
def e5:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*e5 L
def j8 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j8 K rest
lemma t0:∀ (L x:ℕ),x < 64^L ->
  (x&&&e5 L=e5 L<->∀ l < L,32<=b4 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [e5]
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
  rw [f];unfold e5;have hm:(32+64*e5 L) % 64=32:=by omega
  have hd:(32+64*e5 L)/64=e5 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [n4];exact h0
    | succ l=>rw [n3];exact k l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [n4] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [n3] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma K6 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  j8 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b4 (j8 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j8],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=h p (by simp)
  obtain ⟨hlt,e⟩:=ih (fun q hq=>h q (List.mem_cons_of_mem _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold j8;refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [n4];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [n3];have f:((32+K - p.2)+64*j8 K rest)/64=j8 K rest:=by omega
     rw [f];simpa [List.getD_cons_succ] using e l (Nat.lt_of_succ_lt_succ hl)
lemma r9 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma T2 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma M3 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Lt {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Kw {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Lg {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Lu {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Me {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma r0 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def m1:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*m1 n
lemma Q2 (L:ℕ):m1 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold m1;rw [Nat.pow_succ,Nat.mul_comm];omega
lemma G0 (L l:ℕ) (hl:l < L):b4 (m1 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold m1
  cases l with
  | zero=>rw [n4];omega
  | succ l =>
   rw [n3];have e:(1+64*m1 L)/64=m1 L:=by omega
   rw [e];exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma Jo (L:ℕ):e5 L=32*m1 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold e5 m1;rw [ih];omega
lemma Ky (L:ℕ):shiftRight (e5 L) 5=m1 L:=by
 change (e5 L)>>>5=m1 L;rw [Nat.shiftRight_eq_div_pow,Jo];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma H1 (x y l:ℕ):b4 (x^^^y) l=b4 x l^^^b4 y l:=by
 unfold b4;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Aj {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Z4:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b4 x l=b4 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:x % 64=y % 64:=by simpa [n4] using e 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [n3] using e (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Mf {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Mk {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Q6 (a b:ℕ):a<=a|||b:=by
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
lemma Q1 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact Q6 (a&&&b) a
lemma Z5 (a b:ℕ):a&&&b<=b:=by
 rw [Nat.and_comm];exact Q1 b a
end BitPacked
section MaskOps
def e1 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f2 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def j2 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Ax (M a b:ℕ):e1 M a b=e1 M b a:=by
 simp [e1,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma q2 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma r5 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma G8 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma y4 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Z2 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:j2 M' av (a&&&M')) (hb:j2 M' av (b&&&M'))
  (hz:z ∈ e1 M a b) :
  j2 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e1 M' a' b'):=by
 simp only [e1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [q2] at h0 h1 ⊢
       rcases ha with ha0 | j | f
       . simp [ha0] at h0
       . left;rw [j,Nat.and_comm,q2];simpa [Nat.and_self] using hb
       . rcases hb with i | h | e
         . simp [i] at h0
         . left;rw [h,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [r5] at h0 h1 ⊢
       rcases ha with ha0 | j | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [j,Nat.or_comm,y4 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with i | h | e
         . left;rw [i,Nat.or_zero];exact Or.inr (Or.inr f)
         . rw [h,y4 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Z3 {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:j2 M' av (a&&&M')) (hz:z ∈ f2 M a) :
  j2 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ f2 M' a'):=by
 simp only [f2,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [G8 e]
 rcases ha with ha0 | h | f
 . left;right;left;simp [ha0]
 . left;left;simp [h]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',f,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def f0 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma t1 (M' w:ℕ):f0 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold f0;simp
theorem Y2 {M M' target:ℕ} (v:M'&&&M=M')
  (ad:target&&&M'≠0) (ac:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   i4 (e1 M) (f2 M) target nu zs s ->
   (∀ w ∈ s,j2 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>f0 M' w=true)).card<=zs.length /\
    j6 (e1 M') (f2 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av y i;change s={target} at y;subst y;have af:f0 M' target=false:=by
   cases h:f0 M' target
   . rfl
   . rcases (t1 M' target).mp h with h0 | h1
     . exact absurd h0 ad
     . exact absurd h1 ac
  have ag:({target}:Finset ℕ).filter (fun w=>f0 M' w=true)=∅:=by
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
    have f:∀ w ∈ rest,j2 M' av (w&&&M'):=fun w hw =>
     i w (hs ▸ Finset.mem_union_right _ hw)
    have o:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have u:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=i a o;have hb_inv:=i b u;have e:(s.filter (fun w=>f0 M' w=true)).card <=
      (rest.filter (fun w=>f0 M' w=true)).card +
      (if f0 M' a=true then 1 else 0)+(if f0 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union];have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>f0 M' w=true))
      (rest.filter (fun w=>f0 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>f0 M' w=true)).card <=
       (if f0 M' a=true then 1 else 0)+(if f0 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton];split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>f0 M' w=true)).card =
      (rest.filter (fun w=>f0 M' w=true)).card+(if f0 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert];split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>a1 (Finset.mem_filter.mp hm).1)]
     . simp
    have p:f0 M' a=true->f0 M' b=true->f0 M' z=true:=by
     intro k n;rw [t1] at k n ⊢;simp only [e1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [q2]
       rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [r5]
       rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases q:f0 M' a=true\/f0 M' b=true\/f0 M' z=true
    . have j:j2 M' av (z&&&M'):=by
       rcases q with k | n | hfz
       . rcases (t1 M' a).mp k with h0 | h1
         . simp only [e1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [q2,h0];left;simp
           . rw [r5,h0,Nat.zero_or];exact hb_inv
         . simp only [e1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [q2,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [r5,h1,Nat.or_comm,y4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (t1 M' b).mp n with h0 | h1
         . simp only [e1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [q2,h0];left;simp
           . rw [r5,h0,Nat.or_zero];exact ha_inv
         . simp only [e1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [q2,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [r5,h1,y4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (t1 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,j2 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z rest) av r hinv';refine ⟨m',?_,hb'⟩;simp only [length_cons]
      cases k:f0 M' a <;> cases n:f0 M' b
      . simp only [k,n,false_eq_true,↓reduceIte] at e hcard_s';omega
      . simp only [k,n,false_eq_true,↓reduceIte] at e hcard_s';omega
      . simp only [k,n,false_eq_true,↓reduceIte] at e hcard_s';omega
      . have hfz:=p k n
        simp only [k,n,hfz,↓reduceIte] at e hcard_s';omega
    . push Not at q
      obtain ⟨k,n,hfz⟩:=q;have hfa':f0 M' a=false:=Bool.eq_false_iff.mpr k;have hfb':f0 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':f0 M' z=false:=Bool.eq_false_iff.mpr hfz;simp only [hfa',hfb',hfz',false_eq_true,↓reduceIte,Nat.add_zero] at e hcard_s'
      rcases Z2 av ha_inv hb_inv hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,j2 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) av r hinv';exact ⟨m',by simp only [length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,j2 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) (insert (z&&&M') av) r hinv';exact ⟨m'+1,by simp only [length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have a1:z ∉ rest:=fun hm=>t (hs ▸ Finset.mem_union_right _ hm)
    have f:∀ w ∈ rest,j2 M' av (w&&&M'):=fun w hw =>
     i w (hs ▸ Finset.mem_union_right _ hw)
    have o:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=i a o;have aa:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1);have l:f0 M' z=f0 M' a:=by
     rw [aa,Bool.eq_iff_iff,t1,t1,G8 v];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [<- Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [<- Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have e:(s.filter (fun w=>f0 M' w=true)).card <=
      (rest.filter (fun w=>f0 M' w=true)).card+(if f0 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton];have hu:=Finset.card_union_le (if f0 M' a=true then {a} else ∅)
      (rest.filter (fun w=>f0 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>f0 M' w=true)).card =
      (rest.filter (fun w=>f0 M' w=true)).card+(if f0 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,l];split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>a1 (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases k:f0 M' a=true
    . have j:j2 M' av (z&&&M'):=by
       rcases (t1 M' z).mp (l ▸ k) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,j2 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av r hinv';exact ⟨m',by simp only [length_cons];omega,A5 hb' (by omega)⟩
    . rcases Z3 v av ha_inv hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,j2 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av r hinv';exact ⟨m',by simp only [length_cons];omega,A5 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z rest,j2 M' (insert (z&&&M') av) (w&&&M'):=by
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
def v0:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*v0 l
theorem S2 (l:List Bool) (i:ℕ):(v0 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [v0]
 | cons b l ih =>
  cases i with
  | zero=>simp only [v0,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,<- ih i]
   congr 1;simp only [v0];cases b
   . simp
   . simp;omega
lemma N1 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [Bool.not_false,beq_iff_eq];apply Nat.eq_of_testBit_eq;intro k
   rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [Bool.not_true,beq_eq_false_iff_ne];intro h0
   have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def p7 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) pairs
def p6 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) pairs
lemma Qw (pairs:List (ℕ×ℕ)) (w:ℕ):p7 pairs w=v0 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (p7 tl w))) (Nat.mul 2 (p7 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw [N1,ih,List.map_cons,v0];cases w.testBit pq.1 <;> simp
lemma Qv (pairs:List (ℕ×ℕ)) (w:ℕ):p6 pairs w=v0 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (p6 tl w))) (Nat.mul 2 (p6 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw [N1,ih,List.map_cons,v0];cases w.testBit pq.2 <;> simp
lemma Ah {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma r4 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p7 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [Qw,S2,Ah]
lemma r3 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p6 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [Qv,S2,Ah]
lemma Ou (pairs:List (ℕ×ℕ)) (a b:ℕ):p7 pairs (a&&&b)=p7 pairs a&&&p7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,r4,r4,r4];split_ifs <;> simp
lemma Pv (pairs:List (ℕ×ℕ)) (a b:ℕ):p7 pairs (a|||b)=p7 pairs a|||p7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,r4,r4,r4];split_ifs <;> simp
lemma Os (pairs:List (ℕ×ℕ)) (a b:ℕ):p6 pairs (a&&&b)=p6 pairs a&&&p6 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,r3,r3,r3];split_ifs <;> simp
lemma Pa (pairs:List (ℕ×ℕ)) (a b:ℕ):p6 pairs (a|||b)=p6 pairs a|||p6 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,r3,r3,r3];split_ifs <;> simp
lemma Ov {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  p7 pairs (M^^^a)=(2^pairs.length - 1)^^^p7 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,r4,r4]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Ot {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  p6 pairs (M^^^a)=(2^pairs.length - 1)^^^p6 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,r3,r3]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def H4 (M target:ℕ) (e:List ℕ):List (ℕ×ℕ):=(e.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p=>(e.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def S5 (pq:ℕ×ℕ):Bool :=
 beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def r7 (M target:ℕ) (e:List ℕ):List (ℕ×ℕ) :=
 let pos:=e.filter fun b=>M.testBit b&&target.testBit b
 let neg:=e.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>S5 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!S5 (p,q)).map fun q=>(p,q))
lemma Q0 (M target:ℕ) (e:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ r7 M target e<->pq ∈ H4 M target e:=by
 simp only [r7,H4,mem_append,List.mem_flatMap,mem_map,List.mem_filter];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:S5 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma R3 (M target:ℕ) (e:List ℕ) :
  ∀ pq ∈ r7 M target e,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq f;rw [Q0] at f;simp only [H4,List.mem_flatMap,mem_map,List.mem_filter,and_eq_true,Bool.not_eq_true'] at f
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
structure g8 where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
inductive m3 where
 | nil:m3
 | cons:E->ℕ->m3->m3
inductive e4 where
 | nil:e4
 | cons:E->ℕ->ℕ->e4->e4
inductive c8 where
 | nil:c8
 | cons:E->Bool->ℕ->c8->c8
inductive d9 where
 | nil:d9
 | cons:E->Bool->ℕ->ℕ->d9->d9
section FastEval
def g6 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def J9 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
theorem c0 (n:ℕ) (f:ℕ->Bool):g6 n f=f n:=rfl
theorem z6 {α:Type} (n:ℕ) (f:ℕ->α):J9 n f=f n:=rfl
theorem d0 (x y:Bool):Bool.rec y true x=(x||y):=by cases x <;> rfl
lemma n8 (x y:Bool):(if x=true then true else y)=(x||y):=by cases x <;> rfl
lemma e8 {c t:Bool} (h:Bool.rec false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma e9 {c t:Bool} (hc:c=true) (ht:t=true) :
 Bool.rec false t c=true:=by rw [hc];exact ht
def h8 (ls a b s:ℕ):Bool:=Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def z5 (ls a s:ℕ):Bool:=Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
theorem Ow (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):h8 ls a b s=true:=by
 unfold h8;simp only [d7]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Og (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):z5 ls a s=true:=by
 unfold z5;simp only [d7]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem n1 (ls a b s:ℕ):h8 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold h8;simp only [d7]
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
def e0 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b8 (d:Bool) (ws:List E):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e0 d w) ih) ws
theorem y9 (d:Bool):b8 d []=0:=rfl
theorem m5 (d:Bool) (w:E) (ws:List E):b8 d (w::ws)=(e0 d w)|||b8 d ws:=rfl
theorem y5 (d:Bool) (l1 l2:List E):b8 d (l1++l2)=b8 d l1|||b8 d l2:=by
 induction l1 with
 | nil=>simp [y9]
 | cons x xs ih=>simp [m5,ih,Nat.or_assoc]
theorem Q9 (d:Bool) (l:List E):b8 d l.reverse=b8 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [List.reverse_cons,y5,ih,m5,m5,y9,Nat.or_zero,Nat.or_comm]
theorem l4 (d:Bool) (ws:List E) (r:ℕ) :
  (b8 d ws).testBit r=ws.any (fun w=>(e0 d w).testBit r):=by
 induction ws with
 | nil=>simp [y9]
 | cons w ws ih=>simp [m5,ih]
def a4 (ws:List E):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def a6 (ws:List E):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def E3 (d:Bool):List E->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=E3 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,h7::_=>lor (e0 d w2) h7::rest
  | _,[]=>[0]
theorem Ng (d:Bool):∀ ws:List E,
  E3 d ws=match ws with | []=>[] | _::tl=>b8 d tl::E3 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold E3
   simp only [ih];rfl
theorem l6 (ws:List E):a4 ws=b8 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (a4 ws)=lor w.s0 (b8 false ws);rw [ih]
theorem k5 (ws:List E):a6 ws=b8 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (a6 ws)=lor w.s1 (b8 true ws);rw [ih]
def p5:List E->m3
 | []=>.nil
 | w::tl=>.cons w (a4 tl) (p5 tl)
def d8:List E->e4
 | []=>.nil
 | w::tl=>.cons w (a6 tl) (a4 tl) (d8 tl)
noncomputable def D9 (l:m3):List E:=m3.rec (motive:=fun _=>List E) [] (fun w _ _ ih=>w::ih) l
noncomputable def q4 (l:e4):List E:=e4.rec (motive:=fun _=>List E) [] (fun w _ _ _ ih=>w::ih) l
theorem P9 (ws:List E):D9 (p5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::D9 (p5 tl)=w::tl;rw [ih]
theorem k8 (ws:List E):q4 (d8 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::q4 (d8 tl)=w::tl;rw [ih]
def Bj (ws:List E) (k:ℕ->e4->Bool):Bool:=List.rec (motive:=fun _=>(ℕ->ℕ->e4->Bool)->Bool) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun suf0 suf1 tl=>let nsuf0:=lor w.s0 suf0;let nsuf1:=lor w.s1 suf1;k nsuf0 nsuf1 (.cons w suf1 suf0 tl)) ws (fun suf0 _ l2=>k suf0 l2)
theorem Az (ws:List E) (k:ℕ->e4->Bool) :
  Bj ws k=k (a4 ws) (d8 ws):=by
 have go:∀ (l:List E) (k2:ℕ->ℕ->e4->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->e4->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let f:=lor w.s0 suf0;
      let e:=lor w.s1 suf1;
       k f e (.cons w suf1 suf0 tl))
    l k2=k2 (a4 l) (a6 l) (d8 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [c0];rfl
 exact go ws (fun suf0 _ l2=>k suf0 l2)
def f1 (pz e:ℕ):List E->c8
 | []=>.nil
 | w::tl=>.cons w (beq (land (sub pz w.c) e) e) (a6 tl) (f1 pz e tl)
def g9 (pz e:ℕ):List E->d9
 | []=>.nil
 | w::tl=>.cons w (beq (land (sub pz w.c) e) e) (a6 tl) (a4 tl) (g9 pz e tl)
noncomputable def m7 (l:c8):List E:=c8.rec (motive:=fun _=>List E) [] (fun w _ _ _ ih=>w::ih) l
noncomputable def n6 (l:d9):List E:=d9.rec (motive:=fun _=>List E) [] (fun w _ _ _ _ ih=>w::ih) l
theorem n2 (pz e:ℕ) (ws:List E):m7 (f1 pz e ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::m7 (f1 pz e tl)=w::tl;rw [ih]
theorem v3 (pz e:ℕ) (ws:List E):n6 (g9 pz e ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::n6 (g9 pz e tl)=w::tl;rw [ih]
def Bh (pz e:ℕ) (ws:List E) (k:ℕ->c8->Bool):Bool:=List.rec (motive:=fun _=>(ℕ->ℕ->c8->Bool)->Bool) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun suf0 suf1 tl=>let nsuf0:=lor w.s0 suf0;let nsuf1:=lor w.s1 suf1;Bool.rec (motive:=fun _=>Bool) (k nsuf0 nsuf1 (.cons w false suf1 tl)) (k nsuf0 nsuf1 (.cons w true suf1 tl)) (beq (land (sub pz w.c) e) e)) ws (fun suf0 _ l1k=>k suf0 l1k)
theorem Aw (pz e:ℕ) (ws:List E) (k:ℕ->c8->Bool) :
  Bh pz e ws k=k (a4 ws) (f1 pz e ws):=by
 have go:∀ (l:List E) (k2:ℕ->ℕ->c8->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->c8->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let i:=lor w.s0 suf0;
      let f:=lor w.s1 suf1;
      Bool.rec (motive:=fun _=>Bool)
       (k i f (.cons w false suf1 tl))
       (k i f (.cons w true suf1 tl))
       (beq (land (sub pz w.c) e) e))
    l k2=k2 (a4 l) (a6 l) (f1 pz e l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih]
   cases h:beq (land (sub pz w.c) e) e <;> simp only [f1,a4,a6,h]
 exact go ws (fun suf0 _ l1k=>k suf0 l1k)
def Bg (pz e:ℕ) (ws:List E) (k:ℕ->d9->Bool):Bool:=List.rec (motive:=fun _=>(ℕ->ℕ->d9->Bool)->Bool) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun suf0 suf1 tl=>let nsuf0:=lor w.s0 suf0;let nsuf1:=lor w.s1 suf1;Bool.rec (motive:=fun _=>Bool) (k nsuf0 nsuf1 (.cons w false suf1 suf0 tl)) (k nsuf0 nsuf1 (.cons w true suf1 suf0 tl)) (beq (land (sub pz w.c) e) e)) ws (fun suf0 _ l2k=>k suf0 l2k)
theorem Av (pz e:ℕ) (ws:List E) (k:ℕ->d9->Bool) :
  Bg pz e ws k=k (a4 ws) (g9 pz e ws):=by
 have go:∀ (l:List E) (k2:ℕ->ℕ->d9->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->d9->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let i:=lor w.s0 suf0;
      let f:=lor w.s1 suf1;
      Bool.rec (motive:=fun _=>Bool)
       (k i f (.cons w false suf1 suf0 tl))
       (k i f (.cons w true suf1 suf0 tl))
       (beq (land (sub pz w.c) e) e))
    l k2=k2 (a4 l) (a6 l) (g9 pz e l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih]
   cases h:beq (land (sub pz w.c) e) e <;> simp only [g9,a4,a6,h]
 exact go ws (fun suf0 _ l2k=>k suf0 l2k)
def N0 (ws:List E) (k:ℕ->m3->Bool):Bool:=List.rec (motive:=fun _=>(ℕ->m3->Bool)->Bool) (fun k=>k 0 .nil) (fun w _ ih k=>ih fun suf0 tl=>let ns:=lor w.s0 suf0;k ns (.cons w suf0 tl)) ws k
theorem M7 (ws:List E):∀ k,N0 ws k=k (a4 ws) (p5 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change N0 tl _=_;rw [ih];simp only [c0];rfl
def f4:List E->ℕ
 | []=>0
 | w::tl=>w.s1|||f4 tl
def g0:List E->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f4 tl)|||g0 tl
lemma L5 (l1 l2:List E):f4 (l1++l2)=f4 l1|||f4 l2:=by
 induction l1 with
 | nil=>simp [f4]
 | cons w tl ih=>simp [f4,ih,Nat.or_assoc]
lemma S0 (l1 l2:List E):g0 (l1++l2)=(f4 l1&&&f4 l2)|||g0 l1|||g0 l2:=by
 induction l1 with
 | nil=>simp [f4,g0]
 | cons w tl ih =>
  simp only [List.cons_append,g0,f4,L5,ih];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases w.s1.testBit r <;> cases (f4 tl).testBit r <;> cases (f4 l2).testBit r <;> cases (g0 tl).testBit r <;> cases (g0 l2).testBit r <;> rfl
lemma R5 (l:List E):f4 l.reverse=f4 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,L5,ih];simp [f4,Nat.or_comm]
lemma An (l:List E):g0 l.reverse=g0 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [List.reverse_cons,S0,R5,ih];simp only [f4,g0,Nat.or_zero,Nat.and_zero];rw [Nat.and_comm,Nat.or_comm]
lemma Ao (ws:List E) (r:ℕ) :
  (f4 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f4]
 | cons w tl ih=>simp [f4,ih]
lemma K5 (ws:List E) (r:ℕ) :
  (g0 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [g0,Nat.testBit_lor,Nat.testBit_land,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h
  rcases mem_cons.mp f with rfl | hw1' <;> rcases mem_cons.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f4 tl).testBit r=true:=by
     rw [Ao,List.any_eq_true];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f4 tl).testBit r=true:=by
     rw [Ao,List.any_eq_true];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def v4 (ws:List E) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=List.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma A7 (ws:List E):∀ s d k,
  v4 ws s d k=k (s|||f4 ws) (d|||(s&&&f4 ws)|||g0 ws):=by
 induction ws with
 | nil=>intro s d k;simp [v4,f4,g0]
 | cons w tl ih =>
  intro s d k;change v4 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw [ih]
  congr 1
  . simp only [f4,i0,Nat.or_assoc]
  . simp only [f4,g0,i0,h9]
    apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f4 tl).testBit r <;> cases (g0 tl).testBit r <;> rfl
def E2 (e:ℕ) (w:E):Bool :=
 beq (land e w.s0) 0||beq (land e w.a0) 0
def w7 (e:ℕ) (w:E):ℕ:=if beq (land e w.s0) 0 then (if beq (land e w.a0) 0 then w.s1 else w.a0) else w.s0
def m8 (e:ℕ):List E->ℕ
 | []=>0
 | w::tl=>w7 e w|||m8 e tl
lemma Q4 (e:ℕ) (l1 l2:List E) :
  m8 e (l1++l2)=m8 e l1|||m8 e l2:=by
 induction l1 with
 | nil=>simp [m8]
 | cons w tl ih=>simp [m8,ih,Nat.or_assoc]
lemma Ab (e:ℕ) (l:List E):m8 e l.reverse=m8 e l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,Q4,ih];simp [m8,Nat.or_comm]
lemma Lk (e:ℕ) (ws:List E) (r:ℕ) :
  (m8 e ws).testBit r=ws.any (fun w=>(w7 e w).testBit r):=by
 induction ws with
 | nil=>simp [m8]
 | cons w tl ih=>simp [m8,ih]
def n7 (e:ℕ) (ws:List E) (f:ℕ) (k:ℕ->Bool):Bool:=List.rec (motive:=fun _=>ℕ->Bool) k (fun w _ ih f=>Bool.rec (motive:=fun _=>Bool) (Bool.rec false (ih (lor f w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor f w.a0)) (ih (lor f w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws f
lemma R8 (e:ℕ) (ws:List E):∀ f k,
  n7 e ws f k=(ws.all (E2 e)&&k (f|||m8 e ws)):=by
 induction ws with
 | nil=>intro f k;simp [n7,m8]
 | cons w tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (n7 e tl (lor f w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (n7 e tl (lor f w.a0) k) (n7 e tl (lor f w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [d7,ih,all_cons,E2,w7,m8,i0,Nat.or_assoc]
  cases beq (land e w.s0) 0 <;> cases beq (land e w.a0) 0 <;> simp
def p4 (e:ℕ) (ws:List E):Bool:=v4 ws 0 0 fun _ d=>let once:=xor e d;n7 once ws 0 fun cov=>beq cov e
lemma R9 (e:ℕ) (ws:List E) :
  p4 e ws=(ws.all (E2 (e^^^g0 ws))&&beq (m8 (e^^^g0 ws) ws) e):=by
 unfold p4;rw [A7,R8];simp [q5]
def z7 (f e j k h i:ℕ):Bool:=let o0:=lor e j;Bool.rec (Bool.rec (let o1:=lor e k;Bool.rec (beq (lor o1 i) f) true (beq (lor o1 h) f)) true (beq (lor o0 i) f)) true (beq (lor o0 h) f)
def g5 (f h e:List E):List E:=f.reverse++(h.reverse++e)
noncomputable def Ar (ws:c8) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=c8.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Lx (ws:c8):∀ s d k,Ar ws s d k=v4 (m7 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
noncomputable def As (ws:d9) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=d9.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Ly (ws:d9):∀ s d k,As ws s d k=v4 (n6 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl ih=>intro s d k;exact ih _ _ k
noncomputable def A9 (e:ℕ) (ws:c8) (f:ℕ) (k:ℕ->Bool):Bool:=c8.rec (motive:=fun _=>ℕ->Bool) k (fun w _ _ _ ih f=>Bool.rec (motive:=fun _=>Bool) (Bool.rec false (ih (lor f w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor f w.a0)) (ih (lor f w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws f
lemma Lv (e:ℕ) (ws:c8):∀ f k,A9 e ws f k=n7 e (m7 ws) f k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (A9 e tl (lor f w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (A9 e tl (lor f w.a0) k) (A9 e tl (lor f w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [ih];rfl
noncomputable def H3 (e:ℕ) (ws:d9) (f:ℕ) (k:ℕ->Bool):Bool:=d9.rec (motive:=fun _=>ℕ->Bool) k (fun w _ _ _ _ ih f=>Bool.rec (motive:=fun _=>Bool) (Bool.rec false (ih (lor f w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor f w.a0)) (ih (lor f w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws f
lemma Lw (e:ℕ) (ws:d9):∀ f k,H3 e ws f k=n7 e (n6 ws) f k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (H3 e tl (lor f w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (H3 e tl (lor f w.a0) k) (H3 e tl (lor f w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [ih];rfl
noncomputable def K2 (j m k l:ℕ) (e:E) (h i:List E) (f:c8):Bool :=
 v4 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 v4 i s1 d1 fun h7 d2 =>
 Ar f h7 d2 fun _ d3 =>
 let once:=xor j d3;
  let go (cov0:ℕ):Bool :=
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec false
     (n7 once h (lor cov0 e.s0) fun c1 =>
      n7 once i c1 fun c2 =>
      A9 once f c2 fun c3=>beq c3 j)
     (beq (land once e.a0) 0))
    (Bool.rec (motive:=fun _=>Bool)
     (n7 once h (lor cov0 e.a0) fun c1 =>
      n7 once i c1 fun c2 =>
      A9 once f c2 fun c3=>beq c3 j)
     (n7 once h (lor cov0 e.s1) fun c1 =>
      n7 once i c1 fun c2 =>
      A9 once f c2 fun c3=>beq c3 j)
     (beq (land once e.a0) 0))
    (beq (land once e.s0) 0)
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (go m) (beq (land once l) 0))
   (Bool.rec (go l) (go k) (beq (land once l) 0))
   (beq (land once m) 0)
lemma x9 (j:ℕ) (nw e:E) (h i:List E) (f:c8) :
  K2 j nw.s0 nw.s1 nw.a0 e h i f =
   p4 j (nw::e::g5 h i (m7 f)):=by
 unfold K2;rw [A7,A7,Lx,A7,R9];have k :
   ((((land nw.s1 e.s1|||(lor nw.s1 e.s1&&&f4 h)|||g0 h) |||
    ((lor nw.s1 e.s1|||f4 h)&&&f4 i)|||g0 i) |||
    (((lor nw.s1 e.s1|||f4 h)|||f4 i)&&&f4 (m7 f))|||g0 (m7 f))) =
   g0 (nw::e::g5 h i (m7 f)):=by
  simp only [g5,g0,f4,S0,L5,An,R5,h9,i0];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f4 h).testBit r <;>
  cases (g0 h).testBit r <;> cases (f4 i).testBit r <;> cases (g0 i).testBit r <;>
  cases (f4 (m7 f)).testBit r <;> cases (g0 (m7 f)).testBit r <;> rfl
 rw [show xor j _=j^^^g0 (nw::e::g5 h i (m7 f)) from congrArg (j^^^·) k]
 set once:=j^^^g0 (nw::e::g5 h i (m7 f))
 simp only [d7,Lv,R8,g5,all_cons,all_append,all_reverse,
  E2,w7,m8,Q4,Ab,i0,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 cases beq (land once e.s0) 0 <;> cases beq (land once e.a0) 0 <;>
 simp [Nat.or_assoc]
noncomputable def K1 (l i h f:ℕ) (j k:List E) (e:d9):Bool :=
 v4 j h 0 fun s1 d1 =>
 v4 k s1 d1 fun h7 d2 =>
 As e h7 d2 fun _ d3 =>
  let once:=xor l d3;
   let go (cov0:ℕ):Bool :=
    n7 once j cov0 fun c1 =>
    n7 once k c1 fun c2 =>
    H3 once e c2 fun c3=>beq c3 l
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec false (go i) (beq (land once f) 0))
    (Bool.rec (go f) (go h) (beq (land once f) 0))
    (beq (land once i) 0)
lemma K0 (i:ℕ) (nw:E) (f h:List E) (e:d9) :
  K1 i nw.s0 nw.s1 nw.a0 f h e =
   p4 i (nw::g5 f h (n6 e)):=by
 unfold K1;rw [A7,A7,Ly,A7,R9];have j :
   ((((0|||(nw.s1&&&f4 f)|||g0 f) |||
    ((nw.s1|||f4 f)&&&f4 h)|||g0 h) |||
    (((nw.s1|||f4 f)|||f4 h)&&&f4 (n6 e))|||g0 (n6 e))) =
   g0 (nw::g5 f h (n6 e)):=by
  simp only [g5,g0,f4,S0,L5,An,R5,h9,i0];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land,Nat.zero_testBit]
  cases nw.s1.testBit r <;> cases (f4 f).testBit r <;> cases (g0 f).testBit r <;>
  cases (f4 h).testBit r <;> cases (g0 h).testBit r <;>
  cases (f4 (n6 e)).testBit r <;> cases (g0 (n6 e)).testBit r <;> rfl
 rw [show xor i _=i^^^g0 (nw::g5 f h (n6 e)) from congrArg (i^^^·) j]
 set once:=i^^^g0 (nw::g5 f h (n6 e))
 simp only [d7,Lw,R8,g5,all_cons,all_append,all_reverse,
  E2,w7,m8,Q4,Ab,i0,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 simp [Nat.or_assoc]
def B3 (z:ℕ) (ws:List E):Bool:=List.rec (motive:=fun _=>Bool) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
theorem Pw (z:ℕ) (ws:List E):B3 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (B3 z xs) true (beq z x.tt)=_;rw [d7,ih,List.map_cons,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def r6 (e z:ℕ) (ws:List E):Bool:=Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec true false (B3 z ws)) false (beq z e)) false (beq z 0)
def m4 (z:ℕ) (ws:List E):Bool:=Bool.rec (motive:=fun _=>Bool) (Bool.rec true false (B3 z ws)) false (beq z 0)
def m6 (e z:ℕ) (ws:List E):Bool:=Bool.rec (motive:=fun _=>Bool) (Bool.rec true false (B3 z ws)) false (beq z e)
theorem Ai {e z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map E.tt) :
  r6 e z ws=true:=by
 unfold r6;simp only [d7,Pw];have b0:beq z 0=false:=by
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
theorem Jy {e z:ℕ} {ws:List E} (h:r6 e z ws=true) :
  m4 z ws=true:=by
 unfold r6 at h;unfold m4;simp only [d7] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:B3 z ws <;> simp_all
theorem Kh {e z:ℕ} {ws:List E} (h:r6 e z ws=true) :
  m6 e z ws=true:=by
 unfold r6 at h;unfold m6;simp only [d7] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:B3 z ws <;> simp_all
def i1 (xs e:List E) (k:List E->Bool):Bool:=List.rec (motive:=fun _=>List E->Bool) (fun e=>k e) (fun x _ ih e=>ih (x::e)) xs e
theorem j7 (xs:List E):∀ e k,i1 xs e k=k (xs.reverse++e):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro e k;change i1 xs (x::e) k=_;rw [ih];simp
def t6 (target:ℕ) (ws:List E):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (beq a.tt target) (fun _ _ _=>false) t) ws
theorem At (target:ℕ) (ws:List E):t6 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [t6];rfl
  | cons _ _=>simp [t6]
def t7 (nb:Bool) (target e:ℕ) (ws:List E):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt target)) (fun b t2 _=>List.rec (motive:=fun _=>Bool) (Bool.rec (beq (lor a.tt b.tt) target) true (beq (land a.tt b.tt) target)) (fun _ _ _=>false) t2) t) ws
def w8 (nb:Bool) (f target e:ℕ) (ws:List E):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt target)) (fun b t2 _=>List.rec (motive:=fun _=>Bool) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) target) true (beq (land a.tt nbw) target)) true (beq (lor na b.tt) target)) true (beq (land na b.tt) target)) true (beq aob e)) true (beq ab e)) nb) true (beq aob target)) true (beq ab target)) true (beq b.tt target)) true (beq a.tt target)) (fun c t3 _=>List.rec (motive:=fun _=>Bool) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) target) true (beq (lor (land b.tt c.tt) a.tt) target)) true (beq (land (lor a.tt c.tt) b.tt) target)) true (beq (lor (land a.tt c.tt) b.tt) target)) true (beq (land aob c.tt) target)) true (beq (lor ab c.tt) target)) true (beq (lor aob c.tt) target)) true (beq (land ab c.tt) target)) true (beq c.tt target)) true (beq b.tt target)) true (beq a.tt target)) (fun _ _ _=>false) t3) t2) t) ws
def g1 (ws:List E):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
theorem u7 (ws:List E):g1 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g1 _+1=_+1;rw [ih]
def i7 (e tt i j h f l:ℕ) (a b:E) (k:E->Bool):Bool:=Nat.rec (motive:=fun _=>Bool) false (fun tt _=>Nat.rec (motive:=fun _=>Bool) false (fun i _=>Nat.rec (motive:=fun _=>Bool) false (fun j _=>Nat.rec (motive:=fun _=>Bool) false (fun h _=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>Nat.rec (motive:=fun _=>Bool) false (fun l _=>Nat.rec (motive:=fun _=>Bool) false (fun x _=>Nat.rec (motive:=fun _=>Bool) false (fun y _=>Nat.rec (motive:=fun _=>Bool) false (fun zc _=>Nat.rec (motive:=fun _=>Bool) false (fun znc _=>k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩) (add (xor e zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add l 1)) (add f 1)) (add h 1)) (add j 1)) (add i 1)) (add tt 1)
def i8 (e tt i j h f l:ℕ) (a b:E) (k:E->Bool):Bool:=Nat.rec (motive:=fun _=>Bool) false (fun tt _=>Nat.rec (motive:=fun _=>Bool) false (fun i _=>Nat.rec (motive:=fun _=>Bool) false (fun j _=>Nat.rec (motive:=fun _=>Bool) false (fun h _=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>Nat.rec (motive:=fun _=>Bool) false (fun l _=>Nat.rec (motive:=fun _=>Bool) false (fun x _=>Nat.rec (motive:=fun _=>Bool) false (fun y _=>Nat.rec (motive:=fun _=>Bool) false (fun zc _=>Nat.rec (motive:=fun _=>Bool) false (fun znc _=>k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩) (add (xor e zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add l 1)) (add f 1)) (add h 1)) (add j 1)) (add i 1)) (add tt 1)
def T4 (j k e ls pz:ℕ) (f:Bool) (h:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (l i:List E):Bool :=
 let tt:=xor j a.tt;
 Bool.rec false
  (let pz0:=sub pz a.c;
   Bool.rec false
    (Bool.rec false
     (let baseZ0:=lor (lor (a4 l) (a4 i)) a.a0;
      Nat.rec (motive:=fun _=>Bool) false (fun tt _ =>
      Nat.rec (motive:=fun _=>Bool) false (fun zlo _ =>
      Nat.rec (motive:=fun _=>Bool) false (fun zhi _ =>
       i1 l i fun r =>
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
     (r6 j tt ws))
    (beq (land pz0 e) e))
  (z5 ls a.tt tt)
def B1 (j k i f ls pz:ℕ) (e:Bool) (h:ℕ->ℕ->List E->Bool) (ws:List E):List E->List E->Bool:=fun rem pre=>List.rec (motive:=fun _=>List E->Bool) (fun _=>false) (fun a post ih pre=>Bool.rec (ih (a::pre)) true (Bool.rec false (T4 j k i ls pz e h ws a pre post) (beq (lor f a.s1) k))) rem pre
noncomputable def G6 (o f e pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E) (a b:E) (l h:ℕ) (k n:List E) (i:m3) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;Bool.rec false (Bool.rec false (let za0:=xor zs1 zs0;i7 e tt zlo zhi zs0 zs1 za0 a b fun nw=>i1 n (D9 i) fun m=>i1 k m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pz0 _=>j nw.tt pz0 (nw::r)) (add pz0 1)) (m4 tt ws)) (beq (lor (lor l h) zs0) o)) (beq (land pz0 f) f)
noncomputable def G9 (k p f e pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E) (a b:E) (n h:ℕ) (l o:List E) (i:m3) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;Bool.rec false (Bool.rec false (let za0:=xor zs1 zs0;i8 e tt zlo zhi zs0 zs1 za0 a b fun nw=>i1 o (D9 i) fun m=>i1 l m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pz0 _=>j nw.tt pz0 (nw::r)) (add pz0 1)) (m6 k tt ws)) (beq (lor (lor n h) zs0) p)) (beq (land pz0 f) f)
noncomputable def H0 (k l h e ls pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E) (m:m3) (i:List E) (f:ℕ):Bool:=m3.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false) (fun a _ rest ih i f=>Bool.rec (ih (a::i) (lor f a.s0)) true (m3.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false) (fun b suf0 post ih2 mid pm0=>Bool.rec (Bool.rec (ih2 (b::mid) (lor pm0 b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (G9 k l h e pz j ws a b pm0 suf0 i mid post tt) (h8 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (G6 l h e pz j ws a b pm0 suf0 i mid post tt) (h8 ls a.tt b.tt tt))) rest [] f)) m i f
noncomputable def D7 (t q e f i sz pz:ℕ) (h:ℕ->ℕ->List E->Bool) (ws:List E)
  (n:Bool) (a b:E) (x s:ℕ) (u v:List E) (l:m3) (tt j o p:ℕ):Bool :=
 let zs1:=xor o p;
 let zs0:=land o zs1;
 let baseZ:=lor (lor x s) zs0;
  let mkC (k:E->List E->Bool):Bool :=
   Bool.rec false
    (let za0:=xor zs1 zs0;
     Bool.rec (motive:=fun _=>Bool)
      (i7 f tt o p zs0 zs1 za0 a b fun nw =>
       i1 v (D9 l) fun m=>i1 u m fun r=>k nw r)
      (i8 f tt o p zs0 zs1 za0 a b fun nw =>
       i1 v (D9 l) fun m=>i1 u m fun r=>k nw r)
      n)
    (Bool.rec (m4 tt ws) (m6 t tt ws) n)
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
noncomputable def L6 (l m e f h sz ls pz:ℕ) (k:ℕ->ℕ->List E->Bool) (ws:List E) (n:m3) (j:List E) (i:ℕ):Bool:=m3.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false) (fun a _ rest ih j i=>Bool.rec (ih (a::j) (lor i a.s0)) true (m3.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false) (fun b suf0 post ih2 mid pm0=>Bool.rec (Bool.rec (ih2 (b::mid) (lor pm0 b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;D7 l m e f h sz pz k ws true a b pm0 suf0 j mid post tt pz0 zlo zhi) (beq (land pz0 e) e)) (h8 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;D7 l m e f h sz pz k ws false a b pm0 suf0 j mid post tt pz0 zlo zhi) (beq (land pz0 e) e)) (h8 ls a.tt b.tt tt))) rest [] i)) n j i
noncomputable def w5 (ls:ℕ)
  (e f:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->e4->ℕ->Bool)
  (l2:e4):Bool :=
 let inFree (a:E) (pre:List E) (rem:e4) (pre1 pre0:ℕ):Bool :=
  e4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f a b pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (e a b pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt)))
   rem [] pre1 pre0
 let inLt (a:E) (pre:List E) (rem:e4) (pre1 pre0:ℕ):Bool :=
  e4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec (motive:=fun _=>Bool)
      (let tt:=lor a.tt b.tt;
       Bool.rec (f a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
      (Bool.rec (f a b pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt)) true (e a b pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt)))
      (beq b.tt ls)))
   rem [] pre1 pre0
 let inGt (a:E) (pre:List E) (rem:e4) (pre1 pre0:ℕ):Bool :=
  e4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f a b pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (let tt:=land a.tt b.tt;
        Bool.rec (e a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
       false (ble b.tt ls))
      (e a b pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt))
      (beq b.tt ls)))
   rem [] pre1 pre0
 let inLtNE (a:E) (pre:List E) (rem:e4) (pre1 pre0:ℕ):Bool :=
  e4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (f a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)))
   rem [] pre1 pre0
 let inGtNE (a:E) (pre:List E) (rem:e4) (pre1 pre0:ℕ):Bool :=
  e4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f a b pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (Bool.rec (motive:=fun _=>Bool)
      (let tt:=land a.tt b.tt;
       Bool.rec (e a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
      false (ble b.tt ls)))
   rem [] pre1 pre0
 Bool.rec (motive:=fun _=>Bool)
  (e4.rec (motive:=fun _=>Bool) false
   (fun a _ _ rest _ =>
    Bool.rec (motive:=fun _=>Bool)
     (e4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ rest ih pre pre1 pre0 =>
       Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (inGt a pre rest pre1 pre0) (inLt a pre rest pre1 pre0) (ble a.tt ls))
         (inFree a pre rest pre1 pre0)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (e4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ rest2 ih pre pre1 pre0 =>
        Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 pre rest2 pre1 pre0) (inLtNE a2 pre rest2 pre1 pre0) (ble a2.tt ls)))
       rest [a] a.s1 a.s0) true (inFree a [] rest 0 0))
     (beq a.tt ls))
   l2)
  (e4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ rest ih pre pre1 pre0 =>
    Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (inFree a pre rest pre1 pre0))
   l2 [] 0 0)
  (beq ls 0)
noncomputable def M0 (ls:ℕ)
  (e f:E->Bool->E->Bool->ℕ->ℕ->List E->List E->c8->ℕ->Bool)
  (l1:c8):Bool :=
 let inFree (a:E) (ka:Bool) (pre:List E) (rem:c8) (pre1:ℕ):Bool :=
  c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (f a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (e a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
   rem [] pre1
 let inLt (a:E) (ka:Bool) (pre:List E) (rem:c8) (pre1:ℕ):Bool :=
  c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (Bool.rec (motive:=fun _=>Bool)
      (let tt:=lor a.tt b.tt;
       Bool.rec (f a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      (Bool.rec (f a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt)) true (e a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
      (beq b.tt ls)))
   rem [] pre1
 let inGt (a:E) (ka:Bool) (pre:List E) (rem:c8) (pre1:ℕ):Bool :=
  c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (f a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (let tt:=land a.tt b.tt;
        Bool.rec (e a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
       false (ble b.tt ls))
      (e a ka b kb pm1 suf1 pre mid post (land a.tt b.tt))
      (beq b.tt ls)))
   rem [] pre1
 let inLtNE (a:E) (ka:Bool) (pre:List E) (rem:c8) (pre1:ℕ):Bool :=
  c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (f a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls)))
   rem [] pre1
 let inGtNE (a:E) (ka:Bool) (pre:List E) (rem:c8) (pre1:ℕ):Bool :=
  c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (f a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec (motive:=fun _=>Bool)
      (let tt:=land a.tt b.tt;
       Bool.rec (e a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      false (ble b.tt ls)))
   rem [] pre1
 Bool.rec (motive:=fun _=>Bool)
  (c8.rec (motive:=fun _=>Bool) false
   (fun a ka _ rest _ =>
    Bool.rec (motive:=fun _=>Bool)
     (c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
      (fun a ka _ rest ih pre pre1 =>
       Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (inGt a ka pre rest pre1) (inLt a ka pre rest pre1) (ble a.tt ls))
         (inFree a ka pre rest pre1)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
       (fun a2 ka2 _ rest2 ih pre pre1 =>
        Bool.rec (ih (a2::pre) (lor pre1 a2.s1)) true (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 ka2 pre rest2 pre1) (inLtNE a2 ka2 pre rest2 pre1) (ble a2.tt ls)))
       rest [a] a.s1) true (inFree a ka [] rest 0))
     (beq a.tt ls))
   l1)
  (c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun a ka _ rest ih pre pre1 =>
    Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (inFree a ka pre rest pre1))
   l1 [] 0)
  (beq ls 0)
noncomputable def M1 (ls:ℕ)
  (e f:E->Bool->E->Bool->ℕ->ℕ->ℕ->ℕ->List E->List E->d9->ℕ->Bool)
  (l2:d9):Bool :=
 let inFree (a:E) (ka:Bool) (pre:List E) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b kb suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f a ka b kb pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (e a ka b kb pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt)))
   rem [] pre1 pre0
 let inLt (a:E) (ka:Bool) (pre:List E) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b kb suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec (motive:=fun _=>Bool)
      (let tt:=lor a.tt b.tt;
       Bool.rec (f a ka b kb pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
      (Bool.rec (f a ka b kb pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt)) true (e a ka b kb pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt)))
      (beq b.tt ls)))
   rem [] pre1 pre0
 let inGt (a:E) (ka:Bool) (pre:List E) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b kb suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f a ka b kb pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (let tt:=land a.tt b.tt;
        Bool.rec (e a ka b kb pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
       false (ble b.tt ls))
      (e a ka b kb pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt))
      (beq b.tt ls)))
   rem [] pre1 pre0
 let inLtNE (a:E) (ka:Bool) (pre:List E) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b kb suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (f a ka b kb pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)))
   rem [] pre1 pre0
 let inGtNE (a:E) (ka:Bool) (pre:List E) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b kb suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f a ka b kb pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (Bool.rec (motive:=fun _=>Bool)
      (let tt:=land a.tt b.tt;
       Bool.rec (e a ka b kb pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
      false (ble b.tt ls)))
   rem [] pre1 pre0
 Bool.rec (motive:=fun _=>Bool)
  (d9.rec (motive:=fun _=>Bool) false
   (fun a ka _ _ rest _ =>
    Bool.rec (motive:=fun _=>Bool)
     (d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a ka _ _ rest ih pre pre1 pre0 =>
       Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (inGt a ka pre rest pre1 pre0) (inLt a ka pre rest pre1 pre0) (ble a.tt ls))
         (inFree a ka pre rest pre1 pre0)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 ka2 _ _ rest2 ih pre pre1 pre0 =>
        Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 ka2 pre rest2 pre1 pre0) (inLtNE a2 ka2 pre rest2 pre1 pre0) (ble a2.tt ls)))
       rest [a] a.s1 a.s0) true (inFree a ka [] rest 0 0))
     (beq a.tt ls))
   l2)
  (d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a ka _ _ rest ih pre pre1 pre0 =>
    Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (inFree a ka pre rest pre1 pre0))
   l2 [] 0 0)
  (beq ls 0)
noncomputable def H2 (e:ℕ) (i:ℕ->ℕ->List E->Bool) (ws:List E) (a b:E) (j k:List E) (h:c8) (tt f:ℕ):Bool:=Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;let za0:=xor zs1 zs0;i7 e tt zlo zhi zs0 zs1 za0 a b fun nw=>i1 k (m7 h) fun m=>i1 j m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>i nw.tt f (nw::r)) (add f 1)) (m4 tt ws)
noncomputable def H6 (j e:ℕ) (i:ℕ->ℕ->List E->Bool) (ws:List E) (a b:E) (k l:List E) (h:c8) (tt f:ℕ):Bool:=Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;let za0:=xor zs1 zs0;i8 e tt zlo zhi zs0 zs1 za0 a b fun nw=>i1 l (m7 h) fun m=>i1 k m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>i nw.tt f (nw::r)) (add f 1)) (m6 j tt ws)
noncomputable def A8 (q h f:ℕ) (l:ℕ->ℕ->List E->Bool) (ws:List E) (a b e:E) (i:ℕ) (o p:List E) (j:c8) (tt t n s k:ℕ):Bool:=let pzk:=sub t e.c;Bool.rec false (let zs0:=land n k;let za0:=xor k zs0;Bool.rec false (Bool.rec false (Bool.rec false (i7 f tt n s zs0 k za0 a b fun nw=>i1 p (m7 j) fun m=>i1 o m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzk _=>l nw.tt pzk (nw::e::r)) (add pzk 1)) (m4 tt ws)) (K2 q zs0 k za0 e o p j)) (z7 q i zs0 za0 e.s0 e.a0)) (beq (land pzk h) h)
noncomputable def B0 (n s h f:ℕ) (l:ℕ->ℕ->List E->Bool) (ws:List E) (a b e:E) (i:ℕ) (p q:List E) (j:c8) (tt u o t k:ℕ):Bool:=let pzk:=sub u e.c;Bool.rec false (let zs0:=land o k;let za0:=xor k zs0;Bool.rec false (Bool.rec false (Bool.rec false (i8 f tt o t zs0 k za0 a b fun nw=>i1 q (m7 j) fun m=>i1 p m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzk _=>l nw.tt pzk (nw::e::r)) (add pzk 1)) (m6 n tt ws)) (K2 s zs0 k za0 e p q j)) (z7 s i zs0 za0 e.s0 e.a0)) (beq (land pzk h) h)
noncomputable def R4 (l f e:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E) (a b:E) (p q:List E) (i:c8) (tt o k n h:ℕ):Bool:=let pzab:=sub (sub o a.c) b.c;Bool.rec false (let zs0:=land k h;Bool.rec false (Bool.rec false (let za0:=xor h zs0;i7 e tt k n zs0 h za0 a b fun nw=>i1 q (m7 i) fun m=>i1 p m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzab _=>j nw.tt pzab (nw::a::b::r)) (add pzab 1)) (m4 tt ws)) (beq (lor l zs0) l)) (beq (land pzab f) f)
noncomputable def R7 (k n f e:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E) (a b:E) (q s:List E) (i:c8) (tt p l o h:ℕ):Bool:=let pzab:=sub (sub p a.c) b.c;Bool.rec false (let zs0:=land l h;Bool.rec false (Bool.rec false (let za0:=xor h zs0;i8 e tt l o zs0 h za0 a b fun nw=>i1 s (m7 i) fun m=>i1 q m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzab _=>j nw.tt pzab (nw::a::b::r)) (add pzab 1)) (m6 k tt ws)) (beq (lor n zs0) n)) (beq (land pzab f) f)
noncomputable def G2 (n f e pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E) (a b:E) (l h:ℕ) (k m:List E) (i:c8) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (H2 e j ws a b k m i tt pz0) (beq (lor (lor l h) (xor (land a.lo b.lo) (land a.hi b.hi))) n)) (beq (land pz0 f) f)
noncomputable def G4 (k o f e pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E) (a b:E) (m h:ℕ) (l n:List E) (i:c8) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (H6 k e j ws a b l n i tt pz0) (beq (lor (lor m h) (xor (lor a.lo b.lo) (lor a.hi b.hi))) o)) (beq (land pz0 f) f)
noncomputable def v7 (k f e pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E) (a b h:E) (o l:ℕ) (m n:List E) (i:c8) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let other1:=lor o l;let baseZ:=lor other1 zs1;Bool.rec (motive:=fun _=>Bool) (Bool.rec false (A8 k f e j ws a b h other1 m n i tt pz0 zlo zhi zs1) (beq (lor baseZ h.s1) k)) true (Bool.rec false (H2 e j ws a b m n i tt pz0) (beq baseZ k))) (beq (land pz0 f) f)
noncomputable def v8 (k l f e pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E) (a b h:E) (p m:ℕ) (n o:List E) (i:c8) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let other1:=lor p m;let baseZ:=lor other1 zs1;Bool.rec (motive:=fun _=>Bool) (Bool.rec false (B0 k l f e j ws a b h other1 n o i tt pz0 zlo zhi zs1) (beq (lor baseZ h.s1) l)) true (Bool.rec false (H6 k e j ws a b n o i tt pz0) (beq baseZ l))) (beq (land pz0 f) f)
noncomputable def o8 (k f e pz:ℕ) (j:Bool) (i:ℕ->ℕ->List E->Bool) (ws:List E) (a:E) (ka:Bool) (b:E) (kb:Bool) (o n:ℕ) (l m:List E) (h:c8) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let other1:=lor o n;let baseZ:=lor other1 zs1;Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec false (R4 k f e i ws a b l m h tt pz0 zlo zhi zs1) j) true (Bool.rec false (Bool.rec false (A8 k f e i ws a b b other1 l m h tt pz0 zlo zhi zs1) (beq (lor baseZ b.s1) k)) kb)) true (Bool.rec false (Bool.rec false (A8 k f e i ws a b a other1 l m h tt pz0 zlo zhi zs1) (beq (lor baseZ a.s1) k)) ka)) true (Bool.rec false (H2 e i ws a b l m h tt pz0) (beq baseZ k))) (beq (land pz0 f) f)
noncomputable def o9 (j l f e pz:ℕ) (k:Bool) (i:ℕ->ℕ->List E->Bool) (ws:List E) (a:E) (ka:Bool) (b:E) (kb:Bool) (p o:ℕ) (m n:List E) (h:c8) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let other1:=lor p o;let baseZ:=lor other1 zs1;Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec false (R7 j l f e i ws a b m n h tt pz0 zlo zhi zs1) k) true (Bool.rec false (Bool.rec false (B0 j l f e i ws a b b other1 m n h tt pz0 zlo zhi zs1) (beq (lor baseZ b.s1) l)) kb)) true (Bool.rec false (Bool.rec false (B0 j l f e i ws a b a other1 m n h tt pz0 zlo zhi zs1) (beq (lor baseZ a.s1) l)) ka)) true (Bool.rec false (H6 j e i ws a b m n h tt pz0) (beq baseZ l))) (beq (land pz0 f) f)
noncomputable def S1 (i j f e ls pz:ℕ) (h:ℕ->ℕ->List E->Bool) (ws:List E) (l1:c8):Bool :=
 let doA (a:E) (ka:Bool) (b:E) (kb:Bool) (pm1 suf1:ℕ) (pre mid:List E) (post:c8) (tt:ℕ):Bool :=
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (G2 j f e pz h ws a b pm1 suf1 pre mid post tt)
    (v7 j f e pz h ws a b b pm1 suf1 pre mid post tt)
    kb)
   (Bool.rec (motive:=fun _=>Bool)
    (v7 j f e pz h ws a b a pm1 suf1 pre mid post tt)
    (o8 j f e pz false h ws a true b true pm1 suf1 pre mid post tt)
    kb)
   ka
 let doO (a:E) (ka:Bool) (b:E) (kb:Bool) (pm1 suf1:ℕ) (pre mid:List E) (post:c8) (tt:ℕ):Bool :=
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (G4 i j f e pz h ws a b pm1 suf1 pre mid post tt)
    (v8 i j f e pz h ws a b b pm1 suf1 pre mid post tt)
    kb)
   (Bool.rec (motive:=fun _=>Bool)
    (v8 i j f e pz h ws a b a pm1 suf1 pre mid post tt)
    (o9 i j f e pz false h ws a true b true pm1 suf1 pre mid post tt)
    kb)
   ka
 let inFree (a:E) (ka:Bool) (pre:List E) (rem:c8) (pre1:ℕ):Bool :=
  c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true
      (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt)))
     true
     (doA a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
   rem [] pre1
 let inLt (a:E) (ka:Bool) (pre:List E) (rem:c8) (pre1:ℕ):Bool :=
  c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (Bool.rec (motive:=fun _=>Bool)
      (let tt:=lor a.tt b.tt;
       Bool.rec (doO a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      (Bool.rec (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt)) true (doA a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
      (beq b.tt ls)))
   rem [] pre1
 let inGt (a:E) (ka:Bool) (pre:List E) (rem:c8) (pre1:ℕ):Bool :=
  c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (let tt:=land a.tt b.tt;
        Bool.rec (doA a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
       false (ble b.tt ls))
      (doA a ka b kb pm1 suf1 pre mid post (land a.tt b.tt))
      (beq b.tt ls)))
   rem [] pre1
 let inLtNE (a:E) (ka:Bool) (pre:List E) (rem:c8) (pre1:ℕ):Bool :=
  c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (doO a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls)))
   rem [] pre1
 let inGtNE (a:E) (ka:Bool) (pre:List E) (rem:c8) (pre1:ℕ):Bool :=
  c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec (motive:=fun _=>Bool)
      (let tt:=land a.tt b.tt;
       Bool.rec (doA a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      false (ble b.tt ls)))
   rem [] pre1
 Bool.rec (motive:=fun _=>Bool)
  (c8.rec (motive:=fun _=>Bool) false
   (fun a ka _ rest _ =>
    Bool.rec (motive:=fun _=>Bool)
     (c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
      (fun a ka _ rest ih pre pre1 =>
       Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (inGt a ka pre rest pre1) (inLt a ka pre rest pre1) (ble a.tt ls))
         (inFree a ka pre rest pre1)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
       (fun a2 ka2 _ rest2 ih pre pre1 =>
        Bool.rec (ih (a2::pre) (lor pre1 a2.s1)) true (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 ka2 pre rest2 pre1) (inLtNE a2 ka2 pre rest2 pre1) (ble a2.tt ls)))
       rest [a] a.s1) true (inFree a ka [] rest 0))
     (beq a.tt ls))
   l1)
  (c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun a ka _ rest ih pre pre1 =>
    Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (inFree a ka pre rest pre1))
   l1 [] 0)
  (beq ls 0)
noncomputable def Mb (i j f e ls pz:ℕ) (h:ℕ->ℕ->List E->Bool) (ws:List E) (l1:c8):Bool :=
 let doA:=o8 j f e pz true h ws;
 let doO:=o9 i j f e pz true h ws;
 let inFree (a:E) (ka:Bool) (pre:List E) (rem:c8) (pre1:ℕ):Bool :=
  c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (doA a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
   rem [] pre1
 let inLt (a:E) (ka:Bool) (pre:List E) (rem:c8) (pre1:ℕ):Bool :=
  c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (Bool.rec (motive:=fun _=>Bool)
      (let tt:=lor a.tt b.tt;
       Bool.rec (doO a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      (Bool.rec (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt)) true (doA a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
      (beq b.tt ls)))
   rem [] pre1
 let inGt (a:E) (ka:Bool) (pre:List E) (rem:c8) (pre1:ℕ):Bool :=
  c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (let tt:=land a.tt b.tt;
        Bool.rec (doA a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
       false (ble b.tt ls))
      (doA a ka b kb pm1 suf1 pre mid post (land a.tt b.tt))
      (beq b.tt ls)))
   rem [] pre1
 let inLtNE (a:E) (ka:Bool) (pre:List E) (rem:c8) (pre1:ℕ):Bool :=
  c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (doO a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls)))
   rem [] pre1
 let inGtNE (a:E) (ka:Bool) (pre:List E) (rem:c8) (pre1:ℕ):Bool :=
  c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec (motive:=fun _=>Bool)
      (let tt:=land a.tt b.tt;
       Bool.rec (doA a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      false (ble b.tt ls)))
   rem [] pre1
 Bool.rec (motive:=fun _=>Bool)
  (c8.rec (motive:=fun _=>Bool) false
   (fun a ka _ rest _ =>
    Bool.rec (motive:=fun _=>Bool)
     (c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
      (fun a ka _ rest ih pre pre1 =>
       Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (inGt a ka pre rest pre1) (inLt a ka pre rest pre1) (ble a.tt ls))
         (inFree a ka pre rest pre1)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
       (fun a2 ka2 _ rest2 ih pre pre1 =>
        Bool.rec (ih (a2::pre) (lor pre1 a2.s1)) true (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 ka2 pre rest2 pre1) (inLtNE a2 ka2 pre rest2 pre1) (ble a2.tt ls)))
       rest [a] a.s1) true (inFree a ka [] rest 0))
     (beq a.tt ls))
   l1)
  (c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun a ka _ rest ih pre pre1 =>
    Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (inFree a ka pre rest pre1))
   l1 [] 0)
  (beq ls 0)
noncomputable def E4 (j k f e h ls pz:ℕ) (i:ℕ->ℕ->List E->Bool) (ws:List E) (l1:c8):Bool:=Bool.rec (motive:=fun _=>Bool) (S1 j k f e ls pz i ws l1) (Mb j k f e ls pz i ws l1) (beq h k)
noncomputable def S3 (l f:ℕ) (n:ℕ->ℕ->List E->Bool) (ws:List E) (a b:E) (e:ℕ) (o p:List E) (h:d9) (tt k q s j i:ℕ):Bool:=let za0:=xor j i;Bool.rec false (Bool.rec false (Bool.rec false (i7 f tt q s i j za0 a b fun nw=>i1 p (n6 h) fun m=>i1 o m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun k _=>n nw.tt k (nw::r)) (add k 1)) (m4 tt ws)) (K1 l i j za0 o p h)) (Bool.rec (beq (lor e za0) l) true (beq (lor e i) l))
noncomputable def S4 (o l f:ℕ) (n:ℕ->ℕ->List E->Bool) (ws:List E) (a b:E) (e:ℕ) (p q:List E) (h:d9) (tt k s t j i:ℕ):Bool:=let za0:=xor j i;Bool.rec false (Bool.rec false (Bool.rec false (i8 f tt s t i j za0 a b fun nw=>i1 q (n6 h) fun m=>i1 p m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun k _=>n nw.tt k (nw::r)) (add k 1)) (m6 o tt ws)) (K1 l i j za0 p q h)) (Bool.rec (beq (lor e za0) l) true (beq (lor e i) l))
noncomputable def D3 (h e:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E) (a b f:E) (q s:List E) (i:d9) (tt p n o k l:ℕ):Bool:=let pzk:=sub p f.c;Bool.rec false (Bool.rec false (let za0:=xor k l;i7 e tt n o l k za0 a b fun nw=>i1 s (n6 i) fun m=>i1 q m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzk _=>j nw.tt pzk (nw::f::r)) (add pzk 1)) (m4 tt ws)) (beq (land pzk h) h)
noncomputable def D5 (k h e:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E) (a b f:E) (s t:List E) (i:d9) (tt q o p l n:ℕ):Bool:=let pzk:=sub q f.c;Bool.rec false (Bool.rec false (let za0:=xor l n;i8 e tt o p n l za0 a b fun nw=>i1 t (n6 i) fun m=>i1 s m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzk _=>j nw.tt pzk (nw::f::r)) (add pzk 1)) (m6 k tt ws)) (beq (land pzk h) h)
noncomputable def Q3 (j f e:ℕ) (i:ℕ->ℕ->List E->Bool) (ws:List E) (a:E) (ka:Bool) (b:E) (kb:Bool) (p n q o:ℕ) (l m:List E) (h:d9) (tt k:ℕ):Bool:=let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;let other1:=lor p n;Bool.rec (motive:=fun _=>Bool) (Bool.rec false (let base0:=lor (lor q o) zs0;Bool.rec (motive:=fun _=>Bool) (Bool.rec false (Bool.rec false (D3 f e i ws a b b l m h tt k zlo zhi zs1 zs0) (beq (lor base0 b.s0) j)) kb) true (Bool.rec false (Bool.rec false (D3 f e i ws a b a l m h tt k zlo zhi zs1 zs0) (beq (lor base0 a.s0) j)) ka)) (Bool.rec kb true ka)) true (Bool.rec false (S3 j e i ws a b other1 l m h tt k zlo zhi zs1 zs0) (beq (lor other1 zs1) j))
noncomputable def Q7 (j k f e:ℕ) (i:ℕ->ℕ->List E->Bool) (ws:List E) (a:E) (ka:Bool) (b:E) (kb:Bool) (q o r p:ℕ) (m n:List E) (h:d9) (tt l:ℕ):Bool:=let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;let other1:=lor q o;Bool.rec (motive:=fun _=>Bool) (Bool.rec false (let base0:=lor (lor r p) zs0;Bool.rec (motive:=fun _=>Bool) (Bool.rec false (Bool.rec false (D5 j f e i ws a b b m n h tt l zlo zhi zs1 zs0) (beq (lor base0 b.s0) k)) kb) true (Bool.rec false (Bool.rec false (D5 j f e i ws a b a m n h tt l zlo zhi zs1 zs0) (beq (lor base0 a.s0) k)) ka)) (Bool.rec kb true ka)) true (Bool.rec false (S4 j k e i ws a b other1 m n h tt l zlo zhi zs1 zs0) (beq (lor other1 zs1) k))
noncomputable def q9 (p e f pz:ℕ) (k:ℕ->ℕ->List E->Bool) (ws:List E) (a:E) (ka:Bool) (b:E) (kb:Bool) (m h n i:ℕ) (l o:List E) (j:d9) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Q3 p e f k ws a ka b kb m h n i l o j tt pz0) (beq (land pz0 e) e)
noncomputable def q1 (l q e f pz:ℕ) (k:ℕ->ℕ->List E->Bool) (ws:List E) (a:E) (ka:Bool) (b:E) (kb:Bool) (n h o i:ℕ) (m p:List E) (j:d9) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Q7 l q e f k ws a ka b kb n h o i m p j tt pz0) (beq (land pz0 e) e)
noncomputable def T8 (i j f e ls pz:ℕ) (h:ℕ->ℕ->List E->Bool) (ws:List E) (l2:d9):Bool :=
 let inFree (a:E) (ka:Bool) (pre:List E) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b kb suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (q1 i j f e pz h ws a ka b kb pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (q9 j f e pz h ws a ka b kb pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt)))
   rem [] pre1 pre0
 let inLt (a:E) (ka:Bool) (pre:List E) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b kb suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec (motive:=fun _=>Bool)
      (let tt:=lor a.tt b.tt;
       Bool.rec (q1 i j f e pz h ws a ka b kb pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
      (Bool.rec (q1 i j f e pz h ws a ka b kb pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt)) true (q9 j f e pz h ws a ka b kb pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt)))
      (beq b.tt ls)))
   rem [] pre1 pre0
 let inGt (a:E) (ka:Bool) (pre:List E) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b kb suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (q1 i j f e pz h ws a ka b kb pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (let tt:=land a.tt b.tt;
        Bool.rec (q9 j f e pz h ws a ka b kb pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
       false (ble b.tt ls))
      (q9 j f e pz h ws a ka b kb pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt))
      (beq b.tt ls)))
   rem [] pre1 pre0
 let inLtNE (a:E) (ka:Bool) (pre:List E) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b kb suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (q1 i j f e pz h ws a ka b kb pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)))
   rem [] pre1 pre0
 let inGtNE (a:E) (ka:Bool) (pre:List E) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b kb suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (q1 i j f e pz h ws a ka b kb pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (Bool.rec (motive:=fun _=>Bool)
      (let tt:=land a.tt b.tt;
       Bool.rec (q9 j f e pz h ws a ka b kb pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
      false (ble b.tt ls)))
   rem [] pre1 pre0
 Bool.rec (motive:=fun _=>Bool)
  (d9.rec (motive:=fun _=>Bool) false
   (fun a ka _ _ rest _ =>
    Bool.rec (motive:=fun _=>Bool)
     (d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a ka _ _ rest ih pre pre1 pre0 =>
       Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (inGt a ka pre rest pre1 pre0) (inLt a ka pre rest pre1 pre0) (ble a.tt ls))
         (inFree a ka pre rest pre1 pre0)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 ka2 _ _ rest2 ih pre pre1 pre0 =>
        Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 ka2 pre rest2 pre1 pre0) (inLtNE a2 ka2 pre rest2 pre1 pre0) (ble a2.tt ls)))
       rest [a] a.s1 a.s0) true (inFree a ka [] rest 0 0))
     (beq a.tt ls))
   l2)
  (d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a ka _ _ rest ih pre pre1 pre0 =>
    Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (inFree a ka pre rest pre1 pre0))
   l2 [] 0 0)
  (beq ls 0)
noncomputable def I0 (l j e f ls pz:ℕ) (i:Bool) (h:ℕ->ℕ->List E->Bool) (ws:List E) (l2:e4):Bool :=
 let bOneG (isOr:Bool) (a b:E) (pm1 suf1:ℕ) (pre mid:List E) (post:e4) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let baseZ:=lor (lor pm1 suf1) zs1;
   let mkC (k:E->List E->Bool):Bool :=
    Bool.rec false
     (let zs0:=land zlo zs1;
      let za0:=xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool)
        (i7 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
         i1 mid (q4 post) fun m=>i1 pre m fun r=>k nw r)
        (i8 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
         i1 mid (q4 post) fun m=>i1 pre m fun r=>k nw r)
        isOr)
     (Bool.rec (m4 tt ws) (m6 l tt ws) isOr)
   Bool.rec (Bool.rec (Bool.rec (let pzab:=sub (sub pz0 a.c) b.c;
     Bool.rec false
      (mkC fun nw r =>
       Bool.rec (motive:=fun _=>Bool)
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
 let doAnd (a b:E) (pm1 suf1 _ _:ℕ) (pre mid:List E) (post:e4) (tt:ℕ):Bool :=
  let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 let doOr (a b:E) (pm1 suf1 _ _:ℕ) (pre mid:List E) (post:e4) (tt:ℕ):Bool :=
  let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 w5 ls doAnd doOr l2
noncomputable def M2 (i target j h e nk:ℕ) (f:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool:=let sz:=g1 ws;let maxNext:=succ nk;Bool.rec (Bool.rec false (N0 ws fun wsCut0 l0=>Bool.rec false (Bool.rec (motive:=fun _=>Bool) (L6 i j h e maxNext sz ls pz f ws l0 [] 0) (H0 i j h e ls pz f ws l0 [] 0) (beq sz (succ maxNext))) (beq wsCut0 j)) (ble sz (succ maxNext))) true (t6 target ws)
noncomputable def M8 (h target k e f nk:ℕ) (i j:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool:=let sz:=g1 ws;let maxNext:=succ nk;Bool.rec (Bool.rec false (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bj ws fun wsCut0 l2=>Bool.rec (B1 h k e wsCut0 ls pz true i ws ws []) true (I0 h k e f ls pz (beq (succ (succ sz)) maxNext) j ws l2)) (Bh pz e ws fun wsCut0 l1k=>Bool.rec (B1 h k e wsCut0 ls pz true i ws ws []) true (E4 h k e f wsCut0 ls pz j ws l1k)) (beq (succ sz) maxNext)) (Bg pz e ws fun wsCut0 l2k=>Bool.rec (B1 h k e wsCut0 ls pz false i ws ws []) true (T8 h k e f ls pz j ws l2k)) (beq sz maxNext)) (N0 ws fun wsCut0 l0=>Bool.rec false (H0 h k e f ls pz i ws l0 [] 0) (beq wsCut0 k)) (beq sz (succ maxNext))) (ble sz (succ maxNext))) true (t6 target ws)
noncomputable def u4 (h target e i f:ℕ):ℕ->(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool):=let laneOnes:=shiftRight f 5;Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool)) (fun _ _ ws=>t6 target ws,fun _ _ ws=>t6 target ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool)) (fun _ _ ws=>t7 false target e ws,fun _ _ ws=>t7 true target e ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool)) (fun _ _ ws=>w8 false h target e ws,fun _ _ ws=>w8 true h target e ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool)) (fun ih0 ih1=>(M2 h target i f laneOnes (succ (succ k2)) ih0,M8 h target i f laneOnes (succ (succ k2)) ih0 ih1)) ih) k1) k)
noncomputable def j4 (h target e i f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List E):Bool:=if nb then (u4 h target e i f k).2 ls pz ws else (u4 h target e i f k).1 ls pz ws
theorem K8 (h target f i e k:ℕ) :
  u4 h target f i e (k+3) =
   (M2 h target i e (shiftRight e 5) (k+2)
    (u4 h target f i e (k+2)).1,
    M8 h target i e (shiftRight e 5) (k+2)
    (u4 h target f i e (k+2)).1
    (u4 h target f i e (k+2)).2):=by
 rfl
def z4 (h:ℕ) (e f:Bool) (ls pz:ℕ) (c:List E):List g8:=if e then (if beq (b8 false c) h then [⟨ls,pz,c⟩] else []) else if f then (if p4 h c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def j3 (l i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb j:ℕ) (r k:List E) (h:Bool):List g8 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !h8 ls a.tt b.tt tt then [] else
 let pz0:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land pz0 f) f then [] else
 if !(if h then m6 l tt ws else m4 tt ws) then [] else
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
 let other:=lor j (b8 d k)
 let baseZ:=lor other (if d then zs1 else zs0)
 (if ble (sub sz 1) e&&beq baseZ i &&
   (!(d&&beq sz e)||(beq (lor other zs0) i||beq (lor other za0) i))
  then z4 i false (d&&beq sz e) tt pz0 (nw::r) else []) ++
 (let pza:=sub pz0 a.c
  if ble sz e&&beq (land pza f) f &&
   ((d&&beq sz e)||beq (lor baseZ sa) i) &&
   (!(d&&beq (succ sz) e)||z7 i other zs0 za0 a.s0 a.a0)
  then z4 i (d&&beq sz e) (d&&beq (succ sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=sub pz0 b.c
  if ble sz e&&beq (land pzb f) f &&
   ((d&&beq sz e)||beq (lor baseZ sb) i) &&
   (!(d&&beq (succ sz) e)||z7 i other zs0 za0 b.s0 b.a0)
  then z4 i (d&&beq sz e) (d&&beq (succ sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=sub (sub pz0 a.c) b.c
  if ble (succ sz) e&&beq (land pzab f) f
  then z4 i (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt pzab (nw::a::b::r) else [])
def j5 (h i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (j:List E) :
  List E->List E->ℕ->List g8
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=e0 d b
  let r:=g5 j mid post
  j3 h i f d e sz ls pz ws a b sa sb pmCut r post false ++
  j3 h i f d e sz ls pz ws a b sa sb pmCut r post true ++
  j5 h i f d e sz ls pz ws a sa j post (b::mid) (lor pmCut sb)
def i3 (h i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List g8
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=e0 d a
  j5 h i f d e sz ls pz ws a sa pre rest [] preCut ++
  i3 h i f d e sz ls pz ws rest (a::pre) (lor preCut sa)
def D6 (i j e:ℕ) (f sz ls pz:ℕ) (ws:List E) (a:E) (h:ℕ) (r k:List E):List g8 :=
 let tt:=xor i a.tt
 if !z5 ls a.tt tt then [] else
 let pz0:=sub pz a.c
 if !beq (land pz0 e) e then [] else
 if !r6 i tt ws then [] else
 let zlo:=xor j a.lo
 let zhi:=xor j a.hi
 let nw:E:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor h (b8 false k)) a.a0
 (if ble sz f&&beq baseZ0 j then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=sub pz0 a.c
  if ble (succ sz) f&&beq (land pza e) e&&beq (lor baseZ0 a.s0) j
  then [⟨tt,pza,nw::a::r⟩] else [])
def t8 (h i f:ℕ) (e sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List g8
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  D6 h i f e sz ls pz ws a preCut0 (pre.reverse++post) post ++
  t8 h i f e sz ls pz ws post (a::pre) (lor preCut0 a.s0)
def m2 (f h e nk:ℕ) (p:Bool×g8):List (Bool×g8) :=
 let sz:=g1 p.2.ws
 let maxNext:=succ nk
 if !p.1||beq sz (succ maxNext) then
  if beq (b8 false p.2.ws) h then
   (i3 f h e false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i3 f h e true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (t8 f h e maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma k3 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma k4 (i:ℕ) (e h:Bool) (ls pz:ℕ) (c:List E) (f:g8->Bool) :
  (z4 i e h ls pz c).any f =
   if e then (beq (b8 false c) i&&f ⟨ls,pz,c⟩)
   else if h then (p4 i c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold z4;cases e <;> cases h <;> cases beq (b8 false c) i <;> cases p4 i c <;> simp
lemma K3 (nw a b:E) (f h e:List E) :
  b8 false (nw::a::b::g5 f h e) =
   lor (a4 (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g5,l6,m5,y5,Q9,e0,d7,i0];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (b8 false f).testBit r <;> cases (b8 false h).testBit r <;> cases (b8 false e).testBit r <;> rfl
lemma y3 (nw a:E) (f h e:List E) :
  b8 false (nw::a::g5 f h e) =
   lor (lor (lor (lor (a4 f) (a4 h)) (a4 e)) nw.s0) a.s0:=by
 simp only [g5,l6,m5,y5,Q9,e0,d7,i0];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (b8 false f).testBit r <;> cases (b8 false h).testBit r <;> cases (b8 false e).testBit r <;> rfl
theorem Lf (p o f e ls pz:ℕ) (m:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (n:ℕ) (q r i:List E) :
  (Bool.rec false
   (G6 o f (shiftRight f 5) pz m ws a b n (a4 i) q r (p5 i) (land a.tt b.tt))
   (h8 ls a.tt b.tt (land a.tt b.tt))) =
  (j3 p o f false e (succ e) ls pz ws a b a.s0 b.s0 n (g5 q r i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold G6 i7 j3 g5;simp only [c0,d7,j7,P9,l6,k4,Bool.false_and,false_eq_true,↓reduceIte];have l:ble (sub (succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1<=e;omega)
 have k:ble (succ e) e=false:=by
  cases h:ble (succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:ble (succ (succ e)) e=false:=by
  cases h:ble (succ (succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases h8 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,false_eq_true]
   cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
   . simp
   . simp only [↓reduceIte,Bool.not_true,false_eq_true]
     cases m4 (land a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,Bool.not_true,false_eq_true,l,k,j,
        Bool.true_and,Bool.false_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true,
        any_append,any_nil,Bool.or_false,k3,k4]
       cases beq (lor (lor n (b8 false i)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) o <;> simp
theorem Lm (m p f e ls pz:ℕ) (n:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (o:ℕ) (q r i:List E) :
  (Bool.rec false
   (G9 m p f (shiftRight f 5) pz n ws a b o (a4 i) q r (p5 i) (lor a.tt b.tt))
   (h8 ls a.tt b.tt (lor a.tt b.tt))) =
  (j3 m p f false e (succ e) ls pz ws a b a.s0 b.s0 o (g5 q r i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold G9 i8 j3 g5;simp only [c0,d7,j7,P9,l6,k4,Bool.false_and,false_eq_true,↓reduceIte];have l:ble (sub (succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1<=e;omega)
 have k:ble (succ e) e=false:=by
  cases h:ble (succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:ble (succ (succ e)) e=false:=by
  cases h:ble (succ (succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases h8 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,false_eq_true]
   cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
   . simp
   . simp only [↓reduceIte,Bool.not_true,false_eq_true]
     cases m6 m (lor a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,Bool.not_true,false_eq_true,l,k,j,
        Bool.true_and,Bool.false_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true,
        any_append,any_nil,Bool.or_false,k3,k4]
       cases beq (lor (lor o (b8 false i)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) p <;> simp
theorem K9 (i n e f ls pz:ℕ) (h:ℕ->ℕ->List E->Bool) (ws:List E) :
  ∀ o j m,
   H0 i n e (shiftRight e 5) ls pz h ws (p5 o) j m =
    (i3 i n e false f (succ f) ls pz ws o j m).any (fun s=>h s.ls s.pz s.ws):=by
 have p:∀ a j o l k,
   m3.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
    (fun b suf0 post ih2 l k =>
     Bool.rec (Bool.rec (ih2 (b::l) (lor k b.s0)) true (g6 (lor a.tt b.tt) fun tt=>Bool.rec false (G9 i n e (shiftRight e 5) pz h ws a b k suf0 j l post tt) (h8 ls a.tt b.tt tt))) true (g6 (land a.tt b.tt) fun tt=>Bool.rec false (G6 n e (shiftRight e 5) pz h ws a b k suf0 j l post tt) (h8 ls a.tt b.tt tt)))
    (p5 o) l k =
   (j5 i n e false f (succ f) ls pz ws a a.s0 j o l k).any (fun s=>h s.ls s.pz s.ws):=by
  intro a j o;induction o with
  | nil=>intro _ _;rfl
  | cons b post ih =>
   intro l k;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (g6 (lor a.tt b.tt) fun tt=>Bool.rec false (G9 i n e (shiftRight e 5) pz h ws a b k (a4 post) j l (p5 post) tt) (h8 ls a.tt b.tt tt))) true (g6 (land a.tt b.tt) fun tt=>Bool.rec false (G6 n e (shiftRight e 5) pz h ws a b k (a4 post) j l (p5 post) tt) (h8 ls a.tt b.tt tt))=_;rw [d0,d0,ih];simp only [j5,e0,any_append];rw [Bool.or_assoc]
   congr 1
   . rw [c0];simpa only [g5,List.append_assoc] using Lf i n e f ls pz h ws a b k j l post
   . congr 1
     rw [c0];simpa only [g5,List.append_assoc] using Lm i n e f ls pz h ws a b k j l post
 intro o;induction o with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro j m
  conv_lhs=>unfold H0
  change Bool.rec (motive:=fun _=>Bool) (H0 i n e (shiftRight e 5) ls pz h ws (p5 rest) (a::j) (lor m a.s0)) true _=_;rw [d0,ih];simp only [i3,e0,any_append]
  congr 1
  exact p a j rest [] m
theorem Ag (j q e f sz ls pz:ℕ) (k:ℕ->ℕ->List E->Bool) (ws:List E)
  (x:sz<=f) :
  ∀ v l o,
   L6 j q e (shiftRight e 5) f sz ls pz k ws (p5 v) l o =
    (i3 j q e false f sz ls pz ws v l o).any (fun s=>k s.ls s.pz s.ws):=by
 have u:ble (sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1<=f;omega)
 have t:ble sz f=true:=Nat.ble_eq.mpr x;have r:∀ (i:Bool) (a b:E) (m:ℕ) (l n h:List E),
   (Bool.rec false
    (g6 (sub pz (if i then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
     Bool.rec false
      (g6 (if i then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
       g6 (if i then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
        D7 j q e (shiftRight e 5) f sz pz k ws i a b m (a4 h) l n (p5 h)
         (if i then lor a.tt b.tt else land a.tt b.tt) pz0 zlo zhi)
      (beq (land pz0 e) e))
    (h8 ls a.tt b.tt (if i then lor a.tt b.tt else land a.tt b.tt))) =
   (j3 j q e false f sz ls pz ws a b a.s0 b.s0 m (g5 l n h) h i).any (fun s=>k s.ls s.pz s.ws):=by
  intro i a b m l n h;unfold D7 i7 i8 j3 g5;simp only [c0,d7,n8,j7,d0,P9,l6,u,t,
   Bool.false_and,Bool.true_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true]
  cases i <;> simp only [↓reduceIte,false_eq_true]
  . cases h8 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,Bool.not_true,false_eq_true]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,Bool.not_true,false_eq_true]
        cases m4 (land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,Bool.not_true,false_eq_true,any_append,k3,k4,Bool.or_assoc]
          have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc]
          congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
  . cases h8 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only [↓reduceIte,Bool.not_true,false_eq_true]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
      . simp
      . simp only [↓reduceIte,Bool.not_true,false_eq_true]
        cases m6 j (lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,Bool.not_true,false_eq_true,any_append,k3,k4,Bool.or_assoc]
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
  conv_lhs=>unfold L6
  change Bool.rec (motive:=fun _=>Bool) (L6 j q e (shiftRight e 5) f sz ls pz k ws (p5 rest) (a::l) (lor o a.s0)) true _=_;rw [d0,ih];simp only [i3,e0,any_append]
  congr 1
  clear ih;have y:∀ p n m,
    m3.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 h ih2 n m =>
      Bool.rec (Bool.rec (ih2 (b::n) (lor m b.s0)) true (g6 (lor a.tt b.tt) fun tt =>
        Bool.rec false
         (g6 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun pz0 =>
          Bool.rec false
           (g6 (lor a.lo b.lo) fun zlo=>g6 (lor a.hi b.hi) fun zhi =>
            D7 j q e (shiftRight e 5) f sz pz k ws true a b m suf0 l n h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h8 ls a.tt b.tt tt))) true (g6 (land a.tt b.tt) fun tt =>
        Bool.rec false
         (g6 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
          Bool.rec false
           (g6 (land a.lo b.lo) fun zlo=>g6 (land a.hi b.hi) fun zhi =>
            D7 j q e (shiftRight e 5) f sz pz k ws false a b m suf0 l n h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h8 ls a.tt b.tt tt)))
     (p5 p) n m =
    (j5 j q e false f sz ls pz ws a a.s0 l p n m).any (fun s=>k s.ls s.pz s.ws):=by
   intro p;induction p with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro n m;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (g6 (lor a.tt b.tt) _)) true (g6 (land a.tt b.tt) _)=_;rw [d0,d0,ih2];simp only [j5,e0,any_append,List.append_assoc]
    congr 1
    . rw [c0]
      have hF:=r false a b m l n h;simp only [false_eq_true,↓reduceIte,g5,List.append_assoc] at hF;exact hF
    . congr 1
      rw [c0];have hT:=r true a b m l n h;simp only [false_eq_true,↓reduceIte,g5,List.append_assoc] at hT;exact hT
  exact y rest [] o
theorem R2 (k o i j f sz ls pz:ℕ) (e:Bool)
  (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (u:sz<=f) (v:e=ble (succ sz) f) :
  ∀ q l,
   B1 k o i j ls pz e m ws q l=true ->
    (t8 k o i f sz ls pz ws q l (a4 l)).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=Nat.ble_eq.mpr u;intro q;induction q with
 | nil=>intro _ h;cases h
 | cons a post ih =>
  intro l h;change Bool.rec (B1 k o i j ls pz e m ws post (a::l)) true _=true at h;rw [d0,or_eq_true] at h;simp only [t8,any_append,or_eq_true]
  rcases h with h1 | h2
  . left
    unfold D6;simp only [T4,c0,d7,j7,d0,l6] at h1
    by_cases hw:beq (lor j a.s1) o=true
    . simp only [hw,↓reduceIte,c0,d7] at h1
      by_cases hp:z5 ls a.tt (xor k a.tt)=true
      . simp only [hp,↓reduceIte,c0,d7] at h1
        by_cases hg:beq (land (sub pz a.c) i) i=true
        . simp only [hg,↓reduceIte,c0,d7] at h1
          by_cases hf:r6 k (xor k a.tt) ws=true
          . simp only [hf,↓reduceIte,c0,d7,n8,j7,d0,l6,or_eq_true] at h1
            simp only [hp,hg,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,
             k3,List.any_cons,any_nil,Bool.or_false,p,Bool.true_and,
             <- v,l6,or_eq_true]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (b8 false l) (b8 false post)) a.a0) o=true
              . simp only [hb,↓reduceIte] at hd;exact and_eq_true_iff.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:e=true
              . simp only [ha,↓reduceIte,c0,d7] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) i) i=true
                . simp only [n,↓reduceIte,c0,d7] at hk
                  by_cases r:beq (lor (lor (lor (b8 false l) (b8 false post)) a.a0) a.s0) o=true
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
    have t:a4 (a::l)=lor (a4 l) a.s0:=by
     change a.s0|||a4 l=a4 l|||a.s0;exact Nat.or_comm _ _
    rw [<- t];exact ih (a::l) h2
noncomputable abbrev A3 (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->e4->ℕ->Bool) (a:E) (pre:List E) (l:e4) (mid:List E) (pm1 pm0:ℕ):Bool:=e4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun b suf1 suf0 post ih mid pm1 pm0=>Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g6 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (g6 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
noncomputable abbrev C6 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->e4->ℕ->Bool) (a:E) (pre:List E) (l:e4) (mid:List E) (pm1 pm0:ℕ):Bool:=e4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun b suf1 suf0 post ih mid pm1 pm0=>Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec (motive:=fun _=>Bool) (g6 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) (Bool.rec (g6 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (g6 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) (beq b.tt ls))) l mid pm1 pm0
noncomputable abbrev C5 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->e4->ℕ->Bool) (a:E) (pre:List E) (l:e4) (mid:List E) (pm1 pm0:ℕ):Bool:=e4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun b suf1 suf0 post ih mid pm1 pm0=>Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g6 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (motive:=fun _=>Bool) (Bool.rec (g6 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls)) (g6 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
noncomputable abbrev B5 (ls:ℕ) (doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->e4->ℕ->Bool) (a:E) (pre:List E) (l:e4) (mid:List E) (pm1 pm0:ℕ):Bool:=e4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun b suf1 suf0 post ih mid pm1 pm0=>Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g6 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
noncomputable abbrev B4 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->e4->ℕ->Bool) (a:E) (pre:List E) (l:e4) (mid:List E) (pm1 pm0:ℕ):Bool:=e4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun b suf1 suf0 post ih mid pm1 pm0=>Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g6 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (g6 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
noncomputable abbrev E5 (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->e4->ℕ->Bool) (l:e4) (pre:List E) (pre1 pre0:ℕ):Bool:=e4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (A3 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
noncomputable abbrev E6 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->e4->ℕ->Bool) (l:e4) (pre:List E) (pre1 pre0:ℕ):Bool:=e4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec (motive:=fun _=>Bool) (Bool.rec (C5 ls doAnd doOr a pre rest [] pre1 pre0) (C6 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls)) (A3 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
noncomputable abbrev E7 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->e4->ℕ->Bool) (l:e4) (pre:List E) (pre1 pre0:ℕ):Bool:=e4.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun a2 _ _ rest2 ih pre pre1 pre0=>Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (B4 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (B5 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
theorem R1 (v a1 n k sz ls pz:ℕ) (t:ℕ->ℕ->List E->Bool) (ws:List E)
  (q u:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->e4->ℕ->Bool)
  (aa:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   h8 ls a.tt b.tt (land a.tt b.tt)=true ->
   q a b (lor (a6 e) (a6 f)) (a6 post) (lor (a4 e) (a4 f)) (a4 post) e f (d8 post) (land a.tt b.tt)=true ->
   (j3 v a1 n true k sz ls pz ws a b a.s1 b.s1 (lor (a6 e) (a6 f)) (g5 e f post) post false).any (fun s=>t s.ls s.pz s.ws)=true)
  (ai:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   h8 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (a6 e) (a6 f)) (a6 post) (lor (a4 e) (a4 f)) (a4 post) e f (d8 post) (lor a.tt b.tt)=true ->
   (j3 v a1 n true k sz ls pz ws a b a.s1 b.s1 (lor (a6 e) (a6 f)) (g5 e f post) post true).any (fun s=>t s.ls s.pz s.ws)=true) :
  w5 ls q u (d8 ws)=true ->
   (i3 v a1 n true k sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true:=by
 have l:∀ (x:E) (xs:List E),lor (a6 xs) x.s1=a6 (x::xs):=fun x xs=>by
  change a6 xs|||x.s1=x.s1|||a6 xs;exact Nat.or_comm _ _
 have r:∀ (x:E) (xs:List E),lor (a4 xs) x.s0=a4 (x::xs):=fun x xs=>by
  change a4 xs|||x.s0=x.s0|||a4 xs;exact Nat.or_comm _ _
 have j:∀ (e f:List E) (b:E),lor (lor (a6 e) (a6 f)) b.s1=lor (a6 e) (a6 (b::f)):=fun e f b=>by
  change (a6 e|||a6 f)|||b.s1=a6 e|||(b.s1|||a6 f);rw [Nat.or_assoc,Nat.or_comm (a6 f) b.s1]
 have o:∀ (e f:List E) (b:E),lor (lor (a4 e) (a4 f)) b.s0=lor (a4 e) (a4 (b::f)):=fun e f b=>by
  change (a4 e|||a4 f)|||b.s0=a4 e|||(b.s0|||a4 f);rw [Nat.or_assoc,Nat.or_comm (a4 f) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra hle;have:=Nat.ble_eq.mpr (Nat.le_of_not_lt hle);rw [this] at h;cases h
 unfold w5;dsimp only;have ab:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   (ls=0\/a.tt=ls) ->
   A3 q u a e (d8 m) f (lor (a6 e) (a6 f)) (lor (a4 e) (a4 f))=true ->
   (j5 v a1 n true k sz ls pz ws a a.s1 e m f (lor (a6 e) (a6 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p an h;change Bool.rec (Bool.rec _ true (g6 (lor a.tt b.tt) fun tt=>u a b (lor (a6 e) (a6 f)) (a6 post) (lor (a4 e) (a4 f)) (a4 post) e f (d8 post) tt)) true (g6 (land a.tt b.tt) fun tt=>q a b (lor (a6 e) (a6 f)) (a6 post) (lor (a4 e) (a4 f)) (a4 post) e f (d8 post) tt)=true at h;rw [d0,d0,c0,c0,or_eq_true,or_eq_true] at h;simp only [j5,e0,d7,any_append,or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left;exact aa a b e f post p (n1 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact ai a b e f post p (n1 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) an h3
 have au:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   C6 ls q u a e (d8 m) f (lor (a6 e) (a6 f)) (lor (a4 e) (a4 f))=true ->
   (j5 v a1 n true k sz ls pz ws a a.s1 e m f (lor (a6 e) (a6 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f p h;change Bool.rec _ true _=true at h;rw [d0,or_eq_true] at h;simp only [j5,e0,d7,any_append,or_eq_true]
   rcases h with h1 | h2
   . simp only [d0,c0,d7,n8] at h1
     by_cases af:beq b.tt ls=true
     . simp only [af,↓reduceIte,c0,or_eq_true] at h1
       have ap:b.tt=ls:=Nat.beq_eq.mp af
       rcases h1 with ar | aq
       . left;left;exact aa a b e f post p (n1 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl ap)))) ar
       . left;right;exact ai a b e f post p (n1 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl ap)))) aq
     . simp only [af,false_eq_true,↓reduceIte,c0,d7] at h1
       cases hble:ble (lor a.tt b.tt) ls
       . simp only [hble,false_eq_true,↓reduceIte,c0,d7] at h1
         left;right;exact ai a b e f post p (n1 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hble))))) h1
       . simp only [hble,↓reduceIte] at h1;cases h1
   . right;rw [j,o] at h2;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have av:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls < a.tt ->
   C5 ls q u a e (d8 m) f (lor (a6 e) (a6 f)) (lor (a4 e) (a4 f))=true ->
   (j5 v a1 n true k sz ls pz ws a a.s1 e m f (lor (a6 e) (a6 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p aj h;change Bool.rec (Bool.rec _ true _) true _=true at h;rw [d0,d0,or_eq_true,or_eq_true] at h;simp only [j5,e0,d7,any_append,or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left
     simp only [d0,c0,d7,n8] at h1
     by_cases af:beq b.tt ls=true
     . simp only [af,↓reduceIte,c0] at h1
       exact aa a b e f post p (n1 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl (Nat.beq_eq.mp af))))) h1
     . simp only [af,false_eq_true,↓reduceIte,c0,d7] at h1
       cases hb1:ble b.tt ls
       . simp only [hb1,false_eq_true,↓reduceIte] at h1
         cases hb2:ble (land a.tt b.tt) ls
         . simp only [hb2,false_eq_true,↓reduceIte] at h1
           exact aa a b e f post p (n1 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hb2))))) h1
         . simp only [hb2,↓reduceIte] at h1;cases h1
       . simp only [hb1,↓reduceIte] at h1;cases h1
   . left;right
     rw [c0] at h2;have z:ls < lor a.tt b.tt:=lt_of_lt_of_le aj (Q6 a.tt b.tt);exact ai a b e f post p (n1 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z)))) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) aj h3
 have al:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   B5 ls u a e (d8 m) f (lor (a6 e) (a6 f)) (lor (a4 e) (a4 f))=true ->
   (j5 v a1 n true k sz ls pz ws a a.s1 e m f (lor (a6 e) (a6 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f p h;change Bool.rec _ true _=true at h;rw [d0,or_eq_true] at h;simp only [j5,e0,d7,any_append,or_eq_true]
   rcases h with h1 | h2
   . simp only [d0,c0,d7,n8] at h1
     cases hble:ble (lor a.tt b.tt) ls
     . simp only [hble,false_eq_true,↓reduceIte,c0,d7] at h1
       left;right;exact ai a b e f post p (n1 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hble))))) h1
     . simp only [hble,↓reduceIte] at h1;cases h1
   . right;rw [j,o] at h2;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have am:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls < a.tt ->
   B4 ls q u a e (d8 m) f (lor (a6 e) (a6 f)) (lor (a4 e) (a4 f))=true ->
   (j5 v a1 n true k sz ls pz ws a a.s1 e m f (lor (a6 e) (a6 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p aj h;change Bool.rec (Bool.rec _ true _) true _=true at h;rw [d0,d0,or_eq_true,or_eq_true] at h;simp only [j5,e0,d7,any_append,or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left
     simp only [d0,c0,d7,n8] at h1
     cases hb1:ble b.tt ls
     . simp only [hb1,false_eq_true,↓reduceIte,c0,d7] at h1
       cases hb2:ble (land a.tt b.tt) ls
       . simp only [hb2,false_eq_true,↓reduceIte] at h1
         exact aa a b e f post p (n1 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hb2))))) h1
       . simp only [hb2,↓reduceIte] at h1;cases h1
     . simp only [hb1,↓reduceIte] at h1;cases h1
   . left;right
     rw [c0] at h2;have z:ls < lor a.tt b.tt:=lt_of_lt_of_le aj (Q6 a.tt b.tt);exact ai a b e f post p (n1 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z)))) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) aj h3
 have ac:∀ m e,
   ws=e.reverse++m ->
   ls=0 ->
   E5 q u (d8 m) e (a6 e) (a4 e)=true ->
   (i3 v a1 n true k sz ls pz ws m e (a6 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons a rest ih =>
   intro e p an h;change Bool.rec _ true _=true at h;rw [d0,or_eq_true] at h;simp only [i3,e0,d7,any_append,or_eq_true]
   rcases h with h1 | h2
   . left
     have ae:a6 e=lor (a6 e) (a6 []):=by change a6 e=a6 e|||0;simp
     have ak:a4 e=lor (a4 e) (a4 []):=by change a4 e=a4 e|||0;simp
     rw [ae,ak] at h1;rw [ae];exact ab a e rest [] (by simpa using p) (Or.inl an) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using p) an h2
 have ad:∀ m e,
   ws=e.reverse++m ->
   E6 ls q u (d8 m) e (a6 e) (a4 e)=true ->
   (i3 v a1 n true k sz ls pz ws m e (a6 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a rest ih =>
   intro e p h;change Bool.rec _ true _=true at h;rw [d0,or_eq_true] at h;simp only [i3,e0,d7,any_append,or_eq_true]
   rcases h with h1 | h2
   . left
     have ae:a6 e=lor (a6 e) (a6 []):=by change a6 e=a6 e|||0;simp
     have ak:a4 e=lor (a4 e) (a4 []):=by change a4 e=a4 e|||0;simp
     rw [ae,ak] at h1;rw [ae];rw [d7] at h1
     by_cases ag:beq a.tt ls=true
     . simp only [ag,↓reduceIte] at h1
       exact ab a e rest [] (by simpa using p) (Or.inr (Nat.beq_eq.mp ag)) h1
     . simp only [ag,false_eq_true,↓reduceIte] at h1
       rw [d7] at h1
       cases hble:ble a.tt ls
       . simp only [hble,false_eq_true,↓reduceIte] at h1
         exact av a e rest [] (by simpa using p) (i _ _ hble) h1
       . simp only [hble,↓reduceIte] at h1
         exact au a e rest [] (by simpa using p) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have ah:∀ m e,
   ws=e.reverse++m ->
   E7 ls q u (d8 m) e (a6 e) (a4 e)=true ->
   (i3 v a1 n true k sz ls pz ws m e (a6 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a2 rest2 ih =>
   intro e p h;change Bool.rec _ true _=true at h;rw [d0,or_eq_true] at h;simp only [i3,e0,d7,any_append,or_eq_true]
   rcases h with h1 | h2
   . left
     have ae:a6 e=lor (a6 e) (a6 []):=by change a6 e=a6 e|||0;simp
     have ak:a4 e=lor (a4 e) (a4 []):=by change a4 e=a4 e|||0;simp
     rw [ae,ak] at h1;rw [ae];rw [d7] at h1
     cases hble:ble a2.tt ls
     . simp only [hble,false_eq_true,↓reduceIte] at h1
       exact am a2 e rest2 [] (by simpa using p) (i _ _ hble) h1
     . simp only [hble,↓reduceIte] at h1
       exact al a2 e rest2 [] (by simpa using p) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 intro h;rw [d7] at h
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte] at h
   exact ac ws [] rfl (Nat.beq_eq.mp h0) h
 . simp only [h0,false_eq_true,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a rest =>
    change Bool.rec _ _ (beq a.tt ls)=true at h;rw [d7] at h
    by_cases ag:beq a.tt ls=true
    . simp only [ag,↓reduceIte] at h;rw [d0,or_eq_true] at h
      simp only [i3,e0,d7,any_append,or_eq_true]
      rcases h with h1 | h2
      . left
        exact ab a [] rest [] rfl (Or.inr (Nat.beq_eq.mp ag)) h1
      . right
        have aw:a6 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have ax:a4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have ao:lor 0 a.s1=a6 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [<- aw,<- ax] at h2;rw [ao];exact ah rest [a] rfl h2
    . simp only [ag,false_eq_true,↓reduceIte] at h
      exact ad (a::rest) [] rfl h
theorem P4 (aa ac p k sz ls pz:ℕ) (z:ℕ->ℕ->List E->Bool) (ws:List E)
  (b1:(ws.map E.tt).Nodup)
  (t a1:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->e4->ℕ->Bool)
  (ag:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   (j3 aa ac p true k sz ls pz ws a b a.s1 b.s1 (lor (a6 e) (a6 f)) (g5 e f post) post false).any (fun s=>z s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (land a.tt b.tt)=true /\
   t a b (lor (a6 e) (a6 f)) (a6 post) (lor (a4 e) (a4 f)) (a4 post) e f (d8 post) (land a.tt b.tt)=true)
  (av:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   (j3 aa ac p true k sz ls pz ws a b a.s1 b.s1 (lor (a6 e) (a6 f)) (g5 e f post) post true).any (fun s=>z s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (lor a.tt b.tt)=true /\
   a1 a b (lor (a6 e) (a6 f)) (a6 post) (lor (a4 e) (a4 f)) (a4 post) e f (d8 post) (lor a.tt b.tt)=true) :
  (i3 aa ac p true k sz ls pz ws ws [] 0).any (fun s=>z s.ls s.pz s.ws)=true ->
   w5 ls t a1 (d8 ws)=true:=by
 have l:∀ (x:E) (xs:List E),lor (a6 xs) x.s1=a6 (x::xs):=fun x xs=>by
  change a6 xs|||x.s1=x.s1|||a6 xs;exact Nat.or_comm _ _
 have v:∀ (x:E) (xs:List E),lor (a4 xs) x.s0=a4 (x::xs):=fun x xs=>by
  change a4 xs|||x.s0=x.s0|||a4 xs;exact Nat.or_comm _ _
 have j:∀ (e f:List E) (b:E),lor (lor (a6 e) (a6 f)) b.s1=lor (a6 e) (a6 (b::f)):=fun e f b=>by
  change (a6 e|||a6 f)|||b.s1=a6 e|||(b.s1|||a6 f);rw [Nat.or_assoc,Nat.or_comm (a6 f) b.s1]
 have q:∀ (e f:List E) (b:E),lor (lor (a4 e) (a4 f)) b.s0=lor (a4 e) (a4 (b::f)):=fun e f b=>by
  change (a4 e|||a4 f)|||b.s0=a4 e|||(b.s0|||a4 f);rw [Nat.or_assoc,Nat.or_comm (a4 f) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=Nat.ble_eq.mp hb;omega
 unfold w5;dsimp only;have ah:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   (j5 aa ac p true k sz ls pz ws a a.s1 e m f (lor (a6 e) (a6 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   A3 t a1 a e (d8 m) f (lor (a6 e) (a6 f)) (lor (a4 e) (a4 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f u h;simp only [j5,e0,d7,any_append,or_eq_true] at h;change Bool.rec (Bool.rec _ true (g6 (lor a.tt b.tt) fun tt=>a1 a b (lor (a6 e) (a6 f)) (a6 post) (lor (a4 e) (a4 f)) (a4 post) e f (d8 post) tt)) true (g6 (land a.tt b.tt) fun tt=>t a b (lor (a6 e) (a6 f)) (a6 post) (lor (a4 e) (a4 f)) (a4 post) e f (d8 post) tt)=true;rw [d0,d0,c0,c0,or_eq_true,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left;exact (ag a b e f post u h1).2
   . right;left;simpa only [c0] using (av a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) h3
 have ba:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (j5 aa ac p true k sz ls pz ws a a.s1 e m f (lor (a6 e) (a6 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   C6 ls t a1 a e (d8 m) f (lor (a6 e) (a6 f)) (lor (a4 e) (a4 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r af h;simp only [j5,e0,d7,any_append,or_eq_true] at h;change Bool.rec _ true _=true;rw [d0,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [d0,c0,d7,n8];have ⟨o,ad⟩:=ag a b e f post u h1;have hpor':=(n1 _ _ _ _).mp o;have ak:land a.tt b.tt<=ls:=le_trans (Q1 a.tt b.tt) af;have b2:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact h | omega
     simp only [Nat.beq_eq.mpr b2,↓reduceIte,false_eq_true,or_eq_true,c0,ad,true_or,or_true]
   . left
     simp only [d0,c0,d7,n8];have ⟨o,ad⟩:=av a b e f post u h2
     by_cases ap:beq b.tt ls=true
     . simp only [ap,↓reduceIte,false_eq_true,or_eq_true,c0,ad,true_or,or_true]
     . have ab:b.tt≠ls:=fun he=>ap (Nat.beq_eq.mpr he)
       have hpor':=(n1 _ _ _ _).mp o;have aj:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
       simp only [ap,i _ _ aj,↓reduceIte,false_eq_true,or_eq_true,c0,d7,ad,true_or,or_true]
   . right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r af h3
 have bb:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls ->
   (j5 aa ac p true k sz ls pz ws a a.s1 e m f (lor (a6 e) (a6 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   C5 ls t a1 a e (d8 m) f (lor (a6 e) (a6 f)) (lor (a4 e) (a4 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r h;simp only [j5,e0,d7,any_append,or_eq_true] at h;change Bool.rec (Bool.rec _ true _) true _=true;rw [d0,d0,or_eq_true,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [d0,c0,d7,n8];have ⟨o,ad⟩:=ag a b e f post u h1
     by_cases ap:beq b.tt ls=true
     . simp only [ap,↓reduceIte,false_eq_true,or_eq_true,c0,ad,true_or,or_true]
     . have ab:b.tt≠ls:=fun he=>ap (Nat.beq_eq.mpr he)
       have hpor':=(n1 _ _ _ _).mp o;have aj:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
       have ar:ls < b.tt:=lt_of_lt_of_le aj (Z5 a.tt b.tt);simp only [ap,i _ _ ar,i _ _ aj,↓reduceIte,false_eq_true,or_eq_true,c0,d7,ad,true_or,or_true]
   . right;left;simpa only [c0] using (av a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r h3
 have ay:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ m,b.tt≠ls) ->
   (j5 aa ac p true k sz ls pz ws a a.s1 e m f (lor (a6 e) (a6 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   B5 ls a1 a e (d8 m) f (lor (a6 e) (a6 f)) (lor (a4 e) (a4 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r af am h;have ab:b.tt≠ls:=am b (by simp)
   simp only [j5,e0,d7,any_append,or_eq_true] at h;change Bool.rec _ true _=true;rw [d0,or_eq_true]
   rcases h with (h1 | h2) | h3
   . exfalso
     have hpor':=(n1 _ _ _ _).mp (ag a b e f post u h1).1;have ak:land a.tt b.tt<=ls:=le_trans (Q1 a.tt b.tt) af
     rcases hpor' with h | h | h | h <;> first | exact n h | exact r h | exact ab h | omega
   . left
     simp only [d0,c0,d7,n8];have ⟨o,ad⟩:=av a b e f post u h2;have hpor':=(n1 _ _ _ _).mp o;have aj:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
     simp only [i _ _ aj,↓reduceIte,false_eq_true,or_eq_true,c0,d7,ad,true_or,or_true]
   . right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r af (fun x hx=>am x (by simp [hx])) h3
 have az:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->(∀ b ∈ m,b.tt≠ls) ->
   (j5 aa ac p true k sz ls pz ws a a.s1 e m f (lor (a6 e) (a6 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   B4 ls t a1 a e (d8 m) f (lor (a6 e) (a6 f)) (lor (a4 e) (a4 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r am h;have ab:b.tt≠ls:=am b (by simp)
   simp only [j5,e0,d7,any_append,or_eq_true] at h;change Bool.rec (Bool.rec _ true _) true _=true;rw [d0,d0,or_eq_true,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [d0,c0,d7,n8];have ⟨o,ad⟩:=ag a b e f post u h1;have hpor':=(n1 _ _ _ _).mp o;have aj:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
     have ar:ls < b.tt:=lt_of_lt_of_le aj (Z5 a.tt b.tt);simp only [i _ _ ar,i _ _ aj,↓reduceIte,false_eq_true,or_eq_true,c0,d7,ad,true_or,or_true]
   . right;left;simpa only [c0] using (av a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r (fun x hx=>am x (by simp [hx])) h3
 have ai:∀ m e,
   ws=e.reverse++m ->
   (i3 aa ac p true k sz ls pz ws m e (a6 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   E5 t a1 (d8 m) e (a6 e) (a4 e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a rest ih =>
   intro e u h;simp only [i3,e0,d7,any_append,or_eq_true] at h;change Bool.rec _ true _=true;rw [d0,or_eq_true]
   rcases h with h1 | h2
   . left
     have an:a6 e=lor (a6 e) (a6 []):=by change a6 e=a6 e|||0;simp
     have aw:a4 e=lor (a4 e) (a4 []):=by change a4 e=a4 e|||0;simp
     rw [an] at h1;rw [an,aw];exact ah a e rest [] (by simpa using u) h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using u) h2
 have al:∀ m e,
   ws=e.reverse++m ->
   ls≠0 ->
   (i3 aa ac p true k sz ls pz ws m e (a6 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   E6 ls t a1 (d8 m) e (a6 e) (a4 e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons a rest ih =>
   intro e u n h;simp only [i3,e0,d7,any_append,or_eq_true] at h;change Bool.rec _ true _=true;rw [d0,or_eq_true]
   rcases h with h1 | h2
   . left
     have an:a6 e=lor (a6 e) (a6 []):=by change a6 e=a6 e|||0;simp
     have aw:a4 e=lor (a4 e) (a4 []):=by change a4 e=a4 e|||0;simp
     rw [an] at h1;rw [an,aw];rw [d7]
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
   (i3 aa ac p true k sz ls pz ws m e (a6 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   E7 ls t a1 (d8 m) e (a6 e) (a4 e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 rest2 ih =>
   intro e u n am h;have ao:a2.tt≠ls:=am a2 (by simp)
   have ae:∀ x ∈ rest2,x.tt≠ls:=fun x hx=>am x (by simp [hx])
   simp only [i3,e0,d7,any_append,or_eq_true] at h;change Bool.rec _ true _=true;rw [d0,or_eq_true]
   rcases h with h1 | h2
   . left
     have an:a6 e=lor (a6 e) (a6 []):=by change a6 e=a6 e|||0;simp
     have aw:a4 e=lor (a4 e) (a4 []):=by change a4 e=a4 e|||0;simp
     rw [an] at h1;rw [an,aw]
     cases hble:ble a2.tt ls
     . simp only [hble,false_eq_true,↓reduceIte]
       exact az a2 e rest2 [] (by simpa using u) n ao ae h1
     . simp only [hble,↓reduceIte]
       exact ay a2 e rest2 [] (by simpa using u) n ao (Nat.ble_eq.mp hble) ae h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using u) n ae h2
 intro h;rw [d7]
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte]
   exact ai ws [] rfl h
 . simp only [h0,false_eq_true,↓reduceIte]
   have n:ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a rest =>
    change Bool.rec _ _ (beq a.tt ls)=true;rw [d7]
    by_cases aq:beq a.tt ls=true
    . simp only [aq,↓reduceIte];rw [d0,or_eq_true]
      simp only [i3,e0,d7,any_append,or_eq_true] at h
      rcases h with h1 | h2
      . left
        exact ah a [] rest [] rfl h1
      . right
        have bc:a6 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have bd:a4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have b0:lor 0 a.s1=a6 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have ax:a.tt ∉ rest.map E.tt:=(List.nodup_cons.mp b1).1;have ae:∀ x ∈ rest,x.tt≠ls:=fun x hx he =>
         ax (mem_map.mpr ⟨x,hx,he.trans (Nat.beq_eq.mp aq).symm⟩)
        rw [b0] at h2;rw [<- bc,<- bd];exact au rest [a] rfl n ae h2
    . simp only [aq,false_eq_true,↓reduceIte]
      exact al (a::rest) [] rfl n h
theorem Z6 (pz h ls:ℕ)
  (n p:E->Bool->E->Bool->ℕ->ℕ->List E->List E->c8->ℕ->Bool)
  (o q:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->e4->ℕ->Bool)
  (hA:∀ a b j e f post tt,
   n a (beq (land (sub pz a.c) h) h) b (beq (land (sub pz b.c) h) h) j (a6 post) e f (f1 pz h post) tt =
   o a b j (a6 post) (lor (a4 e) (a4 f)) (a4 post) e f (d8 post) tt)
  (hO:∀ a b j e f post tt,
   p a (beq (land (sub pz a.c) h) h) b (beq (land (sub pz b.c) h) h) j (a6 post) e f (f1 pz h post) tt =
   q a b j (a6 post) (lor (a4 e) (a4 f)) (a4 post) e f (d8 post) tt)
  (ws:List E) :
  M0 ls n p (f1 pz h ws)=w5 ls o q (d8 ws):=by
 have m:∀ (x:E) (xs:List E),lor (a4 xs) x.s0=a4 (x::xs):=fun x xs=>by
  change a4 xs|||x.s0=x.s0|||a4 xs;exact Nat.or_comm _ _
 have l:∀ (e f:List E) (b:E),lor (lor (a4 e) (a4 f)) b.s0=lor (a4 e) (a4 (b::f)):=fun e f b=>by
  change (a4 e|||a4 f)|||b.s0=a4 e|||(b.s0|||a4 f);rw [Nat.or_assoc,Nat.or_comm (a4 f) b.s0]
 have aa:∀ e:List E,a4 e=lor (a4 e) (a4 []):=fun e=>by change a4 e=a4 e|||0;simp
 have ad:∀ a:E,a.s0=a4 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let ck (w:E):=beq (land (sub pz w.c) h) h
 let iF (a:E) (ka:Bool) (e:List E) (k:c8):=c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (Bool.rec (ih (b::f) (lor j b.s1)) true (p a ka b kb j suf1 e f post (lor a.tt b.tt))) true (n a ka b kb j suf1 e f post (land a.tt b.tt))) k
 let iL (a:E) (ka:Bool) (e:List E) (k:c8):=c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (ih (b::f) (lor j b.s1)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (p a ka b kb j suf1 e f post tt) false (ble tt ls)) (Bool.rec (p a ka b kb j suf1 e f post (lor a.tt b.tt)) true (n a ka b kb j suf1 e f post (land a.tt b.tt))) (beq b.tt ls))) k
 let iG (a:E) (ka:Bool) (e:List E) (k:c8):=c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (Bool.rec (ih (b::f) (lor j b.s1)) true (p a ka b kb j suf1 e f post (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb j suf1 e f post tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb j suf1 e f post (land a.tt b.tt)) (beq b.tt ls))) k
 let z (a:E) (ka:Bool) (e:List E) (k:c8):=c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (ih (b::f) (lor j b.s1)) true (let tt:=lor a.tt b.tt;Bool.rec (p a ka b kb j suf1 e f post tt) false (ble tt ls))) k
 let a1 (a:E) (ka:Bool) (e:List E) (k:c8):=c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (Bool.rec (ih (b::f) (lor j b.s1)) true (p a ka b kb j suf1 e f post (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb j suf1 e f post tt) false (ble tt ls)) false (ble b.tt ls))) k
 have r:∀ a e k f j,iF a (ck a) e (f1 pz h k) f j=A3 o q a e (d8 k) f j (lor (a4 e) (a4 f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [iF,ck,f1,d8,A3] at ih ⊢;rw [hA,hO,l,ih (b::f) (lor j b.s1)];rfl
 have ab:∀ a e k f j,iL a (ck a) e (f1 pz h k) f j=C6 ls o q a e (d8 k) f j (lor (a4 e) (a4 f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [iL,ck,f1,d8,C6] at ih ⊢;rw [hA,hO,l,ih (b::f) (lor j b.s1)];rfl
 have ac:∀ a e k f j,iG a (ck a) e (f1 pz h k) f j=C5 ls o q a e (d8 k) f j (lor (a4 e) (a4 f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [iG,ck,f1,d8,C5] at ih ⊢;rw [hA,hO,l,ih (b::f) (lor j b.s1)];rfl
 have v:∀ a e k f j,z a (ck a) e (f1 pz h k) f j=B5 ls q a e (d8 k) f j (lor (a4 e) (a4 f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [z,ck,f1,d8,B5] at ih ⊢;rw [hO,l,ih (b::f) (lor j b.s1)];rfl
 have y:∀ a e k f j,a1 a (ck a) e (f1 pz h k) f j=B4 ls o q a e (d8 k) f j (lor (a4 e) (a4 f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [a1,ck,f1,d8,B4] at ih ⊢;rw [hA,hO,l,ih (b::f) (lor j b.s1)];rfl
 have u:∀ k e i,c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false) (fun a ka _ rest ih e i=>Bool.rec (ih (a::e) (lor i a.s1)) true (iF a ka e rest [] i)) (f1 pz h k) e i=E5 o q (d8 k) e i (a4 e):=by
  intro k;induction k with | nil=>intro _ _;rfl | cons a rest ih=>intro e i;dsimp only [f1,d8,E5];rw [r,m,<- aa e,ih (a::e) (lor i a.s1)]
 have t:∀ k e i,c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false) (fun a ka _ rest ih e i=>Bool.rec (ih (a::e) (lor i a.s1)) true (Bool.rec (Bool.rec (iG a ka e rest [] i) (iL a ka e rest [] i) (ble a.tt ls)) (iF a ka e rest [] i) (beq a.tt ls))) (f1 pz h k) e i=E6 ls o q (d8 k) e i (a4 e):=by
  intro k;induction k with | nil=>intro _ _;rfl | cons a rest ih=>intro e i;dsimp only [f1,d8,E6];rw [ac,ab,r,m,<- aa e,ih (a::e) (lor i a.s1)]
 have s:∀ k e i,c8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false) (fun a2 ka2 _ rest2 ih e i=>Bool.rec (ih (a2::e) (lor i a2.s1)) true (Bool.rec (a1 a2 ka2 e rest2 [] i) (z a2 ka2 e rest2 [] i) (ble a2.tt ls))) (f1 pz h k) e i=E7 ls o q (d8 k) e i (a4 e):=by
  intro k;induction k with | nil=>intro _ _;rfl | cons a2 rest2 ih=>intro e i;dsimp only [f1,d8,E7];rw [y,v,m,<- aa e,ih (a2::e) (lor i a2.s1)]
 unfold M0 w5;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a rest=>change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=_;have hF:=r a [] rest [] 0;dsimp only [iF,ck] at hF;rw [t (a::rest) [] 0,s rest [a] a.s1,hF,<- ad a];rfl
 . exact u ws [] 0
theorem Z7 (pz f ls:ℕ)
  (n p:E->Bool->E->Bool->ℕ->ℕ->ℕ->ℕ->List E->List E->d9->ℕ->Bool)
  (o q:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->e4->ℕ->Bool)
  (hA:∀ a b j k e l post tt,
   n a (beq (land (sub pz a.c) f) f) b (beq (land (sub pz b.c) f) f) j (a6 post) k (a4 post) e l (g9 pz f post) tt =
   o a b j (a6 post) k (a4 post) e l (d8 post) tt)
  (hO:∀ a b j k e l post tt,
   p a (beq (land (sub pz a.c) f) f) b (beq (land (sub pz b.c) f) f) j (a6 post) k (a4 post) e l (g9 pz f post) tt =
   q a b j (a6 post) k (a4 post) e l (d8 post) tt)
  (ws:List E) :
  M1 ls n p (g9 pz f ws)=w5 ls o q (d8 ws):=by
 let ck (w:E):=beq (land (sub pz w.c) f) f
 let iF (a:E) (ka:Bool) (e:List E) (m:d9):=d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b kb suf1 suf0 post ih l j k=>Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (p a ka b kb j suf1 k suf0 e l post (lor a.tt b.tt))) true (n a ka b kb j suf1 k suf0 e l post (land a.tt b.tt))) m
 let iL (a:E) (ka:Bool) (e:List E) (m:d9):=d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b kb suf1 suf0 post ih l j k=>Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (p a ka b kb j suf1 k suf0 e l post tt) false (ble tt ls)) (Bool.rec (p a ka b kb j suf1 k suf0 e l post (lor a.tt b.tt)) true (n a ka b kb j suf1 k suf0 e l post (land a.tt b.tt))) (beq b.tt ls))) m
 let iG (a:E) (ka:Bool) (e:List E) (m:d9):=d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b kb suf1 suf0 post ih l j k=>Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (p a ka b kb j suf1 k suf0 e l post (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb j suf1 k suf0 e l post tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb j suf1 k suf0 e l post (land a.tt b.tt)) (beq b.tt ls))) m
 let y (a:E) (ka:Bool) (e:List E) (m:d9):=d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b kb suf1 suf0 post ih l j k=>Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec (p a ka b kb j suf1 k suf0 e l post tt) false (ble tt ls))) m
 let z (a:E) (ka:Bool) (e:List E) (m:d9):=d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b kb suf1 suf0 post ih l j k=>Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (p a ka b kb j suf1 k suf0 e l post (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb j suf1 k suf0 e l post tt) false (ble tt ls)) false (ble b.tt ls))) m
 have r:∀ a e m l j k,iF a (ck a) e (g9 pz f m) l j k=A3 o q a e (d8 m) l j k:=by
  intro a e m;induction m with | nil=>intro _ _ _;rfl | cons b post ih=>intro l j k;dsimp only [iF,ck,g9,d8,A3] at ih ⊢;rw [hA,hO,ih (b::l) (lor j b.s1) (lor k b.s0)];rfl
 have a1:∀ a e m l j k,iL a (ck a) e (g9 pz f m) l j k=C6 ls o q a e (d8 m) l j k:=by
  intro a e m;induction m with | nil=>intro _ _ _;rfl | cons b post ih=>intro l j k;dsimp only [iL,ck,g9,d8,C6] at ih ⊢;rw [hA,hO,ih (b::l) (lor j b.s1) (lor k b.s0)];rfl
 have aa:∀ a e m l j k,iG a (ck a) e (g9 pz f m) l j k=C5 ls o q a e (d8 m) l j k:=by
  intro a e m;induction m with | nil=>intro _ _ _;rfl | cons b post ih=>intro l j k;dsimp only [iG,ck,g9,d8,C5] at ih ⊢;rw [hA,hO,ih (b::l) (lor j b.s1) (lor k b.s0)];rfl
 have v:∀ a e m l j k,y a (ck a) e (g9 pz f m) l j k=B5 ls q a e (d8 m) l j k:=by
  intro a e m;induction m with | nil=>intro _ _ _;rfl | cons b post ih=>intro l j k;dsimp only [y,ck,g9,d8,B5] at ih ⊢;rw [hO,ih (b::l) (lor j b.s1) (lor k b.s0)];rfl
 have x:∀ a e m l j k,z a (ck a) e (g9 pz f m) l j k=B4 ls o q a e (d8 m) l j k:=by
  intro a e m;induction m with | nil=>intro _ _ _;rfl | cons b post ih=>intro l j k;dsimp only [z,ck,g9,d8,B4] at ih ⊢;rw [hA,hO,ih (b::l) (lor j b.s1) (lor k b.s0)];rfl
 have u:∀ m e h i,d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun a ka _ _ rest ih e h i=>Bool.rec (ih (a::e) (lor h a.s1) (lor i a.s0)) true (iF a ka e rest [] h i)) (g9 pz f m) e h i=E5 o q (d8 m) e h i:=by
  intro m;induction m with | nil=>intro _ _ _;rfl | cons a rest ih=>intro e h i;dsimp only [g9,d8,E5];rw [r,ih (a::e) (lor h a.s1) (lor i a.s0)]
 have t:∀ m e h i,d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun a ka _ _ rest ih e h i=>Bool.rec (ih (a::e) (lor h a.s1) (lor i a.s0)) true (Bool.rec (Bool.rec (iG a ka e rest [] h i) (iL a ka e rest [] h i) (ble a.tt ls)) (iF a ka e rest [] h i) (beq a.tt ls))) (g9 pz f m) e h i=E6 ls o q (d8 m) e h i:=by
  intro m;induction m with | nil=>intro _ _ _;rfl | cons a rest ih=>intro e h i;dsimp only [g9,d8,E6];rw [aa,a1,r,ih (a::e) (lor h a.s1) (lor i a.s0)]
 have s:∀ m e h i,d9.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun a2 ka2 _ _ rest2 ih e h i=>Bool.rec (ih (a2::e) (lor h a2.s1) (lor i a2.s0)) true (Bool.rec (z a2 ka2 e rest2 [] h i) (y a2 ka2 e rest2 [] h i) (ble a2.tt ls))) (g9 pz f m) e h i=E7 ls o q (d8 m) e h i:=by
  intro m;induction m with | nil=>intro _ _ _;rfl | cons a2 rest2 ih=>intro e h i;dsimp only [g9,d8,E7];rw [x,v,ih (a2::e) (lor h a2.s1) (lor i a2.s0)]
 unfold M1 w5;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a rest=>change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=_;have hF:=r a [] rest [] 0 0;dsimp only [iF,ck] at hF;rw [t (a::rest) [] 0 0,s rest [a] a.s1 a.s0,hF];rfl
 . exact u ws [] 0 0
lemma Ke (n f e pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (ka:Bool) (b:E) (kb:Bool) (l h:ℕ) (k m:List E) (i:c8) (tt:ℕ) :
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (G2 n f e pz j ws a b l h k m i tt)
    (v7 n f e pz j ws a b b l h k m i tt)
    kb)
   (Bool.rec (motive:=fun _=>Bool)
    (v7 n f e pz j ws a b a l h k m i tt)
    (o8 n f e pz false j ws a true b true l h k m i tt)
    kb)
   ka =
  o8 n f e pz false j ws a ka b kb l h k m i tt:=by
 cases ka <;> cases kb <;> simp [G2,v7,o8,d7,n8]
lemma Kp (k o f e pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (ka:Bool) (b:E) (kb:Bool) (m h:ℕ) (l n:List E) (i:c8) (tt:ℕ) :
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (G4 k o f e pz j ws a b m h l n i tt)
    (v8 k o f e pz j ws a b b m h l n i tt)
    kb)
   (Bool.rec (motive:=fun _=>Bool)
    (v8 k o f e pz j ws a b a m h l n i tt)
    (o9 k o f e pz false j ws a true b true m h l n i tt)
    kb)
   ka =
  o9 k o f e pz false j ws a ka b kb m h l n i tt:=by
 cases ka <;> cases kb <;> simp [G4,v8,o9,d7,n8]
lemma Z9 (j k f e l ls pz:ℕ) (i:ℕ->ℕ->List E->Bool) (ws:List E) :
  E4 j k f e l ls pz i ws (f1 pz f ws) =
  M0 ls
   (o8 k f e pz (beq l k) i ws)
   (o9 j k f e pz (beq l k) i ws)
   (f1 pz f ws):=by
 unfold E4
 cases h:beq l k
 . change S1 j k f e ls pz i ws (f1 pz f ws)=_
   have h1:S1 j k f e ls pz i ws (f1 pz f ws) =
    M0 ls
     (fun a ka b kb pm1 suf1 pre mid post tt =>
      Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool)
        (G2 k f e pz i ws a b pm1 suf1 pre mid post tt)
        (v7 k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
       (Bool.rec (motive:=fun _=>Bool)
        (v7 k f e pz i ws a b a pm1 suf1 pre mid post tt)
        (o8 k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka)
     (fun a ka b kb pm1 suf1 pre mid post tt =>
      Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool)
        (G4 j k f e pz i ws a b pm1 suf1 pre mid post tt)
        (v8 j k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
       (Bool.rec (motive:=fun _=>Bool)
        (v8 j k f e pz i ws a b a pm1 suf1 pre mid post tt)
        (o9 j k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka)
     (f1 pz f ws):=rfl
   rw [h1];have hA:(fun a ka b kb pm1 suf1 pre mid post tt =>
     Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (G2 k f e pz i ws a b pm1 suf1 pre mid post tt)
       (v7 k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
      (Bool.rec (motive:=fun _=>Bool)
       (v7 k f e pz i ws a b a pm1 suf1 pre mid post tt)
       (o8 k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka) =
     o8 k f e pz false i ws:=by
    funext a ka b kb pm1 suf1 pre mid post tt;exact Ke ..
   have hO:(fun a ka b kb pm1 suf1 pre mid post tt =>
     Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (G4 j k f e pz i ws a b pm1 suf1 pre mid post tt)
       (v8 j k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
      (Bool.rec (motive:=fun _=>Bool)
       (v8 j k f e pz i ws a b a pm1 suf1 pre mid post tt)
       (o9 j k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka) =
     o9 j k f e pz false i ws:=by
    funext a ka b kb pm1 suf1 pre mid post tt;exact Kp ..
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
noncomputable abbrev y7 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E) (isOr:Bool) (a b:E) (pre mid post:List E):Bool :=
 g6 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (g6 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    g6 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    g6 (xor zlo zhi) fun zs1 =>
    g6 (lor (lor (lor (a6 pre) (a6 mid)) (a6 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:E->List E->Bool):Bool :=
      Bool.rec false (g6 (land zlo zs1) fun zs0=>g6 (xor zs1 zs0) fun za0=>Bool.rec (i7 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i1 mid (q4 (d8 post)) fun m=>i1 pre m fun r=>k nw r) (i8 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i1 mid (q4 (d8 post)) fun m=>i1 pre m fun r=>k nw r) isOr) (Bool.rec (m4 tt ws) (m6 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (g6 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (p4 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (Bool.rec false (g6 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (g6 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
theorem Oi (o l e f sz ls pz:ℕ) (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (ag:succ sz=f) :
  E4 o l e (shiftRight e 5) (a4 ws) ls pz m ws (f1 pz e ws)=true ->
   (i3 o l e true f sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have a1:ble (sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1<=f;omega)
 have z:ble sz f=true:=Nat.ble_eq.mpr (by omega)
 have y:ble (succ sz) f=true:=Nat.ble_eq.mpr (by omega)
 have ab:beq sz f=false:=by cases h:beq sz f with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have aa:beq (succ sz) f=true:=Nat.beq_eq.mpr ag;have a2:beq (succ (succ sz)) f=false:=by cases h:beq (succ (succ sz)) f with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (p:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h8 ls a.tt b.tt (if p then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if p then o9 o l e (shiftRight e 5) pz (beq (a4 ws) l) m ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (a6 j) (a6 k)) (a6 i) j k (f1 pz e i) (lor a.tt b.tt)
    else o8 l e (shiftRight e 5) pz (beq (a4 ws) l) m ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (a6 j) (a6 k)) (a6 i) j k (f1 pz e i) (land a.tt b.tt))=true ->
   (j3 o l e true f sz ls pz ws a b a.s1 b.s1 (lor (a6 j) (a6 k)) (g5 j k i) i p).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro p a b j k i t n h
  cases p <;> (
   simp only [o8,o9,false_eq_true,↓reduceIte] at n h;obtain ⟨ah,h⟩:=e8 h;rw [d0,d0,d0,or_eq_true,or_eq_true,or_eq_true] at h;unfold j3;simp only [false_eq_true,↓reduceIte,n,ah,Bool.not_true,a1,z,y,ab,aa,a2,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    k5,any_append,k3,k4,or_eq_true]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=e8 h1
     first | unfold H2 at h1 | unfold H6 at h1
     obtain ⟨hf,h1⟩:=e8 h1;simp only [k5] at hb
     (first | unfold i7 at h1 | unfold i8 at h1)
     simp only [j7,n2] at h1;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k3,k4,or_eq_true];left;left;left;exact and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=e8 h2;obtain ⟨hb,h2⟩:=e8 h2
     simp only [k5] at hb
     first | unfold A8 at h2 | unfold B0 at h2
     obtain ⟨af,h2⟩:=e8 h2;obtain ⟨u,h2⟩:=e8 h2;simp only [k5] at u;obtain ⟨r,h2⟩:=e8 h2;obtain ⟨hf,h2⟩:=e8 h2
     (first | unfold i7 at h2 | unfold i8 at h2);simp only [j7,n2] at h2
     simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k3,k4,or_eq_true]
     first
     | (have hd:=x9 l (f3 e false a b) a j k (f1 pz e i);simp only [f3,false_eq_true,↓reduceIte,n2] at hd;rw [hd] at r)
     | (have hd:=x9 l (f3 e true a b) a j k (f1 pz e i);simp only [f3,false_eq_true,↓reduceIte,n2] at hd;rw [hd] at r)
     left;left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨af,hb⟩,u⟩,and_eq_true_iff.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=e8 h3;obtain ⟨hb,h3⟩:=e8 h3
     simp only [k5] at hb
     first | unfold A8 at h3 | unfold B0 at h3
     obtain ⟨ae,h3⟩:=e8 h3;obtain ⟨u,h3⟩:=e8 h3;simp only [k5] at u;obtain ⟨r,h3⟩:=e8 h3;obtain ⟨hf,h3⟩:=e8 h3
     (first | unfold i7 at h3 | unfold i8 at h3);simp only [j7,n2] at h3
     simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k3,k4,or_eq_true]
     first
     | (have hd:=x9 l (f3 e false a b) b j k (f1 pz e i);simp only [f3,false_eq_true,↓reduceIte,n2] at hd;rw [hd] at r)
     | (have hd:=x9 l (f3 e true a b) b j k (f1 pz e i);simp only [f3,false_eq_true,↓reduceIte,n2] at hd;rw [hd] at r)
     left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨ae,hb⟩,u⟩,and_eq_true_iff.mpr ⟨r,h3⟩⟩
   . obtain ⟨ad,h4⟩:=e8 h4
     have x:a4 ws=l:=Nat.beq_eq.mp ad
     first | unfold R4 at h4 | unfold R7 at h4
     obtain ⟨v,h4⟩:=e8 h4;obtain ⟨ac,h4⟩:=e8 h4;obtain ⟨hf,h4⟩:=e8 h4
     conv at ac=>arg 1;arg 1;rw [<- x]
     (first | unfold i7 at h4 | unfold i8 at h4);simp only [j7,n2] at h4
     simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k3,k4,or_eq_true]
     first
     | (have hc:=(K3 (f3 e false a b) a b j k i).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [<- t] at hc;rw [hc] at ac)
     | (have hc:=(K3 (f3 e true a b) a b j k i).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [<- t] at hc;rw [hc] at ac)
     right;exact and_eq_true_iff.mpr ⟨v,and_eq_true_iff.mpr ⟨ac,h4⟩⟩)
 rw [Z9];rw [Z6 pz e ls _ _
  (fun a b pm1 suf1 _ _ j k i tt=>o8 l e (shiftRight e 5) pz (beq (a4 ws) l) m ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) pm1 suf1 j k (f1 pz e (q4 i)) tt)
  (fun a b pm1 suf1 _ _ j k i tt=>o9 o l e (shiftRight e 5) pz (beq (a4 ws) l) m ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) pm1 suf1 j k (f1 pz e (q4 i)) tt)
  (fun a b pm1 j k i tt=>by simp only [k8])
  (fun a b pm1 j k i tt=>by simp only [k8])
  ws]
 exact R1 o l e f sz ls pz m ws _ _
  (fun a b j k i t n h=>q false a b j k i t n (by simpa only [k8,false_eq_true,↓reduceIte] using h))
  (fun a b j k i t n h=>q true a b j k i t n (by simpa only [k8,↓reduceIte] using h))
theorem Oh (m o e f ls pz:ℕ) (l:ℕ->ℕ->List E->Bool) (ws:List E) :
  T8 m o e (shiftRight e 5) ls pz l ws (g9 pz e ws)=true ->
   (i3 m o e true f f ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have v:ble (sub f 1) f=true:=Nat.ble_eq.mpr (by change f - 1<=f;omega)
 have u:ble f f=true:=Nat.ble_eq.mpr (le_refl _);have t:ble (succ f) f=false:=by cases h:ble (succ f) f with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have y:beq f f=true:=Nat.beq_eq.mpr rfl;have x:beq (succ f) f=false:=by cases h:beq (succ f) f with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (p:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h8 ls a.tt b.tt (if p then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if p then q1 m o e (shiftRight e 5) pz l ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (a6 j) (a6 k)) (a6 i) (lor (a4 j) (a4 k)) (a4 i) j k (g9 pz e i) (lor a.tt b.tt)
    else q9 o e (shiftRight e 5) pz l ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (a6 j) (a6 k)) (a6 i) (lor (a4 j) (a4 k)) (a4 i) j k (g9 pz e i) (land a.tt b.tt))=true ->
   (j3 m o e true f f ls pz ws a b a.s1 b.s1 (lor (a6 j) (a6 k)) (g5 j k i) i p).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro p a b j k i _ n h
  cases p <;> (
   simp only [q9,q1,Q3,Q7,false_eq_true,↓reduceIte] at n h;obtain ⟨ac,h⟩:=e8 h;rw [d0,or_eq_true] at h;unfold j3;simp only [false_eq_true,↓reduceIte,n,ac,Bool.not_true,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    k5,any_append,any_nil,k3,k4,or_eq_true]
   rcases h with h1 | z
   . obtain ⟨hb,h1⟩:=e8 h1;simp only [k5] at hb
     first | unfold S3 at h1 | unfold S4 at h1
     obtain ⟨a1,h1⟩:=e8 h1;simp only [k5] at a1;obtain ⟨a2,h1⟩:=e8 h1;obtain ⟨hf,h1⟩:=e8 h1
     (first | unfold i7 at h1 | unfold i8 at h1);simp only [j7,v3] at h1
     simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,k3,k4,or_eq_true,Bool.or_false]
     first
     | (have hd:=K0 o (f3 e false a b) j k (g9 pz e i);simp only [f3,false_eq_true,↓reduceIte,v3] at hd;rw [hd] at a2)
     | (have hd:=K0 o (f3 e true a b) j k (g9 pz e i);simp only [f3,false_eq_true,↓reduceIte,v3] at hd;rw [hd] at a2)
     rw [d0] at a1;left;left;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨hb,a1⟩,and_eq_true_iff.mpr ⟨a2,h1⟩⟩
   . obtain ⟨_,z⟩:=e8 z
     rw [d0,or_eq_true] at z
     rcases z with h2 | h3
     . obtain ⟨_,h2⟩:=e8 h2;obtain ⟨r,h2⟩:=e8 h2
       first | unfold D3 at h2 | unfold D5 at h2
       obtain ⟨ab,h2⟩:=e8 h2;obtain ⟨hf,h2⟩:=e8 h2
       (first | unfold i7 at h2 | unfold i8 at h2);simp only [j7,v3] at h2
       simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,k3,k4,or_eq_true,Bool.or_false]
       first
       | (have hc:=(y3 (f3 e false a b) a j k i).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [hc] at r)
       | (have hc:=(y3 (f3 e true a b) a j k i).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [hc] at r)
       left;right;exact and_eq_true_iff.mpr ⟨ab,and_eq_true_iff.mpr ⟨r,h2⟩⟩
     . obtain ⟨_,h3⟩:=e8 h3;obtain ⟨r,h3⟩:=e8 h3
       first | unfold D3 at h3 | unfold D5 at h3
       obtain ⟨aa,h3⟩:=e8 h3;obtain ⟨hf,h3⟩:=e8 h3
       (first | unfold i7 at h3 | unfold i8 at h3);simp only [j7,v3] at h3
       simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,k3,k4,or_eq_true,Bool.or_false]
       first
       | (have hc:=(y3 (f3 e false a b) b j k i).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [hc] at r)
       | (have hc:=(y3 (f3 e true a b) b j k i).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [hc] at r)
       right;exact and_eq_true_iff.mpr ⟨aa,and_eq_true_iff.mpr ⟨r,h3⟩⟩)
 change M1 ls (q9 o e (shiftRight e 5) pz l ws)
  (q1 m o e (shiftRight e 5) pz l ws) (g9 pz e ws)=true->_
 rw [Z7 pz e ls _ _
  (fun a b pm1 suf1 pm0 suf0 j k i tt=>q9 o e (shiftRight e 5) pz l ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) pm1 suf1 pm0 suf0 j k (g9 pz e (q4 i)) tt)
  (fun a b pm1 suf1 pm0 suf0 j k i tt=>q1 m o e (shiftRight e 5) pz l ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) pm1 suf1 pm0 suf0 j k (g9 pz e (q4 i)) tt)
  (fun a b pm1 pm0 j k i tt=>by simp only [k8])
  (fun a b pm1 pm0 j k i tt=>by simp only [k8])
  ws]
 exact R1 m o e f f ls pz l ws _ _
  (fun a b j k i hws n h=>q false a b j k i hws n (by simpa only [k8,false_eq_true,↓reduceIte] using h))
  (fun a b j k i hws n h=>q true a b j k i hws n (by simpa only [k8,↓reduceIte] using h))
theorem Oj (m q f e sz ls pz:ℕ) (k:ℕ->ℕ->List E->Bool) (ws:List E)
  (hsz:succ sz < e) :
  I0 m q f (shiftRight f 5) ls pz (beq (succ (succ sz)) e) k ws (d8 ws)=true ->
   (i3 m q f true e sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have v:ble (sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1<=e;omega)
 have u:ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have t:ble (succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:beq (succ sz) e=false:=by cases h:beq (succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (l:Bool) a b n o i,
   ws=n.reverse++a::(o.reverse++b::i) ->
   h8 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   y7 m q f e sz pz k ws l a b n o i=true ->
   (j3 m q f true e sz ls pz ws a b a.s1 b.s1 (lor (a6 n) (a6 o)) (g5 n o i) i l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b n o i _ j h
  cases l <;> (
   simp only [y7,false_eq_true,↓reduceIte] at j h;rw [c0] at h;obtain ⟨a2,h⟩:=e8 h;rw [c0,c0,c0,c0,d0,d0,d0,or_eq_true,or_eq_true,or_eq_true] at h;unfold j3;simp only [false_eq_true,↓reduceIte,j,a2,Bool.not_true,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    k5,any_append,k3,k4,or_eq_true]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=e8 h1;obtain ⟨hf,h1⟩:=e8 h1
     simp only [k5] at hb;rw [c0,c0] at h1;(first | unfold i7 at h1 | unfold i8 at h1);simp only [c0,j7,k8] at h1;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k3,k4,or_eq_true];left;left;left;exact and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=e8 h2;simp only [k5] at hb;rw [c0] at h2;obtain ⟨a1,h2⟩:=e8 h2;obtain ⟨hf,h2⟩:=e8 h2
     rw [c0,c0] at h2;(first | unfold i7 at h2 | unfold i8 at h2);simp only [c0,j7,k8] at h2;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k3,k4,or_eq_true];left;left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨a1,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=e8 h3;simp only [k5] at hb;rw [c0] at h3;obtain ⟨z,h3⟩:=e8 h3;obtain ⟨hf,h3⟩:=e8 h3
     rw [c0,c0] at h3;(first | unfold i7 at h3 | unfold i8 at h3);simp only [c0,j7,k8] at h3;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k3,k4,or_eq_true];left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨z,hb⟩,h3⟩
   . rw [c0] at h4;obtain ⟨r,h4⟩:=e8 h4;obtain ⟨hf,h4⟩:=e8 h4
     rw [c0,c0] at h4;(first | unfold i7 at h4 | unfold i8 at h4);simp only [c0,j7,k8] at h4;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k3,k4,or_eq_true];right;rw [and_eq_true];refine ⟨r,?_⟩
     cases hc:beq (succ (succ sz)) e
     . simp only [hc,false_eq_true,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨aa,h4⟩:=e8 h4;exact and_eq_true_iff.mpr ⟨aa,h4⟩)
 unfold I0;exact R1 m q f e sz ls pz k ws _ _
  (fun a b n o i hws j h=>p false a b n o i hws j (by simpa only [y7,c0,false_eq_true,↓reduceIte] using h))
  (fun a b n o i hws j h=>p true a b n o i hws j (by simpa only [y7,c0,↓reduceIte] using h))
theorem Nw (i target k j f k2:ℕ) (p:Bool×g8) :
  j4 i target k j f (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (t6 target p.2.ws||(m2 i j f (succ (succ k2)) p).any
    (fun q=>j4 i target k j f (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases hnb:p.1
 . unfold j4 m2
   simp only [hnb,false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,K8];unfold M2;simp only [c0,d0,M7,l6,or_eq_true];intro h
   rcases h with hg | e
   . exact Or.inl hg
   . right
     obtain ⟨m,e⟩:=e8 e;obtain ⟨l,e⟩:=e8 e;simp only [l,↓reduceIte,List.any_map,Function.comp_def]
     cases hsz:beq (g1 p.2.ws) (succ (succ (succ (succ k2))))
     . rw [hsz] at e
       have s:g1 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=Nat.ble_eq.mp m;have hne:g1 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw [Nat.beq_eq.mpr he] at hsz;cases hsz
        omega
       rw [Ag i j f (succ (succ (succ k2))) (g1 p.2.ws) p.2.ls p.2.pz _ p.2.ws s] at e;exact e
     . rw [hsz] at e
       rw [Nat.beq_eq.mp hsz];rw [K9 i j f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold j4 m2
   simp only [hnb,↓reduceIte,Bool.not_true,Bool.false_or,K8];unfold M8;simp only [c0,d0,M7,Az,Aw,Av,l6,or_eq_true];intro h
   rcases h with hg | e
   . exact Or.inl hg
   . right
     obtain ⟨m,e⟩:=e8 e;have hle_all:g1 p.2.ws<=succ (succ (succ (succ k2))):=Nat.ble_eq.mp m
     cases hszT:beq (g1 p.2.ws) (succ (succ (succ (succ k2))))
     . rw [hszT] at e
       simp only [hszT,↓reduceIte,false_eq_true,any_append,List.any_map,Function.comp_def,or_eq_true];have hneT:g1 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw [Nat.beq_eq.mpr he] at hszT;cases hszT
       cases hsz0:beq (g1 p.2.ws) (succ (succ (succ k2)))
       . rw [hsz0] at e
         have hne0:g1 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw [Nat.beq_eq.mpr he] at hsz0;cases hsz0
         cases hsz1:beq (succ (g1 p.2.ws)) (succ (succ (succ k2)))
         . rw [hsz1] at e
           rw [or_eq_true] at e;have hne1:succ (g1 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw [Nat.beq_eq.mpr he] at hsz1;cases hsz1
           have r:succ (g1 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases e with hb | hu
           . left;exact Oj i j f (succ (succ (succ k2))) (g1 p.2.ws) p.2.ls p.2.pz _ p.2.ws r hb
           . right;exact R2 i j f (b8 false p.2.ws) (succ (succ (succ k2))) (g1 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw [hsz1] at e
           rw [or_eq_true] at e;have n:succ (g1 p.2.ws)=succ (succ (succ k2)):=Nat.beq_eq.mp hsz1
           rcases e with hb | hu
           . left;exact Oi i j f (succ (succ (succ k2))) (g1 p.2.ws) p.2.ls p.2.pz _ p.2.ws n (by simpa [l6] using hb)
           . right;exact R2 i j f (b8 false p.2.ws) (succ (succ (succ k2))) (g1 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw [hsz0] at e
         rw [or_eq_true] at e;have o:g1 p.2.ws=succ (succ (succ k2)):=Nat.beq_eq.mp hsz0
         rcases e with hb | hu
         . left;rw [o];exact Oh i j f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have t:false=ble (succ (g1 p.2.ws)) (succ (succ (succ k2))):=by
            cases hb2:ble (succ (g1 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=Nat.ble_eq.mp hb2;omega
           exact R2 i j f (b8 false p.2.ws) (succ (succ (succ k2))) (g1 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) t p.2.ws [] hu
     . rw [hszT] at e
       obtain ⟨l,e⟩:=e8 e;simp only [hszT,l,↓reduceIte,List.any_map,Function.comp_def];rw [Nat.beq_eq.mp hszT];rw [K9 i j f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
theorem v6 (i target f l e k2:ℕ) (ps:List (Bool×g8))
  (k:ps.all (fun p=>!t6 target p.2.ws)=true)
  (j:(ps.flatMap (m2 i l e (succ (succ k2)))).all
   (fun q=>!j4 i target f l e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!j4 i target f l e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at k j ⊢;intro p hp;have hg:t6 target p.2.ws=false:=by simpa using k p hp
 rw [Bool.not_eq_true']
 cases h:j4 i target f l e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso
   have m:=Nw i target f l e k2 p h;rw [hg,Bool.false_or,List.any_eq_true] at m;obtain ⟨q,hq,n⟩:=m;have hm:q ∈ ps.flatMap (m2 i l e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩
   have:=j q hm
   simp [n] at this
theorem Kk (h target f k e k2:ℕ) (rs:List g8)
  (j:rs.all (fun s=>!t6 target s.ws)=true)
  (i:(rs.flatMap (fun s=>m2 h k e (succ (succ k2)) (true,s))).all
   (fun q=>!j4 h target f k e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!j4 h target f k e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=v6 h target f k e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using j)
  (by simpa [List.flatMap_map,Function.comp] using i)
 simpa [List.all_map,Function.comp] using h1
def e6 (ws:List E):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def v5 (h e f k:ℕ) (l:List E):Bool:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub f (e6 l)) e) e&&beq (b8 (!beq l.length (k+1)) l) h&&(if beq l.length k then p4 h l else true)
end FastEval
section Soundness
def H7 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,b4 x l<=1/\(b4 x l=1->P l)
structure d4 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=p7 pairs w.tt
 hhi:w.hi=p6 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:H7 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:H7 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=m1 lanes.length^^^w.c
lemma k9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:d4 M pairs lanes w) :
  H7 w.c lanes.length (fun l=>f0 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r0 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,n5];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=T2 i f;refine ⟨h1,fun he=>(t1 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (h ha)
 . exact Or.inr (e hb)
lemma m0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:d4 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,r4,r3];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma l8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:d4 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,r4,r3];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma u0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:d4 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_xor,r4,r3];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Md {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:d4 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_xor,Nat.testBit_land]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Oy {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:d4 M pairs lanes a) (hb:d4 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d4 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m1 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q2,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Ou]
 . rw [ha.hhi,hb.hhi,Os]
 . refine ⟨r0 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [n5];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=T2 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q2]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨r9 ha.hb.1,fun l hl=>?_⟩
   rw [t4];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=M3 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q2,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Px {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:d4 M pairs lanes a) (hb:d4 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d4 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m1 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [r5,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Pv]
 . rw [ha.hhi,hb.hhi,Pa]
 . refine ⟨r9 ha.ha.1,fun l hl=>?_⟩
   rw [t4];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=M3 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [r5,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r0 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [n5];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=T2 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [r5]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,y4 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,y4 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Oz {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (i:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (e:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:d4 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  d4 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub;simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢;revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Ov (fun pq h=>(i pq h).1)]
 . rw [ha.hhi,Ot (fun pq h=>(i pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,r4,r3]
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
   dsimp only;rw [G8 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩;have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [G8 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
 . exact ha.hnc
lemma Nd {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E} {pz:ℕ}
  (s:∀ p ∈ lanes,p.1≠0)
  (ha:d4 M pairs lanes a) (hb:d4 M pairs lanes b)
  (i:pz < 64^lanes.length)
  (f:∀ l < lanes.length,32<=b4 pz l)
  (q:∀ l < lanes.length,b4 pz l<=62)
  (m:Bool) :
  (if m then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have j:∀ (w:E),d4 M pairs lanes w->∀ l < lanes.length,¬(b4 w.a l=1/\b4 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩;have v:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact s _ v (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ Aj (Q2 _) (k9 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ Aj (Q2 _) (k9 hb).1;have r:a.c < 64^lanes.length:=(k9 ha).1;have hbc_lt:b.c < 64^lanes.length:=(k9 hb).1;have hadd:=P2 lanes.length pz (a.c&&&b.c) i (r9 r) (fun l hl=>by
  rw [t4];have:=q l hl;have:=((k9 ha).2 l hl).1;have:=((k9 hb).2 l hl).1
  have:=(M3 (by omega:b4 a.c l<=1) (by omega:b4 b.c l<=1)).1;omega)
 cases m <;> simp only [↓reduceIte,false_eq_true,h9,i0]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have k:d < 64^lanes.length:=r0 (r9 ha.ha.1) (r9 hb.ha.1);have h:zc < 64^lanes.length:=r0 (r0 ha.ha.1 hb.ha.1) (r9 ha.hb.1);have e:∀ l < lanes.length,b4 d l<=1/\b4 d l+b4 (a.c&&&b.c) l=b4 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=j a ha l hl;have h6:=j b hb l hl;have hbit:=Mf h1 h2 h3 h4 h5 h6;have o:b4 a.nc l=1^^^(b4 a.a l|||b4 a.b l):=by
     rw [ha.hnc,ha.hc,H1,G0 _ _ hl,n5]
    have n:b4 b.nc l=1^^^(b4 b.a l|||b4 b.b l):=by
     rw [hb.hnc,hb.hc,H1,G0 _ _ hl,n5]
    have u:b4 a.c l=b4 a.a l|||b4 a.b l:=by rw [ha.hc,n5]
    have t:b4 b.c l=b4 b.a l|||b4 b.b l:=by rw [hb.hc,n5]
    simpa [d,zc,n5,t4,o,n,u,t] using hbit
   have hsub1:=k7 lanes.length pz d i k (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have hsub2:=k7 lanes.length (pz+(a.c&&&b.c)) zc hadd.1 h (fun l hl=>by
    rw [hadd.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Z4 lanes.length _ _ hsub1.1 hsub2.1 (fun l hl=>by
    change b4 (pz - d) l=b4 (pz+(a.c&&&b.c) - zc) l;rw [hsub1.2 l hl,hsub2.2 l hl,hadd.2 l hl]
    have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have k:d < 64^lanes.length:=r0 (r9 ha.hb.1) (r9 hb.hb.1);have h:zc < 64^lanes.length:=r0 (r9 ha.ha.1) (r0 ha.hb.1 hb.hb.1);have e:∀ l < lanes.length,b4 d l<=1/\b4 d l+b4 (a.c&&&b.c) l=b4 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=j a ha l hl;have h6:=j b hb l hl;have hbit:=Mk h1 h2 h3 h4 h5 h6;have o:b4 a.nc l=1^^^(b4 a.a l|||b4 a.b l):=by
     rw [ha.hnc,ha.hc,H1,G0 _ _ hl,n5]
    have n:b4 b.nc l=1^^^(b4 b.a l|||b4 b.b l):=by
     rw [hb.hnc,hb.hc,H1,G0 _ _ hl,n5]
    have u:b4 a.c l=b4 a.a l|||b4 a.b l:=by rw [ha.hc,n5]
    have t:b4 b.c l=b4 b.a l|||b4 b.b l:=by rw [hb.hc,n5]
    simpa [d,zc,n5,t4,o,n,u,t] using hbit
   have hsub1:=k7 lanes.length pz d i k (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have hsub2:=k7 lanes.length (pz+(a.c&&&b.c)) zc hadd.1 h (fun l hl=>by
    rw [hadd.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Z4 lanes.length _ _ hsub1.1 hsub2.1 (fun l hl=>by
    change b4 (pz - d) l=b4 (pz+(a.c&&&b.c) - zc) l;rw [hsub1.2 l hl,hsub2.2 l hl,hadd.2 l hl]
    have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Kf {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:d4 M pairs lanes a) (hb:d4 M pairs lanes b) (e:Bool) :
  ∀ l < lanes.length,
   let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b4 (a.c&&&b.c) l<=b4 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,false_eq_true,t4,n5]
 . exact Kw h1 h2 h3 h4
 . exact Lg h1 h2 h3 h4
lemma On (M p q a b z:ℕ) (hz:z ∈ e1 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [e1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Ox (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ f2 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [f2,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma D8 (M p q a b z:ℕ) (hz:z ∈ e1 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [e1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Od (M p q a b z:ℕ) (hz:z ∈ e1 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [e1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma D1 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List E} (f:∀ w ∈ ws,d4 M pairs lanes w)
  (h:i4 (e1 M) (f2 M) target nu zs (ws.map E.tt).toFinset) :
  b8 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [l4,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have i:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Ju (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    i (On M pairs[r].1 pairs[r].2) (Ox M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [l8 (f w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e0 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at e;rw [l8 (f w hw)] at e;simp [hr] at e
lemma P7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (f:∀ w ∈ ws,d4 M pairs lanes w)
  (h:i4 (e1 M) (f2 M) target 0 zs (ws.map E.tt).toFinset) :
  b8 false ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [l4,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have i:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩;obtain ⟨t,ht,hd⟩:=Jw (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    i (D8 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [m0 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e0 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at e;rw [m0 (f w hw)] at e;simp [hr] at e
lemma A4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List E} (j:(ws.map E.tt).Nodup)
  (i:∀ w ∈ ws,d4 M pairs lanes w)
  (h:i4 (e1 M) (f2 M) target nu zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  b8 false ws=2^pairs.length - 1:=by
 have hcard_le:=n0 h;rw [List.toFinset_card_of_nodup j,List.length_map,hc] at hcard_le;have f:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r;rw [l4,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have l:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩;obtain ⟨t,ht,hd⟩:=P6 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    l (D8 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup j,List.length_map,hc,f])
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [m0 (i w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e0 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at e;rw [m0 (i w hw)] at e;simp [hr] at e
theorem O9 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),i4 (e1 M) (f2 M) target nu zs s->s.card=zs.length ->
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
    have htcard:=n0 q;rw [Finset.card_insert_of_notMem p] at htcard;have hs':s=insert a (insert b rest):=by rw [hs];ext x;simp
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
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have hpr:=hp _ (List.getElem_mem hr);obtain ⟨w,hw,hd⟩:=P6 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (D8 M pairs[r].1 pairs[r].2) q j
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases D8 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases D8 M pairs[r].1 pairs[r].2 a b w hz a2 with h1 | h2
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
                rcases Od M pairs[r].1 pairs[r].2 a b w hz a1 with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [t,hw],a1⟩
        . have f:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>ab (he ▸ hu))
          have e:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>aa (he ▸ hu));exact ⟨R',S',f.trans (fun u hu=>hs' ▸ by simp [hu]),e.trans (fun u hu=>hs' ▸ by simp [hu]),l,o⟩
  . have p:z ∉ rest:=fun hm=>n (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=n0 q;rw [Finset.card_insert_of_notMem p] at htcard;have hs':s=insert a rest:=by rw [hs];ext x;simp
    have i:a ∉ rest:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [length_cons] at hc;omega
    have ai:s.card=rest.card+1:=by rw [hs',Finset.card_insert_of_notMem i]
    have j:(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem p];simp only [length_cons] at hc;omega
    have ag:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1;refine ⟨rest,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have hpr:=hp _ (List.getElem_mem hr);obtain ⟨w,hw,hd⟩:=P6 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (D8 M pairs[r].1 pairs[r].2) q j
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [ag,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma Y9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List E) (j:∀ w ∈ ws,d4 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map E.tt).toFinset) (hS:S ⊆ (ws.map E.tt).toFinset) (l:Disjoint R S)
  (t:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  p4 (2^pairs.length - 1) ws=true:=by
 rw [R9,and_eq_true]
 set m60:=2^pairs.length - 1
 set once:=m60^^^g0 ws
 have q:∀ w ∈ ws,land once w.s0≠0->w.tt ∈ R:=by
  intro w hw s;have v:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra hno;push Not at hno
   apply s;apply Nat.eq_of_testBit_eq;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (hno r)
   rw [h9,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=v;rw [Nat.testBit_land,and_eq_true] at e;have hws0:=e.2;rw [m0 (j w hw)] at hws0;split_ifs at hws0 with hr;rw [and_eq_true,Bool.not_eq_true'] at hws0;have h:w.s1.testBit r=true:=by rw [l8 (j w hw)];simp [hr,hws0.1,hws0.2]
  have i:(g0 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hr,decide_true] at ho
   cases hd:(g0 ws).testBit r <;> simp [hd] at ho ⊢
  rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
  . obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
    have hw'_s1:w'.s1.testBit r=true:=by rw [l8 (j w' hw')];simp [hr,f,k]
    have heq:=K5 ws r i w hw w' hw' h hw'_s1;exact heq ▸ hu
  . exfalso
    obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l8 (j w' hw')];simp [hr,f,k]
    have heq:=K5 ws r i w hw w' hw' h hw'_s1;rw [<- heq,hws0.1] at f;cases f
 have p:∀ w ∈ ws,land once w.a0≠0->w.tt ∈ S:=by
  intro w hw s;have v:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra hno;push Not at hno
   apply s;apply Nat.eq_of_testBit_eq;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (hno r)
   rw [h9,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=v;rw [Nat.testBit_land,and_eq_true] at e;have hwa0:=e.2;rw [u0 (j w hw)] at hwa0;split_ifs at hwa0 with hr;rw [and_eq_true,Bool.not_eq_true'] at hwa0;have h:w.s1.testBit r=true:=by rw [l8 (j w hw)];simp [hr,hwa0.1,hwa0.2]
  have i:(g0 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hr,decide_true] at ho
   cases hd:(g0 ws).testBit r <;> simp [hd] at ho ⊢
  rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
  . exfalso
    obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l8 (j w' hw')];simp [hr,f,k]
    have heq:=K5 ws r i w hw w' hw' h hw'_s1;rw [<- heq,hwa0.1] at f;cases f
  . obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
    have hw'_s1:w'.s1.testBit r=true:=by rw [l8 (j w' hw')];simp [hr,f,k]
    have heq:=K5 ws r i w hw w' hw' h hw'_s1;exact heq ▸ hu
 constructor
 . rw [List.all_eq_true];intro w hw
   unfold E2;rw [or_eq_true]
   by_cases h1:land once w.s0=0
   . exact Or.inl (Nat.beq_eq.mpr h1)
   . right;apply Nat.beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp l (q w hw h1) (p w hw h2)
 . rw [Nat.beq_eq];apply Nat.eq_of_testBit_eq;intro r
   rw [Lk,Nat.testBit_two_pow_sub_one]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,List.any_eq_true]
     rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
       refine ⟨w,hw,?_⟩;have m:beq (land once w.a0) 0=true:=Nat.beq_eq.mpr (by
        by_contra s;exact Finset.disjoint_left.mp l hu (p w hw s))
       unfold w7;simp only [m,↓reduceIte]
       by_cases n:beq (land once w.s0) 0=true
       . simp only [n,↓reduceIte];rw [l8 (j w hw)];simp [hr,f,k]
       . simp only [n,false_eq_true,↓reduceIte];rw [m0 (j w hw)];simp [hr,f,k]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
       refine ⟨w,hw,?_⟩;have n:beq (land once w.s0) 0=true:=Nat.beq_eq.mpr (by
        by_contra s;exact Finset.disjoint_right.mp l hu (q w hw s))
       unfold w7;simp only [n,↓reduceIte]
       by_cases m:beq (land once w.a0) 0=true
       . simp only [m,↓reduceIte];rw [l8 (j w hw)];simp [hr,f,k]
       . simp only [m,false_eq_true,↓reduceIte];rw [u0 (j w hw)];simp [hr,f,k]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(w7 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,o⟩:=List.any_eq_true.mp ha
       unfold w7 at o;split_ifs at o
       . rw [l8 (j w hw)] at o;simp [hr] at o
       . rw [u0 (j w hw)] at o;simp [hr] at o
       . rw [m0 (j w hw)] at o;simp [hr] at o
lemma P3 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List E} (j:(ws.map E.tt).Nodup)
  (i:∀ w ∈ ws,d4 M pairs lanes w)
  (h:i4 (e1 M) (f2 M) target nu zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  p4 (2^pairs.length - 1) ws=true:=by
 have hcard_le:=n0 h;rw [List.toFinset_card_of_nodup j,List.length_map,hc] at hcard_le
 by_cases htight:zs.length+1=k
 . have hcut0:=A4 hp j i h (Nat.le_refl _) (by omega)
   refine Y9 ws i (ws.map E.tt).toFinset ∅ (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have hbit:=congrArg (fun x=>x.testBit r) hcut0;rw [l4,Nat.testBit_two_pow_sub_one] at hbit;simp only [hr,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,e⟩:=hbit;change w.s0.testBit r=true at e;rw [m0 (i w hw)] at e;simp only [hr,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at e;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have l:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,f,m⟩ :=
    O9 hp zs nu (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup j,List.length_map,hc,l])
   exact Y9 ws i R S hR hS f m
lemma Ll {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw:E} {r:List E} (v:((nw::r).map E.tt).Nodup)
  (t:∀ w ∈ nw::r,d4 M pairs lanes w)
  (h:i4 (e1 M) (f2 M) target nu zs ((nw::r).map E.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (b8 true r) nw.s0) (2^pairs.length - 1) ||
   beq (lor (b8 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have hcard_le:=n0 h;rw [List.toFinset_card_of_nodup v,List.length_map,hc] at hcard_le;have n:∃ R S:Finset ℕ,R ⊆ ((nw::r).map E.tt).toFinset/\S ⊆ ((nw::r).map E.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have hcut0:=A4 hp v t h (Nat.le_refl _) (by omega)
    refine ⟨((nw::r).map E.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have hbit:=congrArg (fun x=>x.testBit i) hcut0;rw [l4,Nat.testBit_two_pow_sub_one] at hbit;simp only [hi,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,j⟩:=hbit;change w.s0.testBit i=true at j;rw [m0 (t w hw)] at j;simp only [hi,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at j;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),j.1,j.2⟩
  . exact O9 hp zs nu _ h (by rw [List.toFinset_card_of_nodup v,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,s,q⟩:=n;have hwf_nw:=t nw (by simp)
 have e:∀ w ∈ r,d4 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have p:∀ i,pairs.length<=i->(b8 true r).testBit i=false:=fun i hi=>by
  rw [l4];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l8 (e w hw)];simp [show ¬ i < pairs.length by omega]
 rw [or_eq_true,Nat.beq_eq,Nat.beq_eq]
 by_cases o:nw.tt ∈ R
 . left;apply Nat.eq_of_testBit_eq;intro i
   rw [i0,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,or_eq_true]
     rcases q i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
       rcases mem_cons.mp hw with rfl | f
       . right;rw [m0 hwf_nw];simp [hi,m,l]
       . left;rw [l4,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l8 (e w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
       rcases mem_cons.mp hw with rfl | f
       . exact absurd hu (Finset.disjoint_left.mp s o)
       . left;rw [l4,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l8 (e w f)];simp [hi,m,l]
   . simp only [hi,decide_false,p i (Nat.le_of_not_lt hi),Bool.false_or]
     rw [m0 hwf_nw];simp [hi]
 . right;apply Nat.eq_of_testBit_eq;intro i
   rw [i0,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,or_eq_true]
     rcases q i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
       rcases mem_cons.mp hw with rfl | f
       . exact absurd hu o
       . left;rw [l4,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l8 (e w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
       rcases mem_cons.mp hw with rfl | f
       . right;rw [u0 hwf_nw];simp [hi,m,l]
       . left;rw [l4,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l8 (e w f)];simp [hi,m,l]
   . simp only [hi,decide_false,p i (Nat.le_of_not_lt hi),Bool.false_or]
     rw [u0 hwf_nw];simp [hi]
lemma Af {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw kw:E} {r:List E} (v:((nw::kw::r).map E.tt).Nodup)
  (q:∀ w ∈ nw::kw::r,d4 M pairs lanes w)
  (h:i4 (e1 M) (f2 M) target nu zs ((nw::kw::r).map E.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  z7 (2^pairs.length - 1) (b8 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have hcard_le:=n0 h;rw [List.toFinset_card_of_nodup v,List.length_map,hc] at hcard_le;have o:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map E.tt).toFinset/\S ⊆ ((nw::kw::r).map E.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have hcut0:=A4 hp v q h (Nat.le_refl _) (by omega)
    refine ⟨((nw::kw::r).map E.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have hbit:=congrArg (fun x=>x.testBit i) hcut0;rw [l4,Nat.testBit_two_pow_sub_one] at hbit;simp only [hi,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,j⟩:=hbit;change w.s0.testBit i=true at j;rw [m0 (q w hw)] at j;simp only [hi,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at j;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),j.1,j.2⟩
  . exact O9 hp zs nu _ h (by rw [List.toFinset_card_of_nodup v,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,f,z⟩:=o;have hwf_nw:=q nw (by simp)
 have hwf_kw:=q kw (by simp)
 have l:∀ w ∈ r,d4 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have y:∀ i,pairs.length<=i->(b8 true r).testBit i=false:=fun i hi=>by
  rw [l4];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l8 (l w hw)];simp [show ¬ i < pairs.length by omega]
 have e:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (b8 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 a1 a2 aa ab;apply Nat.eq_of_testBit_eq;intro i;rw [i0,i0,Nat.testBit_lor,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,or_eq_true]
    rcases z i hi with ⟨u,hu,n,m⟩ | ⟨u,hu,n,m⟩
    . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
      rcases mem_cons.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (a2 rfl)
        . left;right;simp only [↓reduceIte,false_eq_true];rw [m0 hwf_nw];simp [hi,n,m]
      . rcases mem_cons.mp hw' with rfl | p
        . cases b2;· exact absurd hu (ab rfl)
          . right;simp only [↓reduceIte,false_eq_true];rw [m0 hwf_kw];simp [hi,n,m]
        . left;left;rw [l4,List.any_eq_true];refine ⟨w,p,?_⟩
          change w.s1.testBit i=true;rw [l8 (l w p)];simp [hi,n,m]
    . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
      rcases mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,false_eq_true];rw [u0 hwf_nw];simp [hi,n,m]
        . exact absurd hu (a1 rfl)
      . rcases mem_cons.mp hw' with rfl | p
        . cases b2;· right;simp only [↓reduceIte,false_eq_true];rw [u0 hwf_kw];simp [hi,n,m]
          . exact absurd hu (aa rfl)
        . left;left;rw [l4,List.any_eq_true];refine ⟨w,p,?_⟩
          change w.s1.testBit i=true;rw [l8 (l w p)];simp [hi,n,m]
  . simp only [hi,decide_false,y i (Nat.le_of_not_lt hi),Bool.false_or]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,false_eq_true]
    . rw [u0 hwf_nw,u0 hwf_kw];simp [hi]
    . rw [u0 hwf_nw,m0 hwf_kw];simp [hi]
    . rw [m0 hwf_nw,u0 hwf_kw];simp [hi]
    . rw [m0 hwf_nw,m0 hwf_kw];simp [hi]
 unfold z7;simp only [c0,d0,or_eq_true,Nat.beq_eq]
 by_cases s:nw.tt ∈ R <;> by_cases t:kw.tt ∈ R
 . left;exact e true true (fun _=>Finset.disjoint_left.mp f s) (by simp) (fun _=>Finset.disjoint_left.mp f t) (by simp)
 . right;left;exact e true false (fun _=>Finset.disjoint_left.mp f s) (by simp) (by simp) (fun _=>t)
 . right;right;left;exact e false true (by simp) (fun _=>s) (fun _=>Finset.disjoint_left.mp f t) (by simp)
 . right;right;right;exact e false false (by simp) (fun _=>s) (by simp) (fun _=>t)
lemma P8 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (j:(ws.map E.tt).Nodup)
  (h:i4 (e1 M) (f2 M) target nb.toNat zs (ws.map E.tt).toFinset) (t:zs.length<=1) :
  t7 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=K4 j h;simp [t7,d0,ha]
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
     simp only [e1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [t7,d0,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only [t7,d0,or_eq_true,Nat.beq_eq,h9];left;rw [h1,h2,Nat.and_comm,<- he]
       . simp only [t7,d0,or_eq_true,Nat.beq_eq,i0];right;rw [h1,h2,Nat.or_comm,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z rest={target} at f;have k:z ∉ rest:=fun hm=>i (hs ▸ Finset.mem_union_right _ hm);have m:rest=∅:=by
      have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem k,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=target:=Finset.singleton_injective (by simpa using f)
     subst l;have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=K4 j hs';simp only [f2,Finset.mem_filter,Finset.mem_singleton] at hz;have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [<- Nat.xor_assoc] using this.symm
     simp [t7,d0,hx,u]
lemma Z8 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (bg:(ws.map E.tt).Nodup) (ap:∀ w ∈ ws,w.tt&&&M=w.tt) (bf:target≠0) (be:target≠M)
  (h:i4 (e1 M) (f2 M) target nb.toNat zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  w8 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha;simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_xor] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length<=1
 . have hr1:=P8 bg h h1
   cases ws with
   | nil=>simp [t7] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [w8,t7] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [t7,d0,or_eq_true,Nat.beq_eq] at hr1;simp only [w8,c0,d0,or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [t7] at hr1
 . have an:zs.length=2:=by omega
   have hcard_ws:=n0 h;rw [List.toFinset_card_of_nodup bg,List.length_map,an] at hcard_ws
   match zs,an with
   | [z1,z2],_ =>
    have bm:∃ isU1 isU2 s1 h7,
      isU1.toNat+isU2.toNat<=nb.toNat /\
      p0 (e1 M) (f2 M) isU1 (ws.map E.tt).toFinset z1 s1 /\
      p0 (e1 M) (f2 M) isU2 s1 z2 h7/\h7={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨h7,⟨ao,ah⟩ | ⟨bo,ao,ah⟩⟩⟩ | ⟨bp,hs1,⟨h7,⟨ao,ah⟩ | ⟨bo,ao,ah⟩⟩⟩⟩
     . exact ⟨false,false,s1,h7,by simp,hs1,ao,ah⟩
     . exact ⟨false,true,s1,h7,by simp;omega,hs1,ao,ah⟩
     . exact ⟨true,false,s1,h7,by simp;omega,hs1,ao,ah⟩
     . exact ⟨true,true,s1,h7,by cases nb <;> simp at bp bo,hs1,ao,ah⟩
    obtain ⟨isU1,isU2,s1,h7,a2,⟨A1,rest1,s,b2,hs0,rfl⟩,⟨A2,rest2,o,b1,hs1,rfl⟩,ah⟩:=bm;have bk:z2 ∉ rest2:=fun hm=>b1 (hs1 ▸ Finset.mem_union_right _ hm);have bl:rest2=∅:=by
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
       simp only [e1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m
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
       simp only [e1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at ag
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
       obtain ⟨w,hw,ab⟩:=a1;simp only [e1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m;have al:target=z1&&&w\/target=z1|||w:=by
        rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m.1
        . rcases m.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [w8,c0,d0,or_eq_true,Nat.beq_eq,h9,i0]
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
        simp only [w8,c0,d0,or_eq_true,Nat.beq_eq,h9,i0,q5]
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
        obtain ⟨w,hw,ab⟩:=a1;simp only [e1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m;have al:target=z1&&&w\/target=z1|||w:=by
         rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact m.1
         . rcases m.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [w8,c0,d0,or_eq_true,Nat.beq_eq,h9,i0,q5]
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
       simp only [e1,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at ag m;have al:target=z1&&&c\/target=z1|||c:=by
        rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m.1
        . rcases m.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [w8,c0,d0,or_eq_true,Nat.beq_eq,h9,i0];have bh:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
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
def g4 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>b4 w.c l).sum
lemma Kn {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (f:(ws.map E.tt).Nodup) (h:∀ w ∈ ws,d4 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  g4 ws l<=((ws.map E.tt).toFinset.filter (fun t=>f0 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [g4]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp f;have hwf_w:=h w (by simp)
  have e:∀ x ∈ rest,d4 M pairs lanes x:=fun x hx=>h x (List.mem_cons_of_mem _ hx);have iht:=ih hnd'.2 e;have ⟨hc1,j⟩:=(k9 hwf_w).2 l hl;simp only [g4,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert];have i:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>f0 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:f0 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem i];unfold g4 at iht;omega
  . have k:b4 w.c l=0:=by
     by_contra hne;exact hf (j (by omega))
    simp only [hf,k,Nat.zero_add];exact iht
def p3 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b4 pz l<=62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu<=1 /\
   l7 (e1 M_l) (f2 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,j2 M_l av (w.tt&&&M_l)) /\
   b4 pz l+lb_l+g4 ws l=32+u+k
lemma Kx {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k e nu2 pz:ℕ} {ws:List E}
  (h:p3 avM_fn lanes k nu2 pz ws) (hle:e<=nu2) :
  p3 avM_fn lanes k e pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,f⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,f⟩
lemma D2 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (q:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j6 (e1 p.1) (f2 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List E}
  (a1:(ws.map E.tt).Nodup) (v:∀ w ∈ ws,d4 M pairs lanes w)
  (i:p3 avM_fn lanes k nu pz ws)
  (y:i4 (e1 M) (f2 M) target nu zs (ws.map E.tt).toFinset) (hle:zs.length<=k) :
  pz&&&e5 lanes.length=e5 lanes.length:=by
 rw [t0 lanes.length pz i.1];intro l hl;have r:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨e,n,j,hlb1,z⟩:=q _ r;obtain ⟨_,u,un,av,x,o,f,heq⟩:=i.2 l hl;have h:∀ t ∈ (ws.map E.tt).toFinset,j2 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);exact f w hw
 obtain ⟨m,hm_le,s⟩:=Y2 e n j zs nu (ws.map E.tt).toFinset av y h;have hb_all:=Ae o s;have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact z (R6 hb_all (by omega) x)
 have hfc:=Kn a1 v hl;omega
lemma Ki {j m i:ℕ} {d:Bool} {e sz ls pz:ℕ} {ws l:List E} {a b:E} :
  ∀ (l1 k:List E) (accCut:ℕ) (f:List E) (c:g8),
   (c ∈ j3 j m i d e sz ls pz ws a b (e0 d a) (e0 d b)
      (lor accCut (b8 d l1)) (g5 l (l1.reverse++k) f) f false \/
    c ∈ j3 j m i d e sz ls pz ws a b (e0 d a) (e0 d b)
      (lor accCut (b8 d l1)) (g5 l (l1.reverse++k) f) f true) ->
   c ∈ j5 j m i d e sz ls pz ws a (e0 d a) l (l1++(b::f)) k accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro k accCut f c hc;simp only [List.nil_append,j5,mem_append,List.reverse_nil,y9,i0,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro k accCut f c hc;simp only [List.cons_append,j5,mem_append];right;apply ih (y::k) (lor accCut (e0 d y)) f c;simpa [List.reverse_cons,List.append_assoc,m5,i0,Nat.or_assoc] using hc
lemma Kj {i k h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 j:List E) (accCut:ℕ) (l1 e:List E) (c:g8),
   (c ∈ j3 i k h d f sz ls pz ws a b (e0 d a) (e0 d b)
      (lor (lor accCut (b8 d l0)) (b8 d l1)) (g5 (l0.reverse++j) l1.reverse e) e false \/
    c ∈ j3 i k h d f sz ls pz ws a b (e0 d a) (e0 d b)
      (lor (lor accCut (b8 d l0)) (b8 d l1)) (g5 (l0.reverse++j) l1.reverse e) e true) ->
   c ∈ i3 i k h d f sz ls pz ws (l0++(a::(l1++(b::e)))) j accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro j accCut l1 e c hc;simp only [List.nil_append,i3,mem_append,List.reverse_nil,y9,i0,Nat.or_zero] at hc ⊢;left;exact Ki l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro j accCut l1 e c hc;simp only [List.cons_append,i3,mem_append];right;apply ih (y::j) (lor accCut (e0 d y)) l1 e c;simpa [List.reverse_cons,List.append_assoc,m5,i0,Nat.or_assoc] using hc
lemma Lq {j k h:ℕ} {e sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 i:List E) (accCut:ℕ) (f:List E) (c:g8),
   c ∈ D6 j k h e sz ls pz ws a (lor accCut (b8 false l0)) ((l0.reverse++i).reverse++f) f ->
   c ∈ t8 j k h e sz ls pz ws (l0++(a::f)) i accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro i accCut f c hc;simp only [List.nil_append,t8,mem_append,List.reverse_nil,y9,i0,Nat.or_zero] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro i accCut f c hc;simp only [List.cons_append,t8,mem_append];right;apply ih (y::i) (lor accCut y.s0) f c;simpa [List.reverse_cons,List.append_assoc,m5,e0,i0,Nat.or_assoc] using hc
lemma Ak {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):g4 l1 l=g4 l2 l :=
 (hp.map _).sum_eq
lemma Jt {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List E} {a b nw:E} (j:Bool)
  (i:d4 M pairs lanes a) (m:d4 M pairs lanes b)
  (p:nw.tt=if j then a.tt|||b.tt else a.tt&&&b.tt)
  (ab:nw.c=(if j then a.a&&&b.a else a.a|||b.a)|||(if j then a.b|||b.b else a.b&&&b.b))
  (ak:nw.tt ∈ e1 M a.tt b.tt)
  (s:ws.Perm (a::b::r))
  (ad:p3 avM_fn lanes (k+1) nu pz ws)
  (ah:∀ l < lanes.length,32<=b4 pz l)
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
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b4 pz0 l<=62 /\
   b4 pz0 l+b4 nw.c l=b4 pz l+b4 (a.c&&&b.c) l):=by
 have hac_bl:=k9 i;have hbc_bl:=k9 m;have af:a.c&&&b.c < 64^lanes.length:=r9 hac_bl.1;have aj:nw.c < 64^lanes.length:=by
  rw [ab];cases j <;> simp only [↓reduceIte,false_eq_true]
  . exact r0 (r0 i.ha.1 m.ha.1) (r9 i.hb.1)
  . exact r0 (r9 i.ha.1) (r0 i.hb.1 m.hb.1)
 have t:∀ l < lanes.length,b4 nw.c l<=1:=by
  intro l hl;rw [ab];have h1:=(i.ha.2 l hl).1;have h2:=(i.hb.2 l hl).1;have h3:=(m.ha.2 l hl).1;have h4:=(m.hb.2 l hl).1
  cases j <;> simp only [↓reduceIte,false_eq_true,t4,n5]
  . exact Lu h1 h2 h3 h4
  . exact Me h1 h2 h3 h4
 have ac:∀ l < lanes.length,b4 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [t4];have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1;exact (M3 h1 h2).1
 have hadd:=P2 lanes.length pz (a.c&&&b.c) ad.1 af (fun l hl=>by
  have:=(ad.2 l hl).1;have:=ac l hl;omega)
 have hsub0:=k7 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 aj (fun l hl=>by
  rw [hadd.2 l hl];have:=ah l hl;have:=t l hl;omega)
 have hcl:=Kf i m j;have e:∀ l < lanes.length,b4 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=b4 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b4 ((pz+(a.c&&&b.c)) - nw.c) l+b4 nw.c l=b4 pz l+b4 (a.c&&&b.c) l:=by
  intro l hl;rw [hsub0.2 l hl,hadd.2 l hl];have h62:=(ad.2 l hl).1;have h32:=ah l hl;have hcz:=t l hl;have hle_cz:b4 (a.c&&&b.c) l<=b4 nw.c l:=by rw [ab];exact hcl l hl
  omega
 have h:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu<=1 /\
    l7 (e1 M_l) (f2 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),j2 M_l av' (w.tt&&&M_l)) /\
    b4 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g4 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,v,aa,f,ag⟩:=ad.2 l hl;have o:a ∈ ws:=s.mem_iff.mpr (by simp)
  have n:b ∈ ws:=s.mem_iff.mpr (by simp)
  have a2:∀ x ∈ r,x ∈ ws:=fun x hx=>s.mem_iff.mpr (by simp [hx])
  have hsum_ws:g4 ws l=b4 a.c l+b4 b.c l+g4 r l:=by
   rw [Ak s l];simp only [g4,List.map_cons,List.sum_cons];omega
  have hsum_nwr:g4 (nw::r) l=b4 nw.c l+g4 r l:=by
   simp only [g4,List.map_cons,List.sum_cons]
  have ⟨_,_,ae⟩:=e l hl;have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases q:b4 a.c l=0/\b4 b.c l=0
  . rcases Z2 av (f a o) (f b n) ak with a1 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,v,Y8 aa,?_,?_⟩
      . intro w hw;simp only [mem_cons] at hw
        rcases hw with rfl | am | al | ao
        . exact a1
        . rw [am];exact f a o
        . rw [al];exact f b n
        . exact f w (a2 w ao)
      . have aq:b4 (a.c&&&b.c) l=0:=by rw [t4,q.1,q.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,v,Z0 aa ha' hb' hab' hz',?_,?_⟩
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
      . have aq:b4 (a.c&&&b.c) l=0:=by rw [t4,q.1,q.2];rfl
        omega
  . have ap:b4 a.c l=1\/b4 b.c l=1:=by omega
    have a1:j2 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases ap with hca | hcb
     . rcases (t1 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [p];cases j <;> simp only [↓reduceIte,false_eq_true]
         . rw [q2,h0];left;simp
         . rw [r5,h0,Nat.zero_or];exact f b n
       . rw [p];cases j <;> simp only [↓reduceIte,false_eq_true]
         . rw [q2,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact f b n
         . rw [r5,h1,Nat.or_comm,y4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (t1 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [p];cases j <;> simp only [↓reduceIte,false_eq_true]
         . rw [q2,h0];left;simp
         . rw [r5,h0,Nat.or_zero];exact f a o
       . rw [p];cases j <;> simp only [↓reduceIte,false_eq_true]
         . rw [q2,h1,Nat.and_assoc,Nat.and_self];exact f a o
         . rw [r5,h1,y4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,v,aa,?_,?_⟩
    . intro w hw;simp only [mem_cons] at hw
      rcases hw with rfl | am | al | ao
      . exact a1
      . rw [am];exact f a o
      . rw [al];exact f b n
      . exact f w (a2 w ao)
    . have hrel:=(Lt hca1 hcb1).2 ap
      rw [t4] at ae;omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases z <;> cases y
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=k7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hcb:=(hbc_bl.2 l hl).1;rw [hsb.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),?_⟩
   have an:g4 (nw::b::r) l=b4 b.c l+g4 (nw::r) l:=by
    simp only [g4,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [an];omega
 . have hsa:=k7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hca:=(hac_bl.2 l hl).1;rw [hsa.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),?_⟩
   have an:g4 (nw::a::r) l=b4 a.c l+g4 (nw::r) l:=by
    simp only [g4,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [an];omega
 . have hsa:=k7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=k7 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1;rw [hsab.2 l hl,hsa.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have an:g4 (nw::a::b::r) l=b4 a.c l+b4 b.c l+g4 (nw::r) l:=by
    simp only [g4,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [an];omega
lemma Jz {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (t:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (aa:d4 M pairs lanes a)
  (y:nw.tt=M^^^a.tt) (ab:nw.c=a.c)
  (v:nw.tt ∈ f2 M a.tt)
  (s:ws.Perm (a::r))
  (j:p3 avM_fn lanes (k+1) 1 pz ws)
  (h:∀ l < lanes.length,32<=b4 pz l)
  (m:Bool) :
  let pz0:=pz - a.c
  let pz':=if m then pz0 - a.c else pz0
  let cws:=if m then nw::a::r else nw::r
  p3 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b4 pz0 l<=62/\b4 pz0 l=b4 pz l - b4 a.c l):=by
 have hac_bl:=k9 aa;have hsub0:=k7 lanes.length pz a.c j.1 hac_bl.1 (fun l hl=>by
  have:=h l hl;have:=(hac_bl.2 l hl).1;omega)
 have f:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0<=1 /\
    l7 (e1 M_l) (f2 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),j2 M_l av' (w.tt&&&M_l)) /\
    b4 (pz - a.c) l+lb_l+g4 (nw::r) l=32+u'+k:=by
  intro l hl;have a2:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,ac,q,e,ad⟩:=j.2 l hl;have i:a ∈ ws:=s.mem_iff.mpr (by simp)
  have o:∀ x ∈ r,x ∈ ws:=fun x hx=>s.mem_iff.mpr (by simp [hx])
  have hsum_ws:g4 ws l=b4 a.c l+g4 r l:=by
   rw [Ak s l];simp only [g4,List.map_cons,List.sum_cons]
  have hsum_nwr:g4 (nw::r) l=b4 a.c l+g4 r l:=by
   simp only [g4,List.map_cons,List.sum_cons,ab]
  have hca1:=(hac_bl.2 l hl).1;have h32:=h l hl;rw [hsub0.2 l hl]
  by_cases hca0:b4 a.c l=0
  . rcases Z3 (t _ a2) av (e a i) v with n | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Y8 q,?_,by omega⟩
      intro w hw;simp only [mem_cons] at hw
      rcases hw with rfl | z | a1
      . exact n
      . rw [z];exact e a i
      . exact e w (o w a1)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Z1 q ha' hz',?_,by omega⟩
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
  . have hca1':b4 a.c l=1:=by omega
    have n:j2 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [y,G8 (t _ a2)]
     rcases (t1 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
 . have hsa:=k7 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=h l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=f l hl;have h62:=(j.2 l hl).1;have h32:=h l hl;have hca:=(hac_bl.2 l hl).1;rw [hsa.2 l hl,hsub0.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g4 (nw::a::r) l=b4 a.c l+g4 (nw::r) l:=by
    simp only [g4,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq';omega
theorem P5 {M:ℕ} {pairs lanes:List (ℕ×ℕ)}
  (i f sz ls pz:ℕ) (e:Bool) (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (a2:∀ w ∈ ws,d4 M pairs lanes w)
  (aa:sz<=f) (ad:e=ble (succ sz) f) :
  ∀ p l,
   ws=l.reverse++p ->
   (t8 M (2^pairs.length - 1) i f sz ls pz ws p l (a4 l)).any (fun s=>m s.ls s.pz s.ws)=true ->
    B1 M (2^pairs.length - 1) i (a4 ws) ls pz e m ws p l=true:=by
 have t:ble sz f=true:=Nat.ble_eq.mpr aa;intro p;induction p with
 | nil=>intro _ _ h;cases h
 | cons a post ih =>
  intro l y h;simp only [t8,any_append,or_eq_true] at h;change Bool.rec (B1 M (2^pairs.length - 1) i (a4 ws) ls pz e m ws post (a::l)) true _=true;rw [d0,or_eq_true]
  rcases h with h1 | h2
  . left
    unfold D6 at h1
    cases hp':z5 ls a.tt (xor M a.tt)
    . simp only [hp',Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only [hp',hg',Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h1
    cases hf':r6 M (xor M a.tt) ws
    . simp only [hp',hg',hf',Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h1
    simp only [hp',hg',hf',Bool.not_true,false_eq_true,↓reduceIte,any_append,k3,List.any_cons,any_nil,Bool.or_false,t,Bool.true_and,<- ad,l6,or_eq_true] at h1;simp only [T4,c0,d7,n8,j7,d0,l6];have n:beq (lor (b8 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have u:a ∈ ws:=y ▸ by simp
     have hwf_a:=a2 a u;have ab:∀ r,pairs.length<=r->(b8 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [Nat.testBit_lor,l4,l8 hwf_a];have h1:ws.any (fun w=>(e0 false w).testBit r)=false:=by
       simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [m0 (a2 w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have k:∀ (x:ℕ),lor (lor (b8 false l) (b8 false post)) a.a0=x ->
       (x=2^pairs.length - 1\/lor x a.s0=2^pairs.length - 1) ->
       lor (b8 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx v;apply Nat.eq_of_testBit_eq;intro r;rw [i0,Nat.testBit_two_pow_sub_one]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have q:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw [Nat.testBit_lor,Nat.testBit_two_pow_sub_one];simp [hr]
         . rw [<- i0,v,Nat.testBit_two_pow_sub_one];simp [hr]
        rw [<- hx] at q;have o:b8 false ws|||a.s1=((b8 false l|||b8 false post)|||a.a0)|||a.s0:=by
         rw [y,y5,Q9,m5,<- Md hwf_a];apply Nat.eq_of_testBit_eq;intro j;simp only [Nat.testBit_lor,e0,d7]
         cases (b8 false l).testBit j <;> cases (b8 false post).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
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
    have a1:a4 (a::l)=lor (a4 l) a.s0:=by
     change a.s0|||a4 l=a4 l|||a.s0;exact Nat.or_comm _ _
    rw [<- a1] at h2;exact ih (a::l) (by simpa [List.reverse_cons,List.append_assoc] using y) h2
lemma y0 {L pz δ c:ℕ}
  (k:pz < 64^L) (h:∀ l < L,32<=b4 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,b4 δ l<=1)
  (i:c < 64^L) (j:∀ l < L,b4 c l<=1)
  (h1:beq (land (sub pz δ) (e5 L)) (e5 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (e5 L)) (e5 L)=true) :
  beq (land (sub pz c) (e5 L)) (e5 L)=true:=by
 have hsub1:=k7 L pz δ k hδ_lt (fun l hl=>by have:=h l hl;have:=hδ_le l hl;omega)
 have f:∀ l < L,32<=b4 (pz - δ) l :=
  (t0 L (pz - δ) hsub1.1).mp (by simpa [h9,Nat.beq_eq] using h1)
 have hsub2:=k7 L (pz - δ) c hsub1.1 i (fun l hl=>by have:=f l hl;have:=j l hl;omega)
 have e:∀ l < L,32<=b4 (pz - δ - c) l :=
  (t0 L (pz - δ - c) hsub2.1).mp (by simpa [h9,Nat.beq_eq] using h2)
 have hsubc:=k7 L pz c k i (fun l hl=>by have:=h l hl;have:=j l hl;omega)
 exact Nat.beq_eq.mpr ((t0 L (pz - c) hsubc.1).mpr fun l hl=>by
  have hA:=hsub1.2 l hl;have hB:=hsub2.2 l hl;have hC:=hsubc.2 l hl;have hG:=e l hl;omega)
lemma K7 {L x1 y1 x2 y2:ℕ}
  (j:x1 < 64^L/\∀ l < L,b4 x1 l<=1)
  (h:y1 < 64^L/\∀ l < L,b4 y1 l<=1)
  (i:x2 < 64^L/\∀ l < L,b4 x2 l<=1)
  (f:y2 < 64^L/\∀ l < L,b4 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,b4 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have e:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have k:(64:ℕ)^L=2^(6*L):=by rw [Nat.pow_mul]
  rw [k] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(e x1 y1 j.1 h.1).1;have h2:=(e x2 y2 i.1 f.1).1;refine ⟨(e _ _ h1 h2).2,fun l hl=>?_⟩;simp only [i0,h9,n5,t4];have a1:=j.2 l hl;have b1:=h.2 l hl;have a2:=i.2 l hl;have b2:=f.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p <;> interval_cases q <;> interval_cases r <;> interval_cases s <;> decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma y8 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {w:E} (hw:d4 M pairs lanes w) :
  w.nc < 64^lanes.length/\∀ l < lanes.length,b4 w.nc l<=1:=by
 have hc:=k9 hw;have h1:m1 lanes.length < 64^lanes.length:=Q2 lanes.length;have e:(64:ℕ)^lanes.length=2^(6*lanes.length):=by rw [Nat.pow_mul]
 rw [hw.hnc];refine ⟨by rw [e];exact Nat.xor_lt_two_pow (e ▸ h1) (e ▸ hc.1),fun l hl=>?_⟩
 rw [H1,G0 lanes.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases b4 w.c l <;> decide
lemma Y5 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List E} {a b:E} (e:Bool)
  (i:∀ w ∈ ws,d4 M pairs lanes w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (a4 ws) (land (if e then lor a.lo b.lo else land a.lo b.lo)
   (xor (if e then lor a.lo b.lo else land a.lo b.lo)
        (if e then lor a.hi b.hi else land a.hi b.hi)))=2^pairs.length - 1) :
  a4 ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;have ha':=i a ha;have hb':=i b hb;have hws_r:=congrArg (fun x=>x.testBit r) h;rw [i0,h9,q5,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_xor] at hws_r;rw [<- hws_r]
 cases hb_ws:(a4 ws).testBit r
 . simp only [Bool.false_or]
   have k:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r <;> simp_all
    have f:(a4 ws).testBit r=true:=by
     rw [l6,l4,List.any_eq_true];exact ⟨a,ha,ht⟩
    rw [f] at hb_ws;cases hb_ws
   have j:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r <;> simp_all
    have f:(a4 ws).testBit r=true:=by
     rw [l6,l4,List.any_eq_true];exact ⟨b,hb,ht⟩
    rw [f] at hb_ws;cases hb_ws
   rw [ha'.hs0,ha'.hs1,Nat.testBit_land,Nat.testBit_xor] at k;rw [hb'.hs0,hb'.hs1,Nat.testBit_land,Nat.testBit_xor] at j
   cases e <;> simp only [false_eq_true,↓reduceIte,h9,i0,Nat.testBit_land,Nat.testBit_lor] <;>
   cases hal:a.lo.testBit r <;> cases hah:a.hi.testBit r <;> cases hbl:b.lo.testBit r <;> cases hbh:b.hi.testBit r <;> simp_all
 . simp
theorem Ma {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (e sz ls pz:ℕ)
  (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (al:(ws.map E.tt).Nodup) (aj:∀ w ∈ ws,d4 M pairs lanes w)
  (n:pz < 64^lanes.length) (q:∀ l < lanes.length,32<=b4 pz l)
  (ak:succ sz=e) :
  (i3 M (2^pairs.length - 1) (e5 lanes.length) true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   E4 M (2^pairs.length - 1) (e5 lanes.length) (shiftRight (e5 lanes.length) 5) (a4 ws) ls pz m ws (f1 pz (e5 lanes.length) ws)=true:=by
 let guard:=e5 lanes.length
 let m60:=2^pairs.length - 1
 have af:ble (sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1<=e;omega)
 have ae:ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have ad:ble (succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have ai:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have ah:beq (succ sz) e=true:=Nat.beq_eq.mpr ak;have ag:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have y:∀ (r:Bool) a b i j f,
   ws=i.reverse++a::(j.reverse++b::f) ->
   (j3 M m60 guard true e sz ls pz ws a b a.s1 b.s1 (lor (a6 i) (a6 j)) (g5 i j f) f r).any (fun s=>m s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (if r then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if r then o9 M m60 guard (shiftRight guard 5) pz (beq (a4 ws) m60) m ws
    a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard)
    (lor (a6 i) (a6 j)) (a6 f) i j (f1 pz guard f) (lor a.tt b.tt)
    else o8 m60 guard (shiftRight guard 5) pz (beq (a4 ws) m60) m ws
    a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard)
    (lor (a6 i) (a6 j)) (a6 f) i j (f1 pz guard f) (land a.tt b.tt))=true:=by
  intro r a b i j f v h;have u:a ∈ ws:=v ▸ by simp
  have t:b ∈ ws:=v ▸ by simp
  have hwf_a:=aj a u;have hwf_b:=aj b t;have p:a.c < 64^lanes.length/\∀ l < lanes.length,b4 a.c l<=1 :=
   ⟨(k9 hwf_a).1,fun l hl=>((k9 hwf_a).2 l hl).1⟩
  have o:b.c < 64^lanes.length/\∀ l < lanes.length,b4 b.c l<=1 :=
   ⟨(k9 hwf_b).1,fun l hl=>((k9 hwf_b).2 l hl).1⟩
  have hδ_and:=K7
   ⟨hwf_a.ha.1,fun l hl=>(hwf_a.ha.2 l hl).1⟩ (y8 hwf_b)
   ⟨hwf_b.ha.1,fun l hl=>(hwf_b.ha.2 l hl).1⟩ (y8 hwf_a)
  have hδ_or:=K7
   ⟨hwf_a.hb.1,fun l hl=>(hwf_a.hb.2 l hl).1⟩ (y8 hwf_b)
   ⟨hwf_b.hb.1,fun l hl=>(hwf_b.hb.2 l hl).1⟩ (y8 hwf_a)
  cases r <;> (
   unfold j3 at h;simp only [false_eq_true,↓reduceIte,af,ae,ad,ai,ah,ag,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,k5] at h
   first
   | (
    cases k:h8 ls a.tt b.tt (land a.tt b.tt)
    . simp only [k,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
    . simp only [k,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:m4 (land a.tt b.tt) ws
    . simp only [k,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [k,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k3,k4,or_eq_true] at h)
   | (
    cases k:h8 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [k,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
    . simp only [k,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:m6 M (lor a.tt b.tt) ws
    . simp only [k,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [k,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k3,k4,or_eq_true] at h)
   refine ⟨k,?_⟩;simp only [o8,o9,false_eq_true,↓reduceIte];apply e9 hgd;rw [d0,d0,d0,or_eq_true,or_eq_true,or_eq_true]
   rcases h with ((h1 | h2) | h3) | h4
   . left
     obtain ⟨hb,hn⟩:=and_eq_true_iff.mp h1;simp only [<- k5] at hb;apply e9 hb
     first | unfold H2 | unfold H6
     apply e9 hf
     (first | unfold i7 | unfold i8);simp only [j7,n2];exact hn
   . right;left
     obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h2;obtain ⟨h1'',ac⟩:=and_eq_true_iff.mp h1';obtain ⟨ab,hb⟩:=and_eq_true_iff.mp h1'';obtain ⟨a1,hn⟩:=and_eq_true_iff.mp h2';have an:beq (land (sub pz a.c) guard) guard=true:=by
      first
      | exact y0 n q hδ_and.1 hδ_and.2 p.1 p.2 hgd ab
      | exact y0 n q hδ_or.1 hδ_or.2 p.1 p.2 hgd ab
     apply e9 an;simp only [<- k5] at hb;apply e9 hb
     first | unfold A8 | unfold B0
     apply e9 ab;simp only [<- k5] at ac;apply e9 ac
     first
     | (have hd:=x9 m60 (f3 guard false a b) a i j (f1 pz guard f);simp only [f3,false_eq_true,↓reduceIte,n2] at hd;rw [<- hd] at a1)
     | (have hd:=x9 m60 (f3 guard true a b) a i j (f1 pz guard f);simp only [f3,false_eq_true,↓reduceIte,n2] at hd;rw [<- hd] at a1)
     apply e9 a1;apply e9 hf;(first | unfold i7 | unfold i8);simp only [j7,n2];exact hn
   . right;right;left
     obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h3;obtain ⟨h1'',ac⟩:=and_eq_true_iff.mp h1';obtain ⟨aa,hb⟩:=and_eq_true_iff.mp h1'';obtain ⟨a1,hn⟩:=and_eq_true_iff.mp h2';have am:beq (land (sub pz b.c) guard) guard=true:=by
      first
      | exact y0 n q hδ_and.1 hδ_and.2 o.1 o.2 hgd aa
      | exact y0 n q hδ_or.1 hδ_or.2 o.1 o.2 hgd aa
     apply e9 am;simp only [<- k5] at hb;apply e9 hb
     first | unfold A8 | unfold B0
     apply e9 aa;simp only [<- k5] at ac;apply e9 ac
     first
     | (have hd:=x9 m60 (f3 guard false a b) b i j (f1 pz guard f);simp only [f3,false_eq_true,↓reduceIte,n2] at hd;rw [<- hd] at a1)
     | (have hd:=x9 m60 (f3 guard true a b) b i j (f1 pz guard f);simp only [f3,false_eq_true,↓reduceIte,n2] at hd;rw [<- hd] at a1)
     apply e9 a1;apply e9 hf;(first | unfold i7 | unfold i8);simp only [j7,n2];exact hn
   . right;right;right
     obtain ⟨z,h2'⟩:=and_eq_true_iff.mp h4;obtain ⟨x,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(K3 (f3 guard false a b) a b i j f).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [<- v] at hc;rw [<- hc] at x;have hws_eq:=Y5 false aj u t (Nat.beq_eq.mp x);have a2:beq (a4 ws) m60=true:=Nat.beq_eq.mpr hws_eq;apply e9 a2;unfold R4;apply e9 z;rw [hws_eq] at x;apply e9 x)
     | (have hc:=(K3 (f3 guard true a b) a b i j f).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [<- v] at hc;rw [<- hc] at x;have hws_eq:=Y5 true aj u t (Nat.beq_eq.mp x);have a2:beq (a4 ws) m60=true:=Nat.beq_eq.mpr hws_eq;apply e9 a2;unfold R7;apply e9 z;rw [hws_eq] at x;apply e9 x)
     apply e9 hf;(first | unfold i7 | unfold i8);simp only [j7,n2];exact hn)
 change _->E4 M m60 guard (shiftRight guard 5) (a4 ws) ls pz m ws (f1 pz guard ws)=true;rw [Z9];rw [Z6 pz guard ls _ _
  (fun a b pm1 suf1 _ _ i j f tt=>o8 m60 guard (shiftRight guard 5) pz (beq (a4 ws) m60) m ws a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard) pm1 suf1 i j (f1 pz guard (q4 f)) tt)
  (fun a b pm1 suf1 _ _ i j f tt=>o9 M m60 guard (shiftRight guard 5) pz (beq (a4 ws) m60) m ws a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard) pm1 suf1 i j (f1 pz guard (q4 f)) tt)
  (fun a b pm1 i j f tt=>by simp only [k8])
  (fun a b pm1 i j f tt=>by simp only [k8])
  ws]
 exact P4 M m60 guard e sz ls pz m ws al _ _
  (fun a b i j f v h=>by have ⟨hp,hd⟩:=y false a b i j f v h;exact ⟨hp,by simpa only [k8,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b i j f v h=>by have ⟨hp,hd⟩:=y true a b i j f v h;exact ⟨hp,by simpa only [k8,↓reduceIte] using hd⟩)
theorem Lz {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (e ls pz:ℕ)
  (k:ℕ->ℕ->List E->Bool) (ws:List E)
  (al:(ws.map E.tt).Nodup) (ai:∀ w ∈ ws,d4 M pairs lanes w)
  (n:pz < 64^lanes.length) (q:∀ l < lanes.length,32<=b4 pz l) :
  (i3 M (2^pairs.length - 1) (e5 lanes.length) true e e ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true ->
   T8 M (2^pairs.length - 1) (e5 lanes.length) (shiftRight (e5 lanes.length) 5) ls pz k ws (g9 pz (e5 lanes.length) ws)=true:=by
 let guard:=e5 lanes.length
 let m60:=2^pairs.length - 1
 have ab:ble (sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1<=e;omega)
 have aa:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have a2:ble (succ e) e=false:=by cases h:ble (succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have ad:beq e e=true:=Nat.beq_eq.mpr rfl;have ac:beq (succ e) e=false:=by cases h:beq (succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have t:∀ (r:Bool) a b i j f,
   ws=i.reverse++a::(j.reverse++b::f) ->
   (j3 M m60 guard true e e ls pz ws a b a.s1 b.s1 (lor (a6 i) (a6 j)) (g5 i j f) f r).any (fun s=>k s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (if r then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if r then q1 M m60 guard (shiftRight guard 5) pz k ws
    a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard)
    (lor (a6 i) (a6 j)) (a6 f) (lor (a4 i) (a4 j)) (a4 f) i j (g9 pz guard f) (lor a.tt b.tt)
    else q9 m60 guard (shiftRight guard 5) pz k ws
    a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard)
    (lor (a6 i) (a6 j)) (a6 f) (lor (a4 i) (a4 j)) (a4 f) i j (g9 pz guard f) (land a.tt b.tt))=true:=by
  intro r a b i j f a1 h;have af:a ∈ ws:=a1 ▸ by simp
  have ae:b ∈ ws:=a1 ▸ by simp
  have hwf_a:=ai a af;have hwf_b:=ai b ae;have p:a.c < 64^lanes.length/\∀ l < lanes.length,b4 a.c l<=1 :=
   ⟨(k9 hwf_a).1,fun l hl=>((k9 hwf_a).2 l hl).1⟩
  have o:b.c < 64^lanes.length/\∀ l < lanes.length,b4 b.c l<=1 :=
   ⟨(k9 hwf_b).1,fun l hl=>((k9 hwf_b).2 l hl).1⟩
  have hδ_and:=K7
   ⟨hwf_a.ha.1,fun l hl=>(hwf_a.ha.2 l hl).1⟩ (y8 hwf_b)
   ⟨hwf_b.ha.1,fun l hl=>(hwf_b.ha.2 l hl).1⟩ (y8 hwf_a)
  have hδ_or:=K7
   ⟨hwf_a.hb.1,fun l hl=>(hwf_a.hb.2 l hl).1⟩ (y8 hwf_b)
   ⟨hwf_b.hb.1,fun l hl=>(hwf_b.hb.2 l hl).1⟩ (y8 hwf_a)
  cases r <;> (
   unfold j3 at h;simp only [false_eq_true,↓reduceIte,ab,aa,a2,ad,ac,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,k5] at h
   first
   | (
    cases m:h8 ls a.tt b.tt (land a.tt b.tt)
    . simp only [m,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
    . simp only [m,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:m4 (land a.tt b.tt) ws
    . simp only [m,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [m,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,k3,k4,or_eq_true,Bool.or_false] at h)
   | (
    cases m:h8 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [m,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
    . simp only [m,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:m6 M (lor a.tt b.tt) ws
    . simp only [m,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [m,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,k3,k4,or_eq_true,Bool.or_false] at h)
   refine ⟨m,?_⟩;simp only [q9,q1,Q3,Q7,false_eq_true,↓reduceIte];apply e9 hgd;rw [d0,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h1;obtain ⟨hb,ag⟩:=and_eq_true_iff.mp h1';obtain ⟨ah,hn⟩:=and_eq_true_iff.mp h2';simp only [<- k5] at hb;apply e9 hb
     first | unfold S3 | unfold S4
     simp only [<- k5] at ag;rw [<- d0] at ag;apply e9 ag
     first
     | (have hd:=K0 m60 (f3 guard false a b) i j (g9 pz guard f);simp only [f3,false_eq_true,↓reduceIte,v3] at hd;rw [<- hd] at ah)
     | (have hd:=K0 m60 (f3 guard true a b) i j (g9 pz guard f);simp only [f3,false_eq_true,↓reduceIte,v3] at hd;rw [<- hd] at ah)
     apply e9 ah;apply e9 hf;(first | unfold i7 | unfold i8);simp only [j7,v3];exact hn
   . right
     obtain ⟨x,h2'⟩:=and_eq_true_iff.mp h2;obtain ⟨u,hn⟩:=and_eq_true_iff.mp h2';have ak:beq (land (sub pz a.c) guard) guard=true:=by
      first
      | exact y0 n q hδ_and.1 hδ_and.2 p.1 p.2 hgd x
      | exact y0 n q hδ_or.1 hδ_or.2 p.1 p.2 hgd x
     have z:Bool.rec (beq (land (sub pz b.c) guard) guard) true (beq (land (sub pz a.c) guard) guard)=true:=by simp only [ak]
     apply e9 z;rw [d0,or_eq_true];left;apply e9 ak
     first
     | (have hc:=(y3 (f3 guard false a b) a i j f).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [<- hc] at u)
     | (have hc:=(y3 (f3 guard true a b) a i j f).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [<- hc] at u)
     apply e9 u;(first | unfold D3 | unfold D5);apply e9 x;apply e9 hf;(first | unfold i7 | unfold i8);simp only [j7,v3];exact hn
   . right
     obtain ⟨v,h2'⟩:=and_eq_true_iff.mp h3;obtain ⟨u,hn⟩:=and_eq_true_iff.mp h2';have aj:beq (land (sub pz b.c) guard) guard=true:=by
      first
      | exact y0 n q hδ_and.1 hδ_and.2 o.1 o.2 hgd v
      | exact y0 n q hδ_or.1 hδ_or.2 o.1 o.2 hgd v
     have y:Bool.rec (beq (land (sub pz b.c) guard) guard) true (beq (land (sub pz a.c) guard) guard)=true:=by
      rw [aj];cases beq (land (sub pz a.c) guard) guard <;> rfl
     apply e9 y;rw [d0,or_eq_true];right;apply e9 aj
     first
     | (have hc:=(y3 (f3 guard false a b) b i j f).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [<- hc] at u)
     | (have hc:=(y3 (f3 guard true a b) b i j f).symm;simp only [f3,false_eq_true,↓reduceIte] at hc;rw [<- hc] at u)
     apply e9 u;(first | unfold D3 | unfold D5);apply e9 v;apply e9 hf;(first | unfold i7 | unfold i8);simp only [j7,v3];exact hn)
 change _->M1 ls (q9 m60 guard (shiftRight guard 5) pz k ws)
  (q1 M m60 guard (shiftRight guard 5) pz k ws) (g9 pz guard ws)=true
 rw [Z7 pz guard ls _ _
  (fun a b pm1 suf1 pm0 suf0 i j f tt=>q9 m60 guard (shiftRight guard 5) pz k ws a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard) pm1 suf1 pm0 suf0 i j (g9 pz guard (q4 f)) tt)
  (fun a b pm1 suf1 pm0 suf0 i j f tt=>q1 M m60 guard (shiftRight guard 5) pz k ws a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard) pm1 suf1 pm0 suf0 i j (g9 pz guard (q4 f)) tt)
  (fun a b pm1 pm0 i j f tt=>by simp only [k8])
  (fun a b pm1 pm0 i j f tt=>by simp only [k8])
  ws]
 exact P4 M m60 guard e e ls pz k ws al _ _
  (fun a b i j f a1 h=>by have ⟨hp,hd⟩:=t false a b i j f a1 h;exact ⟨hp,by simpa only [k8,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b i j f a1 h=>by have ⟨hp,hd⟩:=t true a b i j f a1 h;exact ⟨hp,by simpa only [k8,↓reduceIte] using hd⟩)
theorem Mc (k q f e sz ls pz:ℕ) (l:ℕ->ℕ->List E->Bool) (ws:List E)
  (a2:(ws.map E.tt).Nodup) (hsz:succ sz < e) :
  (i3 k q f true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   I0 k q f (shiftRight f 5) ls pz (beq (succ (succ sz)) e) l ws (d8 ws)=true:=by
 have v:ble (sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1<=e;omega)
 have u:ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have t:ble (succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:beq (succ sz) e=false:=by cases h:beq (succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (m:Bool) a b n o j,
   ws=n.reverse++a::(o.reverse++b::j) ->
   (j3 k q f true e sz ls pz ws a b a.s1 b.s1 (lor (a6 n) (a6 o)) (g5 n o j) j m).any (fun s=>l s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   y7 k q f e sz pz l ws m a b n o j=true:=by
  intro m a b n o j _ h
  cases m <;> (
   unfold j3 at h;simp only [false_eq_true,↓reduceIte,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,k5] at h
   first
   | (
    cases i:h8 ls a.tt b.tt (land a.tt b.tt)
    . simp only [i,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [i,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:m4 (land a.tt b.tt) ws
    . simp only [i,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [i,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k3,k4,or_eq_true] at h)
   | (
    cases i:h8 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [i,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [i,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:m6 k (lor a.tt b.tt) ws
    . simp only [i,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [i,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,k3,k4,or_eq_true] at h)
   refine ⟨i,?_⟩;simp only [y7,false_eq_true,↓reduceIte];rw [c0];apply e9 hgd;rw [c0,c0,c0,c0,d0,d0,d0,or_eq_true,or_eq_true,or_eq_true]
   rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=and_eq_true_iff.mp h1
     simp only [<- k5] at hb;apply e9 hb;apply e9 hf;rw [c0,c0]
     (first | unfold i7 | unfold i8);simp only [c0,j7,k8];exact hn
   . right;left;obtain ⟨h1',hn⟩:=and_eq_true_iff.mp h2;obtain ⟨a1,hb⟩:=and_eq_true_iff.mp h1'
     simp only [<- k5] at hb;apply e9 hb;rw [c0];apply e9 a1;apply e9 hf;rw [c0,c0]
     (first | unfold i7 | unfold i8);simp only [c0,j7,k8];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=and_eq_true_iff.mp h3;obtain ⟨z,hb⟩:=and_eq_true_iff.mp h1'
     simp only [<- k5] at hb;apply e9 hb;rw [c0];apply e9 z;apply e9 hf;rw [c0,c0]
     (first | unfold i7 | unfold i8);simp only [c0,j7,k8];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=and_eq_true_iff.mp h4
     rw [c0];apply e9 r;apply e9 hf;rw [c0,c0]
     (first | unfold i7 | unfold i8);simp only [c0,j7,k8]
     cases hc:beq (succ (succ sz)) e
     . simp only [hc,false_eq_true,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨aa,hn⟩:=and_eq_true_iff.mp h2';exact e9 aa hn)
 unfold I0;exact P4 k q f e sz ls pz l ws a2 _ _
  (fun a b n o j hws h=>by
   have ⟨hp,hd⟩:=p false a b n o j hws h;exact ⟨hp,by simpa only [y7,c0,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b n o j hws h=>by
   have ⟨hp,hd⟩:=p true a b n o j hws h;exact ⟨hp,by simpa only [y7,c0,↓reduceIte] using hd⟩)
theorem Ls {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (j k:ℕ) (nb:Bool) (e:g8)
  (p:(e.ws.map E.tt).Nodup) (n:∀ w ∈ e.ws,d4 M pairs lanes w)
  (i:e.pz < 64^lanes.length) (m:∀ l < lanes.length,32<=b4 e.pz l)
  (s:e.ws.length<=k+4) :
  (t6 target e.ws||(m2 M (2^pairs.length - 1) (e5 lanes.length) (k+2) (nb,e)).any
   (fun q=>j4 M target j (2^pairs.length - 1) (e5 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   j4 M target j (2^pairs.length - 1) (e5 lanes.length) (k+3) nb e.ls e.pz e.ws=true:=by
 have o:ble (g1 e.ws) (succ (succ (k+2)))=true:=by
  rw [u7];exact Nat.ble_eq.mpr s
 cases nb
 . unfold j4 m2
   simp only [false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,K8];unfold M2;simp only [c0,d0,d7,n8,M7,l6,o,↓reduceIte,or_eq_true];intro h
   rcases h with hg | f
   . exact Or.inl hg
   . right
     cases hc:beq (b8 false e.ws) (2^pairs.length - 1)
     . simp [hc] at f
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,false_eq_true] at f ⊢
       cases hsz:beq (g1 e.ws) (succ (succ (k+2)))
       . simp only [hsz,↓reduceIte,false_eq_true]
         have x:g1 e.ws<=succ (k+2):=by
          rw [u7] at hsz ⊢;have hne:e.ws.length≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at hsz;cases hsz
          omega
         rw [Ag M (2^pairs.length - 1) (e5 lanes.length) (succ (k+2)) (g1 e.ws) e.ls e.pz _ e.ws x];exact f
       . simp only [hsz,↓reduceIte]
         rw [Nat.beq_eq.mp hsz] at f;rw [K9 M (2^pairs.length - 1) (e5 lanes.length) (succ (k+2)) e.ls e.pz _ e.ws];exact f
 . unfold j4 m2
   simp only [↓reduceIte,Bool.not_true,Bool.false_or,K8];unfold M8;simp only [c0,d0,d7,n8,M7,Az,Aw,Av,l6,o,↓reduceIte,or_eq_true];intro h
   rcases h with hg | f
   . exact Or.inl hg
   . right
     cases hszT:beq (g1 e.ws) (succ (succ (k+2)))
     . simp only [hszT,↓reduceIte,false_eq_true,any_append,List.any_map,Function.comp_def,or_eq_true] at f ⊢
       have r:g1 e.ws≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at hszT;cases hszT
       rw [u7] at r
       cases hsz0:beq (g1 e.ws) (succ (k+2))
       . simp only [hsz0,↓reduceIte,false_eq_true]
         have hne0:e.ws.length≠k+3:=fun he=>by rw [u7,Nat.beq_eq.mpr he] at hsz0;cases hsz0
         cases hsz1:beq (succ (g1 e.ws)) (succ (k+2))
         . simp only [hsz1,↓reduceIte,false_eq_true,or_eq_true]
           have hne1:succ e.ws.length≠k+3:=fun he=>by rw [u7,Nat.beq_eq.mpr he] at hsz1;cases hsz1
           have v:succ (g1 e.ws) < succ (k+2):=by rw [u7];omega
           rcases f with hb | hu
           . left;exact Mc M (2^pairs.length - 1) (e5 lanes.length) (succ (k+2)) (g1 e.ws) e.ls e.pz _ e.ws p v hb
           . right;rw [<- l6];exact P5 (e5 lanes.length) (succ (k+2)) (g1 e.ws) e.ls e.pz true _ e.ws n (by rw [u7];omega) (Nat.ble_eq.mpr (by rw [u7];omega)).symm e.ws [] rfl hu
         . simp only [hsz1,↓reduceIte,or_eq_true]
           have t:succ (g1 e.ws)=succ (k+2):=Nat.beq_eq.mp hsz1
           rcases f with hb | hu
           . left;rw [<- l6];exact Ma (succ (k+2)) (g1 e.ws) e.ls e.pz _ e.ws p n i m t hb
           . right;rw [<- l6];exact P5 (e5 lanes.length) (succ (k+2)) (g1 e.ws) e.ls e.pz true _ e.ws n (by rw [u7];omega) (Nat.ble_eq.mpr (by rw [u7];omega)).symm e.ws [] rfl hu
       . simp only [hsz0,↓reduceIte,or_eq_true]
         have u:g1 e.ws=succ (k+2):=Nat.beq_eq.mp hsz0
         rcases f with hb | hu
         . left;rw [u] at hb;exact Lz (succ (k+2)) e.ls e.pz _ e.ws p n i m hb
         . right
           have y:false=ble (succ (g1 e.ws)) (succ (k+2)):=by
            cases hb2:ble (succ (g1 e.ws)) (succ (k+2))
            . rfl
            . have:=Nat.ble_eq.mp hb2;omega
           rw [<- l6];exact P5 (e5 lanes.length) (succ (k+2)) (g1 e.ws) e.ls e.pz false _ e.ws n (by omega) y e.ws [] rfl hu
     . simp only [hszT,↓reduceIte] at f ⊢
       cases hc:beq (b8 false e.ws) (2^pairs.length - 1)
       . simp [hc] at f
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,false_eq_true] at f ⊢
         rw [Nat.beq_eq.mp hszT] at f;rw [K9 M (2^pairs.length - 1) (e5 lanes.length) (succ (k+2)) e.ls e.pz _ e.ws];exact f
lemma Nh {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (ax:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j6 (e1 p.1) (f2 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (ci:(ws.map E.tt).Nodup) (cd:∀ w ∈ ws,d4 M pairs lanes w)
  (bl:p3 avM_fn lanes (k+3) nb.toNat pz ws)
  (ba:l9 (e1 M) (f2 M) target nb.toNat ls zs (ws.map E.tt).toFinset)
  (bj:zs.length<=k+3) (dl:ws.map E.tt≠[target]) :
  ∃ (c:g8) (nb':Bool),
   (if !nb||beq ws.length (k+4) then
     b8 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ i3 M (2^pairs.length - 1) (e5 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i3 M (2^pairs.length - 1) (e5 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ t8 M (2^pairs.length - 1) (e5 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,d4 M pairs lanes w) /\
    p3 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    l9 (e1 M) (f2 M) target nb'.toNat c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=m9 ba
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=K4 ci ba;exact absurd (by simp [hx]) dl
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=e5 lanes.length
  have b2:∀ l < lanes.length,32<=b4 pz l :=
   (t0 lanes.length pz bl.1).mp (D2 ax ci cd bl htr bj)
  have hle':zs'.length<=k+2:=by simp only [length_cons] at bj;omega
  have ai:∀ (cw:ℕ) (rest:Finset ℕ) (htl_tr:i4 (e1 M) (f2 M) target cw zs' (insert z rest))
    (bx bz:Bool) (dd cpz:ℕ) (cws:List E),
    (cws.map E.tt).Nodup->(∀ w ∈ cws,d4 M pairs lanes w) ->
    (cws.map E.tt).toFinset=insert z rest ->
    (bx=true->cws.length=k+3)->(bz=true->cws.length=k+2) ->
    ⟨dd,cpz,cws⟩ ∈ z4 m60 bx bz dd cpz cws:=by
   intro cw rest htl_tr bx bz dd cpz cws hnc n ak hT hS;unfold z4;cases bx
   . simp only [false_eq_true,↓reduceIte]
     cases bz
     . simp
     . have hd:=P3 hp hnc n (ak ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=A4 hp hnc n (ak ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases ba with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,cv,rfl,hz⟩,bc,b0,hs,rfl⟩,y⟩ |
            ⟨di,⟨A,rest,⟨a_tt,rfl,hz⟩,bc,b0,hs,rfl⟩,y⟩⟩
  . have htl_tr:=m9 y
    have bo:z ∉ rest:=fun hm=>b0 (hs ▸ Finset.mem_union_right _ hm);have htr_card:=n0 htl_tr;rw [Finset.card_insert_of_notMem bo] at htr_card;have be:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have cu:b_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,bt,rfl⟩:=mem_map.mp be;obtain ⟨wb,bs,rfl⟩:=mem_map.mp cu;have cx:wa≠wb:=fun he=>cv (congrArg E.tt he);have go:∀ {d:Bool} {nu_out:ℕ} {a b:E} {l0 l1 post:List E},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map E.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ e1 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      l9 (e1 M) (f2 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,d4 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->b8 d cws=m60) ->
      ∃ c ∈ i3 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,d4 M pairs lanes w) /\
        p3 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        l9 (e1 M) (f2 M) target nu_out c.ls zs' (c.ws.map E.tt).toFinset:=by
     intro d nu_out a b l0 l1 post cs bi cl hz' ca aj ct;have htl_tr_out:=m9 aj
     let r:=l0++l1++post
     have q:ws.Perm (a::b::r):=by
      rw [bi];have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle;have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have al:((a::b::r).map E.tt).Nodup:=(q.map E.tt).nodup_iff.mp ci;have aw:a.tt ∉ r.map E.tt:=fun hm=>(List.nodup_cons.mp al).1 (List.mem_cons_of_mem _ hm);have br:b.tt ∉ r.map E.tt:=(List.nodup_cons.mp (List.nodup_cons.mp al).2).1;have ap:(r.map E.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp al).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp al).1 (by simp [he])
     have cp:ws.length=r.length+2:=by simpa using q.length_eq
     have a2:d4 M pairs lanes a:=cd a (q.mem_iff.mpr (by simp))
     have ao:d4 M pairs lanes b:=cd b (q.mem_iff.mpr (by simp))
     have an:∀ w ∈ r,d4 M pairs lanes w:=fun w hw=>cd w (q.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz';have ce:r6 M z ws=true :=
      Ai hz_props.2.1 hz_props.2.2 (fun hm=>b0 (List.mem_toFinset.mpr hm))
     have cr:h8 ls a.tt b.tt z=true:=Ow ls a.tt b.tt z ca;have cz:∃ isOr:Bool,z=if isOr then a.tt|||b.tt else a.tt&&&b.tt:=by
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
     let znc:=m1 lanes.length^^^zc
     let nw:E:=⟨z,zlo,zhi,zs0,zs1,za0,za,zb,zc,znc⟩
     have ac:d4 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,false_eq_true] at ag zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst ag;exact Oy a2 ao
      . subst ag;exact Px a2 ao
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
     have hli:=Jt (nw:=nw) isOr a2 ao ag rfl hz' q (Kx bl cs) b2 e af;have hstep_inv:=hli.1;have hpz0_lt:=hli.2.1;have bn:∃ cws cpz,
       cws=(match e,af with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match e,af with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,d4 M pairs lanes w) /\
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
     have o:cpz&&&gd=gd:=D2 ax hnc n hstep_inv' (ak ▸ htl_tr_out) hle';have az:pz0&&&gd=gd:=by
      rw [t0 lanes.length pz0 hpz0_lt];intro l hl;have h32c:=(t0 lanes.length cpz hstep_inv'.1).mp o l hl;have hsub_le:b4 cpz l<=b4 pz0 l:=by
       rw [a1];have hac_bl:=k9 a2;have hbc_bl:=k9 ao;have db:∀ j < lanes.length,31<=b4 pz0 j:=by
        intro j hj;have hq:b4 pz0 j+b4 nw.c j=b4 pz j+b4 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=b2 j hj
        have:=(k9 ac).2 j hj |>.1
        omega
       cases e <;> cases af
       . exact le_refl _
       . rw [(k7 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=db j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(k7 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=db j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=k7 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=db j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=k7 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=db j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have cn:b8 d cws=m60:=ct cws hnc n ak;have ae:lor (lor (lor 0 (b8 d l0)) (b8 d l1)) (b8 d post)=b8 d r:=by
      simp [r,y5,Nat.or_assoc]
     have cy:⟨z,cpz,cws⟩ ∈ j3 M m60 gd d (k+3) ws.length ls pz ws a b (e0 d a) (e0 d b)
       (lor (lor 0 (b8 d l0)) (b8 d l1)) r post isOr:=by
      unfold j3;have hpor':h8 ls a.tt b.tt (if isOr then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,false_eq_true] at ag ⊢ <;> simpa [h9,i0,<- ag] using cr
      have hfr':(if isOr then m6 M z ws else m4 z ws)=true:=by
       cases isOr <;> simp only [↓reduceIte,false_eq_true]
       . exact Jy ce
       . exact Kh ce
      have d3:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(ax p hp).2.1 (by rw [h0,Nat.and_zero])
      have c3:(if isOr then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=pz0:=by
       have h1:=Nd d3 a2 ao bl.1 b2 (fun l hl=>(bl.2 l hl).1) isOr;simpa [pz0,nw,zc,za,zb] using h1
      have bm:beq (land pz0 gd) gd=true:=Nat.beq_eq.mpr az;simp only [hpor',c3,bm,Bool.not_true,false_eq_true,↓reduceIte];have ar:lor (lor (lor (lor 0 (b8 d l0)) (b8 d l1)) (b8 d post)) (if d then zs1 else zs0) =
        e0 d nw|||b8 d r:=by
       rw [ae,i0,Nat.or_comm];cases d <;> rfl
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
       have df:gd>>>5=m1 lanes.length:=Ky lanes.length
       cases isOr <;> simp only [↓reduceIte,false_eq_true] at ag ⊢ <;> simp [nw,ag,zlo,zhi,zs1,zs0,za0,za,zb,zc,znc,df,h9,i0,q5]
      have d1:(if isOr then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases isOr <;> simp [ag]
      have c1:land (if isOr then lor a.lo b.lo else land a.lo b.lo)
        (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases isOr <;> rfl
      have c2:xor (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi))
        (land (if isOr then lor a.lo b.lo else land a.lo b.lo) (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases isOr <;> rfl
      have bw:lor (lor (lor (lor 0 (b8 d l0)) (b8 d l1)) (b8 d post))
        (if d then xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi)
         else land (if isOr then lor a.lo b.lo else land a.lo b.lo) (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi))) =
        e0 d nw|||b8 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,h9,i0,q5] using ar
      rw [bd,d1,bw,ae,c2,c1];simp only [hfr',Bool.not_true,false_eq_true,↓reduceIte,mem_append]
      cases hka:e <;> cases hkb:af <;> simp only [hka,hkb] at ad a1
      . subst ad;subst a1
        left;left;left;have aa:ble (sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at f;omega)
        have u:beq (e0 d nw|||b8 d r) m60=true:=by simpa [Nat.beq_eq,m5] using cn
        have de:(!(d&&beq ws.length (k+3))||(beq (lor (b8 d r) nw.s0) m60||beq (lor (b8 d r) nw.a0) m60))=true:=by
         cases hcd:d&&beq ws.length (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,cg⟩:=and_eq_true_iff.mp hcd;have hlen0':=Nat.beq_eq.mp cg;exact Ll hp hnc n (ak ▸ htl_tr_out) hle' (by simp;omega)
        simp only [aa,u,de,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out false (d&&beq ws.length (k+3)) z pz0 (nw::r) hnc n ak (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst ad;subst a1
        left;right;have aa:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:beq (land (sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:beq (lor (e0 d nw|||b8 d r) (e0 d b)) m60=true:=by
         rw [Nat.beq_eq,i0,<- cn,m5,m5];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (e0 d nw).testBit i <;> cases (b8 d r).testBit i <;> cases (e0 d b).testBit i <;> rfl
        have cj:(!(d&&beq (succ ws.length) (k+3))||z7 m60 (b8 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases hcd:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,b1⟩:=and_eq_true_iff.mp hcd;have hlen1':=Nat.beq_eq.mp b1;exact Af hp hnc n (ak ▸ htl_tr_out) hle' (by simp;omega)
        simp only [aa,aq,u,cj,Bool.or_true,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc n ak
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst ad;subst a1
        left;left;right;have aa:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:beq (land (sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:beq (lor (e0 d nw|||b8 d r) (e0 d a)) m60=true:=by
         rw [Nat.beq_eq,i0,<- cn,m5,m5];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (e0 d nw).testBit i <;> cases (b8 d r).testBit i <;> cases (e0 d a).testBit i <;> rfl
        have cj:(!(d&&beq (succ ws.length) (k+3))||z7 m60 (b8 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases hcd:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,b1⟩:=and_eq_true_iff.mp hcd;have hlen1':=Nat.beq_eq.mp b1;exact Af hp hnc n (ak ▸ htl_tr_out) hle' (by simp;omega)
        simp only [aa,aq,u,cj,Bool.or_true,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc n ak
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst ad;subst a1
        right;have aa:ble (succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:beq (land (sub (sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr o;simp only [aa,aq,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc n ak
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
     have bv:⟨z,cpz,cws⟩ ∈ i3 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have ck:⟨z,cpz,cws⟩ ∈ i3 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Kj l0 [] 0 l1 post ⟨z,cpz,cws⟩;have dg:g5 (l0.reverse++[]) l1.reverse post=r:=by simp [g5,r]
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
    . have bh:b8 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp av with cm | bb
       . cases nb with
         | false=>exact P7 hp cd htr
         | true=>simp at cm
       . exact A4 hp ci cd htr bj (Nat.beq_eq.mp bb)
      have t:l9 (e1 M) (f2 M) target 0 z zs' (insert z rest):=by
       rcases Bool.or_eq_true_iff.mp av with cm | bb
       . cases nb with
         | false=>simpa using y
         | true=>simp at cm
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp bb
         have hwr:ws.length<=rest.card+2:=by
          rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup ci,hs];have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest;have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have d2:(insert z rest).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem bo];omega
         exact Kb y d2
      have au:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,d4 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->b8 false cws=m60:=fun cws _ n ak =>
       P7 hp n (ak ▸ m9 t)
      obtain ⟨l0,l1,post,bi | bi⟩:=Ba bt bs cx
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) bi hs hz ay t au
        exact ⟨c,false,by simp [av,bh,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) bi (by rw [hs,Finset.pair_comm]) (Ax M wa.tt wb.tt ▸ hz) (by tauto) t au
        exact ⟨c,false,by simp [av,bh,hc,m60,gd],rest_ex⟩
    . have dj:nb=true:=by
       cases nb with
       | false=>simp at av
       | true=>rfl
      subst dj;have bg:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact av (by simp [hb])
      obtain ⟨l0,l1,post,bi | bi⟩:=Ba bt bs cx
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) bi hs hz ay y (fun _ _ n ak=>D1 hp n (ak ▸ htl_tr))
        exact ⟨c,true,by simp [bg,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) bi (by rw [hs,Finset.pair_comm]) (Ax M wa.tt wb.tt ▸ hz) (by tauto) y (fun _ _ n ak=>D1 hp n (ak ▸ htl_tr))
        exact ⟨c,true,by simp [bg,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at di
    | true =>
     have t:l9 (e1 M) (f2 M) target 0 z zs' (insert z rest):=by simpa using y
     have htl_tr0:=m9 t;have bo:z ∉ rest:=fun hm=>b0 (hs ▸ Finset.mem_union_right _ hm);have htr_card:=n0 htl_tr0;rw [Finset.card_insert_of_notMem bo] at htr_card;have be:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,ch,rfl⟩:=mem_map.mp be;have hz_props:=Finset.mem_filter.mp hz;have bk:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1;have co:ws.length<=k+3:=by
      rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup ci,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have ce:r6 M z ws=true :=
      Ai hz_props.2.1 hz_props.2.2 (fun hm=>b0 (List.mem_toFinset.mpr hm))
     have cq:z5 ls a.tt z=true:=Og ls a.tt z (by
      rcases bc with h0 | hm | dc
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr dc))
     obtain ⟨l0,post,bi⟩:=List.append_of_mem ch
     let r:=l0++post
     have q:ws.Perm (a::r):=by rw [bi];exact List.perm_middle
     have bu:((a::r).map E.tt).Nodup:=(q.map E.tt).nodup_iff.mp ci;have aw:a.tt ∉ r.map E.tt:=(List.nodup_cons.mp bu).1;have ap:(r.map E.tt).Nodup:=(List.nodup_cons.mp bu).2;have cp:ws.length=r.length+1:=by simpa using q.length_eq
     have a2:d4 M pairs lanes a:=cd a ch;have an:∀ w ∈ r,d4 M pairs lanes w:=fun w hw=>cd w (q.mem_iff.mpr (by simp [hw]))
     let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have ac:d4 M pairs lanes nw:=by
      subst bk;exact Oz (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(ax p h).1) a2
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
     have hli:=Jz (nw:=nw) (fun p h=>(ax p h).1) a2 bk rfl hz q bl b2 e;have hstep_inv:=hli.1;have hpz0_lt:=hli.2.1;have am:z ∉ r.map E.tt:=fun hm=>bo (ah z |>.mp hm).1;have bf:z≠a.tt:=fun he=>b0 (hs ▸ by simp [he])
     let cws:=if e then nw::a::r else nw::r
     let cpz:=if e then (pz - a.c) - a.c else pz - a.c
     have m:(cws.map E.tt).Nodup:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,false_eq_true]
      . exact List.nodup_cons.mpr ⟨am,ap⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,bf,am],List.nodup_cons.mpr ⟨aw,ap⟩⟩
     have n:∀ w ∈ cws,d4 M pairs lanes w:=by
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
     have o:cpz&&&gd=gd:=D2 ax m n hstep_inv (ak ▸ htl_tr0) hle';have az:(pz - a.c)&&&gd=gd:=by
      rw [t0 lanes.length (pz - a.c) hpz0_lt];intro l hl;have h32c:=(t0 lanes.length cpz hstep_inv.1).mp o l hl
      cases hka:e <;> simp only [cpz,hka,↓reduceIte,false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=k9 a2
        have hsa:=k7 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=b2 j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have bp:b8 false cws=m60:=P7 hp n (ak ▸ htl_tr0);have ae:lor (lor 0 (b8 false l0)) (b8 false post)=b8 false r:=by
      simp [r,y5]
     have dk:⟨z,cpz,cws⟩ ∈ D6 M m60 gd (k+3) ws.length ls pz ws a (lor 0 (b8 false l0)) r post:=by
      unfold D6;have hpor':z5 ls a.tt (xor M a.tt)=true:=by simpa [q5,<- bk] using cq
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr az;have hfr':r6 M (xor M a.tt) ws=true:=by simpa [q5,<- bk] using ce
      simp only [hpor',Bool.not_true,false_eq_true,↓reduceIte,hpz0',hfr',mem_append];have bd:(⟨xor M a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:E)=nw:=by
       simp [nw,bk,q5]
      have ar:lor (lor (lor 0 (b8 false l0)) (b8 false post)) a.a0 =
        e0 false nw|||b8 false r:=by
       rw [ae,i0,Nat.or_comm];rfl
      rw [bd,ar,show xor M a.tt=z from bk.symm]
      cases hka:e <;> simp only [cws,cpz,hka,↓reduceIte,false_eq_true] at m n ak f o bp ⊢
      . left
        have aa:ble ws.length (k+3)=true:=Nat.ble_eq.mpr co;have u:beq (e0 false nw|||b8 false r) m60=true:=by simpa [Nat.beq_eq,m5] using bp
        simp [aa,u]
      . right
        have aa:ble (succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:beq (lor (e0 false nw|||b8 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,i0,<- bp,m5,m5];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor];change ((e0 false nw).testBit i||(b8 false r).testBit i||(e0 false a).testBit i) =
             ((e0 false nw).testBit i||((e0 false a).testBit i||(b8 false r).testBit i))
         cases (e0 false nw).testBit i <;> cases (b8 false r).testBit i <;> cases (e0 false a).testBit i <;> rfl
        simp only [aa,aq,u,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have cc:⟨z,cpz,cws⟩ ∈ t8 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have ck:⟨z,cpz,cws⟩ ∈ t8 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply Lq l0 [] 0 post ⟨z,cpz,cws⟩;simpa [r] using dk
      rwa [<- bi] at ck
     have cb:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [cb,cc,m60,gd],zs',hle',m,n,hstep_inv,ak ▸ t⟩
theorem Ad {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (a2:target≠0) (a1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j6 (e1 p.1) (f2 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,d4 M pairs lanes w) ->
   p3 avM_fn lanes k nb.toNat pz ws ->
   l9 (e1 M) (f2 M) target nb.toNat ls zs (ws.map E.tt).toFinset ->
   zs.length<=k ->
   j4 M target (M^^^target) (2^pairs.length - 1) (e5 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws h _ _ e f;have aa:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst aa;obtain ⟨x,rfl,hx⟩:=K4 h e
  cases nb <;> simp [j4,u4,z6,At,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws h _ _ e f
   cases nb
   . unfold j4 u4;simp only [z6,false_eq_true,↓reduceIte];exact P8 h (m9 e) f
   . unfold j4 u4;simp only [z6,↓reduceIte];exact P8 h (m9 e) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws h y _ e f
    cases nb
    . unfold j4 u4;simp only [z6,false_eq_true,↓reduceIte];exact Z8 h (fun w hw=>(y w hw).sub) a2 a1 (m9 e) f
    . unfold j4 u4;simp only [z6,↓reduceIte];exact Z8 h (fun w hw=>(y w hw).sub) a2 a1 (m9 e) f
   | succ k =>
    intro nb ls pz zs ws h y o e f;have q:ws.length<=k+4:=by
     have hc:=n0 (m9 e);rw [List.toFinset_card_of_nodup h,List.length_map] at hc;omega
    have m:∀ l < lanes.length,32<=b4 pz l :=
     (t0 lanes.length pz o.1).mp (D2 t h y o (m9 e) f)
    apply Ls (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     h y o.1 m q
    rw [or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [At,hg]
    . right
      obtain ⟨c,nb',n,zs',hle',hnc,u,j,i⟩:=Nh hp t h y o e f hg;unfold m2;simp only [u7]
      by_cases s:(!nb||beq ws.length (k+4))=true
      . simp only [s,↓reduceIte] at n ⊢
        obtain ⟨r,rfl,z⟩:=n;have v:beq (b8 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr r;simp only [v,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true];exact ⟨c,z,ih false c.ls c.pz zs' c.ws hnc u j i hle'⟩
      . simp only [s,false_eq_true,↓reduceIte,any_append,List.any_map,Function.comp_def,or_eq_true,List.any_eq_true] at n ⊢
        rcases n with ⟨rfl,z⟩ | ⟨rfl,ab⟩
        . left;exact ⟨c,z,ih true c.ls c.pz zs' c.ws hnc u j i hle'⟩
        . right;exact ⟨c,ab,ih false c.ls c.pz zs' c.ws hnc u j i hle'⟩
def w3 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*w3 tt rest
def w4 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*w4 tt rest
lemma Kr (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  H7 (w3 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [w3],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold w3;have e:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n4];simp only [List.getD_cons_zero];have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*w3 tt rest) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [Nat.beq_eq,h9] using he
    | succ l =>
     rw [n3];have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*w3 tt rest)/64 =
       w3 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Ks (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  H7 (w4 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [w4],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold w4;have e:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n4];simp only [List.getD_cons_zero];have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*w4 tt rest) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [Nat.beq_eq,h9] using he
    | succ l =>
     rw [n3];have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*w4 tt rest)/64 =
       w4 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma H5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (j:∀ w ∈ ws,d4 M pairs lanes w) (f:ws.length<=63) :
  e6 ws < 64^lanes.length /\
  ∀ l < lanes.length,b4 (e6 ws) l=g4 ws l/\g4 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [e6,g4,L9],by simp [g4]⟩⟩
 | cons w rest ih =>
  have hwf_w:=j w (by simp)
  have h:∀ x ∈ rest,d4 M pairs lanes x:=fun x hx=>j x (List.mem_cons_of_mem _ hx);have ⟨i,e⟩:=ih h (by simp only [length_cons] at f;omega)
  have hc_bl:=k9 hwf_w;have hadd:=P2 lanes.length w.c (e6 rest) hc_bl.1 i (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(e l hl).1;have:=(e l hl).2
   simp only [length_cons] at f;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩;change b4 (w.c+e6 rest) l=b4 w.c l+g4 rest l /\
   b4 w.c l+g4 rest l<=rest.length+1
  rw [hadd.2 l hl,(e l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(e l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i2:ℕ:=36
def b3:ℕ:=68719476735
def f6:ℕ:=3468820813
lemma Oe:b3=2^i2 - 1:=by decide +kernel
lemma y6 (r:ℕ):b3.testBit r=decide (r < i2):=by
 rw [Oe,Nat.testBit_two_pow_sub_one]
def Bb:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Qk (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def w9:List (List Bool):=Bb.map Qk
def U:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def X0 (M:ℕ):Finset ℕ:=(U.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def b9 (M k:ℕ):Prop:=¬ j6 (e1 M) (f2 M) (f6&&&M) k 1 (X0 M)
def E1 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (p7 pairs w.tt)&&beq w.hi (p6 pairs w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (w3 w.tt lanes)&&beq w.b (w4 w.tt lanes)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (m1 lanes.length) w.c)
def F6 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=p7 pairs w
 let hi:=p6 pairs w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=w3 w lanes
 let b:=w4 w lanes
 let c:=lor a b
 let nc:=xor (m1 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def t5:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then t5 xs acc else t5 xs (x::acc)
lemma L7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:E1 M pairs lanes w=true):d4 M pairs lanes w:=by
 unfold E1 at h;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,h9,i0,q5] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Kr w.tt lanes
 . rw [hb];exact Ks w.tt lanes
def step (w:List Bool) (g:Gate):List Bool:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f7 (E:List (List Bool)) (i:ℕ):ℕ:=v0 (E.map fun w=>w.getD i false)
theorem Mg (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem u3 (E:List (List Bool)) (i r:ℕ) :
  (f7 E i).testBit r=(E.getD r []).getD i false:=by
 rw [f7,S2,Mg]
theorem T1 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_mem h
theorem T0 {E:List (List Bool)} {r:ℕ} (h:E.length<=r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Mi {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Mh {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Ap (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>step w g)).getD r []=if r < E.length then step (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem T5 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f7 (E.map (fun w=>step w g)) i=f7 E i:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [u3,u3,Ap]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Mi (by rw [hl _ (T1 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [T0 (Nat.le_of_not_lt h)]
theorem Nj {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L<=i):f7 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [u3,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (T1 h)];exact hi)
 . rw [T0 (Nat.le_of_not_lt h)];rfl
theorem Om {E:List (List Bool)} (hN:E.length=i2) (i r:ℕ) (hr:i2<=r) :
  (f7 E i).testBit r=false:=by
 rw [u3,T0 (by omega)];rfl
lemma Ay {x:ℕ} (hx:∀ r,i2<=r->x.testBit r=false):x&&&b3=x:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,y6]
 by_cases h:r < i2 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Bc {x:ℕ} (hx:∀ r,i2<=r->x.testBit r=false):x|||b3=b3:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,y6]
 by_cases h:r < i2 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def T6 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem w6 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=i2) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i2->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (i2<=r->z.testBit r=false)) :
  f7 (E.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [u3,Ap]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Mh (w:=E.getD r []) (g:=g)
   rw [hl _ (T1 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Be:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def u5 (gs:List Gate):ℕ:=(gs.filter fun g=>Be g.op).length
lemma Jq (C:Circuit):u5 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold u5 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem Nl {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=i2) (av:Finset ℕ) (e:∀ i,j2 b3 av (f7 E i))
  (g:Gate) (hg:T6 g) :
  ∃ z,(j2 b3 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e1 b3 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ f2 b3 a)) /\
   f7 (E.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨o,n⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at o;simp only at n;have hi:=Om hN;have l:∀ r,i2<=r->b3.testBit r=false:=fun r hr=>by rw [y6];simp;omega
 have hmk':∀ r,r < i2->b3.testBit r=true:=fun r hr=>by rw [y6];simp;omega
 match inputs,n with
 | [],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨b3,Or.inl (Or.inr (Or.inl rfl)),w6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],l r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),w6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨b3,Or.inl (Or.inr (Or.inl rfl)),w6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],l r⟩
 | [i],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨f7 E i,Or.inl (e i),w6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [u3,GateOp.eval],hi i r⟩
  . refine ⟨f7 E i,Or.inl (e i),w6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [u3,GateOp.eval],hi i r⟩
  . refine ⟨b3^^^f7 E i,?_,w6 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | m
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:b3^^^f7 E i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:b3^^^f7 E i=b3
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f7 E i,m,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,u3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,l r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨f7 E i&&&f7 E j,?_,w6 hl hN _ _ ?_⟩
    . by_cases k:f7 E i&&&f7 E j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f7 E i&&&f7 E j=b3
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with v | u | t
          . simp [v] at k
          . left;rw [u,Nat.and_comm,Ay (hi j)];exact e j
          . rcases e j with s | q | p
            . simp [s] at k
            . left;rw [q,Ay (hi i)];exact e i
            . by_cases he:f7 E i=f7 E j
              . left;rw [he,Nat.and_self];exact e j
              . exact Or.inr (Or.inl ⟨_,t,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [u3,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨f7 E i|||f7 E j,?_,w6 hl hN _ _ ?_⟩
    . by_cases k:f7 E i|||f7 E j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f7 E i|||f7 E j=b3
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with v | u | t
          . left;rw [v,Nat.zero_or];exact e j
          . rw [u,Nat.or_comm,Bc (hi j)] at f;exact absurd rfl f
          . rcases e j with s | q | p
            . left;rw [s,Nat.or_zero];exact e i
            . rw [q,Bc (hi i)] at f;exact absurd rfl f
            . by_cases he:f7 E i=f7 E j
              . left;rw [he,Nat.or_self];exact e j
              . exact Or.inr (Or.inl ⟨_,t,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [u3,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨b3^^^f7 E i,?_,w6 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | m
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:b3^^^f7 E i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:b3^^^f7 E i=b3
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f7 E i,m,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,u3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,l r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def H8 (gs:List Gate) (E:List (List Bool)):List (List Bool):=gs.foldl (fun E g=>E.map (fun w=>step w g)) E
theorem Nx (gs:List Gate) :
  ∀ E,H8 gs E=E.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro E;simp [H8]
 | cons g gs ih=>intro E;show H8 gs (E.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Ny (gs:List Gate) (hg:∀ g ∈ gs,T6 g)
  (p:f6≠0) (n:f6≠b3) :
  ∀ (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),(∀ w ∈ E,w.length=L)->E.length=i2 ->
   (∀ i,j2 b3 av (f7 E i))->∀ o,f7 (H8 gs E) o=f6 ->
   j6 (e1 b3) (f2 b3) f6 gs.length (u5 gs) av:=by
 induction gs with
 | nil =>
  intro L E av _ _ e o ho
  rcases (ho ▸ e o) with h0 | h1 | l
  . exact absurd h0 p
  . exact absurd h1 n
  . exact l
 | cons g gs ih =>
  intro L E av hl hN e o ho;obtain ⟨z,hz,h⟩:=Nl hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,m,rfl⟩:=mem_map.mp hw;simp [step,hl w0 m]
  have hN':(E.map (fun w=>step w g)).length=i2:=by simp [hN]
  have f:u5 gs<=u5 (g::gs):=by
   unfold u5;rw [List.filter_cons];split_ifs <;> simp
  rw [length_cons]
  rcases hz with q | ⟨a,ha,b,hb,r,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,j2 b3 av (f7 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact q
     . rw [T5 hl g hi];exact e i
    exact Or.inl (A5 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,j2 b3 (insert z av) (f7 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [T5 hl g hi]
       rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,r,z,hz,
     A5 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,j2 b3 (insert z av) (f7 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [T5 hl g hi]
       rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:u5 (g::gs)=u5 gs+1:=by
     unfold u5;rw [List.filter_cons,if_pos (by simp [Be,k])];simp
    have j:u5 (g::gs) - 1=u5 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Py:w9.length=i2:=by decide +kernel
lemma Bd:∀ w ∈ w9,w.length=12:=by decide +kernel
lemma G3:f6≠0/\f6≠b3/\f6&&&b3=f6:=by decide +kernel
lemma Oq:(List.range 12).all (fun i =>
 let x:=f7 w9 i
 beq x 0||beq x b3||(U.map (fun u=>land u b3)).contains x)=true:=by decide +kernel
lemma Op:v0 (Bb.map (fun p=>(3468820813:ℕ).testBit (6*p.1.val+p.2.val)))=f6:=by decide +kernel
def L3 (i j w:Nat):Nat:=J9 (Nat.pow 2 i) fun pi=>J9 (Nat.pow 2 j) fun pj=>Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma dL (i j w:Nat):L3 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold L3;rw [z6,z6,N1,N1];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Lc (i j w k:Nat) :
  (L3 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [dL]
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
def l5:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>L3 i j (l5 xs w)
def R0:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (R0 xs)
theorem G1 (xs:List (Nat×Nat)) (w k:Nat) :
  (l5 xs w).testBit k=w.testBit (R0 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Lc i j _ k).trans (ih _)
theorem La (xs:List (Nat×Nat)):Function.Injective (l5 xs):=by
 intro x y eq;apply Nat.eq_of_testBit_eq;intro k;obtain ⟨j,rfl⟩:=(R0 xs).surjective k;simpa only [G1] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Kz (xs:List (Nat×Nat)) (a b:Nat) :
  l5 xs (a&&&b)=l5 xs a&&&l5 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [G1,Nat.testBit_land]
theorem Li (xs:List (Nat×Nat)) (a b:Nat) :
  l5 xs (a|||b)=l5 xs a|||l5 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [G1,Nat.testBit_lor]
theorem Lb (xs:List (Nat×Nat)) (a b:Nat) :
  l5 xs (a^^^b)=l5 xs a^^^l5 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [G1,Nat.testBit_xor]
theorem Kt (xs:List (Nat×Nat)):l5 xs 0=0:=by
 apply Nat.eq_of_testBit_eq;intro j;simp [G1]
theorem Kc (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  j6 (e1 m) (f2 m) g k nu s ->
  j6 (e1 (l5 xs m)) (f2 (l5 xs m))
   (l5 xs g) k nu (s.image (l5 xs)):=by
 let f:=l5 xs
 have fi:Function.Injective f:=La xs;have z0:f 0=0:=Kt xs;have i {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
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
      . exact Finset.mem_insert.mpr (Or.inl (Kz xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Li xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,i pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Lb xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def k0 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def a3 (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=¬ j6 (e1 M) (f2 M) (f6&&&M) k 1 (k0 M A)
def z3:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::z3 xs (am/2) else z3 xs (am/2)
def B (am:ℕ):List ℕ:=z3 U am
theorem Kv {M k:ℕ} (h:b9 M k):a3 M U k:=h
theorem Aa {M k:ℕ} (h:a3 M U k):b9 M k:=h
theorem Ob {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):k0 M A ⊆ k0 M A':=by
 intro x hx;simp only [k0,Finset.mem_filter,List.mem_toFinset,mem_map] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem Y4 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':a3 M A' k):a3 M A k :=
 fun hb=>h' (G5 hb (Ob h))
theorem Kl {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':a3 M A' k):a3 M A k :=
 Y4 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem L1 (L:List ℕ):∀ (am a:ℕ),a ∈ z3 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [z3] at ha
 | cons x xs ih =>
  intro am a ha;simp only [z3] at ha;split_ifs at ha
  . rcases mem_cons.mp ha with rfl | h'
    . exact mem_cons.mpr (Or.inl rfl)
    . exact mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Js (am:ℕ) {M k:ℕ} (h:b9 M k):a3 M (B am) k :=
 Y4 (fun a ha=>L1 U am a ha) h
def Z (M:ℕ) (A:List ℕ) (K:ℕ) (e:List ℕ):Prop:=∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ k0 M A->(∀ r ∈ e,r&&&M ∈ S)->¬ l9 (e1 M) (f2 M) (f6&&&M) 1 0 zs S
theorem O8 {M K:ℕ} {A:List ℕ} (h:Z M A K []) :
  a3 M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Lh hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
theorem Lr (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=by
 intro zs S i hS e f
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S i hS ?_ f
   intro r hr
   rcases mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact e r hr'
 . refine h1 zs S i ?_ e f
   intro x hx;have hxA:=hS hx;simp only [k0,Finset.mem_filter,List.mem_toFinset,mem_map] at hxA ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=List.all_eq_true.mp hA a ha;simp only [or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | h
   . exact absurd hx hw
   . exact h
def H9 (M:ℕ) (e:List ℕ) (l:List E):Bool:=e.all (fun r=>(l.map E.tt).contains (land r M))
def l3 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=r7 M target (List.range i2)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (t5 raw []).map (F6 pairs lanes)
def v9 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (e:List E)
  (A:List ℕ):Bool :=
 let pairs:=r7 M target (List.range i2)
 beq (land M b3) M &&
 beq target (land f6 M)&&!beq target 0&&!beq target M &&
 beq ngoal (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq guard (e5 lanes.length) &&
 beq binit (j8 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land f6 p.1) 0&&!beq (land f6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map E.tt).Nodup &&
 e.all (E1 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map E.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def e7 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=r7 M target (List.range i2)
 beq (land M b3) M &&
 beq target (land f6 M)&&!beq target 0&&!beq target M &&
 beq ngoal (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq guard (e5 lanes.length) &&
 beq binit (j8 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land f6 p.1) 0&&!beq (land f6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def p9 (M target ngoal m60:ℕ):Bool :=
 let pairs:=r7 M target (List.range i2)
 beq (land M b3) M &&
 beq target (land f6 M)&&!beq target 0&&!beq target M &&
 beq ngoal (xor M target) &&
 beq m60 (2^pairs.length - 1)
def c4 (M guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 beq guard (e5 lanes.length) &&
 beq binit (j8 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land f6 p.1) 0&&!beq (land f6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
theorem c6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (hb:p9 M target ngoal m60=true)
  (hl:c4 M guard binit K lanes=true) :
  e7 M target ngoal m60 guard binit K lanes=true:=by
 unfold e7;unfold p9 at hb;unfold c4 at hl;simp only [and_eq_true] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
theorem Ln (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (e:List E)
  (A:List ℕ) :
  v9 M target ngoal m60 guard binit K lanes e A =
   (e7 M target ngoal m60 guard binit K lanes &&
   decide (e.map E.tt).Nodup &&
   e.all (E1 M (r7 M target (List.range i2)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map E.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem Am:∀ (xs e:List ℕ) (y:ℕ),y ∈ t5 xs e<->y ∈ xs\/y ∈ e:=by
 intro xs
 induction xs with
 | nil=>intro e y;simp [t5]
 | cons x xs ih =>
  intro e y
  by_cases hc:e.contains x=true
  . have hx:x ∈ e:=List.contains_iff_mem.mp hc
    rw [t5,if_pos hc,ih,mem_cons];constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [t5,if_neg hc,ih,mem_cons,mem_cons]
    tauto
theorem Lo:∀ (xs e:List ℕ),e.Nodup->(t5 xs e).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro e h;rw [t5];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro e h
  by_cases hc:e.contains x=true
  . rw [t5,if_pos hc];exact ih e h
  . rw [t5,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Qj (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(F6 pairs lanes w).tt=w:=rfl
theorem Nv (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (F6 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Qj]
theorem Au (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (l3 M target lanes A).map E.tt =
   t5 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Nv _ _ _
theorem Nk {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  E1 M pairs lanes (F6 pairs lanes y)=true:=by
 unfold E1 F6;simp only [hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem Aq {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ l3 M target lanes A) :
  ∃ x ∈ A,w=F6 (r7 M target (List.range i2)) lanes (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only [l3,mem_map] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Am _ [] y).mp hy;simp only [List.not_mem_nil,or_false,List.mem_filter,mem_map,and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem Q8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:e7 M target ngoal m60 guard binit K lanes=true) :
  v9 M target ngoal m60 guard binit K lanes (l3 M target lanes A) A=true:=by
 rw [Ln,h,Bool.true_and];simp only [and_eq_true,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Au];exact Lo _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=Aq hw;exact Nk (by rw [h9,h9,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((l3 M target lanes A).map E.tt).contains (land x M))=true
   rw [Au]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr;apply (Am _ _ _).mpr;left;simp only [List.mem_filter,mem_map,and_eq_true,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=Aq hw;exact List.contains_iff_mem.mpr (mem_map.mpr ⟨x,hx,rfl⟩)
theorem F {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Oc ha hl
theorem Ku {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:Z M A K req'):Z M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp e r hr))) hpor
theorem Al {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (ag:v9 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,a3 p.1 A (p.2 - 1))
  (am:∀ l ∈ inpw.sublists.filter (fun l=>H9 M req l&&v5 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ l9 (e1 M) (f2 M) target 1 0 zs (l.map E.tt).toFinset) :
  Z M A K req:=by
 unfold v9 at ag;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h9,q5,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at ag
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a2,i⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=ag
 have be:target≠0:=fun he=>by simp [he] at ht0_b
 have bd:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=r7 M target (List.range i2)
 have k:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R3 M target (List.range i2)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j6 (e1 p.1) (f2 p.1) (target&&&p.1) (p.2 - 1) 1 (k0 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨a1,aw⟩,htp1⟩,au⟩,_⟩:=hL_chk p hp;have t:target&&&p.1=f6&&&p.1:=by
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
 have f:∀ w ∈ l,d4 M pairs lanes w:=fun w hw =>
  L7 (hwf_inpw w (List.mem_filter.mp hw).1)
 have af:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,bb⟩,rfl⟩;exact bb
  . intro b0
    have hx_av:=al b0;simp only [k0,Finset.mem_filter,List.mem_toFinset,mem_map] at hx_av
    rcases hx_av with ⟨⟨u,z,rfl⟩,b2,b1⟩
    rcases hcov_inpw u z with (h0 | h1) | o
    . exact absurd h0 b2
    . exact absurd h1 b1
    . obtain ⟨w,ao,ae⟩:=mem_map.mp o
      exact ⟨w,⟨ao,ae.symm ▸ b0⟩,ae⟩
 have hpor':l9 (e1 M) (f2 M) target 1 0 zs (l.map E.tt).toFinset:=af ▸ y;have htr':=m9 hpor';have ad:l.length<=K+1:=by
  have:=n0 htr'
  rw [List.toFinset_card_of_nodup v,List.length_map] at this;omega
 have hbi:=K6 K lanes (by omega)
  (fun p hp=>⟨(m p hp).1,by have:=(m p hp).2;omega⟩)
 have hsc:=H5 f (by omega)
 have hsub_bi:=k7 lanes.length (j8 K lanes) (e6 l) hbi.1 hsc.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=m _ o
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have ak:p3 (fun M'=>k0 M' A) lanes K 1 (binit - e6 l) l:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=s _ o;have hlb:=m _ o;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,k0 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;have ab:w ∈ inpw:=(List.mem_filter.mp hw).1;obtain ⟨u,z,ap⟩:=mem_map.mp (hsub_inpw w ab);have ba:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- ap,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [ba]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have ar:(binit - e6 l)&&&guard=guard:=by
  rw [hguard];exact D2 (avM_fn:=fun M'=>k0 M' A) s v f ak htr' j
 have bl:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=D1 k f htr';rw [hl,y9] at h1;have ai:0 < pairs.length:=by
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
         rw [Nat.testBit_land,y6] at this;simp [hb'] at this;exact this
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
         rw [Nat.testBit_land,y6] at this;simp [hb'] at this;exact this
        rw [i,Nat.testBit_land,aa,Bool.and_false]
     obtain ⟨p,au,bj,bi⟩:=ay;obtain ⟨q,bh,bg,bf⟩:=az;have o:(p,q) ∈ pairs:=by
      simp only [pairs,Q0,H4,List.mem_flatMap,mem_map,List.mem_filter,List.mem_range,
       and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨au,bj,bi⟩,q,⟨bh,bg,bf⟩,rfl⟩
     exact List.length_pos_of_mem o
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt ai) (by decide)
    omega
  . rfl
 have bk:v5 m60 guard binit K l=true:=by
  unfold v5;simp only [bl,Bool.not_false,Bool.true_and,and_eq_true,Nat.ble_eq,Nat.beq_eq,h9];refine ⟨⟨⟨ad,ar⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:beq l.length (K+1)
    . simp only [Bool.not_false];exact D1 k f htr'
    . simp only [Bool.not_true];exact A4 k v f htr' j (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact P3 k v f htr' j h
    . rfl
 have ah:H9 M req l=true:=by
  simp only [H9,List.all_eq_true,h9,List.contains_iff_mem];intro r hr;have hrS:=ax r hr;rw [<- af] at hrS;exact List.mem_toFinset.mp hrS
 have ac:l ∈ inpw.sublists.filter (fun l=>H9 M req l&&v5 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨aj,by simp [ah,bk]⟩
 exact am l ac zs j hpor'
theorem Kd {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A:List ℕ}
  (ae:v9 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,a3 p.1 A (p.2 - 1))
  (ac:v5 m60 guard binit K inpw=true ->
   !j4 M target ngoal m60 guard K true 0 (sub binit (e6 inpw)) inpw=true) :
  Z M A K A:=by
 unfold v9 at ae;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h9,q5,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at ae
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a2,k⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=ae
 have aw:target≠0:=fun he=>by simp [he] at ht0_b
 have av:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=r7 M target (List.range i2)
 have i:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R3 M target (List.range i2)
 have j:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j6 (e1 p.1) (f2 p.1) (target&&&p.1) (p.2 - 1) 1 (k0 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z,ao⟩,htp1⟩,am⟩,_⟩:=hL_chk p hp;have t:target&&&p.1=f6&&&p.1:=by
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
 have f:∀ w ∈ inpw,d4 M pairs lanes w:=fun w hw=>L7 (hwf_inpw w hw);have aj:(inpw.map E.tt).toFinset=S:=by
  rw [<- ak]
  ext x;simp only [l,List.mem_toFinset,mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,b0⟩,rfl⟩;exact b0
  . intro au
    have hx_av:=ag au;simp only [k0,Finset.mem_filter,List.mem_toFinset,mem_map] at hx_av
    rcases hx_av with ⟨⟨u,s,rfl⟩,ay,ax⟩
    rcases hcov_inpw u s with (h0 | h1) | r
    . exact absurd h0 ay
    . exact absurd h1 ax
    . obtain ⟨w,ai,ad⟩:=mem_map.mp r
      exact ⟨w,⟨ai,ad.symm ▸ au⟩,ad⟩
 have hpor':l9 (e1 M) (f2 M) target 1 0 zs (inpw.map E.tt).toFinset:=aj ▸ v;have htr':=m9 hpor';have ab:inpw.length<=K+1:=by
  have:=n0 htr'
  rw [List.toFinset_card_of_nodup hnd_inpw,List.length_map] at this;omega
 have hbi:=K6 K lanes (by omega)
  (fun p hp=>⟨(o p hp).1,by have:=(o p hp).2;omega⟩)
 have hsc:=H5 f (by omega)
 have hsub_bi:=k7 lanes.length (j8 K lanes) (e6 inpw) hbi.1 hsc.1 (fun idx e=>by
  have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=o _ r
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have a1:p3 (fun M'=>k0 M' A) lanes K 1 (binit - e6 inpw) inpw:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=j _ r;have hlb:=o _ r;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,k0 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;obtain ⟨u,s,y⟩:=mem_map.mp (hsub_inpw w hw);have az:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- y,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [az]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,s,rfl⟩),h0,h1⟩))
 have al:(binit - e6 inpw)&&&guard=guard:=by
  rw [hguard];exact D2 (avM_fn:=fun M'=>k0 M' A) j hnd_inpw f a1 htr' m
 have bf:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=D1 i f htr';rw [hl,y9] at h1;have af:0 < pairs.length:=by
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
         rw [Nat.testBit_land,y6] at this;simp [hb'] at this;exact this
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
         rw [Nat.testBit_land,y6] at this;simp [hb'] at this;exact this
        rw [k,Nat.testBit_land,aa,Bool.and_false]
     obtain ⟨p,am,bd,bc⟩:=aq;obtain ⟨q,bb,ba,b2⟩:=ar;have r:(p,q) ∈ pairs:=by
      simp only [pairs,Q0,H4,List.mem_flatMap,mem_map,List.mem_filter,List.mem_range,
       and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨am,bd,bc⟩,q,⟨bb,ba,b2⟩,rfl⟩
     exact List.length_pos_of_mem r
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt af) (by decide)
    omega
  . rfl
 have be:v5 m60 guard binit K inpw=true:=by
  unfold v5;simp only [bf,Bool.not_false,Bool.true_and,and_eq_true,Nat.ble_eq,Nat.beq_eq,h9];refine ⟨⟨⟨ab,al⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:beq inpw.length (K+1)
    . simp only [Bool.not_false];exact D1 i f htr'
    . simp only [Bool.not_true];exact A4 i hnd_inpw f htr' m (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact P3 i hnd_inpw f htr' m h
    . rfl
 have h1:=Ad (avM_fn:=fun M'=>k0 M' A) aw av i j K true 0
  (binit - e6 inpw) zs inpw hnd_inpw f a1 hpor' m
 rw [<- hngoal,<- hm60,<- hguard] at h1;have h2:=ac be;change !j4 M target ngoal m60 guard K true 0 (binit - e6 inpw) inpw=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem D0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (f:e7 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,a3 p.1 A (p.2 - 1))
  (e:([⟨0,sub binit (e6 (l3 M target lanes A)),l3 M target lanes A⟩]:List g8).all
   (fun s=>!j4 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K A :=
 Kd (Q8 f) hL (fun _=>by simpa using e)
theorem Kg {K m:ℕ}
  (f:U.all (fun x=>(land x b3==x)&&(x != 0)&&(x != b3))=true)
  (h:Z b3 (B m) K (B m)) (zs:List ℕ) (hk:zs.length<=K) :
  ¬ l9 (e1 b3) (f2 b3) f6 1 0 zs (B m).toFinset:=by
 have e {x:ℕ} (hx:x ∈ B m):x&&&b3=x/\x≠0/\x≠b3:=by
  have hp:=List.all_eq_true.mp f x (L1 U m x hx);simpa [and_eq_true,h9,and_assoc] using hp
 have ht:f6&&&b3=f6:=G3.2.2;rw [<- ht];apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx;have hp:=e hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(e hx).1];exact List.mem_toFinset.mpr hx
theorem e3 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':a3 M A' k):a3 M A k:=Kl h h'
theorem a5 (am:ℕ) {M k:ℕ} (h:b9 M k):a3 M (B am) k:=Js am h
theorem a7 {M k:ℕ} (h:b9 M k):a3 M U k:=h
theorem c9 {M k:ℕ} (h:a3 M U k):b9 M k:=h
theorem d6 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=Lr w hA h1 h2
theorem d5 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:Z M A K req'):Z M A K req:=Ku e h
theorem q0 {M K:ℕ} {A:List ℕ} (h:Z M A K []):a3 M A K:=O8 h
theorem O {a b:Bool} (h:(a&&b)=true):a=true:=(and_eq_true a b ▸ h).1
theorem N {a b:Bool} (h:(a&&b)=true):b=true:=(and_eq_true a b ▸ h).2
theorem J {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=O (O (O h))
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=N (O (O h))
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=N (O h)
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=N h
def M9 (M:ℕ) (A:List ℕ):List ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Y1 {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ M9 M A<->x ∈ k0 M A:=by
 simp only [M9,k0,List.mem_filter,mem_map,Finset.mem_filter,List.mem_toFinset,
  and_eq_true,Bool.not_eq_true',Nat.beq_eq,h9]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def X (n:ℕ):List (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::X (n/4096)
def V (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool:=beq (l5 xs M) M'&&beq (l5 xs (land f6 M)) (land f6 M')&&(M9 M A).all (fun x=>(M9 M' A').contains (l5 xs x))
theorem Y {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:V xs M M' A A'=true)
  (h:a3 M' A' k):a3 M A k:=by
 unfold V at e;simp only [and_eq_true,Nat.beq_eq,h9,List.all_eq_true,List.contains_iff_mem] at e;obtain ⟨⟨hM,hT⟩,h12⟩:=e;intro hb;have hb':=Kc xs M (f6&&&M) k 1 (k0 M A) hb;rw [hM,hT] at hb';apply h;apply G5 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Y1.mp (h12 x (Y1.mpr hx))
lemma Q5:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(z3 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [List.nodup_cons] at e;unfold z3;split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun f=>e.1 (L1 xs (m/2) x f),Q5 xs (m/2) e.2⟩
  . exact Q5 xs (m/2) e.2
def f8 (M_sub K_sub K:ℕ) (A:List ℕ):Bool:=beq (land M_sub b3) M_sub&&!beq (land f6 M_sub) 0&&!beq (land f6 M_sub) M_sub&&ble K ((A.filter (fun u=>f0 M_sub u)).length+K_sub)
theorem g2 {M_sub K_sub K m:ℕ}
  (r:U.all (fun x=>(land x b3==x)&&(x != 0)&&(x != b3))=true)
  (a2:U.Nodup)
  (e:f8 M_sub K_sub K (B m)=true)
  (hL:a3 M_sub (B m) K_sub) :
  Z b3 (B m) K (B m):=by
 unfold f8 at e;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h9] at e;obtain ⟨⟨⟨n,q⟩,ht1_b⟩,hlen_ge⟩:=e;have a1:f6&&&M_sub≠0:=fun h=>by simp [h] at q
 have z:f6&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:f6&&&b3=f6:=G3.2.2;have j {x:ℕ} (hx:x ∈ B m):x&&&b3=x/\x≠0/\x≠b3:=by
  have hp:=List.all_eq_true.mp r x (L1 U m x hx);simpa [and_eq_true,h9,and_assoc] using hp
 intro zs S hzs_le l y o;rw [ht] at o;have v:S=(B m).toFinset:=by
  ext x
  constructor
  . intro hx
    have hav:=l hx;simp only [k0,Finset.mem_filter,List.mem_toFinset,mem_map] at hav
    rcases hav with ⟨⟨u,hu,rfl⟩,_,_⟩
    rw [(j hu).1];exact List.mem_toFinset.mpr hu
  . intro hx
    have hu:=List.mem_toFinset.mp hx;have hr:=y x hu
    rwa [(j hu).1] at hr
 subst v;have htr:=m9 o;have k:∀ t ∈ (B m).toFinset,j2 M_sub (k0 M_sub (B m)) (t&&&M_sub):=by
  intro t p;have hu:=List.mem_toFinset.mp p
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,aa⟩:=Y2 n a1 z zs 1 (B m).toFinset (k0 M_sub (B m)) htr k;have s:(B m).Nodup:=Q5 U m a2;have i:((B m).toFinset.filter (fun w=>f0 M_sub w=true)) =
   ((B m).filter (fun w=>f0 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>f0 M_sub w=true)).card =
   ((B m).filter (fun w=>f0 M_sub w)).length:=by
  rw [i,List.toFinset_card_of_nodup (s.filter _)]
 have f:mc<=K_sub:=by omega
 exact hL (R6 aa f (le_refl 1))
def D4 (f e K:ℕ) (h:List ℕ) (M:ℕ) :
  List E->List ℕ->ℕ->ℕ->ℕ->List E->List g8
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List g8) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List g8) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec true (p4 f l) (beq len K))
       (beq (b8 false l) f)
       (beq len (K+1))))
    (!acc.isEmpty&&beq cut1 f)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List g8) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List g8)
       (Bool.rec (motive:=fun _=>List g8) []
        (D4 f e K h M ws sufsTl len pz cut1 acc)
        (beq (lor cut1 suf) f))
       []
       (h.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List g8) []
       (J9 (sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List g8) []
         (J9 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List g8) []
           (D4 f e K h M ws sufsTl (succ len) pz' cut1' (w::acc))
           (beq (lor cut1' suf) f))
         (beq (land pz' e) e))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def u6 (j f h K:ℕ) (i:List ℕ) (M:ℕ) (e:List E):List g8:=D4 j f K i M e (E3 true e) 0 h 0 []
lemma Ni (l1 l2:List E):e6 (l1++l2)=e6 l1+e6 l2:=by
 induction l1 with
 | nil=>simp [e6]
 | cons w ws ih=>change w.c+e6 (ws++l2)=(w.c+e6 ws)+e6 l2;omega
lemma Nz {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:d4 M pairs lanes w) (r:ℕ) (hr:pairs.length<=r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,r4,r3];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma P0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List E} (e:∀ w ∈ ws,d4 M pairs lanes w) (r:ℕ) (hr:pairs.length<=r) :
  (b8 d ws).testBit r=false:=by
 rw [l4];simp only [List.any_eq_false];intro w hw;have h1:=Nz (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(e w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma Y3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (f:∀ w ∈ ws,d4 M pairs lanes w) (h:b8 false ws=2^pairs.length - 1) :
  b8 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,l4,List.any_eq_true] at hf;obtain ⟨w,hw,e⟩:=hf;rw [l4,List.any_eq_true];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,Nat.testBit_land,and_eq_true] at e;exact e.2
 . have i:pairs.length<=r:=by omega
   rw [P0 f r i,Nat.testBit_two_pow_sub_one];simp [hr]
lemma X9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List E} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d4 M pairs lanes w) (f:∀ w ∈ ws,d4 M pairs lanes w)
  (e:b8 true (l1++l2)=2^pairs.length - 1) :
  lor (b8 true l1) (b8 true ws)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;change ((b8 true l1)|||(b8 true ws)).testBit r=_;rw [Nat.testBit_lor]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,y5,Nat.testBit_lor,or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [l4,List.any_eq_true] at h2
     obtain ⟨w,hw,l⟩:=h2;have k:(b8 true ws).testBit r=true:=by
      rw [l4,List.any_eq_true];exact ⟨w,i.subset hw,l⟩
     rw [k,Bool.or_true]
 . have j:pairs.length<=r:=by omega
   rw [P0 h r j,P0 f r j,Nat.testBit_two_pow_sub_one];simp [hr]
lemma Kq {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K<=15) (f:∀ p ∈ lanes,1<=p.2/\p.2<=16+K)
  {p q:List E} (h:∀ w ∈ p,d4 M pairs lanes w) (j:∀ w ∈ q,d4 M pairs lanes w)
  (l:(p++q).length<=K+1)
  (hg:(j8 K lanes - e6 (p++q))&&&e5 lanes.length=e5 lanes.length) :
  (j8 K lanes - e6 p)&&&e5 lanes.length=e5 lanes.length:=by
 have hbi:=K6 K lanes (by omega)
  (fun r hr=>⟨(f r hr).1,by have:=(f r hr).2;omega⟩)
 have i:∀ w ∈ p++q,d4 M pairs lanes w:=fun w hw=>by
  rcases mem_append.mp hw with hp | hq
  . exact h w hp
  . exact j w hq
 have hsc_pq:=H5 i (by omega)
 have hsc_p:=H5 h (by simp at l;omega)
 have hsub_pq:=k7 lanes.length (j8 K lanes) (e6 (p++q)) hbi.1 hsc_pq.1 (fun idx e=>by
  have k:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ k
  rw [hbi.2 idx e,(hsc_pq.2 idx e).1];have:=(hsc_pq.2 idx e).2;omega)
 have hsub_p:=k7 lanes.length (j8 K lanes) (e6 p) hbi.1 hsc_p.1 (fun idx e=>by
  have k:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ k
  rw [hbi.2 idx e,(hsc_p.2 idx e).1];have:=(hsc_p.2 idx e).2;simp at l;omega)
 rw [t0 lanes.length _ hsub_pq.1] at hg;rw [t0 lanes.length _ hsub_p.1];intro idx e;have h1:=hg idx e;rw [hsub_pq.2 idx e,(hsc_pq.2 idx e).1] at h1;rw [hsub_p.2 idx e,(hsc_p.2 idx e).1];have hle_sl:g4 p idx<=g4 (p++q) idx:=by
  clear h1 hsub_pq hsub_p hsc_pq hsc_p hbi hg i h j l
  induction p with
  | nil=>simp [g4]
  | cons w ws ih=>simp only [List.cons_append,g4];exact Nat.add_le_add_left ih _
 omega
lemma Y0 {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {ao:List ℕ}
  (aq:K<=15) (ag:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws acc l2:List E),
   l2.Sublist ws ->
   ((acc.reverse++ws).map E.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,d4 M pairs lanes w) ->
   H9 M ao (acc.reverse++l2)=true ->
   v5 (2^pairs.length - 1) (e5 lanes.length) (j8 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,j8 K lanes - e6 (acc.reverse++l2),acc.reverse++l2⟩:g8) ∈
    D4 (2^pairs.length - 1) (e5 lanes.length) K ao M ws (E3 true ws)
     acc.length (j8 K lanes - e6 acc.reverse) (b8 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 e _ n _ z
  cases e
  simp only [List.append_nil] at n z ⊢;unfold v5 at z;simp only [and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,h9] at z;obtain ⟨⟨⟨⟨au,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=z;have v:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at au
   | cons _ _=>rfl
  have an:b8 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Y3 n hnc
  unfold D4;have af:(!acc.isEmpty&&beq (b8 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [v,an]
  have ae:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec true (p4 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
    (beq (b8 false acc.reverse) (2^pairs.length - 1))
    (beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [d7,false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [d7,↓reduceIte]
       have ap:acc.length=K:=Nat.beq_eq.mp h2;simp [ap] at hdj;exact hdj
   . simp only [d7,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [af];change (⟨0,j8 K lanes - e6 acc.reverse,acc.reverse⟩:g8) ∈
   Bool.rec (motive:=fun _=>List g8) [] [⟨0,j8 K lanes - e6 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec true (p4 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
     (beq (b8 false acc.reverse) (2^pairs.length - 1))
     (beq acc.length (K+1)))
  rw [ae];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 e a1 n a2 z;have f:∀ x ∈ acc.reverse,d4 M pairs lanes x:=fun x hx=>n x (List.mem_append_left _ hx);have ai:d4 M pairs lanes w:=n w (List.mem_append_right _ (List.mem_cons_self));have i:∀ x ∈ ws,d4 M pairs lanes x:=fun x hx=>n x (List.mem_append_right _ (List.mem_cons_of_mem _ hx));have aj:∀ x ∈ acc.reverse++l2,d4 M pairs lanes x:=fun x hx=>by
   rcases mem_append.mp hx with ha | hl
   . exact f x ha
   . exact n x (List.mem_append_right _ (e.subset hl))
  have hok_u:=z;unfold v5 at hok_u;simp only [and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,h9] at hok_u;have h:b8 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Y3 aj hnc
  rw [Ng true (w::ws)];unfold D4;simp only [mem_append]
  cases e with
  | cons _ hsub' =>
   left;have q:ao.any (fun r=>beq (land r M) w.tt)=false:=by
    cases hr_any:ao.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso
      obtain ⟨r,ak,al⟩:=List.any_eq_true.mp hr_any;have hreq_all:=List.all_eq_true.mp a2 r ak;rw [List.contains_iff_mem] at hreq_all;have aa:land r M=w.tt:=Nat.beq_eq.mp al;rw [aa] at hreq_all;rw [List.map_append,List.nodup_append] at a1;obtain ⟨hnd1,ah,am⟩:=a1;rw [List.map_cons,List.nodup_cons] at ah;rw [List.map_append,mem_append] at hreq_all
      rcases hreq_all with u | y
      . exact am w.tt u w.tt (List.mem_cons_self) rfl
      . exact ah.1 ((List.Sublist.map E.tt hsub').subset y)
   have j:lor (b8 true acc.reverse) (b8 true ws)=2^pairs.length - 1 :=
    X9 hsub' f i h
   simp only [q,j,Nat.beq_refl,d7,false_eq_true,↓reduceIte];have hnd':((acc.reverse++ws).map E.tt).Nodup:=by
    have o:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact a1.sublist (o.map E.tt)
   have hwf':∀ x ∈ acc.reverse++ws,d4 M pairs lanes x:=fun x hx=>by
    rcases mem_append.mp hx with ha | ar
    . exact f x ha
    . exact i x ar
   exact ih acc l2 hsub' hnd' hwf' a2 z
  | cons_cons _ hsub' =>
   rename_i l2';right;have m:ble (succ acc.length) (K+1)=true:=by
    apply Nat.ble_eq.mpr;have hl:=hok_u.1.1.1.2;simp only [length_append,List.length_reverse,length_cons] at hl;omega
   have l:(w::acc).reverse++l2'=acc.reverse++(w::l2'):=by simp
   have ac:e6 (w::acc).reverse=e6 acc.reverse+w.c:=by
    rw [List.reverse_cons,Ni];change e6 acc.reverse+(w.c+0)=_;omega
   have ad:sub (j8 K lanes - e6 acc.reverse) w.c =
     j8 K lanes - e6 (w::acc).reverse:=by
    rw [ac];exact Nat.sub_sub _ _ _
   have k:∀ x ∈ (w::acc).reverse,d4 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact f x ha
    . exact ai
   have hwf_l2':∀ x ∈ l2',d4 M pairs lanes x:=fun x hx=>i x (hsub'.subset hx);have s:(j8 K lanes - e6 (w::acc).reverse)&&&e5 lanes.length =
     e5 lanes.length:=by
    apply Kq aq ag k hwf_l2'
    . rw [l];exact hok_u.1.1.1.2
    . rw [l];exact hok_u.1.1.2
   have t:lor (b8 true acc.reverse) w.s1=b8 true (w::acc).reverse:=by
    rw [List.reverse_cons,y5];change (b8 true acc.reverse)|||w.s1=(b8 true acc.reverse)|||(w.s1|||0);simp
   have j:lor (b8 true (w::acc).reverse) (b8 true ws)=2^pairs.length - 1:=by
    apply X9 hsub' k i;rw [l];exact h
   simp only [m,d7,↓reduceIte,z6,ad,h9,s,Nat.beq_refl,t,j];have hnd':(((w::acc).reverse++ws).map E.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using a1
   have hwf':∀ x ∈ (w::acc).reverse++ws,d4 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using n
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [l];exact a2) (by rw [l];exact z)
   simpa [l] using hres
theorem Lj {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (t:v9 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,a3 p.1 A (p.2 - 1))
  (ab:(u6 m60 guard binit K req M inpw).all
   (fun s=>!j4 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K req:=by
 have hchk0:=t;unfold v9 at t;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h9,q5,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at t
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ae⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,k⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=t
 have ak:target≠0:=fun he=>by simp [he] at ht0_b
 have aj:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=r7 M target (List.range i2)
 have a2:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R3 M target (List.range i2)
 have i:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j6 (e1 p.1) (f2 p.1) (target&&&p.1) (p.2 - 1) 1 (k0 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨o,ag⟩,htp1⟩,al⟩,_⟩:=k p hp;have j:target&&&p.1=f6&&&p.1:=by
   rw [ae,Nat.and_assoc,Nat.and_comm M p.1,o]
  refine ⟨o,?_,?_,al,?_⟩
  . rw [j];intro he;simp [he] at ag
  . rw [j];intro he;simp [he] at htp1
  . rw [j];exact hL p hp
 have f:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(k p hp).1.2,(k p hp).2⟩;have n:∀ w ∈ inpw,d4 M pairs lanes w:=fun w hw=>L7 (hwf_inpw w hw);apply Al hchk0 hL;intro l hl zs z hpor';obtain ⟨m,v⟩:=List.mem_filter.mp hl;have h:l.Sublist inpw:=List.mem_sublists.mp m;obtain ⟨a1,af⟩:=and_eq_true _ _ ▸ v;have q:(⟨0,binit - e6 l,l⟩:g8) ∈ u6 m60 guard binit K req M inpw:=by
  unfold u6;rw [hm60,hguard,hbinit];have h1:=Y0 hK15 f inpw [] l h
   (by simpa using hnd_inpw) (by simpa using n)
   (by simpa using a1) (by simpa [hm60,hguard,hbinit] using af)
  simpa [e6,b8] using h1
 have x:∀ w ∈ l,d4 M pairs lanes w:=fun w hw=>n w (h.subset hw);have y:(l.map E.tt).Nodup:=hnd_inpw.sublist (h.map E.tt);have htr':=m9 hpor';have hcard_l:l.length<=K+1:=by
  have:=n0 htr'
  rw [List.toFinset_card_of_nodup y,List.length_map] at this;omega
 have hbi:=K6 K lanes (by omega)
  (fun p hp=>⟨(f p hp).1,by have:=(f p hp).2;omega⟩)
 have hsc:=H5 x (by omega)
 have hsub_bi:=k7 lanes.length (j8 K lanes) (e6 l) hbi.1 hsc.1 (fun idx e=>by
  have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ r
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have aa:p3 (fun M'=>k0 M' A) lanes K 1 (binit - e6 l) l:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=i _ r;have hlb:=f _ r;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,k0 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;obtain ⟨u,ac,ad⟩:=mem_map.mp (hsub_inpw w (h.subset hw));have ah:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- ad,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [ah]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,ac,rfl⟩),h0,h1⟩))
 have h1:=Ad (avM_fn:=fun M'=>k0 M' A) ak aj a2 i K true 0
  (binit - e6 l) zs l y x aa hpor' z
 rw [<- hngoal,<- hm60,<- hguard] at h1;have h2:=List.all_eq_true.mp ab ⟨0,binit - e6 l,l⟩ q;change !j4 M target ngoal m60 guard K true 0 (binit - e6 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem c7 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (f:e7 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,a3 p.1 A (p.2 - 1))
  (e:(u6 m60 guard binit K req M (l3 M target lanes A)).all
   (fun s=>!j4 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K req :=
 Lj (Q8 f) hL e
theorem i6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (f:e7 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,a3 p.1 A (p.2 - 1))
  (e:(u6 m60 guard binit K [] M (l3 M target lanes A)).all
   (fun s=>!j4 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a3 M A K :=
 O8 (c7 f hL e)
theorem A6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (f:e7 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,b9 p.1 (p.2 - 1))
  (e:(u6 m60 guard binit K [] M (l3 M target lanes U)).all
   (fun s=>!j4 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  b9 M K :=
 Aa (i6 f (fun p hp=>Kv (hL p hp)) e)
theorem Jr {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {e:List E}
  (hI:e=l3 M target lanes A)
  (h:e7 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,a3 p.1 A (p.2 - 1))
  (f:([⟨0,sub binit (e6 e),e⟩]:List g8).all
   (fun s=>!j4 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K A:=by
 subst hI;exact D0 h hL f
noncomputable abbrev B2 (cell target ngoal m60 guard k:ℕ) (s:g8):Bool:=!j4 cell target ngoal m60 guard k true s.ls s.pz s.ws
noncomputable abbrev Bf (cell target ngoal m60 guard k:ℕ) (q:Bool×g8):Bool:=!j4 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
noncomputable abbrev b6 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool:=(u6 M60 GD BI K req M (l3 M T L A)).all (B2 M T NG M60 GD K)
theorem Ml {K m60 ngoal:ℕ} {n:List ℕ}
  (v:e7 b3 f6 ngoal m60 0 0 K []=true)
  (q:U.all (fun x=>(land x b3==x)&&(x != 0)&&(x != b3))=true)
  (u:(u6 m60 0 0 K [] b3 (l3 b3 f6 [] U)).all
   (fun s=>n.any (fun m=>s.ws.map E.tt==B m))=true)
  (t:∀ m ∈ n,Z b3 (B m) K (B m)) :
  b9 b3 K:=by
 have hchkA:=Q8 (A:=U) v;have hchk0:=hchkA;unfold v9 at hchkA;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h9,q5,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=r7 b3 f6 (List.range i2)
 have j:∀ w ∈ l3 b3 f6 [] U,d4 b3 pairs [] w :=
  fun w hw=>L7 (hwf_inpw w hw)
 apply Aa;apply O8;apply Al hchk0 b5;intro l hl zs hz hp;obtain ⟨f,k⟩:=List.mem_filter.mp hl;have p:l.Sublist (l3 b3 f6 [] U):=List.mem_sublists.mp f;obtain ⟨o,r⟩:=and_eq_true _ _ ▸ k;have i:(⟨0,0 - e6 l,l⟩:g8) ∈
   u6 m60 0 0 K [] b3 (l3 b3 f6 [] U):=by
  unfold u6;have h1:=Y0 (lanes:=[]) hK15 (fun _ h=>by cases h)
   (l3 b3 f6 [] U) [] l p
   (by simpa using hnd_inpw) (by simpa using j)
   (by simpa using o) (by simpa [hm60,e5,j8] using r)
  rw [hm60];simpa [e6,b8,e5,j8] using h1
 have h:=List.all_eq_true.mp u ⟨0,0 - e6 l,l⟩ i;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Kg q (t m hm) zs hz hp
abbrev aF (x:ℕ):=V (X x)
abbrev aN:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev bL:=0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev bR:=67645734912
abbrev dh:=1056964608
abbrev dm:=16515072
abbrev dn:=0xffffffffffffffffffffffffffffffffffff
abbrev dp:=17452565520
abbrev dq:=258048
abbrev dr:=2181570690
abbrev ds:=64356331579
abbrev dt:=34905131040
abbrev du:=46903590955
abbrev dv:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev dw:=8726282760
abbrev dx:=4363141380
abbrev dy:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev dz:=51266718703
abbrev ea:=1073741823
abbrev eb:=63366479611
abbrev ec:=1056698302
abbrev ed:=0xffffffffffffffffffffffffffffffffff
abbrev ee:=0xfffffffffffffff
abbrev ef:=869216307
abbrev eg:=15179385
abbrev eh:=1090785345
abbrev ei:=13045809
abbrev ej:=29451091995
abbrev ek:=732695275
abbrev el:=0x3fffffffffffffffffffffffffffffffffffff
abbrev em:=3468820813
abbrev en:=698616425
abbrev eo:=15032386446
abbrev ep:=1039654781
abbrev er:=46892494891
abbrev es:=65250655922
abbrev et:=698613801
abbrev eu:=60954619954
abbrev ev:=0x7fffffffffffffff
abbrev ew:=596377635
abbrev ex:=0x20820820820820820820
abbrev ey:=3401711625
abbrev ez:=16357786575
abbrev fa:=11995709451
abbrev fb:=0x75270c6c064669e5915454cb52310f0490a128d21f88e
abbrev fc:=954433536
abbrev fd:=715653162
abbrev fe:=630456357
abbrev ff:=13048896
abbrev fg:=52626395136
abbrev fh:=0x7ffffffff
abbrev fj:=0xffffffffffffffffffffffff
abbrev fk:=0x4d205834c6401c67de15d0db09a11c
abbrev fl:=0x7ffffffffffffffffffffff
abbrev fm:=971480640
abbrev fo:=903303221
abbrev fp:=732692523
abbrev fq:=477103872
abbrev fr:=1005563963
abbrev fs:=59993190455
abbrev ft:=46182170667
abbrev fu:=42540466215
abbrev fv:=0x820820820
abbrev fw:=0x20820
abbrev fx:=62292467770
abbrev fy:=47802223266
abbrev fz:=0x20820820820
abbrev fM:=184550091
abbrev fN:=0x7fffffffffffff
abbrev fO:=0x20820820820820
abbrev fP:=10750569
abbrev fQ:=0x7807868c58cb4d565b34f7c30491e11c17c780280888488a
abbrev fR:=60132540082
abbrev fS:=49404185518
abbrev fT:=44023582761
abbrev fU:=0x8d285880c7c088655d5114c558b68f64370908d107408
abbrev fV:=0x75270c6806c665e59150554b4e328f2031e188d80110e
abbrev fW:=0x6c63ca0c884754b31c01a79949d38480150588d5914e3
abbrev fX:=0x3124573d5353394416
abbrev fY:=3464495437
abbrev fZ:=0x20820820
abbrev ga:=6555225
abbrev gb:=826146482
abbrev gc:=528222175
abbrev gf:=425984025
abbrev gg:=247595341
abbrev gh:=170601
abbrev gi:=0x8e18628a28a28a38e38e5965965965965965965965968a28a28a28a28a28a28a28a28a28a28a28a28a28
abbrev gj:=0x820820820820
abbrev gk:=0x40040000000000000040040001000040000000000001041041041041040000040001040000040001000
abbrev gl:=0x40000000000000040000000000000000000000000001041041001040041000041001000001040000000
abbrev gm:=0x1000000000000001041000040001000000000000000041000040041040040040041041000000000040
abbrev gn:=46892318763
abbrev gp:=42530404800
abbrev gq:=37590138915
abbrev gr:=25087968704
abbrev gu:=11995710144
abbrev gv:=3233939529
abbrev gw:=0x1040000000000000000000000000001041041001040001041000000041000040001040041000000
abbrev gx:=0x1000000000040001001040041000000041000001040001040040001000040040001001001000041
abbrev gy:=971477049
abbrev gz:=0x41000000000000000000000000041000041041001040001000001041040000000041040040000
abbrev gA:=0x1000001000000041001040040040000000041001040040001001001040000040041000041001
abbrev gB:=0x7ffffffffffffffffffffffff
abbrev gC:=0x41000000001041041000001000001041040000041001041041041001000001000001041041
abbrev gD:=0x40040000001040000041041041040040000000001000000000000001041041041041041041
abbrev gE:=0x1000000000001041000001000001001040000040001041041041001000000000001041041
abbrev gF:=7633633728
abbrev gG:=59993193920
abbrev gH:=54774411315
abbrev gI:=53700403200
abbrev gJ:=46903593707
abbrev gK:=20406076608
abbrev gL:=20406075411
abbrev gM:=0xffffffff
abbrev gN:=0x40000000000000041041041040000000000000000000000000001041040041041041041
abbrev gO:=809103026
abbrev gP:=749734656
abbrev gQ:=647498112
abbrev gR:=620910912
abbrev gS:=247595276
abbrev gT:=0x1001000000000000000000000000000041000040001040041001041041040000000000
abbrev gU:=0x20820820820820820820820
abbrev gV:=13847808
abbrev gW:=13844532
abbrev gX:=704815146
abbrev gY:=698781737
abbrev gZ:=698616384
abbrev hE:=62174760960
abbrev hH:=46903593664
abbrev hJ:=43506204706
abbrev hQ:=38168309760
abbrev hU:=25087967255
abbrev hV:=0xfffffffffffffffffffff
abbrev hW:=0x69938d19e26121f1e02e32a2081513
abbrev hX:=0x20924924924924924923
abbrev hY:=920350080
abbrev hZ:=3397386249
abbrev ia:=0xfffff
abbrev ib:=49073544045
abbrev ic:=44034162729
abbrev ie:=37590141120
abbrev ig:=14909496
abbrev ii:=14176748352
abbrev ij:=12714057
abbrev ik:=11537196
abbrev il:=0x820820820820820820
abbrev im:=0x51569b38f083209821
abbrev io:=0x1801c12022432842c5
abbrev ip:=0x20820820820820820
abbrev iq:=800852975
abbrev ir:=738380544
abbrev it:=251659215
abbrev iu:=3271557123
abbrev iv:=15711995
abbrev iw:=10750528
abbrev ix:=7341852
abbrev iy:=57996438912
abbrev iz:=49392315310
abbrev iA:=37581109440
abbrev iB:=0x75268c6c070665e51154558b4e308f10906180d887408
abbrev iC:=0x15205810c0c609e4dd59154b5231db28f22170d69f88e
abbrev iD:=852172800
abbrev iE:=374867328
abbrev iH:=357826581
abbrev iI:=0x820820
abbrev iJ:=0x3520584cc6401c67de45715d3d50db39409a41611c
abbrev iK:=0x20924924924924
abbrev iM:=9814671369
abbrev iN:=4980755
abbrev iO:=3388997641
abbrev iP:=50175937454
abbrev iQ:=49085156160
abbrev iR:=44034162688
abbrev iS:=37581107235
abbrev iT:=29451093696
abbrev iU:=28998107163
abbrev iV:=27269529625
abbrev iW:=26850099225
abbrev iX:=15267267470
abbrev iY:=13578291
abbrev iZ:=10905190410
abbrev ja:=0x8e4924924924
abbrev jb:=0x8a38a059759410510271d71a28b28841140e
abbrev jc:=0x8a359728b71d411105
abbrev jd:=0x59741110571d28b8a3
abbrev je:=0x51569b38f08320982151369938d08120781f
abbrev jf:=9175075
abbrev jg:=886259712
abbrev jh:=825613872
abbrev ji:=822947890
abbrev jj:=637689894
abbrev jk:=556534434
abbrev jl:=443023386
abbrev jm:=214040909
abbrev jn:=176160841
abbrev jo:=167772233
abbrev jp:=150995529
abbrev jq:=0x3ffff
abbrev jr:=0x249249629659659659659659659659658a2
abbrev js:=0x228a2
abbrev jt:=0x20820820820820820820820820820820820
abbrev ju:=7633633287
abbrev jv:=0x228a28a49679e79a49e79679a69a28a7
abbrev jw:=0x20820820820820820820820820820820
abbrev jx:=46268417
abbrev jy:=16777858
abbrev jz:=15978300
abbrev jA:=12845105
abbrev jB:=0x85879b7d981a8dd89c3cc2460c0552
abbrev jC:=0x7808c54d565b34f7c31c9061802884
abbrev jD:=0x6400584d234c1c67de7046c3745682
abbrev jE:=0x5522583cc0c06c685e2dd1d921a29c
abbrev jF:=0x14b51538f69b08920382104700610a
abbrev jG:=0xc089c85879b8dd81a7d95522463cc
abbrev jH:=0x239a39a69a69a69a69a69a69a1862
abbrev jI:=0x20820820820820820820820820820
abbrev jJ:=971480697
abbrev jK:=783813550
abbrev jL:=766774080
abbrev jM:=698613760
abbrev jN:=688033833
abbrev jO:=556010016
abbrev jP:=460062747
abbrev jQ:=425985600
abbrev jR:=374865942
abbrev jS:=184550080
abbrev jT:=142606409
abbrev jU:=65447120640
abbrev jV:=51254590447
abbrev jW:=49392126894
abbrev jX:=46892497600
abbrev jY:=45812809728
abbrev jZ:=45108169386
abbrev kc:=45108166698
abbrev kd:=43506207394
abbrev ke:=38177341475
abbrev kf:=38177341440
abbrev kg:=31632656192
abbrev kh:=14176748365
abbrev kk:=12901679746
abbrev kl:=12884902530
abbrev km:=6657625
abbrev kn:=2465328
abbrev ko:=8606711810
abbrev kp:=6543114624
abbrev kq:=3456106829
abbrev kr:=3397386313
abbrev ks:=2147483916
abbrev kt:=183084
abbrev ku:=1039654720
abbrev kv:=0x248a29659659659658a28a2
abbrev kx:=0x238a29659659659658a18a2
abbrev ky:=988520448
abbrev kz:=920346678
abbrev kA:=903306560
abbrev kB:=825077810
abbrev kC:=824545328
abbrev kD:=721599211
abbrev kE:=721423083
abbrev kF:=688036416
abbrev kG:=687868521
abbrev kH:=620908581
abbrev kI:=562298913
abbrev kJ:=554434594
abbrev kK:=460064475
abbrev kL:=425985625
abbrev kM:=357912597
abbrev kN:=323825683
abbrev kO:=318767123
abbrev kP:=187433675
abbrev kQ:=180486153
abbrev kR:=146931721
abbrev kS:=134217801
abbrev kT:=0x820924924924924924923
abbrev kU:=0x820820820820820820820
abbrev kV:=0x7ffffff
abbrev kW:=0x249a39e79e79e29269a4
abbrev kX:=0x1f924924924924924923
abbrev kY:=B 4031
abbrev kZ:=B 2047
abbrev la:=B 4094
abbrev lc:=B 4087
abbrev ld:=B 3967
abbrev lf:=B 4063
abbrev lg:=B 4093
abbrev lh:=B 3583
abbrev li:=B 4079
abbrev lj:=B 4091
abbrev lk:=B 3071
abbrev ll:=B 3959
abbrev lm:=B 3935
abbrev ln:=B 3067
abbrev lp:=B 3839
abbrev lq:=B 4030
abbrev lr:=B 3581
abbrev lu:=B 4023
abbrev lv:=B 4027
abbrev lw:=B 4015
abbrev lx:=B 3999
abbrev ly:=B 4029
abbrev lz:=B 2045
abbrev lA:=B 2031
abbrev lB:=B 2046
abbrev lC:=[63,4032,dq,dm,dh,eh,dr,dx,dw,dp]
abbrev lD:=[63,4032,dq,dm,dh,eh,dr,dw,dp]
abbrev lE:=[63,4032,dm,dh,bR,dr,dx,dw,dt]
abbrev lF:=[63,dq,dm,dh,bR,dr,dw,dp,dt]
abbrev lG:=[63,4032,dq,dm,dh,dr,dx,dp]
abbrev lH:=[63,4032,dq,dm,dh,dr,dw,dp]
abbrev lI:=[63,4032,dq,dm,bR,dr,dp,dt]
abbrev lJ:=[63,4032,dm,bR,dr,dx,dw,dt]
abbrev lK:=[63,dq,dm,dh,bR,dr,dp,dt]
abbrev lL:=[63,4032,dq,dh]
abbrev lM:=[63,4032,dq]
abbrev lN:=[63,4032,dq,dm,dh,dx,dp]
abbrev lO:=[63,4032,dq,dm,dh,dr,dp]
abbrev lP:=[63,4032,dq,dm,bR,dp,dt]
abbrev lQ:=[63,4032,dm,bR,dr,dx,dw]
abbrev lR:=[63,dq,dm,dh,bR]
abbrev lS:=[63,dq,dm,dh,bR,dr,dp]
abbrev lT:=[63,dq,dm,dh]
abbrev lU:=[63,dq,dh,bR]
abbrev lV:=[63,4032,dq,dm,dh,dp]
abbrev lW:=[63,4032,dm,bR,dr,dx]
abbrev lX:=[63,dq,dm,dh,dx,dp]
abbrev lY:=[63,dq,dm,dh,bR,dp]
abbrev lZ:=[63,dq,dm,bR,dp,dt]
abbrev ma:=[63,dq,bR]
abbrev mb:=[63,4032,dq,dm,dh]
abbrev md:=[63,4032,dm,bR,dx]
abbrev me:=[63,4032]
abbrev mf:=[63,dq,dm,dh,dp]
abbrev mg:=[63,dq,dm,bR,dt]
abbrev mh:=[63,4032,dm,bR]
abbrev mi:=[63,dq,dm,bR]
abbrev mj:=[63,dq]
abbrev ml:=[63,bR]
abbrev mm:=[63,4032,bR]
abbrev mo:=[4032,dq,dh]
abbrev mq:=[dr,dw,dt]
abbrev mr:=[dq,dm,bR]
abbrev ms:=[63,dq,dm]
abbrev mt:=[63,dq,dh]
abbrev mu:=[63,dm,bR]
abbrev mv:=[4032,dq]
abbrev mw:=[4032,dh]
abbrev mx:=[4032,bR]
lemma f9:U.all (fun x=>(Nat.land x b3==x)&&(x != 0)&&(x != b3))=true:=by decide +kernel
lemma g3:U.Nodup:=by decide +kernel
abbrev Jh:List (ℕ×ℕ):=[]
abbrev Ji:List (ℕ×ℕ):=[]
abbrev Jj:List (ℕ×ℕ):=[]
abbrev Jk:=[(et,7),(kI,5),(fP,7)]
abbrev Hv:=[(gZ,8)]
abbrev Hw:=[(gZ,8)]
abbrev Hx:=[(fP,7),(et,7),(jM,5)]
abbrev Hy:=[(ew,8),(kc,8),(46903590912,9)]
abbrev Hz:List (ℕ×ℕ):=[]
abbrev Ia:=[(11010090,5),(jf,5),(596377600,5),(jM,5),(fd,7),(et,7)]
abbrev Ib:=[(fd,7),(11534380,5),(ik,7),(gQ,7),(gP,7),(647495718,7)]
abbrev Ic:=[(jM,5),(11534380,5),(ik,7),(fe,7),(664535079,9),(en,9),(664537536,9),(jL,9),(jK,10)]
abbrev Id:List (ℕ×ℕ):=[]
abbrev Ie:List (ℕ×ℕ):=[]
abbrev If:=[(iZ,5),(kp,5),(eo,7)]
abbrev Ig:=[(10737418890,5)]
abbrev Ih:=[(eo,8)]
abbrev Ii:=[(iY,9)]
abbrev Ij:=[(kc,8)]
abbrev Ik:=[(855846963,9)]
abbrev Il:=[(ew,8)]
abbrev Im:=[(323747859,8)]
abbrev In:=[(iN,5),(kO,5)]
abbrev Io:=[(ei,7),(200753,5),(iN,5),(143395,5),(jf,5),(kN,7),(jA,5)]
abbrev Ip:=[(fd,6),(jY,6),(gQ,6),(iZ,5),(6543114246,5),(iX,8),(fS,10),(kp,5)]
abbrev Iq:=[(50478189551,11)]
abbrev Ir:=[(iH,7)]
abbrev Is:=[(11274987,8),(et,7)]
abbrev Bp:List (ℕ×ℕ):=[]
abbrev Bq:List (ℕ×ℕ):=[]
abbrev Br:=[(fM,6),(fd,6),(596379840,6)]
abbrev Bs:=[(gq,6),(ic,6)]
abbrev Bt:=[(fP,6),(fM,6),(fp,8)]
abbrev Bu:List (ℕ×ℕ):=[]
abbrev Bv:=[(fM,7)]
abbrev Bw:=[(kP,8)]
abbrev Bx:=[(fM,6),(fd,6),(et,6),(fP,6)]
abbrev By:=[(iZ,5)]
abbrev Bz:=[(fa,8)]
abbrev Ca:=[(gn,9)]
abbrev Cb:=[(11998593035,9)]
abbrev Cc:=[(ew,8)]
abbrev Cd:=[(ew,8)]
abbrev Ce:=[(et,6),(kf,6),(ft,8),(iu,5),(iM,5)]
abbrev Cf:=[(ga,6)]
abbrev Cg:=[(ek,9),(gu,6),(fP,6),(hH,9),(du,10),(gZ,8)]
abbrev Ch:=[(ek,9),(gu,6),(fP,6),(hH,9),(du,10)]
abbrev Ci:=[(51266718656,11)]
abbrev Cj:=[(fu,10),(du,10)]
abbrev Ck:=[(fS,10),(en,9)]
abbrev Cl:=[(42540468672,10)]
abbrev Cm:=[(iP,11)]
abbrev Cn:=[(du,10)]
abbrev Co:=[(fp,9)]
abbrev Cp:=[(du,10)]
abbrev Cq:List (ℕ×ℕ):=[]
abbrev Cr:=[(fM,6)]
abbrev Cs:=[(eo,6),(gF,6),(ii,6),(ju,6),(gu,6),(fa,6),(fM,6),(it,7),(kh,7),(iX,8)]
abbrev Ct:=[(eo,6),(gF,6),(ii,6),(ju,6),(gu,6),(fa,6),(fM,6),(it,7),(kh,7)]
abbrev Cu:=[(gq,6),(kf,6),(et,6),(fa,6),(jY,6),(fd,6),(ic,6)]
abbrev Cv:=[(ez,9),(hH,9),(du,10),(ek,9),(et,6),(ic,6),(eo,6),(gF,6),(ii,6),(gQ,6),(gu,6),(fa,6),(iQ,9),(fu,9),(kP,8)]
abbrev Cw:=[(ez,9),(hH,9),(du,9),(ek,9),(et,6),(ic,6),(eo,6),(gF,6),(ii,6),(gQ,6),(gu,6),(fa,6),(iQ,9),(fu,9),(it,7)]
abbrev Cx:=[(ff,8)]
abbrev Cy:=[(ei,7)]
abbrev Cz:=[(ei,7),(km,7),(15179328,8),(gh,7)]
abbrev Da:=[(ei,8)]
abbrev Db:=[(ei,7),(jA,5),(ga,7),(gh,6),(fP,6),(km,7),(ff,7)]
abbrev Dc:=[(ei,7),(jA,5),(ga,6),(gh,6),(fP,6),(km,7),(ff,7)]
abbrev Dd:=[(jV,12),(fp,9),(ft,9),(jL,9),(jz,10),(fo,10)]
abbrev De:=[(gf,6),(et,6),(ei,7)]
abbrev Df:=[(ig,6),(ei,6),(fc,6),(gf,6),(jN,6)]
abbrev Dg:=[(fc,6),(ei,6),(ig,6),(jP,9),(gy,10)]
abbrev Dh:=[(fc,6),(ei,6),(ig,6),(jP,9)]
abbrev Di:=[(eg,10)]
abbrev Dj:=[(jJ,11),(jU,11),(64440487740,11),(fo,10),(ib,12),(gc,12)]
abbrev Dk:=[(jp,5)]
abbrev Dl:=[(ft,8),(gn,9),(ej,10),(iS,6),(gL,6),(iu,5),(fg,8),(iR,5),(ke,8),(iU,8),(38168309795,8)]
abbrev Dm:=[(ft,8),(iW,6),(fT,6),(ei,8),(du,10),(kI,5),(iM,5),(jf,5),(iN,5),(200753,5),(29444014107,9),(11811205131,6),(iU,8)]
abbrev Dn:=[(er,11)]
abbrev Do:=[(jQ,8),(gZ,8),(fc,7),(kF,8),(ff,7)]
abbrev Dp:=[(fm,11)]
abbrev Dq:=[(fr,12)]
abbrev Dr:=[(ej,11)]
abbrev Ds:=[(iu,5),(ef,10),(du,10),(gL,6),(iW,6),(iS,6),(iR,5),(ei,7),(iM,5),(jf,5),(ft,8),(fT,6),(200753,5),(iN,5),(jA,5),(fg,7),(iU,8),(gH,10),(er,10),(hE,10),(ej,10)]
abbrev Dt:=[(fa,8),(eo,8),(gF,8)]
abbrev Du:=[(ef,10),(fS,10),(fx,10),(iD,7),(iy,10),(du,10),(gr,10),(er,10),(hU,10),(iz,10),(gp,10)]
abbrev Dv:=[(fx,10),(du,10)]
abbrev Dw:=[(44711448617,9),(63265546298,11)]
abbrev Dx:=[(du,10),(fx,10)]
abbrev Dy:=[(du,10),(ej,10)]
abbrev Dz:=[(iV,9),(45812809770,9)]
abbrev Ea:=[(jP,9)]
abbrev Eb:=[(fx,10)]
abbrev Ec:=[(fp,9)]
abbrev Ed:=[(du,10)]
abbrev Ee:=[(ef,10)]
abbrev Ef:=[(jN,6),(et,6)]
abbrev Eg:=[(du,9),(er,9),(gI,6),(ig,6),(fc,6),(ei,6),(fg,6),(jl,6),(28360310784,6),(20724842496,6),(iW,6),(gf,6),(gX,6),(iS,6),(fT,6),(jN,6),(45801971712,6),(hQ,6),(ej,9),(gL,6),(ky,7),(54774411264,7),(54539264000,7)]
abbrev Eh:=[(32220120990,10),(gr,10),(du,10),(fs,12),(fg,7),(iz,10),(ej,10),(hE,10),(fx,10),(er,10),(iy,10),(gp,10)]
abbrev Ei:=[(kL,9),(kz,10),(fS,10),(iV,9),(40358906176,9)]
abbrev Ej:=[(gY,7),(ga,6),(gV,6),(ff,6),(fq,6),(gf,6),(ir,6),(gR,6),(gP,6),(fe,6),(gh,6),(fP,6),(kA,10),(fm,10)]
abbrev Ek:=[(gY,7),(ga,6),(gV,6),(ff,6),(fq,6),(gf,6),(ir,6),(gR,6),(gP,6),(fe,6),(gh,6),(fP,6),(fm,10)]
abbrev El:=[(gY,7),(ga,6),(gV,6),(ff,6),(fq,6),(gf,6),(ir,6),(gR,6),(gP,6),(fe,6),(gh,6),(fP,6),(jJ,11)]
abbrev Em:=[(gY,7),(ga,6),(gV,6),(ff,6),(fq,6),(gf,6),(ir,6),(gR,6),(gP,6),(fe,6),(gh,6),(fP,6),(fo,10)]
abbrev En:=[(gY,7),(ga,6),(gV,6),(ff,6),(fq,6),(gf,6),(ir,6),(gR,6),(gP,6),(fe,6),(gh,6),(fP,6)]
abbrev Eo:=[(eg,9)]
abbrev Ep:=[(gW,7),(988524218,10)]
abbrev Eq:=[(gX,7),(hY,9)]
abbrev Er:=[(jg,7),(fc,7),(iD,7)]
abbrev Es:=[(iE,7),(ik,7)]
abbrev Et:=[(ix,7)]
abbrev Eu:=[(gV,7)]
abbrev Ev:=[(fe,6),(kH,6),(iH,6),(ei,7)]
abbrev Ew:=[(hY,9),(1022611200,9)]
abbrev Ex:=[(ix,6),(fq,6),(jl,6),(kt,6),(gQ,6),(jj,6),(gX,6),(iD,7)]
abbrev Ey:=[(ix,6),(fq,6),(jl,6),(kt,6),(gQ,6),(jj,6),(gX,6),(fc,7)]
abbrev Ez:=[(ix,6),(fq,6),(jl,6),(kt,6),(gQ,6),(jj,6),(gX,6)]
abbrev Fa:=[(gI,7),(61218459705,9)]
abbrev Fb:=[(gq,7),(ga,7)]
abbrev Fc:=[(fT,7),(gH,9)]
abbrev Fd:=[(ig,7),(gH,9)]
abbrev Fe:=[(gh,7)]
abbrev Ff:=[(gK,7)]
abbrev Fg:=[(54774414528,9),(eg,9)]
abbrev Fh:=[(iA,6),(fT,6),(ff,6),(gh,6),(gK,6),(gL,6),(ga,6),(gI,6),(fx,10)]
abbrev Fi:=[(iA,6),(fT,6),(ff,6),(gh,6),(gK,6),(gL,6),(ga,6),(gI,6),(iv,10)]
abbrev Fj:=[(iA,6),(fT,6),(ff,6),(gh,6),(gK,6),(gL,6),(ga,6),(gI,6)]
abbrev Fk:=[(fm,10),(869219520,10),(kA,10)]
abbrev Fl:=[(eg,10),(fo,10),(ef,10)]
abbrev Fm:=[(jJ,11),(771943342,10)]
abbrev Fn:=[(hY,10),(fm,10)]
abbrev Fo:=[(kL,9),(kz,10)]
abbrev Fp:=[(fr,11)]
abbrev Fq:=[(ef,10)]
abbrev Fr:=[(fm,10)]
abbrev Fs:=[(ef,10)]
abbrev Ft:=[(jz,10)]
abbrev Fu:=[(fp,9)]
abbrev Fv:=[(it,7),(iE,6),(jR,6),(iH,6),(ix,6),(kK,9)]
abbrev Fw:=[(gc,10),(ec,11),(ep,11),(jg,6),(gP,6),(637692288,6),(jj,6),(fe,6),(gR,6),(kH,6),(iE,6),(jR,6),(gV,6),(gW,6),(ik,6),(ga,6),(ek,9),(kt,6),(kD,9)]
abbrev Fx:=[(gu,6),(fM,6),(ii,6),(gF,6),(fa,6),(39728599077,6),(iA,6),(41439879168,6),(fd,6),(ir,6),(kt,6),(gX,6),(eo,6),(ff,6),(23997186048,6),(jR,6),(gK,6),(ix,6),(fq,6),(ga,6),(22554083349,6),(fc,6),(ic,6),(22554084672,6),(gV,6),(ig,6),(fg,6),(gr,9),(hU,9),(fu,9),(ej,9),(er,9),(42530402343,9),(gp,9),(ez,9),(49073544000,9),(kD,9),(jX,9),(kg,9),(kK,9),(iT,9),(iQ,9),(ek,9),(ep,11),(ec,11),(eb,11),(67628691328,11),(jV,12),(33814218719,12),(dz,12),(gG,12),(fs,12),(ds,12),(66537906045,13),(ea,13),(65514495869,11)]
lemma a9:(((((((((((aF 0x5528586cc0c03c625e8dd8d18cb25b84f7d97cd7c781a80e80889c89088a kc ew ll ll)&&(aF 0x1547524532d58d608e68c08d20f1518100c26c02012432c58446da6d919b79c2477ca86085f et fe kZ lc))&&((aF 0x1520d804c08008611e55d4d150550b5a364f68368972138138741f2022a0284 kI iw la kY)&&(aF 0x49431261319501779630e68d20f0918100027412c38c479a81871929b8dd89c8087868878898cb7ca7a08a1 ei fe kY lc)))&&((aF 0x1527582cc5c04468de05565b1cf4c33497e109369920d50138781f11471a28e5824088a0 fP ei kZ kY)&&(lB.all (fun a=>kZ.contains a))))&&((lB.all (fun a=>la.contains a))&&(aF 0x2525583cc6c00c685e0d725d3d15456cb8631d54db34f6430497e121421a20229629c284 gZ ew lz ll)))&&(((((aF 0x6121806d755d3d12450cb8636554db34f1c30497e16531c1694202716284 gZ ew lA ll)&&(aF 0x15275844c2c05c68de0d76dd3d124554b86305565b34f1c34c97e10531c1094202116284 11010090 iw kZ kY))&&((aF 0x2dd14b25b0c949330d19900760179f49430e01a6081827a029c10a jM 11010090 kZ kZ)&&(kZ.all (fun a=>a==dh||lA.contains a))))&&(([63,4032,dh].all (dh::me).contains)&&(kZ.all (fun a=>a==4032||lz.contains a))))&&((me.all (4032::[63]).contains)&&(kZ.all (fun a=>a==63||lB.contains a)))))&&((((([63].all (63::[]).contains)&&(aF 0x75268c6406c671e5114c554b5a359571b80f7c38498a151369938d38180741f08e40812088a 46903590912 en lc kZ))&&((ll.all (fun a=>lc.contains a))&&(aF iB du du (B 2015) ll)))&&((f8 du 10 14 (B 2015))&&(aF 0x7868cb8497c780888a iR iw kY kY)))&&((aF 0x75215844c2c05c68de1572dd6d50db24369309938d20150781f09421a71611c284 11534380 jS kZ kY)&&(aF 0x75245814c5c02c68de6d73dd0d154524b8630d50db0cf69339908d50120781f71441a10e5822888a011611c110 fd ei kZ kY))))&&(((((aF 0x15d14b51538f09b68920382151338d21908768181f01800611c10a ik fd kZ kZ)&&(aF 0x15d51538f09b20968382149330d01918760179f11c fe fd kZ kZ))&&((aF 0x15275844c2c05c68de2d72c505565b34f1c34c97e11d31c1094202116284 jf iw kZ kY)&&(aF 0x5de7528c62d844c1407612d55c98db44f1432df8d37475d944d1415a271670a520694688 596377600 iR kZ kY)))&&((aF im 664535079 fp kZ kZ)&&(aF 0x1802c551569b38f20308982151369938d08120781f202284 jL fp kZ kZ)))&&((aF 0x4d534f65b1c90437e1 664537536 jL kZ kZ)&&(aF jF gQ fd kZ kZ))))&&((((((((aF 0x14b51538f69b08920382151338d69920708181f08800610a gP fd kZ kZ)&&(aF 0x51538f69b209083821 647495718 fd kZ kZ))&&((f8 iq 11 14 lA)&&(lA.all (fun a=>kZ.contains a))))&&((f8 iq 11 14 (B 2039))&&((B 2039).all (fun a=>kZ.contains a))))&&((aF 0x59771d41110528b8a3 gc iq lk kZ)&&(aF 0x68075270c6c665e3844563ca3628018d38472032d5505 ib gc lj lk)))&&(((((f8 ib 11 14 (B 2043))&&((B 2043).all (fun a=>lj.contains a)))&&((f8 iq 11 14 lz)&&(lz.all (fun a=>kZ.contains a))))&&((f8 iq 11 14 lB)&&(aF fk fd et U U)))&&((aF 0x4d21d864c7c034605e2dd2d18c54d535b1cf0436497e17c121a20e80229c290884 ie et U U)&&(aF 0x65e4d27c61d834c0401e14d56497db34f04376374b72270a6a0688 jY ie U U))))&&(((((aF jF gQ fd U U)&&(aF 0x7868cb8497c780888a iM jp kY kY))&&((aF 0x7de4d21c605834c6400db15d11c09a iZ iM ld kY)&&(aF fQ iu jp kY kY)))&&((aF 0x7c01c634c4d205865e80120738d51309969f84385b88489c8c58dd 6543114246 iu ld kY)&&(aF 0x7c004634c4d21d865e80108738d51321969f20268881a84384985b88488a89c8c58cb8dd kp iu ld kY)))&&((aF 0x524d81cc7c064635e09751d21180568b3a37d505b64f3434c91e181309968d38150721f11459a28e882708420 eo ei ld kY)&&(aF 0x8527988cc8007c689e0d781d15108504b1232557db04f2031c92a11d329920d50159f59489a80e88228872011c890 10737418890 iw lf kY))))&&(((((lm.all (fun a=>lf.contains a))&&(aF 0x6d225884c5403c60de6571dd7d14c534b06371529b88f58340912141389958d28110771f11459a28e882708420 iY jW lq lm))&&((aF 0x55850c4c05865de4d70dd09104510b06368f64370966151369938d38140709f59471a20e40228812011088a 855846963 jZ lv ll)&&(aF fk ew ew lu ll)))&&((aF 0x2d27585cc4401468de1572d11d565b4cf3430497e10531cd21420e202296290284 kF ew lr ll)&&(aF 0x71d48c54f4cd50e5915d049e5614df5205e35a228b4805434c15025855c4 jQ kF lr lr)))&&((aF 0x1c064634c4d20587de20168738d51309981f2426c83ce5540da8602436c928470a2c574b 323747859 jQ lw lr)&&(aF 0x18059771d41128510b8a34d565b34f1c30497e159371940d10128789f59471a40e1022888a0284 iN iw kY kY)))))&&((((((((aF 0x61210128740d71359989f6946d5757 kO iN kY kY)&&(aF 0x31831241c4161414597535cd2c78df1435db45574f2c98e139a394 200753 kO kY kY))&&((aF 0x48c4cd50e54f1442ca5d045675c8e2 143395 iN kY kY)&&(aF 0x1442ca4505d675c8e2 jf iN kY kY)))&&((aF 0x6121806d755d3d12450cb86371359940d28110789f59471a40e1022888a0716284 jA jS kY kY)&&(kY.all (fun a=>a==dh||lw.contains a))))&&((lT.all (dh::ms).contains)&&(kY.all (fun a=>a==dm||lu.contains a))))&&(((((ms.all (dm::mj).contains)&&(kY.all (fun a=>a==dq||lv.contains a)))&&((mj.all (dq::[63]).contains)&&(kY.all (fun a=>a==63||lq.contains a))))&&((aF 0x5124d854c5c050659e09705d0d108b12369565b64f0434c97218137d970d10158789f39471a88e10270842071688a fS ef lc kY)&&(aF 0x543521d57d765600e18f79161020380568429b89d84b fS fS ld lc)))&&((aF fV 50478189551 iP lf ld)&&(aF jd iH fe lc lc))))&&(((((aF 0x1542d24537558d78d604e1cc64f7d17d00021801c16037852c461a25885d85c18880b78a8a3 11274987 kM kZ lc)&&(aF 0x3541d20556577d620c08f6918102021801c11836057842d82db8dc24684a85e 596379840 ew ld lc))&&((aF 0x3d225854c0c06c685e4572dd3531d939421a41629c gh et U U)&&(aF 0x48c4cd50e54f5905d1 fP gh U U)))&&((aF 0x601800c0c90db0cf04705904d14b15d15110a11c11008809a08e gq ie U U)&&(aF 0x59771d41110528b8a359371940d10128789f59471a40e1022888a0 gf et U U)))&&((aF 0x1440c08dc85879b89d81a7d95d65522ca2464503cc ic gf U U)&&(aF 0x15205808c0c01060de4dd51154558b5634d565b68f6437090615931d920d70128711f21a20240842011c88a en ft la kY))))&&(((((aF 0x4547522d31558d668c20d08f8106c024184419979c7ca fp en lh la)&&(aF 0x39469221309539781644e74c2cd14f8d01426c024184475a19979c2c87ca8e0 kP kE kY li))&&((U.all (fun a=>a==eh||kY.contains a))&&([eh,dr,dw,dt].all (eh::mq).contains)))&&((U.all (fun a=>a==dw||lh.contains a))&&(mq.all (dw::[dr,dt]).contains)))&&((U.all (fun a=>a==dr||ld.contains a))&&([dr,dt].all (dr::[dt]).contains)))))&&((((((((U.all (fun a=>a==dt||kZ.contains a))&&([dt].all (dt::[]).contains))&&((aF jC gu fM U U)&&(aF jC hH ek U U)))&&((lm.all (fun a=>ld.contains a))&&(aF fk gn gn lx lm)))&&((aF fU 11998593035 gn lq lm)&&(aF 0x75215844c5c02c68de65705d3514c51cb7e36d50db69409a71611c ew ew lw ll)))&&(((((aF 0x7de4d26461d834c0406c974b70a688 kf ie U U)&&([63,dm,dh,bR].all (dh::mu).contains))&&((mu.all (dm::ml).contains)&&(ml.all (63::[bR]).contains)))&&((kY.all (fun a=>a==bR||lx.contains a))&&([bR].all (bR::[]).contains)))&&((aF 0x6de5522468583cc0c065f7637226a0 du du lh kY)&&(aF 0x1442ca48c4cd50e54f5d059175c8e2 ga gh U U))))&&(((((aF 0x1442ca4505d675c8e2 gZ jQ lr lr)&&(lr.all (fun a=>lh.contains a)))&&((lh.all (fun a=>a==4032||lr.contains a))&&([4032].all (4032::[]).contains)))&&((aF 0x65e7526c670c6801e12d528f2038d388d801591505384 51266718656 gJ lg lh)&&(aF 0x9e1520c605810c8218d58097db88f08369f75368770d52350b59122251680a69c8100843a0 fu du la kY)))&&((aF 0xde15210605808c8d58897db80f75370768d58b511210 du du la kY)&&(aF 0x75264c6c068671e4d154550b5a304f0891215136991cd08120729f20e420290 en fp lc kZ))))&&(((((aF 0x2d47528d345515624e6cc84d0d02026808012432c520419a79919c2888878a0 42540468672 fu lp la)&&(aF iB du du li kY))&&((aF 0x3127807864578c58cb35565b4cf7c30491e11c17c739480280841688488a hQ et U U)&&(aF hW gR hQ U U)))&&((aF 0xc600a08810914704b1180dc09a01b05915d14184c79080e88f8cd7d189e8625525565d3 eo gR U U)&&(aF im ju fa U U)))&&((aF io gF ju U U)&&(aF hW ii gu U U)))))=true:=by decide +kernel
lemma a8:(((((((((((aF fW kh it U U)&&([dr].all (dr::[]).contains))&&((aF im fu du U U)&&(aF jd hU fu U U)))&&((aF io gr hU U U)&&(aF 0x3d531235339445641775c8e22ca144 gp gr U U)))&&((aF jb iT hH U U)&&(aF 0x51338d69926119e21f1e02a22e3081 kg iT U U)))&&(((((aF 0x5d61442ca8e245075c iQ kg U U)&&([63,4032,dm,dh,bR,eh,dr,dx,dw,dt].all (eh::lE).contains))&&((U.all (fun a=>a==dh||li.contains a))&&(lE.all (dh::lJ).contains)))&&((lJ.all (dt::lQ).contains)&&(lQ.all (dw::lW).contains)))&&((lW.all (dr::md).contains)&&(U.all (fun a=>a==dx||lp.contains a)))))&&(((((md.all (dx::mh).contains)&&(U.all (fun a=>a==dm||lc.contains a)))&&((mh.all (dm::mm).contains)&&(U.all (fun a=>a==63||la.contains a))))&&((mm.all (63::mx).contains)&&(U.all (fun a=>a==4032||lg.contains a))))&&((mx.all (4032::[bR]).contains)&&(U.all (fun a=>a==bR||lf.contains a)))))&&(((((aF fX jV dz U U)&&(aF 0x4d205864c7c03461de15d1518c58cb4d57db04f1c36493611d97cd7c17c709a08e80280811c11088488a ft fp kZ kZ))&&((aF 0x6d20d884c5403c625e65705d7d14c534b1e371511b88f5834092a159371940d10128789f11459a28e702888420 ff eo ly lm)&&(aF 0x1802c54d565b34f1c30497e1202284 15179328 iY kY kY)))&&((aF fb fc ei li kY)&&(aF 0x25819b1d921a2dd29c3cc19e2611df2202e32a22460c0552 ff fc lg li)))&&((aF 0x4463ca40838934730b7586dc6da8c08448828037c17853903ce5de5625a05214df4a35d2 gh ff lj lg)&&(lv.all (fun a=>kY.contains a)))))&&((((((((lv.all (fun a=>lj.contains a))&&(aF 0x1cc7de6523460584c00530592ce8e075444815a5c228f8a171540911b58315715d11611c fg eo lx lm))&&((aF 0x6826006416c374570421a1981d925b2dd29c8087867c78498cb88a ei fg lq lx)&&(aF 0x1802c52431c1202284 ff ei kY kY)))&&((aF 0x5804c654c5185de4013473cd55339945f7023886ce76088344984f5d575b8e12848ca4505d675c2e28c544b ga ei lc kY)&&(lu.all (fun a=>kY.contains a))))&&((lu.all (fun a=>lc.contains a))&&([63,4032,dq,dm].all (dm::lM).contains)))&&(((((lM.all (63::mv).contains)&&(mv.all (dq::[4032]).contains))&&((kY.all (fun a=>a==4032||ly.contains a))&&(aF 0x1527582cc5c04468de09769d21150538b82311571b28f5834098a109369920d50138781f jz eg kZ kY)))&&((aF 0x1522d874c5c04468de09721d69150538b82311529b70f5834098a159341928d10170789f11471a40e5822888a0 fo eg kZ kY)&&(aF 0x71274c6c068665e59771d59154550b4e311510f08906189388d80741471a58e1025888a0296 ej du (B 3039) ll)))&&((f8 ej 10 14 (B 3039))&&(f8 gc 11 14 (B 3055)))))&&((((((B 3055).all (fun a=>lk.contains a))&&(f8 gc 11 14 (B 3063)))&&(((B 3063).all (fun a=>lk.contains a))&&(aF 0x5c04814c25835445054463073484093ca38b50c5cd48e54f5904d175875975a71b8de8df8e08a1 gW gh U U)))&&((aF 0x5545525533ce3cc3cd6c268060164374570465a6d824824624786085e85f fc gW U U)&&(aF 0x4940021887a030e61a ei gW U U)))&&((aF 0x5540c22488603ce6da5520c024685e3cc6d8 ig gW U U)&&(aF 0x59771d41110528b8a359471a40e1022888a0 jP fp lk kZ))))&&(((((aF fX jN et U U)&&(ln.all (fun a=>lk.contains a)))&&((lk.all (fun a=>a==dq||ln.contains a))&&([dq].all (dq::[]).contains)))&&((aF fb jJ fr lj lk)&&(aF jE eg gy ln ln)))&&((aF fV jU iv ln ln)&&(aF 0x1811c09a0db05915d 64440487740 jU ln ln)))))&&((((((((aF je fo gy ln ln)&&(ln.all (fun a=>lj.contains a)))&&((f8 gc 11 14 (B 3069))&&((B 3069).all (fun a=>lk.contains a))))&&((f8 gc 11 14 (B 3070))&&((B 3070).all (fun a=>lk.contains a))))&&((f8 gc 11 14 lk)&&(aF jc ej du kY kY)))&&(((((aF 0x7c08588928cc8064c455c5d050a0d914d08774f68938b ej ej lf kY)&&(aF 0x580db01909a15d11c34c7de0060c904708814b10a0404d2 iS hQ U U))&&((aF jb gL gq U U)&&(aF fU ke ft lf kY)))&&((aF jc iU ft kY kY)&&(aF 0x3533124573944163d534730644b38840a3c9 38168309795 ke lf lf)))&&((lx.all (fun a=>kY.contains a))&&(lx.all (fun a=>lf.contains a)))))&&(((((aF jG iW gf U U)&&(aF 0x7867c780884988a8cb7927d38148558968d77987d981a85b89c8dd fT gh U U))&&((aF 0x5528583cc6c02460de59789d41170528b1234d57db34f6431c906159411a40e882288720 29444014107 gn lq lm)&&(aF 0x15205808c0c611e45735d3910853cb4234157db80f1038498a139339950d08140759f39a58872071641c88a 11811205131 kG la kY)))&&((lq.all (fun a=>kY.contains a))&&(lq.all (fun a=>la.contains a))))&&((aF iJ er du lv ll)&&(aF 0x5520d83cc6c024685e15d05909a11c fc ei lh kY))))&&(((((lr.all (fun a=>lg.contains a))&&(aF 0x4d205834c1c06467de15d2c54d51db34f6430497e151309938d20168781f09a20211c284 fr ku lw lr))&&((aF 0x4d205834c6401c67de59711d41170528b8a30db59471a40e1022888a011c ej du lu ll)&&(aF 0x7807868c58cb8438497c17c780280888488a fg ei kY kY)))&&((aF fQ gH eg kY kY)&&(aF fX er du kY kY)))&&((aF fQ hE ef kY kY)&&(lR.all (dm::lU).contains)))))&&((((((((lU.all (dh::ma).contains)&&(ma.all (dq::ml).contains))&&((aF 0x8081851238c20669e89c7d908369b51538f2098218dd81a fs ds lp kY)&&(aF 0x5540c22488603ce6da ds fs lh lp)))&&((f8 ds 12 14 (B 3551))&&((B 3551).all (fun a=>lh.contains a))))&&((f8 ds 12 14 (B 3567))&&((B 3567).all (fun a=>lh.contains a))))&&(((((f8 ds 12 14 (B 3575))&&((B 3575).all (fun a=>lh.contains a)))&&((f8 ib 11 14 (B 3579))&&((B 3579).all (fun a=>lj.contains a))))&&((f8 fm 10 14 lr)&&(f8 ds 12 14 (B 3582))))&&(((B 3582).all (fun a=>lh.contains a))&&(f8 ds 12 14 lh))))&&(((((f8 fs 12 14 (B 3807))&&((B 3807).all (fun a=>lp.contains a)))&&((f8 fs 12 14 (B 3823))&&((B 3823).all (fun a=>lp.contains a))))&&((f8 fs 12 14 (B 3831))&&((B 3831).all (fun a=>lp.contains a))))&&((f8 ib 11 14 (B 3835))&&((B 3835).all (fun a=>lj.contains a)))))&&(((((aF 0xde15208605810c8d58097db88f75368770d50b59138a ds ds la kY)&&(aF 0x2841802032c52421c169b82151538f gG ds lg la))&&((f8 gG 12 14 (B 3837))&&((B 3837).all (fun a=>lg.contains a))))&&((f8 fs 12 14 (B 3838))&&((B 3838).all (fun a=>lp.contains a))))&&((f8 fs 12 14 lp)&&(aF 0x1802c551569b38f2030898211c1284 gF fa lm lm)))))=true:=by decide +kernel
lemma b7:(((((((((((f8 ez 10 14 lm)&&(aF 0x75270c6c068665e59154550b4e310f08906188d80728e ds ds li kY))&&((f8 ds 12 14 (B 3951))&&((B 3951).all (fun a=>li.contains a))))&&((f8 du 10 14 ll)&&(aF fX er du (B 3963) ll)))&&((f8 er 10 14 (B 3963))&&(f8 gG 12 14 (B 3965))))&&((((((B 3965).all (fun a=>lg.contains a))&&(f8 ds 12 14 (B 3966)))&&(((B 3966).all (fun a=>la.contains a))&&(aF fk ef ef ld kY)))&&((aF iC ef ef la kY)&&(aF 0x3447c06434c51c23dc85855d25a3224a31a04562d438a fx ef ld la)))&&((aF jD iD ei ld kY)&&(aF 0x7de4d26461d834c04082151568921b38f08374b70a iy hE ld kY))))&&(((((aF fk du du ld kY)&&(aF 0x7148922934155971166ce84c24d4110d06427c01c12432851c481821971d21c8c62c78df8a3 gr fu ld la))&&((aF iJ er du ld kY)&&(aF 0x7148921134155972966ce84c0cd4112506427c01051c481871d21c8c628b8a3 hU fu ld la)))&&((aF 0x544d23531d57d765600e34c18f79161004020380568465829b89d1c684b7de iz fS ld lc)&&(aF 0x3521d84cc6400467de4572dd2c539521b50f6830898210591c109a20241629c284 gp du ld kY)))&&((f8 ds 12 14 lx)&&(f8 fr 11 14 lw))))&&(((((f8 ej 10 14 lu)&&(f8 er 10 14 lv))&&((f8 gG 12 14 ly)&&(ly.all (fun a=>lg.contains a))))&&((f8 ds 12 14 lq)&&(f8 ds 12 14 kY)))&&((aF 0x8147928938557d78d640d41110110571971d28728b8df8a3 32220120990 fS lf lc)&&(aF 0x4944d259730e34c4117827c08018438858c419a1d821925b29d2dc7c88067878498cb88a7a07de gr fu lf la))))&&((((((((aF fU du du lf kY)&&(aF 0x8847c07838c580284189c8587db8dd81a7994d24d51c61c934c34f fx ef lf la))&&((aF 0x71274c6c064669e59771d5915454cb52311510f0490a189369950d0817c781f41471a58e1024085a0296890 iV fp lc kZ)&&(aF 0x14475c8e24563123d541739435340a3063c944b388347450 44711448617 iV lj lc)))&&((aF 0xc005815210c0c609e3c435c4563ca3a28417d98d338d08781f6c381b75538f8496a17458dd8cb523682808 63265546298 fr lj lk)&&(aF jG fx ef la la)))&&((aF 0x64071274c6866de4c45d050a56214d0870df8cf80938b ej ej li kY)&&(aF 0x15205800c0c008611e4dd15154550b5a34d565b04f6436897215937d910d70180789f59411a88e70288842041c88a 45812809770 fp lc kZ)))&&(((((aF fX er du U U)&&(aF 0x4d54d234f34c7db85879981a89c8dd7a17de1c91c6043040 gI fc U U))&&((aF 0x49530f79b8587d981a89c8dd189003 fg fc U U)&&(aF 0x49e01840d59f89328711970152009a5610db4118a359728b71d1055a211c fq eo U U)))&&((aF 0x490c808710a14b0060a10600df12216301e65b65a4d54d434f34e jl fq U U)&&(aF 0x8497c880788a8cb78665a4d404234e 28360310784 fq U U)))&&((aF jD 20724842496 gL U U)&&(aF 0x4573d5353394312416 gX fd U U))))&&(((((aF jB 45801971712 hQ U U)&&(aF 0xc22483ce5546da860 ej hU U U))&&((aF 0x41859b89929a71d11c3cc54f84d24e5910d055e4a155f1a00e302224650950728b08a5805c35c11054d5597 ky gY U U)&&(aF 0x41859b71929a89d11c48f40d18e79101049e56159f2605630e250928750b08a4805c35c15025455444d5597 54774411264 gY U U)))&&((aF 0x7552d28d315445670f28c88d10e65b1d87d905a89c8dd7e125e0e01c9008043 54539264000 ky U U)&&([63,dq,dm,dh,bR,eh,dr,dw,dp,dt].all (eh::lF).contains)))&&((lF.all (dw::lK).contains)&&(lK.all (dt::lS).contains))))&&(((((lS.all (dr::lY).contains)&&(U.all (fun a=>a==dp||lk.contains a)))&&((lY.all (dp::lR).contains)&&(ma.all (63::[dq,bR]).contains)))&&((U.all (fun a=>a==dq||lj.contains a))&&([dq,bR].all (dq::[bR]).contains)))&&((aF im fs ds U U)&&(aF jB fg fc lf li)))))&&((((((((aF 0x7c08d881284c78689e1c42dc21625088a3414593933cd84725f44375b69574f8c92e17450978cb38239a808 iz ef lf kY)&&(aF 0x8d27c685888c80075564970f6832d328d201591505384 hE hE lf kY))&&((aF 0x7c08588d288c8063443dc45638a0d915308775568950b er ej lf kY)&&(aF 0x8847c07838c584280129c1d819b2dd25a21981e7e14d24d54d42061c934c34f34e iy ef lf la)))&&((aF 0x4573d135d40b3053a339584f7db8897838213537cd70760169f81458848241288c71828628059e89689010a gp du lf lh)&&(f8 ds 12 14 li)))&&((aF jd kL en lc lc)&&(aF 0x5125184cc5c058655e69751d65150570b6e33954db34f6434093612135991cd70128741f81439a40e2028882a089641c284 kz eg lc kY)))&&(((((aF 0x4d44d255334e34c3cd1c22002411832c52847da81885979b8dd89c8487c67878098cb88a 40358906176 en lc lc)&&(f8 ib 11 14 lj))&&((f8 gG 12 14 lg)&&(f8 ds 12 14 la)))&&((aF 0x8610a0080c904714b81889c79a85b7d98dd38c512 39728599077 gR U U)&&(aF 0x1d825b19921a2dd29c34c7de0404d2 iA hQ U U)))&&((aF 0x81879b7d985a8dd89c38c38f85e821206209080083512515 41439879168 hQ U U)&&(aF 0x78c0188cd45f5d32c715974180e09a84f0db89011c ir eo U U))))&&(((((aF 0x78c8cd45f5d32c775914180e84f890 kt eo U U)&&(aF 0x45714b39550f69b08920382135304731200641610a 637692288 fd U U))&&((aF 0x4941820087a030e61a2842c52431c1 ff gW U U)&&(aF 0x8097c884788a8cb7867e17e069b65a5154d408304238f34e 23997186048 fq U U)))&&((aF 0x65f69e7236207626e151259708010520628b38c411 jR gq U U)&&(aF jc gK ie U U)))&&((aF 0xdb09a11c01815d059 ix fq U U)&&(aF 0x9f01e1230601620e151359769971d20728b38d411 22554083349 gq U U))))&&(((((aF 0x19e26121f51380769938d0812a359788b71d41110582251620a69c390084 22554084672 ie U U)&&(aF 0x6826006416c3745704 jg gW U U))&&((aF 0x2022842c51802431c1 gV gW U U)&&(aF 0x610a0880c904714b 42530402343 gp U U)))&&((aF 0x3123d5353457416394 jX hH U U)&&(aF hW 49073544000 jX U U)))&&((aF fX kD ek U U)&&(aF 0x4d534f65b06101e0df0a01221631c9 kK iT U U)))))&&((((((((aF 0x2ca8e275c5d6144450 gP fq U U)&&(aF je fe et U U))&&((aF iC eg eg la kY)&&(aF 0x2001c12421832842c56866476c860970a74b38c3ce51255481e860 kA eg lg la)))&&((aF 0x1802411c22032842c52072483cd3ce5535546d96da85f860 fm ef lg la)&&(aF fb fm ef li kY)))&&((aF 0x800c26866476c860970a74b38c3ce5125546d86da81e860 fo eg la la)&&(lL.all (63::mo).contains)))&&(((((mo.all (dq::mw).contains)&&(mw.all (dh::[4032]).contains))&&((aF 0x1541120130550970d674e70c60d64f6916d00c01016d87192c82862872898e089e89f8a1 gW fe la lc)&&(aF jE eg gy lh kY)))&&((aF fb 988524218 iv la lh)&&(aF 0x44634a3084093873cb3d839c45a35b31941d8c07c478288380184584c8108ce7cf78d8915de4e24a05a151f563 gX ff lj lg)))&&((aF 0x39241834c4403463de69771d65170540b6e351559b4cf68338952109311904d70110769f81489a88e58258829c110 hY gy lj kY)&&(aF 0x75270c6806c665e59150554b4e351569b10f08308906151369928d20108709f88e80288488a jg ei li kY))))&&(((((aF 0x65b34f7e11c90434d5 iD fc li li)&&(aF 0x5125184cc5805c655e69751d65170550b6e33954db34f40364936109359904d10170741f81439a40e88288812089641c284 iE ei lc kY))&&((aF 0x5525533cc3cd0c00c121a2581991db2dd29c1c624785e85f ik fe lc lc)&&(aF 0x58071811228c40689e5446dc0d62503ca8625416d90d324d3c785f50569d09721138b823 ix ei lk kY)))&&((aF 0x20008638c51269881e08120738d51369981f2022432842c5 gV ei lp kY)&&(aF 0x610a0880c904714b kH gR U U)))&&((aF 0x8308569b69d82182351551720920b38f391 iH gf U U)&&(aF 0x20028c2d21d825e08120710d1530990df68270e7546e06c388f8d5704456745 hY fo lg kY))))&&(((((aF 0x2d225828c2001de55d5915054e370f68366151369910d08120709f88e802884 1022611200 gy lg kY)&&(aF 0x45739550f69b209083821353312416 jj fd U U))&&(([63,4032,dq,dm,dh,dr,dx,dw,dp].all (dw::lG).contains)&&(lG.all (dr::lN).contains)))&&((lN.all (4032::lX).contains)&&(lX.all (dx::mf).contains)))&&((mf.all (dp::lT).contains)&&(lT.all (dm::mt).contains)))))=true:=by decide +kernel
lemma g7:((((((((mt.all (dh::mj).contains)&&(aF 0x7c078688c8d281885e7c710d1530990df0c284828e2d485a26070f75585b88a45689c8cb8dd gI ei lf kY))&&((aF 0x1801c628c2d225821e24164770d7536d969f6c224810e1540da6e024388f8d585b28470a45689c2c574b8dd eg fo lg kY)&&((aF 0x78688a8088497c78cb79889c81a85b7d98dd 61218459705 eg lf lg)&&(aF 0x5c05064cc55859e2c120720d51325929f4423883da4207433c972114444a2d05d675c1628c5 gq ei lc kY))))&&((aF 0x4403463cc3d239841e2c124d25321929f5c224854e3d43da5a07436cf7218c4710716751757 fT ei lj kY)&&(aF 0x44038634c3524183de2c120720d39329925f5c250859a56074358928f41571b7211445ca2d045615c7628c5 gH fo lj kY)))&&((aF 0x180db05909a15d11c01e0e105f0a01631220060c904708814b10a ig fc la li)&&((aF 0x8610c1520580de08120728d2d321925f0c280888e8d425a86070f75585b88a45689c8cb8dd gH fo la kY)&&(aF 0x4405c62cc1527588de3414c74cd38250850e40358928f11571b8a12845902c55d1 gh ei kZ kY))))&&(((((aF 0x59e89270641828c1005616c93db5df8d37474592cd1418a359740b29d71110570a41c52068839a gK fg lk kY)&&(aF 0x1c965b7808848027c38418c534f4d5 54774414528 eg lg lg))&&(([63,4032,dq,dm,bR,dr,dw,dp,dt].all (dw::lI).contains)&&((lI.all (dr::lP).contains)&&(lP.all (4032::lZ).contains))))&&((lZ.all (dp::mg).contains)&&((mg.all (dt::mi).contains)&&(mi.all (63::mr).contains))))&&((mr.all (dq::[dm,bR]).contains)&&(([dm,bR].all (dm::[bR]).contains)&&(aF fW 67628691328 eb U U)))))&&(((((aF 0x59771d41110528b8a3 33814218719 dz U U)&&(aF io gG fs U U))&&((aF io 869219520 ef lg la)&&((aF 0x5d25185cc5404c659e45739d3c534b4233d509b04912135321929f394720416 771943342 jK lj kZ)&&(aF 0x6806016c264370474520620724838c38d3ce5125135546d869981e81f860 hY eg li la))))&&((aF fW fm fm lh lg)&&(aF 0x51269838c08020681e51369938d08120781f jz eg lp kY)))&&((aF 0x1c97e165b4d504334f iE fq U U)&&((aF 0x49e44d5df8d32c77591415205615a2 ik eo U U)&&([63,4032,dq,dm,dh,eh,dr,dx,dw,dp,dt].all (dt::lC).contains)))))&&(((((lC.all (dx::lD).contains)&&(lD.all (eh::lH).contains))&&((lH.all (dw::lO).contains)&&((lO.all (dr::lV).contains)&&(lV.all (dp::mb).contains))))&&((mb.all (dm::lL).contains)&&((lL.all (dh::lM).contains)&&(lM.all (dq::me).contains))))&&((me.all (63::[4032]).contains)&&((aF fV 66537906045 ea U U)&&(aF 0x1c00584d234c7c665e28429c88a2410d95533cd8476df20309b51538f8096a12c52dd8cb 65514495869 ec U U)))))=true:=by decide +kernel
lemma i9:((((((((e7 ew 41943041 kJ jq 0 0 7 Jh)&&(e7 fe 75497477 554958880 ia 0 0 6 Ji))&&((e7 iw 8388672 2361856 255 0 0 4 Jj)&&(e7 jS 167772224 16777856 511 0 0 4 Hz)))&&((e7 fp 176160777 556531746 fh fv 0x8618e38e3 8 Ia)&&(e7 jK 243269900 540543650 ev fv 0x8a28a2922 9 Ib)))&&((e7 iq 243269965 557583010 gB fO 0x218a28a29249a6 11 Ic)&&(e7 et 142606345 556007456 ia 0 0 5 Id)))&&(((((e7 jp kS 16777728 255 0 0 4 Ie)&&(e7 iX 2382364940 kl fh fw 0x208a2 7 If))&&((e7 eo ks kl ia 32 34 7 Ig)&&(e7 jW ks 47244642978 gM 32 32 8 Ih)))&&((e7 jZ 2155872264 42952297122 kV 32 32 8 Ij)&&(e7 kN 37748737 286076946 kV 2080 2145 6 In)))&&((e7 iP 2390753548 47785183906 fj gj 0x9608a5964924 10 Ip)&&(e7 kM 71303173 286609424 gM 32 32 7 Ir))))&&(((((e7 fM jo jy ia 0 0 5 Bp)&&(e7 ew 41943041 kJ jq 0 0 5 Bq))&&((e7 ft 3229614089 42952556578 fh 2080 2145 7 Bs)&&(e7 fM jo jy ia 0 0 6 Bu)))&&((e7 kE jo 553650850 fh 32 32 7 Bv)&&(e7 fa iO ko jq 32 34 7 By)))&&((e7 gn iO 43503321122 0xfffffffff 32 32 8 Bz)&&(e7 km 4194377 2463248 gM 32 32 6 Cf))))&&(((((e7 gJ kr kd fj fv 0x8a0864921 10 Cg)&&(e7 gJ kr kd fj fZ 0x20864921 10 Ch))&&((e7 fa iO ko jq 0 0 5 Cq)&&(e7 it 234881357 jy gM 32 32 6 Cr)))&&((e7 iY 12713985 864306 gM 32 32 7 Cy)&&(e7 gy kR kC ee fw 0x218a2 8 De)))&&((e7 gy kR kC ee fZ 0x238e38e3 9 Df)&&(e7 fr kQ kB fl fZ 0x20864924 10 Dg))))=true:=by decide +kernel
lemma x5:(((((e7 fr kQ kB fl iI 0x864924 10 Dh)&&(e7 iv ij 2997938 hV 32 32 10 Di))&&((e7 kG kS 553650720 ia 32 32 5 Dk)&&(e7 fm 146931776 824548864 fN fZ 0x238a38a2 10 Do)))&&((e7 ku 214040896 825613824 fl 32 32 11 Dp)&&(e7 gY 142737417 556044320 fh 2080 2080 6 Ef)))&&((e7 iv ij 2997938 hV 32 32 9 Eo)&&((e7 fo 79822853 823480368 ee iI 0x8628a2 8 Ev)&&(e7 gc 239075661 289146514 gB fv 0x8238e38e2 9 Fv))))=true:=by decide +kernel
lemma c5:(((((p9 en jT jO fh)&&((p9 du hZ hJ ev)&&(p9 ef jx ji fN)))&&((p9 dz fY fy dy)&&((p9 ek jn jk ee)&&(p9 ez kq kk ee))))&&((p9 eg ij kn ee)&&((p9 b3 em es aN)&&(p9 ds ey eu dn))))&&((((p9 ep jm jh el)&&(p9 ec gS gO dn))&&(p9 eb gv fR ed))&&(p9 ea gg gb dv)))=true:=by decide +kernel
lemma e2:((((((((((c4 en fw 0x218e1 8 Jk)&&(c4 en 32 32 8 Hv))&&(c4 en 32 32 8 Hw))&&(c4 en fw 0x23861 8 Hx))&&((((c4 du fw 0x218a2 10 Hy)&&(c4 ef 32 32 9 Ii))&&(c4 ef 32 32 9 Ik))&&(c4 ef 32 33 9 Il)))&&((((c4 ef 32 33 9 Im)&&(c4 ef fz 0x248a4924922 9 Io))&&(c4 dz 32 32 11 Iq))&&(c4 ek 2080 2144 8 Is)))&&((((c4 ek fw js 8 Br)&&(c4 ek fw 0x208a2 8 Bt))&&(c4 ek 32 32 8 Bw))&&(c4 ek iI 0x8a28a2 8 Bx)))&&(((((((c4 du 32 32 9 Ca)&&(c4 du 32 32 9 Cb))&&(c4 du 32 33 9 Cc))&&(c4 du 32 33 9 Cd))&&((((c4 du fZ 0x249218e3 9 Ce)&&(c4 dz 32 32 11 Ci))&&(c4 dz 2080 2145 11 Cj))&&(c4 dz 2080 2209 11 Ck)))&&((((c4 dz 32 33 11 Cl)&&(c4 dz 32 32 11 Cm))&&(c4 dz 32 33 11 Cn))&&(c4 dz 32 34 11 Co)))&&((((c4 dz 32 33 11 Cp)&&(c4 ez 0x820820820820820 0x8218628a28a28a2 8 Cs))&&(c4 ez fO 0x218628a28a28a2 8 Ct))&&(c4 du fz 0x228a28a28a2 8 Cu))))&&(((((((c4 dz gU kx 11 Cv)&&(c4 dz gU kv 11 Cw))&&(c4 eg 32 33 9 Cx))&&(c4 eg iI 0x8a18a2 9 Cz))&&((((c4 eg 32 33 9 Da)&&(c4 eg fz 0x228a38e2922 9 Db))&&(c4 eg fz 0x228a38e3922 9 Dc))&&(c4 b3 fv 0x924965962 14 Dd)))&&((((c4 b3 fv 0x8a29238e3 14 Dj)&&(c4 ds ip 0x249249e49e69a28e4 12 Dl))&&(c4 ds ex kW 12 Dm))&&(c4 ds 32 33 12 Dn)))&&((((c4 ds 32 32 12 Dq)&&(c4 ds 32 33 12 Dr))&&(c4 ds jw jv 12 Ds))&&(c4 ez fw js 10 Dt))))&&(((((((c4 b3 ip 0x249249249249e4924 14 Du)&&(c4 ds 2080 2145 11 Dv))&&(c4 ds 2080 2082 11 Dw))&&(c4 ds 2080 2145 11 Dx))&&((((c4 ds 2080 2145 11 Dy)&&(c4 ds 2080 2210 11 Dz))&&(c4 ds 32 34 11 Ea))&&(c4 ds 32 33 11 Eb)))&&((((c4 ds 32 34 11 Ec)&&(c4 ds 32 33 11 Ed))&&(c4 ds 32 33 11 Ee))&&(c4 ds jt jr 11 Eg)))&&((((c4 b3 il 0x9249249249278a4924 14 Eh)&&(c4 b3 fZ 0x25964925 14 Ei))&&(c4 ep kU kT 10 Ej))&&(c4 ep ex hX 10 Ek))))=true:=by decide +kernel
lemma i5:((((((((c4 ep ex kX 10 El)&&(c4 ep ex hX 10 Em))&&((c4 ep il 0x924924924924924923 10 En)&&(c4 ec 2080 2083 10 Ep)))&&((c4 ec 2080 2147 10 Eq)&&(c4 ec fw 0x238e3 10 Er)))&&((c4 ec 2080 2275 10 Es)&&((c4 ec 32 35 10 Et)&&(c4 ec 32 35 10 Eu))))&&(((((c4 ec 2080 2145 10 Ew)&&(c4 ec gj ja 10 Ex))&&((c4 ec gj ja 10 Ey)&&(c4 ec fz 0x24924924924 10 Ez)))&&((c4 eb 2080 2147 10 Fa)&&(c4 eb 2080 2275 10 Fb)))&&((c4 eb 2080 2147 10 Fc)&&((c4 eb 2080 2147 10 Fd)&&(c4 eb 32 35 10 Fe)))))&&(((((c4 eb 32 35 10 Ff)&&(c4 eb 2080 2145 10 Fg))&&((c4 eb fO iK 10 Fh)&&(c4 eb fO iK 10 Fi)))&&((c4 eb gj 0x924924924924 10 Fj)&&(c4 ea fw js 12 Fk)))&&((c4 ea fw js 12 Fl)&&((c4 ea 2080 2209 12 Fm)&&(c4 ea 2080 2210 12 Fn)))))&&(((((c4 ea 2080 2211 12 Fo)&&(c4 ea 32 33 12 Fp))&&((c4 ea 32 34 12 Fq)&&(c4 ea 32 34 12 Fr)))&&((c4 ea 32 34 12 Fs)&&(c4 ea 32 34 12 Ft)))&&((c4 ea 32 35 12 Fu)&&((c4 ea jI jH 12 Fw)&&(c4 b3 bL gi 14 Fx)))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma n9:(((((((b6 ew 41943041 kJ jq 0 0 7 [] Jh ll)&&(b6 fe 75497477 554958880 ia 0 0 6 [] Ji lc))&&(b6 iw 8388672 2361856 255 0 0 4 [] Jj kY))&&(b6 en jT jO fh fw 0x218e1 8 [] Jk lB))&&((((b6 en jT jO fh 32 32 8 [63] Hv lz)&&(b6 en jT jO fh 32 32 8 me Hw lA))&&(b6 en jT jO fh fw 0x23861 8 [63,4032,dh] Hx kZ))&&(b6 du hZ hJ ev fw 0x218a2 10 [] Hy ll)))&&((((b6 jS 167772224 16777856 511 0 0 4 [] Hz kY)&&(b6 fp 176160777 556531746 fh fv 0x8618e38e3 8 [] Ia kZ))&&(b6 jK 243269900 540543650 ev fv 0x8a28a2922 9 [] Ib kZ))&&(b6 et 142606345 556007456 ia 0 0 5 [] Id U)))&&((((b6 jp kS 16777728 255 0 0 4 [] Ie kY)&&(b6 iX 2382364940 kl fh fw 0x208a2 7 [] If ld))&&(b6 eo ks kl ia 32 34 7 [] Ig lm))&&(b6 jW ks 47244642978 gM 32 32 8 [] Ih lm)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o2:(((((((b6 ef jx ji fN 32 32 9 [] Ii lq)&&(b6 jZ 2155872264 42952297122 kV 32 32 8 [] Ij ll))&&(b6 ef jx ji fN 32 32 9 [63] Ik lv))&&(b6 ef jx ji fN 32 33 9 mj Il lu))&&((((b6 ef jx ji fN 32 33 9 ms Im lw)&&(b6 kN 37748737 286076946 kV 2080 2145 6 [] In kY))&&(b6 iP 2390753548 47785183906 fj gj 0x9608a5964924 10 [] Ip ld))&&(b6 dz fY fy dy 32 32 11 [] Iq lf)))&&((((b6 kM 71303173 286609424 gM 32 32 7 [] Ir lc)&&(b6 ek jn jk ee 2080 2144 8 [] Is kZ))&&(b6 fM jo jy ia 0 0 5 [] Bp U))&&(b6 ew 41943041 kJ jq 0 0 5 [] Bq lc)))&&((((b6 ek jn jk ee fw js 8 [dt] Br ld)&&(b6 ft 3229614089 42952556578 fh 2080 2145 7 [] Bs kY))&&(b6 ek jn jk ee fw 0x208a2 8 [dr,dt] Bt lh))&&(b6 fM jo jy ia 0 0 6 [] Bu li)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o3:(((((((b6 kE jo 553650850 fh 32 32 7 [] Bv li)&&(b6 ek jn jk ee 32 32 8 mq Bw kY))&&(b6 ek jn jk ee iI 0x8a28a2 8 [eh,dr,dw,dt] Bx U))&&(b6 fa iO ko jq 32 34 7 [] By lm))&&((((b6 gn iO 43503321122 0xfffffffff 32 32 8 [] Bz lm)&&(b6 du hZ hJ ev 32 32 9 [] Ca lx))&&(b6 du hZ hJ ev 32 32 9 [bR] Cb lq))&&(b6 du hZ hJ ev 32 33 9 ml Cc lu)))&&((((b6 du hZ hJ ev 32 33 9 mu Cd lw)&&(b6 km 4194377 2463248 gM 32 32 6 [] Cf kY))&&(b6 gJ kr kd fj fv 0x8a0864921 10 [] Cg lr))&&(b6 gJ kr kd fj fZ 0x20864921 10 [4032] Ch lh)))&&((((b6 dz fY fy dy 32 32 11 [bR] Ci lg)&&(b6 dz fY fy dy 2080 2145 11 mx Cj la))&&(b6 dz fY fy dy 2080 2209 11 mm Ck lc))&&(b6 dz fY fy dy 32 33 11 mh Cl lp)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o4:(((((((b6 dz fY fy dy 32 32 11 md Cm ld)&&(b6 dz fY fy dy 32 33 11 lW Cn lh))&&(b6 dz fY fy dy 32 34 11 lQ Co kZ))&&(b6 dz fY fy dy 32 33 11 lJ Cp li))&&((((b6 fa iO ko jq 0 0 5 [] Cq U)&&(b6 it 234881357 jy gM 32 32 6 [] Cr U))&&(b6 ez kq kk ee 0x820820820820820 0x8218628a28a28a2 8 [] Cs ld))&&(b6 ez kq kk ee fO 0x218628a28a28a2 8 [dr] Ct U)))&&((((b6 du hZ hJ ev fz 0x228a28a28a2 8 [] Cu U)&&(b6 dz fY fy dy gU kx 11 lE Cv kY))&&(b6 eg ij kn ee 32 33 9 [] Cx ly))&&(b6 iY 12713985 864306 gM 32 32 7 [] Cy kY)))&&((((b6 eg ij kn ee iI 0x8a18a2 9 [4032] Cz lv)&&(b6 eg ij kn ee 32 33 9 mv Da lq))&&(b6 eg ij kn ee fz 0x228a38e2922 9 lM Db lu))&&(b6 eg ij kn ee fz 0x228a38e3922 9 [63,4032,dq,dm] Dc kY)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o5:(((((((b6 gy kR kC ee fw 0x218a2 8 [] De kY)&&(b6 fr kQ kB fl fZ 0x20864924 10 [] Dg ln))&&(b6 fr kQ kB fl iI 0x864924 10 [dq] Dh lk))&&(b6 iv ij 2997938 hV 32 32 10 [] Di ln))&&((((b6 kG kS 553650720 ia 32 32 5 [] Dk kY)&&(b6 ds ey eu dn ip 0x249249e49e69a28e4 12 [] Dl lx))&&(b6 ds ey eu dn ex kW 12 [bR] Dm lq))&&(b6 ds ey eu dn 32 33 12 ml Dn lv)))&&((((b6 ku 214040896 825613824 fl 32 32 11 [] Dp lr)&&(b6 ds ey eu dn 32 32 12 ma Dq lw))&&(b6 ds ey eu dn 32 33 12 lU Dr lu))&&(b6 ez kq kk ee fw js 10 [] Dt lm)))&&((((b6 ds ey eu dn 2080 2145 11 [] Dv lf)&&(b6 ds ey eu dn 2080 2082 11 [bR] Dw lj))&&(b6 ds ey eu dn 2080 2145 11 [dq,bR] Dx la))&&(b6 ds ey eu dn 2080 2145 11 ma Dy li)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o6:(((((((b6 ds ey eu dn 2080 2210 11 lU Dz lc)&&(b6 ds ey eu dn 32 34 11 lR Ea lk))&&(b6 ds ey eu dn 32 33 11 lY Eb ld))&&(b6 ds ey eu dn 32 34 11 lS Ec kZ))&&((((b6 ds ey eu dn 32 33 11 lK Ed lh)&&(b6 ds ey eu dn 32 33 11 lF Ee kY))&&(b6 gY 142737417 556044320 fh 2080 2080 6 [] Ef U))&&(b6 ep jm jh el kU kT 10 [] Ej lg)))&&((((b6 ep jm jh el ex hX 10 [4032] Ek li)&&(b6 ep jm jh el ex kX 10 mw El lj))&&(b6 ep jm jh el ex hX 10 mo Em la))&&(b6 ep jm jh el il 0x924924924924924923 10 lL En U)))&&((((b6 iv ij 2997938 hV 32 32 9 [] Eo lh)&&(b6 ec gS gO dn 2080 2083 10 [] Ep la))&&(b6 ec gS gO dn 2080 2147 10 [63] Eq lj))&&(b6 ec gS gO dn fw 0x238e3 10 mj Er li)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o7:(((((((b6 ec gS gO dn 2080 2275 10 mt Es lc)&&(b6 ec gS gO dn 32 35 10 lT Et lk))&&(b6 ec gS gO dn 32 35 10 mf Eu lp))&&(b6 fo 79822853 823480368 ee iI 0x8628a2 8 [] Ev kY))&&((((b6 ec gS gO dn 2080 2145 10 lX Ew lg)&&(b6 ec gS gO dn gj ja 10 lN Ex ld))&&(b6 ec gS gO dn gj ja 10 lG Ey lh))&&(b6 ec gS gO dn fz 0x24924924924 10 [63,4032,dq,dm,dh,dr,dx,dw,dp] Ez U)))&&((((b6 eb gv fR ed 2080 2147 10 [] Fa lf)&&(b6 eb gv fR ed 2080 2275 10 [bR] Fb lc))&&(b6 eb gv fR ed 2080 2147 10 [dm,bR] Fc lj))&&(b6 eb gv fR ed 2080 2147 10 mr Fd la)))&&((((b6 eb gv fR ed 32 35 10 mi Fe kZ)&&(b6 eb gv fR ed 32 35 10 mg Ff lk))&&(b6 eb gv fR ed 2080 2145 10 lZ Fg lg))&&(b6 eb gv fR ed fO iK 10 lP Fh ld)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q7:(((((b6 eb gv fR ed fO iK 10 lI Fi lh)&&((b6 eb gv fR ed gj 0x924924924924 10 [63,4032,dq,dm,bR,dr,dw,dp,dt] Fj U)&&(b6 ea gg gb dv fw js 12 [] Fk lg)))&&((((b6 ea gg gb dv fw js 12 [4032] Fl la)&&(b6 ea gg gb dv 2080 2209 12 me Fm lj))&&(b6 ea gg gb dv 2080 2210 12 lM Fn li))&&(b6 ea gg gb dv 2080 2211 12 lL Fo lc)))&&((b6 ea gg gb dv 32 33 12 mb Fp lk)&&((b6 ea gg gb dv 32 34 12 lV Fq ld)&&(b6 ea gg gb dv 32 34 12 lO Fr lh))))&&((((b6 ea gg gb dv 32 34 12 lH Fs kY)&&(b6 ea gg gb dv 32 34 12 lD Ft lp))&&(b6 ea gg gb dv 32 35 12 lC Fu kZ))&&(b6 gc 239075661 289146514 gB fv 0x8238e38e2 9 [] Fv U)))=true:=by decide +kernel
lemma s0:a3 ew ll 7:=i6 (O (J (J i9))) b5 (J (J n9))
abbrev mO:=J (J a9)
lemma s1:a3 kc ll 7:=Y (O (J mO)) s0
lemma h7:a3 fe lc 6:=i6 (N (J (J i9))) b5 (I (J n9))
lemma O7:a3 et kZ 6:=Y (N (J mO)) h7
lemma F9:a3 iw kY 4:=i6 (O (I (J i9))) b5 (G (J n9))
lemma Jl:a3 kI la 4:=Y (O (I mO)) F9
lemma k6:a3 ei kY 6:=Y (N (I mO)) h7
lemma Jm:a3 fP kZ 6:=Y (O (G mO)) k6
lemma fK:Z en lB 8 []:=c7 (c6 (O (J c5)) (J (J (J e2)))) (F (e3 (N (G mO)) O7) (F (e3 (O (H mO)) Jl) (F (e3 (N (G mO)) Jm) b5))) (H (J n9))
lemma fL:a3 gZ lz 7:=Y (N (H mO)) s0
lemma dO:Z en lz 8 [63]:=c7 (c6 (O (J c5)) (I (J (J e2)))) (F fL b5) (J (I n9))
abbrev mY:=I (J a9)
lemma dP:a3 gZ lA 7:=Y (O (J mY)) s0
lemma dQ:Z en lA 8 me:=c7 (c6 (O (J c5)) (G (J (J e2)))) (F dP b5) (I (I n9))
lemma It:a3 11010090 kZ 4:=Y (N (J mY)) F9
lemma X1:a3 jM kZ 4:=Y (O (I mY)) It
lemma dR:Z en kZ 8 [63,4032,dh]:=c7 (c6 (O (J c5)) (H (J (J e2)))) (F Jm (F O7 (F X1 b5))) (G (I n9))
lemma dS:Z en kZ 8 me:=d6 dh (N (I mY)) dQ (d5 (O (G mY)) dR)
lemma dT:Z en kZ 8 [63]:=d6 4032 (N (G mY)) dO (d5 (O (H mY)) dS)
abbrev mP:=G (J a9)
lemma dU:Z en kZ 8 []:=d6 63 (N (H mY)) fK (d5 (O (J mP)) dT)
lemma Iu:a3 en kZ 8:=q0 dU
lemma dV:a3 46903590912 lc 8:=Y (N (J mP)) Iu
abbrev mI:=N (J c5)
lemma F7:a3 du ll 10:=i6 (c6 (O mI) (J (I (J e2)))) (F s0 (F s1 (F (e3 (O (I mP)) dV) b5))) (H (I n9))
lemma dW:a3 du (B 2015) 10:=Y (N (I mP)) F7
lemma dX:Z b3 (B 2015) 14 (B 2015):=g2 f9 g3 (O (G mP)) dW
lemma X2:a3 iR kY 4:=Y (N (G mP)) F9
lemma Iv:a3 jS kY 4:=i6 (N (I (J i9))) b5 (J (G n9))
lemma Iw:a3 11534380 kZ 4:=Y (O (H mP)) Iv
lemma C7:a3 fd kZ 6:=Y (N (H mP)) k6
abbrev mZ:=H (J a9)
lemma Ix:a3 ik kZ 6:=Y (O (J mZ)) C7
lemma dY:a3 fe kZ 6:=Y (N (J mZ)) C7
lemma dZ:a3 jf kZ 4:=Y (O (I mZ)) F9
lemma eA:a3 596377600 kZ 4:=Y (N (I mZ)) X2
lemma v2:a3 fp kZ 8:=i6 (O (G (J i9))) (F It (F dZ (F eA (F X1 (F C7 (F O7 b5)))))) (I (G n9))
lemma eB:a3 664535079 kZ 8:=Y (O (G mZ)) v2
lemma X3:a3 jL kZ 8:=Y (N (G mZ)) v2
lemma eC:a3 664537536 kZ 8:=Y (O (H mZ)) X3
lemma eD:a3 gQ kZ 6:=Y (N (H mZ)) C7
abbrev nd:=J (I a9)
lemma eE:a3 gP kZ 6:=Y (O (J nd)) C7
lemma eF:a3 647495718 kZ 6:=Y (N (J nd)) C7
lemma Iy:a3 jK kZ 9:=i6 (N (G (J i9))) (F C7 (F Iw (F Ix (F eD (F eE (F eF b5)))))) (G (G n9))
set_option maxHeartbeats 0 in
lemma dM:b6 iq 243269965 557583010 gB fO 0x218a28a29249a6 11 [] Ic kZ=true:=by decide +kernel
lemma J4:a3 iq kZ 11:=i6 (O (H (J i9))) (F X1 (F Iw (F Ix (F dY (F eB (F Iu (F eC (F X3 (F Iy b5))))))))) dM
lemma eG:Z b3 lA 14 lA:=g2 f9 g3 (O (I nd)) (e3 (N (I nd)) J4)
lemma eH:Z b3 (B 2039) 14 (B 2039):=g2 f9 g3 (O (G nd)) (e3 (N (G nd)) J4)
lemma C8:a3 gc lk 11:=Y (O (H nd)) J4
lemma J5:a3 ib lj 11:=Y (N (H nd)) C8
abbrev nf:=I (I a9)
lemma eI:Z b3 (B 2043) 14 (B 2043):=g2 f9 g3 (O (J nf)) (e3 (N (J nf)) J5)
lemma eJ:Z b3 lz 14 lz:=g2 f9 g3 (O (I nf)) (e3 (N (I nf)) J4)
lemma eK:Z b3 lB 14 lB:=g2 f9 g3 (O (G nf)) (e3 (N (G mO)) J4)
lemma q8:b9 et 5:=A6 (N (H (J i9))) b5 (H (G n9))
lemma x6:b9 fd 5:=c9 (Y (N (G nf)) (a7 q8))
lemma J6:b9 ie 5:=c9 (Y (O (H nf)) (a7 q8))
lemma Iz:b9 jY 5:=c9 (Y (N (H nf)) (a7 J6))
abbrev ng:=G (I a9)
lemma F8:b9 gQ 5:=c9 (Y (O (J ng)) (a7 x6))
lemma X4:a3 jp kY 4:=i6 (O (J (I i9))) b5 (J (H n9))
lemma O4:a3 iM kY 4:=Y (N (J ng)) X4
lemma X5:a3 iZ ld 4:=Y (O (I ng)) O4
lemma J7:a3 iu kY 4:=Y (N (I ng)) X4
lemma eL:a3 6543114246 ld 4:=Y (O (G ng)) J7
lemma Ja:a3 kp ld 4:=Y (N (G ng)) J7
lemma eM:a3 eo ld 6:=Y (O (H ng)) k6
lemma Jb:a3 iX ld 7:=i6 (N (J (I i9))) (F X5 (F Ja (F eM b5))) (I (H n9))
lemma eN:a3 10737418890 lf 4:=Y (N (H ng)) F9
abbrev nh:=H (I a9)
lemma O5:a3 eo lm 7:=i6 (O (I (I i9))) (F (e3 (O (J nh)) eN) b5) (G (H n9))
lemma eO:a3 jW lm 8:=i6 (N (I (I i9))) (F O5 b5) (H (H n9))
lemma eP:a3 iY lq 8:=Y (N (J nh)) eO
lemma eQ:Z ef lq 9 []:=c7 (c6 (N mI) (I (I (J e2)))) (F eP b5) (J (J o2))
lemma eR:a3 jZ ll 8:=i6 (O (G (I i9))) (F s1 b5) (I (J o2))
lemma eS:a3 855846963 lv 8:=Y (O (I nh)) eR
lemma eT:Z ef lv 9 [63]:=c7 (c6 (N mI) (G (I (J e2)))) (F eS b5) (G (J o2))
lemma Jc:a3 ew lu 7:=Y (N (I nh)) s0
lemma eU:Z ef lu 9 mj:=c7 (c6 (N mI) (H (I (J e2)))) (F Jc b5) (H (J o2))
lemma Jd:a3 kF lr 7:=Y (O (G nh)) s0
lemma X6:a3 jQ lr 7:=Y (N (G nh)) Jd
lemma eV:a3 323747859 lw 7:=Y (O (H nh)) X6
lemma eW:Z ef lw 9 ms:=c7 (c6 (N mI) (J (G (J e2)))) (F eV b5) (J (I o2))
lemma C9:a3 iN kY 4:=Y (N (H nh)) F9
abbrev mH:=J (G a9)
lemma Je:a3 kO kY 4:=Y (O (J mH)) C9
lemma X7:a3 200753 kY 4:=Y (N (J mH)) Je
lemma eX:a3 143395 kY 4:=Y (O (I mH)) C9
lemma X8:a3 jf kY 4:=Y (N (I mH)) C9
lemma eY:a3 kN kY 6:=i6 (N (G (I i9))) (F C9 (F Je b5)) (I (I o2))
lemma O6:a3 jA kY 4:=Y (O (G mH)) Iv
lemma dN:b6 ef jx ji fN fz 0x248a4924922 9 lT Io kY=true:=by decide +kernel
lemma eZ:Z ef kY 9 lT:=c7 (c6 (N mI) (I (G (J e2)))) (F k6 (F X7 (F C9 (F eX (F X8 (F eY (F O6 b5))))))) dN
lemma fA:Z ef kY 9 ms:=d6 dh (N (G mH)) eW (d5 (O (H mH)) eZ)
abbrev mD:=I (G a9)
lemma fB:Z ef kY 9 mj:=d6 dm (N (H mH)) eU (d5 (O (J mD)) fA)
lemma fC:Z ef kY 9 [63]:=d6 dq (N (J mD)) eT (d5 (O (I mD)) fB)
lemma fD:Z ef kY 9 []:=d6 63 (N (I mD)) eQ (d5 (O (J mP)) fC)
lemma x7:a3 ef kY 9:=q0 fD
lemma J8:a3 fS lc 9:=Y (O (G mD)) x7
lemma Jf:a3 fS ld 9:=Y (N (G mD)) J8
lemma Jg:a3 iP ld 10:=i6 (O (H (I i9))) (F (a5 3967 x6) (F (a5 3967 Iz) (F (a5 3967 F8) (F X5 (F eL (F Jb (F Jf (F Ja b5)))))))) (G (I o2))
lemma fE:a3 50478189551 lf 10:=Y (O (H mD)) Jg
abbrev mM:=O (I c5)
lemma fF:Z dz lf 11 []:=c7 (c6 mM (G (G (J e2)))) (F fE b5) (H (I o2))
lemma fG:a3 iH lc 6:=Y (N (H mD)) h7
lemma fH:a3 kM lc 7:=i6 (N (H (I i9))) (F fG b5) (J (G o2))
abbrev ni:=G (G a9)
lemma fI:a3 11274987 kZ 7:=Y (O (J ni)) fH
abbrev nj:=N (I c5)
lemma fJ:Z ek kZ 8 []:=c7 (c6 (O nj) (H (G (J e2)))) (F fI (F O7 b5)) (I (G o2))
lemma z8:b9 fM 5:=A6 (O (J (G i9))) b5 (G (G o2))
lemma Rp:a3 ew lc 5:=i6 (N (J (G i9))) b5 (H (G o2))
lemma Rq:a3 596379840 ld 5:=Y (N (J ni)) Rp
lemma Rr:Z ek ld 8 [dt]:=c7 (c6 (O nj) (J (H (J e2)))) (F (a5 3967 z8) (F (a5 3967 x6) (F Rq b5))) (J (H o2))
lemma q6:b9 gh 5:=c9 (Y (O (I ni)) (a7 q8))
lemma u8:b9 fP 5:=c9 (Y (N (I ni)) (a7 q6))
lemma I1:b9 gq 5:=c9 (Y (O (G ni)) (a7 J6))
lemma u9:b9 gf 5:=c9 (Y (N (G ni)) (a7 q8))
lemma I2:b9 ic 5:=c9 (Y (O (H ni)) (a7 u9))
lemma B6:a3 ft kY 7:=i6 (O (I (G i9))) (F (a5 4031 I1) (F (a5 4031 I2) b5)) (I (H o2))
lemma Rs:a3 en la 7:=Y (N (H ni)) B6
abbrev mA:=H (G a9)
lemma Rt:a3 fp lh 7:=Y (O (J mA)) Rs
lemma Ru:Z ek lh 8 [dr,dt]:=c7 (c6 (O nj) (I (H (J e2)))) (F (a5 3583 u8) (F (a5 3583 z8) (F Rt b5))) (G (H o2))
lemma Rv:a3 fM li 6:=i6 (N (I (G i9))) b5 (H (H o2))
lemma Rw:a3 kE li 7:=i6 (O (G (G i9))) (F Rv b5) (J (J o3))
lemma Fy:a3 kP kY 7:=Y (N (J mA)) Rw
lemma Rx:Z ek kY 8 mq:=c7 (c6 (O nj) (G (H (J e2)))) (F Fy b5) (I (J o3))
lemma Ry:Z ek U 8 [eh,dr,dw,dt]:=c7 (c6 (O nj) (H (H (J e2)))) (F (a7 z8) (F (a7 x6) (F (a7 q8) (F (a7 u8) b5)))) (G (J o3))
lemma Rz:Z ek U 8 mq:=d6 eh (O (I mA)) Rx (d5 (N (I mA)) Ry)
abbrev nN:=O (G mA)
lemma Sa:Z ek U 8 [dr,dt]:=d6 dw nN Ru (d5 (N (G mA)) Rz)
abbrev nM:=O (H mA)
lemma Sb:Z ek U 8 [dt]:=d6 dr nM Rr (d5 (N (H mA)) Sa)
abbrev mJ:=J (H a9)
abbrev nP:=O (J mJ)
lemma Sc:Z ek U 8 []:=d6 dt nP fJ (d5 (N (J mJ)) Sb)
lemma z9:b9 ek 8:=c9 (q0 Sc)
lemma A0:b9 gu 5:=c9 (Y (O (I mJ)) (a7 z8))
lemma E8:b9 hH 8:=c9 (Y (N (I mJ)) (a7 z9))
lemma U1:a3 fa lm 7:=i6 (N (G (G i9))) (F (e3 (O (G mJ)) X5) b5) (H (J o3))
lemma U2:a3 gn lm 8:=i6 (O (H (G i9))) (F U1 b5) (J (I o3))
lemma Fz:a3 gn lx 8:=Y (N (G mJ)) U2
lemma Sd:Z du lx 9 []:=c7 (c6 (O mI) (J (J (I e2)))) (F Fz b5) (I (I o3))
lemma Se:a3 11998593035 lq 8:=Y (O (H mJ)) U2
lemma Sf:Z du lq 9 [bR]:=c7 (c6 (O mI) (I (J (I e2)))) (F Se b5) (G (I o3))
lemma Sg:Z du lu 9 ml:=c7 (c6 (O mI) (G (J (I e2)))) (F Jc b5) (H (I o3))
lemma Sh:a3 ew lw 7:=Y (N (H mJ)) s0
lemma Si:Z du lw 9 mu:=c7 (c6 (O mI) (H (J (I e2)))) (F Sh b5) (J (G o3))
abbrev mE:=I (H a9)
lemma Ga:b9 kf 5:=c9 (Y (O (J mE)) (a7 J6))
set_option maxHeartbeats 0 in
lemma Qx:b6 du hZ hJ ev fZ 0x249218e3 9 [63,dm,dh,bR] Ce kY=true:=by decide +kernel
lemma Sj:Z du kY 9 [63,dm,dh,bR]:=c7 (c6 (O mI) (J (I (I e2)))) (F (a5 4031 q8) (F (a5 4031 Ga) (F B6 (F J7 (F O4 b5))))) Qx
lemma Sk:Z du kY 9 mu:=d6 dh (N (G mH)) Si (d5 (N (J mE)) Sj)
lemma Sl:Z du kY 9 ml:=d6 dm (N (H mH)) Sg (d5 (O (I mE)) Sk)
lemma Sm:Z du kY 9 [bR]:=d6 63 (N (I mD)) Sf (d5 (N (I mE)) Sl)
abbrev nQ:=N (G mE)
lemma Sn:Z du kY 9 []:=d6 bR (O (G mE)) Sd (d5 nQ Sm)
lemma r8:a3 du kY 9:=q0 Sn
lemma I3:a3 du lh 9:=Y (O (H mE)) r8
lemma t9:b9 ga 5:=c9 (Y (N (H mE)) (a7 q6))
lemma U3:a3 km kY 6:=i6 (N (H (G i9))) (F (a5 4031 t9) b5) (I (G o3))
abbrev mK:=G (H a9)
lemma Gb:a3 gZ lr 7:=Y (O (J mK)) X6
lemma So:Z gJ lr 10 []:=c7 (O (J (H i9))) (F (a5 3581 z9) (F (a5 3581 A0) (F (a5 3581 u8) (F (a5 3581 E8) (F (e3 (N (J mK)) I3) (F Gb b5)))))) (G (G o3))
lemma Sp:Z gJ lh 10 [4032]:=c7 (N (J (H i9))) (F (a5 3583 z9) (F (a5 3583 A0) (F (a5 3583 u8) (F (a5 3583 E8) (F I3 b5))))) (H (G o3))
lemma Sq:Z gJ lh 10 []:=d6 4032 (O (I mK)) So (d5 (N (I mK)) Sp)
lemma Sr:a3 gJ lh 10:=q0 Sq
lemma Ss:a3 51266718656 lg 10:=Y (O (G mK)) Sr
lemma Su:Z dz lg 11 [bR]:=c7 (c6 mM (I (I (I e2)))) (F Ss b5) (J (H o3))
lemma I4:a3 fu la 9:=Y (N (G mK)) r8
lemma Gc:a3 du la 9:=Y (O (H mK)) r8
lemma Sv:Z dz la 11 mx:=c7 (c6 mM (G (I (I e2)))) (F I4 (F Gc b5)) (I (H o3))
lemma U4:a3 en lc 8:=Y (N (H mK)) v2
lemma Sw:Z dz lc 11 mm:=c7 (c6 mM (H (I (I e2)))) (F J8 (F U4 b5)) (G (H o3))
abbrev nl:=H (H a9)
lemma Sx:a3 42540468672 lp 9:=Y (O (J nl)) I4
lemma Sy:Z dz lp 11 mh:=c7 (c6 mM (J (G (I e2)))) (F Sx b5) (H (H o3))
lemma Sz:Z dz ld 11 md:=c7 (c6 mM (I (G (I e2)))) (F Jg b5) (J (J o4))
lemma Ta:Z dz lh 11 lW:=c7 (c6 mM (G (G (I e2)))) (F I3 b5) (I (J o4))
lemma Tb:Z dz kZ 11 lQ:=c7 (c6 mM (H (G (I e2)))) (F v2 b5) (G (J o4))
lemma Gd:a3 du li 9:=Y (N (J nl)) r8
lemma Tc:Z dz li 11 lJ:=c7 (c6 mM (J (H (I e2)))) (F Gd b5) (H (J o4))
lemma E9:b9 hQ 5:=c9 (Y (O (I nl)) (a7 q8))
lemma x0:b9 gR 5:=c9 (Y (N (I nl)) (a7 E9))
lemma x3:b9 eo 5:=c9 (Y (O (G nl)) (a7 x0))
lemma B7:b9 fa 5:=A6 (O (I (H i9))) b5 (J (I o4))
lemma U5:b9 ju 5:=c9 (Y (N (G nl)) (a7 B7))
lemma I5:b9 gF 5:=c9 (Y (O (H nl)) (a7 U5))
lemma I6:b9 ii 5:=c9 (Y (N (H nl)) (a7 A0))
lemma I7:b9 it 6:=A6 (N (I (H i9))) (F z8 b5) (I (I o4))
abbrev nm:=J (J a8)
lemma Ge:b9 kh 6:=c9 (Y (O (J nm)) (a7 I7))
lemma Td:Z ez ld 8 []:=c7 (c6 (N nj) (I (H (I e2)))) (F (a5 3967 x3) (F (a5 3967 I5) (F (a5 3967 I6) (F (a5 3967 U5) (F (a5 3967 A0) (F (a5 3967 B7) (F (a5 3967 z8) (F (a5 3967 I7) (F (a5 3967 Ge) (F Jb b5)))))))))) (G (I o4))
lemma Te:Z ez U 8 [dr]:=c7 (c6 (N nj) (G (H (I e2)))) (F (a7 x3) (F (a7 I5) (F (a7 I6) (F (a7 U5) (F (a7 A0) (F (a7 B7) (F (a7 z8) (F (a7 I7) (F (a7 Ge) b5))))))))) (H (I o4))
lemma Tf:Z ez U 8 []:=d6 dr nM Td (d5 (N (J nm)) Te)
lemma U6:b9 ez 8:=c9 (q0 Tf)
lemma N2:b9 du 8:=A6 (c6 (O mI) (H (H (I e2)))) (F I1 (F Ga (F q8 (F B7 (F Iz (F x6 (F I2 b5))))))) (J (G o4))
lemma N3:b9 fu 8:=c9 (Y (O (I nm)) (a7 N2))
lemma U7:b9 hU 8:=c9 (Y (N (I nm)) (a7 N3))
lemma Gf:b9 gr 8:=c9 (Y (O (G nm)) (a7 U7))
lemma Gg:b9 gp 8:=c9 (Y (N (G nm)) (a7 Gf))
lemma U8:b9 iT 8:=c9 (Y (O (H nm)) (a7 E8))
lemma Gh:b9 kg 8:=c9 (Y (N (H nm)) (a7 U8))
abbrev mF:=I (J a8)
lemma U9:b9 iQ 8:=c9 (Y (O (J mF)) (a7 Gh))
lemma Tg:Z dz kY 11 lE:=c7 (c6 mM (J (J (G e2)))) (F (a5 4031 U6) (F (a5 4031 E8) (F r8 (F (a5 4031 z9) (F (a5 4031 q8) (F (a5 4031 I2) (F (a5 4031 x3) (F (a5 4031 I5) (F (a5 4031 I6) (F (a5 4031 F8) (F (a5 4031 A0) (F (a5 4031 B7) (F (a5 4031 U9) (F (a5 4031 N3) (F Fy b5))))))))))))))) (I (G o4))
set_option maxHeartbeats 0 in
lemma Qy:b6 dz fY fy dy gU kv 11 [63,4032,dm,dh,bR,eh,dr,dx,dw,dt] Cw U=true:=by decide +kernel
lemma Th:Z dz U 11 [63,4032,dm,dh,bR,eh,dr,dx,dw,dt]:=c7 (c6 mM (I (J (G e2)))) (F (a7 U6) (F (a7 E8) (F (a7 N2) (F (a7 z9) (F (a7 q8) (F (a7 I2) (F (a7 x3) (F (a7 I5) (F (a7 I6) (F (a7 F8) (F (a7 A0) (F (a7 B7) (F (a7 U9) (F (a7 N3) (F (a7 I7) b5))))))))))))))) Qy
lemma Ti:Z dz U 11 lE:=d6 eh (O (I mA)) Tg (d5 (N (J mF)) Th)
abbrev nR:=O (I mF)
lemma Tj:Z dz U 11 lJ:=d6 dh nR Tc (d5 (N (I mF)) Ti)
lemma Tk:Z dz U 11 lQ:=d6 dt nP Tb (d5 (O (G mF)) Tj)
lemma Tl:Z dz U 11 lW:=d6 dw nN Ta (d5 (N (G mF)) Tk)
lemma Tm:Z dz U 11 md:=d6 dr nM Sz (d5 (O (H mF)) Tl)
abbrev mz:=G (J a8)
lemma Tn:Z dz U 11 mh:=d6 dx (N (H mF)) Sy (d5 (O (J mz)) Tm)
abbrev nS:=N (J mz)
lemma To:Z dz U 11 mm:=d6 dm nS Sw (d5 (O (I mz)) Tn)
abbrev nO:=N (I mz)
lemma Tp:Z dz U 11 mx:=d6 63 nO Sv (d5 (O (G mz)) To)
abbrev nT:=N (G mz)
lemma Tq:Z dz U 11 [bR]:=d6 4032 nT Su (d5 (O (H mz)) Tp)
lemma Tr:Z dz U 11 []:=d6 bR (N (H mz)) fF (d5 nQ Tq)
lemma V0:b9 dz 11:=c9 (q0 Tr)
abbrev mQ:=H (J a8)
lemma Gi:b9 jV 11:=c9 (Y (O (J mQ)) (a7 V0))
lemma Ts:a3 ft kZ 8:=Y (N (J mQ)) v2
lemma Tt:a3 ff ly 7:=Y (O (I mQ)) O5
abbrev nU:=O (G c5)
lemma Tu:Z eg ly 9 []:=c7 (c6 nU (G (J (G e2)))) (F Tt b5) (G (G o4))
lemma Tv:a3 iY kY 7:=i6 (O (G (H i9))) (F k6 b5) (H (G o4))
lemma Tw:a3 15179328 kY 7:=Y (N (I mQ)) Tv
lemma I8:a3 fc li 6:=Y (O (G mQ)) k6
lemma V1:a3 ff lg 6:=Y (N (G mQ)) I8
lemma Tx:a3 gh lj 6:=Y (O (H mQ)) V1
abbrev mN:=J (I a8)
lemma Ty:Z eg lv 9 [4032]:=c7 (c6 nU (H (J (G e2)))) (F (e3 (N (H mQ)) k6) (F (e3 (N (H mQ)) U3) (F (e3 (N (H mQ)) Tw) (F (e3 (O (J mN)) Tx) b5)))) (J (H o4))
lemma Gj:a3 fg lx 7:=Y (N (J mN)) O5
lemma Gk:a3 ei lq 7:=Y (O (I mN)) Gj
lemma Tz:Z eg lq 9 mv:=c7 (c6 nU (J (I (G e2)))) (F Gk b5) (I (H o4))
lemma Gl:a3 ff kY 6:=Y (N (I mN)) k6
lemma Gm:a3 ga lc 6:=Y (O (G mN)) k6
lemma Ua:Z eg lu 9 lM:=c7 (c6 nU (I (I (G e2)))) (F (e3 (N (G mN)) k6) (F (e3 (N (G mN)) O6) (F (e3 (O (H mN)) Gm) (F (a5 4023 q6) (F (a5 4023 u8) (F (e3 (N (G mN)) U3) (F (e3 (N (G mN)) Gl) b5))))))) (G (H o4))
lemma Ub:Z eg kY 9 [63,4032,dq,dm]:=c7 (c6 nU (G (I (G e2)))) (F k6 (F O6 (F (a5 4031 t9) (F (a5 4031 q6) (F (a5 4031 u8) (F U3 (F Gl b5))))))) (H (H o4))
lemma Uc:Z eg kY 9 lM:=d6 dm (N (H mH)) Ua (d5 (N (H mN)) Ub)
abbrev nn:=I (I a8)
lemma Ud:Z eg kY 9 mv:=d6 63 (N (I mD)) Tz (d5 (O (J nn)) Uc)
lemma Ue:Z eg kY 9 [4032]:=d6 dq (N (J mD)) Ty (d5 (N (J nn)) Ud)
lemma Uf:Z eg kY 9 []:=d6 4032 (O (I nn)) Tu (d5 (N (I mK)) Ue)
lemma F0:a3 eg kY 9:=q0 Uf
lemma Ug:a3 jz kZ 9:=Y (N (I nn)) F0
lemma Uh:a3 fo kZ 9:=Y (O (G nn)) F0
abbrev Bk:=l3 b3 em Dd kZ
noncomputable abbrev Qp:=B2 b3 em es aN fv
abbrev Rk:List g8:=[⟨0,Nat.sub 0x924965962 (e6 Bk),Bk⟩]
lemma Qz:Rk.all (Qp 14)=true:=by decide +kernel
abbrev mX:=O (N (G c5))
lemma Ui:Z b3 kZ 14 kZ:=D0 (c6 mX (H (I (G e2)))) (F (a5 2047 Gi) (F v2 (F Ts (F X3 (F Ug (F Uh b5)))))) Qz
lemma Uj:a3 ej (B 3039) 10:=Y (N (G nn)) F7
lemma Uk:Z b3 (B 3039) 14 (B 3039):=g2 f9 g3 (O (H nn)) Uj
abbrev np:=G (I a8)
lemma Ul:Z b3 (B 3055) 14 (B 3055):=g2 f9 g3 (N (H nn)) (e3 (O (J np)) C8)
lemma Um:Z b3 (B 3063) 14 (B 3063):=g2 f9 g3 (N (J np)) (e3 (O (I np)) C8)
lemma B8:b9 gW 5:=c9 (Y (N (I np)) (a7 q6))
lemma B9:b9 fc 5:=c9 (Y (O (G np)) (a7 B8))
lemma N4:b9 ei 5:=c9 (Y (N (G np)) (a7 B8))
lemma I9:b9 ig 5:=c9 (Y (O (H np)) (a7 B8))
lemma V2:a3 jP lk 8:=Y (N (H np)) v2
lemma V3:a3 gy kY 8:=i6 (N (G (H i9))) (F (a5 4031 u9) (F (a5 4031 q8) (F k6 b5))) (J (J o5))
abbrev mT:=H (I a8)
lemma W4:b9 jN 5:=c9 (Y (O (J mT)) (a7 q8))
set_option maxHeartbeats 0 in
lemma Ra:b6 gy kR kC ee fZ 0x238e38e3 9 [] Df ln=true:=by decide +kernel
lemma V4:a3 gy ln 9:=i6 (O (H (H i9))) (F (a5 3067 I9) (F (a5 3067 N4) (F (a5 3067 B9) (F (a5 3067 u9) (F (a5 3067 W4) b5))))) Ra
lemma Un:Z fr ln 10 []:=c7 (N (H (H i9))) (F (a5 3067 B9) (F (a5 3067 N4) (F (a5 3067 I9) (F (e3 (N (J mT)) V2) (F V4 b5))))) (I (J o5))
lemma Uo:Z fr lk 10 [dq]:=c7 (O (J x5)) (F (a5 3071 B9) (F (a5 3071 N4) (F (a5 3071 I9) (F V2 b5)))) (G (J o5))
lemma Up:Z fr lk 10 []:=d6 dq (O (I mT)) Un (d5 (N (I mT)) Uo)
lemma V5:a3 fr lk 10:=q0 Up
lemma V6:a3 jJ lj 10:=Y (O (G mT)) V5
lemma Uq:a3 eg ln 9:=Y (N (G mT)) V4
lemma Ur:a3 iv ln 10:=i6 (N (J x5)) (F Uq b5) (H (J o5))
lemma Gn:a3 jU ln 10:=Y (O (H mT)) Ur
lemma Us:a3 64440487740 ln 10:=Y (N (H mT)) Gn
abbrev mU:=J (G a8)
lemma Ut:a3 fo ln 9:=Y (O (J mU)) V4
abbrev Bl:=l3 b3 em Dj ln
noncomputable abbrev Qq:=B2 b3 em es aN fv
abbrev Rl:List g8:=[⟨0,Nat.sub 0x8a29238e3 (e6 Bl),Bl⟩]
lemma Rb:Rl.all (Qq 14)=true:=by decide +kernel
lemma Uu:Z b3 ln 14 ln:=D0 (c6 mX (J (G (G e2)))) (F (e3 (N (J mU)) V6) (F Gn (F Us (F Ut (F (e3 (N (J mU)) J5) (F (e3 (N (J mT)) C8) b5)))))) Rb
lemma Uv:Z b3 (B 3069) 14 (B 3069):=g2 f9 g3 (O (I mU)) (e3 (N (I mU)) C8)
lemma Uw:Z b3 (B 3070) 14 (B 3070):=g2 f9 g3 (O (G mU)) (e3 (N (G mU)) C8)
lemma Ux:Z b3 lk 14 lk:=g2 f9 g3 (O (H mU)) C8
lemma N5:a3 ej kY 9:=Y (N (H mU)) r8
abbrev mG:=I (G a8)
lemma Go:a3 ej lf 9:=Y (O (J mG)) N5
lemma V7:b9 iS 5:=c9 (Y (N (J mG)) (a7 E9))
lemma C0:b9 gL 5:=c9 (Y (O (I mG)) (a7 I1))
lemma Uy:a3 kG kY 5:=i6 (O (I x5)) (F X4 b5) (J (I o5))
lemma Gp:a3 ke lf 7:=Y (N (I mG)) B6
lemma V9:a3 iU kY 7:=Y (O (G mG)) B6
lemma dK:a3 38168309795 lf 7:=Y (N (G mG)) Gp
abbrev my:=N (N (G c5))
abbrev nV:=O (H mG)
lemma Uz:Z ds lx 12 []:=c7 (c6 my (I (G (G e2)))) (F (e3 nV B6) (F Fz (F (e3 (N (H mG)) Go) (F (a5 3999 V7) (F (a5 3999 C0) (F (e3 nV J7) (F Gj (F (e3 nV X2) (F (e3 (N (H mG)) Gp) (F (e3 nV V9) (F (e3 (N (H mG)) dK) b5))))))))))) (I (I o5))
abbrev mB:=G (G a8)
lemma V8:b9 iW 5:=c9 (Y (O (J mB)) (a7 u9))
lemma F1:b9 fT 5:=c9 (Y (N (J mB)) (a7 q6))
lemma Va:a3 29444014107 lq 8:=Y (O (I mB)) U2
lemma Vb:a3 11811205131 la 5:=Y (N (I mB)) Uy
abbrev nq:=O (G mB)
lemma Vc:Z ds lq 12 [bR]:=c7 (c6 my (G (G (G e2)))) (F (e3 nq B6) (F (a5 4030 V8) (F (a5 4030 F1) (F Gk (F (e3 nq r8) (F (e3 (N (G mB)) Jl) (F (e3 nq O4) (F (e3 nq X8) (F (e3 nq C9) (F (e3 nq X7) (F Va (F (e3 (N (G mB)) Vb) (F (e3 nq V9) b5))))))))))))) (G (I o5))
lemma Gq:a3 er lv 10:=Y (O (H mB)) F7
lemma Vd:Z ds lv 12 ml:=c7 (c6 my (H (G (G e2)))) (F Gq b5) (H (I o5))
lemma Gr:a3 fc lh 6:=Y (N (H mB)) k6
lemma Rc:b6 fm 146931776 824548864 fN fZ 0x238a38a2 10 [] Do lr=true:=by decide +kernel
abbrev mV:=H (G a8)
lemma Gs:a3 fm lr 10:=i6 (N (I x5)) (F X6 (F Gb (F (e3 (N (J mK)) Gr) (F Jd (F (e3 (O (J mV)) V1) b5))))) Rc
lemma Ve:a3 ku lr 11:=i6 (O (G x5)) (F Gs b5) (J (G o5))
lemma Gt:a3 fr lw 11:=Y (N (J mV)) Ve
lemma Vf:Z ds lw 12 ma:=c7 (c6 my (J (H (G e2)))) (F Gt b5) (I (G o5))
lemma Gu:a3 ej lu 10:=Y (O (I mV)) F7
lemma Vg:Z ds lu 12 lU:=c7 (c6 my (I (H (G e2)))) (F Gu b5) (G (G o5))
lemma Gv:a3 fg kY 6:=Y (N (I mV)) k6
lemma Vh:a3 gH kY 9:=Y (O (G mV)) F0
lemma Vi:a3 er kY 9:=Y (N (G mV)) r8
lemma W0:a3 hE kY 9:=Y (O (H mV)) x7
set_option maxHeartbeats 0 in
lemma Rd:b6 ds ey eu dn jw jv 12 lR Ds kY=true:=by decide +kernel
lemma Vj:Z ds kY 12 lR:=c7 (c6 my (G (H (G e2)))) (F J7 (F x7 (F r8 (F (a5 4031 C0) (F (a5 4031 V8) (F (a5 4031 V7) (F X2 (F k6 (F O4 (F X8 (F B6 (F (a5 4031 F1) (F X7 (F C9 (F O6 (F Gv (F V9 (F Vh (F Vi (F W0 (F N5 b5))))))))))))))))))))) Rd
lemma Vk:Z ds kY 12 lU:=d6 dm (N (H mH)) Vg (d5 (N (H mV)) Vj)
abbrev mW:=J (H a8)
lemma Vl:Z ds kY 12 ma:=d6 dh (N (G mH)) Vf (d5 (O (J mW)) Vk)
lemma Vm:Z ds kY 12 ml:=d6 dq (N (J mD)) Vd (d5 (N (J mW)) Vl)
lemma Vn:Z ds kY 12 [bR]:=d6 63 (N (I mD)) Vc (d5 (N (I mE)) Vm)
lemma Vo:Z ds kY 12 []:=d6 bR (O (G mE)) Uz (d5 nQ Vn)
lemma F2:a3 ds kY 12:=q0 Vo
lemma F3:a3 fs lp 12:=Y (O (I mW)) F2
lemma J0:a3 ds lh 12:=Y (N (I mW)) F3
lemma Vp:Z b3 (B 3551) 14 (B 3551):=g2 f9 g3 (O (G mW)) (e3 (N (G mW)) J0)
lemma Vq:Z b3 (B 3567) 14 (B 3567):=g2 f9 g3 (O (H mW)) (e3 (N (H mW)) J0)
abbrev nr:=I (H a8)
lemma Vr:Z b3 (B 3575) 14 (B 3575):=g2 f9 g3 (O (J nr)) (e3 (N (J nr)) J0)
lemma Vs:Z b3 (B 3579) 14 (B 3579):=g2 f9 g3 (O (I nr)) (e3 (N (I nr)) J5)
lemma Vt:Z b3 lr 14 lr:=g2 f9 g3 (O (G nr)) Gs
lemma Vu:Z b3 (B 3582) 14 (B 3582):=g2 f9 g3 (N (G nr)) (e3 (O (H nr)) J0)
lemma Vv:Z b3 lh 14 lh:=g2 f9 g3 (N (H nr)) J0
abbrev nt:=G (H a8)
lemma Vw:Z b3 (B 3807) 14 (B 3807):=g2 f9 g3 (O (J nt)) (e3 (N (J nt)) F3)
lemma Vx:Z b3 (B 3823) 14 (B 3823):=g2 f9 g3 (O (I nt)) (e3 (N (I nt)) F3)
lemma Vy:Z b3 (B 3831) 14 (B 3831):=g2 f9 g3 (O (G nt)) (e3 (N (G nt)) F3)
lemma Vz:Z b3 (B 3835) 14 (B 3835):=g2 f9 g3 (O (H nt)) (e3 (N (H nt)) J5)
abbrev nv:=H (H a8)
lemma W1:a3 ds la 12:=Y (O (J nv)) F2
lemma N6:a3 gG lg 12:=Y (N (J nv)) W1
lemma Wa:Z b3 (B 3837) 14 (B 3837):=g2 f9 g3 (O (I nv)) (e3 (N (I nv)) N6)
lemma Wb:Z b3 (B 3838) 14 (B 3838):=g2 f9 g3 (O (G nv)) (e3 (N (G nv)) F3)
lemma Wc:Z b3 lp 14 lp:=g2 f9 g3 (O (H nv)) F3
lemma Wd:a3 gF lm 7:=Y (N (H nv)) U1
lemma We:a3 ez lm 10:=i6 (c6 (N nj) (H (H (G e2)))) (F U1 (F O5 (F Wd b5))) (H (G o5))
abbrev nx:=J (J b7)
lemma Wf:Z b3 lm 14 lm:=g2 f9 g3 (O (J nx)) We
lemma Gw:a3 ds li 12:=Y (N (J nx)) F2
lemma Wg:Z b3 (B 3951) 14 (B 3951):=g2 f9 g3 (O (I nx)) (e3 (N (I nx)) Gw)
lemma Wh:Z b3 ll 14 ll:=g2 f9 g3 (O (G nx)) F7
lemma Wi:a3 er (B 3963) 10:=Y (N (G nx)) F7
lemma Wj:Z b3 (B 3963) 14 (B 3963):=g2 f9 g3 (O (H nx)) Wi
abbrev ny:=I (J b7)
lemma Wk:Z b3 (B 3965) 14 (B 3965):=g2 f9 g3 (N (H nx)) (e3 (O (J ny)) N6)
lemma Wl:Z b3 (B 3966) 14 (B 3966):=g2 f9 g3 (N (J ny)) (e3 (O (I ny)) W1)
lemma Gx:a3 ef ld 9:=Y (N (I ny)) x7
lemma C1:a3 ef la 9:=Y (O (G ny)) x7
lemma W2:a3 fx ld 9:=Y (N (G ny)) C1
lemma Gy:a3 iD ld 6:=Y (O (H ny)) k6
lemma Wm:a3 iy ld 9:=Y (N (H ny)) W0
abbrev nz:=G (J b7)
lemma Wn:a3 du ld 9:=Y (O (J nz)) r8
lemma Wo:a3 gr ld 9:=Y (N (J nz)) I4
lemma Wp:a3 er ld 9:=Y (O (I nz)) r8
lemma Wq:a3 hU ld 9:=Y (N (I nz)) I4
lemma Wr:a3 iz ld 9:=Y (O (G nz)) J8
lemma Ws:a3 gp ld 9:=Y (N (G nz)) r8
abbrev Bm:=l3 b3 em Du ld
noncomputable abbrev Qr:=B2 b3 em es aN ip
abbrev Rm:List g8:=[⟨0,Nat.sub 0x249249249249e4924 (e6 Bm),Bm⟩]
lemma Re:Rm.all (Qr 14)=true:=by decide +kernel
lemma Wt:Z b3 ld 14 ld:=D0 (c6 mX (J (J (H e2)))) (F Gx (F Jf (F W2 (F Gy (F Wm (F Wn (F Wo (F Wp (F Wq (F Wr (F Ws b5))))))))))) Re
lemma Wu:Z b3 lx 14 lx:=g2 f9 g3 (O (H nz)) (e3 nV F2)
lemma Wv:Z b3 lw 14 lw:=g2 f9 g3 (N (H nz)) Gt
abbrev nA:=H (J b7)
lemma Ww:Z b3 lu 14 lu:=g2 f9 g3 (O (J nA)) Gu
lemma Wx:Z b3 lv 14 lv:=g2 f9 g3 (N (J nA)) Gq
lemma Wy:Z b3 ly 14 ly:=g2 f9 g3 (O (I nA)) (e3 (N (I nA)) N6)
lemma Wz:Z b3 lq 14 lq:=g2 f9 g3 (O (G nA)) (e3 nq F2)
lemma Xa:Z b3 kY 14 kY:=g2 f9 g3 (N (G nA)) F2
lemma Xb:a3 32220120990 lf 9:=Y (O (H nA)) J8
lemma Xc:a3 gr lf 9:=Y (N (H nA)) I4
abbrev nB:=J (I b7)
lemma Gz:a3 du lf 9:=Y (O (J nB)) r8
lemma Ha:a3 fx lf 9:=Y (N (J nB)) C1
lemma Xd:Z ds lf 11 []:=c7 (c6 my (I (J (H e2)))) (F Ha (F Gz b5)) (J (H o5))
lemma W3:a3 iV lc 8:=Y (O (I nB)) v2
lemma Xe:a3 44711448617 lj 8:=Y (N (I nB)) W3
lemma Xf:a3 63265546298 lj 10:=Y (O (G nB)) V5
lemma Xg:Z ds lj 11 [bR]:=c7 (c6 my (G (J (H e2)))) (F Xe (F Xf b5)) (I (H o5))
lemma Xh:a3 fx la 9:=Y (N (G nB)) C1
lemma Xi:Z ds la 11 [dq,bR]:=c7 (c6 my (H (J (H e2)))) (F Gc (F Xh b5)) (G (H o5))
lemma Xj:a3 ej li 9:=Y (O (H nB)) N5
lemma Xk:Z ds li 11 ma:=c7 (c6 my (J (I (H e2)))) (F Gd (F Xj b5)) (H (H o5))
lemma Xl:a3 45812809770 lc 8:=Y (N (H nB)) v2
lemma Xm:Z ds lc 11 lU:=c7 (c6 my (I (I (H e2)))) (F W3 (F Xl b5)) (J (J o6))
lemma Xn:Z ds lk 11 lR:=c7 (c6 my (G (I (H e2)))) (F V2 b5) (I (J o6))
lemma Xo:Z ds ld 11 lY:=c7 (c6 my (H (I (H e2)))) (F W2 b5) (G (J o6))
lemma Xp:Z ds kZ 11 lS:=c7 (c6 my (J (G (H e2)))) (F v2 b5) (H (J o6))
lemma Xq:Z ds lh 11 lK:=c7 (c6 my (I (G (H e2)))) (F I3 b5) (J (I o6))
lemma Xr:Z ds kY 11 lF:=c7 (c6 my (G (G (H e2)))) (F x7 b5) (I (I o6))
abbrev nC:=I (I b7)
lemma Hb:b9 er 8:=c9 (Y (O (J nC)) (a7 N2))
lemma N7:b9 gI 5:=c9 (Y (N (J nC)) (a7 B9))
lemma Hc:b9 fg 5:=c9 (Y (O (I nC)) (a7 B9))
lemma p8:b9 fq 5:=c9 (Y (N (I nC)) (a7 x3))
lemma N8:b9 jl 5:=c9 (Y (O (G nC)) (a7 p8))
lemma Xs:b9 28360310784 5:=c9 (Y (N (G nC)) (a7 p8))
lemma Xt:b9 20724842496 5:=c9 (Y (O (H nC)) (a7 C0))
lemma J1:b9 gX 5:=c9 (Y (N (H nC)) (a7 x6))
abbrev nD:=G (I b7)
lemma Xu:b9 45801971712 5:=c9 (Y (O (J nD)) (a7 E9))
lemma Hd:b9 ej 8:=c9 (Y (N (J nD)) (a7 U7))
lemma C2:b9 gY 6:=A6 (N (G x5)) (F W4 (F q8 b5)) (G (I o6))
lemma He:b9 ky 6:=c9 (Y (O (I nD)) (a7 C2))
lemma Xv:b9 54774411264 6:=c9 (Y (N (I nD)) (a7 C2))
lemma Xw:b9 54539264000 6:=c9 (Y (O (G nD)) (a7 He))
set_option maxHeartbeats 0 in
lemma Rf:b6 ds ey eu dn jt jr 11 [63,dq,dm,dh,bR,eh,dr,dw,dp,dt] Eg U=true:=by decide +kernel
lemma Xx:Z ds U 11 [63,dq,dm,dh,bR,eh,dr,dw,dp,dt]:=c7 (c6 my (H (G (H e2)))) (F (a7 N2) (F (a7 Hb) (F (a7 N7) (F (a7 I9) (F (a7 B9) (F (a7 N4) (F (a7 Hc) (F (a7 N8) (F (a7 Xs) (F (a7 Xt) (F (a7 V8) (F (a7 u9) (F (a7 J1) (F (a7 V7) (F (a7 F1) (F (a7 W4) (F (a7 Xu) (F (a7 E9) (F (a7 Hd) (F (a7 C0) (F (a7 He) (F (a7 Xv) (F (a7 Xw) b5))))))))))))))))))))))) Rf
lemma Xy:Z ds U 11 lF:=d6 eh (O (I mA)) Xr (d5 (N (G nD)) Xx)
lemma Xz:Z ds U 11 lK:=d6 dw nN Xq (d5 (O (H nD)) Xy)
lemma Ya:Z ds U 11 lS:=d6 dt nP Xp (d5 (N (H nD)) Xz)
abbrev mC:=H (I b7)
lemma Yb:Z ds U 11 lY:=d6 dr nM Xo (d5 (O (J mC)) Ya)
lemma Yc:Z ds U 11 lR:=d6 dp (N (J mC)) Xn (d5 (O (I mC)) Yb)
lemma Yd:Z ds U 11 lU:=d6 dm nS Xm (d5 (N (H mV)) Yc)
lemma Ye:Z ds U 11 ma:=d6 dh nR Xk (d5 (O (J mW)) Yd)
lemma Yf:Z ds U 11 [dq,bR]:=d6 63 nO Xi (d5 (N (I mC)) Ye)
abbrev nW:=O (G mC)
lemma Yg:Z ds U 11 [bR]:=d6 dq nW Xg (d5 (N (G mC)) Yf)
lemma Yh:Z ds U 11 []:=d6 bR (N (H mz)) Xd (d5 nQ Yg)
lemma Hf:b9 ds 11:=c9 (q0 Yh)
lemma W5:b9 fs 11:=c9 (Y (O (H mC)) (a7 Hf))
lemma Yi:a3 fg lf 6:=Y (N (H mC)) I8
abbrev nE:=J (G b7)
lemma Yj:a3 iz lf 9:=Y (O (J nE)) x7
lemma Yk:a3 hE lf 9:=Y (N (J nE)) W0
lemma Yl:a3 er lf 9:=Y (O (I nE)) N5
lemma Ym:a3 iy lf 9:=Y (N (I nE)) C1
lemma Yn:a3 gp lf 9:=Y (O (G nE)) I3
abbrev Bn:=l3 b3 em Eh lf
noncomputable abbrev Qs:=B2 b3 em es aN il
abbrev Rn:List g8:=[⟨0,Nat.sub 0x9249249249278a4924 (e6 Bn),Bn⟩]
lemma Rg:Rn.all (Qs 14)=true:=by decide +kernel
lemma Yo:Z b3 lf 14 lf:=D0 (c6 mX (J (H (H e2)))) (F Xb (F Xc (F Gz (F (a5 4063 W5) (F Yi (F Yj (F Go (F Yk (F Ha (F Yl (F Ym (F Yn b5)))))))))))) Rg
lemma Yp:Z b3 li 14 li:=g2 f9 g3 (N (G nE)) Gw
lemma Hg:a3 kL lc 8:=Y (O (H nE)) U4
lemma Hh:a3 kz lc 9:=Y (N (H nE)) F0
abbrev nF:=I (G b7)
lemma Yq:a3 40358906176 lc 8:=Y (O (J nF)) U4
abbrev Bo:=l3 b3 em Ei lc
noncomputable abbrev Qt:=B2 b3 em es aN fZ
abbrev Ro:List g8:=[⟨0,Nat.sub 0x25964925 (e6 Bo),Bo⟩]
lemma Rh:Ro.all (Qt 14)=true:=by decide +kernel
lemma Yr:Z b3 lc 14 lc:=D0 (c6 mX (I (H (H e2)))) (F Hg (F Hh (F J8 (F W3 (F Yq b5))))) Rh
lemma Ys:Z b3 lj 14 lj:=g2 f9 g3 (N (J nF)) J5
lemma Yt:Z b3 lg 14 lg:=g2 f9 g3 (O (I nF)) N6
lemma Yu:Z b3 la 14 la:=g2 f9 g3 (N (I nF)) W1
lemma Yv:b9 39728599077 5:=c9 (Y (O (G nF)) (a7 x0))
lemma N9:b9 iA 5:=c9 (Y (N (G nF)) (a7 E9))
lemma Yw:b9 41439879168 5:=c9 (Y (O (H nF)) (a7 E9))
lemma F4:b9 ir 5:=c9 (Y (N (H nF)) (a7 x3))
abbrev nG:=G (G b7)
lemma J2:b9 kt 5:=c9 (Y (O (J nG)) (a7 x3))
lemma Yx:b9 637692288 5:=c9 (Y (N (J nG)) (a7 x6))
lemma x4:b9 ff 5:=c9 (Y (O (I nG)) (a7 B8))
lemma Yy:b9 23997186048 5:=c9 (Y (N (I nG)) (a7 p8))
lemma W6:b9 jR 5:=c9 (Y (O (G nG)) (a7 I1))
lemma O0:b9 gK 5:=c9 (Y (N (G nG)) (a7 J6))
lemma J3:b9 ix 5:=c9 (Y (O (H nG)) (a7 p8))
lemma Yz:b9 22554083349 5:=c9 (Y (N (H nG)) (a7 I1))
abbrev nH:=H (G b7)
lemma Za:b9 22554084672 5:=c9 (Y (O (J nH)) (a7 J6))
lemma Zb:b9 jg 5:=c9 (Y (N (J nH)) (a7 B8))
lemma C3:b9 gV 5:=c9 (Y (O (I nH)) (a7 B8))
lemma Zc:b9 42530402343 8:=c9 (Y (N (I nH)) (a7 Gg))
lemma Hi:b9 jX 8:=c9 (Y (O (G nH)) (a7 E8))
lemma Zd:b9 49073544000 8:=c9 (Y (N (G nH)) (a7 Hi))
lemma Hj:b9 kD 8:=c9 (Y (O (H nH)) (a7 z9))
lemma Hk:b9 kK 8:=c9 (Y (N (H nH)) (a7 U8))
abbrev nI:=J (H b7)
lemma F5:b9 gP 5:=c9 (Y (O (J nI)) (a7 p8))
lemma C4:b9 fe 5:=c9 (Y (N (J nI)) (a7 q8))
lemma O1:a3 eg la 9:=Y (O (I nI)) F0
lemma Hl:a3 kA lg 9:=Y (N (I nI)) O1
lemma W9:a3 fm lg 9:=Y (O (G nI)) C1
abbrev nX:=J (H c5)
lemma Ze:Z ep lg 10 []:=c7 (c6 nX (G (H (H e2)))) (F (a5 4093 C2) (F (a5 4093 t9) (F (a5 4093 C3) (F (a5 4093 x4) (F (a5 4093 p8) (F (a5 4093 u9) (F (a5 4093 F4) (F (a5 4093 x0) (F (a5 4093 F5) (F (a5 4093 C4) (F (a5 4093 q6) (F (a5 4093 u8) (F Hl (F W9 b5)))))))))))))) (H (I o6))
lemma Hm:a3 fm li 9:=Y (N (G nI)) x7
lemma Zf:Z ep li 10 [4032]:=c7 (c6 nX (H (H (H e2)))) (F (a5 4079 C2) (F (a5 4079 t9) (F (a5 4079 C3) (F (a5 4079 x4) (F (a5 4079 p8) (F (a5 4079 u9) (F (a5 4079 F4) (F (a5 4079 x0) (F (a5 4079 F5) (F (a5 4079 C4) (F (a5 4079 q6) (F (a5 4079 u8) (F Hm b5))))))))))))) (J (G o6))
lemma Zg:Z ep lj 10 mw:=c7 (c6 nX (O (J (J i5)))) (F (a5 4091 C2) (F (a5 4091 t9) (F (a5 4091 C3) (F (a5 4091 x4) (F (a5 4091 p8) (F (a5 4091 u9) (F (a5 4091 F4) (F (a5 4091 x0) (F (a5 4091 F5) (F (a5 4091 C4) (F (a5 4091 q6) (F (a5 4091 u8) (F V6 b5))))))))))))) (I (G o6))
lemma Hn:a3 fo la 9:=Y (O (H nI)) O1
lemma Zh:Z ep la 10 mo:=c7 (c6 nX (N (J (J i5)))) (F (a5 4094 C2) (F (a5 4094 t9) (F (a5 4094 C3) (F (a5 4094 x4) (F (a5 4094 p8) (F (a5 4094 u9) (F (a5 4094 F4) (F (a5 4094 x0) (F (a5 4094 F5) (F (a5 4094 C4) (F (a5 4094 q6) (F (a5 4094 u8) (F Hn b5))))))))))))) (G (G o6))
lemma Zi:Z ep U 10 lL:=c7 (c6 nX (O (I (J i5)))) (F (a7 C2) (F (a7 t9) (F (a7 C3) (F (a7 x4) (F (a7 p8) (F (a7 u9) (F (a7 F4) (F (a7 x0) (F (a7 F5) (F (a7 C4) (F (a7 q6) (F (a7 u8) b5)))))))))))) (H (G o6))
lemma Zj:Z ep U 10 mo:=d6 63 nO Zh (d5 (N (H nI)) Zi)
abbrev nJ:=I (H b7)
lemma Zk:Z ep U 10 mw:=d6 dq nW Zg (d5 (O (J nJ)) Zj)
lemma Zl:Z ep U 10 [4032]:=d6 dh nR Zf (d5 (N (J nJ)) Zk)
lemma Zm:Z ep U 10 []:=d6 4032 nT Ze (d5 (N (I mK)) Zl)
lemma Ho:b9 ep 10:=c9 (q0 Zm)
lemma Zn:a3 gW la 6:=Y (O (I nJ)) h7
lemma Zo:a3 eg lh 8:=Y (N (I nJ)) V3
lemma Hp:a3 iv lh 9:=i6 (O (H x5)) (F Zo b5) (J (H o6))
lemma Zp:a3 988524218 la 9:=Y (O (G nJ)) Hp
abbrev mR:=I (H c5)
lemma Zq:Z ec la 10 []:=c7 (c6 mR (N (I (J i5)))) (F Zn (F Zp b5)) (I (H o6))
lemma Zr:a3 gX lj 6:=Y (N (G nJ)) V1
lemma Zs:a3 hY lj 8:=Y (O (H nJ)) V3
lemma Zt:Z ec lj 10 [63]:=c7 (c6 mR (O (G (J i5)))) (F Zr (F Zs b5)) (G (H o6))
lemma Zu:a3 jg li 6:=Y (N (H nJ)) k6
abbrev nK:=G (H b7)
lemma Zv:a3 iD li 6:=Y (O (J nK)) I8
lemma Zw:Z ec li 10 mj:=c7 (c6 mR (N (G (J i5)))) (F Zu (F I8 (F Zv b5))) (H (H o6))
lemma Zx:a3 iE lc 6:=Y (N (J nK)) k6
lemma Zy:a3 ik lc 6:=Y (O (I nK)) h7
lemma Zz:Z ec lc 10 mt:=c7 (c6 mR (O (H (J i5)))) (F Zx (F Zy b5)) (J (J o7))
lemma aA:a3 ix lk 6:=Y (N (I nK)) k6
lemma aB:Z ec lk 10 lT:=c7 (c6 mR (O (N (H (J i5))))) (F aA b5) (I (J o7))
lemma aC:a3 gV lp 6:=Y (O (G nK)) k6
lemma aD:Z ec lp 10 mf:=c7 (c6 mR (N (N (H (J i5))))) (F aC b5) (G (J o7))
lemma Hq:b9 kH 5:=c9 (Y (N (G nK)) (a7 x0))
lemma Hr:b9 iH 5:=c9 (Y (O (H nK)) (a7 u9))
lemma O2:a3 fo kY 8:=i6 (O (N (H x5))) (F (a5 4031 C4) (F (a5 4031 Hq) (F (a5 4031 Hr) (F k6 b5)))) (H (J o7))
lemma aE:a3 hY lg 8:=Y (N (H nK)) O2
abbrev nL:=H (H b7)
lemma aG:a3 1022611200 lg 8:=Y (O (J nL)) V3
lemma aH:Z ec lg 10 lX:=c7 (c6 mR (O (J (I i5)))) (F aE (F aG b5)) (J (I o7))
lemma O3:b9 jj 5:=c9 (Y (N (J nL)) (a7 x6))
lemma aI:Z ec ld 10 lN:=c7 (c6 mR (N (J (I i5)))) (F (a5 3967 J3) (F (a5 3967 p8) (F (a5 3967 N8) (F (a5 3967 J2) (F (a5 3967 F8) (F (a5 3967 O3) (F (a5 3967 J1) (F Gy b5)))))))) (I (I o7))
lemma aJ:Z ec lh 10 lG:=c7 (c6 mR (O (I (I i5)))) (F (a5 3583 J3) (F (a5 3583 p8) (F (a5 3583 N8) (F (a5 3583 J2) (F (a5 3583 F8) (F (a5 3583 O3) (F (a5 3583 J1) (F Gr b5)))))))) (G (I o7))
lemma aK:Z ec U 10 [63,4032,dq,dm,dh,dr,dx,dw,dp]:=c7 (c6 mR (N (I (I i5)))) (F (a7 J3) (F (a7 p8) (F (a7 N8) (F (a7 J2) (F (a7 F8) (F (a7 O3) (F (a7 J1) b5))))))) (H (I o7))
lemma aL:Z ec U 10 lG:=d6 dw nN aJ (d5 (O (I nL)) aK)
lemma aM:Z ec U 10 lN:=d6 dr nM aI (d5 (N (I nL)) aL)
lemma aO:Z ec U 10 lX:=d6 4032 nT aH (d5 (O (G nL)) aM)
lemma aP:Z ec U 10 mf:=d6 dx (N (H mF)) aD (d5 (N (G nL)) aO)
lemma aQ:Z ec U 10 lT:=d6 dp (N (J mC)) aB (d5 (O (H nL)) aP)
lemma aR:Z ec U 10 mt:=d6 dm nS Zz (d5 (N (H nL)) aQ)
lemma aS:Z ec U 10 mj:=d6 dh nR Zw (d5 (O (J (J g7))) aR)
lemma aT:Z ec U 10 [63]:=d6 dq nW Zt (d5 (O (I mD)) aS)
lemma aU:Z ec U 10 []:=d6 63 nO Zq (d5 (O (J mP)) aT)
lemma W7:b9 ec 10:=c9 (q0 aU)
lemma aV:a3 gI lf 6:=Y (N (J (J g7))) k6
lemma W8:a3 eg lg 8:=Y (O (I (J g7))) O2
lemma aW:a3 61218459705 lf 8:=Y (O (N (I (J g7)))) W8
abbrev mS:=G (H c5)
lemma aX:Z eb lf 10 []:=c7 (c6 mS (O (G (I i5)))) (F aV (F aW b5)) (J (G o7))
lemma aY:a3 gq lc 6:=Y (N (N (I (J g7)))) k6
lemma aZ:Z eb lc 10 [bR]:=c7 (c6 mS (N (G (I i5)))) (F aY (F Gm b5)) (I (G o7))
lemma bA:a3 fT lj 6:=Y (O (G (J g7))) k6
lemma bB:a3 gH lj 8:=Y (N (G (J g7))) O2
lemma bC:Z eb lj 10 [dm,bR]:=c7 (c6 mS (O (H (I i5)))) (F bA (F bB b5)) (G (G o7))
lemma bD:a3 ig la 6:=Y (O (H (J g7))) I8
lemma bE:a3 gH la 8:=Y (O (N (H (J g7)))) O2
lemma bF:Z eb la 10 mr:=c7 (c6 mS (O (N (H (I i5))))) (F bD (F bE b5)) (H (G o7))
lemma bG:a3 gh kZ 6:=Y (N (N (H (J g7)))) k6
lemma bH:Z eb kZ 10 mi:=c7 (c6 mS (N (N (H (I i5))))) (F bG b5) (J (H o7))
lemma bI:a3 gK lk 6:=Y (O (J (I g7))) Gv
lemma bJ:Z eb lk 10 mg:=c7 (c6 mS (O (J (G i5)))) (F bI b5) (I (H o7))
lemma bK:a3 54774414528 lg 8:=Y (N (J (I g7))) W8
lemma bM:Z eb lg 10 lZ:=c7 (c6 mS (N (J (G i5)))) (F bK (F W8 b5)) (G (H o7))
lemma bN:Z eb ld 10 lP:=c7 (c6 mS (O (I (G i5)))) (F (a5 3967 N9) (F (a5 3967 F1) (F (a5 3967 x4) (F (a5 3967 q6) (F (a5 3967 O0) (F (a5 3967 C0) (F (a5 3967 t9) (F (a5 3967 N7) (F W2 b5))))))))) (H (H o7))
lemma bO:Z eb lh 10 lI:=c7 (c6 mS (N (I (G i5)))) (F (a5 3583 N9) (F (a5 3583 F1) (F (a5 3583 x4) (F (a5 3583 q6) (F (a5 3583 O0) (F (a5 3583 C0) (F (a5 3583 t9) (F (a5 3583 N7) (F Hp b5))))))))) (O (J q7))
lemma bP:Z eb U 10 [63,4032,dq,dm,bR,dr,dw,dp,dt]:=c7 (c6 mS (O (G (G i5)))) (F (a7 N9) (F (a7 F1) (F (a7 x4) (F (a7 q6) (F (a7 O0) (F (a7 C0) (F (a7 t9) (F (a7 N7) b5)))))))) (O (N (J q7)))
lemma bQ:Z eb U 10 lI:=d6 dw nN bO (d5 (O (I (I g7))) bP)
lemma bS:Z eb U 10 lP:=d6 dr nM bN (d5 (O (N (I (I g7)))) bQ)
lemma bT:Z eb U 10 lZ:=d6 4032 nT bM (d5 (N (N (I (I g7)))) bS)
lemma bU:Z eb U 10 mg:=d6 dp (N (J mC)) bJ (d5 (O (G (I g7))) bT)
lemma bV:Z eb U 10 mi:=d6 dt nP bH (d5 (O (N (G (I g7)))) bU)
lemma bW:Z eb U 10 mr:=d6 63 nO bF (d5 (N (N (G (I g7)))) bV)
lemma bX:Z eb U 10 [dm,bR]:=d6 dq nW bC (d5 (O (H (I g7))) bW)
lemma bY:Z eb U 10 [bR]:=d6 dm nS aZ (d5 (O (N (H (I g7)))) bX)
lemma bZ:Z eb U 10 []:=d6 bR (N (H mz)) aX (d5 nQ bY)
lemma Hs:b9 eb 10:=c9 (q0 bZ)
lemma cA:b9 67628691328 10:=c9 (Y (N (N (H (I g7)))) (a7 Hs))
lemma cB:b9 33814218719 11:=c9 (Y (O (J (G g7))) (a7 V0))
lemma cC:b9 gG 11:=c9 (Y (N (J (G g7))) (a7 W5))
lemma cD:a3 869219520 lg 9:=Y (O (I (G g7))) C1
abbrev mL:=H (H c5)
lemma cE:Z ea lg 12 []:=c7 (c6 mL (N (G (G i5)))) (F W9 (F cD (F Hl b5))) (N (N (J q7)))
lemma cF:Z ea la 12 [4032]:=c7 (c6 mL (O (H (G i5)))) (F O1 (F Hn (F C1 b5))) (J (I q7))
lemma cG:a3 771943342 lj 9:=Y (O (N (I (G g7)))) Iy
lemma cH:Z ea lj 12 me:=c7 (c6 mL (O (N (H (G i5))))) (F V6 (F cG b5)) (I (I q7))
lemma cI:a3 hY li 9:=Y (N (N (I (G g7)))) O1
lemma cJ:Z ea li 12 lM:=c7 (c6 mL (N (N (H (G i5))))) (F cI (F Hm b5)) (G (I q7))
lemma cK:Z ea lc 12 lL:=c7 (c6 mL (O (J (H i5)))) (F Hg (F Hh b5)) (H (I q7))
lemma cL:Z ea lk 12 mb:=c7 (c6 mL (N (J (H i5)))) (F V5 b5) (O (G q7))
lemma cM:Z ea ld 12 lV:=c7 (c6 mL (O (I (H i5)))) (F Gx b5) (O (N (G q7)))
lemma cN:a3 fm lh 9:=Y (O (G (G g7))) W9
lemma cO:Z ea lh 12 lO:=c7 (c6 mL (N (I (H i5)))) (F cN b5) (N (N (G q7)))
lemma cP:Z ea kY 12 lH:=c7 (c6 mL (O (G (H i5)))) (F x7 b5) (J (H q7))
lemma cQ:a3 jz lp 9:=Y (N (G (G g7))) F0
lemma cR:Z ea lp 12 lD:=c7 (c6 mL (N (G (H i5)))) (F cQ b5) (I (H q7))
lemma cS:Z ea kZ 12 lC:=c7 (c6 mL (O (H (H i5)))) (F v2 b5) (G (H q7))
lemma Ht:b9 iE 5:=c9 (Y (O (H (G g7))) (a7 p8))
lemma cT:b9 gc 9:=A6 (N (N (H x5))) (F I7 (F Ht (F W6 (F Hr (F J3 (F Hk b5)))))) (H (H q7))
lemma cU:b9 ik 5:=c9 (Y (O (N (H (G g7)))) (a7 x3))
set_option maxHeartbeats 0 in
lemma Ri:b6 ea gg gb dv jI jH 12 [63,4032,dq,dm,dh,eh,dr,dx,dw,dp,dt] Fw U=true:=by decide +kernel
lemma cV:Z ea U 12 [63,4032,dq,dm,dh,eh,dr,dx,dw,dp,dt]:=c7 (c6 mL (O (N (H (H i5))))) (F (a7 cT) (F (a7 W7) (F (a7 Ho) (F (a7 Zb) (F (a7 F5) (F (a7 Yx) (F (a7 O3) (F (a7 C4) (F (a7 x0) (F (a7 Hq) (F (a7 Ht) (F (a7 W6) (F (a7 C3) (F (a7 B8) (F (a7 cU) (F (a7 t9) (F (a7 z9) (F (a7 J2) (F (a7 Hj) b5))))))))))))))))))) Ri
lemma cW:Z ea U 12 lC:=d6 dt nP cS (d5 (N (N (H (G g7)))) cV)
lemma cX:Z ea U 12 lD:=d6 dx (N (H mF)) cR (d5 (O (J (H g7))) cW)
lemma cY:Z ea U 12 lH:=d6 eh (O (I mA)) cP (d5 (N (J (H g7))) cX)
lemma cZ:Z ea U 12 lO:=d6 dw nN cO (d5 (O (I (H g7))) cY)
lemma dA:Z ea U 12 lV:=d6 dr nM cM (d5 (O (N (I (H g7)))) cZ)
lemma dB:Z ea U 12 mb:=d6 dp (N (J mC)) cL (d5 (N (N (I (H g7)))) dA)
lemma dC:Z ea U 12 lL:=d6 dm nS cK (d5 (O (G (H g7))) dB)
lemma dD:Z ea U 12 lM:=d6 dh nR cJ (d5 (O (N (G (H g7)))) dC)
lemma dE:Z ea U 12 me:=d6 dq nW cH (d5 (N (N (G (H g7)))) dD)
lemma dF:Z ea U 12 [4032]:=d6 63 nO cF (d5 (O (H (H g7))) dE)
lemma dG:Z ea U 12 []:=d6 4032 nT cE (d5 (N (I mK)) dF)
lemma Hu:b9 ea 12:=c9 (q0 dG)
lemma dH:b9 66537906045 12:=c9 (Y (O (N (H (H g7)))) (a7 Hu))
lemma dJ:b9 65514495869 10:=c9 (Y (N (N (H (H g7)))) (a7 W7))
def T9:List E:=[⟨63,0xffffffffffffc0000000000000000007ffff,0x300070007000380018003000c003000700070000000000000040000008080402000071c7,0xffffffffffffc00000000000000000078e38,0x300070007000380018003000c00300070007ffffffffffffc04000000808040200078e38,0x300070007000380018003000c00300070007000000000000004000000808040200000000,gA,0,gA,0x41041040041040041041000040001001001041041000040001001040040040001041001000041000040⟩,⟨4032,0xffffffff0000000000000000000000000001fff80000,0x1c00780038003c000e001c007001c00000000000700078003c0800100101008043c788000,0xffffffff0000000000000000000000000001c3800000,0x1c00780038003c000e001c007001cffffffff000700078003c080010010100805c3808000,0x1c00780038003c000e001c007001c00000000000700078003c08001001010080400008000,gw,0,gw,0x41040001041041041041041041041041040000000040001040000041041000041001040001000041041⟩,⟨0x3f000,0x3fff0000000000000000000000000000000003fe00000000,0x1e0078003c003c000f003e007800000078007800780078003c01008204200010f840810208,0x3fff00000000000000000000000000000000030600000000,0x1e0078003c003c000f003e00783fff0078007800780078003c010082042000130640810208,0x1e0078003c003c000f003e007800000078007800780078003c010082042000100040810208,gC,0,gC,0x41041041000041041040000000041040041040000001041000040000000000040041040041040000000⟩,⟨0xfc0000,0x7ffffffc000000000000000000000000000000007fffc0000000000,0xe0038001c001c000700000000001e0038003800380038001c00201040841e1e00081020410,0x7ffffffc0000000000000000000000000000000061e1c0000000000,0xe0038001c001c0007007ffffffc1e0038003800380038001c002010408461e1c0081020410,0xe0038001c001c000700000000001e0038003800380038001c0020104084000000081020410,gN,0,gN,0x41041041041001041041041041000000000001041041041041041041041041040000001000000000000⟩,⟨0x3f000000,0xffffffffffff800000000000000000000000000000000007ffff800000000000000,0x7000c0000000000000000c0018006001c000c001c001c000600000238738202010002000020,0xffffffffffff80000000000000000000000000000000000478c7800000000000000,0x7000c000ffffffffffff8c0018006001c000c001c001c0006000002478c7a02010002000020,0x7000c0000000000000000c0018006001c000c001c001c000600000200000202010002000020,gl,0,gl,0x1041041041041001041041041041041041041041040000000040001000041000040041040001041041⟩,⟨0xfc0000000,0x7fffffff00000000000000000000000000000000000000000003fff80000000000000000000,0xe000e00078007000e003800e000f000e000e00078003c3c40800404020100040800,0x7fffffff000000000000000000000000000000000000000000003c380000000000000000000,0x7fffffffe000e00078007000e003800e000f000e000e000780003c3c0800404020100040800,0xe000e00078007000e003800e000f000e000e0007800000040800404020100040800,gm,0,gm,0x40041041041041040000041001040041041041041041000041001000001001001000000041041041001⟩,⟨0x41041041,0xffff000000000000000000000000000ffff000000007fffc03f80000000000003f8003f,0x122000000440044001100420088022004880000048804880000000388108020200803800038,0xffff000000000000000000000000000ffff000000007fffc03c00000000000000780007,0x1220ffff044004400110042008802200488ffff048804887fffc03c08108020200800780007,0x122000000440044001100420088022004880000048804880000000008108020200800000000,gT,0,gT,0x41041041041040040041041041041041041041041041000041001040001000040000000001041041041⟩,⟨0x82082082,0x7fff0000000000007fff80000000000000000000000000000003fc00003f800000000000000,0x889088908848000004501140450111008901110110804443c000007840401004081041,0x7fff0000000000007fff80000000000000000000000000000003c0000038000000000000000,0x7fff088908890884ffff80450114045011100890111011080447c0000038040401004081041,0x8890889088480000045011404501110089011101108044400000000040401004081041,gk,0,gk,0x1001041041041041001001040041001041041041040000000000000001041001040001041001040041⟩,⟨0x104104104,0xffff800000000000000ffff00000000ffff8000000000fc00000001fc000fc0,0x4401100310000000a2010802200880000011102220000008880404008c00808021c0000e00,0xffff800000000000000ffff00000000ffff800000000070000000003c0001c0,0x44011003100ffff8a2010802200880ffff11102220ffff888804040070008080203c0001c0,0x4401100310000000a201080220088000001110222000000888040400000080802000000000,gx,0,gx,0x41040041041041001040040001000041041000041040001040001001040041001001040040040041000⟩,⟨0x208208208,0xffff000000000000000000000000000ffff0000000000007f00000000000007f000,0x88422100000310814422108442110822202220000022211110880847000101004008178000,0xffff000000000000000000000000000ffff00000000000038000000000000007000,0x8842210ffff310814422108442110822202220ffff22211110880838000101004008107000,0x88422100000310814422108442110822202220000022211110880800000101004008100000,gz,0,gz,0x41041000041041041041041041041041000041000000040001040041040000001041041000001001041⟩,⟨0x410410410,0xfffc00000000000000000000000000000000007fc0000000000,0x21094422421242112084ca120002412484244424842484222211010102100061c8010202082,0xfffc00000000000000000000000000000000001e00000000000,0x21094422421242112084ca12fffe41248424442484248422221101010210001e08010202082,0x21094422421242112084ca12000241248424442484248422221101010210000008010202082,gD,0,gD,0x41041041001001041040001041000000000001001041041040041041041041040000000000000000000⟩,⟨fv,0x7fff0003fff000000000000000000000000000007f803fe00000000,0x401280448024802240090000904800090048804900490044402202020420618030620404104,0x7fff0003fff000000000000000000000000000001e000f800000000,0x401280448024802240097fff904bfff900488049004900444022020204201e000f820404104,0x401280448024802240090000904800090048804900490044402202020420000000020404104,gE,0,gE,0x41041041040041041041040000041040041040040001041001040000000000040041041041040000000⟩]
set_option maxHeartbeats 0 in
lemma Qm:T9=l3 b3 em Fx (B 4095):=by decide +kernel
noncomputable abbrev Qu:=B2 b3 em es aN bL
abbrev U0:List g8:=[⟨0,Nat.sub gi (e6 T9),T9⟩]
abbrev f5:=U0.flatMap (fun s=>m2 b3 aN bL 13 (true,s))
noncomputable abbrev j0:=Bf b3 em es aN bL 13
noncomputable abbrev j9:=Bf b3 em es aN bL 12
set_option maxHeartbeats 0 in
lemma Pz:(f5.take 1).all (j0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qa:((f5.drop 1).take 1).all (j0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qb:((f5.drop 2).take 1).all (j0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qc:((f5.drop 3).take 1).all (j0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qd:((f5.drop 4).take 3).all (j0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qe:((f5.drop 7).take 2).all (j0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qf:((f5.drop 9).take 1).all (j0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qg:((f5.drop 10).take 1).all (j0)=true:=by decide +kernel
abbrev T3:=((f5.drop 11).take 1).flatMap (m2 b3 aN bL 12)
set_option maxHeartbeats 0 in
lemma Nt:(T3.take 18).all (j9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nu:(T3.drop 18).all (j9)=true:=by decide +kernel
lemma Of:T3.all (j9)=true:=x8 Nt Nu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qh:((f5.drop 11).take 1).all (j0)=true:=v6 b3 em es aN bL 10 ((f5.drop 11).take 1) (by decide +kernel) Of
set_option maxHeartbeats 0 in
lemma Qi:((f5.drop 12).take 4).all (j0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pb:((f5.drop 16).take 1).all (j0)=true:=by decide +kernel
abbrev S6:=((f5.drop 17).take 1).flatMap (m2 b3 aN bL 12)
set_option maxHeartbeats 0 in
lemma Mm:(S6.take 19).all (j9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mn:(S6.drop 19).all (j9)=true:=by decide +kernel
lemma Nm:S6.all (j9)=true:=x8 Mm Mn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pc:((f5.drop 17).take 1).all (j0)=true:=v6 b3 em es aN bL 10 ((f5.drop 17).take 1) (by decide +kernel) Nm
abbrev M4:=((f5.drop 18).take 1).flatMap (m2 b3 aN bL 12)
set_option maxHeartbeats 0 in
lemma Mo:(M4.take 16).all (j9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mp:((M4.drop 16).take 26).all (j9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mq:(M4.drop 42).all (j9)=true:=by decide +kernel
lemma Nn:M4.all (j9)=true:=x8 Mo (j1 Mp Mq)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pd:((f5.drop 18).take 1).all (j0)=true:=v6 b3 em es aN bL 10 ((f5.drop 18).take 1) (by decide +kernel) Nn
abbrev S7:=((f5.drop 19).take 1).flatMap (m2 b3 aN bL 12)
set_option maxHeartbeats 0 in
lemma Mr:(S7.take 16).all (j9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ms:(S7.drop 16).all (j9)=true:=by decide +kernel
lemma No:S7.all (j9)=true:=x8 Mr Ms
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pe:((f5.drop 19).take 1).all (j0)=true:=v6 b3 em es aN bL 10 ((f5.drop 19).take 1) (by decide +kernel) No
set_option maxHeartbeats 0 in
lemma Pf:((f5.drop 20).take 1).all (j0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pg:((f5.drop 21).take 3).all (j0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ph:((f5.drop 24).take 1).all (j0)=true:=by decide +kernel
abbrev M5:=((f5.drop 25).take 1).flatMap (m2 b3 aN bL 12)
set_option maxHeartbeats 0 in
lemma Mt:(M5.take 6).all (j9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mu:((M5.drop 6).take 19).all (j9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mv:(M5.drop 25).all (j9)=true:=by decide +kernel
lemma Np:M5.all (j9)=true:=x8 Mt (j1 Mu Mv)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pi:((f5.drop 25).take 1).all (j0)=true:=v6 b3 em es aN bL 10 ((f5.drop 25).take 1) (by decide +kernel) Np
abbrev S8:=((f5.drop 26).take 1).flatMap (m2 b3 aN bL 12)
set_option maxHeartbeats 0 in
lemma Mw:(S8.take 33).all (j9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mx:(S8.drop 33).all (j9)=true:=by decide +kernel
lemma Nq:S8.all (j9)=true:=x8 Mw Mx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pj:((f5.drop 26).take 1).all (j0)=true:=v6 b3 em es aN bL 10 ((f5.drop 26).take 1) (by decide +kernel) Nq
abbrev S9:=((f5.drop 27).take 1).flatMap (m2 b3 aN bL 12)
set_option maxHeartbeats 0 in
lemma My:(S9.take 20).all (j9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mz:(S9.drop 20).all (j9)=true:=by decide +kernel
lemma Nr:S9.all (j9)=true:=x8 My Mz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pk:((f5.drop 27).take 1).all (j0)=true:=v6 b3 em es aN bL 10 ((f5.drop 27).take 1) (by decide +kernel) Nr
abbrev M6:=((f5.drop 28).take 1).flatMap (m2 b3 aN bL 12)
set_option maxHeartbeats 0 in
lemma Na:(M6.take 5).all (j9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nb:((M6.drop 5).take 18).all (j9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nc:(M6.drop 23).all (j9)=true:=by decide +kernel
lemma Ns:M6.all (j9)=true:=x8 Na (j1 Nb Nc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pl:((f5.drop 28).take 1).all (j0)=true:=v6 b3 em es aN bL 10 ((f5.drop 28).take 1) (by decide +kernel) Ns
set_option maxHeartbeats 0 in
lemma Pm:((f5.drop 29).take 4).all (j0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pn:((f5.drop 33).take 1).all (j0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Po:((f5.drop 34).take 1).all (j0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pp:((f5.drop 35).take 1).all (j0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pq:((f5.drop 36).take 2).all (j0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pr:((f5.drop 38).take 3).all (j0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ps:((f5.drop 41).take 11).all (j0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pt:((f5.drop 52).take 4).all (j0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pu:(f5.drop 56).all (j0)=true:=by decide +kernel
lemma Qo:f5.all (j0)=true:=x8 Pz (j1 Qa (j1 Qb (j1 Qc (j1 Qd (j1 Qe (j1 Qf (j1 Qg (j1 Qh (j1 Qi (j1 Pb (j1 Pc (j1 Pd (j1 Pe (j1 Pf (j1 Pg (j1 Ph (j1 Pi (j1 Pj (j1 Pk (j1 Pl (j1 Pm (j1 Pn (j1 Po (j1 Pp (j1 Pq (j1 Pr (j1 Ps (j1 Pt Pu))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rj:U0.all (Qu 14)=true:=Kk b3 em es aN bL 11 U0 (by decide +kernel) Qo
lemma dI:Z b3 (B 4095) 14 (B 4095):=Jr Qm (c6 mX (N (N (H (H i5))))) (F (a5 4095 A0) (F (a5 4095 z8) (F (a5 4095 I6) (F (a5 4095 I5) (F (a5 4095 B7) (F (a5 4095 Yv) (F (a5 4095 N9) (F (a5 4095 Yw) (F (a5 4095 x6) (F (a5 4095 F4) (F (a5 4095 J2) (F (a5 4095 J1) (F (a5 4095 x3) (F (a5 4095 x4) (F (a5 4095 Yy) (F (a5 4095 W6) (F (a5 4095 O0) (F (a5 4095 J3) (F (a5 4095 p8) (F (a5 4095 t9) (F (a5 4095 Yz) (F (a5 4095 B9) (F (a5 4095 I2) (F (a5 4095 Za) (F (a5 4095 C3) (F (a5 4095 I9) (F (a5 4095 Hc) (F (a5 4095 Gf) (F (a5 4095 U7) (F (a5 4095 N3) (F (a5 4095 Hd) (F (a5 4095 Hb) (F (a5 4095 Zc) (F (a5 4095 Gg) (F (a5 4095 U6) (F (a5 4095 Zd) (F (a5 4095 Hj) (F (a5 4095 Hi) (F (a5 4095 Gh) (F (a5 4095 Hk) (F (a5 4095 U8) (F (a5 4095 U9) (F (a5 4095 z9) (F (a5 4095 Ho) (F (a5 4095 W7) (F (a5 4095 Hs) (F (a5 4095 cA) (F (a5 4095 Gi) (F (a5 4095 cB) (F (a5 4095 V0) (F (a5 4095 cC) (F (a5 4095 W5) (F (a5 4095 Hf) (F (a5 4095 dH) (F (a5 4095 Hu) (F (a5 4095 dJ) b5)))))))))))))))))))))))))))))))))))))))))))))))))))))))) Rj
abbrev Ok:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oo:e7 b3 f6 es aN 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mj:(u6 aN 0 0 14 [] b3 (l3 b3 f6 [] U)).all (fun s=>Ok.any (fun m=>s.ws.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nf:b9 b3 14:=Ml Oo f9 Mj (F dX (F eG (F eH (F eI (F eJ (F eK (F Ui (F Uk (F Ul (F Um (F Uu (F Uv (F Uw (F Ux (F Vp (F Vq (F Vr (F Vs (F Vt (F Vu (F Vv (F Vw (F Vx (F Vy (F Vz (F Wa (F Wb (F Wc (F Wf (F Wg (F Wh (F Wj (F Wk (F Wl (F Wt (F Wu (F Wv (F Ww (F Wx (F Wy (F Wz (F Xa (F Yo (F Yp (F Yr (F Ys (F Yt (F Yu (F dI b5)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,T6 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(3468820813:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j2 b3 (X0 b3) (f7 w9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Oq i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f7 w9 i=0
      . exact Or.inl hx0
      . by_cases hx1:f7 w9 i=b3
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Nj Bd (Nat.le_of_not_lt h))
 have hfin:f7 (H8 C.gates w9) C.output=f6:=by
  rw [← Op,f7,Nx,List.map_map]
  congr 1;unfold w9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=R6 (nu2:=1) (Ny C.gates hF G3.1 G3.2.1 12 w9 (X0 b3) Bd Py hinv C.output hfin) hs (by rw [Jq];exact hN)
 rw [← G3.2.2] at hb
 exact Nf hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Qn (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (3468820813:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124724__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def T7:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[2,3]⟩,⟨.and,[3,10]⟩,⟨.or,[4,6]⟩,⟨.or,[5,8]⟩,⟨.or,[11,13]⟩,⟨.or,[14,15]⟩,⟨.or,[1,7]⟩,⟨.and,[12,16]⟩,⟨.or,[0,14]⟩,⟨.or,[0,18]⟩,⟨.or,[9,15]⟩,⟨.and,[20,22]⟩,⟨.or,[19,23]⟩,⟨.and,[17,21]⟩,⟨.or,[24,25]⟩],26⟩
theorem Ql:PEqualNP.MetaComplexity.FanInTwo T7:=by
 intro g hg
 simp only [T7,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124724__k15_aux
open PEqualNP.Outside.V_meta_124724__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124724__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3468820813 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3468820813 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨T7, Ql, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Qn C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
