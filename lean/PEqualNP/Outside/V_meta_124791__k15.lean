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
namespace PEqualNP.Outside.V_meta_124791__k15_aux
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def j4:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>j4 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,j4 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,j4 k (nu - 1) (insert z av))
def l6:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>l6 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,l6 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,l6 u (un - 1) (insert z av0) av)
def Dn (e:Bool) (A:Finset α) (z:α):Prop :=
 match e with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def o8 (e:Bool) (s:Finset α) (z:α) (s':Finset α):Prop:=∃ A rest:Finset α,Dn bop uop e A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i3:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (o8 bop uop false s z s'/\i3 nu zs s') \/
   (0 < nu/\o8 bop uop true s z s'/\i3 (nu - 1) zs s')
variable {bop uop goal}
theorem A7 {k e nu2:ℕ} {av:Finset α} (h:j4 bop uop goal k e av) (f:e<=nu2) :
  j4 bop uop goal k nu2 av:=by
 induction k generalizing e nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip f)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,i,z,hz,ih tail f⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem M8 {k n e nu2:ℕ} {av:Finset α} (h:j4 bop uop goal k e av)
  (i:k<=n) (f:e<=nu2):j4 bop uop goal n nu2 av:=by
 have h1:j4 bop uop goal k nu2 av:=A7 h f
 induction i with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem C5 {k nu:ℕ} {f av2:Finset α} (h:j4 bop uop goal k nu f) (e:f ⊆ av2) :
  j4 bop uop goal k nu av2:=by
 induction k generalizing nu f av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,j,z,hz,tail⟩ | ⟨i,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,e ha,b,e hb,j,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
  . exact Or.inr (Or.inr ⟨i,a,e ha,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
theorem S9 {u un:ℕ} {e j av2:Finset α}
  (h:l6 bop uop u un e j) (f:av2 ⊆ j):l6 bop uop u un e av2:=by
 induction u generalizing un e with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,k,z,hz,tail⟩ | ⟨i,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,k,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨i,a,ha,z,hz,ih tail⟩)
theorem Cm {u un m mn:ℕ} {av0 av:Finset α}
  (hr:l6 bop uop u un av0 av) (hb:j4 bop uop goal m mn av) :
  j4 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using A7 (C5 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem Bw {u un:ℕ} {e av:Finset α} (h:l6 bop uop u un e av) :
 l6 bop uop (u+1) un e av:=Or.inl h
theorem By {u un:ℕ} {e av:Finset α} (h:l6 bop uop u un e av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (j:a≠b) (hz:z ∈ bop a b) :
  l6 bop uop (u+1) un e (insert z av):=by
 induction u generalizing un e with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,j,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,i,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,i,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨f,x,hx,w,hw,ih tail⟩)
theorem Bz {u un:ℕ} {e av:Finset α} (h:l6 bop uop u un e av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  l6 bop uop (u+1) (un+1) e (insert z av):=by
 induction u generalizing un e with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have i:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [i] using ih tail⟩)
theorem Bt {u un:ℕ} {j s s':Finset α} {z:α} {h:Bool}
  (hr:l6 bop uop u un j s) (hs:o8 bop uop h s z s') :
  l6 bop uop (u+1) (un+h.toNat) j s':=by
 rcases hs with ⟨A,rest,i,_,e,rfl⟩
 have f:rest ⊆ s:=e ▸ Finset.subset_union_right
 cases h with
 | false =>
  rcases i with ⟨a,b,k,rfl,hz⟩
  have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  simpa using S9 (By hr ha hb k hz) (Finset.insert_subset_insert z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  simpa using S9 (Bz hr ha hz) (Finset.insert_subset_insert z f)
theorem Bu {e nu2:ℕ} {zs:List α} {s:Finset α}
  (h:i3 bop uop goal e zs s) (j:e<=nu2) :
  i3 bop uop goal nu2 zs s:=by
 induction zs generalizing e nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨i,f⟩ | ⟨hpos,i,f⟩⟩
  . exact ⟨s',Or.inl ⟨i,ih f j⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,i,ih f (by omega)⟩⟩
theorem Ck {k nu:ℕ} {av:Finset α} (h:j4 bop uop goal k nu av) :
  ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,i3 bop uop goal nu zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,Bu l (by omega)⟩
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
theorem Bo {nu:ℕ} {zs:List α} {s:Finset α} (h:i3 bop uop goal nu zs s) :
  j4 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,j,_,e,rfl⟩,i⟩ | ⟨k,⟨A,rest,j,_,e,rfl⟩,i⟩⟩
  . have hb:=ih i
    have f:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right)
    rcases j with ⟨a,b,l,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,e ▸ Finset.mem_union_left _ (by simp),
     b,e ▸ Finset.mem_union_left _ (by simp),l,z,hz,C5 hb f⟩)
  . have hb:=ih i
    have f:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right)
    rcases j with ⟨a,rfl,hz⟩
    exact Or.inr (Or.inr ⟨k,a,e ▸ Finset.mem_union_left _ (by simp),z,hz,C5 hb f⟩)
theorem m7 {nu:ℕ} {zs:List α} {s:Finset α} (h:i3 bop uop goal nu zs s) :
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
theorem Qh (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i3 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
theorem Qi (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i3 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
theorem T4 (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i3 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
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
def G5 (e:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop:=∃ A rest:Finset ℕ,Dn bop uop e A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def l9:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (G5 bop uop false ls s z s'/\l9 nu z zs s') \/
   (0 < nu/\G5 bop uop true ls s z s'/\l9 (nu - 1) z zs s')
variable {bop uop goal}
theorem m3 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:l9 bop uop goal nu ls zs s) :
  i3 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,f,_,hz,hs,hs'⟩,e⟩ | ⟨i,⟨A,rest,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',Or.inr ⟨i,⟨A,rest,f,hz,hs,hs'⟩,ih e⟩⟩
theorem Qn {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:l9 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  l9 bop uop goal 0 ls zs s:=by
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
lemma Ro {q p:Bool} {s0 s1 g9:Finset ℕ} {z1 z2:ℕ}
  (h1:o8 bop uop q s0 z1 s1) (h2:o8 bop uop p s1 z2 g9)
  (a1:¬ G5 bop uop p z1 s1 z2 g9) :
  (∃ s' ⊆ s0,o8 bop uop q s' z1 g9) \/
  (z2 < z1/\∃ sm,o8 bop uop p s0 z2 sm/\o8 bop uop q sm z1 g9):=by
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
def D1:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\D1 xs ys)
 | _,_=>False
lemma Qm (e:List ℕ) {xs ys:List ℕ} (h:D1 xs ys) :
  D1 (e++xs) (e++ys):=by
 induction e with
 | nil=>exact h
 | cons a e ih=>exact Or.inr ⟨rfl,ih⟩
lemma Sa:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ D1 ys xs:=by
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
def q1 (f:ℕ->ℕ->Finset ℕ) (e:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (o8 f e false s0 z sm/\q1 f e un zs sm s) \/
   (0 < un/\o8 f e true s0 z sm/\q1 f e (un - 1) zs sm s)
lemma Qz {u1 u2:ℕ} {p q:List ℕ} {s0 s1 g9:Finset ℕ}
  (h1:q1 bop uop u1 p s0 s1) (h2:q1 bop uop u2 q s1 g9) :
  q1 bop uop (u1+u2) (p++q) s0 g9:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Rp {un:ℕ} {e:Bool} {p:List ℕ} {s0 s1 g9:Finset ℕ} {z:ℕ}
  (h1:q1 bop uop un p s0 s1) (h2:o8 bop uop e s1 z g9) :
  q1 bop uop (un+e.toNat) (p++[z]) s0 g9:=by
 apply Qz h1
 cases e with
 | false=>exact ⟨g9,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨g9,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Qb {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:q1 bop uop u1 p s0 s1) (h2:i3 bop uop goal u2 q s1) :
  i3 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Qj {un:ℕ} {p:List ℕ} {f s0 s:Finset ℕ}
  (l:s0 ⊆ f) (h:q1 bop uop un p s0 s) :
  l6 bop uop p.length un f s:=by
 have go:∀ (p:List ℕ) (u e un1:ℕ) (s1 g9:Finset ℕ),
   l6 bop uop u e f s1->q1 bop uop un1 p s1 g9 ->
   l6 bop uop (u+p.length) (e+un1) f g9:=by
  intro p;induction p with
  | nil =>
   intro u e un1 s1 g9 hr i
   rcases i with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u e un1 s1 g9 hr i
   rcases i with ⟨sm,⟨k,j⟩ | ⟨hpos,k,j⟩⟩
   . have hr':=Bt hr k
     have res:=ih (u+1) e un1 sm g9 (by simpa using hr') j
     simpa [length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Bt hr k
     have res:=ih (u+1) (e+1) (un1 - 1) sm g9 (by simpa using hr') j
     have m:(e+1)+(un1 - 1)=e+un1:=by omega
     rw [m] at res;simpa [length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s l h
lemma Qd:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (h s:Finset ℕ),
  q1 bop uop un (L++[z1]) h s ->
  ∃ (i:Bool) (e:ℕ) (f:Finset ℕ),
   e+i.toNat=un/\q1 bop uop e L h f/\o8 bop uop i f z1 s:=by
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
lemma Qx {k t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (a2:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i3 bop uop goal k zs s)
  (a1:∀ ys,ys.length=t->(∃ s' ⊆ av0,i3 bop uop goal k ys s')->¬ D1 ys full_zs) :
  ∀ (o:List ℕ) (p:List ℕ) (h f:ℕ) (s:Finset ℕ),
   h+f<=k ->
   p++o=full_zs ->
   full_zs.length=t ->
   q1 bop uop h p s0 s ->
   i3 bop uop goal f o s ->
   l9 bop uop goal f (p.getLastD 0) o s:=by
 intro o;induction o with
 | nil=>intro p h f s _ _ _ _ al;exact al
 | cons z2 o ih =>
  intro p h f s hsum j x n al;have r:∀ (m:Bool) (i:ℕ) (s_next:Finset ℕ),
    m.toNat+i<=f ->
    o8 bop uop m s z2 s_next ->
    i3 bop uop goal i o s_next ->
    G5 bop uop m (p.getLastD 0) s z2 s_next /\
    l9 bop uop goal i z2 o s_next:=by
   intro m i s_next hnu2 q e;have ai:G5 bop uop m (p.getLastD 0) s z2 s_next:=by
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
      Qd prev_rev.reverse h z1 s0 s (hp ▸ n)
     rcases Ro ao q hnot with ⟨s',hs'sub,l⟩ | ⟨av,sm,ac,ab⟩
     . have ah:l6 bop uop prev_rev.reverse.length u_prev av0 s' :=
        S9 (Qj hs0 u) hs'sub
       have v:i3 bop uop goal (isU1.toNat+i) (z1::o) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨l,by simpa using e⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,l,by simpa using e⟩⟩
       have ak:j4 bop uop goal (1+o.length) (isU1.toNat+i) s':=by
        simpa [Nat.add_comm] using Bo v
       have af:j4 bop uop goal (prev_rev.reverse.length+(1+o.length)) k av0 :=
        A7 (Cm ah ak) (by omega)
       obtain ⟨zs',hzs'_le,s_w,ap,ag⟩:=Ck af;have aj:zs'.length < t:=by
        rw [<- j,hp] at x;simp only [length_append,length_cons,length_nil] at x;omega
       exact a2 zs' aj s_w ap ag
     . let ys:=prev_rev.reverse++(z2::z1::o)
       have z:i3 bop uop goal (m.toNat+(isU1.toNat+i)) (z2::z1::o) s_prev:=by
        have h1:i3 bop uop goal (isU1.toNat+i) (z1::o) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨ab,by simpa using e⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,ab,by simpa using e⟩⟩
        cases m with
        | false=>exact ⟨sm,Or.inl ⟨ac,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,ac,by simpa using h1⟩⟩
       have ae:i3 bop uop goal k ys s0 :=
        Bu (Qb u z) (by omega)
       have aa:ys.length=t:=by
        rw [<- j,hp] at x;simp only [ys,length_append,length_cons,length_nil] at x ⊢;omega
       have ar:D1 ys full_zs:=by
        have an:full_zs=prev_rev.reverse++(z1::z2::o):=by rw [<- j,hp];simp
        rw [an];exact Qm prev_rev.reverse (Or.inl av)
       exact a1 ys aa ⟨s0,hs0,ae⟩ ar
   have hreach':q1 bop uop (h+m.toNat) (p++[z2]) s0 s_next:=Rp n q;have heq':(p++[z2])++o=full_zs:=by simpa [List.append_assoc] using j
   have hlast':(p++[z2]).getLastD 0=z2:=by simp
   have htl_por:=ih (p++[z2]) (h+m.toNat) i s_next (by omega) heq' x hreach' e
   rw [hlast'] at htl_por;exact ⟨ai,htl_por⟩
  rcases al with ⟨s_next,⟨q,e⟩ | ⟨aq,q,e⟩⟩
  . obtain ⟨am,ad⟩:=r false f s_next (by simp) q e
    exact ⟨s_next,Or.inl ⟨am,ad⟩⟩
  . obtain ⟨am,ad⟩:=r true (f - 1) s_next (by simp;omega) q e
    exact ⟨s_next,Or.inr ⟨aq,am,ad⟩⟩
theorem Rs {k nu:ℕ} {j:Finset ℕ} (h:j4 bop uop goal k nu j) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ j,l9 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,p,s0,hs0,l⟩:=Ck h;have n:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ j,i3 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,l⟩
 let t:=Nat.find n
 have m:t<=k:=le_trans (Nat.find_min' n ⟨zs0,rfl,s0,hs0,l⟩) p;have i:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ j,i3 bop uop goal nu zs s:=Nat.find_spec n;have f:∀ zs,zs.length < t->∀ s ⊆ j,¬ i3 bop uop goal nu zs s:=by
  intro zs q s hs o;exact Nat.find_min n q ⟨zs,rfl,s,hs,o⟩
 obtain ⟨zs,e,⟨s,hs,o⟩,hlex_min⟩ :=
  Sa t (fun xs=>∃ s ⊆ j,i3 bop uop goal nu xs s) i
 refine ⟨zs,e ▸ m,s,hs,?_⟩;have hpor:=Qx hs f hlex_min zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ o
 simpa using hpor
end Por
section Lists
theorem To {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [<- List.take_append_drop c L,all_append,h1,h2];rfl
theorem Tz {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
theorem Bh {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 To L f c h1 h2
theorem m9 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Tz L f s c h1 h2
theorem a6 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Tq {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem L9 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Dh {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma q2 (a b:ℕ):xor a b=a^^^b:=rfl
theorem e0 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma N2 (x l:ℕ):b7 x l=(x/64^l) % 64:=by
 unfold b7;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma n2 (x:ℕ):b7 x 0=x % 64:=by rw [N2];simp
lemma n1 (x l:ℕ):b7 x (l+1)=b7 (x/64) l:=by
 rw [N2,N2,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma r7 (x y l:ℕ):b7 (x&&&y) l=b7 x l&&&b7 y l:=by
 unfold b7;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma n3 (x y l:ℕ):b7 (x|||y) l=b7 x l|||b7 y l:=by
 unfold b7;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma T0:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b7 x l+b7 y l < 64) ->
  x+y < 64^L/\∀ l < L,b7 (x+y) l=b7 x l+b7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:x % 64+y % 64 < 64:=by simpa [n2] using e 0 (Nat.zero_lt_succ L)
  have f:∀ l < L,b7 (x/64) l+b7 (y/64) l < 64:=fun l hl=>by
   simpa [n1] using e (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [n2,n2,n2,i]
    | succ l=>rw [n1,n1,n1,j];exact h l (Nat.lt_of_succ_lt_succ hl)
lemma k4:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b7 y l<=b7 x l) ->
  x - y < 64^L/\∀ l < L,b7 (x - y) l=b7 x l - b7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have p:x=0:=by simp at hx;omega
  have o:y=0:=by simp at hy;omega
  subst p o;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy n;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:y % 64<=x % 64:=by simpa [n2] using n 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,b7 (y/64) l<=b7 (x/64) l:=fun l hl=>by
   simpa [n1] using n (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have hge_div:y/64<=x/64:=by
   by_contra m
   have q:x/64 < y/64:=Nat.lt_of_not_le m
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b7 b l<=b7 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64<=a % 64:=by simpa [n2] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [n1] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [n2,n2,n2,i]
  | succ l=>rw [n1,n1,n1,j];exact f l (Nat.lt_of_succ_lt_succ hl)
def f0:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f0 L
def j6 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j6 K rest
lemma r5:∀ (L x:ℕ),x < 64^L ->
  (x&&&f0 L=f0 L<->∀ l < L,32<=b7 x l):=by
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
    | zero=>rw [n2];exact h0
    | succ l=>rw [n1];exact k l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [n2] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [n1] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma M2 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  j6 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b7 (j6 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j6],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=h p (by simp)
  obtain ⟨hlt,e⟩:=ih (fun q hq=>h q (List.mem_cons_of_mem _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold j6;refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [n2];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [n1];have f:((32+K - p.2)+64*j6 K rest)/64=j6 K rest:=by omega
     rw [f];simpa [List.getD_cons_succ] using e l (Nat.lt_of_succ_lt_succ hl)
lemma r4 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma W1 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma N5 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Se {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Rh {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Rr {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Sf {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Sm {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma q4 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def m1:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*m1 n
lemma U0 (L:ℕ):m1 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold m1;rw [Nat.pow_succ,Nat.mul_comm];omega
lemma F8 (L l:ℕ) (hl:l < L):b7 (m1 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold m1
  cases l with
  | zero=>rw [n2];omega
  | succ l =>
   rw [n1];have e:(1+64*m1 L)/64=m1 L:=by omega
   rw [e];exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma Qc (L:ℕ):f0 L=32*m1 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f0 m1;rw [ih];omega
lemma Rj (L:ℕ):shiftRight (f0 L) 5=m1 L:=by
 change (f0 L)>>>5=m1 L;rw [Nat.shiftRight_eq_div_pow,Qc];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma G9 (x y l:ℕ):b7 (x^^^y) l=b7 x l^^^b7 y l:=by
 unfold b7;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Cr {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Cd:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b7 x l=b7 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:x % 64=y % 64:=by simpa [n2] using e 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [n1] using e (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Sn {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Sv {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma U3 (a b:ℕ):a<=a|||b:=by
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
lemma T9 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact U3 (a&&&b) a
lemma Ce (a b:ℕ):a&&&b<=b:=by
 rw [Nat.and_comm];exact T9 b a
end BitPacked
section MaskOps
def e5 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f4 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def j0 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Dd (M a b:ℕ):e5 M a b=e5 M b a:=by
 simp [e5,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma q0 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma q7 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma G6 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma x9 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Ca {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:j0 M' av (a&&&M')) (hb:j0 M' av (b&&&M'))
  (hz:z ∈ e5 M a b) :
  j0 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e5 M' a' b'):=by
 simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [q0] at h0 h1 ⊢
       rcases ha with ha0 | j | f
       . simp [ha0] at h0
       . left;rw [j,Nat.and_comm,q0];simpa [Nat.and_self] using hb
       . rcases hb with i | h | e
         . simp [i] at h0
         . left;rw [h,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [q7] at h0 h1 ⊢
       rcases ha with ha0 | j | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [j,Nat.or_comm,x9 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with i | h | e
         . left;rw [i,Nat.or_zero];exact Or.inr (Or.inr f)
         . rw [h,x9 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Cb {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:j0 M' av (a&&&M')) (hz:z ∈ f4 M a) :
  j0 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ f4 M' a'):=by
 simp only [f4,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [G6 e]
 rcases ha with ha0 | h | f
 . left;right;left;simp [ha0]
 . left;left;simp [h]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',f,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def f2 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma r6 (M' w:ℕ):f2 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold f2;simp
theorem Bm {M M' target:ℕ} (v:M'&&&M=M')
  (ad:target&&&M'≠0) (ac:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   i3 (e5 M) (f4 M) target nu zs s ->
   (∀ w ∈ s,j0 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>f2 M' w=true)).card<=zs.length /\
    j4 (e5 M') (f4 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av y i;change s={target} at y;subst y;have af:f2 M' target=false:=by
   cases h:f2 M' target
   . rfl
   . rcases (r6 M' target).mp h with h0 | h1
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
    have f:∀ w ∈ rest,j0 M' av (w&&&M'):=fun w hw =>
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
     intro k n;rw [r6] at k n ⊢;simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [q0]
       rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [q7]
       rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases q:f2 M' a=true\/f2 M' b=true\/f2 M' z=true
    . have j:j0 M' av (z&&&M'):=by
       rcases q with k | n | hfz
       . rcases (r6 M' a).mp k with h0 | h1
         . simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [q0,h0];left;simp
           . rw [q7,h0,Nat.zero_or];exact hb_inv
         . simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [q0,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [q7,h1,Nat.or_comm,x9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r6 M' b).mp n with h0 | h1
         . simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [q0,h0];left;simp
           . rw [q7,h0,Nat.or_zero];exact ha_inv
         . simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [q0,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [q7,h1,x9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r6 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,j0 M' av (w&&&M'):=fun w hw =>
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
      rcases Ca av ha_inv hb_inv hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,j0 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) av r hinv';exact ⟨m',by simp only [length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,j0 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) (insert (z&&&M') av) r hinv';exact ⟨m'+1,by simp only [length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have a1:z ∉ rest:=fun hm=>t (hs ▸ Finset.mem_union_right _ hm)
    have f:∀ w ∈ rest,j0 M' av (w&&&M'):=fun w hw =>
     i w (hs ▸ Finset.mem_union_right _ hw)
    have o:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=i a o;have aa:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1);have l:f2 M' z=f2 M' a:=by
     rw [aa,Bool.eq_iff_iff,r6,r6,G6 v];constructor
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
    . have j:j0 M' av (z&&&M'):=by
       rcases (r6 M' z).mp (l ▸ k) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,j0 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av r hinv';exact ⟨m',by simp only [length_cons];omega,A7 hb' (by omega)⟩
    . rcases Cb v av ha_inv hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,j0 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av r hinv';exact ⟨m',by simp only [length_cons];omega,A7 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z rest,j0 M' (insert (z&&&M') av) (w&&&M'):=by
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
def u7:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*u7 l
theorem V7 (l:List Bool) (i:ℕ):(u7 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [u7]
 | cons b l ih =>
  cases i with
  | zero=>simp only [u7,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,<- ih i]
   congr 1;simp only [u7];cases b
   . simp
   . simp;omega
lemma O0 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [Bool.not_false,beq_iff_eq];apply Nat.eq_of_testBit_eq;intro k
   rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [Bool.not_true,beq_eq_false_iff_ne];intro h0
   have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def p5 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) pairs
def p4 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) pairs
lemma Wa (pairs:List (ℕ×ℕ)) (w:ℕ):p5 pairs w=u7 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (p5 tl w))) (Nat.mul 2 (p5 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw [O0,ih,List.map_cons,u7];cases w.testBit pq.1 <;> simp
lemma Vz (pairs:List (ℕ×ℕ)) (w:ℕ):p4 pairs w=u7 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (p4 tl w))) (Nat.mul 2 (p4 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw [O0,ih,List.map_cons,u7];cases w.testBit pq.2 <;> simp
lemma Cp {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma q6 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p5 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [Wa,V7,Cp]
lemma q5 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p4 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [Vz,V7,Cp]
lemma Uh (pairs:List (ℕ×ℕ)) (a b:ℕ):p5 pairs (a&&&b)=p5 pairs a&&&p5 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,q6,q6,q6];split_ifs <;> simp
lemma Uo (pairs:List (ℕ×ℕ)) (a b:ℕ):p5 pairs (a|||b)=p5 pairs a|||p5 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,q6,q6,q6];split_ifs <;> simp
lemma Uf (pairs:List (ℕ×ℕ)) (a b:ℕ):p4 pairs (a&&&b)=p4 pairs a&&&p4 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,q5,q5,q5];split_ifs <;> simp
lemma Un (pairs:List (ℕ×ℕ)) (a b:ℕ):p4 pairs (a|||b)=p4 pairs a|||p4 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,q5,q5,q5];split_ifs <;> simp
lemma Ui {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  p5 pairs (M^^^a)=(2^pairs.length - 1)^^^p5 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,q6,q6]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Ug {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  p4 pairs (M^^^a)=(2^pairs.length - 1)^^^p4 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,q5,q5]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def H1 (M target:ℕ) (e:List ℕ):List (ℕ×ℕ):=(e.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p=>(e.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def V8 (pq:ℕ×ℕ):Bool:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def r0 (M target:ℕ) (e:List ℕ):List (ℕ×ℕ) :=
 let pos:=e.filter fun b=>M.testBit b&&target.testBit b
 let neg:=e.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>V8 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!V8 (p,q)).map fun q=>(p,q))
lemma T8 (M target:ℕ) (e:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ r0 M target e<->pq ∈ H1 M target e:=by
 simp only [r0,H1,mem_append,List.mem_flatMap,mem_map,List.mem_filter];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:V8 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma U9 (M target:ℕ) (e:List ℕ) :
  ∀ pq ∈ r0 M target e,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq f;rw [T8] at f;simp only [H1,List.mem_flatMap,mem_map,List.mem_filter,and_eq_true,Bool.not_eq_true'] at f
 rcases f with ⟨p,⟨_,k,i⟩,q,⟨_,j,h⟩,rfl⟩
 exact ⟨k,i,j,h⟩
end Encoding
structure J where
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
 ws:List J
 deriving DecidableEq
inductive m2 where
 | nil:m2
 | cons:J->ℕ->m2->m2
inductive e2 where
 | nil:e2
 | cons:J->ℕ->ℕ->e2->e2
inductive d7 where
 | nil:d7
 | cons:J->Bool->ℕ->d7->d7
section FastEval
def e9 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def L5 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
theorem c0 (n:ℕ) (f:ℕ->Bool):e9 n f=f n:=rfl
theorem z4 {α:Type} (n:ℕ) (f:ℕ->α):L5 n f=f n:=rfl
theorem d8 (x y:Bool):Bool.rec y true x=(x||y):=by cases x <;> rfl
lemma n5 (x y:Bool):(if x=true then true else y)=(x||y):=by cases x <;> rfl
lemma f7 {c t:Bool} (h:Bool.rec false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma g1 {c t:Bool} (hc:c=true) (ht:t=true) :
 Bool.rec false t c=true:=by rw [hc];exact ht
def h8 (ls a b s:ℕ):Bool:=Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def z3 (ls a s:ℕ):Bool:=Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
theorem Uj (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):h8 ls a b s=true:=by
 unfold h8;simp only [e0]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Tu (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):z3 ls a s=true:=by
 unfold z3;simp only [e0]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem m8 (ls a b s:ℕ):h8 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold h8;simp only [e0]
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
def e3 (d:Bool) (w:J):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def c7 (d:Bool) (ws:List J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e3 d w) ih) ws
theorem y6 (d:Bool):c7 d []=0:=rfl
theorem m4 (d:Bool) (w:J) (ws:List J):c7 d (w::ws)=(e3 d w)|||c7 d ws:=rfl
theorem y0 (d:Bool) (l1 l2:List J):c7 d (l1++l2)=c7 d l1|||c7 d l2:=by
 induction l1 with
 | nil=>simp [y6]
 | cons x xs ih=>simp [m4,ih,Nat.or_assoc]
theorem U5 (d:Bool) (l:List J):c7 d l.reverse=c7 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [List.reverse_cons,y0,ih,m4,m4,y6,Nat.or_zero,Nat.or_comm]
theorem k8 (d:Bool) (ws:List J) (r:ℕ) :
  (c7 d ws).testBit r=ws.any (fun w=>(e3 d w).testBit r):=by
 induction ws with
 | nil=>simp [y6]
 | cons w ws ih=>simp [m4,ih]
def b3 (ws:List J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def b5 (ws:List J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def D4 (d:Bool):List J->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=D4 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,g9::_=>lor (e3 d w2) g9::rest
  | _,[]=>[0]
theorem Sz (d:Bool):∀ ws:List J,
  D4 d ws=match ws with | []=>[] | _::tl=>c7 d tl::D4 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold D4
   simp only [ih];rfl
theorem l5 (ws:List J):b3 ws=c7 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b3 ws)=lor w.s0 (c7 false ws);rw [ih]
theorem k3 (ws:List J):b5 ws=c7 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (b5 ws)=lor w.s1 (c7 true ws);rw [ih]
def p3:List J->m2
 | []=>.nil
 | w::tl=>.cons w (b3 tl) (p3 tl)
def e4:List J->e2
 | []=>.nil
 | w::tl=>.cons w (b5 tl) (b3 tl) (e4 tl)
noncomputable def D0 (l:m2):List J:=m2.rec (motive:=fun _=>List J) [] (fun w _ _ ih=>w::ih) l
noncomputable def i7 (l:e2):List J:=e2.rec (motive:=fun _=>List J) [] (fun w _ _ _ ih=>w::ih) l
theorem T7 (ws:List J):D0 (p3 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::D0 (p3 tl)=w::tl;rw [ih]
theorem j8 (ws:List J):i7 (e4 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::i7 (e4 tl)=w::tl;rw [ih]
def W7 (ws:List J) (k:ℕ->e2->Bool):Bool:=List.rec (motive:=fun _=>(ℕ->ℕ->e2->Bool)->Bool) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun suf0 suf1 tl=>let nsuf0:=lor w.s0 suf0;let nsuf1:=lor w.s1 suf1;k nsuf0 nsuf1 (.cons w suf1 suf0 tl)) ws (fun suf0 _ l2=>k suf0 l2)
theorem Dg (ws:List J) (k:ℕ->e2->Bool) :
  W7 ws k=k (b3 ws) (e4 ws):=by
 have go:∀ (l:List J) (k2:ℕ->ℕ->e2->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->e2->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let f:=lor w.s0 suf0;
      let e:=lor w.s1 suf1;
       k f e (.cons w suf1 suf0 tl))
    l k2=k2 (b3 l) (b5 l) (e4 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [c0];rfl
 exact go ws (fun suf0 _ l2=>k suf0 l2)
def f3 (pz e:ℕ):List J->d7
 | []=>.nil
 | w::tl=>.cons w (beq (land (sub pz w.c) e) e) (b5 tl) (f3 pz e tl)
noncomputable def m5 (l:d7):List J:=d7.rec (motive:=fun _=>List J) [] (fun w _ _ _ ih=>w::ih) l
theorem n0 (pz e:ℕ) (ws:List J):m5 (f3 pz e ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::m5 (f3 pz e tl)=w::tl;rw [ih]
def Dm (pz e:ℕ) (ws:List J) (k:ℕ->d7->Bool):Bool:=List.rec (motive:=fun _=>(ℕ->ℕ->d7->Bool)->Bool) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun suf0 suf1 tl=>let nsuf0:=lor w.s0 suf0;let nsuf1:=lor w.s1 suf1;Bool.rec (k nsuf0 nsuf1 (.cons w false suf1 tl)) (k nsuf0 nsuf1 (.cons w true suf1 tl)) (beq (land (sub pz w.c) e) e)) ws (fun suf0 _ l1k=>k suf0 l1k)
theorem Dc (pz e:ℕ) (ws:List J) (k:ℕ->d7->Bool) :
  Dm pz e ws k=k (b3 ws) (f3 pz e ws):=by
 have go:∀ (l:List J) (k2:ℕ->ℕ->d7->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->d7->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let i:=lor w.s0 suf0;
      let f:=lor w.s1 suf1;
      Bool.rec
       (k i f (.cons w false suf1 tl))
       (k i f (.cons w true suf1 tl))
       (beq (land (sub pz w.c) e) e))
    l k2=k2 (b3 l) (b5 l) (f3 pz e l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih]
   cases h:beq (land (sub pz w.c) e) e <;> simp only [f3,b3,b5,h]
 exact go ws (fun suf0 _ l1k=>k suf0 l1k)
def N9 (ws:List J) (k:ℕ->m2->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->m2->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun suf0 tl=>let ns:=lor w.s0 suf0;k ns (.cons w suf0 tl))
  ws k
theorem N6 (ws:List J):∀ k,N9 ws k=k (b3 ws) (p3 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change N9 tl _=_;rw [ih];simp only [c0];rfl
def f6:List J->ℕ
 | []=>0
 | w::tl=>w.s1|||f6 tl
def g3:List J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f6 tl)|||g3 tl
lemma M9 (l1 l2:List J):f6 (l1++l2)=f6 l1|||f6 l2:=by
 induction l1 with
 | nil=>simp [f6]
 | cons w tl ih=>simp [f6,ih,Nat.or_assoc]
lemma V5 (l1 l2:List J):g3 (l1++l2)=(f6 l1&&&f6 l2)|||g3 l1|||g3 l2:=by
 induction l1 with
 | nil=>simp [f6,g3]
 | cons w tl ih =>
  simp only [List.cons_append,g3,f6,M9,ih];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases w.s1.testBit r <;> cases (f6 tl).testBit r <;> cases (f6 l2).testBit r <;> cases (g3 tl).testBit r <;> cases (g3 l2).testBit r <;> rfl
lemma V1 (l:List J):f6 l.reverse=f6 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,M9,ih];simp [f6,Nat.or_comm]
lemma Cv (l:List J):g3 l.reverse=g3 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [List.reverse_cons,V5,V1,ih];simp only [f6,g3,Nat.or_zero,Nat.and_zero];rw [Nat.and_comm,Nat.or_comm]
lemma Cw (ws:List J) (r:ℕ) :
  (f6 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f6]
 | cons w tl ih=>simp [f6,ih]
lemma M0 (ws:List J) (r:ℕ) :
  (g3 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [g3,Nat.testBit_lor,Nat.testBit_land,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h
  rcases mem_cons.mp f with rfl | hw1' <;> rcases mem_cons.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw [Cw,List.any_eq_true];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw [Cw,List.any_eq_true];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def u8 (ws:List J) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=List.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma A8 (ws:List J):∀ s d k,
  u8 ws s d k=k (s|||f6 ws) (d|||(s&&&f6 ws)|||g3 ws):=by
 induction ws with
 | nil=>intro s d k;simp [u8,f6,g3]
 | cons w tl ih =>
  intro s d k;change u8 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw [ih]
  congr 1
  . simp only [f6,i0,Nat.or_assoc]
  . simp only [f6,g3,i0,h9]
    apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f6 tl).testBit r <;> cases (g3 tl).testBit r <;> rfl
noncomputable def De (ws:e2) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=e2.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Sp (ws:e2):∀ s d k,De ws s d k=u8 (i7 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def D3 (e:ℕ) (w:J):Bool:=beq (land e w.s0) 0||beq (land e w.a0) 0
def w7 (e:ℕ) (w:J):ℕ:=if beq (land e w.s0) 0 then (if beq (land e w.a0) 0 then w.s1 else w.a0) else w.s0
def m6 (e:ℕ):List J->ℕ
 | []=>0
 | w::tl=>w7 e w|||m6 e tl
lemma U1 (e:ℕ) (l1 l2:List J) :
  m6 e (l1++l2)=m6 e l1|||m6 e l2:=by
 induction l1 with
 | nil=>simp [m6]
 | cons w tl ih=>simp [m6,ih,Nat.or_assoc]
lemma Cj (e:ℕ) (l:List J):m6 e l.reverse=m6 e l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,U1,ih];simp [m6,Nat.or_comm]
lemma Rv (e:ℕ) (ws:List J) (r:ℕ) :
  (m6 e ws).testBit r=ws.any (fun w=>(w7 e w).testBit r):=by
 induction ws with
 | nil=>simp [m6]
 | cons w tl ih=>simp [m6,ih]
def n4 (e:ℕ) (ws:List J) (f:ℕ) (k:ℕ->Bool):Bool:=List.rec (motive:=fun _=>ℕ->Bool) k (fun w _ ih f=>Bool.rec (Bool.rec false (ih (lor f w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor f w.a0)) (ih (lor f w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws f
lemma V3 (e:ℕ) (ws:List J):∀ f k,
  n4 e ws f k=(ws.all (D3 e)&&k (f|||m6 e ws)):=by
 induction ws with
 | nil=>intro f k;simp [n4,m6]
 | cons w tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (n4 e tl (lor f w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (n4 e tl (lor f w.a0) k) (n4 e tl (lor f w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [e0,ih,all_cons,D3,w7,m6,i0,Nat.or_assoc]
  cases beq (land e w.s0) 0 <;> cases beq (land e w.a0) 0 <;> simp
noncomputable def H5 (e:ℕ) (ws:e2) (f:ℕ) (k:ℕ->Bool):Bool:=e2.rec (motive:=fun _=>ℕ->Bool) k (fun w _ _ _ ih f=>Bool.rec (Bool.rec false (ih (lor f w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor f w.a0)) (ih (lor f w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws f
lemma So (e:ℕ) (ws:e2):∀ f k,H5 e ws f k=n4 e (i7 ws) f k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (H5 e tl (lor f w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (H5 e tl (lor f w.a0) k) (H5 e tl (lor f w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [ih];rfl
def p0 (e:ℕ) (ws:List J):Bool:=u8 ws 0 0 fun _ d=>let once:=xor e d;n4 once ws 0 fun cov=>beq cov e
lemma V4 (e:ℕ) (ws:List J) :
  p0 e ws=(ws.all (D3 (e^^^g3 ws))&&beq (m6 (e^^^g3 ws) ws) e):=by
 unfold p0;rw [A8,V3];simp [q2]
noncomputable def M5 (l i h f:ℕ) (j k:List J) (e:e2):Bool :=
 u8 j h 0 fun s1 d1 =>
 u8 k s1 d1 fun g9 d2 =>
 De e g9 d2 fun _ d3 =>
  let once:=xor l d3;
   let go (cov0:ℕ):Bool :=
    n4 once j cov0 fun c1 =>
    n4 once k c1 fun c2 =>
    H5 once e c2 fun c3=>beq c3 l
   Bool.rec
    (Bool.rec false (go i) (beq (land once f) 0))
    (Bool.rec (go f) (go h) (beq (land once f) 0))
    (beq (land once i) 0)
def z5 (f e j k h i:ℕ):Bool:=let o0:=lor e j;Bool.rec (Bool.rec (let o1:=lor e k;Bool.rec (beq (lor o1 i) f) true (beq (lor o1 h) f)) true (beq (lor o0 i) f)) true (beq (lor o0 h) f)
def g8 (f h e:List J):List J:=f.reverse++(h.reverse++e)
lemma M1 (i:ℕ) (nw:J) (f h:List J) (e:e2) :
  M5 i nw.s0 nw.s1 nw.a0 f h e =
   p0 i (nw::g8 f h (i7 e)):=by
 unfold M5;rw [A8,A8,Sp,A8,V4];have j :
   ((((0|||(nw.s1&&&f6 f)|||g3 f) |||
    ((nw.s1|||f6 f)&&&f6 h)|||g3 h) |||
    (((nw.s1|||f6 f)|||f6 h)&&&f6 (i7 e))|||g3 (i7 e))) =
   g3 (nw::g8 f h (i7 e)):=by
  simp only [g8,g3,f6,V5,M9,Cv,V1,h9,i0];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land,Nat.zero_testBit]
  cases nw.s1.testBit r <;> cases (f6 f).testBit r <;> cases (g3 f).testBit r <;>
  cases (f6 h).testBit r <;> cases (g3 h).testBit r <;>
  cases (f6 (i7 e)).testBit r <;> cases (g3 (i7 e)).testBit r <;> rfl
 rw [show xor i _=i^^^g3 (nw::g8 f h (i7 e)) from congrArg (i^^^·) j]
 set once:=i^^^g3 (nw::g8 f h (i7 e))
 simp only [e0,So,V3,g8,all_cons,all_append,all_reverse,
  D3,w7,m6,U1,Cj,i0,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 simp [Nat.or_assoc]
noncomputable def Cz (ws:d7) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=d7.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Sh (ws:d7):∀ s d k,Cz ws s d k=u8 (m5 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
noncomputable def B0 (e:ℕ) (ws:d7) (f:ℕ) (k:ℕ->Bool):Bool:=d7.rec (motive:=fun _=>ℕ->Bool) k (fun w _ _ _ ih f=>Bool.rec (Bool.rec false (ih (lor f w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor f w.a0)) (ih (lor f w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws f
lemma Sg (e:ℕ) (ws:d7):∀ f k,B0 e ws f k=n4 e (m5 ws) f k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (B0 e tl (lor f w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (B0 e tl (lor f w.a0) k) (B0 e tl (lor f w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [ih];rfl
noncomputable def L7 (j m k l:ℕ) (e:J) (h i:List J) (f:d7):Bool :=
 u8 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 u8 i s1 d1 fun g9 d2 =>
 Cz f g9 d2 fun _ d3 =>
 let once:=xor j d3;
  let go (cov0:ℕ):Bool :=
   Bool.rec
    (Bool.rec false
     (n4 once h (lor cov0 e.s0) fun c1 =>
      n4 once i c1 fun c2 =>
      B0 once f c2 fun c3=>beq c3 j)
     (beq (land once e.a0) 0))
    (Bool.rec
     (n4 once h (lor cov0 e.a0) fun c1 =>
      n4 once i c1 fun c2 =>
      B0 once f c2 fun c3=>beq c3 j)
     (n4 once h (lor cov0 e.s1) fun c1 =>
      n4 once i c1 fun c2 =>
      B0 once f c2 fun c3=>beq c3 j)
     (beq (land once e.a0) 0))
    (beq (land once e.s0) 0)
  Bool.rec
   (Bool.rec false (go m) (beq (land once l) 0))
   (Bool.rec (go l) (go k) (beq (land once l) 0))
   (beq (land once m) 0)
lemma x7 (j:ℕ) (nw e:J) (h i:List J) (f:d7) :
  L7 j nw.s0 nw.s1 nw.a0 e h i f =
   p0 j (nw::e::g8 h i (m5 f)):=by
 unfold L7;rw [A8,A8,Sh,A8,V4];have k :
   ((((land nw.s1 e.s1|||(lor nw.s1 e.s1&&&f6 h)|||g3 h) |||
    ((lor nw.s1 e.s1|||f6 h)&&&f6 i)|||g3 i) |||
    (((lor nw.s1 e.s1|||f6 h)|||f6 i)&&&f6 (m5 f))|||g3 (m5 f))) =
   g3 (nw::e::g8 h i (m5 f)):=by
  simp only [g8,g3,f6,V5,M9,Cv,V1,h9,i0];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f6 h).testBit r <;>
  cases (g3 h).testBit r <;> cases (f6 i).testBit r <;> cases (g3 i).testBit r <;>
  cases (f6 (m5 f)).testBit r <;> cases (g3 (m5 f)).testBit r <;> rfl
 rw [show xor j _=j^^^g3 (nw::e::g8 h i (m5 f)) from congrArg (j^^^·) k]
 set once:=j^^^g3 (nw::e::g8 h i (m5 f))
 simp only [e0,Sg,V3,g8,all_cons,all_append,all_reverse,
  D3,w7,m6,U1,Cj,i0,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 cases beq (land once e.s0) 0 <;> cases beq (land once e.a0) 0 <;>
 simp [Nat.or_assoc]
def B5 (z:ℕ) (ws:List J):Bool:=List.rec (motive:=fun _=>Bool) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
theorem Up (z:ℕ) (ws:List J):B5 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (B5 z xs) true (beq z x.tt)=_;rw [e0,ih,List.map_cons,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def q8 (e z:ℕ) (ws:List J):Bool:=Bool.rec (Bool.rec (Bool.rec true false (B5 z ws)) false (beq z e)) false (beq z 0)
def k9 (z:ℕ) (ws:List J):Bool:=Bool.rec (Bool.rec true false (B5 z ws)) false (beq z 0)
def l3 (e z:ℕ) (ws:List J):Bool:=Bool.rec (Bool.rec true false (B5 z ws)) false (beq z e)
theorem Cq {e z:ℕ} {ws:List J} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map J.tt) :
  q8 e z ws=true:=by
 unfold q8;simp only [e0,Up];have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:beq z e=false:=by
  cases h:beq z e
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map J.tt).contains z=false:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,false_eq_true,↓reduceIte]
theorem Qk {e z:ℕ} {ws:List J} (h:q8 e z ws=true) :
  k9 z ws=true:=by
 unfold q8 at h;unfold k9;simp only [e0] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:B5 z ws <;> simp_all
theorem Qt {e z:ℕ} {ws:List J} (h:q8 e z ws=true) :
  l3 e z ws=true:=by
 unfold q8 at h;unfold l3;simp only [e0] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:B5 z ws <;> simp_all
def e8 (xs e:List J) (k:List J->Bool):Bool:=List.rec (motive:=fun _=>List J->Bool) (fun e=>k e) (fun x _ ih e=>ih (x::e)) xs e
theorem j5 (xs:List J):∀ e k,e8 xs e k=k (xs.reverse++e):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro e k;change e8 xs (x::e) k=_;rw [ih];simp
def r9 (target:ℕ) (ws:List J):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (beq a.tt target) (fun _ _ _=>false) t) ws
theorem Da (target:ℕ) (ws:List J):r9 target ws=(ws.map J.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [r9];rfl
  | cons _ _=>simp [r9]
def s3 (nb:Bool) (target e:ℕ) (ws:List J):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt target)) (fun b t2 _=>List.rec (motive:=fun _=>Bool) (Bool.rec (beq (lor a.tt b.tt) target) true (beq (land a.tt b.tt) target)) (fun _ _ _=>false) t2) t) ws
def w8 (nb:Bool) (f target e:ℕ) (ws:List J):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt target)) (fun b t2 _=>List.rec (motive:=fun _=>Bool) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) target) true (beq (land a.tt nbw) target)) true (beq (lor na b.tt) target)) true (beq (land na b.tt) target)) true (beq aob e)) true (beq ab e)) nb) true (beq aob target)) true (beq ab target)) true (beq b.tt target)) true (beq a.tt target)) (fun c t3 _=>List.rec (motive:=fun _=>Bool) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) target) true (beq (lor (land b.tt c.tt) a.tt) target)) true (beq (land (lor a.tt c.tt) b.tt) target)) true (beq (lor (land a.tt c.tt) b.tt) target)) true (beq (land aob c.tt) target)) true (beq (lor ab c.tt) target)) true (beq (lor aob c.tt) target)) true (beq (land ab c.tt) target)) true (beq c.tt target)) true (beq b.tt target)) true (beq a.tt target)) (fun _ _ _=>false) t3) t2) t) ws
def g4 (ws:List J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
theorem u3 (ws:List J):g4 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g4 _+1=_+1;rw [ih]
def i4 (e tt i j h f l:ℕ) (a b:J) (k:J->Bool):Bool:=Nat.rec (motive:=fun _=>Bool) false (fun tt _=>Nat.rec (motive:=fun _=>Bool) false (fun i _=>Nat.rec (motive:=fun _=>Bool) false (fun j _=>Nat.rec (motive:=fun _=>Bool) false (fun h _=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>Nat.rec (motive:=fun _=>Bool) false (fun l _=>Nat.rec (motive:=fun _=>Bool) false (fun x _=>Nat.rec (motive:=fun _=>Bool) false (fun y _=>Nat.rec (motive:=fun _=>Bool) false (fun zc _=>Nat.rec (motive:=fun _=>Bool) false (fun znc _=>k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩) (add (xor e zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add l 1)) (add f 1)) (add h 1)) (add j 1)) (add i 1)) (add tt 1)
def i5 (e tt i j h f l:ℕ) (a b:J) (k:J->Bool):Bool:=Nat.rec (motive:=fun _=>Bool) false (fun tt _=>Nat.rec (motive:=fun _=>Bool) false (fun i _=>Nat.rec (motive:=fun _=>Bool) false (fun j _=>Nat.rec (motive:=fun _=>Bool) false (fun h _=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>Nat.rec (motive:=fun _=>Bool) false (fun l _=>Nat.rec (motive:=fun _=>Bool) false (fun x _=>Nat.rec (motive:=fun _=>Bool) false (fun y _=>Nat.rec (motive:=fun _=>Bool) false (fun zc _=>Nat.rec (motive:=fun _=>Bool) false (fun znc _=>k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩) (add (xor e zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add l 1)) (add f 1)) (add h 1)) (add j 1)) (add i 1)) (add tt 1)
def W2 (j k e ls pz:ℕ) (f:Bool) (h:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (l i:List J):Bool :=
 let tt:=xor j a.tt;
 Bool.rec false
  (let pz0:=sub pz a.c;
   Bool.rec false
    (Bool.rec false
     (let baseZ0:=lor (lor (b3 l) (b3 i)) a.a0;
      Nat.rec (motive:=fun _=>Bool) false (fun tt _ =>
      Nat.rec (motive:=fun _=>Bool) false (fun zlo _ =>
      Nat.rec (motive:=fun _=>Bool) false (fun zhi _ =>
       e8 l i fun r =>
        let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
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
     (q8 j tt ws))
    (beq (land pz0 e) e))
  (z3 ls a.tt tt)
def B2 (j k i f ls pz:ℕ) (e:Bool) (h:ℕ->ℕ->List J->Bool) (ws:List J):List J->List J->Bool:=fun rem pre=>List.rec (motive:=fun _=>List J->Bool) (fun _=>false) (fun a post ih pre=>Bool.rec (ih (a::pre)) true (Bool.rec false (W2 j k i ls pz e h ws a pre post) (beq (lor f a.s1) k))) rem pre
noncomputable def G4 (o f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (l h:ℕ) (k n:List J) (i:m2) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;Bool.rec false (Bool.rec false (let za0:=xor zs1 zs0;i4 e tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 n (D0 i) fun m=>e8 k m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pz0 _=>j nw.tt pz0 (nw::r)) (add pz0 1)) (k9 tt ws)) (beq (lor (lor l h) zs0) o)) (beq (land pz0 f) f)
noncomputable def G7 (k p f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (n h:ℕ) (l o:List J) (i:m2) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;Bool.rec false (Bool.rec false (let za0:=xor zs1 zs0;i5 e tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 o (D0 i) fun m=>e8 l m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pz0 _=>j nw.tt pz0 (nw::r)) (add pz0 1)) (l3 k tt ws)) (beq (lor (lor n h) zs0) p)) (beq (land pz0 f) f)
noncomputable def G8 (k l h e ls pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (m:m2) (i:List J) (f:ℕ):Bool :=
 m2.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ rest ih i f =>
   Bool.rec (ih (a::i) (lor f a.s0)) true (m2.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 post ih2 mid pm0 =>
      Bool.rec (Bool.rec (ih2 (b::mid) (lor pm0 b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (G7 k l h e pz j ws a b pm0 suf0 i mid post tt) (h8 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (G4 l h e pz j ws a b pm0 suf0 i mid post tt) (h8 ls a.tt b.tt tt)))
     rest [] f))
  m i f
noncomputable def C8 (t q e f i sz pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J)
  (n:Bool) (a b:J) (x s:ℕ) (u v:List J) (l:m2) (tt j o p:ℕ):Bool :=
 let zs1:=xor o p;
 let zs0:=land o zs1;
 let baseZ:=lor (lor x s) zs0;
  let mkC (k:J->List J->Bool):Bool :=
   Bool.rec false
    (let za0:=xor zs1 zs0;
     Bool.rec
      (i4 f tt o p zs0 zs1 za0 a b fun nw =>
       e8 v (D0 l) fun m=>e8 u m fun r=>k nw r)
      (i5 f tt o p zs0 zs1 za0 a b fun nw =>
       e8 v (D0 l) fun m=>e8 u m fun r=>k nw r)
      n)
    (Bool.rec (k9 tt ws) (l3 t tt ws) n)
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
noncomputable def N0 (l m e f h sz ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (n:m2) (j:List J) (i:ℕ):Bool:=m2.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a _ rest ih j i=>Bool.rec (ih (a::j) (lor i a.s0)) true (m2.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun b suf0 post ih2 mid pm0=>Bool.rec (Bool.rec (ih2 (b::mid) (lor pm0 b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;C8 l m e f h sz pz k ws true a b pm0 suf0 j mid post tt pz0 zlo zhi) (beq (land pz0 e) e)) (h8 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;C8 l m e f h sz pz k ws false a b pm0 suf0 j mid post tt pz0 zlo zhi) (beq (land pz0 e) e)) (h8 ls a.tt b.tt tt))) rest [] i)) n j i
noncomputable def y7 (ls:ℕ)
  (e f:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool)
  (l2:e2):Bool :=
 let inFree (a:J) (pre:List J) (rem:e2) (pre1 pre0:ℕ):Bool :=
  e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f a b pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (e a b pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt)))
   rem [] pre1 pre0
 let inLt (a:J) (pre:List J) (rem:e2) (pre1 pre0:ℕ):Bool :=
  e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (f a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
      (Bool.rec (f a b pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt)) true (e a b pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt)))
      (beq b.tt ls)))
   rem [] pre1 pre0
 let inGt (a:J) (pre:List J) (rem:e2) (pre1 pre0:ℕ):Bool :=
  e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f a b pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (e a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
       false (ble b.tt ls))
      (e a b pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt))
      (beq b.tt ls)))
   rem [] pre1 pre0
 let inLtNE (a:J) (pre:List J) (rem:e2) (pre1 pre0:ℕ):Bool :=
  e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (f a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)))
   rem [] pre1 pre0
 let inGtNE (a:J) (pre:List J) (rem:e2) (pre1 pre0:ℕ):Bool :=
  e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f a b pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (e a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
      false (ble b.tt ls)))
   rem [] pre1 pre0
 Bool.rec
  (e2.rec (motive:=fun _=>Bool) false
   (fun a _ _ rest _ =>
    Bool.rec
     (e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ rest ih pre pre1 pre0 =>
       Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
         (Bool.rec
          (inGt a pre rest pre1 pre0) (inLt a pre rest pre1 pre0) (ble a.tt ls))
         (inFree a pre rest pre1 pre0)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ rest2 ih pre pre1 pre0 =>
        Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec
          (inGtNE a2 pre rest2 pre1 pre0) (inLtNE a2 pre rest2 pre1 pre0) (ble a2.tt ls)))
       rest [a] a.s1 a.s0) true (inFree a [] rest 0 0))
     (beq a.tt ls))
   l2)
  (e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ rest ih pre pre1 pre0 =>
    Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (inFree a pre rest pre1 pre0))
   l2 [] 0 0)
  (beq ls 0)
noncomputable def H2 (ls:ℕ)
  (e f:J->Bool->J->Bool->ℕ->ℕ->List J->List J->d7->ℕ->Bool)
  (l1:d7):Bool :=
 let inFree (a:J) (ka:Bool) (pre:List J) (rem:d7) (pre1:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (f a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (e a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
   rem [] pre1
 let inLt (a:J) (ka:Bool) (pre:List J) (rem:d7) (pre1:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (f a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      (Bool.rec (f a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt)) true (e a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
      (beq b.tt ls)))
   rem [] pre1
 let inGt (a:J) (ka:Bool) (pre:List J) (rem:d7) (pre1:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (f a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (e a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
       false (ble b.tt ls))
      (e a ka b kb pm1 suf1 pre mid post (land a.tt b.tt))
      (beq b.tt ls)))
   rem [] pre1
 let inLtNE (a:J) (ka:Bool) (pre:List J) (rem:d7) (pre1:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (f a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls)))
   rem [] pre1
 let inGtNE (a:J) (ka:Bool) (pre:List J) (rem:d7) (pre1:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (f a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (e a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      false (ble b.tt ls)))
   rem [] pre1
 Bool.rec
  (d7.rec (motive:=fun _=>Bool) false
   (fun a ka _ rest _ =>
    Bool.rec
     (d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
      (fun a ka _ rest ih pre pre1 =>
       Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (Bool.rec
         (Bool.rec
          (inGt a ka pre rest pre1) (inLt a ka pre rest pre1) (ble a.tt ls))
         (inFree a ka pre rest pre1)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
       (fun a2 ka2 _ rest2 ih pre pre1 =>
        Bool.rec (ih (a2::pre) (lor pre1 a2.s1)) true (Bool.rec
          (inGtNE a2 ka2 pre rest2 pre1) (inLtNE a2 ka2 pre rest2 pre1) (ble a2.tt ls)))
       rest [a] a.s1) true (inFree a ka [] rest 0))
     (beq a.tt ls))
   l1)
  (d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a ka _ rest ih pre pre1 =>
    Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (inFree a ka pre rest pre1))
   l1 [] 0)
  (beq ls 0)
noncomputable def H0 (e:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (j k:List J) (h:d7) (tt f:ℕ):Bool:=Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;let za0:=xor zs1 zs0;i4 e tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 k (m5 h) fun m=>e8 j m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>i nw.tt f (nw::r)) (add f 1)) (k9 tt ws)
noncomputable def H4 (j e:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (k l:List J) (h:d7) (tt f:ℕ):Bool:=Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;let za0:=xor zs1 zs0;i5 e tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 l (m5 h) fun m=>e8 k m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>i nw.tt f (nw::r)) (add f 1)) (l3 j tt ws)
noncomputable def A9 (q h f:ℕ) (l:ℕ->ℕ->List J->Bool) (ws:List J) (a b e:J) (i:ℕ) (o p:List J) (j:d7) (tt t n s k:ℕ):Bool:=let pzk:=sub t e.c;Bool.rec false (let zs0:=land n k;let za0:=xor k zs0;Bool.rec false (Bool.rec false (Bool.rec false (i4 f tt n s zs0 k za0 a b fun nw=>e8 p (m5 j) fun m=>e8 o m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzk _=>l nw.tt pzk (nw::e::r)) (add pzk 1)) (k9 tt ws)) (L7 q zs0 k za0 e o p j)) (z5 q i zs0 za0 e.s0 e.a0)) (beq (land pzk h) h)
noncomputable def B1 (n s h f:ℕ) (l:ℕ->ℕ->List J->Bool) (ws:List J) (a b e:J) (i:ℕ) (p q:List J) (j:d7) (tt u o t k:ℕ):Bool:=let pzk:=sub u e.c;Bool.rec false (let zs0:=land o k;let za0:=xor k zs0;Bool.rec false (Bool.rec false (Bool.rec false (i5 f tt o t zs0 k za0 a b fun nw=>e8 q (m5 j) fun m=>e8 p m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzk _=>l nw.tt pzk (nw::e::r)) (add pzk 1)) (l3 n tt ws)) (L7 s zs0 k za0 e p q j)) (z5 s i zs0 za0 e.s0 e.a0)) (beq (land pzk h) h)
noncomputable def V0 (l f e:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (p q:List J) (i:d7) (tt o k n h:ℕ):Bool:=let pzab:=sub (sub o a.c) b.c;Bool.rec false (let zs0:=land k h;Bool.rec false (Bool.rec false (let za0:=xor h zs0;i4 e tt k n zs0 h za0 a b fun nw=>e8 q (m5 i) fun m=>e8 p m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzab _=>j nw.tt pzab (nw::a::b::r)) (add pzab 1)) (k9 tt ws)) (beq (lor l zs0) l)) (beq (land pzab f) f)
noncomputable def V2 (k n f e:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (q s:List J) (i:d7) (tt p l o h:ℕ):Bool:=let pzab:=sub (sub p a.c) b.c;Bool.rec false (let zs0:=land l h;Bool.rec false (Bool.rec false (let za0:=xor h zs0;i5 e tt l o zs0 h za0 a b fun nw=>e8 s (m5 i) fun m=>e8 q m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzab _=>j nw.tt pzab (nw::a::b::r)) (add pzab 1)) (l3 k tt ws)) (beq (lor n zs0) n)) (beq (land pzab f) f)
noncomputable def G1 (n f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (l h:ℕ) (k m:List J) (i:d7) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (H0 e j ws a b k m i tt pz0) (beq (lor (lor l h) (xor (land a.lo b.lo) (land a.hi b.hi))) n)) (beq (land pz0 f) f)
noncomputable def G3 (k o f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (m h:ℕ) (l n:List J) (i:d7) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (H4 k e j ws a b l n i tt pz0) (beq (lor (lor m h) (xor (lor a.lo b.lo) (lor a.hi b.hi))) o)) (beq (land pz0 f) f)
noncomputable def v7 (k f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J) (a b h:J) (o l:ℕ) (m n:List J) (i:d7) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let other1:=lor o l;let baseZ:=lor other1 zs1;Bool.rec (Bool.rec false (A9 k f e j ws a b h other1 m n i tt pz0 zlo zhi zs1) (beq (lor baseZ h.s1) k)) true (Bool.rec false (H0 e j ws a b m n i tt pz0) (beq baseZ k))) (beq (land pz0 f) f)
noncomputable def v8 (k l f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J) (a b h:J) (p m:ℕ) (n o:List J) (i:d7) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let other1:=lor p m;let baseZ:=lor other1 zs1;Bool.rec (Bool.rec false (B1 k l f e j ws a b h other1 n o i tt pz0 zlo zhi zs1) (beq (lor baseZ h.s1) l)) true (Bool.rec false (H4 k e j ws a b n o i tt pz0) (beq baseZ l))) (beq (land pz0 f) f)
noncomputable def o6 (k f e pz:ℕ) (j:Bool) (i:ℕ->ℕ->List J->Bool) (ws:List J) (a:J) (ka:Bool) (b:J) (kb:Bool) (o n:ℕ) (l m:List J) (h:d7) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let other1:=lor o n;let baseZ:=lor other1 zs1;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (V0 k f e i ws a b l m h tt pz0 zlo zhi zs1) j) true (Bool.rec false (Bool.rec false (A9 k f e i ws a b b other1 l m h tt pz0 zlo zhi zs1) (beq (lor baseZ b.s1) k)) kb)) true (Bool.rec false (Bool.rec false (A9 k f e i ws a b a other1 l m h tt pz0 zlo zhi zs1) (beq (lor baseZ a.s1) k)) ka)) true (Bool.rec false (H0 e i ws a b l m h tt pz0) (beq baseZ k))) (beq (land pz0 f) f)
noncomputable def o7 (j l f e pz:ℕ) (k:Bool) (i:ℕ->ℕ->List J->Bool) (ws:List J) (a:J) (ka:Bool) (b:J) (kb:Bool) (p o:ℕ) (m n:List J) (h:d7) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let other1:=lor p o;let baseZ:=lor other1 zs1;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (V2 j l f e i ws a b m n h tt pz0 zlo zhi zs1) k) true (Bool.rec false (Bool.rec false (B1 j l f e i ws a b b other1 m n h tt pz0 zlo zhi zs1) (beq (lor baseZ b.s1) l)) kb)) true (Bool.rec false (Bool.rec false (B1 j l f e i ws a b a other1 m n h tt pz0 zlo zhi zs1) (beq (lor baseZ a.s1) l)) ka)) true (Bool.rec false (H4 j e i ws a b m n h tt pz0) (beq baseZ l))) (beq (land pz0 f) f)
noncomputable def V6 (i j f e ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) (l1:d7):Bool :=
 let doA (a:J) (ka:Bool) (b:J) (kb:Bool) (pm1 suf1:ℕ) (pre mid:List J) (post:d7) (tt:ℕ):Bool :=
  Bool.rec
   (Bool.rec
    (G1 j f e pz h ws a b pm1 suf1 pre mid post tt)
    (v7 j f e pz h ws a b b pm1 suf1 pre mid post tt)
    kb)
   (Bool.rec
    (v7 j f e pz h ws a b a pm1 suf1 pre mid post tt)
    (o6 j f e pz false h ws a true b true pm1 suf1 pre mid post tt)
    kb)
   ka
 let doO (a:J) (ka:Bool) (b:J) (kb:Bool) (pm1 suf1:ℕ) (pre mid:List J) (post:d7) (tt:ℕ):Bool :=
  Bool.rec
   (Bool.rec
    (G3 i j f e pz h ws a b pm1 suf1 pre mid post tt)
    (v8 i j f e pz h ws a b b pm1 suf1 pre mid post tt)
    kb)
   (Bool.rec
    (v8 i j f e pz h ws a b a pm1 suf1 pre mid post tt)
    (o7 i j f e pz false h ws a true b true pm1 suf1 pre mid post tt)
    kb)
   ka
 let inFree (a:J) (ka:Bool) (pre:List J) (rem:d7) (pre1:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec
     (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true
      (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt)))
     true
     (doA a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
   rem [] pre1
 let inLt (a:J) (ka:Bool) (pre:List J) (rem:d7) (pre1:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (doO a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      (Bool.rec (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt)) true (doA a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
      (beq b.tt ls)))
   rem [] pre1
 let inGt (a:J) (ka:Bool) (pre:List J) (rem:d7) (pre1:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (doA a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
       false (ble b.tt ls))
      (doA a ka b kb pm1 suf1 pre mid post (land a.tt b.tt))
      (beq b.tt ls)))
   rem [] pre1
 let inLtNE (a:J) (ka:Bool) (pre:List J) (rem:d7) (pre1:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (doO a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls)))
   rem [] pre1
 let inGtNE (a:J) (ka:Bool) (pre:List J) (rem:d7) (pre1:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (doA a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      false (ble b.tt ls)))
   rem [] pre1
 Bool.rec
  (d7.rec (motive:=fun _=>Bool) false
   (fun a ka _ rest _ =>
    Bool.rec
     (d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
      (fun a ka _ rest ih pre pre1 =>
       Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (Bool.rec
         (Bool.rec
          (inGt a ka pre rest pre1) (inLt a ka pre rest pre1) (ble a.tt ls))
         (inFree a ka pre rest pre1)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
       (fun a2 ka2 _ rest2 ih pre pre1 =>
        Bool.rec (ih (a2::pre) (lor pre1 a2.s1)) true (Bool.rec
          (inGtNE a2 ka2 pre rest2 pre1) (inLtNE a2 ka2 pre rest2 pre1) (ble a2.tt ls)))
       rest [a] a.s1) true (inFree a ka [] rest 0))
     (beq a.tt ls))
   l1)
  (d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a ka _ rest ih pre pre1 =>
    Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (inFree a ka pre rest pre1))
   l1 [] 0)
  (beq ls 0)
noncomputable def D5 (j k f e i ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) (l:d7):Bool:=Bool.rec (V6 j k f e ls pz h ws l) (H2 ls (o6 k f e pz true h ws) (o7 j k f e pz true h ws) l) (beq i k)
noncomputable def I1 (i j f e ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) (l2:e2):Bool :=
 let bOneG (isOr:Bool) (a b:J) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List J) (post:e2) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let zs0:=land zlo zs1;
  let base0:=lor (lor pm0 suf0) zs0;
   Bool.rec (Bool.rec (Bool.rec false
     (let pzb:=sub pz0 b.c;
      Bool.rec false
       (Bool.rec false
        (let za0:=xor zs1 zs0;
         Bool.rec
          (i4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e8 mid (i7 post) fun m=>e8 pre m fun r=>h tt pzb (nw::b::r))
          (i5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e8 mid (i7 post) fun m=>e8 pre m fun r=>h tt pzb (nw::b::r))
          isOr)
        (Bool.rec (k9 tt ws) (l3 i tt ws) isOr))
       (beq (land pzb f) f))
     (beq (lor base0 b.s0) j)) true (Bool.rec false
     (let pza:=sub pz0 a.c;
      Bool.rec false
       (Bool.rec false
        (let za0:=xor zs1 zs0;
         Bool.rec
          (i4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e8 mid (i7 post) fun m=>e8 pre m fun r=>h tt pza (nw::a::r))
          (i5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e8 mid (i7 post) fun m=>e8 pre m fun r=>h tt pza (nw::a::r))
          isOr)
        (Bool.rec (k9 tt ws) (l3 i tt ws) isOr))
       (beq (land pza f) f))
     (beq (lor base0 a.s0) j))) true (let other1:=lor pm1 suf1;
     Bool.rec false
      (let za0:=xor zs1 zs0;
       Bool.rec false
        (Bool.rec false
         (Bool.rec false
          (Bool.rec
           (i4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            e8 mid (i7 post) fun m=>e8 pre m fun r=>h tt pz0 (nw::r))
           (i5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            e8 mid (i7 post) fun m=>e8 pre m fun r=>h tt pz0 (nw::r))
           isOr)
          (Bool.rec (k9 tt ws) (l3 i tt ws) isOr))
         (M5 j zs0 zs1 za0 pre mid post))
        (Bool.rec (beq (lor other1 za0) j) true (beq (lor other1 zs0) j)))
      (beq (lor other1 zs1) j))
 let doAnd (a b:J) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List J) (post:e2) (tt:ℕ):Bool :=
  let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 pm0 suf0 pre mid post tt pz0 zlo zhi)
    (beq (land pz0 f) f)
 let doOr (a b:J) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List J) (post:e2) (tt:ℕ):Bool :=
  let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 pm0 suf0 pre mid post tt pz0 zlo zhi)
    (beq (land pz0 f) f)
 y7 ls doAnd doOr l2
noncomputable def I2 (l j e f ls pz:ℕ) (i:Bool) (h:ℕ->ℕ->List J->Bool) (ws:List J) (l2:e2):Bool :=
 let bOneG (isOr:Bool) (a b:J) (pm1 suf1:ℕ) (pre mid:List J) (post:e2) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let baseZ:=lor (lor pm1 suf1) zs1;
   let mkC (k:J->List J->Bool):Bool :=
    Bool.rec false
     (let zs0:=land zlo zs1;
      let za0:=xor zs1 zs0;
       Bool.rec
        (i4 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
         e8 mid (i7 post) fun m=>e8 pre m fun r=>k nw r)
        (i5 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
         e8 mid (i7 post) fun m=>e8 pre m fun r=>k nw r)
        isOr)
     (Bool.rec (k9 tt ws) (l3 l tt ws) isOr)
   Bool.rec (Bool.rec (Bool.rec (let pzab:=sub (sub pz0 a.c) b.c;
     Bool.rec false
      (mkC fun nw r =>
       Bool.rec
        (h tt pzab (nw::a::b::r))
        (Bool.rec false (h tt pzab (nw::a::b::r)) (p0 j (nw::a::b::r)))
        i)
      (beq (land pzab e) e)) true (Bool.rec false
     (let pzb:=sub pz0 b.c;
      Bool.rec false (mkC fun nw r=>h tt pzb (nw::b::r)) (beq (land pzb e) e))
     (beq (lor baseZ b.s1) j))) true (Bool.rec false
     (let pza:=sub pz0 a.c;
      Bool.rec false (mkC fun nw r=>h tt pza (nw::a::r)) (beq (land pza e) e))
     (beq (lor baseZ a.s1) j))) true (Bool.rec false (mkC fun nw r=>h tt pz0 (nw::r)) (beq baseZ j))
 let doAnd (a b:J) (pm1 suf1 _ _:ℕ) (pre mid:List J) (post:e2) (tt:ℕ):Bool :=
  let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 let doOr (a b:J) (pm1 suf1 _ _:ℕ) (pre mid:List J) (post:e2) (tt:ℕ):Bool :=
  let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 y7 ls doAnd doOr l2
noncomputable def N3 (i target j h e nk:ℕ) (f:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool:=let sz:=g4 ws;let maxNext:=succ nk;Bool.rec (Bool.rec false (N9 ws fun wsCut0 l0=>Bool.rec false (Bool.rec (N0 i j h e maxNext sz ls pz f ws l0 [] 0) (G8 i j h e ls pz f ws l0 [] 0) (beq sz (succ maxNext))) (beq wsCut0 j)) (ble sz (succ maxNext))) true (r9 target ws)
noncomputable def N7 (h target k f e nk:ℕ) (i j:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool:=let sz:=g4 ws;let maxNext:=succ nk;Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (W7 ws fun wsCut0 l2=>Bool.rec (B2 h k f wsCut0 ls pz true i ws ws []) true (I2 h k f e ls pz (beq (succ (succ sz)) maxNext) j ws l2)) (Dm pz f ws fun wsCut0 l1k=>Bool.rec (B2 h k f wsCut0 ls pz true i ws ws []) true (D5 h k f e wsCut0 ls pz j ws l1k)) (beq (succ sz) maxNext)) (W7 ws fun wsCut0 l2=>Bool.rec (B2 h k f wsCut0 ls pz false i ws ws []) true (I1 h k f e ls pz j ws l2)) (beq sz maxNext)) (N9 ws fun wsCut0 l0=>Bool.rec false (G8 h k f e ls pz i ws l0 [] 0) (beq wsCut0 k)) (beq sz (succ maxNext))) (ble sz (succ maxNext))) true (r9 target ws)
noncomputable def t8 (h target e i f:ℕ):ℕ->(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool):=let laneOnes:=shiftRight f 5;Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool)) (fun _ _ ws=>r9 target ws,fun _ _ ws=>r9 target ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool)) (fun _ _ ws=>s3 false target e ws,fun _ _ ws=>s3 true target e ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool)) (fun _ _ ws=>w8 false h target e ws,fun _ _ ws=>w8 true h target e ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool)) (fun ih0 ih1=>(N3 h target i f laneOnes (succ (succ k2)) ih0,N7 h target i f laneOnes (succ (succ k2)) ih0 ih1)) ih) k1) k)
noncomputable def j2 (h target e i f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List J):Bool:=if nb then (t8 h target e i f k).2 ls pz ws else (t8 h target e i f k).1 ls pz ws
theorem M3 (h target f i e k:ℕ) :
  t8 h target f i e (k+3) =
   (N3 h target i e (shiftRight e 5) (k+2)
    (t8 h target f i e (k+2)).1,
    N7 h target i e (shiftRight e 5) (k+2)
    (t8 h target f i e (k+2)).1
    (t8 h target f i e (k+2)).2):=by
 rfl
def y9 (h:ℕ) (e f:Bool) (ls pz:ℕ) (c:List J):List h7:=if e then (if beq (c7 false c) h then [⟨ls,pz,c⟩] else []) else if f then (if p0 h c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def j1 (l i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb j:ℕ) (r k:List J) (h:Bool):List h7 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !h8 ls a.tt b.tt tt then [] else
 let pz0:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land pz0 f) f then [] else
 if !(if h then l3 l tt ws else k9 tt ws) then [] else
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
 let nw:J:=⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
 let other:=lor j (c7 d k)
 let baseZ:=lor other (if d then zs1 else zs0)
 (if ble (sub sz 1) e&&beq baseZ i &&
   (!(d&&beq sz e)||(beq (lor other zs0) i||beq (lor other za0) i))
  then y9 i false (d&&beq sz e) tt pz0 (nw::r) else []) ++
 (let pza:=sub pz0 a.c
  if ble sz e&&beq (land pza f) f &&
   ((d&&beq sz e)||beq (lor baseZ sa) i) &&
   (!(d&&beq (succ sz) e)||z5 i other zs0 za0 a.s0 a.a0)
  then y9 i (d&&beq sz e) (d&&beq (succ sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=sub pz0 b.c
  if ble sz e&&beq (land pzb f) f &&
   ((d&&beq sz e)||beq (lor baseZ sb) i) &&
   (!(d&&beq (succ sz) e)||z5 i other zs0 za0 b.s0 b.a0)
  then y9 i (d&&beq sz e) (d&&beq (succ sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=sub (sub pz0 a.c) b.c
  if ble (succ sz) e&&beq (land pzab f) f
  then y9 i (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt pzab (nw::a::b::r) else [])
def j3 (h i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J) (a:J) (sa:ℕ) (j:List J) :
  List J->List J->ℕ->List h7
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=e3 d b
  let r:=g8 j mid post
  j1 h i f d e sz ls pz ws a b sa sb pmCut r post false ++
  j1 h i f d e sz ls pz ws a b sa sb pmCut r post true ++
  j3 h i f d e sz ls pz ws a sa j post (b::mid) (lor pmCut sb)
def i2 (h i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List h7
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=e3 d a
  j3 h i f d e sz ls pz ws a sa pre rest [] preCut ++
  i2 h i f d e sz ls pz ws rest (a::pre) (lor preCut sa)
def C7 (i j e:ℕ) (f sz ls pz:ℕ) (ws:List J) (a:J) (h:ℕ) (r k:List J):List h7 :=
 let tt:=xor i a.tt
 if !z3 ls a.tt tt then [] else
 let pz0:=sub pz a.c
 if !beq (land pz0 e) e then [] else
 if !q8 i tt ws then [] else
 let zlo:=xor j a.lo
 let zhi:=xor j a.hi
 let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor h (c7 false k)) a.a0
 (if ble sz f&&beq baseZ0 j then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=sub pz0 a.c
  if ble (succ sz) f&&beq (land pza e) e&&beq (lor baseZ0 a.s0) j
  then [⟨tt,pza,nw::a::r⟩] else [])
def t0 (h i f:ℕ) (e sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List h7
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  C7 h i f e sz ls pz ws a preCut0 (pre.reverse++post) post ++
  t0 h i f e sz ls pz ws post (a::pre) (lor preCut0 a.s0)
def q9 (f h e nk:ℕ) (p:Bool×h7):List (Bool×h7) :=
 let sz:=g4 p.2.ws
 let maxNext:=succ nk
 if !p.1||beq sz (succ maxNext) then
  if beq (c7 false p.2.ws) h then
   (i2 f h e false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i2 f h e true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (t0 f h e maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma j9 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma k0 (i:ℕ) (e h:Bool) (ls pz:ℕ) (c:List J) (f:h7->Bool) :
  (y9 i e h ls pz c).any f =
   if e then (beq (c7 false c) i&&f ⟨ls,pz,c⟩)
   else if h then (p0 i c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold y9;cases e <;> cases h <;> cases beq (c7 false c) i <;> cases p0 i c <;> simp
lemma L8 (nw a b:J) (f h e:List J) :
  c7 false (nw::a::b::g8 f h e) =
   lor (b3 (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g8,l5,m4,y0,U5,e3,e0,i0];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (c7 false f).testBit r <;> cases (c7 false h).testBit r <;> cases (c7 false e).testBit r <;> rfl
lemma x8 (nw a:J) (f h e:List J) :
  c7 false (nw::a::g8 f h e) =
   lor (lor (lor (lor (b3 f) (b3 h)) (b3 e)) nw.s0) a.s0:=by
 simp only [g8,l5,m4,y0,U5,e3,e0,i0];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (c7 false f).testBit r <;> cases (c7 false h).testBit r <;> cases (c7 false e).testBit r <;> rfl
theorem Rq (p o f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (n:ℕ) (q r i:List J) :
  (Bool.rec false
   (G4 o f (shiftRight f 5) pz m ws a b n (b3 i) q r (p3 i) (land a.tt b.tt))
   (h8 ls a.tt b.tt (land a.tt b.tt))) =
  (j1 p o f false e (succ e) ls pz ws a b a.s0 b.s0 n (g8 q r i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold G4 i4 j1 g8;simp only [c0,e0,j5,T7,l5,k0,Bool.false_and,false_eq_true,↓reduceIte];have l:ble (sub (succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1<=e;omega)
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
     cases k9 (land a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,Bool.not_true,false_eq_true,l,k,j,
        Bool.true_and,Bool.false_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true,
        any_append,any_nil,Bool.or_false,j9,k0]
       cases beq (lor (lor n (c7 false i)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) o <;> simp
theorem Rx (m p f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (o:ℕ) (q r i:List J) :
  (Bool.rec false
   (G7 m p f (shiftRight f 5) pz n ws a b o (b3 i) q r (p3 i) (lor a.tt b.tt))
   (h8 ls a.tt b.tt (lor a.tt b.tt))) =
  (j1 m p f false e (succ e) ls pz ws a b a.s0 b.s0 o (g8 q r i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold G7 i5 j1 g8;simp only [c0,e0,j5,T7,l5,k0,Bool.false_and,false_eq_true,↓reduceIte];have l:ble (sub (succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1<=e;omega)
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
     cases l3 m (lor a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,Bool.not_true,false_eq_true,l,k,j,
        Bool.true_and,Bool.false_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true,
        any_append,any_nil,Bool.or_false,j9,k0]
       cases beq (lor (lor o (c7 false i)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) p <;> simp
theorem M4 (i n e f ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) :
  ∀ o j m,
   G8 i n e (shiftRight e 5) ls pz h ws (p3 o) j m =
    (i2 i n e false f (succ f) ls pz ws o j m).any (fun s=>h s.ls s.pz s.ws):=by
 have p:∀ a j o l k,
   m2.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
    (fun b suf0 post ih2 l k =>
     Bool.rec (Bool.rec (ih2 (b::l) (lor k b.s0)) true (e9 (lor a.tt b.tt) fun tt=>Bool.rec false (G7 i n e (shiftRight e 5) pz h ws a b k suf0 j l post tt) (h8 ls a.tt b.tt tt))) true (e9 (land a.tt b.tt) fun tt=>Bool.rec false (G4 n e (shiftRight e 5) pz h ws a b k suf0 j l post tt) (h8 ls a.tt b.tt tt)))
    (p3 o) l k =
   (j3 i n e false f (succ f) ls pz ws a a.s0 j o l k).any (fun s=>h s.ls s.pz s.ws):=by
  intro a j o;induction o with
  | nil=>intro _ _;rfl
  | cons b post ih =>
   intro l k;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e9 (lor a.tt b.tt) fun tt=>Bool.rec false (G7 i n e (shiftRight e 5) pz h ws a b k (b3 post) j l (p3 post) tt) (h8 ls a.tt b.tt tt))) true (e9 (land a.tt b.tt) fun tt=>Bool.rec false (G4 n e (shiftRight e 5) pz h ws a b k (b3 post) j l (p3 post) tt) (h8 ls a.tt b.tt tt))=_;rw [d8,d8,ih];simp only [j3,e3,any_append];rw [Bool.or_assoc]
   congr 1
   . rw [c0];simpa only [g8,List.append_assoc] using Rq i n e f ls pz h ws a b k j l post
   . congr 1
     rw [c0];simpa only [g8,List.append_assoc] using Rx i n e f ls pz h ws a b k j l post
 intro o;induction o with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro j m
  conv_lhs=>unfold G8
  change Bool.rec (motive:=fun _=>Bool) (G8 i n e (shiftRight e 5) ls pz h ws (p3 rest) (a::j) (lor m a.s0)) true _=_;rw [d8,ih];simp only [i2,e3,any_append]
  congr 1
  exact p a j rest [] m
theorem Co (j q e f sz ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J)
  (x:sz<=f) :
  ∀ v l o,
   N0 j q e (shiftRight e 5) f sz ls pz k ws (p3 v) l o =
    (i2 j q e false f sz ls pz ws v l o).any (fun s=>k s.ls s.pz s.ws):=by
 have u:ble (sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1<=f;omega)
 have t:ble sz f=true:=Nat.ble_eq.mpr x;have r:∀ (i:Bool) (a b:J) (m:ℕ) (l n h:List J),
   (Bool.rec false
    (e9 (sub pz (if i then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
     Bool.rec false
      (e9 (if i then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
       e9 (if i then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
        C8 j q e (shiftRight e 5) f sz pz k ws i a b m (b3 h) l n (p3 h)
         (if i then lor a.tt b.tt else land a.tt b.tt) pz0 zlo zhi)
      (beq (land pz0 e) e))
    (h8 ls a.tt b.tt (if i then lor a.tt b.tt else land a.tt b.tt))) =
   (j1 j q e false f sz ls pz ws a b a.s0 b.s0 m (g8 l n h) h i).any (fun s=>k s.ls s.pz s.ws):=by
  intro i a b m l n h;unfold C8 i4 i5 j1 g8;simp only [c0,e0,n5,j5,d8,T7,l5,u,t,
   Bool.false_and,Bool.true_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true]
  cases i <;> simp only [↓reduceIte,false_eq_true]
  . cases h8 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,Bool.not_true,false_eq_true]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,Bool.not_true,false_eq_true]
        cases k9 (land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,Bool.not_true,false_eq_true,any_append,j9,k0,Bool.or_assoc]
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
        cases l3 j (lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,Bool.not_true,false_eq_true,any_append,j9,k0,Bool.or_assoc]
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
  conv_lhs=>unfold N0
  change Bool.rec (motive:=fun _=>Bool) (N0 j q e (shiftRight e 5) f sz ls pz k ws (p3 rest) (a::l) (lor o a.s0)) true _=_;rw [d8,ih];simp only [i2,e3,any_append]
  congr 1
  clear ih;have y:∀ p n m,
    m2.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 h ih2 n m =>
      Bool.rec (Bool.rec (ih2 (b::n) (lor m b.s0)) true (e9 (lor a.tt b.tt) fun tt =>
        Bool.rec false
         (e9 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun pz0 =>
          Bool.rec false
           (e9 (lor a.lo b.lo) fun zlo=>e9 (lor a.hi b.hi) fun zhi =>
            C8 j q e (shiftRight e 5) f sz pz k ws true a b m suf0 l n h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h8 ls a.tt b.tt tt))) true (e9 (land a.tt b.tt) fun tt =>
        Bool.rec false
         (e9 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
          Bool.rec false
           (e9 (land a.lo b.lo) fun zlo=>e9 (land a.hi b.hi) fun zhi =>
            C8 j q e (shiftRight e 5) f sz pz k ws false a b m suf0 l n h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h8 ls a.tt b.tt tt)))
     (p3 p) n m =
    (j3 j q e false f sz ls pz ws a a.s0 l p n m).any (fun s=>k s.ls s.pz s.ws):=by
   intro p;induction p with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro n m;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e9 (lor a.tt b.tt) _)) true (e9 (land a.tt b.tt) _)=_;rw [d8,d8,ih2];simp only [j3,e3,any_append,List.append_assoc]
    congr 1
    . rw [c0]
      have hF:=r false a b m l n h;simp only [false_eq_true,↓reduceIte,g8,List.append_assoc] at hF;exact hF
    . congr 1
      rw [c0];have hT:=r true a b m l n h;simp only [false_eq_true,↓reduceIte,g8,List.append_assoc] at hT;exact hT
  exact y rest [] o
theorem U8 (k o i j f sz ls pz:ℕ) (e:Bool)
  (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (u:sz<=f) (v:e=ble (succ sz) f) :
  ∀ q l,
   B2 k o i j ls pz e m ws q l=true ->
    (t0 k o i f sz ls pz ws q l (b3 l)).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=Nat.ble_eq.mpr u;intro q;induction q with
 | nil=>intro _ h;cases h
 | cons a post ih =>
  intro l h;change Bool.rec (motive:=fun _=>Bool) (B2 k o i j ls pz e m ws post (a::l)) true _=true at h;rw [d8,or_eq_true] at h;simp only [t0,any_append,or_eq_true]
  rcases h with h1 | h2
  . left
    unfold C7;simp only [W2,c0,e0,j5,d8,l5] at h1
    by_cases hw:beq (lor j a.s1) o=true
    . simp only [hw,↓reduceIte,c0,e0] at h1
      by_cases hp:z3 ls a.tt (xor k a.tt)=true
      . simp only [hp,↓reduceIte,c0,e0] at h1
        by_cases hg:beq (land (sub pz a.c) i) i=true
        . simp only [hg,↓reduceIte,c0,e0] at h1
          by_cases hf:q8 k (xor k a.tt) ws=true
          . simp only [hf,↓reduceIte,c0,e0,n5,j5,d8,l5,or_eq_true] at h1
            simp only [hp,hg,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,
             j9,List.any_cons,any_nil,Bool.or_false,p,Bool.true_and,
             ← v,l5,or_eq_true]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (c7 false l) (c7 false post)) a.a0) o=true
              . simp only [hb,↓reduceIte] at hd;exact and_eq_true_iff.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:e=true
              . simp only [ha,↓reduceIte,c0,e0] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) i) i=true
                . simp only [n,↓reduceIte,c0,e0] at hk
                  by_cases r:beq (lor (lor (lor (c7 false l) (c7 false post)) a.a0) a.s0) o=true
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
    have t:b3 (a::l)=lor (b3 l) a.s0:=by
     change a.s0|||b3 l=b3 l|||a.s0;exact Nat.or_comm _ _
    rw [<- t];exact ih (a::l) h2
noncomputable abbrev F1 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool) (a:J) (pre:List J) (l:e2) (mid:List J) (pm1 pm0:ℕ):Bool :=
 e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (e9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (e9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
noncomputable abbrev K4 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool) (a:J) (pre:List J) (l:e2) (mid:List J) (pm1 pm0:ℕ):Bool :=
 e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
    (e9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (Bool.rec (e9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (e9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
noncomputable abbrev K3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool) (a:J) (pre:List J) (l:e2) (mid:List J) (pm1 pm0:ℕ):Bool :=
 e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (e9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec
    (Bool.rec (e9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (e9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
noncomputable abbrev I4 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool) (a:J) (pre:List J) (l:e2) (mid:List J) (pm1 pm0:ℕ):Bool :=
 e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (e9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
noncomputable abbrev I3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool) (a:J) (pre:List J) (l:e2) (mid:List J) (pm1 pm0:ℕ):Bool :=
 e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (e9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (e9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
noncomputable abbrev O1 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool) (l:e2) (pre:List J) (pre1 pre0:ℕ):Bool :=
 e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (F1 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
noncomputable abbrev O2 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool) (l:e2) (pre:List J) (pre1 pre0:ℕ):Bool :=
 e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
    (Bool.rec (K3 ls doAnd doOr a pre rest [] pre1 pre0) (K4 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (F1 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
noncomputable abbrev O3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool) (l:e2) (pre:List J) (pre1 pre0:ℕ):Bool :=
 e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (I3 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (I4 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
theorem U7 (v a1 n k sz ls pz:ℕ) (t:ℕ->ℕ->List J->Bool) (ws:List J)
  (q u:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool)
  (aa:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   h8 ls a.tt b.tt (land a.tt b.tt)=true ->
   q a b (lor (b5 e) (b5 f)) (b5 post) (lor (b3 e) (b3 f)) (b3 post) e f (e4 post) (land a.tt b.tt)=true ->
   (j1 v a1 n true k sz ls pz ws a b a.s1 b.s1 (lor (b5 e) (b5 f)) (g8 e f post) post false).any (fun s=>t s.ls s.pz s.ws)=true)
  (ai:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   h8 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (b5 e) (b5 f)) (b5 post) (lor (b3 e) (b3 f)) (b3 post) e f (e4 post) (lor a.tt b.tt)=true ->
   (j1 v a1 n true k sz ls pz ws a b a.s1 b.s1 (lor (b5 e) (b5 f)) (g8 e f post) post true).any (fun s=>t s.ls s.pz s.ws)=true) :
  y7 ls q u (e4 ws)=true ->
   (i2 v a1 n true k sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true:=by
 have l:∀ (x:J) (xs:List J),lor (b5 xs) x.s1=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s1=x.s1|||b5 xs;exact Nat.or_comm _ _
 have r:∀ (x:J) (xs:List J),lor (b3 xs) x.s0=b3 (x::xs):=fun x xs=>by
  change b3 xs|||x.s0=x.s0|||b3 xs;exact Nat.or_comm _ _
 have j:∀ (e f:List J) (b:J),lor (lor (b5 e) (b5 f)) b.s1=lor (b5 e) (b5 (b::f)):=fun e f b=>by
  change (b5 e|||b5 f)|||b.s1=b5 e|||(b.s1|||b5 f);rw [Nat.or_assoc,Nat.or_comm (b5 f) b.s1]
 have o:∀ (e f:List J) (b:J),lor (lor (b3 e) (b3 f)) b.s0=lor (b3 e) (b3 (b::f)):=fun e f b=>by
  change (b3 e|||b3 f)|||b.s0=b3 e|||(b.s0|||b3 f);rw [Nat.or_assoc,Nat.or_comm (b3 f) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra hle;have:=Nat.ble_eq.mpr (Nat.le_of_not_lt hle);rw [this] at h;cases h
 unfold y7;dsimp only;have ab:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   (ls=0\/a.tt=ls) ->
   F1 q u a e (e4 m) f (lor (b5 e) (b5 f)) (lor (b3 e) (b3 f))=true ->
   (j3 v a1 n true k sz ls pz ws a a.s1 e m f (lor (b5 e) (b5 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p an h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e9 (lor a.tt b.tt) fun tt=>u a b (lor (b5 e) (b5 f)) (b5 post) (lor (b3 e) (b3 f)) (b3 post) e f (e4 post) tt)) true (e9 (land a.tt b.tt) fun tt=>q a b (lor (b5 e) (b5 f)) (b5 post) (lor (b3 e) (b3 f)) (b3 post) e f (e4 post) tt)=true at h;rw [d8,d8,c0,c0,or_eq_true,or_eq_true] at h;simp only [j3,e3,e0,any_append,or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left;exact aa a b e f post p (m8 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact ai a b e f post p (m8 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) an h3
 have au:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   K4 ls q u a e (e4 m) f (lor (b5 e) (b5 f)) (lor (b3 e) (b3 f))=true ->
   (j3 v a1 n true k sz ls pz ws a a.s1 e m f (lor (b5 e) (b5 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f p h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [d8,or_eq_true] at h;simp only [j3,e3,e0,any_append,or_eq_true]
   rcases h with h1 | h2
   . simp only [d8,c0,e0,n5] at h1
     by_cases af:beq b.tt ls=true
     . simp only [af,↓reduceIte,c0,or_eq_true] at h1
       have ap:b.tt=ls:=Nat.beq_eq.mp af
       rcases h1 with ar | aq
       . left;left;exact aa a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl ap)))) ar
       . left;right;exact ai a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl ap)))) aq
     . simp only [af,false_eq_true,↓reduceIte,c0,e0] at h1
       cases hble:ble (lor a.tt b.tt) ls
       . simp only [hble,false_eq_true,↓reduceIte,c0,e0] at h1
         left;right;exact ai a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hble))))) h1
       . simp only [hble,↓reduceIte] at h1;cases h1
   . right;rw [j,o] at h2;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have av:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls < a.tt ->
   K3 ls q u a e (e4 m) f (lor (b5 e) (b5 f)) (lor (b3 e) (b3 f))=true ->
   (j3 v a1 n true k sz ls pz ws a a.s1 e m f (lor (b5 e) (b5 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p aj h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true at h;rw [d8,d8,or_eq_true,or_eq_true] at h;simp only [j3,e3,e0,any_append,or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left
     simp only [d8,c0,e0,n5] at h1
     by_cases af:beq b.tt ls=true
     . simp only [af,↓reduceIte,c0] at h1
       exact aa a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl (Nat.beq_eq.mp af))))) h1
     . simp only [af,false_eq_true,↓reduceIte,c0,e0] at h1
       cases hb1:ble b.tt ls
       . simp only [hb1,false_eq_true,↓reduceIte] at h1
         cases hb2:ble (land a.tt b.tt) ls
         . simp only [hb2,false_eq_true,↓reduceIte] at h1
           exact aa a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hb2))))) h1
         . simp only [hb2,↓reduceIte] at h1;cases h1
       . simp only [hb1,↓reduceIte] at h1;cases h1
   . left;right
     rw [c0] at h2;have z:ls < lor a.tt b.tt:=lt_of_lt_of_le aj (U3 a.tt b.tt);exact ai a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z)))) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) aj h3
 have al:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   I4 ls u a e (e4 m) f (lor (b5 e) (b5 f)) (lor (b3 e) (b3 f))=true ->
   (j3 v a1 n true k sz ls pz ws a a.s1 e m f (lor (b5 e) (b5 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f p h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [d8,or_eq_true] at h;simp only [j3,e3,e0,any_append,or_eq_true]
   rcases h with h1 | h2
   . simp only [d8,c0,e0,n5] at h1
     cases hble:ble (lor a.tt b.tt) ls
     . simp only [hble,false_eq_true,↓reduceIte,c0,e0] at h1
       left;right;exact ai a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hble))))) h1
     . simp only [hble,↓reduceIte] at h1;cases h1
   . right;rw [j,o] at h2;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have am:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls < a.tt ->
   I3 ls q u a e (e4 m) f (lor (b5 e) (b5 f)) (lor (b3 e) (b3 f))=true ->
   (j3 v a1 n true k sz ls pz ws a a.s1 e m f (lor (b5 e) (b5 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p aj h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true at h;rw [d8,d8,or_eq_true,or_eq_true] at h;simp only [j3,e3,e0,any_append,or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left
     simp only [d8,c0,e0,n5] at h1
     cases hb1:ble b.tt ls
     . simp only [hb1,false_eq_true,↓reduceIte,c0,e0] at h1
       cases hb2:ble (land a.tt b.tt) ls
       . simp only [hb2,false_eq_true,↓reduceIte] at h1
         exact aa a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hb2))))) h1
       . simp only [hb2,↓reduceIte] at h1;cases h1
     . simp only [hb1,↓reduceIte] at h1;cases h1
   . left;right
     rw [c0] at h2;have z:ls < lor a.tt b.tt:=lt_of_lt_of_le aj (U3 a.tt b.tt);exact ai a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z)))) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) aj h3
 have ac:∀ m e,
   ws=e.reverse++m ->
   ls=0 ->
   O1 q u (e4 m) e (b5 e) (b3 e)=true ->
   (i2 v a1 n true k sz ls pz ws m e (b5 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons a rest ih =>
   intro e p an h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [d8,or_eq_true] at h;simp only [i2,e3,e0,any_append,or_eq_true]
   rcases h with h1 | h2
   . left
     have ae:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     have ak:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     rw [ae,ak] at h1;rw [ae];exact ab a e rest [] (by simpa using p) (Or.inl an) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using p) an h2
 have ad:∀ m e,
   ws=e.reverse++m ->
   O2 ls q u (e4 m) e (b5 e) (b3 e)=true ->
   (i2 v a1 n true k sz ls pz ws m e (b5 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a rest ih =>
   intro e p h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [d8,or_eq_true] at h;simp only [i2,e3,e0,any_append,or_eq_true]
   rcases h with h1 | h2
   . left
     have ae:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     have ak:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     rw [ae,ak] at h1;rw [ae];rw [e0] at h1
     by_cases ag:beq a.tt ls=true
     . simp only [ag,↓reduceIte] at h1
       exact ab a e rest [] (by simpa using p) (Or.inr (Nat.beq_eq.mp ag)) h1
     . simp only [ag,false_eq_true,↓reduceIte] at h1
       rw [e0] at h1
       cases hble:ble a.tt ls
       . simp only [hble,false_eq_true,↓reduceIte] at h1
         exact av a e rest [] (by simpa using p) (i _ _ hble) h1
       . simp only [hble,↓reduceIte] at h1
         exact au a e rest [] (by simpa using p) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have ah:∀ m e,
   ws=e.reverse++m ->
   O3 ls q u (e4 m) e (b5 e) (b3 e)=true ->
   (i2 v a1 n true k sz ls pz ws m e (b5 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a2 rest2 ih =>
   intro e p h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [d8,or_eq_true] at h;simp only [i2,e3,e0,any_append,or_eq_true]
   rcases h with h1 | h2
   . left
     have ae:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     have ak:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     rw [ae,ak] at h1;rw [ae];rw [e0] at h1
     cases hble:ble a2.tt ls
     . simp only [hble,false_eq_true,↓reduceIte] at h1
       exact am a2 e rest2 [] (by simpa using p) (i _ _ hble) h1
     . simp only [hble,↓reduceIte] at h1
       exact al a2 e rest2 [] (by simpa using p) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 intro h;rw [e0] at h
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte] at h
   exact ac ws [] rfl (Nat.beq_eq.mp h0) h
 . simp only [h0,false_eq_true,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a rest =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true at h;rw [e0] at h
    by_cases ag:beq a.tt ls=true
    . simp only [ag,↓reduceIte] at h;rw [d8,or_eq_true] at h
      simp only [i2,e3,e0,any_append,or_eq_true]
      rcases h with h1 | h2
      . left
        exact ab a [] rest [] rfl (Or.inr (Nat.beq_eq.mp ag)) h1
      . right
        have aw:b5 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have ax:b3 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have ao:lor 0 a.s1=b5 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [<- aw,<- ax] at h2;rw [ao];exact ah rest [a] rfl h2
    . simp only [ag,false_eq_true,↓reduceIte] at h
      exact ad (a::rest) [] rfl h
theorem T2 (aa ac p k sz ls pz:ℕ) (z:ℕ->ℕ->List J->Bool) (ws:List J)
  (b1:(ws.map J.tt).Nodup)
  (t a1:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool)
  (ag:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   (j1 aa ac p true k sz ls pz ws a b a.s1 b.s1 (lor (b5 e) (b5 f)) (g8 e f post) post false).any (fun s=>z s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (land a.tt b.tt)=true /\
   t a b (lor (b5 e) (b5 f)) (b5 post) (lor (b3 e) (b3 f)) (b3 post) e f (e4 post) (land a.tt b.tt)=true)
  (av:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   (j1 aa ac p true k sz ls pz ws a b a.s1 b.s1 (lor (b5 e) (b5 f)) (g8 e f post) post true).any (fun s=>z s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (lor a.tt b.tt)=true /\
   a1 a b (lor (b5 e) (b5 f)) (b5 post) (lor (b3 e) (b3 f)) (b3 post) e f (e4 post) (lor a.tt b.tt)=true) :
  (i2 aa ac p true k sz ls pz ws ws [] 0).any (fun s=>z s.ls s.pz s.ws)=true ->
   y7 ls t a1 (e4 ws)=true:=by
 have l:∀ (x:J) (xs:List J),lor (b5 xs) x.s1=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s1=x.s1|||b5 xs;exact Nat.or_comm _ _
 have v:∀ (x:J) (xs:List J),lor (b3 xs) x.s0=b3 (x::xs):=fun x xs=>by
  change b3 xs|||x.s0=x.s0|||b3 xs;exact Nat.or_comm _ _
 have j:∀ (e f:List J) (b:J),lor (lor (b5 e) (b5 f)) b.s1=lor (b5 e) (b5 (b::f)):=fun e f b=>by
  change (b5 e|||b5 f)|||b.s1=b5 e|||(b.s1|||b5 f);rw [Nat.or_assoc,Nat.or_comm (b5 f) b.s1]
 have q:∀ (e f:List J) (b:J),lor (lor (b3 e) (b3 f)) b.s0=lor (b3 e) (b3 (b::f)):=fun e f b=>by
  change (b3 e|||b3 f)|||b.s0=b3 e|||(b.s0|||b3 f);rw [Nat.or_assoc,Nat.or_comm (b3 f) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=Nat.ble_eq.mp hb;omega
 unfold y7;dsimp only;have ah:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   (j3 aa ac p true k sz ls pz ws a a.s1 e m f (lor (b5 e) (b5 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   F1 t a1 a e (e4 m) f (lor (b5 e) (b5 f)) (lor (b3 e) (b3 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f u h;simp only [j3,e3,e0,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e9 (lor a.tt b.tt) fun tt=>a1 a b (lor (b5 e) (b5 f)) (b5 post) (lor (b3 e) (b3 f)) (b3 post) e f (e4 post) tt)) true (e9 (land a.tt b.tt) fun tt=>t a b (lor (b5 e) (b5 f)) (b5 post) (lor (b3 e) (b3 f)) (b3 post) e f (e4 post) tt)=true;rw [d8,d8,c0,c0,or_eq_true,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left;exact (ag a b e f post u h1).2
   . right;left;simpa only [c0] using (av a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) h3
 have ba:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (j3 aa ac p true k sz ls pz ws a a.s1 e m f (lor (b5 e) (b5 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   K4 ls t a1 a e (e4 m) f (lor (b5 e) (b5 f)) (lor (b3 e) (b3 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r af h;simp only [j3,e3,e0,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [d8,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [d8,c0,e0,n5];have ⟨o,ad⟩:=ag a b e f post u h1;have hpor':=(m8 _ _ _ _).mp o;have ak:land a.tt b.tt<=ls:=le_trans (T9 a.tt b.tt) af;have b2:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact h | omega
     simp only [Nat.beq_eq.mpr b2,↓reduceIte,false_eq_true,or_eq_true,c0,ad,true_or,or_true]
   . left
     simp only [d8,c0,e0,n5];have ⟨o,ad⟩:=av a b e f post u h2
     by_cases ap:beq b.tt ls=true
     . simp only [ap,↓reduceIte,false_eq_true,or_eq_true,c0,ad,true_or,or_true]
     . have ab:b.tt≠ls:=fun he=>ap (Nat.beq_eq.mpr he)
       have hpor':=(m8 _ _ _ _).mp o;have aj:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
       simp only [ap,i _ _ aj,↓reduceIte,false_eq_true,or_eq_true,c0,e0,ad,true_or,or_true]
   . right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r af h3
 have bb:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls ->
   (j3 aa ac p true k sz ls pz ws a a.s1 e m f (lor (b5 e) (b5 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   K3 ls t a1 a e (e4 m) f (lor (b5 e) (b5 f)) (lor (b3 e) (b3 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r h;simp only [j3,e3,e0,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true;rw [d8,d8,or_eq_true,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [d8,c0,e0,n5];have ⟨o,ad⟩:=ag a b e f post u h1
     by_cases ap:beq b.tt ls=true
     . simp only [ap,↓reduceIte,false_eq_true,or_eq_true,c0,ad,true_or,or_true]
     . have ab:b.tt≠ls:=fun he=>ap (Nat.beq_eq.mpr he)
       have hpor':=(m8 _ _ _ _).mp o;have aj:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
       have ar:ls < b.tt:=lt_of_lt_of_le aj (Ce a.tt b.tt);simp only [ap,i _ _ ar,i _ _ aj,↓reduceIte,false_eq_true,or_eq_true,c0,e0,ad,true_or,or_true]
   . right;left;simpa only [c0] using (av a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r h3
 have ay:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ m,b.tt≠ls) ->
   (j3 aa ac p true k sz ls pz ws a a.s1 e m f (lor (b5 e) (b5 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   I4 ls a1 a e (e4 m) f (lor (b5 e) (b5 f)) (lor (b3 e) (b3 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r af am h;have ab:b.tt≠ls:=am b (by simp)
   simp only [j3,e3,e0,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [d8,or_eq_true]
   rcases h with (h1 | h2) | h3
   . exfalso
     have hpor':=(m8 _ _ _ _).mp (ag a b e f post u h1).1;have ak:land a.tt b.tt<=ls:=le_trans (T9 a.tt b.tt) af
     rcases hpor' with h | h | h | h <;> first | exact n h | exact r h | exact ab h | omega
   . left
     simp only [d8,c0,e0,n5];have ⟨o,ad⟩:=av a b e f post u h2;have hpor':=(m8 _ _ _ _).mp o;have aj:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
     simp only [i _ _ aj,↓reduceIte,false_eq_true,or_eq_true,c0,e0,ad,true_or,or_true]
   . right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r af (fun x hx=>am x (by simp [hx])) h3
 have az:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->(∀ b ∈ m,b.tt≠ls) ->
   (j3 aa ac p true k sz ls pz ws a a.s1 e m f (lor (b5 e) (b5 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   I3 ls t a1 a e (e4 m) f (lor (b5 e) (b5 f)) (lor (b3 e) (b3 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r am h;have ab:b.tt≠ls:=am b (by simp)
   simp only [j3,e3,e0,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true;rw [d8,d8,or_eq_true,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [d8,c0,e0,n5];have ⟨o,ad⟩:=ag a b e f post u h1;have hpor':=(m8 _ _ _ _).mp o;have aj:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
     have ar:ls < b.tt:=lt_of_lt_of_le aj (Ce a.tt b.tt);simp only [i _ _ ar,i _ _ aj,↓reduceIte,false_eq_true,or_eq_true,c0,e0,ad,true_or,or_true]
   . right;left;simpa only [c0] using (av a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r (fun x hx=>am x (by simp [hx])) h3
 have ai:∀ m e,
   ws=e.reverse++m ->
   (i2 aa ac p true k sz ls pz ws m e (b5 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   O1 t a1 (e4 m) e (b5 e) (b3 e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a rest ih =>
   intro e u h;simp only [i2,e3,e0,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [d8,or_eq_true]
   rcases h with h1 | h2
   . left
     have an:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     have aw:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     rw [an] at h1;rw [an,aw];exact ah a e rest [] (by simpa using u) h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using u) h2
 have al:∀ m e,
   ws=e.reverse++m ->
   ls≠0 ->
   (i2 aa ac p true k sz ls pz ws m e (b5 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   O2 ls t a1 (e4 m) e (b5 e) (b3 e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons a rest ih =>
   intro e u n h;simp only [i2,e3,e0,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [d8,or_eq_true]
   rcases h with h1 | h2
   . left
     have an:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     have aw:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     rw [an] at h1;rw [an,aw];rw [e0]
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
   (i2 aa ac p true k sz ls pz ws m e (b5 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   O3 ls t a1 (e4 m) e (b5 e) (b3 e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 rest2 ih =>
   intro e u n am h;have ao:a2.tt≠ls:=am a2 (by simp)
   have ae:∀ x ∈ rest2,x.tt≠ls:=fun x hx=>am x (by simp [hx])
   simp only [i2,e3,e0,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [d8,or_eq_true]
   rcases h with h1 | h2
   . left
     have an:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     have aw:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     rw [an] at h1;rw [an,aw]
     cases hble:ble a2.tt ls
     . simp only [hble,false_eq_true,↓reduceIte]
       exact az a2 e rest2 [] (by simpa using u) n ao ae h1
     . simp only [hble,↓reduceIte]
       exact ay a2 e rest2 [] (by simpa using u) n ao (Nat.ble_eq.mp hble) ae h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using u) n ae h2
 intro h;rw [e0]
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte]
   exact ai ws [] rfl h
 . simp only [h0,false_eq_true,↓reduceIte]
   have n:ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a rest =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true;rw [e0]
    by_cases aq:beq a.tt ls=true
    . simp only [aq,↓reduceIte];rw [d8,or_eq_true]
      simp only [i2,e3,e0,any_append,or_eq_true] at h
      rcases h with h1 | h2
      . left
        exact ah a [] rest [] rfl h1
      . right
        have bc:b5 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have bd:b3 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have b0:lor 0 a.s1=b5 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have ax:a.tt ∉ rest.map J.tt:=(List.nodup_cons.mp b1).1;have ae:∀ x ∈ rest,x.tt≠ls:=fun x hx he =>
         ax (mem_map.mpr ⟨x,hx,he.trans (Nat.beq_eq.mp aq).symm⟩)
        rw [b0] at h2;rw [<- bc,<- bd];exact au rest [a] rfl n ae h2
    . simp only [aq,false_eq_true,↓reduceIte]
      exact al (a::rest) [] rfl n h
theorem Cf (pz h ls:ℕ)
  (n p:J->Bool->J->Bool->ℕ->ℕ->List J->List J->d7->ℕ->Bool)
  (o q:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool)
  (hA:∀ a b j e f post tt,
   n a (beq (land (sub pz a.c) h) h) b (beq (land (sub pz b.c) h) h) j (b5 post) e f (f3 pz h post) tt =
   o a b j (b5 post) (lor (b3 e) (b3 f)) (b3 post) e f (e4 post) tt)
  (hO:∀ a b j e f post tt,
   p a (beq (land (sub pz a.c) h) h) b (beq (land (sub pz b.c) h) h) j (b5 post) e f (f3 pz h post) tt =
   q a b j (b5 post) (lor (b3 e) (b3 f)) (b3 post) e f (e4 post) tt)
  (ws:List J) :
  H2 ls n p (f3 pz h ws)=y7 ls o q (e4 ws):=by
 have m:∀ (x:J) (xs:List J),lor (b3 xs) x.s0=b3 (x::xs):=fun x xs=>by
  change b3 xs|||x.s0=x.s0|||b3 xs;exact Nat.or_comm _ _
 have l:∀ (e f:List J) (b:J),lor (lor (b3 e) (b3 f)) b.s0=lor (b3 e) (b3 (b::f)):=fun e f b=>by
  change (b3 e|||b3 f)|||b.s0=b3 e|||(b.s0|||b3 f);rw [Nat.or_assoc,Nat.or_comm (b3 f) b.s0]
 have aa:∀ e:List J,b3 e=lor (b3 e) (b3 []):=fun e=>by change b3 e=b3 e|||0;simp
 have ad:∀ a:J,a.s0=b3 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let ck (w:J):=beq (land (sub pz w.c) h) h
 let iF (a:J) (ka:Bool) (e:List J) (k:d7):=d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (Bool.rec (ih (b::f) (lor j b.s1)) true (p a ka b kb j suf1 e f post (lor a.tt b.tt))) true (n a ka b kb j suf1 e f post (land a.tt b.tt))) k
 let iL (a:J) (ka:Bool) (e:List J) (k:d7):=d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (ih (b::f) (lor j b.s1)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (p a ka b kb j suf1 e f post tt) false (ble tt ls)) (Bool.rec (p a ka b kb j suf1 e f post (lor a.tt b.tt)) true (n a ka b kb j suf1 e f post (land a.tt b.tt))) (beq b.tt ls))) k
 let iG (a:J) (ka:Bool) (e:List J) (k:d7):=d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (Bool.rec (ih (b::f) (lor j b.s1)) true (p a ka b kb j suf1 e f post (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb j suf1 e f post tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb j suf1 e f post (land a.tt b.tt)) (beq b.tt ls))) k
 let z (a:J) (ka:Bool) (e:List J) (k:d7):=d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (ih (b::f) (lor j b.s1)) true (let tt:=lor a.tt b.tt;Bool.rec (p a ka b kb j suf1 e f post tt) false (ble tt ls))) k
 let a1 (a:J) (ka:Bool) (e:List J) (k:d7):=d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (Bool.rec (ih (b::f) (lor j b.s1)) true (p a ka b kb j suf1 e f post (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb j suf1 e f post tt) false (ble tt ls)) false (ble b.tt ls))) k
 have r:∀ a e k f j,iF a (ck a) e (f3 pz h k) f j=F1 o q a e (e4 k) f j (lor (b3 e) (b3 f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [iF,ck,f3,e4,F1] at ih ⊢;rw [hA,hO,l,ih (b::f) (lor j b.s1)];rfl
 have ab:∀ a e k f j,iL a (ck a) e (f3 pz h k) f j=K4 ls o q a e (e4 k) f j (lor (b3 e) (b3 f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [iL,ck,f3,e4,K4] at ih ⊢;rw [hA,hO,l,ih (b::f) (lor j b.s1)];rfl
 have ac:∀ a e k f j,iG a (ck a) e (f3 pz h k) f j=K3 ls o q a e (e4 k) f j (lor (b3 e) (b3 f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [iG,ck,f3,e4,K3] at ih ⊢;rw [hA,hO,l,ih (b::f) (lor j b.s1)];rfl
 have v:∀ a e k f j,z a (ck a) e (f3 pz h k) f j=I4 ls q a e (e4 k) f j (lor (b3 e) (b3 f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [z,ck,f3,e4,I4] at ih ⊢;rw [hO,l,ih (b::f) (lor j b.s1)];rfl
 have y:∀ a e k f j,a1 a (ck a) e (f3 pz h k) f j=I3 ls o q a e (e4 k) f j (lor (b3 e) (b3 f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [a1,ck,f3,e4,I3] at ih ⊢;rw [hA,hO,l,ih (b::f) (lor j b.s1)];rfl
 have u:∀ k e i,d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a ka _ rest ih e i=>Bool.rec (ih (a::e) (lor i a.s1)) true (iF a ka e rest [] i)) (f3 pz h k) e i=O1 o q (e4 k) e i (b3 e):=by
  intro k;induction k with | nil=>intro _ _;rfl | cons a rest ih=>intro e i;dsimp only [f3,e4,O1];rw [r,m,<- aa e,ih (a::e) (lor i a.s1)]
 have t:∀ k e i,d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a ka _ rest ih e i=>Bool.rec (ih (a::e) (lor i a.s1)) true (Bool.rec (Bool.rec (iG a ka e rest [] i) (iL a ka e rest [] i) (ble a.tt ls)) (iF a ka e rest [] i) (beq a.tt ls))) (f3 pz h k) e i=O2 ls o q (e4 k) e i (b3 e):=by
  intro k;induction k with | nil=>intro _ _;rfl | cons a rest ih=>intro e i;dsimp only [f3,e4,O2];rw [ac,ab,r,m,<- aa e,ih (a::e) (lor i a.s1)]
 have s:∀ k e i,d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a2 ka2 _ rest2 ih e i=>Bool.rec (ih (a2::e) (lor i a2.s1)) true (Bool.rec (a1 a2 ka2 e rest2 [] i) (z a2 ka2 e rest2 [] i) (ble a2.tt ls))) (f3 pz h k) e i=O3 ls o q (e4 k) e i (b3 e):=by
  intro k;induction k with | nil=>intro _ _;rfl | cons a2 rest2 ih=>intro e i;dsimp only [f3,e4,O3];rw [y,v,m,<- aa e,ih (a2::e) (lor i a2.s1)]
 unfold H2 y7;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a rest=>change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=_;have hF:=r a [] rest [] 0;dsimp only [iF,ck] at hF;rw [t (a::rest) [] 0,s rest [a] a.s1,hF,<- ad a];rfl
 . exact u ws [] 0
lemma Qq (n f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (ka:Bool) (b:J) (kb:Bool) (l h:ℕ) (k m:List J) (i:d7) (tt:ℕ) :
  Bool.rec
   (Bool.rec
    (G1 n f e pz j ws a b l h k m i tt)
    (v7 n f e pz j ws a b b l h k m i tt)
    kb)
   (Bool.rec
    (v7 n f e pz j ws a b a l h k m i tt)
    (o6 n f e pz false j ws a true b true l h k m i tt)
    kb)
   ka =
  o6 n f e pz false j ws a ka b kb l h k m i tt:=by
 cases ka <;> cases kb <;> simp [G1,v7,o6,e0,n5]
lemma Ra (k o f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (ka:Bool) (b:J) (kb:Bool) (m h:ℕ) (l n:List J) (i:d7) (tt:ℕ) :
  Bool.rec
   (Bool.rec
    (G3 k o f e pz j ws a b m h l n i tt)
    (v8 k o f e pz j ws a b b m h l n i tt)
    kb)
   (Bool.rec
    (v8 k o f e pz j ws a b a m h l n i tt)
    (o7 k o f e pz false j ws a true b true m h l n i tt)
    kb)
   ka =
  o7 k o f e pz false j ws a ka b kb m h l n i tt:=by
 cases ka <;> cases kb <;> simp [G3,v8,o7,e0,n5]
lemma Ch (j k f e l ls pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) :
  D5 j k f e l ls pz i ws (f3 pz f ws) =
  H2 ls
   (o6 k f e pz (beq l k) i ws)
   (o7 j k f e pz (beq l k) i ws)
   (f3 pz f ws):=by
 unfold D5
 cases h:beq l k
 . change V6 j k f e ls pz i ws (f3 pz f ws)=_
   have h1:V6 j k f e ls pz i ws (f3 pz f ws) =
    H2 ls
     (fun a ka b kb pm1 suf1 pre mid post tt =>
      Bool.rec
       (Bool.rec
        (G1 k f e pz i ws a b pm1 suf1 pre mid post tt)
        (v7 k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
       (Bool.rec
        (v7 k f e pz i ws a b a pm1 suf1 pre mid post tt)
        (o6 k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka)
     (fun a ka b kb pm1 suf1 pre mid post tt =>
      Bool.rec
       (Bool.rec
        (G3 j k f e pz i ws a b pm1 suf1 pre mid post tt)
        (v8 j k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
       (Bool.rec
        (v8 j k f e pz i ws a b a pm1 suf1 pre mid post tt)
        (o7 j k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka)
     (f3 pz f ws):=rfl
   rw [h1];have hA:(fun a ka b kb pm1 suf1 pre mid post tt =>
     Bool.rec
      (Bool.rec
       (G1 k f e pz i ws a b pm1 suf1 pre mid post tt)
       (v7 k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
      (Bool.rec
       (v7 k f e pz i ws a b a pm1 suf1 pre mid post tt)
       (o6 k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka) =
     o6 k f e pz false i ws:=by
    funext a ka b kb pm1 suf1 pre mid post tt;exact Qq ..
   have hO:(fun a ka b kb pm1 suf1 pre mid post tt =>
     Bool.rec
      (Bool.rec
       (G3 j k f e pz i ws a b pm1 suf1 pre mid post tt)
       (v8 j k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
      (Bool.rec
       (v8 j k f e pz i ws a b a pm1 suf1 pre mid post tt)
       (o7 j k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka) =
     o7 j k f e pz false i ws:=by
    funext a ka b kb pm1 suf1 pre mid post tt;exact Ra ..
   rw [hA,hO]
 . rfl
abbrev f5 (guard:ℕ) (isOr:Bool) (a b:J):J :=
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
noncomputable abbrev y4 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) (isOr:Bool) (a b:J) (pre mid post:List J):Bool :=
 e9 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (e9 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e9 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e9 (xor zlo zhi) fun zs1 =>
    e9 (land zlo zs1) fun zs0 =>
    e9 (lor (lor (lor (b3 pre) (b3 mid)) (b3 post)) zs0) fun base0 =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     Bool.rec (Bool.rec (Bool.rec false (e9 (sub pz0 b.c) fun pzb=>Bool.rec false (Bool.rec false (e9 (xor zs1 zs0) fun za0=>Bool.rec (i4 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i7 (e4 post)) fun m=>e8 pre m fun r=>next tt pzb (nw::b::r)) (i5 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i7 (e4 post)) fun m=>e8 pre m fun r=>next tt pzb (nw::b::r)) isOr) (Bool.rec (k9 tt ws) (l3 cell tt ws) isOr)) (beq (land pzb guard) guard)) (beq (lor base0 b.s0) m60)) true (Bool.rec false (e9 (sub pz0 a.c) fun pza=>Bool.rec false (Bool.rec false (e9 (xor zs1 zs0) fun za0=>Bool.rec (i4 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i7 (e4 post)) fun m=>e8 pre m fun r=>next tt pza (nw::a::r)) (i5 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i7 (e4 post)) fun m=>e8 pre m fun r=>next tt pza (nw::a::r)) isOr) (Bool.rec (k9 tt ws) (l3 cell tt ws) isOr)) (beq (land pza guard) guard)) (beq (lor base0 a.s0) m60))) true (e9 (lor (lor (b5 pre) (b5 mid)) (b5 post)) fun other1=>Bool.rec false (e9 (xor zs1 zs0) fun za0=>Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec (i4 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i7 (e4 post)) fun m=>e8 pre m fun r=>next tt pz0 (nw::r)) (i5 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i7 (e4 post)) fun m=>e8 pre m fun r=>next tt pz0 (nw::r)) isOr) (Bool.rec (k9 tt ws) (l3 cell tt ws) isOr)) (M5 m60 zs0 zs1 za0 pre mid (e4 post))) (Bool.rec (beq (lor other1 za0) m60) true (beq (lor other1 zs0) m60))) (beq (lor other1 zs1) m60)))
   (beq (land pz0 guard) guard)
noncomputable abbrev y5 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) (isOr:Bool) (a b:J) (pre mid post:List J):Bool :=
 e9 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (e9 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e9 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e9 (xor zlo zhi) fun zs1 =>
    e9 (lor (lor (lor (b5 pre) (b5 mid)) (b5 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->List J->Bool):Bool :=
      Bool.rec false (e9 (land zlo zs1) fun zs0=>e9 (xor zs1 zs0) fun za0=>Bool.rec (i4 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i7 (e4 post)) fun m=>e8 pre m fun r=>k nw r) (i5 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i7 (e4 post)) fun m=>e8 pre m fun r=>k nw r) isOr) (Bool.rec (k9 tt ws) (l3 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (e9 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (p0 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (Bool.rec false (e9 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (e9 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
theorem Tw (o l e f sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (ag:succ sz=f) :
  D5 o l e (shiftRight e 5) (b3 ws) ls pz m ws (f3 pz e ws)=true ->
   (i2 o l e true f sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have a1:ble (sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1<=f;omega)
 have z:ble sz f=true:=Nat.ble_eq.mpr (by omega)
 have y:ble (succ sz) f=true:=Nat.ble_eq.mpr (by omega)
 have ab:beq sz f=false:=by cases h:beq sz f with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have aa:beq (succ sz) f=true:=Nat.beq_eq.mpr ag;have a2:beq (succ (succ sz)) f=false:=by cases h:beq (succ (succ sz)) f with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (p:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h8 ls a.tt b.tt (if p then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if p then o7 o l e (shiftRight e 5) pz (beq (b3 ws) l) m ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (b5 j) (b5 k)) (b5 i) j k (f3 pz e i) (lor a.tt b.tt)
    else o6 l e (shiftRight e 5) pz (beq (b3 ws) l) m ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (b5 j) (b5 k)) (b5 i) j k (f3 pz e i) (land a.tt b.tt))=true ->
   (j1 o l e true f sz ls pz ws a b a.s1 b.s1 (lor (b5 j) (b5 k)) (g8 j k i) i p).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro p a b j k i t n h
  cases p <;> (
   simp only [o6,o7,false_eq_true,↓reduceIte] at n h;obtain ⟨ah,h⟩:=f7 h;rw [d8,d8,d8,or_eq_true,or_eq_true,or_eq_true] at h;unfold j1;simp only [false_eq_true,↓reduceIte,n,ah,Bool.not_true,a1,z,y,ab,aa,a2,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    k3,any_append,j9,k0,or_eq_true]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f7 h1
     first | unfold H0 at h1 | unfold H4 at h1
     obtain ⟨hf,h1⟩:=f7 h1;simp only [k3] at hb
     (first | unfold i4 at h1 | unfold i5 at h1)
     simp only [j5,n0] at h1;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true];left;left;left;exact and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f7 h2;obtain ⟨hb,h2⟩:=f7 h2
     simp only [k3] at hb
     first | unfold A9 at h2 | unfold B1 at h2
     obtain ⟨af,h2⟩:=f7 h2;obtain ⟨u,h2⟩:=f7 h2;simp only [k3] at u;obtain ⟨r,h2⟩:=f7 h2;obtain ⟨hf,h2⟩:=f7 h2
     (first | unfold i4 at h2 | unfold i5 at h2);simp only [j5,n0] at h2
     simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true]
     first
     | (have hd:=x7 l (f5 e false a b) a j k (f3 pz e i);simp only [f5,false_eq_true,↓reduceIte,n0] at hd;rw [hd] at r)
     | (have hd:=x7 l (f5 e true a b) a j k (f3 pz e i);simp only [f5,false_eq_true,↓reduceIte,n0] at hd;rw [hd] at r)
     left;left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨af,hb⟩,u⟩,and_eq_true_iff.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f7 h3;obtain ⟨hb,h3⟩:=f7 h3
     simp only [k3] at hb
     first | unfold A9 at h3 | unfold B1 at h3
     obtain ⟨ae,h3⟩:=f7 h3;obtain ⟨u,h3⟩:=f7 h3;simp only [k3] at u;obtain ⟨r,h3⟩:=f7 h3;obtain ⟨hf,h3⟩:=f7 h3
     (first | unfold i4 at h3 | unfold i5 at h3);simp only [j5,n0] at h3
     simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true]
     first
     | (have hd:=x7 l (f5 e false a b) b j k (f3 pz e i);simp only [f5,false_eq_true,↓reduceIte,n0] at hd;rw [hd] at r)
     | (have hd:=x7 l (f5 e true a b) b j k (f3 pz e i);simp only [f5,false_eq_true,↓reduceIte,n0] at hd;rw [hd] at r)
     left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨ae,hb⟩,u⟩,and_eq_true_iff.mpr ⟨r,h3⟩⟩
   . obtain ⟨ad,h4⟩:=f7 h4
     have x:b3 ws=l:=Nat.beq_eq.mp ad
     first | unfold V0 at h4 | unfold V2 at h4
     obtain ⟨v,h4⟩:=f7 h4;obtain ⟨ac,h4⟩:=f7 h4;obtain ⟨hf,h4⟩:=f7 h4
     conv at ac=>arg 1;arg 1;rw [<- x]
     (first | unfold i4 at h4 | unfold i5 at h4);simp only [j5,n0] at h4
     simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true]
     first
     | (have hc:=(L8 (f5 e false a b) a b j k i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- t] at hc;rw [hc] at ac)
     | (have hc:=(L8 (f5 e true a b) a b j k i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- t] at hc;rw [hc] at ac)
     right;exact and_eq_true_iff.mpr ⟨v,and_eq_true_iff.mpr ⟨ac,h4⟩⟩)
 rw [Ch];rw [Cf pz e ls _ _
  (fun a b pm1 suf1 _ _ j k i tt=>o6 l e (shiftRight e 5) pz (beq (b3 ws) l) m ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) pm1 suf1 j k (f3 pz e (i7 i)) tt)
  (fun a b pm1 suf1 _ _ j k i tt=>o7 o l e (shiftRight e 5) pz (beq (b3 ws) l) m ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) pm1 suf1 j k (f3 pz e (i7 i)) tt)
  (fun a b pm1 j k i tt=>by simp only [j8])
  (fun a b pm1 j k i tt=>by simp only [j8])
  ws]
 exact U7 o l e f sz ls pz m ws _ _
  (fun a b j k i t n h=>q false a b j k i t n (by simpa only [j8,false_eq_true,↓reduceIte] using h))
  (fun a b j k i t n h=>q true a b j k i t n (by simpa only [j8,↓reduceIte] using h))
theorem Tv (o q f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J) :
  I1 o q f (shiftRight f 5) ls pz m ws (e4 ws)=true ->
   (i2 o q f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:ble (sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1<=e;omega)
 have u:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have t:ble (succ e) e=false:=by cases h:ble (succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have y:beq e e=true:=Nat.beq_eq.mpr rfl;have x:beq (succ e) e=false:=by cases h:beq (succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h8 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   y4 o q f pz m ws n a b j k i=true ->
   (j1 o q f true e e ls pz ws a b a.s1 b.s1 (lor (b5 j) (b5 k)) (g8 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [y4,false_eq_true,↓reduceIte] at l h;rw [c0] at h;obtain ⟨ab,h⟩:=f7 h;rw [c0,c0,c0,c0,c0,d8,d8,or_eq_true,or_eq_true] at h;unfold j1;simp only [false_eq_true,↓reduceIte,l,ab,Bool.not_true,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    k3,any_append,any_nil,j9,k0,or_eq_true]
   rcases h with h1 | h2 | h3
   . rw [c0] at h1;obtain ⟨hb,h1⟩:=f7 h1;simp only [k3] at hb;rw [c0] at h1
     obtain ⟨z,h1⟩:=f7 h1;simp only [k3] at z;obtain ⟨a1,h1⟩:=f7 h1;obtain ⟨hf,h1⟩:=f7 h1
     (first | unfold i4 at h1 | unfold i5 at h1);simp only [c0,j5,j8] at h1
     simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,j9,k0,or_eq_true,Bool.or_false]
     first
     | (have hd:=M1 q (f5 f false a b) j k (e4 i);simp only [f5,false_eq_true,↓reduceIte,j8] at hd;rw [hd] at a1)
     | (have hd:=M1 q (f5 f true a b) j k (e4 i);simp only [f5,false_eq_true,↓reduceIte,j8] at hd;rw [hd] at a1)
     rw [d8] at z;left;left;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨hb,z⟩,and_eq_true_iff.mpr ⟨a1,h1⟩⟩
   . obtain ⟨r,h2⟩:=f7 h2;rw [c0] at h2
     obtain ⟨aa,h2⟩:=f7 h2;obtain ⟨hf,h2⟩:=f7 h2;rw [c0] at h2;(first | unfold i4 at h2 | unfold i5 at h2);simp only [c0,j5,j8] at h2;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,j9,k0,or_eq_true,Bool.or_false]
     first
     | (have hc:=(x8 (f5 f false a b) a j k i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     | (have hc:=(x8 (f5 f true a b) a j k i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     left;right;exact and_eq_true_iff.mpr ⟨aa,and_eq_true_iff.mpr ⟨r,h2⟩⟩
   . obtain ⟨r,h3⟩:=f7 h3;rw [c0] at h3
     obtain ⟨a2,h3⟩:=f7 h3;obtain ⟨hf,h3⟩:=f7 h3;rw [c0] at h3;(first | unfold i4 at h3 | unfold i5 at h3);simp only [c0,j5,j8] at h3;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,j9,k0,or_eq_true,Bool.or_false]
     first
     | (have hc:=(x8 (f5 f false a b) b j k i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     | (have hc:=(x8 (f5 f true a b) b j k i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     right;exact and_eq_true_iff.mpr ⟨a2,and_eq_true_iff.mpr ⟨r,h3⟩⟩)
 unfold I1;exact U7 o q f e e ls pz m ws _ _
  (fun a b j k i hws l h=>p false a b j k i hws l (by simpa only [y4,c0,false_eq_true,↓reduceIte] using h))
  (fun a b j k i hws l h=>p true a b j k i hws l (by simpa only [y4,c0,↓reduceIte] using h))
theorem Tx (m q f e sz ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J)
  (hsz:succ sz < e) :
  I2 m q f (shiftRight f 5) ls pz (beq (succ (succ sz)) e) k ws (e4 ws)=true ->
   (i2 m q f true e sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have v:ble (sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1<=e;omega)
 have u:ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have t:ble (succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:beq (succ sz) e=false:=by cases h:beq (succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (l:Bool) a b n o i,
   ws=n.reverse++a::(o.reverse++b::i) ->
   h8 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   y5 m q f e sz pz k ws l a b n o i=true ->
   (j1 m q f true e sz ls pz ws a b a.s1 b.s1 (lor (b5 n) (b5 o)) (g8 n o i) i l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b n o i _ j h
  cases l <;> (
   simp only [y5,false_eq_true,↓reduceIte] at j h;rw [c0] at h;obtain ⟨a2,h⟩:=f7 h;rw [c0,c0,c0,c0,d8,d8,d8,or_eq_true,or_eq_true,or_eq_true] at h;unfold j1;simp only [false_eq_true,↓reduceIte,j,a2,Bool.not_true,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    k3,any_append,j9,k0,or_eq_true]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f7 h1;obtain ⟨hf,h1⟩:=f7 h1
     simp only [k3] at hb;rw [c0,c0] at h1;(first | unfold i4 at h1 | unfold i5 at h1);simp only [c0,j5,j8] at h1;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true];left;left;left;exact and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f7 h2;simp only [k3] at hb;rw [c0] at h2;obtain ⟨a1,h2⟩:=f7 h2;obtain ⟨hf,h2⟩:=f7 h2
     rw [c0,c0] at h2;(first | unfold i4 at h2 | unfold i5 at h2);simp only [c0,j5,j8] at h2;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true];left;left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨a1,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f7 h3;simp only [k3] at hb;rw [c0] at h3;obtain ⟨z,h3⟩:=f7 h3;obtain ⟨hf,h3⟩:=f7 h3
     rw [c0,c0] at h3;(first | unfold i4 at h3 | unfold i5 at h3);simp only [c0,j5,j8] at h3;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true];left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨z,hb⟩,h3⟩
   . rw [c0] at h4;obtain ⟨r,h4⟩:=f7 h4;obtain ⟨hf,h4⟩:=f7 h4
     rw [c0,c0] at h4;(first | unfold i4 at h4 | unfold i5 at h4);simp only [c0,j5,j8] at h4;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true];right;rw [and_eq_true];refine ⟨r,?_⟩
     cases hc:beq (succ (succ sz)) e
     . simp only [hc,false_eq_true,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨aa,h4⟩:=f7 h4;exact and_eq_true_iff.mpr ⟨aa,h4⟩)
 unfold I2;exact U7 m q f e sz ls pz k ws _ _
  (fun a b n o i hws j h=>p false a b n o i hws j (by simpa only [y5,c0,false_eq_true,↓reduceIte] using h))
  (fun a b n o i hws j h=>p true a b n o i hws j (by simpa only [y5,c0,↓reduceIte] using h))
theorem Tk (i target k j f k2:ℕ) (p:Bool×h7) :
  j2 i target k j f (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (r9 target p.2.ws||(q9 i j f (succ (succ k2)) p).any
    (fun q=>j2 i target k j f (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases hnb:p.1
 . unfold j2 q9
   simp only [hnb,false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,M3];unfold N3;simp only [c0,d8,N6,l5,or_eq_true];intro h
   rcases h with hg | e
   . exact Or.inl hg
   . right
     obtain ⟨m,e⟩:=f7 e;obtain ⟨l,e⟩:=f7 e;simp only [l,↓reduceIte,List.any_map,Function.comp_def]
     cases hsz:beq (g4 p.2.ws) (succ (succ (succ (succ k2))))
     . rw [hsz] at e
       have s:g4 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=Nat.ble_eq.mp m;have hne:g4 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw [Nat.beq_eq.mpr he] at hsz;cases hsz
        omega
       rw [Co i j f (succ (succ (succ k2))) (g4 p.2.ws) p.2.ls p.2.pz _ p.2.ws s] at e;exact e
     . rw [hsz] at e
       rw [Nat.beq_eq.mp hsz];rw [M4 i j f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold j2 q9
   simp only [hnb,↓reduceIte,Bool.not_true,Bool.false_or,M3];unfold N7;simp only [c0,d8,N6,Dg,Dc,l5,or_eq_true];intro h
   rcases h with hg | e
   . exact Or.inl hg
   . right
     obtain ⟨m,e⟩:=f7 e;have hle_all:g4 p.2.ws<=succ (succ (succ (succ k2))):=Nat.ble_eq.mp m
     cases hszT:beq (g4 p.2.ws) (succ (succ (succ (succ k2))))
     . rw [hszT] at e
       simp only [hszT,↓reduceIte,false_eq_true,any_append,List.any_map,Function.comp_def,or_eq_true];have hneT:g4 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw [Nat.beq_eq.mpr he] at hszT;cases hszT
       cases hsz0:beq (g4 p.2.ws) (succ (succ (succ k2)))
       . rw [hsz0] at e
         have hne0:g4 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw [Nat.beq_eq.mpr he] at hsz0;cases hsz0
         cases hsz1:beq (succ (g4 p.2.ws)) (succ (succ (succ k2)))
         . rw [hsz1] at e
           rw [or_eq_true] at e;have hne1:succ (g4 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw [Nat.beq_eq.mpr he] at hsz1;cases hsz1
           have r:succ (g4 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases e with hb | hu
           . left;exact Tx i j f (succ (succ (succ k2))) (g4 p.2.ws) p.2.ls p.2.pz _ p.2.ws r hb
           . right;exact U8 i j f (c7 false p.2.ws) (succ (succ (succ k2))) (g4 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw [hsz1] at e
           rw [or_eq_true] at e;have n:succ (g4 p.2.ws)=succ (succ (succ k2)):=Nat.beq_eq.mp hsz1
           rcases e with hb | hu
           . left;exact Tw i j f (succ (succ (succ k2))) (g4 p.2.ws) p.2.ls p.2.pz _ p.2.ws n (by simpa [l5] using hb)
           . right;exact U8 i j f (c7 false p.2.ws) (succ (succ (succ k2))) (g4 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw [hsz0] at e
         rw [or_eq_true] at e;have o:g4 p.2.ws=succ (succ (succ k2)):=Nat.beq_eq.mp hsz0
         rcases e with hb | hu
         . left;rw [o];exact Tv i j f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have t:false=ble (succ (g4 p.2.ws)) (succ (succ (succ k2))):=by
            cases hb2:ble (succ (g4 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=Nat.ble_eq.mp hb2;omega
           exact U8 i j f (c7 false p.2.ws) (succ (succ (succ k2))) (g4 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) t p.2.ws [] hu
     . rw [hszT] at e
       obtain ⟨l,e⟩:=f7 e;simp only [hszT,l,↓reduceIte,List.any_map,Function.comp_def];rw [Nat.beq_eq.mp hszT];rw [M4 i j f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
theorem Bq (i target f l e k2:ℕ) (ps:List (Bool×h7))
  (k:ps.all (fun p=>!r9 target p.2.ws)=true)
  (j:(ps.flatMap (q9 i l e (succ (succ k2)))).all
   (fun q=>!j2 i target f l e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!j2 i target f l e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at k j ⊢;intro p hp;have hg:r9 target p.2.ws=false:=by simpa using k p hp
 rw [Bool.not_eq_true']
 cases h:j2 i target f l e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso
   have m:=Tk i target f l e k2 p h;rw [hg,Bool.false_or,List.any_eq_true] at m;obtain ⟨q,hq,n⟩:=m;have hm:q ∈ ps.flatMap (q9 i l e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩
   have:=j q hm
   simp [n] at this
theorem Bv (h target f k e k2:ℕ) (rs:List h7)
  (j:rs.all (fun s=>!r9 target s.ws)=true)
  (i:(rs.flatMap (fun s=>q9 h k e (succ (succ k2)) (true,s))).all
   (fun q=>!j2 h target f k e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!j2 h target f k e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Bq h target f k e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using j)
  (by simpa [List.flatMap_map,Function.comp] using i)
 simpa [List.all_map,Function.comp] using h1
def f1 (ws:List J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def u9 (h e f k:ℕ) (l:List J):Bool:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub f (f1 l)) e) e&&beq (c7 (!beq l.length (k+1)) l) h&&(if beq l.length k then p0 h l else true)
end FastEval
section Soundness
def H7 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,b7 x l<=1/\(b7 x l=1->P l)
structure d9 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=p5 pairs w.tt
 hhi:w.hi=p4 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:H7 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:H7 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=m1 lanes.length^^^w.c
lemma l8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d9 M pairs lanes w) :
  H7 w.c lanes.length (fun l=>f2 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q4 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,n3];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=W1 i f;refine ⟨h1,fun he=>(r6 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (h ha)
 . exact Or.inr (e hb)
lemma m0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d9 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,q6,q5];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma l7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d9 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,q6,q5];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma t6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d9 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_xor,q6,q5];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Sl {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d9 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_xor,Nat.testBit_land]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Ul {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d9 M pairs lanes a) (hb:d9 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d9 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m1 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q0,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Uh]
 . rw [ha.hhi,hb.hhi,Uf]
 . refine ⟨q4 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [n3];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=W1 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q0]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨r4 ha.hb.1,fun l hl=>?_⟩
   rw [r7];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=N5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q0,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Uq {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d9 M pairs lanes a) (hb:d9 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d9 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m1 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q7,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Uo]
 . rw [ha.hhi,hb.hhi,Un]
 . refine ⟨r4 ha.ha.1,fun l hl=>?_⟩
   rw [r7];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=N5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q7,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q4 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [n3];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=W1 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q7]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,x9 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,x9 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Um {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:J}
  (i:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (e:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:d9 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  d9 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub;simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢;revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Ui (fun pq h=>(i pq h).1)]
 . rw [ha.hhi,Ug (fun pq h=>(i pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,q6,q5]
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
   dsimp only;rw [G6 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩;have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [G6 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
 . exact ha.hnc
lemma Sx {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (s:∀ p ∈ lanes,p.1≠0)
  (ha:d9 M pairs lanes a) (hb:d9 M pairs lanes b)
  (i:pz < 64^lanes.length)
  (f:∀ l < lanes.length,32<=b7 pz l)
  (q:∀ l < lanes.length,b7 pz l<=62)
  (m:Bool) :
  (if m then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have j:∀ (w:J),d9 M pairs lanes w->∀ l < lanes.length,¬(b7 w.a l=1/\b7 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩;have v:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact s _ v (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ Cr (U0 _) (l8 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ Cr (U0 _) (l8 hb).1;have r:a.c < 64^lanes.length:=(l8 ha).1;have hbc_lt:b.c < 64^lanes.length:=(l8 hb).1;have hadd:=T0 lanes.length pz (a.c&&&b.c) i (r4 r) (fun l hl=>by
  rw [r7];have:=q l hl;have:=((l8 ha).2 l hl).1;have:=((l8 hb).2 l hl).1
  have:=(N5 (by omega:b7 a.c l<=1) (by omega:b7 b.c l<=1)).1;omega)
 cases m <;> simp only [↓reduceIte,false_eq_true,h9,i0]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have k:d < 64^lanes.length:=q4 (r4 ha.ha.1) (r4 hb.ha.1);have h:zc < 64^lanes.length:=q4 (q4 ha.ha.1 hb.ha.1) (r4 ha.hb.1);have e:∀ l < lanes.length,b7 d l<=1/\b7 d l+b7 (a.c&&&b.c) l=b7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=j a ha l hl;have h6:=j b hb l hl;have hbit:=Sn h1 h2 h3 h4 h5 h6;have o:b7 a.nc l=1^^^(b7 a.a l|||b7 a.b l):=by
     rw [ha.hnc,ha.hc,G9,F8 _ _ hl,n3]
    have n:b7 b.nc l=1^^^(b7 b.a l|||b7 b.b l):=by
     rw [hb.hnc,hb.hc,G9,F8 _ _ hl,n3]
    have u:b7 a.c l=b7 a.a l|||b7 a.b l:=by rw [ha.hc,n3]
    have t:b7 b.c l=b7 b.a l|||b7 b.b l:=by rw [hb.hc,n3]
    simpa [d,zc,n3,r7,o,n,u,t] using hbit
   have hsub1:=k4 lanes.length pz d i k (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have hsub2:=k4 lanes.length (pz+(a.c&&&b.c)) zc hadd.1 h (fun l hl=>by
    rw [hadd.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Cd lanes.length _ _ hsub1.1 hsub2.1 (fun l hl=>by
    change b7 (pz - d) l=b7 (pz+(a.c&&&b.c) - zc) l;rw [hsub1.2 l hl,hsub2.2 l hl,hadd.2 l hl]
    have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have k:d < 64^lanes.length:=q4 (r4 ha.hb.1) (r4 hb.hb.1);have h:zc < 64^lanes.length:=q4 (r4 ha.ha.1) (q4 ha.hb.1 hb.hb.1);have e:∀ l < lanes.length,b7 d l<=1/\b7 d l+b7 (a.c&&&b.c) l=b7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=j a ha l hl;have h6:=j b hb l hl;have hbit:=Sv h1 h2 h3 h4 h5 h6;have o:b7 a.nc l=1^^^(b7 a.a l|||b7 a.b l):=by
     rw [ha.hnc,ha.hc,G9,F8 _ _ hl,n3]
    have n:b7 b.nc l=1^^^(b7 b.a l|||b7 b.b l):=by
     rw [hb.hnc,hb.hc,G9,F8 _ _ hl,n3]
    have u:b7 a.c l=b7 a.a l|||b7 a.b l:=by rw [ha.hc,n3]
    have t:b7 b.c l=b7 b.a l|||b7 b.b l:=by rw [hb.hc,n3]
    simpa [d,zc,n3,r7,o,n,u,t] using hbit
   have hsub1:=k4 lanes.length pz d i k (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have hsub2:=k4 lanes.length (pz+(a.c&&&b.c)) zc hadd.1 h (fun l hl=>by
    rw [hadd.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Cd lanes.length _ _ hsub1.1 hsub2.1 (fun l hl=>by
    change b7 (pz - d) l=b7 (pz+(a.c&&&b.c) - zc) l;rw [hsub1.2 l hl,hsub2.2 l hl,hadd.2 l hl]
    have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Qr {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d9 M pairs lanes a) (hb:d9 M pairs lanes b) (e:Bool) :
  ∀ l < lanes.length,
   let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b7 (a.c&&&b.c) l<=b7 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,false_eq_true,r7,n3]
 . exact Rh h1 h2 h3 h4
 . exact Rr h1 h2 h3 h4
lemma Ub (M p q a b z:ℕ) (hz:z ∈ e5 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Uk (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ f4 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [f4,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma C9 (M p q a b z:ℕ) (hz:z ∈ e5 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Tr (M p q a b z:ℕ) (hz:z ∈ e5 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma C3 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List J} (f:∀ w ∈ ws,d9 M pairs lanes w)
  (h:i3 (e5 M) (f4 M) target nu zs (ws.map J.tt).toFinset) :
  c7 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [k8,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have i:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Qh (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    i (Ub M pairs[r].1 pairs[r].2) (Uk M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [l7 (f w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e3 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at e;rw [l7 (f w hw)] at e;simp [hr] at e
lemma T5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List J} (f:∀ w ∈ ws,d9 M pairs lanes w)
  (h:i3 (e5 M) (f4 M) target 0 zs (ws.map J.tt).toFinset) :
  c7 false ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [k8,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have i:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩;obtain ⟨t,ht,hd⟩:=Qi (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    i (C9 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [m0 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e3 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at e;rw [m0 (f w hw)] at e;simp [hr] at e
lemma A6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (j:(ws.map J.tt).Nodup)
  (i:∀ w ∈ ws,d9 M pairs lanes w)
  (h:i3 (e5 M) (f4 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  c7 false ws=2^pairs.length - 1:=by
 have hcard_le:=m7 h;rw [List.toFinset_card_of_nodup j,List.length_map,hc] at hcard_le;have f:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r;rw [k8,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have l:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩;obtain ⟨t,ht,hd⟩:=T4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    l (C9 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup j,List.length_map,hc,f])
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [m0 (i w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e3 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at e;rw [m0 (i w hw)] at e;simp [hr] at e
theorem S7 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),i3 (e5 M) (f4 M) target nu zs s->s.card=zs.length ->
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
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have hpr:=hp _ (List.getElem_mem hr);obtain ⟨w,hw,hd⟩:=T4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (C9 M pairs[r].1 pairs[r].2) q j
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases C9 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases C9 M pairs[r].1 pairs[r].2 a b w hz a2 with h1 | h2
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
                rcases Tr M pairs[r].1 pairs[r].2 a b w hz a1 with h1 | h2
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
    have hpr:=hp _ (List.getElem_mem hr);obtain ⟨w,hw,hd⟩:=T4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (C9 M pairs[r].1 pairs[r].2) q j
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [ag,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma Bx {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List J) (j:∀ w ∈ ws,d9 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (l:Disjoint R S)
  (t:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  p0 (2^pairs.length - 1) ws=true:=by
 rw [V4,and_eq_true]
 set m60:=2^pairs.length - 1
 set once:=m60^^^g3 ws
 have q:∀ w ∈ ws,land once w.s0≠0->w.tt ∈ R:=by
  intro w hw s;have v:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra hno;push Not at hno
   apply s;apply Nat.eq_of_testBit_eq;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (hno r)
   rw [h9,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=v;rw [Nat.testBit_land,and_eq_true] at e;have hws0:=e.2;rw [m0 (j w hw)] at hws0;split_ifs at hws0 with hr;rw [and_eq_true,Bool.not_eq_true'] at hws0;have h:w.s1.testBit r=true:=by rw [l7 (j w hw)];simp [hr,hws0.1,hws0.2]
  have i:(g3 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hr,decide_true] at ho
   cases hd:(g3 ws).testBit r <;> simp [hd] at ho ⊢
  rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
  . obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
    have hw'_s1:w'.s1.testBit r=true:=by rw [l7 (j w' hw')];simp [hr,f,k]
    have heq:=M0 ws r i w hw w' hw' h hw'_s1;exact heq ▸ hu
  . exfalso
    obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l7 (j w' hw')];simp [hr,f,k]
    have heq:=M0 ws r i w hw w' hw' h hw'_s1;rw [<- heq,hws0.1] at f;cases f
 have p:∀ w ∈ ws,land once w.a0≠0->w.tt ∈ S:=by
  intro w hw s;have v:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra hno;push Not at hno
   apply s;apply Nat.eq_of_testBit_eq;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (hno r)
   rw [h9,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=v;rw [Nat.testBit_land,and_eq_true] at e;have hwa0:=e.2;rw [t6 (j w hw)] at hwa0;split_ifs at hwa0 with hr;rw [and_eq_true,Bool.not_eq_true'] at hwa0;have h:w.s1.testBit r=true:=by rw [l7 (j w hw)];simp [hr,hwa0.1,hwa0.2]
  have i:(g3 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hr,decide_true] at ho
   cases hd:(g3 ws).testBit r <;> simp [hd] at ho ⊢
  rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
  . exfalso
    obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l7 (j w' hw')];simp [hr,f,k]
    have heq:=M0 ws r i w hw w' hw' h hw'_s1;rw [<- heq,hwa0.1] at f;cases f
  . obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
    have hw'_s1:w'.s1.testBit r=true:=by rw [l7 (j w' hw')];simp [hr,f,k]
    have heq:=M0 ws r i w hw w' hw' h hw'_s1;exact heq ▸ hu
 constructor
 . rw [List.all_eq_true];intro w hw
   unfold D3;rw [or_eq_true]
   by_cases h1:land once w.s0=0
   . exact Or.inl (Nat.beq_eq.mpr h1)
   . right;apply Nat.beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp l (q w hw h1) (p w hw h2)
 . rw [Nat.beq_eq];apply Nat.eq_of_testBit_eq;intro r
   rw [Rv,Nat.testBit_two_pow_sub_one]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,List.any_eq_true]
     rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
       refine ⟨w,hw,?_⟩;have m:beq (land once w.a0) 0=true:=Nat.beq_eq.mpr (by
        by_contra s;exact Finset.disjoint_left.mp l hu (p w hw s))
       unfold w7;simp only [m,↓reduceIte]
       by_cases n:beq (land once w.s0) 0=true
       . simp only [n,↓reduceIte];rw [l7 (j w hw)];simp [hr,f,k]
       . simp only [n,false_eq_true,↓reduceIte];rw [m0 (j w hw)];simp [hr,f,k]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
       refine ⟨w,hw,?_⟩;have n:beq (land once w.s0) 0=true:=Nat.beq_eq.mpr (by
        by_contra s;exact Finset.disjoint_right.mp l hu (q w hw s))
       unfold w7;simp only [n,↓reduceIte]
       by_cases m:beq (land once w.a0) 0=true
       . simp only [m,↓reduceIte];rw [l7 (j w hw)];simp [hr,f,k]
       . simp only [m,false_eq_true,↓reduceIte];rw [t6 (j w hw)];simp [hr,f,k]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(w7 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,o⟩:=List.any_eq_true.mp ha
       unfold w7 at o;split_ifs at o
       . rw [l7 (j w hw)] at o;simp [hr] at o
       . rw [t6 (j w hw)] at o;simp [hr] at o
       . rw [m0 (j w hw)] at o;simp [hr] at o
lemma T1 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (j:(ws.map J.tt).Nodup)
  (i:∀ w ∈ ws,d9 M pairs lanes w)
  (h:i3 (e5 M) (f4 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  p0 (2^pairs.length - 1) ws=true:=by
 have hcard_le:=m7 h;rw [List.toFinset_card_of_nodup j,List.length_map,hc] at hcard_le
 by_cases htight:zs.length+1=k
 . have hcut0:=A6 hp j i h (Nat.le_refl _) (by omega)
   refine Bx ws i (ws.map J.tt).toFinset ∅ (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have hbit:=congrArg (fun x=>x.testBit r) hcut0;rw [k8,Nat.testBit_two_pow_sub_one] at hbit;simp only [hr,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,e⟩:=hbit;change w.s0.testBit r=true at e;rw [m0 (i w hw)] at e;simp only [hr,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at e;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have l:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,f,m⟩ :=
    S7 hp zs nu (ws.map J.tt).toFinset h (by rw [List.toFinset_card_of_nodup j,List.length_map,hc,l])
   exact Bx ws i R S hR hS f m
lemma Rw {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw:J} {r:List J} (v:((nw::r).map J.tt).Nodup)
  (t:∀ w ∈ nw::r,d9 M pairs lanes w)
  (h:i3 (e5 M) (f4 M) target nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (c7 true r) nw.s0) (2^pairs.length - 1) ||
   beq (lor (c7 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have hcard_le:=m7 h;rw [List.toFinset_card_of_nodup v,List.length_map,hc] at hcard_le;have n:∃ R S:Finset ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have hcut0:=A6 hp v t h (Nat.le_refl _) (by omega)
    refine ⟨((nw::r).map J.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have hbit:=congrArg (fun x=>x.testBit i) hcut0;rw [k8,Nat.testBit_two_pow_sub_one] at hbit;simp only [hi,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,j⟩:=hbit;change w.s0.testBit i=true at j;rw [m0 (t w hw)] at j;simp only [hi,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at j;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),j.1,j.2⟩
  . exact S7 hp zs nu _ h (by rw [List.toFinset_card_of_nodup v,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,s,q⟩:=n;have hwf_nw:=t nw (by simp)
 have e:∀ w ∈ r,d9 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have p:∀ i,pairs.length<=i->(c7 true r).testBit i=false:=fun i hi=>by
  rw [k8];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l7 (e w hw)];simp [show ¬ i < pairs.length by omega]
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
       . left;rw [k8,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l7 (e w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
       rcases mem_cons.mp hw with rfl | f
       . exact absurd hu (Finset.disjoint_left.mp s o)
       . left;rw [k8,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l7 (e w f)];simp [hi,m,l]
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
       . left;rw [k8,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l7 (e w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
       rcases mem_cons.mp hw with rfl | f
       . right;rw [t6 hwf_nw];simp [hi,m,l]
       . left;rw [k8,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l7 (e w f)];simp [hi,m,l]
   . simp only [hi,decide_false,p i (Nat.le_of_not_lt hi),Bool.false_or]
     rw [t6 hwf_nw];simp [hi]
lemma Cn {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw kw:J} {r:List J} (v:((nw::kw::r).map J.tt).Nodup)
  (q:∀ w ∈ nw::kw::r,d9 M pairs lanes w)
  (h:i3 (e5 M) (f4 M) target nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  z5 (2^pairs.length - 1) (c7 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have hcard_le:=m7 h;rw [List.toFinset_card_of_nodup v,List.length_map,hc] at hcard_le;have o:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have hcut0:=A6 hp v q h (Nat.le_refl _) (by omega)
    refine ⟨((nw::kw::r).map J.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have hbit:=congrArg (fun x=>x.testBit i) hcut0;rw [k8,Nat.testBit_two_pow_sub_one] at hbit;simp only [hi,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,j⟩:=hbit;change w.s0.testBit i=true at j;rw [m0 (q w hw)] at j;simp only [hi,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at j;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),j.1,j.2⟩
  . exact S7 hp zs nu _ h (by rw [List.toFinset_card_of_nodup v,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,f,z⟩:=o;have hwf_nw:=q nw (by simp)
 have hwf_kw:=q kw (by simp)
 have l:∀ w ∈ r,d9 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have y:∀ i,pairs.length<=i->(c7 true r).testBit i=false:=fun i hi=>by
  rw [k8];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l7 (l w hw)];simp [show ¬ i < pairs.length by omega]
 have e:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (c7 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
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
        . left;left;rw [k8,List.any_eq_true];refine ⟨w,p,?_⟩
          change w.s1.testBit i=true;rw [l7 (l w p)];simp [hi,n,m]
    . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
      rcases mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,false_eq_true];rw [t6 hwf_nw];simp [hi,n,m]
        . exact absurd hu (a1 rfl)
      . rcases mem_cons.mp hw' with rfl | p
        . cases b2;· right;simp only [↓reduceIte,false_eq_true];rw [t6 hwf_kw];simp [hi,n,m]
          . exact absurd hu (aa rfl)
        . left;left;rw [k8,List.any_eq_true];refine ⟨w,p,?_⟩
          change w.s1.testBit i=true;rw [l7 (l w p)];simp [hi,n,m]
  . simp only [hi,decide_false,y i (Nat.le_of_not_lt hi),Bool.false_or]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,false_eq_true]
    . rw [t6 hwf_nw,t6 hwf_kw];simp [hi]
    . rw [t6 hwf_nw,m0 hwf_kw];simp [hi]
    . rw [m0 hwf_nw,t6 hwf_kw];simp [hi]
    . rw [m0 hwf_nw,m0 hwf_kw];simp [hi]
 unfold z5;simp only [c0,d8,or_eq_true,Nat.beq_eq]
 by_cases s:nw.tt ∈ R <;> by_cases t:kw.tt ∈ R
 . left;exact e true true (fun _=>Finset.disjoint_left.mp f s) (by simp) (fun _=>Finset.disjoint_left.mp f t) (by simp)
 . right;left;exact e true false (fun _=>Finset.disjoint_left.mp f s) (by simp) (by simp) (fun _=>t)
 . right;right;left;exact e false true (by simp) (fun _=>s) (fun _=>Finset.disjoint_left.mp f t) (by simp)
 . right;right;right;exact e false false (by simp) (fun _=>s) (by simp) (fun _=>t)
lemma T6 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (j:(ws.map J.tt).Nodup)
  (h:i3 (e5 M) (f4 M) target nb.toNat zs (ws.map J.tt).toFinset) (t:zs.length<=1) :
  s3 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=L9 j h;simp [s3,d8,ha]
 | cons z zs =>
  have p:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [length_cons] at t;omega)
  subst p
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,v,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,rest,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z rest={target} at f
    have k:z ∉ rest:=fun hm=>i (hs ▸ Finset.mem_union_right _ hm);have m:rest=∅:=by
     have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem k,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=target:=Finset.singleton_injective (by simpa using f)
    subst l;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup j,hs',Finset.card_pair v]
    match ws,o,hs' with
    | [x,y],_,hs' =>
     have e:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have q:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=e ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=e ▸ by simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy;have r:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp j).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [s3,d8,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only [s3,d8,or_eq_true,Nat.beq_eq,h9];left;rw [h1,h2,Nat.and_comm,<- he]
       . simp only [s3,d8,or_eq_true,Nat.beq_eq,i0];right;rw [h1,h2,Nat.or_comm,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z rest={target} at f;have k:z ∉ rest:=fun hm=>i (hs ▸ Finset.mem_union_right _ hm);have m:rest=∅:=by
      have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem k,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=target:=Finset.singleton_injective (by simpa using f)
     subst l;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=L9 j hs';simp only [f4,Finset.mem_filter,Finset.mem_singleton] at hz;have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [<- Nat.xor_assoc] using this.symm
     simp [s3,d8,hx,u]
lemma Cg {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (bg:(ws.map J.tt).Nodup) (ap:∀ w ∈ ws,w.tt&&&M=w.tt) (bf:target≠0) (be:target≠M)
  (h:i3 (e5 M) (f4 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) :
  w8 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha;simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_xor] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length<=1
 . have hr1:=T6 bg h h1
   cases ws with
   | nil=>simp [s3] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [w8,s3] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [s3,d8,or_eq_true,Nat.beq_eq] at hr1;simp only [w8,c0,d8,or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [s3] at hr1
 . have an:zs.length=2:=by omega
   have hcard_ws:=m7 h;rw [List.toFinset_card_of_nodup bg,List.length_map,an] at hcard_ws
   match zs,an with
   | [z1,z2],_ =>
    have bm:∃ isU1 isU2 s1 g9,
      isU1.toNat+isU2.toNat<=nb.toNat /\
      o8 (e5 M) (f4 M) isU1 (ws.map J.tt).toFinset z1 s1 /\
      o8 (e5 M) (f4 M) isU2 s1 z2 g9/\g9={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨g9,⟨ao,ah⟩ | ⟨bo,ao,ah⟩⟩⟩ | ⟨bp,hs1,⟨g9,⟨ao,ah⟩ | ⟨bo,ao,ah⟩⟩⟩⟩
     . exact ⟨false,false,s1,g9,by simp,hs1,ao,ah⟩
     . exact ⟨false,true,s1,g9,by simp;omega,hs1,ao,ah⟩
     . exact ⟨true,false,s1,g9,by simp;omega,hs1,ao,ah⟩
     . exact ⟨true,true,s1,g9,by cases nb <;> simp at bp bo,hs1,ao,ah⟩
    obtain ⟨isU1,isU2,s1,g9,a2,⟨A1,rest1,s,b2,hs0,rfl⟩,⟨A2,rest2,o,b1,hs1,rfl⟩,ah⟩:=bm;have bk:z2 ∉ rest2:=fun hm=>b1 (hs1 ▸ Finset.mem_union_right _ hm);have bl:rest2=∅:=by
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
       simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m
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
       simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at ag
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
       obtain ⟨w,hw,ab⟩:=a1;simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m;have al:target=z1&&&w\/target=z1|||w:=by
        rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m.1
        . rcases m.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [w8,c0,d8,or_eq_true,Nat.beq_eq,h9,i0]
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
        simp only [w8,c0,d8,or_eq_true,Nat.beq_eq,h9,i0,q2]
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
        obtain ⟨w,hw,ab⟩:=a1;simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m;have al:target=z1&&&w\/target=z1|||w:=by
         rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact m.1
         . rcases m.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [w8,c0,d8,or_eq_true,Nat.beq_eq,h9,i0,q2]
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
       simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at ag m;have al:target=z1&&&c\/target=z1|||c:=by
        rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m.1
        . rcases m.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [w8,c0,d8,or_eq_true,Nat.beq_eq,h9,i0];have bh:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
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
def g7 (ws:List J) (l:ℕ):ℕ:=(ws.map fun w=>b7 w.c l).sum
lemma Qy {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (f:(ws.map J.tt).Nodup) (h:∀ w ∈ ws,d9 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  g7 ws l<=((ws.map J.tt).toFinset.filter (fun t=>f2 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [g7]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp f;have hwf_w:=h w (by simp)
  have e:∀ x ∈ rest,d9 M pairs lanes x:=fun x hx=>h x (List.mem_cons_of_mem _ hx);have iht:=ih hnd'.2 e;have ⟨hc1,j⟩:=(l8 hwf_w).2 l hl;simp only [g7,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert];have i:w.tt ∉ (rest.map J.tt).toFinset.filter (fun t=>f2 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:f2 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem i];unfold g7 at iht;omega
  . have k:b7 w.c l=0:=by
     by_contra hne;exact hf (j (by omega))
    simp only [hf,k,Nat.zero_add];exact iht
def o9 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List J):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b7 pz l<=62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu<=1 /\
   l6 (e5 M_l) (f4 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,j0 M_l av (w.tt&&&M_l)) /\
   b7 pz l+lb_l+g7 ws l=32+u+k
lemma Ri {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k e nu2 pz:ℕ} {ws:List J}
  (h:o9 avM_fn lanes k nu2 pz ws) (hle:e<=nu2) :
  o9 avM_fn lanes k e pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,f⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,f⟩
lemma C4 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (q:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j4 (e5 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List J}
  (a1:(ws.map J.tt).Nodup) (v:∀ w ∈ ws,d9 M pairs lanes w)
  (i:o9 avM_fn lanes k nu pz ws)
  (y:i3 (e5 M) (f4 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f0 lanes.length=f0 lanes.length:=by
 rw [r5 lanes.length pz i.1];intro l hl;have r:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨e,n,j,hlb1,z⟩:=q _ r;obtain ⟨_,u,un,av,x,o,f,heq⟩:=i.2 l hl;have h:∀ t ∈ (ws.map J.tt).toFinset,j0 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);exact f w hw
 obtain ⟨m,hm_le,s⟩:=Bm e n j zs nu (ws.map J.tt).toFinset av y h;have hb_all:=Cm o s;have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact z (M8 hb_all (by omega) x)
 have hfc:=Qy a1 v hl;omega
lemma Qu {j m i:ℕ} {d:Bool} {e sz ls pz:ℕ} {ws l:List J} {a b:J} :
  ∀ (l1 k:List J) (accCut:ℕ) (f:List J) (c:h7),
   (c ∈ j1 j m i d e sz ls pz ws a b (e3 d a) (e3 d b)
      (lor accCut (c7 d l1)) (g8 l (l1.reverse++k) f) f false \/
    c ∈ j1 j m i d e sz ls pz ws a b (e3 d a) (e3 d b)
      (lor accCut (c7 d l1)) (g8 l (l1.reverse++k) f) f true) ->
   c ∈ j3 j m i d e sz ls pz ws a (e3 d a) l (l1++(b::f)) k accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro k accCut f c hc;simp only [List.nil_append,j3,mem_append,List.reverse_nil,y6,i0,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro k accCut f c hc;simp only [List.cons_append,j3,mem_append];right;apply ih (y::k) (lor accCut (e3 d y)) f c;simpa [List.reverse_cons,List.append_assoc,m4,i0,Nat.or_assoc] using hc
lemma Qv {i k h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List J} {a b:J} :
  ∀ (l0 j:List J) (accCut:ℕ) (l1 e:List J) (c:h7),
   (c ∈ j1 i k h d f sz ls pz ws a b (e3 d a) (e3 d b)
      (lor (lor accCut (c7 d l0)) (c7 d l1)) (g8 (l0.reverse++j) l1.reverse e) e false \/
    c ∈ j1 i k h d f sz ls pz ws a b (e3 d a) (e3 d b)
      (lor (lor accCut (c7 d l0)) (c7 d l1)) (g8 (l0.reverse++j) l1.reverse e) e true) ->
   c ∈ i2 i k h d f sz ls pz ws (l0++(a::(l1++(b::e)))) j accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro j accCut l1 e c hc;simp only [List.nil_append,i2,mem_append,List.reverse_nil,y6,i0,Nat.or_zero] at hc ⊢;left;exact Qu l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro j accCut l1 e c hc;simp only [List.cons_append,i2,mem_append];right;apply ih (y::j) (lor accCut (e3 d y)) l1 e c;simpa [List.reverse_cons,List.append_assoc,m4,i0,Nat.or_assoc] using hc
lemma Sb {j k h:ℕ} {e sz ls pz:ℕ} {ws:List J} {a:J} :
  ∀ (l0 i:List J) (accCut:ℕ) (f:List J) (c:h7),
   c ∈ C7 j k h e sz ls pz ws a (lor accCut (c7 false l0)) ((l0.reverse++i).reverse++f) f ->
   c ∈ t0 j k h e sz ls pz ws (l0++(a::f)) i accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro i accCut f c hc;simp only [List.nil_append,t0,mem_append,List.reverse_nil,y6,i0,Nat.or_zero] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro i accCut f c hc;simp only [List.cons_append,t0,mem_append];right;apply ih (y::i) (lor accCut y.s0) f c;simpa [List.reverse_cons,List.append_assoc,m4,e3,i0,Nat.or_assoc] using hc
lemma Cs {l1 l2:List J} (hp:l1.Perm l2) (l:ℕ):g7 l1 l=g7 l2 l :=
 (hp.map _).sum_eq
lemma Qg {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List J} {a b nw:J} (j:Bool)
  (i:d9 M pairs lanes a) (m:d9 M pairs lanes b)
  (p:nw.tt=if j then a.tt|||b.tt else a.tt&&&b.tt)
  (ab:nw.c=(if j then a.a&&&b.a else a.a|||b.a)|||(if j then a.b|||b.b else a.b&&&b.b))
  (ak:nw.tt ∈ e5 M a.tt b.tt)
  (s:ws.Perm (a::b::r))
  (ad:o9 avM_fn lanes (k+1) nu pz ws)
  (ah:∀ l < lanes.length,32<=b7 pz l)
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
  o9 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b7 pz0 l<=62 /\
   b7 pz0 l+b7 nw.c l=b7 pz l+b7 (a.c&&&b.c) l):=by
 have hac_bl:=l8 i;have hbc_bl:=l8 m;have af:a.c&&&b.c < 64^lanes.length:=r4 hac_bl.1;have aj:nw.c < 64^lanes.length:=by
  rw [ab];cases j <;> simp only [↓reduceIte,false_eq_true]
  . exact q4 (q4 i.ha.1 m.ha.1) (r4 i.hb.1)
  . exact q4 (r4 i.ha.1) (q4 i.hb.1 m.hb.1)
 have t:∀ l < lanes.length,b7 nw.c l<=1:=by
  intro l hl;rw [ab];have h1:=(i.ha.2 l hl).1;have h2:=(i.hb.2 l hl).1;have h3:=(m.ha.2 l hl).1;have h4:=(m.hb.2 l hl).1
  cases j <;> simp only [↓reduceIte,false_eq_true,r7,n3]
  . exact Sf h1 h2 h3 h4
  . exact Sm h1 h2 h3 h4
 have ac:∀ l < lanes.length,b7 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [r7];have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1;exact (N5 h1 h2).1
 have hadd:=T0 lanes.length pz (a.c&&&b.c) ad.1 af (fun l hl=>by
  have:=(ad.2 l hl).1;have:=ac l hl;omega)
 have hsub0:=k4 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 aj (fun l hl=>by
  rw [hadd.2 l hl];have:=ah l hl;have:=t l hl;omega)
 have hcl:=Qr i m j;have e:∀ l < lanes.length,b7 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=b7 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b7 ((pz+(a.c&&&b.c)) - nw.c) l+b7 nw.c l=b7 pz l+b7 (a.c&&&b.c) l:=by
  intro l hl;rw [hsub0.2 l hl,hadd.2 l hl];have h62:=(ad.2 l hl).1;have h32:=ah l hl;have hcz:=t l hl;have hle_cz:b7 (a.c&&&b.c) l<=b7 nw.c l:=by rw [ab];exact hcl l hl
  omega
 have h:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu<=1 /\
    l6 (e5 M_l) (f4 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),j0 M_l av' (w.tt&&&M_l)) /\
    b7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g7 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,v,aa,f,ag⟩:=ad.2 l hl;have o:a ∈ ws:=s.mem_iff.mpr (by simp)
  have n:b ∈ ws:=s.mem_iff.mpr (by simp)
  have a2:∀ x ∈ r,x ∈ ws:=fun x hx=>s.mem_iff.mpr (by simp [hx])
  have hsum_ws:g7 ws l=b7 a.c l+b7 b.c l+g7 r l:=by
   rw [Cs s l];simp only [g7,List.map_cons,List.sum_cons];omega
  have hsum_nwr:g7 (nw::r) l=b7 nw.c l+g7 r l:=by
   simp only [g7,List.map_cons,List.sum_cons]
  have ⟨_,_,ae⟩:=e l hl;have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases q:b7 a.c l=0/\b7 b.c l=0
  . rcases Ca av (f a o) (f b n) ak with a1 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,v,Bw aa,?_,?_⟩
      . intro w hw;simp only [mem_cons] at hw
        rcases hw with rfl | am | al | ao
        . exact a1
        . rw [am];exact f a o
        . rw [al];exact f b n
        . exact f w (a2 w ao)
      . have aq:b7 (a.c&&&b.c) l=0:=by rw [r7,q.1,q.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,v,By aa ha' hb' hab' hz',?_,?_⟩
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
      . have aq:b7 (a.c&&&b.c) l=0:=by rw [r7,q.1,q.2];rfl
        omega
  . have ap:b7 a.c l=1\/b7 b.c l=1:=by omega
    have a1:j0 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases ap with hca | hcb
     . rcases (r6 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [p];cases j <;> simp only [↓reduceIte,false_eq_true]
         . rw [q0,h0];left;simp
         . rw [q7,h0,Nat.zero_or];exact f b n
       . rw [p];cases j <;> simp only [↓reduceIte,false_eq_true]
         . rw [q0,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact f b n
         . rw [q7,h1,Nat.or_comm,x9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (r6 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [p];cases j <;> simp only [↓reduceIte,false_eq_true]
         . rw [q0,h0];left;simp
         . rw [q7,h0,Nat.or_zero];exact f a o
       . rw [p];cases j <;> simp only [↓reduceIte,false_eq_true]
         . rw [q0,h1,Nat.and_assoc,Nat.and_self];exact f a o
         . rw [q7,h1,x9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,v,aa,?_,?_⟩
    . intro w hw;simp only [mem_cons] at hw
      rcases hw with rfl | am | al | ao
      . exact a1
      . rw [am];exact f a o
      . rw [al];exact f b n
      . exact f w (a2 w ao)
    . have hrel:=(Se hca1 hcb1).2 ap
      rw [r7] at ae;omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases z <;> cases y
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=k4 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hcb:=(hbc_bl.2 l hl).1;rw [hsb.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),?_⟩
   have an:g7 (nw::b::r) l=b7 b.c l+g7 (nw::r) l:=by
    simp only [g7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [an];omega
 . have hsa:=k4 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hca:=(hac_bl.2 l hl).1;rw [hsa.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),?_⟩
   have an:g7 (nw::a::r) l=b7 a.c l+g7 (nw::r) l:=by
    simp only [g7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [an];omega
 . have hsa:=k4 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=k4 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1;rw [hsab.2 l hl,hsa.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have an:g7 (nw::a::b::r) l=b7 a.c l+b7 b.c l+g7 (nw::r) l:=by
    simp only [g7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [an];omega
lemma Ql {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (t:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List J} {a nw:J}
  (aa:d9 M pairs lanes a)
  (y:nw.tt=M^^^a.tt) (ab:nw.c=a.c)
  (v:nw.tt ∈ f4 M a.tt)
  (s:ws.Perm (a::r))
  (j:o9 avM_fn lanes (k+1) 1 pz ws)
  (h:∀ l < lanes.length,32<=b7 pz l)
  (m:Bool) :
  let pz0:=pz - a.c
  let pz':=if m then pz0 - a.c else pz0
  let cws:=if m then nw::a::r else nw::r
  o9 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b7 pz0 l<=62/\b7 pz0 l=b7 pz l - b7 a.c l):=by
 have hac_bl:=l8 aa;have hsub0:=k4 lanes.length pz a.c j.1 hac_bl.1 (fun l hl=>by
  have:=h l hl;have:=(hac_bl.2 l hl).1;omega)
 have f:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0<=1 /\
    l6 (e5 M_l) (f4 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),j0 M_l av' (w.tt&&&M_l)) /\
    b7 (pz - a.c) l+lb_l+g7 (nw::r) l=32+u'+k:=by
  intro l hl;have a2:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,ac,q,e,ad⟩:=j.2 l hl;have i:a ∈ ws:=s.mem_iff.mpr (by simp)
  have o:∀ x ∈ r,x ∈ ws:=fun x hx=>s.mem_iff.mpr (by simp [hx])
  have hsum_ws:g7 ws l=b7 a.c l+g7 r l:=by
   rw [Cs s l];simp only [g7,List.map_cons,List.sum_cons]
  have hsum_nwr:g7 (nw::r) l=b7 a.c l+g7 r l:=by
   simp only [g7,List.map_cons,List.sum_cons,ab]
  have hca1:=(hac_bl.2 l hl).1;have h32:=h l hl;rw [hsub0.2 l hl]
  by_cases hca0:b7 a.c l=0
  . rcases Cb (t _ a2) av (e a i) v with n | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Bw q,?_,by omega⟩
      intro w hw;simp only [mem_cons] at hw
      rcases hw with rfl | z | a1
      . exact n
      . rw [z];exact e a i
      . exact e w (o w a1)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Bz q ha' hz',?_,by omega⟩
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
  . have hca1':b7 a.c l=1:=by omega
    have n:j0 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [y,G6 (t _ a2)]
     rcases (r6 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
   have hsc:g7 (nw::a::r) l=b7 a.c l+g7 (nw::r) l:=by
    simp only [g7,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq';omega
theorem T3 {M:ℕ} {pairs lanes:List (ℕ×ℕ)}
  (i f sz ls pz:ℕ) (e:Bool) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (a2:∀ w ∈ ws,d9 M pairs lanes w)
  (aa:sz<=f) (ad:e=ble (succ sz) f) :
  ∀ p l,
   ws=l.reverse++p ->
   (t0 M (2^pairs.length - 1) i f sz ls pz ws p l (b3 l)).any (fun s=>m s.ls s.pz s.ws)=true ->
    B2 M (2^pairs.length - 1) i (b3 ws) ls pz e m ws p l=true:=by
 have t:ble sz f=true:=Nat.ble_eq.mpr aa;intro p;induction p with
 | nil=>intro _ _ h;cases h
 | cons a post ih =>
  intro l y h;simp only [t0,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (B2 M (2^pairs.length - 1) i (b3 ws) ls pz e m ws post (a::l)) true _=true;rw [d8,or_eq_true]
  rcases h with h1 | h2
  . left
    unfold C7 at h1
    cases hp':z3 ls a.tt (xor M a.tt)
    . simp only [hp',Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only [hp',hg',Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h1
    cases hf':q8 M (xor M a.tt) ws
    . simp only [hp',hg',hf',Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h1
    simp only [hp',hg',hf',Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,List.any_cons,any_nil,Bool.or_false,t,Bool.true_and,<- ad,l5,or_eq_true] at h1;simp only [W2,c0,e0,n5,j5,d8,l5];have n:beq (lor (c7 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have u:a ∈ ws:=y ▸ by simp
     have hwf_a:=a2 a u;have ab:∀ r,pairs.length<=r->(c7 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [Nat.testBit_lor,k8,l7 hwf_a];have h1:ws.any (fun w=>(e3 false w).testBit r)=false:=by
       simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [m0 (a2 w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have k:∀ (x:ℕ),lor (lor (c7 false l) (c7 false post)) a.a0=x ->
       (x=2^pairs.length - 1\/lor x a.s0=2^pairs.length - 1) ->
       lor (c7 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx v;apply Nat.eq_of_testBit_eq;intro r;rw [i0,Nat.testBit_two_pow_sub_one]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have q:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw [Nat.testBit_lor,Nat.testBit_two_pow_sub_one];simp [hr]
         . rw [<- i0,v,Nat.testBit_two_pow_sub_one];simp [hr]
        rw [<- hx] at q;have o:c7 false ws|||a.s1=((c7 false l|||c7 false post)|||a.a0)|||a.s0:=by
         rw [y,y0,U5,m4,<- Sl hwf_a];apply Nat.eq_of_testBit_eq;intro j;simp only [Nat.testBit_lor,e3,e0]
         cases (c7 false l).testBit j <;> cases (c7 false post).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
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
    have a1:b3 (a::l)=lor (b3 l) a.s0:=by
     change a.s0|||b3 l=b3 l|||a.s0;exact Nat.or_comm _ _
    rw [<- a1] at h2;exact ih (a::l) (by simpa [List.reverse_cons,List.append_assoc] using y) h2
lemma L6 {L pz δ c:ℕ}
  (k:pz < 64^L) (h:∀ l < L,32<=b7 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,b7 δ l<=1)
  (i:c < 64^L) (j:∀ l < L,b7 c l<=1)
  (h1:beq (land (sub pz δ) (f0 L)) (f0 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (f0 L)) (f0 L)=true) :
  beq (land (sub pz c) (f0 L)) (f0 L)=true:=by
 have hsub1:=k4 L pz δ k hδ_lt (fun l hl=>by have:=h l hl;have:=hδ_le l hl;omega)
 have f:∀ l < L,32<=b7 (pz - δ) l :=
  (r5 L (pz - δ) hsub1.1).mp (by simpa [h9,Nat.beq_eq] using h1)
 have hsub2:=k4 L (pz - δ) c hsub1.1 i (fun l hl=>by have:=f l hl;have:=j l hl;omega)
 have e:∀ l < L,32<=b7 (pz - δ - c) l :=
  (r5 L (pz - δ - c) hsub2.1).mp (by simpa [h9,Nat.beq_eq] using h2)
 have hsubc:=k4 L pz c k i (fun l hl=>by have:=h l hl;have:=j l hl;omega)
 exact Nat.beq_eq.mpr ((r5 L (pz - c) hsubc.1).mpr fun l hl=>by
  have hA:=hsub1.2 l hl;have hB:=hsub2.2 l hl;have hC:=hsubc.2 l hl;have hG:=e l hl;omega)
lemma Cc {L x1 y1 x2 y2:ℕ}
  (j:x1 < 64^L/\∀ l < L,b7 x1 l<=1)
  (h:y1 < 64^L/\∀ l < L,b7 y1 l<=1)
  (i:x2 < 64^L/\∀ l < L,b7 x2 l<=1)
  (f:y2 < 64^L/\∀ l < L,b7 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,b7 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have e:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have k:(64:ℕ)^L=2^(6*L):=by rw [Nat.pow_mul]
  rw [k] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(e x1 y1 j.1 h.1).1;have h2:=(e x2 y2 i.1 f.1).1;refine ⟨(e _ _ h1 h2).2,fun l hl=>?_⟩;simp only [i0,h9,n3,r7];have a1:=j.2 l hl;have b1:=h.2 l hl;have a2:=i.2 l hl;have b2:=f.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p <;> interval_cases q <;> interval_cases r <;> interval_cases s <;> decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma N4 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {w:J} (hw:d9 M pairs lanes w) :
  w.nc < 64^lanes.length/\∀ l < lanes.length,b7 w.nc l<=1:=by
 have hc:=l8 hw;have h1:m1 lanes.length < 64^lanes.length:=U0 lanes.length;have e:(64:ℕ)^lanes.length=2^(6*lanes.length):=by rw [Nat.pow_mul]
 rw [hw.hnc];refine ⟨by rw [e];exact Nat.xor_lt_two_pow (e ▸ h1) (e ▸ hc.1),fun l hl=>?_⟩
 rw [G9,F8 lanes.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases b7 w.c l <;> decide
lemma Bs {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List J} {a b:J} (e:Bool)
  (i:∀ w ∈ ws,d9 M pairs lanes w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (b3 ws) (land (if e then lor a.lo b.lo else land a.lo b.lo)
   (xor (if e then lor a.lo b.lo else land a.lo b.lo)
        (if e then lor a.hi b.hi else land a.hi b.hi)))=2^pairs.length - 1) :
  b3 ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;have ha':=i a ha;have hb':=i b hb;have hws_r:=congrArg (fun x=>x.testBit r) h;rw [i0,h9,q2,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_xor] at hws_r;rw [<- hws_r]
 cases hb_ws:(b3 ws).testBit r
 . simp only [Bool.false_or]
   have k:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r <;> simp_all
    have f:(b3 ws).testBit r=true:=by
     rw [l5,k8,List.any_eq_true];exact ⟨a,ha,ht⟩
    rw [f] at hb_ws;cases hb_ws
   have j:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r <;> simp_all
    have f:(b3 ws).testBit r=true:=by
     rw [l5,k8,List.any_eq_true];exact ⟨b,hb,ht⟩
    rw [f] at hb_ws;cases hb_ws
   rw [ha'.hs0,ha'.hs1,Nat.testBit_land,Nat.testBit_xor] at k;rw [hb'.hs0,hb'.hs1,Nat.testBit_land,Nat.testBit_xor] at j
   cases e <;> simp only [false_eq_true,↓reduceIte,h9,i0,Nat.testBit_land,Nat.testBit_lor] <;>
   cases hal:a.lo.testBit r <;> cases hah:a.hi.testBit r <;> cases hbl:b.lo.testBit r <;> cases hbh:b.hi.testBit r <;> simp_all
 . simp
theorem Sj {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (e sz ls pz:ℕ)
  (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (al:(ws.map J.tt).Nodup) (aj:∀ w ∈ ws,d9 M pairs lanes w)
  (n:pz < 64^lanes.length) (q:∀ l < lanes.length,32<=b7 pz l)
  (ak:succ sz=e) :
  (i2 M (2^pairs.length - 1) (f0 lanes.length) true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   D5 M (2^pairs.length - 1) (f0 lanes.length) (shiftRight (f0 lanes.length) 5) (b3 ws) ls pz m ws (f3 pz (f0 lanes.length) ws)=true:=by
 let guard:=f0 lanes.length
 let m60:=2^pairs.length - 1
 have af:ble (sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1<=e;omega)
 have ae:ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have ad:ble (succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have ai:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have ah:beq (succ sz) e=true:=Nat.beq_eq.mpr ak;have ag:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have y:∀ (r:Bool) a b i j f,
   ws=i.reverse++a::(j.reverse++b::f) ->
   (j1 M m60 guard true e sz ls pz ws a b a.s1 b.s1 (lor (b5 i) (b5 j)) (g8 i j f) f r).any (fun s=>m s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (if r then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if r then o7 M m60 guard (shiftRight guard 5) pz (beq (b3 ws) m60) m ws
    a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard)
    (lor (b5 i) (b5 j)) (b5 f) i j (f3 pz guard f) (lor a.tt b.tt)
    else o6 m60 guard (shiftRight guard 5) pz (beq (b3 ws) m60) m ws
    a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard)
    (lor (b5 i) (b5 j)) (b5 f) i j (f3 pz guard f) (land a.tt b.tt))=true:=by
  intro r a b i j f v h;have u:a ∈ ws:=v ▸ by simp
  have t:b ∈ ws:=v ▸ by simp
  have hwf_a:=aj a u;have hwf_b:=aj b t;have p:a.c < 64^lanes.length/\∀ l < lanes.length,b7 a.c l<=1 :=
   ⟨(l8 hwf_a).1,fun l hl=>((l8 hwf_a).2 l hl).1⟩
  have o:b.c < 64^lanes.length/\∀ l < lanes.length,b7 b.c l<=1 :=
   ⟨(l8 hwf_b).1,fun l hl=>((l8 hwf_b).2 l hl).1⟩
  have hδ_and:=Cc
   ⟨hwf_a.ha.1,fun l hl=>(hwf_a.ha.2 l hl).1⟩ (N4 hwf_b)
   ⟨hwf_b.ha.1,fun l hl=>(hwf_b.ha.2 l hl).1⟩ (N4 hwf_a)
  have hδ_or:=Cc
   ⟨hwf_a.hb.1,fun l hl=>(hwf_a.hb.2 l hl).1⟩ (N4 hwf_b)
   ⟨hwf_b.hb.1,fun l hl=>(hwf_b.hb.2 l hl).1⟩ (N4 hwf_a)
  cases r <;> (
   unfold j1 at h;simp only [false_eq_true,↓reduceIte,af,ae,ad,ai,ah,ag,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,k3] at h
   first
   | (
    cases k:h8 ls a.tt b.tt (land a.tt b.tt)
    . simp only [k,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
    . simp only [k,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k9 (land a.tt b.tt) ws
    . simp only [k,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [k,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true] at h)
   | (
    cases k:h8 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [k,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
    . simp only [k,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:l3 M (lor a.tt b.tt) ws
    . simp only [k,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [k,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true] at h)
   refine ⟨k,?_⟩;simp only [o6,o7,false_eq_true,↓reduceIte];apply g1 hgd;rw [d8,d8,d8,or_eq_true,or_eq_true,or_eq_true]
   rcases h with ((h1 | h2) | h3) | h4
   . left
     obtain ⟨hb,hn⟩:=and_eq_true_iff.mp h1;simp only [<- k3] at hb;apply g1 hb
     first | unfold H0 | unfold H4
     apply g1 hf
     (first | unfold i4 | unfold i5);simp only [j5,n0];exact hn
   . right;left
     obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h2;obtain ⟨h1'',ac⟩:=and_eq_true_iff.mp h1';obtain ⟨ab,hb⟩:=and_eq_true_iff.mp h1'';obtain ⟨a1,hn⟩:=and_eq_true_iff.mp h2';have an:beq (land (sub pz a.c) guard) guard=true:=by
      first
      | exact L6 n q hδ_and.1 hδ_and.2 p.1 p.2 hgd ab
      | exact L6 n q hδ_or.1 hδ_or.2 p.1 p.2 hgd ab
     apply g1 an;simp only [<- k3] at hb;apply g1 hb
     first | unfold A9 | unfold B1
     apply g1 ab;simp only [<- k3] at ac;apply g1 ac
     first
     | (have hd:=x7 m60 (f5 guard false a b) a i j (f3 pz guard f);simp only [f5,false_eq_true,↓reduceIte,n0] at hd;rw [<- hd] at a1)
     | (have hd:=x7 m60 (f5 guard true a b) a i j (f3 pz guard f);simp only [f5,false_eq_true,↓reduceIte,n0] at hd;rw [<- hd] at a1)
     apply g1 a1;apply g1 hf;(first | unfold i4 | unfold i5);simp only [j5,n0];exact hn
   . right;right;left
     obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h3;obtain ⟨h1'',ac⟩:=and_eq_true_iff.mp h1';obtain ⟨aa,hb⟩:=and_eq_true_iff.mp h1'';obtain ⟨a1,hn⟩:=and_eq_true_iff.mp h2';have am:beq (land (sub pz b.c) guard) guard=true:=by
      first
      | exact L6 n q hδ_and.1 hδ_and.2 o.1 o.2 hgd aa
      | exact L6 n q hδ_or.1 hδ_or.2 o.1 o.2 hgd aa
     apply g1 am;simp only [<- k3] at hb;apply g1 hb
     first | unfold A9 | unfold B1
     apply g1 aa;simp only [<- k3] at ac;apply g1 ac
     first
     | (have hd:=x7 m60 (f5 guard false a b) b i j (f3 pz guard f);simp only [f5,false_eq_true,↓reduceIte,n0] at hd;rw [<- hd] at a1)
     | (have hd:=x7 m60 (f5 guard true a b) b i j (f3 pz guard f);simp only [f5,false_eq_true,↓reduceIte,n0] at hd;rw [<- hd] at a1)
     apply g1 a1;apply g1 hf;(first | unfold i4 | unfold i5);simp only [j5,n0];exact hn
   . right;right;right
     obtain ⟨z,h2'⟩:=and_eq_true_iff.mp h4;obtain ⟨x,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(L8 (f5 guard false a b) a b i j f).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- v] at hc;rw [<- hc] at x;have hws_eq:=Bs false aj u t (Nat.beq_eq.mp x);have a2:beq (b3 ws) m60=true:=Nat.beq_eq.mpr hws_eq;apply g1 a2;unfold V0;apply g1 z;rw [hws_eq] at x;apply g1 x)
     | (have hc:=(L8 (f5 guard true a b) a b i j f).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- v] at hc;rw [<- hc] at x;have hws_eq:=Bs true aj u t (Nat.beq_eq.mp x);have a2:beq (b3 ws) m60=true:=Nat.beq_eq.mpr hws_eq;apply g1 a2;unfold V2;apply g1 z;rw [hws_eq] at x;apply g1 x)
     apply g1 hf;(first | unfold i4 | unfold i5);simp only [j5,n0];exact hn)
 change _->D5 M m60 guard (shiftRight guard 5) (b3 ws) ls pz m ws (f3 pz guard ws)=true;rw [Ch];rw [Cf pz guard ls _ _
  (fun a b pm1 suf1 _ _ i j f tt=>o6 m60 guard (shiftRight guard 5) pz (beq (b3 ws) m60) m ws a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard) pm1 suf1 i j (f3 pz guard (i7 f)) tt)
  (fun a b pm1 suf1 _ _ i j f tt=>o7 M m60 guard (shiftRight guard 5) pz (beq (b3 ws) m60) m ws a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard) pm1 suf1 i j (f3 pz guard (i7 f)) tt)
  (fun a b pm1 i j f tt=>by simp only [j8])
  (fun a b pm1 i j f tt=>by simp only [j8])
  ws]
 exact T2 M m60 guard e sz ls pz m ws al _ _
  (fun a b i j f v h=>by have ⟨hp,hd⟩:=y false a b i j f v h;exact ⟨hp,by simpa only [j8,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b i j f v h=>by have ⟨hp,hd⟩:=y true a b i j f v h;exact ⟨hp,by simpa only [j8,↓reduceIte] using hd⟩)
theorem Si (m q f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J)
  (ab:(ws.map J.tt).Nodup) :
  (i2 m q f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   I1 m q f (shiftRight f 5) ls pz n ws (e4 ws)=true:=by
 have v:ble (sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1<=e;omega)
 have u:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have t:ble (succ e) e=false:=by cases h:ble (succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have y:beq e e=true:=Nat.beq_eq.mpr rfl;have x:beq (succ e) e=false:=by cases h:beq (succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (j1 m q f true e e ls pz ws a b a.s1 b.s1 (lor (b5 k) (b5 l)) (g8 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   y4 m q f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold j1 at h;simp only [false_eq_true,↓reduceIte,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,k3] at h
   first
   | (
    cases j:h8 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k9 (land a.tt b.tt) ws
    . simp only [j,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [j,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,j9,k0,or_eq_true,Bool.or_false] at h)
   | (
    cases j:h8 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:l3 m (lor a.tt b.tt) ws
    . simp only [j,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [j,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,j9,k0,or_eq_true,Bool.or_false] at h)
   refine ⟨j,?_⟩;simp only [y4,false_eq_true,↓reduceIte];rw [c0];apply g1 hgd;rw [c0,c0,c0,c0,c0,d8,d8,or_eq_true,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h1;obtain ⟨hb,z⟩:=and_eq_true_iff.mp h1';obtain ⟨a1,hn⟩:=and_eq_true_iff.mp h2';rw [c0];simp only [<- k3] at hb;apply g1 hb;rw [c0];simp only [<- k3] at z;rw [<- d8] at z;apply g1 z
     first
     | (have hd:=M1 q (f5 f false a b) k l (e4 i);simp only [f5,false_eq_true,↓reduceIte,j8] at hd;rw [<- hd] at a1)
     | (have hd:=M1 q (f5 f true a b) k l (e4 i);simp only [f5,false_eq_true,↓reduceIte,j8] at hd;rw [<- hd] at a1)
     apply g1 a1;apply g1 hf;(first | unfold i4 | unfold i5);simp only [c0,j5,j8];exact hn
   . right;left
     obtain ⟨aa,h2'⟩:=and_eq_true_iff.mp h2;obtain ⟨r,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(x8 (f5 f false a b) a k l i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- hc] at r)
     | (have hc:=(x8 (f5 f true a b) a k l i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- hc] at r)
     apply g1 r;rw [c0];apply g1 aa;apply g1 hf;rw [c0]
     (first | unfold i4 | unfold i5);simp only [c0,j5,j8];exact hn
   . right;right
     obtain ⟨a2,h2'⟩:=and_eq_true_iff.mp h3;obtain ⟨r,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(x8 (f5 f false a b) b k l i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- hc] at r)
     | (have hc:=(x8 (f5 f true a b) b k l i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- hc] at r)
     apply g1 r;rw [c0];apply g1 a2;apply g1 hf;rw [c0]
     (first | unfold i4 | unfold i5);simp only [c0,j5,j8];exact hn)
 unfold I1;exact T2 m q f e e ls pz n ws ab _ _
  (fun a b k l i hws h=>by
   have ⟨hp,hd⟩:=p false a b k l i hws h;exact ⟨hp,by simpa only [y4,c0,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b k l i hws h=>by
   have ⟨hp,hd⟩:=p true a b k l i hws h;exact ⟨hp,by simpa only [y4,c0,↓reduceIte] using hd⟩)
theorem Sk (k q f e sz ls pz:ℕ) (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (a2:(ws.map J.tt).Nodup) (hsz:succ sz < e) :
  (i2 k q f true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   I2 k q f (shiftRight f 5) ls pz (beq (succ (succ sz)) e) l ws (e4 ws)=true:=by
 have v:ble (sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1<=e;omega)
 have u:ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have t:ble (succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:beq (succ sz) e=false:=by cases h:beq (succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (m:Bool) a b n o j,
   ws=n.reverse++a::(o.reverse++b::j) ->
   (j1 k q f true e sz ls pz ws a b a.s1 b.s1 (lor (b5 n) (b5 o)) (g8 n o j) j m).any (fun s=>l s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   y5 k q f e sz pz l ws m a b n o j=true:=by
  intro m a b n o j _ h
  cases m <;> (
   unfold j1 at h;simp only [false_eq_true,↓reduceIte,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,k3] at h
   first
   | (
    cases i:h8 ls a.tt b.tt (land a.tt b.tt)
    . simp only [i,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [i,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k9 (land a.tt b.tt) ws
    . simp only [i,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [i,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true] at h)
   | (
    cases i:h8 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [i,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [i,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:l3 k (lor a.tt b.tt) ws
    . simp only [i,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [i,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true] at h)
   refine ⟨i,?_⟩;simp only [y5,false_eq_true,↓reduceIte];rw [c0];apply g1 hgd;rw [c0,c0,c0,c0,d8,d8,d8,or_eq_true,or_eq_true,or_eq_true]
   rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=and_eq_true_iff.mp h1
     simp only [<- k3] at hb;apply g1 hb;apply g1 hf;rw [c0,c0]
     (first | unfold i4 | unfold i5);simp only [c0,j5,j8];exact hn
   . right;left;obtain ⟨h1',hn⟩:=and_eq_true_iff.mp h2;obtain ⟨a1,hb⟩:=and_eq_true_iff.mp h1'
     simp only [<- k3] at hb;apply g1 hb;rw [c0];apply g1 a1;apply g1 hf;rw [c0,c0]
     (first | unfold i4 | unfold i5);simp only [c0,j5,j8];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=and_eq_true_iff.mp h3;obtain ⟨z,hb⟩:=and_eq_true_iff.mp h1'
     simp only [<- k3] at hb;apply g1 hb;rw [c0];apply g1 z;apply g1 hf;rw [c0,c0]
     (first | unfold i4 | unfold i5);simp only [c0,j5,j8];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=and_eq_true_iff.mp h4
     rw [c0];apply g1 r;apply g1 hf;rw [c0,c0]
     (first | unfold i4 | unfold i5);simp only [c0,j5,j8]
     cases hc:beq (succ (succ sz)) e
     . simp only [hc,false_eq_true,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨aa,hn⟩:=and_eq_true_iff.mp h2';exact g1 aa hn)
 unfold I2;exact T2 k q f e sz ls pz l ws a2 _ _
  (fun a b n o j hws h=>by
   have ⟨hp,hd⟩:=p false a b n o j hws h;exact ⟨hp,by simpa only [y5,c0,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b n o j hws h=>by
   have ⟨hp,hd⟩:=p true a b n o j hws h;exact ⟨hp,by simpa only [y5,c0,↓reduceIte] using hd⟩)
theorem Sd {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (i k:ℕ) (nb:Bool) (e:h7)
  (p:(e.ws.map J.tt).Nodup) (o:∀ w ∈ e.ws,d9 M pairs lanes w)
  (j:e.pz < 64^lanes.length) (n:∀ l < lanes.length,32<=b7 e.pz l)
  (s:e.ws.length<=k+4) :
  (r9 target e.ws||(q9 M (2^pairs.length - 1) (f0 lanes.length) (k+2) (nb,e)).any
   (fun q=>j2 M target i (2^pairs.length - 1) (f0 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   j2 M target i (2^pairs.length - 1) (f0 lanes.length) (k+3) nb e.ls e.pz e.ws=true:=by
 have m:ble (g4 e.ws) (succ (succ (k+2)))=true:=by
  rw [u3];exact Nat.ble_eq.mpr s
 cases nb
 . unfold j2 q9
   simp only [false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,M3];unfold N3;simp only [c0,d8,e0,n5,N6,l5,m,↓reduceIte,or_eq_true];intro h
   rcases h with hg | f
   . exact Or.inl hg
   . right
     cases hc:beq (c7 false e.ws) (2^pairs.length - 1)
     . simp [hc] at f
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,false_eq_true] at f ⊢
       cases hsz:beq (g4 e.ws) (succ (succ (k+2)))
       . simp only [hsz,↓reduceIte,false_eq_true]
         have x:g4 e.ws<=succ (k+2):=by
          rw [u3] at hsz ⊢;have hne:e.ws.length≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at hsz;cases hsz
          omega
         rw [Co M (2^pairs.length - 1) (f0 lanes.length) (succ (k+2)) (g4 e.ws) e.ls e.pz _ e.ws x];exact f
       . simp only [hsz,↓reduceIte]
         rw [Nat.beq_eq.mp hsz] at f;rw [M4 M (2^pairs.length - 1) (f0 lanes.length) (succ (k+2)) e.ls e.pz _ e.ws];exact f
 . unfold j2 q9
   simp only [↓reduceIte,Bool.not_true,Bool.false_or,M3];unfold N7;simp only [c0,d8,e0,n5,N6,Dg,Dc,l5,m,↓reduceIte,or_eq_true];intro h
   rcases h with hg | f
   . exact Or.inl hg
   . right
     cases hszT:beq (g4 e.ws) (succ (succ (k+2)))
     . simp only [hszT,↓reduceIte,false_eq_true,any_append,List.any_map,Function.comp_def,or_eq_true] at f ⊢
       have r:g4 e.ws≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at hszT;cases hszT
       rw [u3] at r
       cases hsz0:beq (g4 e.ws) (succ (k+2))
       . simp only [hsz0,↓reduceIte,false_eq_true]
         have hne0:e.ws.length≠k+3:=fun he=>by rw [u3,Nat.beq_eq.mpr he] at hsz0;cases hsz0
         cases hsz1:beq (succ (g4 e.ws)) (succ (k+2))
         . simp only [hsz1,↓reduceIte,false_eq_true,or_eq_true]
           have hne1:succ e.ws.length≠k+3:=fun he=>by rw [u3,Nat.beq_eq.mpr he] at hsz1;cases hsz1
           have v:succ (g4 e.ws) < succ (k+2):=by rw [u3];omega
           rcases f with hb | hu
           . left;exact Sk M (2^pairs.length - 1) (f0 lanes.length) (succ (k+2)) (g4 e.ws) e.ls e.pz _ e.ws p v hb
           . right;rw [<- l5];exact T3 (f0 lanes.length) (succ (k+2)) (g4 e.ws) e.ls e.pz true _ e.ws o (by rw [u3];omega) (Nat.ble_eq.mpr (by rw [u3];omega)).symm e.ws [] rfl hu
         . simp only [hsz1,↓reduceIte,or_eq_true]
           have t:succ (g4 e.ws)=succ (k+2):=Nat.beq_eq.mp hsz1
           rcases f with hb | hu
           . left;rw [<- l5];exact Sj (succ (k+2)) (g4 e.ws) e.ls e.pz _ e.ws p o j n t hb
           . right;rw [<- l5];exact T3 (f0 lanes.length) (succ (k+2)) (g4 e.ws) e.ls e.pz true _ e.ws o (by rw [u3];omega) (Nat.ble_eq.mpr (by rw [u3];omega)).symm e.ws [] rfl hu
       . simp only [hsz0,↓reduceIte,or_eq_true]
         have u:g4 e.ws=succ (k+2):=Nat.beq_eq.mp hsz0
         rcases f with hb | hu
         . left;rw [u] at hb;exact Si M (2^pairs.length - 1) (f0 lanes.length) (succ (k+2)) e.ls e.pz _ e.ws p hb
         . right
           have y:false=ble (succ (g4 e.ws)) (succ (k+2)):=by
            cases hb2:ble (succ (g4 e.ws)) (succ (k+2))
            . rfl
            . have:=Nat.ble_eq.mp hb2;omega
           rw [<- l5];exact T3 (f0 lanes.length) (succ (k+2)) (g4 e.ws) e.ls e.pz false _ e.ws o (by omega) y e.ws [] rfl hu
     . simp only [hszT,↓reduceIte] at f ⊢
       cases hc:beq (c7 false e.ws) (2^pairs.length - 1)
       . simp [hc] at f
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,false_eq_true] at f ⊢
         rw [Nat.beq_eq.mp hszT] at f;rw [M4 M (2^pairs.length - 1) (f0 lanes.length) (succ (k+2)) e.ls e.pz _ e.ws];exact f
lemma Ta {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (ax:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j4 (e5 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (ci:(ws.map J.tt).Nodup) (cd:∀ w ∈ ws,d9 M pairs lanes w)
  (bl:o9 avM_fn lanes (k+3) nb.toNat pz ws)
  (ba:l9 (e5 M) (f4 M) target nb.toNat ls zs (ws.map J.tt).toFinset)
  (bj:zs.length<=k+3) (dl:ws.map J.tt≠[target]) :
  ∃ (c:h7) (nb':Bool),
   (if !nb||beq ws.length (k+4) then
     c7 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ i2 M (2^pairs.length - 1) (f0 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i2 M (2^pairs.length - 1) (f0 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ t0 M (2^pairs.length - 1) (f0 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d9 M pairs lanes w) /\
    o9 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    l9 (e5 M) (f4 M) target nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have htr:=m3 ba
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=L9 ci ba;exact absurd (by simp [hx]) dl
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=f0 lanes.length
  have b2:∀ l < lanes.length,32<=b7 pz l :=
   (r5 lanes.length pz bl.1).mp (C4 ax ci cd bl htr bj)
  have hle':zs'.length<=k+2:=by simp only [length_cons] at bj;omega
  have ai:∀ (cw:ℕ) (rest:Finset ℕ) (htl_tr:i3 (e5 M) (f4 M) target cw zs' (insert z rest))
    (bx bz:Bool) (dd cpz:ℕ) (cws:List J),
    (cws.map J.tt).Nodup->(∀ w ∈ cws,d9 M pairs lanes w) ->
    (cws.map J.tt).toFinset=insert z rest ->
    (bx=true->cws.length=k+3)->(bz=true->cws.length=k+2) ->
    ⟨dd,cpz,cws⟩ ∈ y9 m60 bx bz dd cpz cws:=by
   intro cw rest htl_tr bx bz dd cpz cws hnc n ak hT hS;unfold y9;cases bx
   . simp only [false_eq_true,↓reduceIte]
     cases bz
     . simp
     . have hd:=T1 hp hnc n (ak ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=A6 hp hnc n (ak ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases ba with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,cv,rfl,hz⟩,bc,b0,hs,rfl⟩,y⟩ |
            ⟨di,⟨A,rest,⟨a_tt,rfl,hz⟩,bc,b0,hs,rfl⟩,y⟩⟩
  . have htl_tr:=m3 y
    have bo:z ∉ rest:=fun hm=>b0 (hs ▸ Finset.mem_union_right _ hm);have htr_card:=m7 htl_tr;rw [Finset.card_insert_of_notMem bo] at htr_card;have be:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have cu:b_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,bt,rfl⟩:=mem_map.mp be;obtain ⟨wb,bs,rfl⟩:=mem_map.mp cu;have cx:wa≠wb:=fun he=>cv (congrArg J.tt he);have go:∀ {d:Bool} {nu_out:ℕ} {a b:J} {l0 l1 post:List J},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ e5 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      l9 (e5 M) (f4 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List J,(cws.map J.tt).Nodup->(∀ w ∈ cws,d9 M pairs lanes w) ->
       (cws.map J.tt).toFinset=insert z rest->c7 d cws=m60) ->
      ∃ c ∈ i2 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d9 M pairs lanes w) /\
        o9 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        l9 (e5 M) (f4 M) target nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 post cs bi cl hz' ca aj ct;have htl_tr_out:=m3 aj
     let r:=l0++l1++post
     have q:ws.Perm (a::b::r):=by
      rw [bi];have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle;have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have al:((a::b::r).map J.tt).Nodup:=(q.map J.tt).nodup_iff.mp ci;have aw:a.tt ∉ r.map J.tt:=fun hm=>(List.nodup_cons.mp al).1 (List.mem_cons_of_mem _ hm);have br:b.tt ∉ r.map J.tt:=(List.nodup_cons.mp (List.nodup_cons.mp al).2).1;have ap:(r.map J.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp al).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp al).1 (by simp [he])
     have cp:ws.length=r.length+2:=by simpa using q.length_eq
     have a2:d9 M pairs lanes a:=cd a (q.mem_iff.mpr (by simp))
     have ao:d9 M pairs lanes b:=cd b (q.mem_iff.mpr (by simp))
     have an:∀ w ∈ r,d9 M pairs lanes w:=fun w hw=>cd w (q.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz';have ce:q8 M z ws=true :=
      Cq hz_props.2.1 hz_props.2.2 (fun hm=>b0 (List.mem_toFinset.mpr hm))
     have cr:h8 ls a.tt b.tt z=true:=Uj ls a.tt b.tt z ca;have cz:∃ isOr:Bool,z=if isOr then a.tt|||b.tt else a.tt&&&b.tt:=by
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
     let nw:J:=⟨z,zlo,zhi,zs0,zs1,za0,za,zb,zc,znc⟩
     have ac:d9 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,false_eq_true] at ag zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst ag;exact Ul a2 ao
      . subst ag;exact Uq a2 ao
     have ah:∀ v,v ∈ r.map J.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v;have bq:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp [(q.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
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
     have hli:=Qg (nw:=nw) isOr a2 ao ag rfl hz' q (Ri bl cs) b2 e af;have hstep_inv:=hli.1;have hpz0_lt:=hli.2.1;have bn:∃ cws cpz,
       cws=(match e,af with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match e,af with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map J.tt).Nodup/\(∀ w ∈ cws,d9 M pairs lanes w) /\
       (cws.map J.tt).toFinset=insert z rest/\cws.length<=k+3:=by
      have am:z ∉ r.map J.tt:=fun hm=>bo (ah z |>.mp hm).1;have bf:z≠a.tt:=fun he=>b0 (cl ▸ by simp [he])
      have cf:z≠b.tt:=fun he=>b0 (cl ▸ by simp [he])
      cases hka:e <;> cases hkb:af
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        have hb':b.tt ∉ rest:=by simpa [af] using hkb
        have m:((nw::r).map J.tt).Nodup:=List.nodup_cons.mpr ⟨am,ap⟩;have ab:((nw::r).map J.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have f:(nw::r).length<=k+3:=by
         rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup m,ab,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::r,pz0,rfl,rfl,m,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact ac;exact an w hw,ab,f⟩
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        have hb':b.tt ∈ rest:=by simpa [af] using hkb
        have m:((nw::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,cf,am],List.nodup_cons.mpr ⟨br,ap⟩⟩
        have ab:((nw::b::r).map J.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have f:(nw::b::r).length<=k+3:=by
         rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup m,ab,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,m,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact ac;rcases mem_cons.mp hw with rfl | hw;exact ao;exact an w hw,ab,f⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        have hb':b.tt ∉ rest:=by simpa [af] using hkb
        have m:((nw::a::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,bf,am],List.nodup_cons.mpr ⟨aw,ap⟩⟩
        have ab:((nw::a::r).map J.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have f:(nw::a::r).length<=k+3:=by
         rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup m,ab,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,m,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact ac;rcases mem_cons.mp hw with rfl | hw;exact a2;exact an w hw,ab,f⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        have hb':b.tt ∈ rest:=by simpa [af] using hkb
        have m:((nw::a::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,bf,cf,am],List.nodup_cons.mpr ⟨by simp [hab',aw],List.nodup_cons.mpr ⟨br,ap⟩⟩⟩
        have ab:((nw::a::b::r).map J.tt).toFinset=insert z rest:=by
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
         rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup m,ab,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,m,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact ac;rcases mem_cons.mp hw with rfl | hw;exact a2;rcases mem_cons.mp hw with rfl | hw;exact ao;exact an w hw,ab,f⟩
     obtain ⟨cws,cpz,ad,a1,hnc,n,ak,f⟩:=bn;have hstep_inv':o9 avM_fn lanes (k+2) nu_out cpz cws:=by rw [ad,a1];exact hstep_inv
     have o:cpz&&&gd=gd:=C4 ax hnc n hstep_inv' (ak ▸ htl_tr_out) hle';have az:pz0&&&gd=gd:=by
      rw [r5 lanes.length pz0 hpz0_lt];intro l hl;have h32c:=(r5 lanes.length cpz hstep_inv'.1).mp o l hl;have hsub_le:b7 cpz l<=b7 pz0 l:=by
       rw [a1];have hac_bl:=l8 a2;have hbc_bl:=l8 ao;have db:∀ j < lanes.length,31<=b7 pz0 j:=by
        intro j hj;have hq:b7 pz0 j+b7 nw.c j=b7 pz j+b7 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=b2 j hj
        have:=(l8 ac).2 j hj |>.1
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
     have cn:c7 d cws=m60:=ct cws hnc n ak;have ae:lor (lor (lor 0 (c7 d l0)) (c7 d l1)) (c7 d post)=c7 d r:=by
      simp [r,y0,Nat.or_assoc]
     have cy:⟨z,cpz,cws⟩ ∈ j1 M m60 gd d (k+3) ws.length ls pz ws a b (e3 d a) (e3 d b)
       (lor (lor 0 (c7 d l0)) (c7 d l1)) r post isOr:=by
      unfold j1;have hpor':h8 ls a.tt b.tt (if isOr then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,false_eq_true] at ag ⊢ <;> simpa [h9,i0,<- ag] using cr
      have hfr':(if isOr then l3 M z ws else k9 z ws)=true:=by
       cases isOr <;> simp only [↓reduceIte,false_eq_true]
       . exact Qk ce
       . exact Qt ce
      have d3:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(ax p hp).2.1 (by rw [h0,Nat.and_zero])
      have c3:(if isOr then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=pz0:=by
       have h1:=Sx d3 a2 ao bl.1 b2 (fun l hl=>(bl.2 l hl).1) isOr;simpa [pz0,nw,zc,za,zb] using h1
      have bm:beq (land pz0 gd) gd=true:=Nat.beq_eq.mpr az;simp only [hpor',c3,bm,Bool.not_true,false_eq_true,↓reduceIte];have ar:lor (lor (lor (lor 0 (c7 d l0)) (c7 d l1)) (c7 d post)) (if d then zs1 else zs0) =
        e3 d nw|||c7 d r:=by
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
        xor (shiftRight gd 5) (lor (if isOr then land a.a b.a else lor a.a b.a) (if isOr then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have df:gd>>>5=m1 lanes.length:=Rj lanes.length
       cases isOr <;> simp only [↓reduceIte,false_eq_true] at ag ⊢ <;> simp [nw,ag,zlo,zhi,zs1,zs0,za0,za,zb,zc,znc,df,h9,i0,q2]
      have d1:(if isOr then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases isOr <;> simp [ag]
      have c1:land (if isOr then lor a.lo b.lo else land a.lo b.lo)
        (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases isOr <;> rfl
      have c2:xor (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi))
        (land (if isOr then lor a.lo b.lo else land a.lo b.lo) (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases isOr <;> rfl
      have bw:lor (lor (lor (lor 0 (c7 d l0)) (c7 d l1)) (c7 d post))
        (if d then xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi)
         else land (if isOr then lor a.lo b.lo else land a.lo b.lo) (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi))) =
        e3 d nw|||c7 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,h9,i0,q2] using ar
      rw [bd,d1,bw,ae,c2,c1];simp only [hfr',Bool.not_true,false_eq_true,↓reduceIte,mem_append]
      cases hka:e <;> cases hkb:af <;> simp only [hka,hkb] at ad a1
      . subst ad;subst a1
        left;left;left;have aa:ble (sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at f;omega)
        have u:beq (e3 d nw|||c7 d r) m60=true:=by simpa [Nat.beq_eq,m4] using cn
        have de:(!(d&&beq ws.length (k+3))||(beq (lor (c7 d r) nw.s0) m60||beq (lor (c7 d r) nw.a0) m60))=true:=by
         cases hcd:d&&beq ws.length (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,cg⟩:=and_eq_true_iff.mp hcd;have hlen0':=Nat.beq_eq.mp cg;exact Rw hp hnc n (ak ▸ htl_tr_out) hle' (by simp;omega)
        simp only [aa,u,de,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out false (d&&beq ws.length (k+3)) z pz0 (nw::r) hnc n ak (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst ad;subst a1
        left;right;have aa:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:beq (land (sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:beq (lor (e3 d nw|||c7 d r) (e3 d b)) m60=true:=by
         rw [Nat.beq_eq,i0,<- cn,m4,m4];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (e3 d nw).testBit i <;> cases (c7 d r).testBit i <;> cases (e3 d b).testBit i <;> rfl
        have cj:(!(d&&beq (succ ws.length) (k+3))||z5 m60 (c7 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases hcd:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,b1⟩:=and_eq_true_iff.mp hcd;have hlen1':=Nat.beq_eq.mp b1;exact Cn hp hnc n (ak ▸ htl_tr_out) hle' (by simp;omega)
        simp only [aa,aq,u,cj,Bool.or_true,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc n ak
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst ad;subst a1
        left;left;right;have aa:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:beq (land (sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:beq (lor (e3 d nw|||c7 d r) (e3 d a)) m60=true:=by
         rw [Nat.beq_eq,i0,<- cn,m4,m4];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (e3 d nw).testBit i <;> cases (c7 d r).testBit i <;> cases (e3 d a).testBit i <;> rfl
        have cj:(!(d&&beq (succ ws.length) (k+3))||z5 m60 (c7 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases hcd:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,b1⟩:=and_eq_true_iff.mp hcd;have hlen1':=Nat.beq_eq.mp b1;exact Cn hp hnc n (ak ▸ htl_tr_out) hle' (by simp;omega)
        simp only [aa,aq,u,cj,Bool.or_true,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc n ak
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst ad;subst a1
        right;have aa:ble (succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:beq (land (sub (sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr o;simp only [aa,aq,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc n ak
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
     have bv:⟨z,cpz,cws⟩ ∈ i2 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have ck:⟨z,cpz,cws⟩ ∈ i2 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Qv l0 [] 0 l1 post ⟨z,cpz,cws⟩;have dg:g8 (l0.reverse++[]) l1.reverse post=r:=by simp [g8,r]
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
    . have bh:c7 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp av with cm | bb
       . cases nb with
         | false=>exact T5 hp cd htr
         | true=>simp at cm
       . exact A6 hp ci cd htr bj (Nat.beq_eq.mp bb)
      have t:l9 (e5 M) (f4 M) target 0 z zs' (insert z rest):=by
       rcases Bool.or_eq_true_iff.mp av with cm | bb
       . cases nb with
         | false=>simpa using y
         | true=>simp at cm
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp bb
         have hwr:ws.length<=rest.card+2:=by
          rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup ci,hs];have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest;have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have d2:(insert z rest).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem bo];omega
         exact Qn y d2
      have au:∀ (cws:List J),(cws.map J.tt).Nodup->(∀ w ∈ cws,d9 M pairs lanes w) ->
        (cws.map J.tt).toFinset=insert z rest->c7 false cws=m60:=fun cws _ n ak =>
       T5 hp n (ak ▸ m3 t)
      obtain ⟨l0,l1,post,bi | bi⟩:=Dh bt bs cx
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) bi hs hz ay t au
        exact ⟨c,false,by simp [av,bh,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) bi (by rw [hs,Finset.pair_comm]) (Dd M wa.tt wb.tt ▸ hz) (by tauto) t au
        exact ⟨c,false,by simp [av,bh,hc,m60,gd],rest_ex⟩
    . have dj:nb=true:=by
       cases nb with
       | false=>simp at av
       | true=>rfl
      subst dj;have bg:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact av (by simp [hb])
      obtain ⟨l0,l1,post,bi | bi⟩:=Dh bt bs cx
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) bi hs hz ay y (fun _ _ n ak=>C3 hp n (ak ▸ htl_tr))
        exact ⟨c,true,by simp [bg,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) bi (by rw [hs,Finset.pair_comm]) (Dd M wa.tt wb.tt ▸ hz) (by tauto) y (fun _ _ n ak=>C3 hp n (ak ▸ htl_tr))
        exact ⟨c,true,by simp [bg,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at di
    | true =>
     have t:l9 (e5 M) (f4 M) target 0 z zs' (insert z rest):=by simpa using y
     have htl_tr0:=m3 t;have bo:z ∉ rest:=fun hm=>b0 (hs ▸ Finset.mem_union_right _ hm);have htr_card:=m7 htl_tr0;rw [Finset.card_insert_of_notMem bo] at htr_card;have be:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,ch,rfl⟩:=mem_map.mp be;have hz_props:=Finset.mem_filter.mp hz;have bk:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1;have co:ws.length<=k+3:=by
      rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup ci,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have ce:q8 M z ws=true :=
      Cq hz_props.2.1 hz_props.2.2 (fun hm=>b0 (List.mem_toFinset.mpr hm))
     have cq:z3 ls a.tt z=true:=Tu ls a.tt z (by
      rcases bc with h0 | hm | dc
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr dc))
     obtain ⟨l0,post,bi⟩:=List.append_of_mem ch
     let r:=l0++post
     have q:ws.Perm (a::r):=by rw [bi];exact List.perm_middle
     have bu:((a::r).map J.tt).Nodup:=(q.map J.tt).nodup_iff.mp ci;have aw:a.tt ∉ r.map J.tt:=(List.nodup_cons.mp bu).1;have ap:(r.map J.tt).Nodup:=(List.nodup_cons.mp bu).2;have cp:ws.length=r.length+1:=by simpa using q.length_eq
     have a2:d9 M pairs lanes a:=cd a ch;have an:∀ w ∈ r,d9 M pairs lanes w:=fun w hw=>cd w (q.mem_iff.mpr (by simp [hw]))
     let nw:J:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have ac:d9 M pairs lanes nw:=by
      subst bk;exact Um (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(ax p h).1) a2
     have ah:∀ v,v ∈ r.map J.tt<->v ∈ rest/\v≠a.tt:=by
      intro v;have bq:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp [(q.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [<- bq,<- hs]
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
     have hli:=Ql (nw:=nw) (fun p h=>(ax p h).1) a2 bk rfl hz q bl b2 e;have hstep_inv:=hli.1;have hpz0_lt:=hli.2.1;have am:z ∉ r.map J.tt:=fun hm=>bo (ah z |>.mp hm).1;have bf:z≠a.tt:=fun he=>b0 (hs ▸ by simp [he])
     let cws:=if e then nw::a::r else nw::r
     let cpz:=if e then (pz - a.c) - a.c else pz - a.c
     have m:(cws.map J.tt).Nodup:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,false_eq_true]
      . exact List.nodup_cons.mpr ⟨am,ap⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,bf,am],List.nodup_cons.mpr ⟨aw,ap⟩⟩
     have n:∀ w ∈ cws,d9 M pairs lanes w:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,false_eq_true]
      . intro w hw;rcases mem_cons.mp hw with rfl | hw;exact ac;exact an w hw
      . intro w hw;rcases mem_cons.mp hw with rfl | hw;exact ac;rcases mem_cons.mp hw with rfl | hw;exact a2;exact an w hw
     have ak:(cws.map J.tt).toFinset=insert z rest:=by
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
      rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup m,ak,Finset.card_insert_of_notMem bo];omega
     have o:cpz&&&gd=gd:=C4 ax m n hstep_inv (ak ▸ htl_tr0) hle';have az:(pz - a.c)&&&gd=gd:=by
      rw [r5 lanes.length (pz - a.c) hpz0_lt];intro l hl;have h32c:=(r5 lanes.length cpz hstep_inv.1).mp o l hl
      cases hka:e <;> simp only [cpz,hka,↓reduceIte,false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=l8 a2
        have hsa:=k4 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=b2 j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have bp:c7 false cws=m60:=T5 hp n (ak ▸ htl_tr0);have ae:lor (lor 0 (c7 false l0)) (c7 false post)=c7 false r:=by
      simp [r,y0]
     have dk:⟨z,cpz,cws⟩ ∈ C7 M m60 gd (k+3) ws.length ls pz ws a (lor 0 (c7 false l0)) r post:=by
      unfold C7;have hpor':z3 ls a.tt (xor M a.tt)=true:=by simpa [q2,<- bk] using cq
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr az;have hfr':q8 M (xor M a.tt) ws=true:=by simpa [q2,<- bk] using ce
      simp only [hpor',Bool.not_true,false_eq_true,↓reduceIte,hpz0',hfr',mem_append];have bd:(⟨xor M a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp [nw,bk,q2]
      have ar:lor (lor (lor 0 (c7 false l0)) (c7 false post)) a.a0 =
        e3 false nw|||c7 false r:=by
       rw [ae,i0,Nat.or_comm];rfl
      rw [bd,ar,show xor M a.tt=z from bk.symm]
      cases hka:e <;> simp only [cws,cpz,hka,↓reduceIte,false_eq_true] at m n ak f o bp ⊢
      . left
        have aa:ble ws.length (k+3)=true:=Nat.ble_eq.mpr co;have u:beq (e3 false nw|||c7 false r) m60=true:=by simpa [Nat.beq_eq,m4] using bp
        simp [aa,u]
      . right
        have aa:ble (succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:beq (lor (e3 false nw|||c7 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,i0,<- bp,m4,m4];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor];change ((e3 false nw).testBit i||(c7 false r).testBit i||(e3 false a).testBit i) =
             ((e3 false nw).testBit i||((e3 false a).testBit i||(c7 false r).testBit i))
         cases (e3 false nw).testBit i <;> cases (c7 false r).testBit i <;> cases (e3 false a).testBit i <;> rfl
        simp only [aa,aq,u,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have cc:⟨z,cpz,cws⟩ ∈ t0 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have ck:⟨z,cpz,cws⟩ ∈ t0 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply Sb l0 [] 0 post ⟨z,cpz,cws⟩;simpa [r] using dk
      rwa [<- bi] at ck
     have cb:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [cb,cc,m60,gd],zs',hle',m,n,hstep_inv,ak ▸ t⟩
theorem Cl {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (a2:target≠0) (a1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j4 (e5 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d9 M pairs lanes w) ->
   o9 avM_fn lanes k nb.toNat pz ws ->
   l9 (e5 M) (f4 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length<=k ->
   j2 M target (M^^^target) (2^pairs.length - 1) (f0 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws h _ _ e f;have aa:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst aa;obtain ⟨x,rfl,hx⟩:=L9 h e
  cases nb <;> simp [j2,t8,z4,Da,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws h _ _ e f
   cases nb
   . unfold j2 t8;simp only [z4,false_eq_true,↓reduceIte];exact T6 h (m3 e) f
   . unfold j2 t8;simp only [z4,↓reduceIte];exact T6 h (m3 e) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws h y _ e f
    cases nb
    . unfold j2 t8;simp only [z4,false_eq_true,↓reduceIte];exact Cg h (fun w hw=>(y w hw).sub) a2 a1 (m3 e) f
    . unfold j2 t8;simp only [z4,↓reduceIte];exact Cg h (fun w hw=>(y w hw).sub) a2 a1 (m3 e) f
   | succ k =>
    intro nb ls pz zs ws h y o e f;have q:ws.length<=k+4:=by
     have hc:=m7 (m3 e);rw [List.toFinset_card_of_nodup h,List.length_map] at hc;omega
    have m:∀ l < lanes.length,32<=b7 pz l :=
     (r5 lanes.length pz o.1).mp (C4 t h y o (m3 e) f)
    apply Sd (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     h y o.1 m q
    rw [or_eq_true]
    by_cases hg:ws.map J.tt=[target]
    . left;simp [Da,hg]
    . right
      obtain ⟨c,nb',n,zs',hle',hnc,u,j,i⟩:=Ta hp t h y o e f hg;unfold q9;simp only [u3]
      by_cases s:(!nb||beq ws.length (k+4))=true
      . simp only [s,↓reduceIte] at n ⊢
        obtain ⟨r,rfl,z⟩:=n;have v:beq (c7 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr r;simp only [v,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true];exact ⟨c,z,ih false c.ls c.pz zs' c.ws hnc u j i hle'⟩
      . simp only [s,false_eq_true,↓reduceIte,any_append,List.any_map,Function.comp_def,or_eq_true,List.any_eq_true] at n ⊢
        rcases n with ⟨rfl,z⟩ | ⟨rfl,ab⟩
        . left;exact ⟨c,z,ih true c.ls c.pz zs' c.ws hnc u j i hle'⟩
        . right;exact ⟨c,ab,ih false c.ls c.pz zs' c.ws hnc u j i hle'⟩
def w4 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*w4 tt rest
def w5 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*w5 tt rest
lemma Rc (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  H7 (w4 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [w4],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold w4;have e:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n2];simp only [List.getD_cons_zero];have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*w4 tt rest) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [Nat.beq_eq,h9] using he
    | succ l =>
     rw [n1];have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*w4 tt rest)/64 =
       w4 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Rd (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  H7 (w5 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [w5],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold w5;have e:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n2];simp only [List.getD_cons_zero];have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*w5 tt rest) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [Nat.beq_eq,h9] using he
    | succ l =>
     rw [n1];have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*w5 tt rest)/64 =
       w5 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma H3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (j:∀ w ∈ ws,d9 M pairs lanes w) (f:ws.length<=63) :
  f1 ws < 64^lanes.length /\
  ∀ l < lanes.length,b7 (f1 ws) l=g7 ws l/\g7 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [f1,g7,N2],by simp [g7]⟩⟩
 | cons w rest ih =>
  have hwf_w:=j w (by simp)
  have h:∀ x ∈ rest,d9 M pairs lanes x:=fun x hx=>j x (List.mem_cons_of_mem _ hx);have ⟨i,e⟩:=ih h (by simp only [length_cons] at f;omega)
  have hc_bl:=l8 hwf_w;have hadd:=T0 lanes.length w.c (f1 rest) hc_bl.1 i (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(e l hl).1;have:=(e l hl).2
   simp only [length_cons] at f;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩;change b7 (w.c+f1 rest) l=b7 w.c l+g7 rest l /\
   b7 w.c l+g7 rest l<=rest.length+1
  rw [hadd.2 l hl,(e l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(e l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i1:ℕ:=36
def b8:ℕ:=68719476735
def f8:ℕ:=5949779058
lemma Ts:b8=2^i1 - 1:=by decide +kernel
lemma y3 (r:ℕ):b8.testBit r=decide (r < i1):=by
 rw [Ts,Nat.testBit_two_pow_sub_one]
def Di:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Vm (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def w9:List (List Bool):=Di.map Vm
def a3:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Av (M:ℕ):Finset ℕ:=(a3.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def c9 (M k:ℕ):Prop:=¬ j4 (e5 M) (f4 M) (f8&&&M) k 1 (Av M)
def D2 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Bool:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (p5 pairs w.tt)&&beq w.hi (p4 pairs w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (w4 w.tt lanes)&&beq w.b (w5 w.tt lanes)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (m1 lanes.length) w.c)
def F0 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=p5 pairs w
 let hi:=p4 pairs w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=w4 w lanes
 let b:=w5 w lanes
 let c:=lor a b
 let nc:=xor (m1 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def r8:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then r8 xs acc else r8 xs (x::acc)
lemma N1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (h:D2 M pairs lanes w=true):d9 M pairs lanes w:=by
 unfold D2 at h;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,h9,i0,q2] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Rc w.tt lanes
 . rw [hb];exact Rd w.tt lanes
def step (w:List Bool) (g:Gate):List Bool:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f9 (J:List (List Bool)) (i:ℕ):ℕ:=u7 (J.map fun w=>w.getD i false)
theorem Sq (J:List (List Bool)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases J[r]? <;> simp
theorem t7 (J:List (List Bool)) (i r:ℕ) :
  (f9 J i).testBit r=(J.getD r []).getD i false:=by
 rw [f9,V7,Sq]
theorem W0 {J:List (List Bool)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_mem h
theorem V9 {J:List (List Bool)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Ss {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Sr {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Cx (J:List (List Bool)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < J.length
 . simp [h]
 . simp [h]
theorem W3 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f9 (J.map (fun w=>step w g)) i=f9 J i:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [t7,t7,Cx]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];rw [Ss (by rw [hl _ (W0 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [V9 (Nat.le_of_not_lt h)]
theorem Tc {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L<=i):f9 J i=0:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [t7,Nat.zero_testBit]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (W0 h)];exact hi)
 . rw [V9 (Nat.le_of_not_lt h)];rfl
theorem Ua {J:List (List Bool)} (hN:J.length=i1) (i r:ℕ) (hr:i1<=r) :
  (f9 J i).testBit r=false:=by
 rw [t7,V9 (by omega)];rfl
lemma Df {x:ℕ} (hx:∀ r,i1<=r->x.testBit r=false):x&&&b8=x:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,y3]
 by_cases h:r < i1 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Dj {x:ℕ} (hx:∀ r,i1<=r->x.testBit r=false):x|||b8=b8:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,y3]
 by_cases h:r < i1 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def W5 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem w6 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i1) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i1->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i1<=r->z.testBit r=false)) :
  f9 (J.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [t7,Cx]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte]
   have:=Sr (w:=J.getD r []) (g:=g)
   rw [hl _ (W0 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Dl:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def t9 (gs:List Gate):ℕ:=(gs.filter fun g=>Dl g.op).length
lemma Qe (C:Circuit):t9 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold t9 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem Te {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i1) (av:Finset ℕ) (e:∀ i,j0 b8 av (f9 J i))
  (g:Gate) (hg:W5 g) :
  ∃ z,(j0 b8 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e5 b8 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ f4 b8 a)) /\
   f9 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨o,n⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at o;simp only at n;have hi:=Ua hN;have l:∀ r,i1<=r->b8.testBit r=false:=fun r hr=>by rw [y3];simp;omega
 have hmk':∀ r,r < i1->b8.testBit r=true:=fun r hr=>by rw [y3];simp;omega
 match inputs,n with
 | [],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨b8,Or.inl (Or.inr (Or.inl rfl)),w6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],l r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),w6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨b8,Or.inl (Or.inr (Or.inl rfl)),w6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],l r⟩
 | [i],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨f9 J i,Or.inl (e i),w6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [t7,GateOp.eval],hi i r⟩
  . refine ⟨f9 J i,Or.inl (e i),w6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [t7,GateOp.eval],hi i r⟩
  . refine ⟨b8^^^f9 J i,?_,w6 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | m
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:b8^^^f9 J i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:b8^^^f9 J i=b8
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f9 J i,m,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,t7,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,l r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨f9 J i&&&f9 J j,?_,w6 hl hN _ _ ?_⟩
    . by_cases k:f9 J i&&&f9 J j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f9 J i&&&f9 J j=b8
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with v | u | t
          . simp [v] at k
          . left;rw [u,Nat.and_comm,Df (hi j)];exact e j
          . rcases e j with s | q | p
            . simp [s] at k
            . left;rw [q,Df (hi i)];exact e i
            . by_cases he:f9 J i=f9 J j
              . left;rw [he,Nat.and_self];exact e j
              . exact Or.inr (Or.inl ⟨_,t,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [t7,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨f9 J i|||f9 J j,?_,w6 hl hN _ _ ?_⟩
    . by_cases k:f9 J i|||f9 J j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f9 J i|||f9 J j=b8
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with v | u | t
          . left;rw [v,Nat.zero_or];exact e j
          . rw [u,Nat.or_comm,Dj (hi j)] at f;exact absurd rfl f
          . rcases e j with s | q | p
            . left;rw [s,Nat.or_zero];exact e i
            . rw [q,Dj (hi i)] at f;exact absurd rfl f
            . by_cases he:f9 J i=f9 J j
              . left;rw [he,Nat.or_self];exact e j
              . exact Or.inr (Or.inl ⟨_,t,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [t7,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨b8^^^f9 J i,?_,w6 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | m
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:b8^^^f9 J i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:b8^^^f9 J i=b8
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f9 J i,m,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,t7,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,l r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def H9 (gs:List Gate) (J:List (List Bool)):List (List Bool):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
theorem Tl (gs:List Gate) :
  ∀ J,H9 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp [H9]
 | cons g gs ih=>intro J;show H9 gs (J.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Tm (gs:List Gate) (hg:∀ g ∈ gs,W5 g)
  (p:f8≠0) (n:f8≠b8) :
  ∀ (L:ℕ) (J:List (List Bool)) (av:Finset ℕ),(∀ w ∈ J,w.length=L)->J.length=i1 ->
   (∀ i,j0 b8 av (f9 J i))->∀ o,f9 (H9 gs J) o=f8 ->
   j4 (e5 b8) (f4 b8) f8 gs.length (t9 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ e o ho
  rcases (ho ▸ e o) with h0 | h1 | l
  . exact absurd h0 p
  . exact absurd h1 n
  . exact l
 | cons g gs ih =>
  intro L J av hl hN e o ho;obtain ⟨z,hz,h⟩:=Te hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,m,rfl⟩:=mem_map.mp hw;simp [step,hl w0 m]
  have hN':(J.map (fun w=>step w g)).length=i1:=by simp [hN]
  have f:t9 gs<=t9 (g::gs):=by
   unfold t9;rw [List.filter_cons];split_ifs <;> simp
  rw [length_cons]
  rcases hz with q | ⟨a,ha,b,hb,r,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,j0 b8 av (f9 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact q
     . rw [W3 hl g hi];exact e i
    exact Or.inl (A7 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,j0 b8 (insert z av) (f9 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [W3 hl g hi]
       rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,r,z,hz,
     A7 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,j0 b8 (insert z av) (f9 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [W3 hl g hi]
       rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:t9 (g::gs)=t9 gs+1:=by
     unfold t9;rw [List.filter_cons,if_pos (by simp [Dl,k])];simp
    have j:t9 (g::gs) - 1=t9 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Ur:w9.length=i1:=by decide +kernel
lemma Dk:∀ w ∈ w9,w.length=12:=by decide +kernel
lemma G2:f8≠0/\f8≠b8/\f8&&&b8=f8:=by decide +kernel
lemma Ue:(List.range 12).all (fun i =>
 let x:=f9 w9 i
 beq x 0||beq x b8||(a3.map (fun u=>land u b8)).contains x)=true:=by decide +kernel
lemma Ud:u7 (Di.map (fun p=>(5949779058:ℕ).testBit (6*p.1.val+p.2.val)))=f8:=by decide +kernel
def M7 (i j w:Nat):Nat:=L5 (Nat.pow 2 i) fun pi=>L5 (Nat.pow 2 j) fun pj=>Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma oV (i j w:Nat):M7 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold M7;rw [z4,z4,O0,O0];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Rn (i j w k:Nat) :
  (M7 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [oV]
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
def l4:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>M7 i j (l4 xs w)
def U6:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (U6 xs)
theorem G0 (xs:List (Nat×Nat)) (w k:Nat) :
  (l4 xs w).testBit k=w.testBit (U6 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Rn i j _ k).trans (ih _)
theorem Rl (xs:List (Nat×Nat)):Function.Injective (l4 xs):=by
 intro x y eq;apply Nat.eq_of_testBit_eq;intro k;obtain ⟨j,rfl⟩:=(U6 xs).surjective k;simpa only [G0] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Rk (xs:List (Nat×Nat)) (a b:Nat) :
  l4 xs (a&&&b)=l4 xs a&&&l4 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [G0,Nat.testBit_land]
theorem Rt (xs:List (Nat×Nat)) (a b:Nat) :
  l4 xs (a|||b)=l4 xs a|||l4 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [G0,Nat.testBit_lor]
theorem Rm (xs:List (Nat×Nat)) (a b:Nat) :
  l4 xs (a^^^b)=l4 xs a^^^l4 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [G0,Nat.testBit_xor]
theorem Re (xs:List (Nat×Nat)):l4 xs 0=0:=by
 apply Nat.eq_of_testBit_eq;intro j;simp [G0]
theorem Qo (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  j4 (e5 m) (f4 m) g k nu s ->
  j4 (e5 (l4 xs m)) (f4 (l4 xs m))
   (l4 xs g) k nu (s.image (l4 xs)):=by
 let f:=l4 xs
 have fi:Function.Injective f:=Rl xs;have z0:f 0=0:=Re xs;have i {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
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
      . exact Finset.mem_insert.mpr (Or.inl (Rk xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Rt xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,i pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Rm xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def j7 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def U (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=¬ j4 (e5 M) (f4 M) (f8&&&M) k 1 (j7 M A)
def y8:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::y8 xs (am/2) else y8 xs (am/2)
def B (am:ℕ):List ℕ:=y8 a3 am
theorem Rg {M k:ℕ} (h:c9 M k):U M a3 k:=h
theorem Ci {M k:ℕ} (h:U M a3 k):c9 M k:=h
theorem Tp {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):j7 M A ⊆ j7 M A':=by
 intro x hx;simp only [j7,Finset.mem_filter,List.mem_toFinset,mem_map] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem Br {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':U M A' k):U M A k :=
 fun hb=>h' (C5 hb (Tp h))
theorem Qw {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':U M A' k):U M A k :=
 Br (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem M6 (L:List ℕ):∀ (am a:ℕ),a ∈ y8 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [y8] at ha
 | cons x xs ih =>
  intro am a ha;simp only [y8] at ha;split_ifs at ha
  . rcases mem_cons.mp ha with rfl | h'
    . exact mem_cons.mpr (Or.inl rfl)
    . exact mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Qf (am:ℕ) {M k:ℕ} (h:c9 M k):U M (B am) k :=
 Br (fun a ha=>M6 a3 am a ha) h
def Z (M:ℕ) (A:List ℕ) (K:ℕ) (e:List ℕ):Prop:=∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ j7 M A->(∀ r ∈ e,r&&&M ∈ S)->¬ l9 (e5 M) (f4 M) (f8&&&M) 1 0 zs S
theorem S6 {M K:ℕ} {A:List ℕ} (h:Z M A K []) :
  U M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Rs hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
theorem Sc (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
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
   intro x hx;have hxA:=hS hx;simp only [j7,Finset.mem_filter,List.mem_toFinset,mem_map] at hxA ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=List.all_eq_true.mp hA a ha;simp only [or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | h
   . exact absurd hx hw
   . exact h
def I0 (M:ℕ) (e:List ℕ) (l:List J):Bool:=e.all (fun r=>(l.map J.tt).contains (land r M))
def k5 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List J :=
 let pairs:=r0 M target (List.range i1)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (r8 raw []).map (F0 pairs lanes)
def w3 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ):Bool :=
 let pairs:=r0 M target (List.range i1)
 beq (land M b8) M &&
 beq target (land f8 M)&&!beq target 0&&!beq target M &&
 beq ngoal (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq guard (f0 lanes.length) &&
 beq binit (j6 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land f8 p.1) 0&&!beq (land f8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map J.tt).Nodup &&
 e.all (D2 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d6 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=r0 M target (List.range i1)
 beq (land M b8) M &&
 beq target (land f8 M)&&!beq target 0&&!beq target M &&
 beq ngoal (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq guard (f0 lanes.length) &&
 beq binit (j6 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land f8 p.1) 0&&!beq (land f8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def k6 (M target ngoal m60:ℕ):Bool :=
 let pairs:=r0 M target (List.range i1)
 beq (land M b8) M &&
 beq target (land f8 M)&&!beq target 0&&!beq target M &&
 beq ngoal (xor M target) &&
 beq m60 (2^pairs.length - 1)
def c4 (M guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 beq guard (f0 lanes.length) &&
 beq binit (j6 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land f8 p.1) 0&&!beq (land f8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
theorem c6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (hb:k6 M target ngoal m60=true)
  (hl:c4 M guard binit K lanes=true) :
  d6 M target ngoal m60 guard binit K lanes=true:=by
 unfold d6;unfold k6 at hb;unfold c4 at hl;simp only [and_eq_true] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
theorem Ry (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ) :
  w3 M target ngoal m60 guard binit K lanes e A =
   (d6 M target ngoal m60 guard binit K lanes &&
   decide (e.map J.tt).Nodup &&
   e.all (D2 M (r0 M target (List.range i1)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem Cu:∀ (xs e:List ℕ) (y:ℕ),y ∈ r8 xs e<->y ∈ xs\/y ∈ e:=by
 intro xs
 induction xs with
 | nil=>intro e y;simp [r8]
 | cons x xs ih =>
  intro e y
  by_cases hc:e.contains x=true
  . have hx:x ∈ e:=List.contains_iff_mem.mp hc
    rw [r8,if_pos hc,ih,mem_cons];constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [r8,if_neg hc,ih,mem_cons,mem_cons]
    tauto
theorem Rz:∀ (xs e:List ℕ),e.Nodup->(r8 xs e).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro e h;rw [r8];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro e h
  by_cases hc:e.contains x=true
  . rw [r8,if_pos hc];exact ih e h
  . rw [r8,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Vl (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(F0 pairs lanes w).tt=w:=rfl
theorem Tj (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (F0 pairs lanes)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Vl]
theorem Db (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (k5 M target lanes A).map J.tt =
   r8 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Tj _ _ _
theorem Td {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  D2 M pairs lanes (F0 pairs lanes y)=true:=by
 unfold D2 F0;simp only [hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem Cy {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:J}
  (hw:w ∈ k5 M target lanes A) :
  ∃ x ∈ A,w=F0 (r0 M target (List.range i1)) lanes (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only [k5,mem_map] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Cu _ [] y).mp hy;simp only [List.not_mem_nil,or_false,List.mem_filter,mem_map,and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem U4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:d6 M target ngoal m60 guard binit K lanes=true) :
  w3 M target ngoal m60 guard binit K lanes (k5 M target lanes A) A=true:=by
 rw [Ry,h,Bool.true_and];simp only [and_eq_true,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Db];exact Rz _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=Cy hw;exact Td (by rw [h9,h9,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((k5 M target lanes A).map J.tt).contains (land x M))=true
   rw [Db]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr;apply (Cu _ _ _).mpr;left;simp only [List.mem_filter,mem_map,and_eq_true,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=Cy hw;exact List.contains_iff_mem.mpr (mem_map.mpr ⟨x,hx,rfl⟩)
theorem F {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Tq ha hl
theorem Rf {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:Z M A K req'):Z M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp e r hr))) hpor
theorem Qa {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:U M A K) :
  Z M A K req:=by
 intro zs S f hS _ e;exact h (C5 (M8 (Bo (m3 e)) f (le_refl 1)) hS)
theorem Ct {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A req:List ℕ}
  (ag:w3 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1))
  (am:∀ l ∈ inpw.sublists.filter (fun l=>I0 M req l&&u9 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ l9 (e5 M) (f4 M) target 1 0 zs (l.map J.tt).toFinset) :
  Z M A K req:=by
 unfold w3 at ag;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h9,q2,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at ag
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a2,i⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=ag
 have be:target≠0:=fun he=>by simp [he] at ht0_b
 have bd:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=r0 M target (List.range i1)
 have k:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=U9 M target (List.range i1)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j4 (e5 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (j7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨a1,aw⟩,htp1⟩,au⟩,_⟩:=hL_chk p hp;have t:target&&&p.1=f8&&&p.1:=by
   rw [i,Nat.and_assoc,Nat.and_comm M p.1,a1]
  refine ⟨a1,?_,?_,au,?_⟩
  . rw [t];intro he;simp [he] at aw
  . rw [t];intro he;simp [he] at htp1
  . rw [t];exact hL p hp
 have m:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S j al ax y;rw [<- i] at y
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have aj:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist;have v:(l.map J.tt).Nodup:=by
  have aq:(l.map J.tt).Sublist (inpw.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact hnd_inpw.sublist aq
 have f:∀ w ∈ l,d9 M pairs lanes w:=fun w hw =>
  N1 (hwf_inpw w (List.mem_filter.mp hw).1)
 have af:(l.map J.tt).toFinset=S:=by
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
 have hpor':l9 (e5 M) (f4 M) target 1 0 zs (l.map J.tt).toFinset:=af ▸ y;have htr':=m3 hpor';have ad:l.length<=K+1:=by
  have:=m7 htr'
  rw [List.toFinset_card_of_nodup v,List.length_map] at this;omega
 have hbi:=M2 K lanes (by omega)
  (fun p hp=>⟨(m p hp).1,by have:=(m p hp).2;omega⟩)
 have hsc:=H3 f (by omega)
 have hsub_bi:=k4 lanes.length (j6 K lanes) (f1 l) hbi.1 hsc.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=m _ o
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have ak:o9 (fun M'=>j7 M' A) lanes K 1 (binit - f1 l) l:=by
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
  rw [hguard];exact C4 (avM_fn:=fun M'=>j7 M' A) s v f ak htr' j
 have bl:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=C3 k f htr';rw [hl,y6] at h1;have ai:0 < pairs.length:=by
     have ay:∃ b < i1,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply be;apply Nat.eq_of_testBit_eq;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i1
      . by_cases aa:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' aa)
        . have av:M.testBit b=false:=Bool.eq_false_iff.mpr aa
          rw [i,Nat.testBit_land,av,Bool.and_false]
      . have aa:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) a2
         rw [Nat.testBit_land,y3] at this;simp [hb'] at this;exact this
        rw [i,Nat.testBit_land,aa,Bool.and_false]
     have az:∃ b < i1,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply bd;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < i1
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
         rw [Nat.testBit_land,y3] at this;simp [hb'] at this;exact this
        rw [i,Nat.testBit_land,aa,Bool.and_false]
     obtain ⟨p,au,bj,bi⟩:=ay;obtain ⟨q,bh,bg,bf⟩:=az;have o:(p,q) ∈ pairs:=by
      simp only [pairs,T8,H1,List.mem_flatMap,mem_map,List.mem_filter,List.mem_range,
       and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨au,bj,bi⟩,q,⟨bh,bg,bf⟩,rfl⟩
     exact List.length_pos_of_mem o
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt ai) (by decide)
    omega
  . rfl
 have bk:u9 m60 guard binit K l=true:=by
  unfold u9;simp only [bl,Bool.not_false,Bool.true_and,and_eq_true,Nat.ble_eq,Nat.beq_eq,h9];refine ⟨⟨⟨ad,ar⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:beq l.length (K+1)
    . simp only [Bool.not_false];exact C3 k f htr'
    . simp only [Bool.not_true];exact A6 k v f htr' j (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact T1 k v f htr' j h
    . rfl
 have ah:I0 M req l=true:=by
  simp only [I0,List.all_eq_true,h9,List.contains_iff_mem];intro r hr;have hrS:=ax r hr;rw [<- af] at hrS;exact List.mem_toFinset.mp hrS
 have ac:l ∈ inpw.sublists.filter (fun l=>I0 M req l&&u9 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨aj,by simp [ah,bk]⟩
 exact am l ac zs j hpor'
theorem Qp {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A:List ℕ}
  (ae:w3 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1))
  (ac:u9 m60 guard binit K inpw=true ->
   !j2 M target ngoal m60 guard K true 0 (sub binit (f1 inpw)) inpw=true) :
  Z M A K A:=by
 unfold w3 at ae;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h9,q2,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at ae
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a2,k⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=ae
 have aw:target≠0:=fun he=>by simp [he] at ht0_b
 have av:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=r0 M target (List.range i1)
 have i:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=U9 M target (List.range i1)
 have j:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j4 (e5 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (j7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z,ao⟩,htp1⟩,am⟩,_⟩:=hL_chk p hp;have t:target&&&p.1=f8&&&p.1:=by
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
 have f:∀ w ∈ inpw,d9 M pairs lanes w:=fun w hw=>N1 (hwf_inpw w hw);have aj:(inpw.map J.tt).toFinset=S:=by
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
 have hpor':l9 (e5 M) (f4 M) target 1 0 zs (inpw.map J.tt).toFinset:=aj ▸ v;have htr':=m3 hpor';have ab:inpw.length<=K+1:=by
  have:=m7 htr'
  rw [List.toFinset_card_of_nodup hnd_inpw,List.length_map] at this;omega
 have hbi:=M2 K lanes (by omega)
  (fun p hp=>⟨(o p hp).1,by have:=(o p hp).2;omega⟩)
 have hsc:=H3 f (by omega)
 have hsub_bi:=k4 lanes.length (j6 K lanes) (f1 inpw) hbi.1 hsc.1 (fun idx e=>by
  have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=o _ r
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have a1:o9 (fun M'=>j7 M' A) lanes K 1 (binit - f1 inpw) inpw:=by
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
  rw [hguard];exact C4 (avM_fn:=fun M'=>j7 M' A) j hnd_inpw f a1 htr' m
 have bf:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=C3 i f htr';rw [hl,y6] at h1;have af:0 < pairs.length:=by
     have aq:∃ b < i1,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply aw;apply Nat.eq_of_testBit_eq;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i1
      . by_cases aa:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' aa)
        . have an:M.testBit b=false:=Bool.eq_false_iff.mpr aa
          rw [k,Nat.testBit_land,an,Bool.and_false]
      . have aa:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) a2
         rw [Nat.testBit_land,y3] at this;simp [hb'] at this;exact this
        rw [k,Nat.testBit_land,aa,Bool.and_false]
     have ar:∃ b < i1,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply av;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < i1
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
         rw [Nat.testBit_land,y3] at this;simp [hb'] at this;exact this
        rw [k,Nat.testBit_land,aa,Bool.and_false]
     obtain ⟨p,am,bd,bc⟩:=aq;obtain ⟨q,bb,ba,b2⟩:=ar;have r:(p,q) ∈ pairs:=by
      simp only [pairs,T8,H1,List.mem_flatMap,mem_map,List.mem_filter,List.mem_range,
       and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨am,bd,bc⟩,q,⟨bb,ba,b2⟩,rfl⟩
     exact List.length_pos_of_mem r
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt af) (by decide)
    omega
  . rfl
 have be:u9 m60 guard binit K inpw=true:=by
  unfold u9;simp only [bf,Bool.not_false,Bool.true_and,and_eq_true,Nat.ble_eq,Nat.beq_eq,h9];refine ⟨⟨⟨ab,al⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:beq inpw.length (K+1)
    . simp only [Bool.not_false];exact C3 i f htr'
    . simp only [Bool.not_true];exact A6 i hnd_inpw f htr' m (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact T1 i hnd_inpw f htr' m h
    . rfl
 have h1:=Cl (avM_fn:=fun M'=>j7 M' A) aw av i j K true 0
  (binit - f1 inpw) zs inpw hnd_inpw f a1 hpor' m
 rw [<- hngoal,<- hm60,<- hguard] at h1;have h2:=ac be;change !j2 M target ngoal m60 guard K true 0 (binit - f1 inpw) inpw=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem F9 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (f:d6 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1))
  (e:([⟨0,sub binit (f1 (k5 M target lanes A)),k5 M target lanes A⟩]:List h7).all
   (fun s=>!j2 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K A :=
 Qp (U4 f) hL (fun _=>by simpa using e)
theorem Qs {K m:ℕ}
  (f:a3.all (fun x=>(land x b8==x)&&(x != 0)&&(x != b8))=true)
  (h:Z b8 (B m) K (B m)) (zs:List ℕ) (hk:zs.length<=K) :
  ¬ l9 (e5 b8) (f4 b8) f8 1 0 zs (B m).toFinset:=by
 have e {x:ℕ} (hx:x ∈ B m):x&&&b8=x/\x≠0/\x≠b8:=by
  have hp:=List.all_eq_true.mp f x (M6 a3 m x hx);simpa [and_eq_true,h9,and_assoc] using hp
 have ht:f8&&&b8=f8:=G2.2.2;rw [<- ht];apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx;have hp:=e hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(e hx).1];exact List.mem_toFinset.mpr hx
theorem a4 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':U M A' k):U M A k:=Qw h h'
theorem a5 (am:ℕ) {M k:ℕ} (h:c9 M k):U M (B am) k:=Qf am h
theorem b9 {M k:ℕ} (h:c9 M k):U M a3 k:=h
theorem d5 {M k:ℕ} (h:U M a3 k):c9 M k:=h
theorem d4 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=Sc w hA h1 h2
theorem d0 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:Z M A K req'):Z M A K req:=Rf e h
theorem I5 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:U M A K):Z M A K req:=Qa req h
theorem k7 {M K:ℕ} {A:List ℕ} (h:Z M A K []):U M A K:=S6 h
theorem N {a b:Bool} (h:(a&&b)=true):a=true:=(and_eq_true a b ▸ h).1
theorem O {a b:Bool} (h:(a&&b)=true):b=true:=(and_eq_true a b ▸ h).2
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=N (N (N h))
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=O (N (N h))
theorem E {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=O (N h)
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=O h
def N8 (M:ℕ) (A:List ℕ):List ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Bl {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ N8 M A<->x ∈ j7 M A:=by
 simp only [N8,j7,List.mem_filter,mem_map,Finset.mem_filter,List.mem_toFinset,
  and_eq_true,Bool.not_eq_true',Nat.beq_eq,h9]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def X (n:ℕ):List (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::X (n/4096)
def V (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool:=beq (l4 xs M) M'&&beq (l4 xs (land f8 M)) (land f8 M')&&(N8 M A).all (fun x=>(N8 M' A').contains (l4 xs x))
theorem Y {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:V xs M M' A A'=true)
  (h:U M' A' k):U M A k:=by
 unfold V at e;simp only [and_eq_true,Nat.beq_eq,h9,List.all_eq_true,List.contains_iff_mem] at e;obtain ⟨⟨hM,hT⟩,h12⟩:=e;intro hb;have hb':=Qo xs M (f8&&&M) k 1 (j7 M A) hb;rw [hM,hT] at hb';apply h;apply C5 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Bl.mp (h12 x (Bl.mpr hx))
lemma U2:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(y8 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [List.nodup_cons] at e;unfold y8;split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun f=>e.1 (M6 xs (m/2) x f),U2 xs (m/2) e.2⟩
  . exact U2 xs (m/2) e.2
def g0 (M_sub K_sub K:ℕ) (A:List ℕ):Bool:=beq (land M_sub b8) M_sub&&!beq (land f8 M_sub) 0&&!beq (land f8 M_sub) M_sub&&ble K ((A.filter (fun u=>f2 M_sub u)).length+K_sub)
theorem g5 {M_sub K_sub K m:ℕ}
  (r:a3.all (fun x=>(land x b8==x)&&(x != 0)&&(x != b8))=true)
  (a2:a3.Nodup)
  (e:g0 M_sub K_sub K (B m)=true)
  (hL:U M_sub (B m) K_sub) :
  Z b8 (B m) K (B m):=by
 unfold g0 at e;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h9] at e;obtain ⟨⟨⟨n,q⟩,ht1_b⟩,hlen_ge⟩:=e;have a1:f8&&&M_sub≠0:=fun h=>by simp [h] at q
 have z:f8&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:f8&&&b8=f8:=G2.2.2;have j {x:ℕ} (hx:x ∈ B m):x&&&b8=x/\x≠0/\x≠b8:=by
  have hp:=List.all_eq_true.mp r x (M6 a3 m x hx);simpa [and_eq_true,h9,and_assoc] using hp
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
 subst v;have htr:=m3 o;have k:∀ t ∈ (B m).toFinset,j0 M_sub (j7 M_sub (B m)) (t&&&M_sub):=by
  intro t p;have hu:=List.mem_toFinset.mp p
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,aa⟩:=Bm n a1 z zs 1 (B m).toFinset (j7 M_sub (B m)) htr k;have s:(B m).Nodup:=U2 a3 m a2;have i:((B m).toFinset.filter (fun w=>f2 M_sub w=true)) =
   ((B m).filter (fun w=>f2 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>f2 M_sub w=true)).card =
   ((B m).filter (fun w=>f2 M_sub w)).length:=by
  rw [i,List.toFinset_card_of_nodup (s.filter _)]
 have f:mc<=K_sub:=by omega
 exact hL (M8 aa f (le_refl 1))
def C6 (f e K:ℕ) (h:List ℕ) (M:ℕ) :
  List J->List ℕ->ℕ->ℕ->ℕ->List J->List h7
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List h7) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List h7) [] [⟨0,pz,l⟩]
      (Bool.rec
       (Bool.rec true (p0 f l) (beq len K))
       (beq (c7 false l) f)
       (beq len (K+1))))
    (!acc.isEmpty&&beq cut1 f)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List h7) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List h7)
       (Bool.rec (motive:=fun _=>List h7) []
        (C6 f e K h M ws sufsTl len pz cut1 acc)
        (beq (lor cut1 suf) f))
       []
       (h.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List h7) []
       (L5 (sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List h7) []
         (L5 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List h7) []
           (C6 f e K h M ws sufsTl (succ len) pz' cut1' (w::acc))
           (beq (lor cut1' suf) f))
         (beq (land pz' e) e))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def u0 (j f h K:ℕ) (i:List ℕ) (M:ℕ) (e:List J):List h7:=C6 j f K i M e (D4 true e) 0 h 0 []
lemma Tb (l1 l2:List J):f1 (l1++l2)=f1 l1+f1 l2:=by
 induction l1 with
 | nil=>simp [f1]
 | cons w ws ih=>change w.c+f1 (ws++l2)=(w.c+f1 ws)+f1 l2;omega
lemma Tn {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d9 M pairs lanes w) (r:ℕ) (hr:pairs.length<=r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,q6,q5];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma S8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List J} (e:∀ w ∈ ws,d9 M pairs lanes w) (r:ℕ) (hr:pairs.length<=r) :
  (c7 d ws).testBit r=false:=by
 rw [k8];simp only [List.any_eq_false];intro w hw;have h1:=Tn (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(e w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma Bp {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (f:∀ w ∈ ws,d9 M pairs lanes w) (h:c7 false ws=2^pairs.length - 1) :
  c7 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,k8,List.any_eq_true] at hf;obtain ⟨w,hw,e⟩:=hf;rw [k8,List.any_eq_true];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,Nat.testBit_land,and_eq_true] at e;exact e.2
 . have i:pairs.length<=r:=by omega
   rw [S8 f r i,Nat.testBit_two_pow_sub_one];simp [hr]
lemma Bj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d9 M pairs lanes w) (f:∀ w ∈ ws,d9 M pairs lanes w)
  (e:c7 true (l1++l2)=2^pairs.length - 1) :
  lor (c7 true l1) (c7 true ws)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;change ((c7 true l1)|||(c7 true ws)).testBit r=_;rw [Nat.testBit_lor]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,y0,Nat.testBit_lor,or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [k8,List.any_eq_true] at h2
     obtain ⟨w,hw,l⟩:=h2;have k:(c7 true ws).testBit r=true:=by
      rw [k8,List.any_eq_true];exact ⟨w,i.subset hw,l⟩
     rw [k,Bool.or_true]
 . have j:pairs.length<=r:=by omega
   rw [S8 h r j,S8 f r j,Nat.testBit_two_pow_sub_one];simp [hr]
lemma Rb {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K<=15) (f:∀ p ∈ lanes,1<=p.2/\p.2<=16+K)
  {p q:List J} (h:∀ w ∈ p,d9 M pairs lanes w) (j:∀ w ∈ q,d9 M pairs lanes w)
  (l:(p++q).length<=K+1)
  (hg:(j6 K lanes - f1 (p++q))&&&f0 lanes.length=f0 lanes.length) :
  (j6 K lanes - f1 p)&&&f0 lanes.length=f0 lanes.length:=by
 have hbi:=M2 K lanes (by omega)
  (fun r hr=>⟨(f r hr).1,by have:=(f r hr).2;omega⟩)
 have i:∀ w ∈ p++q,d9 M pairs lanes w:=fun w hw=>by
  rcases mem_append.mp hw with hp | hq
  . exact h w hp
  . exact j w hq
 have hsc_pq:=H3 i (by omega)
 have hsc_p:=H3 h (by simp at l;omega)
 have hsub_pq:=k4 lanes.length (j6 K lanes) (f1 (p++q)) hbi.1 hsc_pq.1 (fun idx e=>by
  have k:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ k
  rw [hbi.2 idx e,(hsc_pq.2 idx e).1];have:=(hsc_pq.2 idx e).2;omega)
 have hsub_p:=k4 lanes.length (j6 K lanes) (f1 p) hbi.1 hsc_p.1 (fun idx e=>by
  have k:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ k
  rw [hbi.2 idx e,(hsc_p.2 idx e).1];have:=(hsc_p.2 idx e).2;simp at l;omega)
 rw [r5 lanes.length _ hsub_pq.1] at hg;rw [r5 lanes.length _ hsub_p.1];intro idx e;have h1:=hg idx e;rw [hsub_pq.2 idx e,(hsc_pq.2 idx e).1] at h1;rw [hsub_p.2 idx e,(hsc_p.2 idx e).1];have hle_sl:g7 p idx<=g7 (p++q) idx:=by
  clear h1 hsub_pq hsub_p hsc_pq hsc_p hbi hg i h j l
  induction p with
  | nil=>simp [g7]
  | cons w ws ih=>simp only [List.cons_append,g7];exact Nat.add_le_add_left ih _
 omega
lemma Bk {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {ao:List ℕ}
  (aq:K<=15) (ag:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws acc l2:List J),
   l2.Sublist ws ->
   ((acc.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,d9 M pairs lanes w) ->
   I0 M ao (acc.reverse++l2)=true ->
   u9 (2^pairs.length - 1) (f0 lanes.length) (j6 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,j6 K lanes - f1 (acc.reverse++l2),acc.reverse++l2⟩:h7) ∈
    C6 (2^pairs.length - 1) (f0 lanes.length) K ao M ws (D4 true ws)
     acc.length (j6 K lanes - f1 acc.reverse) (c7 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 e _ n _ z
  cases e
  simp only [List.append_nil] at n z ⊢;unfold u9 at z;simp only [and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,h9] at z;obtain ⟨⟨⟨⟨au,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=z;have v:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at au
   | cons _ _=>rfl
  have an:c7 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Bp n hnc
  unfold C6;have af:(!acc.isEmpty&&beq (c7 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [v,an]
  have ae:Bool.rec
    (Bool.rec true (p0 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
    (beq (c7 false acc.reverse) (2^pairs.length - 1))
    (beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [e0,false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [e0,↓reduceIte]
       have ap:acc.length=K:=Nat.beq_eq.mp h2;simp [ap] at hdj;exact hdj
   . simp only [e0,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [af];change (⟨0,j6 K lanes - f1 acc.reverse,acc.reverse⟩:h7) ∈
   Bool.rec (motive:=fun _=>List h7) [] [⟨0,j6 K lanes - f1 acc.reverse,acc.reverse⟩]
    (Bool.rec
     (Bool.rec true (p0 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
     (beq (c7 false acc.reverse) (2^pairs.length - 1))
     (beq acc.length (K+1)))
  rw [ae];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 e a1 n a2 z;have f:∀ x ∈ acc.reverse,d9 M pairs lanes x:=fun x hx=>n x (List.mem_append_left _ hx);have ai:d9 M pairs lanes w:=n w (List.mem_append_right _ (List.mem_cons_self));have i:∀ x ∈ ws,d9 M pairs lanes x:=fun x hx=>n x (List.mem_append_right _ (List.mem_cons_of_mem _ hx));have aj:∀ x ∈ acc.reverse++l2,d9 M pairs lanes x:=fun x hx=>by
   rcases mem_append.mp hx with ha | hl
   . exact f x ha
   . exact n x (List.mem_append_right _ (e.subset hl))
  have hok_u:=z;unfold u9 at hok_u;simp only [and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,h9] at hok_u;have h:c7 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Bp aj hnc
  rw [Sz true (w::ws)];unfold C6;simp only [mem_append]
  cases e with
  | cons _ hsub' =>
   left;have q:ao.any (fun r=>beq (land r M) w.tt)=false:=by
    cases hr_any:ao.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso
      obtain ⟨r,ak,al⟩:=List.any_eq_true.mp hr_any;have hreq_all:=List.all_eq_true.mp a2 r ak;rw [List.contains_iff_mem] at hreq_all;have aa:land r M=w.tt:=Nat.beq_eq.mp al;rw [aa] at hreq_all;rw [List.map_append,List.nodup_append] at a1;obtain ⟨hnd1,ah,am⟩:=a1;rw [List.map_cons,List.nodup_cons] at ah;rw [List.map_append,mem_append] at hreq_all
      rcases hreq_all with u | y
      . exact am w.tt u w.tt (List.mem_cons_self) rfl
      . exact ah.1 ((List.Sublist.map J.tt hsub').subset y)
   have j:lor (c7 true acc.reverse) (c7 true ws)=2^pairs.length - 1 :=
    Bj hsub' f i h
   simp only [q,j,Nat.beq_refl,e0,false_eq_true,↓reduceIte];have hnd':((acc.reverse++ws).map J.tt).Nodup:=by
    have o:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact a1.sublist (o.map J.tt)
   have hwf':∀ x ∈ acc.reverse++ws,d9 M pairs lanes x:=fun x hx=>by
    rcases mem_append.mp hx with ha | ar
    . exact f x ha
    . exact i x ar
   exact ih acc l2 hsub' hnd' hwf' a2 z
  | cons_cons _ hsub' =>
   rename_i l2';right;have m:ble (succ acc.length) (K+1)=true:=by
    apply Nat.ble_eq.mpr;have hl:=hok_u.1.1.1.2;simp only [length_append,List.length_reverse,length_cons] at hl;omega
   have l:(w::acc).reverse++l2'=acc.reverse++(w::l2'):=by simp
   have ac:f1 (w::acc).reverse=f1 acc.reverse+w.c:=by
    rw [List.reverse_cons,Tb];change f1 acc.reverse+(w.c+0)=_;omega
   have ad:sub (j6 K lanes - f1 acc.reverse) w.c =
     j6 K lanes - f1 (w::acc).reverse:=by
    rw [ac];exact Nat.sub_sub _ _ _
   have k:∀ x ∈ (w::acc).reverse,d9 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact f x ha
    . exact ai
   have hwf_l2':∀ x ∈ l2',d9 M pairs lanes x:=fun x hx=>i x (hsub'.subset hx);have s:(j6 K lanes - f1 (w::acc).reverse)&&&f0 lanes.length =
     f0 lanes.length:=by
    apply Rb aq ag k hwf_l2'
    . rw [l];exact hok_u.1.1.1.2
    . rw [l];exact hok_u.1.1.2
   have t:lor (c7 true acc.reverse) w.s1=c7 true (w::acc).reverse:=by
    rw [List.reverse_cons,y0];change (c7 true acc.reverse)|||w.s1=(c7 true acc.reverse)|||(w.s1|||0);simp
   have j:lor (c7 true (w::acc).reverse) (c7 true ws)=2^pairs.length - 1:=by
    apply Bj hsub' k i;rw [l];exact h
   simp only [m,e0,↓reduceIte,z4,ad,h9,s,Nat.beq_refl,t,j];have hnd':(((w::acc).reverse++ws).map J.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using a1
   have hwf':∀ x ∈ (w::acc).reverse++ws,d9 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using n
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [l];exact a2) (by rw [l];exact z)
   simpa [l] using hres
theorem Ru {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A req:List ℕ}
  (t:w3 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1))
  (ab:(u0 m60 guard binit K req M inpw).all
   (fun s=>!j2 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K req:=by
 have hchk0:=t;unfold w3 at t;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h9,q2,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at t
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ae⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,k⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=t
 have ak:target≠0:=fun he=>by simp [he] at ht0_b
 have aj:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=r0 M target (List.range i1)
 have a2:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=U9 M target (List.range i1)
 have i:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j4 (e5 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (j7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨o,ag⟩,htp1⟩,al⟩,_⟩:=k p hp;have j:target&&&p.1=f8&&&p.1:=by
   rw [ae,Nat.and_assoc,Nat.and_comm M p.1,o]
  refine ⟨o,?_,?_,al,?_⟩
  . rw [j];intro he;simp [he] at ag
  . rw [j];intro he;simp [he] at htp1
  . rw [j];exact hL p hp
 have f:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(k p hp).1.2,(k p hp).2⟩;have n:∀ w ∈ inpw,d9 M pairs lanes w:=fun w hw=>N1 (hwf_inpw w hw);apply Ct hchk0 hL;intro l hl zs z hpor';obtain ⟨m,v⟩:=List.mem_filter.mp hl;have h:l.Sublist inpw:=List.mem_sublists.mp m;obtain ⟨a1,af⟩:=and_eq_true _ _ ▸ v;have q:(⟨0,binit - f1 l,l⟩:h7) ∈ u0 m60 guard binit K req M inpw:=by
  unfold u0;rw [hm60,hguard,hbinit];have h1:=Bk hK15 f inpw [] l h
   (by simpa using hnd_inpw) (by simpa using n)
   (by simpa using a1) (by simpa [hm60,hguard,hbinit] using af)
  simpa [f1,c7] using h1
 have x:∀ w ∈ l,d9 M pairs lanes w:=fun w hw=>n w (h.subset hw);have y:(l.map J.tt).Nodup:=hnd_inpw.sublist (h.map J.tt);have htr':=m3 hpor';have hcard_l:l.length<=K+1:=by
  have:=m7 htr'
  rw [List.toFinset_card_of_nodup y,List.length_map] at this;omega
 have hbi:=M2 K lanes (by omega)
  (fun p hp=>⟨(f p hp).1,by have:=(f p hp).2;omega⟩)
 have hsc:=H3 x (by omega)
 have hsub_bi:=k4 lanes.length (j6 K lanes) (f1 l) hbi.1 hsc.1 (fun idx e=>by
  have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ r
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have aa:o9 (fun M'=>j7 M' A) lanes K 1 (binit - f1 l) l:=by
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
 have h1:=Cl (avM_fn:=fun M'=>j7 M' A) ak aj a2 i K true 0
  (binit - f1 l) zs l y x aa hpor' z
 rw [<- hngoal,<- hm60,<- hguard] at h1;have h2:=List.all_eq_true.mp ab ⟨0,binit - f1 l,l⟩ q;change !j2 M target ngoal m60 guard K true 0 (binit - f1 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem c8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (f:d6 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1))
  (e:(u0 m60 guard binit K req M (k5 M target lanes A)).all
   (fun s=>!j2 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K req :=
 Ru (U4 f) hL e
theorem e1 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (f:d6 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1))
  (e:(u0 m60 guard binit K [] M (k5 M target lanes A)).all
   (fun s=>!j2 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  U M A K :=
 S6 (c8 f hL e)
theorem v9 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (f:d6 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,c9 p.1 (p.2 - 1))
  (e:(u0 m60 guard binit K [] M (k5 M target lanes a3)).all
   (fun s=>!j2 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  c9 M K :=
 Ci (e1 f (fun p hp=>Rg (hL p hp)) e)
theorem Bn {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {e:List J}
  (hI:e=k5 M target lanes A)
  (h:d6 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1))
  (f:([⟨0,sub binit (f1 e),e⟩]:List h7).all
   (fun s=>!j2 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K A:=by
 subst hI;exact F9 h hL f
noncomputable abbrev B3 (cell target ngoal m60 guard k:ℕ) (s:h7):Bool :=
 !j2 cell target ngoal m60 guard k true s.ls s.pz s.ws
noncomputable abbrev W4 (cell target ngoal m60 guard k:ℕ) (q:Bool×h7):Bool :=
 !j2 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
noncomputable abbrev a8 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (u0 M60 GD BI K req M (k5 M T L A)).all (B3 M T NG M60 GD K)
theorem Sw {K m60 ngoal:ℕ} {n:List ℕ}
  (v:d6 b8 f8 ngoal m60 0 0 K []=true)
  (q:a3.all (fun x=>(land x b8==x)&&(x != 0)&&(x != b8))=true)
  (u:(u0 m60 0 0 K [] b8 (k5 b8 f8 [] a3)).all
   (fun s=>n.any (fun m=>s.ws.map J.tt==B m))=true)
  (t:∀ m ∈ n,Z b8 (B m) K (B m)) :
  c9 b8 K:=by
 have hchkA:=U4 (A:=a3) v;have hchk0:=hchkA;unfold w3 at hchkA;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h9,q2,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=r0 b8 f8 (List.range i1)
 have j:∀ w ∈ k5 b8 f8 [] a3,d9 b8 pairs [] w :=
  fun w hw=>N1 (hwf_inpw w hw)
 apply Ci;apply S6;apply Ct hchk0 a6;intro l hl zs hz hp;obtain ⟨f,k⟩:=List.mem_filter.mp hl;have p:l.Sublist (k5 b8 f8 [] a3):=List.mem_sublists.mp f;obtain ⟨o,r⟩:=and_eq_true _ _ ▸ k;have i:(⟨0,0 - f1 l,l⟩:h7) ∈
   u0 m60 0 0 K [] b8 (k5 b8 f8 [] a3):=by
  unfold u0;have h1:=Bk (lanes:=[]) hK15 (fun _ h=>by cases h)
   (k5 b8 f8 [] a3) [] l p
   (by simpa using hnd_inpw) (by simpa using j)
   (by simpa using o) (by simpa [hm60,f0,j6] using r)
  rw [hm60];simpa [f1,c7,f0,j6] using h1
 have h:=List.all_eq_true.mp u ⟨0,0 - f1 l,l⟩ i;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Qs q (t m hm) zs hz hp
abbrev aF (x:ℕ):=V (X x)
abbrev aN:=34905131040
abbrev bL:=4363141380
abbrev bR:=17452565520
abbrev dh:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev dm:=67645734912
abbrev dn:=1090785345
abbrev dp:=8726282760
abbrev dq:=2181570690
abbrev dr:=16515072
abbrev ds:=0x7fffffffffffffff
abbrev dt:=46182173419
abbrev du:=0xffffffffffffffffffffffff
abbrev dv:=50478189551
abbrev dw:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev dx:=24696157655
abbrev dy:=0x7ffffffffffffffffffffffff
abbrev dz:=56922430837
abbrev ea:=63366479611
abbrev eb:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ec:=258048
abbrev ed:=0xfffffffffffffffffffffffff
abbrev ee:=56908537205
abbrev ef:=0x20820820820820820820820820820820820820820820
abbrev eg:=16110060495
abbrev eh:=0x820820
abbrev ei:=54761045235
abbrev ej:=20401173696
abbrev ek:=0xffffffffffffffff
abbrev el:=68719472703
abbrev em:=0x820820820820820820820820
abbrev en:=41876093376
abbrev eo:=32723437440
abbrev ep:=25082032151
abbrev er:=0x7ffffffff
abbrev es:=0x20820820820820820820820
abbrev et:=59056029175
abbrev eu:=0x20820820
abbrev ev:=0x820820820820820820820820820820820820820820820820820820820
abbrev ew:=23991510422
abbrev ex:=0x20820820820820
abbrev ey:=42530404800
abbrev ez:=22548664341
abbrev fa:=63366479552
abbrev fb:=31146116957
abbrev fc:=20401173715
abbrev fd:=20401172499
abbrev fe:=25082033623
abbrev ff:=15270936576
abbrev fg:=0xfffffffff
abbrev fh:=57982283190
abbrev fj:=41886157287
abbrev fk:=7516221888
abbrev fl:=0xfffffffffffffffffffff
abbrev fm:=0x20820
abbrev fo:=5949779058
abbrev fp:=61218226233
abbrev fq:=56908533813
abbrev fr:=45098992525
abbrev fs:=45097943689
abbrev ft:=41886314535
abbrev fu:=37580966115
abbrev fv:=0x7fffffffffffff
abbrev fw:=0x461c07cc35e6584d208880e0c984f14b8d110a890
abbrev fx:=0x20820820820
abbrev fy:=5379197026
abbrev fz:=1056964608
abbrev ga:=0x8659669a68a38e3924920861
abbrev gb:=0x3007863417c740288810e59471a2a010328940f59571b8a140488a4458cb
abbrev gc:=62769697677
abbrev gf:=56706990132
abbrev gg:=25082033600
abbrev gh:=22548579669
abbrev gi:=22548579648
abbrev gj:=0x820820820
abbrev gk:=0x218618649a69a68e38e5960
abbrev gl:=11274987
abbrev gm:=1084229730
abbrev gn:=51545182469
abbrev gp:=41875933671
abbrev gq:=39738300736
abbrev gr:=39728601408
abbrev gu:=39728599040
abbrev gv:=20401095891
abbrev gw:=7516193223
abbrev gx:=62282109577
abbrev gy:=37581109440
abbrev gz:=23622410262
abbrev ia:=20719862976
abbrev ib:=18253612113
abbrev ic:=13962052416
abbrev ie:=7633662400
abbrev ig:=7516221447
abbrev ii:=5377248368
abbrev ij:=56922430784
abbrev ik:=52626194481
abbrev il:=48330181485
abbrev im:=46182349504
abbrev io:=39738298368
abbrev ip:=25081939415
abbrev iq:=23991510400
abbrev ir:=23622411670
abbrev it:=23622411648
abbrev iu:=15036112896
abbrev iv:=0xfffffffffffffff
abbrev iw:=1084370034
abbrev ix:=0x3003843c340244534119e2222612a02e31df51669c
abbrev iy:=0x28442218131f00778d6194932433e12c54632023a0
abbrev iz:=0x8038620c51269881e10140728d59371989f3c944b
abbrev ja:=0x447e234a1d065c4d63c944b08081e38620c698512
abbrev jb:=64440483840
abbrev jc:=47256354816
abbrev jd:=26850100800
abbrev je:=24696156183
abbrev jf:=15036112910
abbrev jg:=0x820820820820820820820820820
abbrev jh:=7633633728
abbrev ji:=0x7ffffffc001c00700070070003c00e001c000e003c00e0007001c0003c3e1021008010440011020
abbrev jj:=0x7fffffe0000000000000000000000000000000000000000000000003fffc0000000000000000000
abbrev jk:=0x7fffffe00000000000000000000000000000000000000000000000003c3c0000000000000000000
abbrev jl:=0x7ffca12102410502090450244bfff049409020a080a1048105040907c0004208200380102084082
abbrev jm:=0x7ffc0000000000000000000003fff000000000000000000000000003fc000000000fe0000000000
abbrev jn:=0x7ffc0000000000000000000003fff000000000000000000000000003c0000000000380000000000
abbrev jo:=0x49024812200a4048802904880124051012220fffd24891107ffea241010108104042040070001c0
abbrev jp:=0x49024812200a4048802904880124051012220000124891100000a24101010810404204078001e00
abbrev jq:=0x49024812200a4048802904880124051012220000124891100000a24101010810404204000000000
abbrev jr:=0x20a9064814842a24527ffa409090a282890145050906480a2828502880808400782102204108104
abbrev js:=0x20a9064814842a24520002409090a282890145050906480a2828502880808401872102204108104
abbrev jt:=0x20a9064814842a24520002409090a282890145050906480a2828502880808400002102204108104
abbrev ju:=0x1247ffe04820908120828811040910242044904a7fff02240250049003c021020810810001c2041
abbrev jv:=0x124400004820908120828811040910242044904a4000022402500490003c2102081081000e22041
abbrev jw:=0x124400004820908120828811040910242044904a400002240250049000002102081081000002041
abbrev jx:=0xe007003c003807ffffff80f0007001c003c0038007001e001c00380101000a1870408010400410
abbrev jy:=0xe007003c00380000000000f0007001c003c0038007001e001c003801010009e780408010400410
abbrev jz:=0xe007003c00380000000000f0007001c003c0038007001e001c0038010100080000408010400410
abbrev kc:=0x4101084811fff900410210220424fffe4080210041020409083fffc40400f04100007081040007
abbrev kd:=0x4101084810000100410210220424000040802100410204090820000404010c4100018881040038
abbrev ke:=0x410108481000010041021022042400004080210041020409082000040400004100000081040000
abbrev kf:=0x1c00c0038007000e00187ffffffffffe0038006000c001c0030007000080000048c78808200200
abbrev kg:=0x1c00c0038007000e00180000000000000038006000c001c0030007000080000047387008200200
abbrev kh:=0x1c00c0038007000e00180000000000000038006000c001c0030007000080000040000008200200
abbrev kk:=408944664
abbrev kl:=385971671
abbrev km:=0x30038007000c001c006000e000c0031fffffffffff0003800e000c08000040020040c78e20008
abbrev kn:=0x30038007000c001c006000e000c0030000000000000003800e000c08000040020040b871c0008
abbrev ko:=0x30038007000c001c006000e000c0030000000000000003800e000c08000040020040800000008
abbrev kp:=0xc006000e00380038018001c003000e0007001c003fffffffffffc04040000010020000031e38
abbrev kq:=0xc006000e00380038018001c003000e0007001c0030000000000000404000001002000002e1c7
abbrev kr:=0xc006000e00380038018001c003000e0007001c00300000000000004040000010020000020000
abbrev ks:=0x3ffe0000000000000000000000000000000003fff00000000000003fc0000000000000fe0000
abbrev kt:=0x3ffe0000000000000000000000000000000003fff00000000000003c000000000000001c0000
abbrev ku:=0xfffff
abbrev kv:=0xa121024105020904502448000049409020a080a10481050409043c004208200c60102084082
abbrev kx:=0xa121024105020904502448000049409020a080a104810504090400004208200000102084082
abbrev ky:=0x1ffff0007fffc007fffe0008001ffff8002000ffffc00100020201e01e00700038000e000
abbrev kz:=0x1fffe0007fff8007fffc0000001ffff0000000ffff800000000003e03e00f00078001e000
abbrev la:=0x1fffe0007fff8007fffc0000001ffff0000000ffff800000000001e01e00700038000e000
abbrev lc:=0x1c001c00700070070003c00e001c000e003c00e0007001c003c3c21021008010440011020
abbrev ld:=0x1c001c00700070070003c00e001c000e003c00e0007001c00000021021008010440011020
abbrev lf:=64440483900
abbrev lg:=55834787892
abbrev lh:=48330181440
abbrev li:=44034162729
abbrev lj:=39728601445
abbrev lk:=26850099225
abbrev ll:=11998593024
abbrev lm:=0xffffffff
abbrev ln:=0xffffffffffffff
abbrev lp:=0x1fff800000000000000fffe0000000000000000001fffc00001fc000001f80000003f
abbrev lq:=0x1fff800000000000000fffe0000000000000000001fffc00000f00000007000000007
abbrev lr:=0x100000004000000200080000000800200000004001000202020020008000400010000
abbrev lu:=0x100000004000000200080000000800200000004001000202000000000000000000000
abbrev lv:=213044
abbrev lw:=0x7ffffff800000000000000000000000000000000000000003fff0000000000000
abbrev lx:=0x7ffffff8000000000000000000000000000000000000000021870000000000000
abbrev ly:=6543114624
abbrev lz:=62769696781
abbrev ma:=57797726261
abbrev mb:=56922213749
abbrev md:=56908537152
abbrev me:=46182170667
abbrev mf:=44034330624
abbrev mg:=39738149184
abbrev mh:=33286125535
abbrev mi:=29127
abbrev mj:=22554084693
abbrev ml:=22548665685
abbrev mm:=19327427712
abbrev mo:=0x820820820820820820820
abbrev mq:=0x7c08068cc8528984c15075cd55359985f5022ce25429a54314f11b5847505c5
abbrev mr:=0x7ff8000000000000000000000000000000000000000001ff0000000000000
abbrev ms:=0x7ff8000000000000000000000000000000000000000000780000000000000
abbrev mt:=0xffffffffffff
abbrev mu:=0x84f85b2434d27cc35865e1c004664d7d989089c28480e81a2028d18dd2c5
abbrev mv:=0x4805415024c35845c52473cd6d985f
abbrev mw:=0x4805022475413cd85f6d90d35c5584
abbrev mx:=0x7ffffffffffe000000000000000000000000000000000ffff800000000
abbrev my:=0x7ffffffffffe0000000000000000000000000000000008c78800000000
abbrev mz:=0xa28a28a28a28a288a28e39659239659659659669a69a69a59659a39a5
abbrev nd:=7518056896
abbrev nf:=7518056455
abbrev ng:=7516221895
abbrev nh:=5949775922
abbrev ni:=5368734802
abbrev nj:=220533
abbrev nl:=0x41041041040040041041041040041041001000041041040041040040
abbrev nm:=0x41040040000001000001001001000040000041040000001000000001
abbrev nn:=0x40041041000040000000000041000000000041041041040040041040
abbrev np:=0x40001041000040000000000040000000000001041041040000041040
abbrev nq:=0x40001000041001001000040000000001001000000001000000000000
abbrev nr:=0x40000000041000000001000000000000040000040040000041000001
abbrev nt:=0x1041040001001000040000000000041000040000000001000000040
abbrev nv:=0x1040001041000040000001000001000040000000000040000000000
abbrev nx:=0x1040000000001000000041001040000000041001000001000000001
abbrev ny:=0x1000000000040000040040000040000000000000000000041001041
abbrev nz:=91542
abbrev oa:=56922427392
abbrev ob:=53687161221
abbrev oc:=53435433009
abbrev od:=40812150822
abbrev oe:=39728599077
abbrev og:=39728449893
abbrev oh:=37590282240
abbrev oi:=37590141155
abbrev oj:=31146233885
abbrev ol:=20719861779
abbrev oo:=18253680657
abbrev oq:=16110121935
abbrev os:=0x1041041041000000000040041041041001001041041001040000
abbrev ot:=6555225
abbrev ou:=2884299
abbrev ov:=587204800
abbrev ow:=443025024
abbrev ox:=443023386
abbrev oy:=369190272
abbrev oz:=335627520
abbrev pa:=0x1041041000000000000001000041000000000000000040000
abbrev pb:=7633661952
abbrev pc:=5368867954
abbrev pd:=11182080
abbrev pe:=0x1150940d601305215788f80e85078d7cc8d171b619289187
abbrev pf:=0x9801a05c11915d0db20c18e1d028d2d124f81e7e25124d6
abbrev pg:=0x1fffffffffff000000000000000000000000007fffe0000
abbrev ph:=0x1fffffffffff00000000000000000000000000478e20000
abbrev pk:=87381
abbrev pl:=6817434
abbrev pm:=63366475835
abbrev pn:=55848209664
abbrev po:=53687160961
abbrev pp:=52613553265
abbrev pt:=46903593664
abbrev pu:=40812306470
abbrev pv:=40802347430
abbrev pw:=38168168640
abbrev px:=36591112576
abbrev py:=36507226496
abbrev pG:=33294125023
abbrev pH:=31146116928
abbrev pI:=30072111132
abbrev pJ:=30072111104
abbrev pK:=28998108891
abbrev pL:=28392817536
abbrev pM:=23991509014
abbrev pN:=23622321536
abbrev pO:=22548578325
abbrev pP:=20719862995
abbrev pQ:=19679744005
abbrev pR:=19662963076
abbrev pS:=19327422853
abbrev pT:=15267266560
abbrev pU:=10739254157
abbrev pV:=0x8540d66d33d225778e01060d1910a269f2237012851dd
abbrev pW:=0x820820820820820
abbrev pX:=216320
abbrev pY:=0x27964968a29a68a299618e48e3924924965965964a69
abbrev pZ:=0x1040001041040040040001040001001040000041041
abbrev qa:=0x1001041040001041001000000000040001040001000
abbrev qb:=0x1000001001041001000000041000000000000000001
abbrev qc:=0x1000000041040040040001000001000000000001041
abbrev qd:=0x1000000001041000040000000000001000001000041
abbrev qe:=187433664
abbrev qf:=0xfffc00000007ffe00000000000000000007f001fc0
abbrev qg:=0xfffc00000007ffe0000000000000000000070001c0
abbrev qh:=0x3fffffffffffff
abbrev qi:=0x38422280a09069c5163411df3c32614452e330019e
abbrev qj:=0xe159240c71811e88028651338d69909f801207163
abbrev qk:=0xc041c45d3d831b39a3598968d78527958147d3246
abbrev ql:=0x40040041041001040000041000041041001000000
abbrev qm:=0x40001000000040000040000000000000040040000
abbrev qn:=7190235
abbrev qo:=5939292224
abbrev qp:=5402288146
abbrev qq:=5370806338
abbrev qr:=5368866880
abbrev qs:=5368729920
abbrev qt:=4330619904
abbrev qu:=4328547346
abbrev qv:=3994575
abbrev qw:=208000
abbrev qx:=1073884274
abbrev qy:=0x1040001041001000000001041040040000040041
abbrev qz:=0x1001040040041000041000040000041041000041
abbrev qA:=0x40001001001000000000041000000000040040
abbrev qB:=0x1040000041000041000040000041041000041
abbrev qC:=83906880
abbrev qD:=64356089915
abbrev qE:=62282109568
abbrev qF:=59993190400
abbrev qG:=58902183990
abbrev qH:=57797729653
abbrev qI:=57797726208
abbrev qJ:=55834791168
abbrev qK:=52613550129
abbrev qL:=51266908160
abbrev qM:=50344128
abbrev qN:=49404370944
abbrev qO:=42540628416
abbrev qP:=42540625920
abbrev qQ:=41886314496
abbrev qR:=40812306432
abbrev qS:=40812150784
abbrev qT:=29451091995
abbrev qU:=28998219456
abbrev qV:=25775309581
abbrev qW:=24696157632
abbrev qX:=23991420288
abbrev qY:=23991418880
abbrev qZ:=22900901205
abbrev ra:=22548665664
abbrev rb:=19679744389
abbrev rc:=16361779200
abbrev rd:=16110120975
abbrev re:=12516335
abbrev rf:=11983680
abbrev rg:=11714560
abbrev rh:=10740080640
abbrev ri:=0x820820820820
abbrev rj:=6922266
abbrev rk:=369188886
abbrev rl:=238551040
abbrev rm:=0xfffffffffffffffffffffffffffffffffff
abbrev rn:=0xfffffffffffc0000000000000000001ffff
abbrev ro:=0xfffffffffffc00000000000000000011e38
abbrev rp:=0xffffffffffffffffffffffffffffffffff
abbrev rq:=7516221440
abbrev rr:=6543138816
abbrev rt:=6442475526
abbrev ru:=5402289234
abbrev rv:=5370807376
abbrev rx:=3221225667
abbrev ry:=1084369984
abbrev rz:=79059
abbrev rA:=0x49384f80e89078d7cc8d1001619187
abbrev rB:=0x39119e2a22232e02611df51769d085
abbrev rC:=0x258e38e39659659649249239658a3
abbrev rD:=0x20820820820820820820820820820
abbrev rE:=988282938
abbrev rF:=443023360
abbrev rG:=436209280
abbrev rH:=369100160
abbrev rI:=238608384
abbrev rJ:=67662254079
abbrev rK:=65514491965
abbrev rL:=65514246013
abbrev rM:=65514245952
abbrev rN:=60133998601
abbrev rO:=59993190455
abbrev rP:=57982283136
abbrev rQ:=57797512565
abbrev rR:=55629840384
abbrev rS:=55616474304
abbrev rT:=53687157124
abbrev rU:=52626197617
abbrev rV:=51545182464
abbrev rW:=51539677445
abbrev rX:=50465868783
abbrev rY:=50163878784
abbrev rZ:=49085156160
abbrev sc:=48330362880
abbrev sd:=48318569325
abbrev se:=46170901227
abbrev sf:=45108166698
abbrev sg:=44034165312
abbrev sh:=41876093415
abbrev si:=40802191782
abbrev sj:=37590138915
abbrev sk:=36509061125
abbrev sl:=36509057413
abbrev sn:=33814343711
abbrev so:=33814343680
abbrev sp:=33814218688
abbrev sq:=32723560320
abbrev sr:=32723437470
abbrev ss:=32220241950
abbrev su:=31632774976
abbrev sv:=31146235712
abbrev sw:=29451093696
abbrev sx:=28991031003
abbrev sy:=24702186967
abbrev sA:=24696063447
abbrev sB:=22554170709
abbrev sC:=19679744384
abbrev sD:=19327352961
abbrev sE:=13962052429
abbrev sF:=12888048384
abbrev sG:=0x9658e39659659649249239658a2
abbrev sH:=0x8e38659669a68a38e3924921861
abbrev sI:=0x268659669a68a38a3924921861
abbrev sJ:=0x20820820820820820820820820
abbrev sK:=9177315
abbrev sL:=7454748
abbrev sM:=0x21863
abbrev sN:=7518056903
abbrev sO:=7518056448
abbrev sP:=74898
abbrev sQ:=5402289216
abbrev sR:=5377253410
abbrev sS:=5377248320
abbrev sT:=5377099874
abbrev sU:=5370806336
abbrev sV:=5368859760
abbrev sW:=5368733762
abbrev sX:=5368711266
abbrev sY:=4305600512
abbrev sZ:=4295126066
abbrev s2:=16244605
abbrev s4:=14646775
abbrev s5:=14377014
abbrev s6:=11010090
abbrev s7:=1084227632
abbrev s8:=1073742930
abbrev s9:=10385895
abbrev ta:=0x8e39659659649249239658a3
abbrev tb:=0x8a3965965964924923965863
abbrev tc:=0x8659669a68a38e3924921861
abbrev td:=0x7ffffffffffffffffffffff
abbrev te:=0x219229659659659258e28a2
abbrev tf:=0x218649249249249258a18a4
abbrev tg:=0x218618649a69a68e38e5961
abbrev th:=922975735
abbrev ti:=906194358
abbrev tj:=872628276
abbrev tk:=855641331
abbrev tm:=838864000
abbrev tn:=801045440
abbrev tp:=528222175
abbrev tq:=460064475
abbrev tr:=352391557
abbrev ts:=306709632
abbrev tu:=255591360
abbrev tv:=170394240
abbrev tw:=117469632
abbrev tx:=0x8628a49269a69a69a18a4
abbrev ty:=0x8618e38e38e3861861861
abbrev tz:=0x7ffffff
abbrev tA:=9853248
abbrev tB:=786627
abbrev tC:=2928640
abbrev tD:=162279
abbrev tE:=112347
abbrev tF:=[(ei,10),(ee,10),(dx,11),(ej,7),(fk,7),(nz,7),(nj,8),(fq,8),(je,8),(en,9),(pX,5),(lv,5),(gu,5),(fd,6),(mi,6),(fh,10)]
abbrev tG:=[(dx,11),(ia,6),(ej,6),(ie,8),(fc,8),(ml,8),(mm,5),(qM,5),(qC,5),(oz,5),(oy,7),(kl,10),(ew,10),(gg,10),(ip,10)]
abbrev tH:=[(gu,5),(gy,7),(fk,7),(gr,8)]
abbrev tI:=B 4094
abbrev tJ:=B 4091
abbrev tK:=B 2047
abbrev tL:=B 4087
abbrev tM:=B 4031
abbrev tN:=B 4079
abbrev tO:=B 3071
abbrev tP:=B 4093
abbrev tQ:=B 3967
abbrev tR:=B 4063
abbrev tS:=B 3583
abbrev tT:=B 3055
abbrev tU:=B 4015
abbrev tV:=B 3951
abbrev tW:=B 3067
abbrev tX:=B 2039
abbrev tY:=B 3839
abbrev tZ:=B 2045
abbrev ua:=B 3835
abbrev ub:=B 3831
abbrev uc:=B 3582
abbrev ud:=B 2031
abbrev ue:=B 2043
abbrev uf:=B 3963
abbrev ug:=B 3965
abbrev uh:=B 3838
abbrev ui:=B 3966
abbrev uj:=B 3823
abbrev uk:=B 4029
abbrev ul:=B 3070
abbrev um:=B 2046
abbrev uo:=B 2015
abbrev uq:=B 4030
abbrev ur:=B 3837
abbrev ut:=B 4027
abbrev uu:=B 3567
abbrev uv:=B 3069
abbrev uw:=B 3575
abbrev ux:=B 3063
abbrev uy:=B 3959
abbrev uz:=B 3935
abbrev uA:=B 3581
abbrev uB:=B 3551
abbrev uC:=B 3039
abbrev uD:=B 4023
abbrev uE:=B 3579
abbrev uF:=[dn,bL,aN]
abbrev uG:=[63,4032,ec,dr,dn,bL,bR,aN]
abbrev uH:=[63,4032,dr,dm,dn,dq,bL,dp]
abbrev uI:=[63,4032,dr,dm]
abbrev uJ:=[4032,dr,dm]
abbrev uK:=[63,4032,dr,dm,dq,bL,dp]
abbrev uL:=[4032,ec,dr,dn,bL,bR,aN]
abbrev uM:=[63,ec,dr,dm,dn,dp,aN]
abbrev uN:=[dn,dq,bR,aN]
abbrev uO:=[63,4032,dr,dm,bL,dp]
abbrev uQ:=[4032,dr,dn,bL,bR,aN]
abbrev uR:=[bL,aN]
abbrev uS:=[dq,bR]
abbrev uT:=[63,ec,dr,dm,dn,aN]
abbrev uU:=[63,4032,dr,dm,dp]
abbrev uV:=[dr,dn,bL,bR,aN]
abbrev uW:=[dq,bL,dp,bR,aN]
abbrev uX:=[dm,dq,bL,dp,aN]
abbrev uY:=[63,ec,dr,dm,aN]
abbrev uZ:=[4032,dr,dm,aN]
abbrev va:=[ec,dr]
abbrev vb:=[dr,dn,bL,aN]
abbrev vc:=[dq,bL,dp,aN]
abbrev vd:=[dn,bL,bR,aN]
abbrev ve:=[dm,bL,dp,aN]
abbrev vf:=[63,ec,dr,dm]
abbrev vg:=[dq,bL,bR]
abbrev vh:=[63,4032,dr]
abbrev vi:=[ec,dr,bR]
abbrev vj:=[dr,fz,dm]
abbrev vk:=[dq,bR,aN]
abbrev vl:=[dq,bL,dp]
abbrev vm:=[dn,dq,bR]
abbrev vn:=[dn,dp,aN]
abbrev vo:=[dn,bR,aN]
abbrev vp:=[dn,bL,dp]
abbrev vq:=[dm,dp,aN]
abbrev vr:=[63,ec,dr]
abbrev vs:=[dp,bR]
abbrev vt:=[4032,dr]
abbrev vu:=[4032,dm]
abbrev xw:=(fd,6)
abbrev xx:=(ej,6)
abbrev xy:=(ee,10)
abbrev xz:=(dt,10)
abbrev xA:=(im,9)
abbrev xB:=(fc,8)
abbrev xC:=(pk,6)
abbrev xD:=(jd,6)
abbrev xE:=(gi,5)
abbrev xF:=(91520,5)
abbrev xG:=(ei,10)
abbrev xH:=(pX,5)
abbrev xI:=(nz,7)
abbrev xJ:=(lv,5)
abbrev xK:=(it,7)
abbrev xL:=(io,6)
abbrev xM:=(ej,7)
abbrev xN:=(86037,5)
abbrev xO:=(mi,6)
abbrev xP:=(ig,6)
abbrev xQ:=(ib,5)
abbrev xR:=(gu,5)
abbrev xS:=(fq,8)
abbrev xT:=(dx,10)
lemma g2:a3.all (fun x=>(Nat.land x b8==x)&&(x != 0)&&(x != b8))=true:=by decide +kernel
lemma g6:a3.Nodup:=by decide +kernel
abbrev Py:List (ℕ×ℕ):=[]
abbrev Pz:List (ℕ×ℕ):=[]
abbrev Pe:List (ℕ×ℕ):=[]
abbrev Pf:List (ℕ×ℕ):=[]
abbrev Pg:=[(qw,5),xH,xF,xK]
abbrev Ph:=[(rg,5)]
abbrev Pj:List (ℕ×ℕ):=[]
abbrev Pi:=[(oi,9),(qS,5),(og,8),(mg,8),(od,6)]
abbrev Pk:List (ℕ×ℕ):=[]
abbrev Pl:=[xP,xO,(fk,6),(gw,6)]
abbrev Pm:List (ℕ×ℕ):=[]
abbrev Pn:=[xQ]
abbrev Po:List (ℕ×ℕ):=[]
abbrev Pp:=[(rr,5),(jh,7),(ly,5)]
abbrev Pq:=[(ez,7),(fc,9),xE,(pN,5),(gh,7),xC,xx,(gz,6),xw,xF,(sP,5),(pO,5),xN,xQ,xK,(nz,8)]
abbrev Dy:=[(sF,5)]
abbrev Kd:=[(ez,8),xB,xE,(pN,5),(gh,7),xC,xx,(gz,6),xw,xF,(sP,5),(pO,5),xN,xQ,xK,xI,(1235,5),(oo,5)]
abbrev Kq:=[(ez,7),xB,xE,(pN,5),(gh,7),xC,xx,(gz,6),xw,xF,(sP,5),(pO,5),xN,xQ,xK,xI,(ra,7),(rz,7),(mm,5)]
abbrev Kr:=[(ez,7),xB,xE,(pN,5),(gh,7),xC,xx,(gz,6),xw,xF,(sP,5),(pO,5),xN,xQ,xK,xI]
abbrev Ds:=[(rz,6)]
abbrev Dt:=[(oy,7),(oz,5),(mm,5),xK]
abbrev Du:List (ℕ×ℕ):=[]
abbrev Dv:=[(15036055566,8)]
abbrev Dw:=[(ou,8)]
abbrev Dx:=[(ou,8)]
abbrev Dz:=[(ic,8)]
abbrev Ea:=[(7518028231,9)]
abbrev Eb:=[(rx,5),(tB,5),(gw,7),(6444023814,5)]
abbrev Ec:=[(lk,8)]
abbrev Ed:=[(lk,8)]
abbrev Ee:=[(18258067473,5),(li,7),(ik,7)]
abbrev Ef:=[(nf,7),(jf,9),(qv,10),(sF,5),(2396736,5),(3194892,5),(rh,5),(10740039690,5),(9666072576,5),(13962104832,7),(iu,7),(13962105664,9),(16110120960,9),(eg,10)]
abbrev Eg:=[(dx,11)]
abbrev Eh:=[(qS,5),xL]
abbrev Ei:List (ℕ×ℕ):=[]
abbrev Ej:=[(sK,6)]
abbrev Ek:=[(qR,6)]
abbrev El:=[(sK,6),(tD,8),(tA,6)]
abbrev Em:=[(15974460,8),(nj,8),(14945913,8),(rf,8)]
abbrev En:=[(ot,7),(ic,6)]
abbrev Eo:=[(jc,7)]
abbrev Ep:=[(mj,8)]
abbrev Eq:List (ℕ×ℕ):=[]
abbrev Er:=[(ot,6),(gh,6),xD,(ic,6),(mj,7),xQ,(pH,8)]
abbrev Es:=[(ot,6),(gh,6),xD,(ic,6),(mj,7)]
abbrev Et:=[(oc,6),(gf,6),(qI,7),xS]
abbrev Eu:=[(rF,5)]
abbrev Ev:=[(rc,9),(ep,9),(pT,5),(rl,5),(rk,6),(32723435550,9),(qT,9),(pb,6)]
abbrev Ew:=[(sn,12)]
abbrev Ex:=[(ff,8)]
abbrev Ey:=[(ff,8)]
abbrev Ez:=[(jc,7),(rg,5),(qS,5),(pd,5)]
abbrev Fa:=[(pM,9)]
abbrev Fb:=[(nz,8)]
abbrev Fc:=[xR,xL]
abbrev Fd:=[(ir,9)]
abbrev Fe:=[xI,(iq,8)]
abbrev Ff:=[(og,7),(14945913,8),(64440238140,8),(rM,10)]
abbrev Fg:=[(qL,11)]
abbrev Fh:=[(ly,5)]
abbrev Fi:=[(gf,6)]
abbrev Fj:=[(ox,6)]
abbrev Fk:=[(oe,6),(od,6),(oh,6),xL,xP,(nf,7),(pu,8)]
abbrev Kj:=[(oe,6),(od,6),(oh,6),xL,(ig,7),(nf,7)]
abbrev Kk:=[(oe,6),(od,6),(oh,6),xL,xP,(nf,7)]
abbrev Fl:=[(qP,9),(rR,7),(qI,7)]
abbrev Fm:=[(qI,7),(ma,9),(gf,6),(oc,6),(ep,9),(55629840435,9),(qG,9),(qF,10)]
abbrev Fn:=[(rO,12)]
abbrev Fo:=[(ll,8)]
abbrev Fp:=[(pd,5),(qK,6),(mf,6),(rj,6),xw]
abbrev Fq:List (ℕ×ℕ):=[]
abbrev Fr:=[(30541874944,7),(22900987200,7),(sv,9)]
abbrev Fs:=[(qD,10),(so,10),(oc,6),(qP,9),(rR,7),(ma,9),(ep,9),(rI,6),(67628433470,10)]
abbrev Ft:=[(s6,5)]
abbrev Fu:=[(tm,5),(ov,5)]
abbrev Fv:=[(906194304,8)]
abbrev Fw:=[(tj,6),(tk,8),(ti,9),(654473664,8)]
abbrev Fx:=[(57797512512,9),(tn,11),(el,13),(988286592,9),(th,11)]
abbrev Fy:=[(qX,8),(pP,9),(qZ,8),(ol,6)]
abbrev Fz:=[(ez,7),(pI,8),(lk,8),(sL,8)]
abbrev Ga:=[(ff,8)]
abbrev Gb:=[(rF,5),(rG,5),(rH,5),(pT,5),(tv,5),(rl,5),(ly,5),(ts,5),(qY,5)]
abbrev Gc:=[(ff,8)]
abbrev Gd:=[(ow,8)]
abbrev Ge:=[(rF,5),(rG,5),(rH,5),(pT,5),(rl,5),(qY,5)]
abbrev Gf:=[(eo,10),(qY,5),(pT,5),(rl,5),(jh,8),(rG,5),(rH,5),(ia,8),(187432960,5)]
abbrev Gg:=[(jc,8),(pI,8),(sL,8)]
abbrev Gh:=[(gl,9)]
abbrev Gi:=[(ou,8)]
abbrev Gj:=[(ou,8)]
abbrev Gk:=[(oi,9)]
abbrev Gl:=[(rx,5),(li,6),(s6,5),(fu,7)]
abbrev Gm:=[(ie,9)]
abbrev Gn:=[xR]
abbrev Go:=tH
abbrev Kl:=tH
abbrev Km:=[xR,(gy,7),(fk,7)]
abbrev Gp:=[(40349358400,9)]
abbrev Gq:=[(pw,8)]
abbrev Gr:=[(jh,8)]
abbrev Gs:=[(fk,6)]
abbrev Gt:=[(ov,5),(pb,6),(rr,5),(jh,7)]
abbrev Gu:=[(eo,10)]
abbrev Gv:=[(eo,10)]
abbrev Gw:=[(54761045184,9)]
abbrev Gx:=[(fc,9)]
abbrev Gy:=[(pk,7),xJ]
abbrev Gz:=[xB,(fu,7),(fd,7),(gy,7),(pp,8)]
abbrev Ha:=[(ej,8)]
abbrev Hb:=[xw,(gy,7),xM]
abbrev Hc:=[(lj,9),(gq,9)]
abbrev Hd:=[(fk,7),(qs,5),(rq,5),(gy,7)]
abbrev He:=[(mi,7),xP,(fu,7),(oe,6),(en,9)]
abbrev Hf:=[xE,(qJ,6),(gq,9),(oa,8),(pn,6)]
abbrev Hg:=[xy,(ij,10)]
abbrev Hh:=[(nd,7),(ng,8),(nf,7)]
abbrev Hi:=[(lj,9)]
abbrev Hj:=[(fq,9)]
abbrev Hk:=[(qJ,6),(ez,6),(pk,7),xS]
abbrev Hl:=[xL,(ik,7),(sB,9),xy,(gq,8)]
abbrev Hm:=[xL,(ik,7),(sB,9),xy]
abbrev Hn:=[(oc,6),(gf,6),(qZ,8)]
abbrev Ho:=[(mb,10)]
abbrev Hp:=[(oa,7),(gq,8),(pn,6)]
abbrev Hq:=[(56922427445,9),(ik,6),(mj,7),xC,(gq,8),(ij,9),(mb,9),(mg,6),(pn,6)]
abbrev Hr:=[xy]
abbrev Hs:=[(md,9)]
abbrev Ht:=[xy]
abbrev Hu:=[xy]
abbrev Hv:=[(gq,9)]
abbrev Hw:=[(oe,6),xS,(qJ,6),(qK,6),xC,(mb,9),(pn,6),(mg,6),(ml,8)]
abbrev Hx:=[(tm,5),(ov,5),(qD,10),(rZ,9),(kl,9),(ma,9),(ep,9),(25081939392,9),(tp,10),(so,10),(pt,10),(ey,10),(sq,11),(sr,11),(55616474355,10),(qH,11),(el,13),(tq,9),(rr,5),(oc,6),(rI,6),(ts,5),(tv,5),(ol,6),(gf,6),(rc,9),(qF,10),(fb,9),(rE,7)]
abbrev Hy:=[(rg,5),(pd,5)]
abbrev Hz:=[(s9,9),(sK,6),(tA,6),(gl,9),(rf,9),(12247086,9)]
abbrev Ia:=[(qC,5),(oz,5),(oy,7),(tw,7),(rz,7),(385877463,8),xO]
abbrev Ib:=[(fj,10),(il,10)]
abbrev Ic:=[(og,7),(2275,5),(fu,6)]
abbrev Id:=[(gp,9)]
abbrev Ie:=[(rX,10)]
abbrev If:=[(qe,8)]
abbrev Ig:=[(3933135,9)]
abbrev Ih:=[(gp,9)]
abbrev Ii:=[(fj,10)]
abbrev Ij:=[(ou,8)]
abbrev Ik:=[(lh,9)]
abbrev Il:=[(46182173376,8)]
abbrev Im:=[(li,7),(sj,7)]
abbrev In:=[(2275,5)]
abbrev Io:=[(me,8)]
abbrev Ip:=[(se,8)]
abbrev Iq:List (ℕ×ℕ):=[]
abbrev Ir:=[(sg,6),(fu,6),(li,6),(sf,5)]
abbrev Is:=[(gp,8),(lh,8),(dt,9),(gw,6),(2275,5),(ic,6)]
abbrev It:=[(ez,8)]
abbrev Iu:=[xw,(ig,7),(gz,7),(ol,6)]
abbrev Iv:=[(mi,7)]
abbrev Iw:=[xP,(22900985877,8),(fd,7),(ol,6)]
abbrev Ix:=[(pw,8)]
abbrev Iy:=[(pM,9)]
abbrev Iz:=[(rt,5),(gz,7),(ol,6),xw,(ez,7)]
abbrev Ja:=[xz,(il,10)]
abbrev Jb:=[xz,(fj,10)]
abbrev Jc:=[(eg,10)]
abbrev Jd:=[(49404182574,9)]
abbrev Je:=[(eg,10)]
abbrev Jf:=[(me,9)]
abbrev Jg:=[(gl,9)]
abbrev Jh:=[(oi,9)]
abbrev Ji:=[(sK,6),(me,8),(gl,8)]
abbrev Jj:=[xz]
abbrev Jk:=[(fu,6),(gp,8),(dt,9),(lh,8),(sf,5),(li,6),(od,6),(gw,6),(sg,6),(ic,6),(si,6),(mg,6),(47256177408,6),(fj,9),(il,9)]
abbrev Jl:=[(rK,11),(il,10),(qO,11),(15270993920,9),(jf,9),(443025050,9),(7722845,10),(28998217755,10),(qv,10),(qU,10)]
abbrev Jm:=[(ml,8),xB,(sA,8),(95703,8),(ng,8),(ir,8),xO,(gw,6),xx,(ez,6),xw,xC,(je,8),(qW,8)]
abbrev Jn:=[(ir,8),(qw,5),xH,xJ,(pv,8),(nz,8),xK]
abbrev Kh:=[(ir,9),(qw,5),xH,xJ,(pv,8)]
abbrev Ki:=[(ir,8),(qw,5),xH,xJ,(pv,8)]
abbrev Jo:=tF
abbrev Kf:=tF
abbrev Ks:=[xG,xy,xT,xM,(fk,7),xI,(nj,8),xS,(je,8),(en,9),xH,xJ,xR,xw,xO,(fh,10),(tD,8),(gr,8)]
abbrev Ky:=[xG,xy,xT,xM,(fk,7),xI,(nj,8),(fq,9),(je,8),(en,9),xH,xJ,xR,xw,xO,(fh,10),(rq,5)]
abbrev Lc:=tF
abbrev Ld:=[xG,xy,xT,xM,(fk,7),xI,(nj,8),xS,(je,8),(en,9),xH,xJ,xR,xw,xO,(fh,10)]
abbrev Jp:=[(gr,8),(qs,5),xE,(ra,7)]
abbrev Jq:=[(lj,10)]
abbrev Jr:=[(iq,9)]
abbrev Js:=[(iq,9),(tw,7),(qM,5),xx,xE,(ra,7),(ia,6)]
abbrev Jt:=[(qW,8),(ie,8),xE,(21810382080,5),(25082032128,8),(ia,6)]
abbrev Ju:=tG
abbrev Kg:=tG
abbrev Kt:=tG
abbrev Ku:=[xT,(ia,6),xx,(ie,8),xB,(ml,8),(mm,5),(qM,5),(qC,5),(oz,5),(oy,7),(kl,10),(ew,10),(gg,10),(ip,10)]
abbrev Jv:=[(13844532,6)]
abbrev Jw:=[(rz,6)]
abbrev Jx:=[(s5,8),(tA,6),(13372659,8),(nj,8),(s9,9)]
abbrev Jy:=[(lj,9),(lf,10),(s4,11),(gl,9),(50478379055,11)]
abbrev Jz:=[xz,(qO,11),(qH,11),(lf,10),(re,11),(s2,11),(rM,10),(s4,11),(qL,11)]
abbrev Ka:=[(pG,12)]
abbrev Ko:=[xA,(qn,9),(mf,6),xM,(pd,5),(pm,10),xG,(ot,7),(tC,5)]
abbrev Kp:=[xA,(qn,9),(mf,6),xM,(pd,5),(pm,10),xG]
abbrev Kb:=[xD,xM,xA]
abbrev Kn:=[xD,xx,xA,(qU,10)]
abbrev Kv:=[xD,xx,xA,(qw,5)]
abbrev Kw:=[xD,xx,xA]
abbrev Ke:=[xz,(qU,10)]
abbrev Kz:=[(qn,9),xB,(ik,6),(rj,6),(pl,6),(1235,5),(oo,5),xz,(sP,5)]
abbrev La:=[xz]
abbrev Kx:=[(fu,6),(pK,9),(fa,10),(fp,9),(sj,7)]
abbrev Lb:=[xz]
abbrev Le:=[xG]
abbrev Lf:=[(dt,9),(pl,6),(sx,7),(fa,10),(ot,7)]
abbrev Lg:=[xA,(fu,6),(rU,7),xx,xD,(ot,6),(pl,6),(pK,9),(fa,10),(rz,7)]
abbrev Lh:=[xA,(dt,9),(qn,9),xB,(oh,6),(rU,7),xx,(rj,6),xD,(qK,6),(ot,6),(pl,6),(pK,9),(212211,7),(fa,10)]
abbrev Kc:=[(rZ,9),xS,(qH,11),(95703,8),(fb,9),(mb,9),(rc,9),xB,(ir,8),(sA,8),(qW,8),(gp,8),(ie,8),(qP,9),(7989150,9),(tq,9),(ss,9),(rd,9),(qn,9),(sv,9),(qO,11),xT,xA,(64440487680,9),(dv,11),(rK,11),(66588503998,12),(ea,12),(rI,6),xC,(ox,6),(pl,6),(rz,6),xP,(gz,6),(oh,6),(mf,6),(si,6)]
lemma a7:(((((((((((aF 0xc426254a8503dc6d608121f50780d3996935616c96cf55b08552368b21181d39708069e38650c2188123a038868e51a pJ 108160 tS tO)&&(aF 0x6a16556c370f75b6097d468288e8da7887a21d66042902dc18a6411cd5d948774561100b18c ly pJ tN tS))&&((aF 0x4002815827038853464c86497cb48e60f79169581785d sP 1235 tO tI)&&(aF 0x78402218a31061c49680109f20738d6995130037a118930f61b49508582320b39169d517780802 qs sP tM tO)))&&((aF 0x460cc09211815e24d2132992df54e59a5e041b461762 s6 qs tI tM)&&(aF 0x6036416c27456847001951d32542d721629271b61a2891887a17a07a230f30e310 ov s6 tN tI)))&&((aF 0x41831a39c35945d3db38c40e10010289e8a0286288592594 qw ov tJ tN)&&(aF gb ib qs tM tM)))&&(((((aF 0xe159240c71811e88028605f0a0163 ib ib tO tM)&&(aF 0x1005c0a20d614a61104565d6a36d764b78e7da8547c83583d23463cd0c14d985f5536c7255 lv ib tI tO))&&((aF 0x3003843c340244534131e4223e13a046335f18c21024f28e2d11cd51669c pX lv tJ tI)&&(aF 0x10028640c59271889e10328940f59571b8a1 91520 29120 tO tM)))&&((aF 0x4608008c0de1581121c81c204e2602da2947c72410cd85f8d98930c984f45b4158cb8c58d171788a884890 gw mi tI tM)&&(aF 0x5005414c24835845c58068477c878988a8cb4cc48d54e50f5905d17d27938548158968d76986d96da81e85f860 iu gw tL tI)))&&((aF pe ez iu tI tL)&&(aF ix pk ez tJ tI))))&&(((((aF 0x88c59128e70f10d4a31a062101f2d475515325a0d91c2 it pk tO tJ)&&(tW.all (fun a=>tJ.contains a)))&&((tW.all (fun a=>tO.contains a))&&(aF 0x30638044c35e3d841238814e0600da1144071015cd4df5595933c974f56171544b4232975a2 oi rP uo tW)))&&((aF 0x8e15d514344f75b2c97e24d604435065c1ca8df5d314144d7592c7 qS pJ tK tS)&&(aF 0x4805445835025c54c149e5a25615205e34df3d048654a5895085cb4c76dc rg lv tL tI)))&&((aF 0x2405460cc3d26d885e1c14c74cd28258810e41471a8a05433c958440a2c55cb5d1 6815770 29120 tS tM)&&(ub.all (fun a=>tL.contains a)))))&&(((((aF 0x11540f59b8a170328971240c11889e58028659340d71989f10128711611c09409a15715d lg jc uh ub)&&(aF 0x28c1d02d118e20f24d89e7e27e07e11d22562d729419521325821c2dd1da29b1992001842c52421c3281 pw lg tU uh))&&((aF 0x5944d65d240e35044c0e112006209f15e0236c37026446817406057582881ca2c6 og pw uo tU)&&(aF 0x1402c644c7528d85de08120738d69381951f81481a6d585b71689c8d78dd mg pw uo tU)))&&((aF 0x5940cf10e09004d00c1512612a02221df19e2e325b21a29c1d91982dd288 pl iu a3 a3)&&(aF 0x447e234a1d065c4d63c944b306388 rj pl a3 a3)))&&((aF 0x6cf60c64d71068e751 ox rj a3 a3)&&(aF 0x831418158d38547d789679269b7598497c78088cb88a7868218df38f44d gf ox a3 a3))))&&((((((((aF 0x3500444dc7e26561ca5dd51a34c0406587de4d21c64d955b od gf a3 a3)&&(uo.all (fun a=>tK.contains a)))&&((g0 fj 10 14 uo)&&(aF pe ez iu a3 a3)))&&((aF 0x40028388258570139e22152369f18f49160d54b6c7753 ez ez tO tI)&&(aF iy rz gv a3 a3)))&&((aF 0x7c07818428838048c53463073c840938a44b40e40f7927d38948158568d77d879981a85b89c8dd8608a1 fk rz a3 a3)&&(aF fw ig fk a3 a3)))&&(((((aF 0x19500f49b6213037897921981d304d1d91df21609051c6a238480a81421a2d71512dd2e3 mi rj a3 a3)&&(aF fw gw mi a3 a3))&&((aF gb fc ng a3 a3)&&(aF 0x41a278a31061c4961df0037a118930f61b49508522380b39169d51719e rq qw tM tO)))&&((aF 0xc608c11215805e84780d8938d93c841445a2952db5dc rt rq tI tM)&&(aF 0x1002818824035847052867c83494ca64b58c4cd78e58f4906118545956d77188da71b89e8a1 gi rt tO tI)))&&((aF 0x71889a41c29911d59b40c78e18d01148f1008c22c15c389e21f5212864c9592 pN ly tO tN)&&(aF qj gh gv tO tM))))&&(((((aF ix pk ez a3 a3)&&(aF 0x3467c01cc05e6584d240888228e12071a59428910340f8a171b59540b88529112371d597 ej mi a3 a3))&&((aF 0x4804865c114744d2d37598df5025082c35c944f15575b8e11442ca4505d675c8e25c55cb io ig a3 a3)&&(aF 0x35134f7e37e16127166576947556d36dd65b0450431cb1c9 pb io a3 a3)))&&((aF 0x8987da79c8198dd85b40c34e7808028847c18c584389e7e02861c85924d4 gz pb a3 a3)&&(aF qk fd ox a3 a3)))&&((aF 0x5a111588340f71b28912089458240e71a28849f01378130d61918702379748531161d18b pO 6815770 tO tS)&&(aF qk oo kk tI tI))))&&(((((aF 0x40088328258570139e2a282122052369f38f18e49160d20954b6c751575369b 86037 oo tO tI)&&(aF 0x71028489c7512c58dd68e20281a64c1c07d835e4d20467cd7d96cf24385b nz gh tO tO))&&((aF 0x6006416826c37047456066476886c970a74b6126536946d5716757 rr rt tN tI)&&(aF 0x6c36416827457046006d5653694757716612 jh gw tN tI)))&&((uj.all (fun a=>tN.contains a))&&(aF gb pP ie tT uj)))&&((aF 0x6cf60c64d71068e751 fc pP tW tT)&&(aF 0xc09005110e14f0cd19e2221e32a02e125f1922962572141d52d319821c2dd29a25b1d90c50431cb1c9 nz lg tW uh)))))&&((((((((aF 0x5005444835825c54c181e86282120c25018f28e2d11cd58648a5095485cb4c76986dc69b sF oo tL tI)&&(uw.all (fun a=>tL.contains a)))&&((aF 0x6120c12473cd6d355985f694716757 jh ic tV uw)&&(aF 0x6c324f7a049460218e01a3087e24d66441d005c34a7452d1 ez jh ul tV)))&&((ul.all (fun a=>tO.contains a))&&(ul.all (fun a=>tI.contains a))))&&((aF 0x28422218a1d025c2d618109f00718d0d91532436a160960f7552c552348b49120081e80608c6985122023a0 ra gh tP tO)&&(aF 0x4402214a0500dc09634131f4473d93933c36217496953854a35cb09169d51708019e50638c698212382520 fu gh tI tO)))&&(((((aF 0x2431812022852c41c049359761971d3e131f3a042346235e rz fu tP tI)&&(aF 0x2442e21d019c2163c145f3193938438e12c944f79b8158c501d097780692802 mm 108160 tP tO))&&((uv.all (fun a=>tO.contains a))&&(uv.all (fun a=>tP.contains a))))&&((tO.all (fun a=>a==4032||uv.contains a))&&([63,4032,ec].all (4032::[63,ec]).contains)))&&((tO.all (fun a=>a==63||ul.contains a))&&([63,ec].all (63::[ec]).contains))))&&(((((tO.all (fun a=>a==ec||tW.contains a))&&([ec].all (ec::[]).contains))&&((g0 dx 10 14 uC)&&(uC.all (fun a=>tO.contains a))))&&((aF 0x20038150380468530748978a60b4cf7d06518566d77987d981a85b89c89d8e2 nd tE a3 a3)&&(aF fw nf nd a3 a3)))&&((aF 0x2951d42562131922d740f34e7216606e269f61e7632432022841c11802c52891c8 oy iu tP tL)&&(aF 0x2032411c22c52841803953d335445741631269b6991c920736139f3e046342231e oz kk tP tI))))&&(((((aF 0x2002811c21832442c58068877c878984a8cb88c78d84e7cf8108d151259359459569871971a71b85e81f8608a1 it gw tP tI)&&(aF 0x1801c12022832442c54864c750858954a5cb40f6126536947156d67578a1 jf iq tL tP))&&((aF 0x65534f4db7e10431c971240c59889e10028669639051c82208420a694757 ll ff tU ub)&&(aF 0x19e2202a21df2e3261 qe ll tU tU)))&&((aF 0x2001c11822432842c58067c778884988a8cb38c5128187d979a85b89c8dd 15036055566 qe uh tU)&&(aF 0x3c03413823034044455464c750848958a5cb6cc64d68e60f7107516d885e ou qe uc tU)))&&((aF 0x3003413823c340444560c64d68e6cf710751 ou qe uq tU)&&(aF mv 7518028231 sE ui uw)))))&&((((((((aF 0x30010041952532142d71d629229b19921a2dd25c1d81c928718a7a179f7a230f30d310 tB kk tI tI)&&(aF 0x8004608c0d211815e20120d2532992df8022c814e85489a8e01432c98cf8d541b4614442ca1508d68dc5e25c58dd rx 29120 tI tM))&&((aF 0x808067c778884988a8cb78c7cd80e84f8908d15128187d979a85b89c8dd 6444023814 tB tI tI)&&(tI.all (fun a=>a==dq||ui.contains a))))&&(([dn,dq,bL,dp].all (dq::vp).contains)&&(tI.all (fun a=>a==dn||uq.contains a))))&&((vp.all (dn::[bL,dp]).contains)&&(tI.all (fun a=>a==dp||uc.contains a))))&&((((([bL,dp].all (dp::[bL]).contains)&&(tI.all (fun a=>a==bL||uh.contains a)))&&(([bL].all (bL::[]).contains)&&(aF 0x30018130248360478538620730850968a80b40c68d60e58f7108915925135946d685789881979a85b75c8dd8df8a0 qv eg tM tI)))&&((aF 0x5465004cc5de5980c804e16011a3c745f4192e129b89d qv qv tL tM)&&(aF 0x4805414c25035845c524724848c50d54e4cf5905d16d96da85f860 2396736 tB tL tI)))&&((aF 0x5005414824c35845c53863c730834940a44b6986d981e85f 3194892 tB tL tI)&&(aF 0x5445855c04c348250185c89d8d87db79a8193d64174523553143933903513cc7e28637de82124a24b2461c91c8 rh kk tL tI))))&&(((((aF 0xcf08e11004d00c151 10740039690 rh tL tL)&&(aF rA 9666072576 rh tL tL))&&((aF rA 13962104832 iu tL tL)&&(aF 0x401034c648750858954a5cb7cc78d80e88f8508d16526136947156d675765871b 13962105664 iq tL tP)))&&((aF 0x3c038440344234530155e5225a15e04e349f24c21028f2ce1d118d6c668a70974864b6077526166556d4717693 lk ll uB tU)&&(aF 0x4003843c344234530139e4623e136032341f28c21024f2ce1d118d70668a6c974864b6075925165d44d7 lk ll uC tU)))&&((aF 0x8807848438028c57c158c49054f50e5d14cd48658a5495085cb4c7592718 18258067473 oo tR tI)&&(aF 0x7868408cc81e7d88928480c214e0e005a1148875415cd11f4d95930c92cf89b2958cb8c55dd41710a88459c li mi tR tM))))&&(((((aF 0x8807848438c28057c158c49054f5ce5114cd48658a5495085cb4c75925d471875a ik ez tR tI)&&(tR.all (fun a=>a==bR||uC.contains a)))&&((vs.all (bR::[dp]).contains)&&(tR.all (fun a=>a==dp||uB.contains a))))&&(([dp].all (dp::[]).contains)&&(aF 0x2401841c32022852c155e4a24e15205a35df4cc5505cf50e49158d5c64ca58950854b4876d86dc65b65d 7079643 fp tL tR)))&&((aF 0x3003414023c33844457867c788884980a8cb5947987d981a85b89c8dd8a0 16110120960 7079643 tL tL)&&(aF mv eg eg tL tI)))))=true:=by decide +kernel
lemma a9:(((((((((((aF 0x808012025033846858067c77c84c934a64b7cc78d80e48f7d06115128538548566d76988d98da8dc81e89f pG oq tS tL)&&(g0 pG 11 14 uB))&&((uB.all (fun a=>tS.contains a))&&(aF 0xcf26100c19e04d1df51609069c22238480a1512e3 dx dx tY tO)))&&((g0 dx 10 14 (B 3807))&&((B 3807).all (fun a=>tY.contains a))))&&((aF ja dx dx tQ tO)&&(g0 dx 10 14 uz)))&&(((((uz.all (fun a=>tQ.contains a))&&(aF 0x3d42568530d26d721080d08c6911e205e6631846052dc sy mh tR tQ))&&((g0 sy 11 14 (B 3999))&&((B 3999).all (fun a=>tR.contains a))))&&((g0 sy 11 14 tR)&&(aF 0x61564f71b7216837494cc59859e5005c65937cd89971f8018c771038444a80e81a1488d18dd jc gv tL tM)))&&((aF 0x1150940d605301215740f8a171b289 lg jc tI tL)&&(aF 0x4003443c330244538189e7e27e028c1d024f18e2d120d20620a1c85924d64d471865c65a gy lg tJ tI))))&&(((((tX.all (fun a=>tK.contains a))&&(aF 0x801011033864073083493ca44b3cd40f6927136146556d67576d971b81e89f8a1 57797512512 qQ ud tX))&&((aF 0x5c48c02c344274149c8dd79819b31a7998922954148938908d17cc1cf34e78d81e2212061c8 rk qR tQ tJ)&&(aF 0x8038620c69251881e1414472cd7535d98df3c96d51442ca4505d675c8e244b757 sK rk tK tQ)))&&((aF iz 15974460 gl tK tK)&&(aF 0x2552142961d31922d725b21a29c1d91982dd pv pu tJ tJ)))&&((aF 0x88058470340228558181e5226a13a022341f20c5d074f44e2d128d2c648a6095076925566d575461771365b nj pv tK tJ)&&(aF 0x59059c5a25d15dd5e354e0c23da6e085424848c49849e84d0c15593df6d32476cf85b561 14945913 nj tK tK))))&&(((((aF 0x3003813423c340444520751369981f rf gl tK tK)&&(aF 0x8150966932123978cf15074d2cc0e26df25e6c36820446411c074565c2981ca 783998976 pu tK tJ))&&((aF 0x19530f01b4a160378979219e1d30591df29611c2a221409a2202d715d2e3 tD 783998976 tK tK)&&(aF 0x5d344d7598df1412c7 tj rk tK tQ)))&&((aF 0x31018449c02261678a2c55dd2e320251a22078019e1c14d91df24355b261 tA tj tK tK)&&(aF 0x20c1d02d118e24f28d81e7e25124d609805c15d01a0db119 tn s2 tK tK)))&&((aF 0x54426284a0d03dc6d64c11df4cd4d95c32e18c914f45b75550522380b09139d69748019e48c498 ot ez tS tO)&&(aF 0x5005445834825c54c181e86220c25028f18e2d11cd48658a5495085cb4c76986dc ic ez a3 a3))))&&((((((((aF 0x11589441371229700f78e71030d60c1910a179f69e2230016c02456191dd187 mj jb tO tL)&&(aF 0x28418179f00730d6194932430057a318b31161d497180202 ot pl a3 a3))&&((aF pf gh pb a3 a3)&&(aF mu jd rj a3 a3)))&&((aF 0x8038620c51269881e10140728d59371989f10328940f59571b8a140a44b mj nf a3 a3)&&(aF 0x3e13c33604d47c204e65a1c832249678401061c18a05f34102349730579161d18b tC pJ tS tS)))&&((a3.all (fun a=>a==dn||tM.contains a))&&([dn,dp,bR].all (dn::vs).contains)))&&(((((a3.all (fun a=>a==bR||tO.contains a))&&(a3.all (fun a=>a==dp||tS.contains a)))&&((aF 0x8004404581e7e27e320c1d024f18e2912cd2ca1cb5124d64d769865c65d rd fb a3 a3)&&(aF 0x6006066416476826886c36c970470a74574b rc rd a3 a3)))&&((aF 0x30e00261a7a0494188 oc gf a3 a3)&&(aF 0x71588f11b2a140358911228c41859e88070669380d09921f3815077568d015c2e24445ca8d474e2da1605c2448 jb tE a3 a3)))&&((aF 0x7958d48568937d281730f44e31030d0211600e211f05e0a310314204400161b75a61c6191892c818a187 48318566445 jb a3 a3)&&(aF 0x4805445835025c54c18623d048658a5495085cb4c75566dc oa 48318566445 a3 a3))))&&(((((aF 0x6127167576946d5653 qI oa a3 a3)&&(aF 0x44432238a35c3d614101f08744d1590d32c31a120938f09b21574562368b097600806812508 fq fc a3 a3))&&((aF 0x35104565d7e34d71cb ep ma a3 a3)&&(aF 0x7c34c21c564434081521769639285b7d981a25d85c3d88c98ca4468a141e40f pT kk tQ tI)))&&((aF 0x6554cf35b7e10431c969250c39881e08020635364d39669051c82208420a757751 rl tC tQ tS)&&(aF 0x4c31c27c56443402548576d63d229a89d41880b38645e rF kk tQ tI)))&&((tV.all (fun a=>tQ.contains a))&&(aF 0x8081e20638c698512 32723435550 qT tV tV))))&&(((((aF 0x6d86da3cc3ce0c00c255e4a05a24df5e3521246248512554 ff ll uu tU)&&(aF 0x69838c08081e206512 ff ll uj tU))&&((aF 0x45014475c8e25d62ca og gh tK tO)&&(aF 0x5c416244a2d075c8d65410df3c724d6d985348302130918f61b7958c55e3306502520388 mf pl a3 a3)))&&((aF 0x2c014644c8d27585de1412c744d5d37598df2420c83ce8546da5602848962c58d7 64440238140 pH tK tM)&&(aF 0x4d44d634e3507e07e204204465a65c1c81ca pd rg tL tL)))&&((tX.all (fun a=>tL.contains a))&&(aF 0x4cc1d035104e7cf64d59e2a21e31202a171f51221605709411569309819c69d01a21b0990402c40851c32c624a1c8 pM qN ua tX)))))&&((((((((aF 0x31841a35c45939d3db34e45010204414119e2a01e22df2232611c82ca5944d65d3 gu ov tJ tN)&&(ua.all (fun a=>tJ.contains a)))&&((aF 0x7cc4d005134e1cf64d81e5220a366022169f5121174d429571365801d19b0800422c32061c8 ir sc uf ua)&&(aF 0x3003843c340234544119e2222612a01e32df5164d769c65d nz lg tJ tI)))&&((aF 0x30038640c3d245835e38120728d2532d921f40240810e0d415a1203c33c958f5db5a12848908dc44544b8d1 jf pH tJ tM)&&(aF 0x2952142561d31922d740f8a17036826c464160074525b21a29c1d91982dd iq jf tJ tJ)))&&((tJ.all (fun a=>a==dq||uf.contains a))&&(vg.all (dq::[bL,bR]).contains)))&&(((((tJ.all (fun a=>a==bR||tW.contains a))&&([bL,bR].all (bR::[bL]).contains))&&((tJ.all (fun a=>a==bL||ua.contains a))&&(aF 0x44c8d07515ce14f2cd15e8626e35600e125f2d22566574d40551d36d80dc0dd25a11b2990c01442c218128624b1c8 rM ew tK tJ)))&&((aF 0x6806446c360274570181e7e260c7106cf68e75164d68664a6c960874b7075124d6 qL rL tK tK)&&(ud.all (fun a=>tK.contains a))))&&((aF 0x49430e7a000261a188 55629840435 qG tT tT)&&(aF 0x1809a11c15905d0db44d8df2c75d3 oe pb a3 a3))))&&(((((aF 0x48c5905d150e4cf54d7e165b0431c9 oh mf a3 a3)&&(aF 0x6cf0db26160c01819e64d0591df51669009c22238480a08e09a75115d2e3 fk gv tM tM))&&((aF 0x1c00467cc4d265835e20280e24384f2848902c58d1 ig fk tQ tM)&&(a3.all (fun a=>a==dq||tQ.contains a))))&&(([ec,dq].all (dq::[ec]).contains)&&(a3.all (fun a=>a==ec||tJ.contains a))))&&((aF 0x6c3682704641600745 qP ft a3 a3)&&(aF 0x6986dc38c3d00800c481e86250648854a4c75cb589 rR rY tN tN))))&&(((((tT.all (fun a=>tN.contains a))&&(aF 0x3553d439641331245740f34e7e17e07e204304204465b65a65c1c91c81ca pd rg tJ tL))&&((aF 0x71075160e00231a7a049418864d6cf qK gf a3 a3)&&(aF 0x6cf68e71064d60c751 qD pm tN tJ)))&&((aF 0x28670088c11e41859268280e6a028740110d71f8995936c384f6e128b88571142311d597 30541874944 3461965 tO tM)&&(aF mu sx tE a3 a3)))&&((aF 0x80478a7d085c8d63813073d945368360975508582300b39169d097200212502 22900987200 sx a3 a3)&&(aF ix sv fb a3 a3)))))&&((((((((aF 0x74472264a61069c6d68c169f68778d8198535c36e16c948f51b44562378b31139d49730039e606098382688 tp su tN tO)&&(aF 0x3003414023c33844457867c788884980a8cb59471a so tp tN tN))&&((aF 0x6c06416826037047455464c750848958a5cb3cc6126536946d571675785e rI mi a3 a3)&&(aF 0x8020638c51269881e 67628433470 qD tN tN)))&&((aF qi kl ep a3 a3)&&(tN.all (fun a=>a==dn||tU.contains a))))&&(([dn,dq,bL,dp,bR,aN].all (dn::uW).contains)&&(tN.all (fun a=>a==bR||tT.contains a))))&&(((((uW.all (bR::vc).contains)&&(tN.all (fun a=>a==aN||ud.contains a)))&&((vc.all (aN::vl).contains)&&(tN.all (fun a=>a==bL||uj.contains a))))&&((vl.all (bL::[dq,dp]).contains)&&(tN.all (fun a=>a==dp||uu.contains a))))&&(([dq,dp].all (dp::[dq]).contains)&&(tN.all (fun a=>a==dq||tV.contains a)))))&&((((([dq].all (dq::[]).contains)&&(um.all (fun a=>tI.contains a)))&&((aF 0x48048c5412470cd3d36d985f3c224854e0d46da8605845905c55d1 rf gl tX um)&&(aF 0x10004304289e7e17e058c4904cf54e5d150d2861c91c87126166556d4757693718 988286592 rf ud tX)))&&((aF 0x71871a40c40e10010289e8a0286288592594 tm ov tN tN)&&(ud.all (fun a=>tN.contains a))))&&((aF 0x28670040c11e8985926826a064165f28988340f72111b595745763 906194304 tD tK tK)&&(aF 0x60061e6826a064165f6c36e1745763704722 654473664 tD tK tK))))&&(((((aF 0x10029e1a22612202e31df18c29024f20e2d11cd286592718 ow ll tT tU)&&(aF 0x8369b8968d77928158547d38908d178c84f80e7cd821209 qX ow tT tT))&&((aF 0x11589471671341229700f78e61060d1910a16a269f2236c46c124565c1dd1ca qZ jb tO tL)&&(aF 0xc06d88968d78527958147d38908d178c84f80e7cd85e246 ol ox a3 a3)))&&((tT.all (fun a=>tO.contains a))&&(g0 ip 10 14 tT)))&&((aF 0x3d06c40dc86225654a7452d76822146001923cd0c16d985f5532476c3255 pI qX uc tT)&&(aF 0x3d06c40dc86225654a7452d730e60201a7a01944883cd0c16d985f5532476c3255 lk qX uc tT)))))=true:=by decide +kernel
lemma b6:(((((((((((aF 0x6c474560068364270169c65b3d64573123953544138508d178c80f7ce88d2622e319e2211e029f sL ow uc tT)&&(uc.all (fun a=>tI.contains a)))&&((aF 0x6447457006c360268169c6584d64d24d47d08d188c84f78e80d1e22e329e2611a021f18a2061c8 sw oj uu uc)&&(g0 sw 10 14 uu)))&&((aF qi gg ip uj tT)&&(g0 gg 10 14 uj)))&&((aF 0x81538f51b6a108320979279869338d81951f08120789689c8d78dd ff ff uz ub)&&(aF 0x1c34c27c564434029565359489771641225b1d929a85d25c3d820980b3868218a045e38f40e rG kk tQ tI)))&&(((((aF 0x1c34c27c564434029565359489771641221b71a81d39828884b3c68a045e40e rH kk tQ tI)&&(aF 0x6da6dc6dd3ce3d03d10c20c40c549e5605224df5a35e124824a24b5d4556 tv ly tN tN))&&((aF 0x71a40e10219e2a02221df2e326148658850a4c75cb549594 ts ly tN tN)&&(aF 0x7e16554c304f35b1c969468268e71670471035364175774575161260060c qY pJ tQ tS)))&&((tV.all (fun a=>tN.contains a))&&(aF 0x85b79851338d81969f08120789c8dd ff ff uy ub)))&&((aF 0x29540f59b72188310919219819e18011340d29959f70188721639051c6a280408a69481a0a02022d72dd2e32c5 ow ff ug ub)&&(tQ.all (fun a=>a==4032||ug.contains a)))))&&((((([4032,dr,fz,dm].all (4032::vj).contains)&&(tQ.all (fun a=>a==dr||uy.contains a)))&&((vj.all (dr::[fz,dm]).contains)&&(tQ.all (fun a=>a==fz||tV.contains a))))&&(([fz,dm].all (fz::[dm]).contains)&&(tQ.all (fun a=>a==dm||uz.contains a))))&&(([dm].all (dm::[]).contains)&&(aF 0x59440e2612a02221df19e2e310271a ia jh tV tV))))&&(((((aF 0x6554cf35b7e10431c961260c35364d71671069468e757751 187432960 tC tQ tS)&&(g0 sp 11 14 tV))&&((aF 0x6847456007036426c151c5dd49859b4da5595564d54d439038f34e2222e319e2a11e025f1ca209 pI ow ub tT)&&(aF 0x6cf0db0e160c01801e59370d11941f88128711089c68e09a0a075115d163 sL ff ub ub)))&&((aF 0x5805444c34825c550189e8627e17e028c2501cf18e2d120d5464ca5095885cb4877126d6655614757693 pt lf tU ub)&&(g0 pt 10 14 tU)))&&((aF 0x447e234a1d04dc6561418df4472cd5d97531438e14492cf5db75508081e38620c518692 fj ep a3 a3)&&(aF mw il fj a3 a3))))&&((((((((aF 0x6c3641682745704600 rZ il a3 a3)&&(aF 0x1c02842032421852c165e7226a16e062375f2cc29024f20e1d118d2097527166d569465761369b 25081939392 fp tN tR))&&((aF 0x8005012023836842058465472483c96ca38b8cc5cd44f7507d25545d56568986da75b8608e1 oi qQ ui tX)&&(aF 0xc11015108e0cf04d01811c15d09a0db059 li mf a3 a3)))&&(([dn,dq,dp,aN].all (dq::vn).contains)&&(vn.all (dn::[dp,aN]).contains)))&&(([dp,aN].all (dp::[aN]).contains)&&(tI.all (fun a=>a==aN||um.contains a))))&&((((([aN].all (aN::[]).contains)&&(aF 0x6c3641682745704600 pt dt tN tI))&&((aF rB fk gy tJ tJ)&&(aF rB gr gr ue ua)))&&((ue.all (fun a=>tJ.contains a))&&(tJ.all (fun a=>a==aN||ue.contains a))))&&((uR.all (aN::[bL]).contains)&&(aF 0x8807032824055816211a032349f74f2ce5cd6895076127166d56947576d365b gq en tK tJ))))&&(((((aF 0xd5094116053157012 lj gq tK tK)&&(aF 0x7046416c3745600682 40349358400 lj tK tK))&&((aF mq gq en tL tQ)&&([dn,dq,bL,aN].all (dq::uF).contains)))&&((uF.all (dn::uR).contains)&&(aF 0x78661e7c804234e6601da4d488710140d71f2995938496e18cb763 eo eo tO tQ)))&&((aF 0x8158c378f89b7c95c248e59a4c874461064a2c118d011 eo eo tN tO)&&(aF 0x3551cf4db7e16430491d204c3587de4c064641328d59989f70110739621051c82268408a4572d12dd2c5 54761045184 qN ue tX))))&&(((((aF 0x5d645075c8e21442ca5d444e75a8e01422c8 fu gv tM tM)&&(aF 0x78130218348460548688740828958a70b80d40f5106918535956d78d971b8a1 fd gw tM tI))&&((aF 0x49019160e00f78d4e21e366006129771411521d09b245 gy gy tM tJ)&&(aF 0x3003843c340244534182220a51669c lv lv tJ tI)))&&((aF 0x1019178e48f60d0a222352169f0d62576d305c1dd285 pp nj tM tJ)&&(ut.all (fun a=>tM.contains a))))&&((aF 0x48c5905d150e54f4cd6127167576946d5653 ej ia uf tV)&&(aF 0x31841a39c35945d3db10219e2a02221df2e3261594 ej jh tJ tN)))))&&((((((((uN.all (dq::vo).contains)&&(tJ.all (fun a=>a==dn||ut.contains a)))&&((vo.all (dn::[bR,aN]).contains)&&([bR,aN].all (bR::[aN]).contains)))&&((aF 0x6cf68e71064d60c751 55616474355 ei tN tJ)&&(aF ja ee sh tY tM)))&&((aF 0x8408048c38827857c18de8e124c2102cf28e1911cd2c62c95525165d56d869c75b gi lv tR tI)&&(aF 0x24325b20221a28429c8df5d32c144d1597477452dd180198 qJ gz a3 a3)))&&(((((aF mq gq en tR tM)&&(aF 0x7958d48968537d281730f44e30d7e179f00314200161b75a6191892c8187 oa jb tR tL))&&((aF 0x28459c2962c55dd2d720251a2141804981921c14d91d324355b255 pn gf a3 a3)&&(aF 0x11589471341229700f78e60d1910a169f2236c12451dd ij ij tY tR)))&&((aF 0x78648048c49888858210e2a041a7148c75c114d2df45975328970358f8a111b4157455d188a40471059c ik mi tM tM)&&(aF 0x24f7a049400218e61a3087e24d60441d065c34a2d1 sB sN tM tY)))&&((ue.all (fun a=>tK.contains a))&&(ua.all (fun a=>tY.contains a)))))&&(((((aF 0x1801a31c79919d49b04c78e3507cd1d14cf0807848012055037e22a35a12061ca5c95124d6 fq pP ut tT)&&(aF pf ee ey tI tN))&&((aF pV ee ee tO tI)&&(vd.all (bR::uF).contains)))&&((uR.all (bL::[aN]).contains)&&(aF pV ee ee tM tJ)))&&((uD.all (fun a=>tM.contains a))&&(uD.all (fun a=>tL.contains a)))))&&(((((tM.all (fun a=>a==dr||uD.contains a))&&([dr,bL,aN].all (dr::uR).contains))&&((aF 0x6127167576946d5653 mb rQ ux tT)&&(aF 0x59c5dd49855b51a4d9 56922427445 ma a3 a3)))&&((aF 0x59c5dd30e00249a7a06141884d955b ik gf a3 a3)&&(aF 0x4944d624f18e1d028d20c2d17a07e200204425b21a29c1d91982dd1881ca mb ft a3 a3)))&&((aF 0x20c2902d118e24f1cd81e51219829c2dd21a25b1d92002842c51822431c1 mg io a3 a3)&&(tL.all (fun a=>a==bR||ux.contains a))))))&&((((((((aF 0x4944d624f18e1d028d20c2d17a07e200204461a65c md en tP tJ)&&(aF qj ml fc a3 a3))&&((a3.all (fun a=>a==dm||tR.contains a))&&([63,4032,ec,dr,dm,dn,bL,bR,aN].all (dm::uG).contains)))&&((a3.all (fun a=>a==63||tI.contains a))&&(uG.all (63::uL).contains)))&&((uL.all (ec::uQ).contains)&&(a3.all (fun a=>a==4032||tP.contains a))))&&(((((uQ.all (4032::uV).contains)&&(uV.all (bR::vb).contains))&&((a3.all (fun a=>a==dr||tL.contains a))&&(vb.all (dr::uF).contains)))&&((a3.all (fun a=>a==bL||tY.contains a))&&(a3.all (fun a=>a==aN||tK.contains a))))&&((aF 0x6d5694716653612757 qH dz a3 a3)&&(aF 0x88028640c59271811e80120738d51369909f8438c5 ss rd a3 a3))))&&(((((aF 0x4408065c6984d65121d02d120c24f18e28d7e281e pK ss a3 a3)&&(aF iy qn pK a3 a3))&&((aF 0x60c64d68e6cf710751 tq qn a3 a3)&&(aF mw gl gl tX um)))&&((g0 re 11 14 tX)&&(aF 0x11570f59b42128388909268c51839e20080629358d11971f88140721651009c6a280438a69480e81a22020215775115d1632c5 oj sw ux uu)))&&((g0 oj 10 14 ux)&&(g0 oq 11 14 uw))))&&(((((g0 lf 10 14 ub)&&(g0 oq 11 14 uy))&&((uy.all (fun a=>tL.contains a))&&(g0 oq 11 14 uD)))&&((aF 0x2032411c22c51842803953d335445731641269b69961c1c920736139f3e046342231e310 qC kk tP tI)&&(aF 0x2431812022c52841c02551d32142d729619225b19921a2dd29c1d83e131f3a046342235e tw gw tP tI)))&&((aF 0x18432278a01049c61678101f30718d6194932433e13c955b2c546344b5dd20039e80608c518692 nd qZ tM tO)&&(aF 0x4608008c15e1180d21c81c204e2e029a2547c72c114d8df8998531492c38cf46141b8d588b28511176371d41710a89059c se nd tI tM)))))=true:=by decide +kernel
lemma b4:(((((((((((aF 0x2031812422852c41c051549359781b79985a89d8dc7d838f30d411 385877463 se tP tI)&&(aF 0x80620008c39e5186927c81c204e3604da6548c72c114d45f5d975384984384f55b88b28511142359d71788a88489059c fj kl tR tP))&&((aF 0x80620050c39e09869284824254e3e00da6d48c72c15cd45f1597534498c374f5e12db15588b28559142311d717 il kl tR tP)&&(aF 0x1c01812022432c428534c4504d25d665875c7de8e2 2275 1235 tP tI)))&&((aF 0x1448e22ca45075c5d61438e12c944f75b5d5 fu gv a3 a3)&&(tZ.all (fun a=>tK.contains a))))&&((tZ.all (fun a=>tP.contains a))&&(aF 0x3c03013823434044455464875084c958a5cb6cc60d68e64f7107516126536946d57167576586d985e85f 3933135 tu uA tU)))&&(((((aF 0x4e148358f51b5c936059430240e41a4481e25d618429045c2ca7811cd1d98c76052dd18c198 gp pP ur tT)&&(aF 0x3403013823c34044453063473883c940a44b64c60d68e6cf7107514d27de ou qe ug tU))&&((aF 0x8c08018427c38847852c620724878c84d7ce80f8908d18d27d38148558967977586996da81f860 lh gp uk tZ)&&(aF 0x8068408cc7d88922422ce1da2942875415cd89f4d959314f55b1155dd41759c lh ng a3 a3)))&&((aF 0x4c35415025c558448065b1c97e134f gp lh a3 a3)&&(aF 0x54650048c5de5984d224824254e2e029a1d48472c15cd8df8998d30c984f16111b2d514b8d141d10a5905a2 46182173376 nd tL tM)))&&((aF 0x7cc8d089178e80f84d85e7e06527567176146956d31d82dc29d19a21b2592002c42852421c3181 sj pk tR tJ)&&(aF 0x7954943160136121978cf18e45014d74c2d17a08e20df6de2630021446401c561a19c21d2ca me jf tK tJ))))&&(((((aF 0x5c48e22ca15045c75654185f2470cd3d96d37438e12c95cf15b45548048c49850250e51a sg gv a3 a3)&&(aF 0x2463c00cc55e6d88522c844214e5e075a8d43414df4045a2 sf sO a3 a3))&&(([63,4032,dr,dm,aN].all (63::uZ).contains)&&(uZ.all (aN::uJ).contains)))&&((uJ.all (4032::[dr,dm]).contains)&&([dr,dm].all (dm::[dr]).contains)))&&(([dr].all (dr::[]).contains)&&(tP.all (fun a=>a==dn||uk.contains a)))))&&((((([dm,dn,dq,bL,dp,aN].all (dn::uX).contains)&&(tP.all (fun a=>a==dq||ug.contains a)))&&((uX.all (dq::ve).contains)&&(tP.all (fun a=>a==bL||ur.contains a))))&&((ve.all (bL::vq).contains)&&(tP.all (fun a=>a==dp||uA.contains a))))&&((vq.all (dp::[dm,aN]).contains)&&(tP.all (fun a=>a==aN||tZ.contains a)))))&&(((((((([dm,aN].all (aN::[dm]).contains)&&(aF mv dt dt tL tI))&&((aF 0x457e33511cb4d765d gz lg tI tI)&&(ui.all (fun a=>tQ.contains a))))&&((ui.all (fun a=>tI.contains a))&&(aF 0x10608c0520d815e14188780d7d38598df4088143da4607098557618962e28d7 22900985877 62415 tI tM)))&&((uq.all (fun a=>tI.contains a))&&(uq.all (fun a=>tM.contains a))))&&(((((aF 0x460cc15209811e1017c784d8d381989f10288824e2d489a2a01438c954f5d52db5a12d075689c74b5d18dd pM rS uh tU)&&([dn,dq,bL,bR].all (bL::vm).contains))&&((vm.all (dn::uS).contains)&&(uS.all (dq::[bR]).contains)))&&((tI.all (fun a=>a==bR||ul.contains a))&&([bR].all (bR::[]).contains)))&&((aF 0x801411443864473083c934a40b40d4506927536146d565671771975c81e8df8e2 fj ep tI tI)&&(aF mw il fj tL tI))))&&(((((aF 0x8405412423c46c580650738a68b88c58d7117d26578d8 eg eg tS tI)&&(aF 0x20008150238380468520748830978a60b60c68d5ce44f8d07517928135948d589671779889981a81b7dc89d8e08a1 me iq tM tP))&&((aF 0x20608038c81e698512 49404182574 me tY tM)&&(aF fw eg qv tQ tM)))&&((aF 0x461c034c7de6584d20880c914b10a gl gl tZ um)&&(tK.all (fun a=>a==dm||uo.contains a))))&&((uI.all (dm::vh).contains)&&(tK.all (fun a=>a==63||um.contains a)))))&&(((((vh.all (63::vt).contains)&&(tK.all (fun a=>a==4032||tZ.contains a)))&&((vt.all (4032::[dr]).contains)&&(tK.all (fun a=>a==dr||tX.contains a))))&&((aF 0x3500441dc7e26564ca2dd2d721a21434c0404d87de1d264625b255 si gf a3 a3)&&(aF 0x3d054425c8620d66ca5c52dd50221a3cc0c06d885e5522463cd54125985f0d36c7 47256177408 gf a3 a3)))&&(([63,4032,dr,dm,dn,dq,bL,dp,aN].all (aN::uH).contains)&&(uH.all (dn::uK).contains)))))&&((((((((uK.all (dq::uO).contains)&&(uO.all (bL::uU).contains))&&((uU.all (dp::uI).contains)&&(uI.all (63::uJ).contains)))&&((uJ.all (dr::vu).contains)&&(vu.all (4032::[dm]).contains)))&&((aF iz rK dv a3 a3)&&(aF 0x4944d624f18e1d028d20c2d17a07e26c3602644701680745 qO dz a3 a3)))&&(((((aF 0x6c3682704641600745 15270993920 jf tL tL)&&(aF 0x5940cf10e09004d00c1512612a02221df19e2e36c370268464160074571a 443025050 jf tL tL))&&((aF 0x48054658c5124d85de54124728d2132592df5020c810e55a1605833c940f11529b4615847107625c544b751 7722845 qv tL tM)&&(aF 0x4c05415824835045c53463c740830938a44b3cc3cd7d28538947958168d76586d971a8a0 28998217755 eg tL tI)))&&((aF 0x4805415824c35045c57868478887c980a8cb48c4cd50e54f5905d15535946d971a qU eg tL tI)&&(aF 0x4c35415025855c448065b71d1c928b7e18a334f411 sA lh a3 a3)))&&((aF 0x457e33511cb4d765d je fq a3 a3)&&(aF 0x71a00c10e09004d1510cf19e2a02221df2e3261594 95703 je a3 a3))))&&(((((aF ja ir fc a3 a3)&&(aF 0x50f4e14835db58936030245a4081e21842dc7818d9158 qW ir a3 a3))&&((uf.all (fun a=>tJ.contains a))&&(uf.all (fun a=>tQ.contains a))))&&((ut.all (fun a=>tJ.contains a))&&([dn,dq,bL,bR,aN].all (bL::uN).contains)))&&((uN.all (dn::vk).contains)&&(vk.all (aN::uS).contains))))&&(((((g0 et 11 14 ue)&&(g0 dx 10 14 tW))&&((aF iy 8255455 pG tS tS)&&(g0 8255455 11 14 uE)))&&((uE.all (fun a=>tS.contains a))&&(g0 et 11 14 ua)))&&((g0 dx 10 14 uf)&&(g0 et 11 14 ut)))))&&((((((((g0 et 11 14 tJ)&&(aF 0x24f26151220c69839e0808061cd1df2902a25d42ce75a4601428c8 gr gr uk ue))&&((aF 0x1841e221025c2d678180d8598d30037a118908f01b15530582320b39109d39760068c09250e gi sP tP tO)&&(uk.all (fun a=>tM.contains a))))&&((uk.all (fun a=>tP.contains a))&&(aF 0x2214a09005c0d661f74768d6d34a15c950f08532344b39169d51708019e38620c6985123a0 lj md tZ uk)))&&((g0 sd 10 14 tZ)&&(g0 dx 10 14 uv)))&&(((((g0 8255455 11 14 uA)&&(uA.all (fun a=>tS.contains a)))&&((aF 0x2842c52401c320218189c8dd8587db81a7998968d77d27958148532902d11cc18f20e24d ia ox a3 a3)&&(aF 0x6006826416c3745704 ie ng a3 a3)))&&((aF 0x1c01812022432842c53463073883c940a44b34c4d27d879981a85b89c8dd qM rx tP tI)&&(aF 0x79889a7dc8198dd85b40e35010204419e2a01e221f2e32615944d6 21810382080 ly tR tN)))&&((aF 0x7957d48968538d281730f34e30d44c6216607226df75e6a36836027047416406c565b75a7597581891c81872c6 25082032128 jb tR tL)&&(aF 0x5940cf10e09004d00c1512612a02221df19e2e371a ip gg tP tR))))&&(((((ug.all (fun a=>tQ.contains a))&&(ug.all (fun a=>tP.contains a)))&&((ur.all (fun a=>tY.contains a))&&(ur.all (fun a=>tP.contains a))))&&((vg.all (bL::uS).contains)&&(tP.all (fun a=>a==bR||uv.contains a))))&&((g0 fe 11 14 ur)&&(g0 fe 11 14 ug))))&&(((((g0 md 9 14 uk)&&(g0 fe 11 14 tP))&&((aF 0x38608020c81e69851240710128d89f7195933c944b lf dt tK tK)&&(aF 0x6d561275344d5d98df1412c7716694 13844532 rk tK tQ)))&&((aF 0x24f25b7a049400218e31a6087e24d60441d035c64a64d1d92d12dd60c198 13372659 s5 tK tK)&&(aF 0x1811c15d09a0db059 50478379055 qL tK tK)))&&((um.all (fun a=>tK.contains a))&&(g0 dx 10 14 ul)))))=true:=by decide +kernel
lemma i6:((((((((g0 pG 11 14 uc)&&(uc.all (fun a=>tS.contains a)))&&((aF 0x1015c0a20d604a6116a36d764b78e8547c83d2346253 dx dx tI tO)&&(g0 dx 10 14 uh)))&&((uh.all (fun a=>tI.contains a))&&(g0 dx 10 14 ui)))&&((g0 dx 10 14 uq)&&(g0 dx 10 14 tI)))&&(((((aF 0xdb0e101801e05905f11c12209a0a015d163 re tn tK tK)&&(g0 dx 10 14 tO))&&((g0 rJ 12 14 tS)&&(g0 dx 10 14 tY)))&&((g0 dx 10 14 tQ)&&(aF 0x49384f80e89078d7cc8d12432022841811c02c5619 mh mh tM tQ)))&&((g0 mh 11 14 tM)&&(aF 0x24f51220c69881e08038659328d71989f1014072d1 7989150 qn a3 a3))))&&(((((aF 0x3003413823c3404445 im dt a3 a3)&&(aF 0x20038608c51269881e28140710d59371989f3823882433c940440a2c544b 64440487680 dt a3 a3))&&((aF 0x10159325b29921a2dd1dc19889f40d 15208122 rE a3 a3)&&(uE.all (fun a=>tJ.contains a))))&&((tJ.all (fun a=>a==dp||uE.contains a))&&(aF 0x14406214a0d009c01644135f0c73cd3993138c33e144981b7952c521d19720039e08680c69869251a pp 15208122 a3 a3)))&&((aF 0x48c59054f50e5d14cd rU pp a3 a3)&&(vi.all (bR::va).contains))))&&(((((va.all (dr::[ec]).contains)&&([63,4032,ec,dr,dm,dn,dp,aN].all (4032::uM).contains))&&((uM.all (dp::uT).contains)&&(uT.all (dn::uY).contains)))&&((uY.all (aN::vf).contains)&&(vf.all (dm::vr).contains)))&&((vr.all (63::va).contains)&&(aF iz 66588503998 ea a3 a3))))=true:=by decide +kernel
lemma i8:((((((((d6 108160 9216 98944 255 0 0 4 Py)&&(d6 1235 1106 129 255 0 0 4 Pz))&&((d6 29120 24640 4480 511 0 0 4 Pe)&&(d6 mi 24642 4485 ku 0 0 6 Pf)))&&((d6 rP 4295126016 53687157120 fg eh 0x8638e3 8 Pg)&&(d6 jc sY 42950754304 ku 32 34 7 Ph)))&&((d6 iu 4297089024 10739023872 ku 0 0 5 Pj)&&(d6 fj sT sl ds eu 0x248a2961 10 Pi)))&&(((((d6 gv s8 sD ku 0 0 5 Pk)&&(d6 ng sW 2147488133 fg eh 0x861861 7 Pl))&&((d6 qw 142336 65664 255 0 0 4 Pm)&&(d6 gv s8 sD ku 32 33 6 Pn)))&&((d6 kk 2097168 406847496 255 0 0 4 Po)&&(d6 ie 5402288192 2231374208 fg fm 0x23863 8 Pp)))&&((d6 ic sU 8591246080 ku 32 34 7 Dy)&&(d6 tE 9298 103049 er 32 32 6 Ds))))&&(((((d6 iq 4328547328 19662963072 er eh 0x8638e1 8 Dt)&&(d6 ff 4330618880 10940317696 0x3ffff 0 0 7 Du))&&((d6 sE sU 8591246093 lm 32 32 8 Dz)&&(d6 oq 5370830914 10739291021 td mo tx 11 Ef)))&&((d6 mh ni 27917390733 du 32 32 11 Eg)&&(d6 qQ 5377253376 36509061120 fg 2080 2211 8 Eh)))&&((d6 qR 4303511552 36508794880 ku 0 0 5 Ei)&&(d6 gl 10487906 787081 fg 32 33 7 Ej))))&&(((((d6 pu 4303511586 36508794884 er 32 33 7 Ek)&&(d6 s9 8546402 1839493 ek fm 0x22822 8 El))&&((d6 s2 10636400 5608205 dy eh 0x8a28a2 10 Em)&&(d6 jb sY 60134883328 er 32 32 7 Eo)))&&((d6 pH 5370807360 25775309568 er 0 0 7 Eq)&&(d6 ma 5905727536 51891998725 ds eh 0x8218a2 8 Et)))&&((d6 qT 1109393426 28341698569 fv 32 35 8 Eu)&&(d6 sn 5404385298 28409958413 rp ri 0x9628a59a68a2 11 Ev))))=true:=by decide +kernel
lemma i9:((((((((d6 qN 4305608704 45098762240 fg eh 0x8e38e1 8 Ez)&&(d6 sc 5379342336 42951020544 fg 2080 2211 8 Fc))&&((d6 rL 5379198064 60135047949 dy eh 0x8228a3 10 Ff)&&(d6 rY 4865394688 45298484096 lm 32 33 6 Fh)))&&((d6 qG 4873781298 54028402692 ds 32 34 8 Fi)&&(d6 rE 580911154 407371784 er 32 32 6 Fj)))&&((d6 qF 5947678720 54045511680 du fm 0x228a0 9 Fl)&&(d6 rO 5947678770 54045511685 dw ri 0x8628a29658a4 11 Fm)))&&(((((d6 pm 1084366898 62282108937 du eu 0x238e38e4 9 Fp)&&(d6 3461965 2113600 1348365 tz 0 0 6 Fq))&&((d6 su 5370823744 26261951232 fl fm 0x208a2 9 Fr)&&(d6 gl 10487906 787081 fg 32 35 8 Ft)))&&((d6 tk 570428530 285212801 lm 2080 2210 7 Fu)&&(d6 ti 570584114 335610244 iv 32 32 8 Fv)))&&((d6 th 570584178 tr dy eh 0x8a18a4 10 Fw)&&(d6 ip 5402264658 19679674757 ds eh 0x922862 10 Fy))))&&(((((d6 oj 5370822672 25775411213 fv eh 0x8a28a3 10 Fz)&&(d6 sp 5404361792 28409856896 fl ex 0x268e69a39a69a1 11 Gf))&&((d6 lf 4305600560 60134883340 ds fm 0x228a2 10 Gg)&&(d6 gr 5368858688 34359742720 0x3ffff 32 34 7 Gn)))&&((d6 sq 4330644480 28392915840 fl 32 32 10 Gu)&&(d6 sr 4330619922 28392817548 fl 32 32 10 Gv)))&&((d6 nj 150640 69893 er 2080 2208 7 Gy)&&(d6 sh 5368866914 36507226501 ds eu 0x208e28e2 9 He))))&&(((((d6 ij sS rV ek eu 0x238608e4 9 Hf)&&(d6 sN sW 2149323141 qh fm 0x21821 8 Hh))&&((d6 rQ 5905583216 51891929349 ek fm 0x218e3 9 Hn)&&(d6 ij sS rV ek fm 0x22821 8 Hp)))&&((d6 12247086 10641442 1605644 er 2080 2275 8 Hy)&&(d6 re 10643554 1872781 dy gj 0x8a28a5962 11 Hz)))&&((d6 kl 33580114 tr ds fx 0x238628a2924 9 Ia)&&(d6 gp sX 36507222405 fg fm 0x228e1 8 Ic))))=true:=by decide +kernel
lemma q3:(((((d6 rX sX 45097157517 qh 32 32 9 Id)&&((d6 tu 35651648 219939712 tz 32 32 8 If)&&(d6 fj sT sl ds 32 32 9 Ih)))&&((((d6 sO 5368733696 2149322752 ku 0 0 4 Iq)&&(d6 62415 24642 37773 lm 32 32 7 Iv))&&(d6 rS 1644170304 53972304000 fg 32 32 8 Ix))&&(d6 md 5368859712 51539677440 er eh 0x8a4921 9 Jp)))&&((d6 sd 5368858720 42949710605 ds 32 32 10 Jq)&&((d6 gg sQ sC ds fx 0x238a48e48a0 9 Js)&&(d6 gg sQ sC ds gj 0x8e1924861 9 Jt))))&&((((d6 s5 8544306 5832708 er 32 33 7 Jv)&&(d6 212211 142450 69761 lm 32 32 6 Jw))&&(d6 s4 8547442 6099333 ed eu 0x218a2922 10 Jx))&&(d6 rJ 5379198066 62283056013 rm 32 32 12 Ka)))=true:=by decide +kernel
lemma c5:(((((((k6 dx ni pS ek)&&(k6 eg qq pU fv))&&(k6 fp s7 rN er))&&((k6 fb rv qV iv)&&(k6 el nh lz eb)))&&((((k6 ew qu pR ln)&&((k6 ft sR sk ek)&&(k6 b8 fo gc dh)))&&(k6 eo qt pL mt))&&((k6 dt gm fs ds)&&(k6 ey qo px ds))))&&((((k6 en qr py er)&&(k6 ei qx po ds))&&(k6 dz ii gn ed))&&((k6 ee sV rW ds)&&(k6 dv fy fr du))))&&((((k6 ep qp pQ ds)&&((k6 fh sZ rT ds)&&(k6 et pc ob dy)))&&(k6 fe ru rb dy))&&((k6 ea iw gx dw)&&(k6 fa ry qE du))))=true:=by decide +kernel
lemma e6:((((((((((c4 dx em tb 10 Pq)&&(c4 dx jg sG 10 Kd))&&(c4 dx rD rC 10 Kq))&&(c4 dx em ta 10 Kr))&&((((c4 eg 32 33 9 Dv)&&(c4 eg 32 33 9 Dw))&&(c4 eg 32 33 9 Dx))&&(c4 eg 32 32 9 Ea)))&&((((c4 eg eh 0x922924 9 Eb)&&(c4 fp 32 32 8 Ec))&&(c4 fp 32 32 8 Ed))&&(c4 fp fm sM 8 Ee)))&&((((c4 fb 2080 2209 8 En)&&(c4 fb 32 32 8 Ep))&&(c4 fb fx 0x208e18a28a2 8 Er))&&(c4 fb eu 0x218a28a2 8 Es)))&&(((((((c4 el 32 32 12 Ew)&&(c4 el 32 36 12 Ex))&&(c4 el 32 36 12 Ey))&&(c4 ew 32 32 9 Fa))&&((((c4 ew 32 33 9 Fb)&&(c4 ew 32 32 9 Fd))&&(c4 ew 2080 2146 9 Fe))&&(c4 el 32 33 12 Fg)))&&((((c4 ft fx 0x208628a28a2 8 Fk)&&(c4 ft gj 0x8618a28a2 8 Kj))&&(c4 ft gj 0x8628a28a2 8 Kk))&&(c4 el 32 32 12 Fn)))&&((((c4 el 32 36 12 Fo)&&(c4 el ex 0x229a38e58e68a2 12 Fs))&&(c4 b8 eu 0x239618e5 14 Fx))&&(c4 eo 32 33 9 Ga))))&&(((((((c4 eo ex 0x24924924924924 9 Gb)&&(c4 eo 32 33 9 Gc))&&(c4 eo 32 33 9 Gd))&&(c4 eo gj 0x924924924 9 Ge))&&((((c4 dt 32 32 9 Gh)&&(c4 dt 32 33 9 Gi))&&(c4 dt 32 33 9 Gj))&&(c4 dt 32 32 9 Gk)))&&((((c4 dt eh 0x8a48e4 9 Gl)&&(c4 ey 32 32 9 Gm))&&(c4 en eh 0x821863 8 Go))&&(c4 en eh 0x821863 8 Kl)))&&((((c4 en fm sM 8 Km)&&(c4 ey 32 32 9 Gp))&&(c4 ey 32 33 9 Gq))&&(c4 ey 32 33 9 Gr))))&&(((((((c4 en 32 33 7 Gs)&&(c4 ey eh 0x8a48e4 9 Gt))&&(c4 ei 32 32 9 Gw))&&(c4 ei 32 32 9 Gx))&&((((c4 ei eu 0x218a28a1 9 Gz)&&(c4 ei 32 33 9 Ha))&&(c4 ei fm 0x228a3 9 Hb))&&(c4 dz 2080 2145 10 Hc)))&&((((c4 en eh 0x8638e1 8 Hd)&&(c4 dz 2080 2080 10 Hg))&&(c4 ee 32 32 9 Hi))&&(c4 ee 32 32 9 Hj)))&&((((c4 ee eh 0x8628e3 9 Hk)&&(c4 dz eu 0x228218e4 10 Hl))&&(c4 dz eh 0x8218e4 10 Hm))&&(c4 dz 32 32 10 Ho))))=true:=by decide +kernel
lemma e7:((((((((((c4 dz ex 0x24921862923921 10 Hq)&&(c4 dz 32 32 10 Hr))&&(c4 dz 32 33 10 Hs))&&(c4 dz 32 32 10 Ht))&&((((c4 dz 32 32 10 Hu)&&(c4 dz 32 33 10 Hv))&&(c4 dz ex 0x229248649248a4 10 Hw))&&(c4 b8 ef pY 14 Hx)))&&((((c4 dv 2080 2080 10 Ib)&&(c4 dv 32 32 10 Ie))&&(c4 dv 32 33 10 Ig))&&(c4 dv 32 32 10 Ii)))&&((((c4 dv 32 34 10 Ij)&&(c4 dv 32 33 10 Ik))&&(c4 dt 32 32 8 Il))&&(c4 dt 2080 2145 8 Im)))&&(((((((c4 dt 32 35 8 In)&&(c4 dt 32 32 8 Io))&&(c4 dt 32 32 8 Ip))&&(c4 dt eh 0x8e28a2 8 Ir))&&((((c4 dv gj 0x9259218a2 10 Is)&&(c4 ep 32 33 9 It))&&(c4 ep eh 0x8e28a3 9 Iu))&&(c4 ep eh 0x8e2863 9 Iw)))&&((((c4 ep 32 32 9 Iy)&&(c4 ep eu 0x228e38a4 9 Iz))&&(c4 dv 2080 2080 10 Ja))&&(c4 dv 2080 2080 10 Jb)))&&((((c4 dv 32 32 10 Jc)&&(c4 dv 32 33 10 Jd))&&(c4 dv 32 32 10 Je))&&(c4 dv 32 33 10 Jf))))&&(((((((c4 dt 32 32 9 Jg)&&(c4 dt 32 32 9 Jh))&&(c4 dt fm sM 9 Ji))&&(c4 dv 32 32 10 Jj))&&((((c4 dv es tf 10 Jk)&&(c4 b8 pW 0x924924965963923 14 Jl))&&(c4 dx mo ty 9 Jm))&&(c4 fh fx 0x22861924921 9 Jn)))&&((((c4 fh eu 0x21924920 9 Kh)&&(c4 fh eu 0x21924921 9 Ki))&&(c4 et em ga 11 Jo))&&(c4 et em ga 11 Kf)))&&((((c4 et jg sH 11 Ks)&&(c4 et sJ sI 11 Ky))&&(c4 et em ga 11 Lc))&&(c4 et em tc 11 Ld))))&&(((((((c4 ew 32 32 9 Jr)&&(c4 fe es gk 11 Ju))&&(c4 fe es gk 11 Kg))&&(c4 fe es gk 11 Kt))&&((((c4 fe es tg 11 Ku)&&(c4 b8 eu 0x23963925 14 Jy))&&(c4 b8 ex 0x238e48e39238e4 14 Jz))&&(c4 ea ex 0x269218669258a2 11 Ko)))&&((((c4 ea fx 0x218669258a2 11 Kp)&&(c4 fa fm 0x208a3 9 Kb))&&(c4 fa eh 0x7e08e3 9 Kn))&&(c4 fa eh 0x9208e3 9 Kv)))&&((((c4 fa fm 0x208e3 9 Kw)&&(c4 ea 2080 2145 11 Ke))&&(c4 ea ex 0x268669a59658e2 11 Kz))&&(c4 ea 32 33 11 La))))=true:=by decide +kernel
lemma B4:((((c4 ea eu 0x248a18a5 11 Kx)&&((c4 ea 32 33 11 Lb)&&(c4 ea 32 33 11 Le)))&&((c4 ea eu 0x24864962 11 Lf)&&(c4 ea pW 0x9218a5965964962 11 Lg)))&&((c4 ea es te 11 Lh)&&(c4 b8 ev mz 14 Kc)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma n6:(((((((a8 108160 9216 98944 255 0 0 4 [] Py tO)&&(a8 1235 1106 129 255 0 0 4 [] Pz tI))&&(a8 29120 24640 4480 511 0 0 4 [] Pe tM))&&(a8 mi 24642 4485 ku 0 0 6 [] Pf tM))&&((((a8 rP 4295126016 53687157120 fg eh 0x8638e3 8 [] Pg tW)&&(a8 jc sY 42950754304 ku 32 34 7 [] Ph ub))&&(a8 iu 4297089024 10739023872 ku 0 0 5 [] Pj a3))&&(a8 fj sT sl ds eu 0x248a2961 10 [] Pi uo)))&&((((a8 gv s8 sD ku 0 0 5 [] Pk a3)&&(a8 ng sW 2147488133 fg eh 0x861861 7 [] Pl a3))&&(a8 qw 142336 65664 255 0 0 4 [] Pm tO))&&(a8 gv s8 sD ku 32 33 6 [] Pn tM)))&&((((a8 kk 2097168 406847496 255 0 0 4 [] Po tI)&&(a8 ie 5402288192 2231374208 fg fm 0x23863 8 [] Pp uj))&&(a8 dx ni pS ek em tb 10 [] Pq tW))&&(a8 ic sU 8591246080 ku 32 34 7 [] Dy uw)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p6:(((((a8 tE 9298 103049 er 32 32 6 [] Ds a3)&&((a8 iq 4328547328 19662963072 er eh 0x8638e1 8 [] Dt tP)&&(a8 ff 4330618880 10940317696 0x3ffff 0 0 7 [] Du ub)))&&((((a8 eg qq pU fv 32 33 9 [] Dv uh)&&(a8 eg qq pU fv 32 33 9 [bL] Dw uc))&&(a8 eg qq pU fv 32 33 9 [bL,dp] Dx uq))&&(a8 sE sU 8591246093 lm 32 32 8 [] Dz uw)))&&((((a8 eg qq pU fv 32 32 9 vp Ea ui)&&(a8 fp s7 rN er 32 32 8 [] Ec uB))&&(a8 fp s7 rN er 32 32 8 [dp] Ed uC))&&(a8 mh ni 27917390733 du 32 32 11 [] Eg tQ)))&&((((a8 qQ 5377253376 36509061120 fg 2080 2211 8 [] Eh tX)&&(a8 qR 4303511552 36508794880 ku 0 0 5 [] Ei tJ))&&(a8 gl 10487906 787081 fg 32 33 7 [] Ej tK))&&(a8 pu 4303511586 36508794884 er 32 33 7 [] Ek tJ)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r3:(((((a8 s9 8546402 1839493 ek fm 0x22822 8 [] El tK)&&((a8 s2 10636400 5608205 dy eh 0x8a28a2 10 [] Em tK)&&(a8 fb rv qV iv 2080 2209 8 [] En tS)))&&((a8 jb sY 60134883328 er 32 32 7 [] Eo tL)&&((a8 fb rv qV iv 32 32 8 [dp] Ep tO)&&(a8 pH 5370807360 25775309568 er 0 0 7 [] Eq tM))))&&((a8 fb rv qV iv fx 0x208e18a28a2 8 vs Er tM)&&((a8 ma 5905727536 51891998725 ds eh 0x8218a2 8 [] Et a3)&&(a8 qT 1109393426 28341698569 fv 32 35 8 [] Eu tV))))&&((((a8 sn 5404385298 28409958413 rp ri 0x9628a59a68a2 11 [] Ev tV)&&(a8 el nh lz eb 32 32 12 [] Ew tV))&&(a8 el nh lz eb 32 36 12 [dq] Ex uu))&&(a8 el nh lz eb 32 36 12 [dq,dp] Ey uj)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma n7:(((((((a8 qN 4305608704 45098762240 fg eh 0x8e38e1 8 [] Ez tX)&&(a8 ew qu pR ln 32 32 9 [] Fa ua))&&(a8 ew qu pR ln 32 33 9 [bL] Fb tW))&&(a8 sc 5379342336 42951020544 fg 2080 2211 8 [] Fc ua))&&((((a8 ew qu pR ln 32 32 9 [bL,bR] Fd uf)&&(a8 rL 5379198064 60135047949 dy eh 0x8228a3 10 [] Ff tK))&&(a8 el nh lz eb 32 33 12 vl Fg ud))&&(a8 rY 4865394688 45298484096 lm 32 33 6 [] Fh tN)))&&((((a8 qG 4873781298 54028402692 ds 32 34 8 [] Fi tT)&&(a8 rE 580911154 407371784 er 32 32 6 [] Fj a3))&&(a8 ft sR sk ek fx 0x208628a28a2 8 [] Fk tJ))&&(a8 ft sR sk ek gj 0x8618a28a2 8 [ec] Kj tQ)))&&((((a8 qF 5947678720 54045511680 du fm 0x228a0 9 [] Fl tN)&&(a8 el nh lz eb 32 32 12 vc Fn tT))&&(a8 el nh lz eb 32 36 12 uW Fo tU))&&(a8 pm 1084366898 62282108937 du eu 0x238e38e4 9 [] Fp tJ)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma n8:(((((((a8 3461965 2113600 1348365 tz 0 0 6 [] Fq tM)&&(a8 su 5370823744 26261951232 fl fm 0x208a2 9 [] Fr tO))&&(a8 gl 10487906 787081 fg 32 35 8 [] Ft um))&&(a8 tk 570428530 285212801 lm 2080 2210 7 [] Fu ud))&&((((a8 ti 570584114 335610244 iv 32 32 8 [] Fv ud)&&(a8 th 570584178 tr dy eh 0x8a18a4 10 [] Fw ud))&&(a8 eo qt pL mt 32 33 9 [] Ga uz))&&(a8 eo qt pL mt 32 33 9 [fz,dm] Gc uy)))&&((((a8 eo qt pL mt 32 33 9 vj Gd ug)&&(a8 lf 4305600560 60134883340 ds fm 0x228a2 10 [] Gg ub))&&(a8 dt gm fs ds 32 32 9 [] Gh um))&&(a8 dt gm fs ds 32 33 9 [aN] Gi uc)))&&((((a8 dt gm fs ds 32 33 9 [dp,aN] Gj uq)&&(a8 dt gm fs ds 32 32 9 vn Gk ui))&&(a8 ey qo px ds 32 32 9 [] Gm uj))&&(a8 gr 5368858688 34359742720 0x3ffff 32 34 7 [] Gn ua)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma n9:(((((((a8 en qr py er eh 0x821863 8 [] Go ua)&&(a8 en qr py er eh 0x821863 8 [bL] Kl ue))&&(a8 ey qo px ds 32 32 9 [bL] Gp ud))&&(a8 ey qo px ds 32 33 9 uR Gq tU))&&((((a8 ey qo px ds 32 33 9 uF Gr tV)&&(a8 en qr py er 32 33 7 [] Gs tQ))&&(a8 sq 4330644480 28392915840 fl 32 32 10 [] Gu tN))&&(a8 sr 4330619922 28392817548 fl 32 32 10 [] Gv tN)))&&((((a8 ei qx po ds 32 32 9 [] Gw ue)&&(a8 ei qx po ds 32 32 9 [aN] Gx tW))&&(a8 nj 150640 69893 er 2080 2208 7 [] Gy tJ))&&(a8 ei qx po ds eu 0x218a28a1 9 [] Gz tM)))&&((((a8 ei qx po ds 32 33 9 vo Ha uf)&&(a8 dz ii gn ed 2080 2145 10 [] Hc tK))&&(a8 en qr py er eh 0x8638e1 8 [] Hd tM))&&(a8 sh 5368866914 36507226501 ds eu 0x208e28e2 9 [] He tM)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o2:(((((((a8 ij sS rV ek eu 0x238608e4 9 [] Hf tR)&&(a8 dz ii gn ed 2080 2080 10 [aN] Hg tY))&&(a8 sN sW 2149323141 qh fm 0x21821 8 [] Hh tY))&&(a8 ee sV rW ds 32 32 9 [] Hi ue))&&((((a8 ee sV rW ds 32 32 9 uR Hj ut)&&(a8 ee sV rW ds eh 0x8628e3 9 vd Hk tJ))&&(a8 dz ii gn ed eh 0x8218e4 10 [dr,bL,aN] Hm tM))&&(a8 dz ii gn ed 32 32 10 uF Ho ux)))&&((((a8 ij sS rV ek fm 0x22821 8 [] Hp tL)&&(a8 dz ii gn ed 32 32 10 vb Hr tO))&&(a8 dz ii gn ed 32 33 10 uV Hs tP))&&(a8 dz ii gn ed 32 32 10 uQ Ht tJ)))&&((((a8 dz ii gn ed 32 32 10 uL Hu tI)&&(a8 dz ii gn ed 32 33 10 uG Hv tR))&&(a8 re 10643554 1872781 dy gj 0x8a28a5962 11 [] Hz tX))&&(a8 kl 33580114 tr ds fx 0x238628a2924 9 [] Ia tP)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o3:(((((((a8 dv fy fr du 2080 2080 10 [] Ib tR)&&(a8 gp sX 36507222405 fg fm 0x228e1 8 [] Ic tZ))&&(a8 rX sX 45097157517 qh 32 32 9 [] Id tZ))&&(a8 dv fy fr du 32 32 10 [dm] Ie tZ))&&((((a8 tu 35651648 219939712 tz 32 32 8 [] If tU)&&(a8 dv fy fr du 32 33 10 [dm,aN] Ig uA))&&(a8 fj sT sl ds 32 32 9 [] Ih ur))&&(a8 dv fy fr du 32 32 10 vq Ii ur)))&&((((a8 dv fy fr du 32 34 10 ve Ij ug)&&(a8 dv fy fr du 32 33 10 uX Ik uk))&&(a8 dt gm fs ds 32 32 8 [] Il tL))&&(a8 dt gm fs ds 2080 2145 8 [dr] Im tR)))&&((((a8 dt gm fs ds 32 35 8 [dr,dm] In tP)&&(a8 dt gm fs ds 32 32 8 uJ Io tK))&&(a8 dt gm fs ds 32 32 8 uZ Ip tI))&&(a8 sO 5368733696 2149322752 ku 0 0 4 [] Iq a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o4:(((((((a8 dt gm fs ds eh 0x8e28a2 8 [63,4032,dr,dm,aN] Ir a3)&&(a8 ep qp pQ ds 32 33 9 [] It ul))&&(a8 ep qp pQ ds eh 0x8e28a3 9 [bR] Iu ui))&&(a8 62415 24642 37773 lm 32 32 7 [] Iv tM))&&((((a8 ep qp pQ ds eh 0x8e2863 9 uS Iw uq)&&(a8 rS 1644170304 53972304000 fg 32 32 8 [] Ix tU))&&(a8 ep qp pQ ds 32 32 9 vm Iy uh))&&(a8 dv fy fr du 2080 2080 10 vu Ja tL)))&&((((a8 dv fy fr du 2080 2080 10 uJ Jb tI)&&(a8 dv fy fr du 32 32 10 uI Jc tS))&&(a8 dv fy fr du 32 33 10 uU Jd tY))&&(a8 dv fy fr du 32 32 10 uO Je tQ)))&&((((a8 dv fy fr du 32 33 10 uK Jf tM)&&(a8 dt gm fs ds 32 32 9 [dr] Jg tZ))&&(a8 dt gm fs ds 32 32 9 vh Jh uo))&&(a8 dv fy fr du 32 32 10 uH Jj tK)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o5:(((((((a8 dx ni pS ek mo ty 9 [] Jm a3)&&(a8 fh sZ rT ds fx 0x22861924921 9 [] Jn tW))&&(a8 fh sZ rT ds eu 0x21924920 9 [bR] Kh uf))&&(a8 et pc ob dy em ga 11 [] Jo tW))&&((((a8 et pc ob dy em ga 11 [bR] Kf uf)&&(a8 et pc ob dy sJ sI 11 vk Ky ut))&&(a8 et pc ob dy em ga 11 uN Lc ua))&&(a8 sd 5368858720 42949710605 ds 32 32 10 [] Jq tZ)))&&((((a8 ew qu pR ln 32 32 9 [] Jr tP)&&(a8 gg sQ sC ds fx 0x238a48e48a0 9 [] Js tP))&&(a8 fe ru rb dy es gk 11 [] Ju uv))&&(a8 fe ru rb dy es gk 11 [bR] Kg ug)))&&((((a8 fe ru rb dy es gk 11 uS Kt ur)&&(a8 212211 142450 69761 lm 32 32 6 [] Jw a3))&&(a8 rJ 5379198066 62283056013 rm 32 32 12 [] Ka tS))&&(a8 ea iw gx dw fx 0x218669258a2 11 [dp] Kp tJ)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z6:(((((a8 fa ry qE du fm 0x208a3 9 [] Kb tJ)&&(a8 fa ry qE du eh 0x7e08e3 9 [ec] Kn tL))&&((a8 fa ry qE du eh 0x9208e3 9 va Kv tO)&&(a8 fa ry qE du fm 0x208e3 9 vi Kw a3)))&&((a8 ea iw gx dw 2080 2145 11 [ec] Ke tL)&&(a8 ea iw gx dw 32 33 11 vi La tI)))&&((a8 ea iw gx dw 32 33 11 vf Lb tK)&&(a8 ea iw gx dw 32 33 11 uY Le tM)))=true:=by decide +kernel
lemma s0:U 108160 tO 4:=e1 (N (I (I i8))) a6 (I (I n6))
abbrev wB:=I (I a7)
lemma s1:U pJ tS 4:=Y (N (I wB)) s0
lemma g9:U ly tN 4:=Y (O (I wB)) s1
lemma S3:U 1235 tI 4:=e1 (O (I (I i8))) a6 (G (I n6))
lemma C2:U sP tO 4:=Y (N (G wB)) S3
lemma S4:U qs tM 4:=Y (O (G wB)) C2
lemma Bi:U s6 tI 4:=Y (N (E wB)) S4
lemma F7:U ov tN 4:=Y (O (E wB)) Bi
lemma S5:U qw tJ 4:=Y (N (H wB)) F7
lemma Aw:U ib tM 4:=Y (O (H wB)) S4
abbrev wC:=G (I a7)
lemma K5:U ib tO 4:=Y (N (I wC)) Aw
lemma Q9:U lv tI 4:=Y (O (I wC)) K5
lemma v5:U pX tJ 4:=Y (N (G wC)) Q9
lemma Ax:U 29120 tM 4:=e1 (N (G (I i8))) a6 (E (I n6))
lemma K6:U 91520 tO 4:=Y (O (G wC)) Ax
lemma K7:U mi tM 6:=e1 (O (G (I i8))) a6 (H (I n6))
lemma F2:U gw tI 6:=Y (N (E wC)) K7
lemma R0:U iu tL 6:=Y (O (E wC)) F2
lemma K8:U ez tI 6:=Y (N (H wC)) R0
lemma R1:U pk tJ 6:=Y (O (H wC)) K8
abbrev vv:=E (I a7)
lemma F3:U it tO 6:=Y (N (I vv)) R1
abbrev vG:=O (I vv)
abbrev vI:=N (G vv)
lemma oW:U rP tW 8:=e1 (N (E (I i8))) (F (a4 vG S5) (F (a4 vG v5) (F (a4 vI K6) (F (a4 vI F3) a6)))) (I (G n6))
lemma Pr:U oi uo 8:=Y (O (G vv)) oW
lemma Ay:U qS tK 4:=Y (N (E vv)) s1
lemma K9:U rg tL 4:=Y (O (E vv)) Q9
lemma oX:U 6815770 tS 4:=Y (N (H vv)) Ax
lemma Ps:U jc ub 7:=e1 (O (E (I i8))) (F (a4 (O (H vv)) K9) a6) (G (G n6))
abbrev wD:=H (I a7)
lemma Pt:U lg uh 7:=Y (N (I wD)) Ps
lemma R2:U pw tU 7:=Y (O (I wD)) Pt
lemma oY:U og uo 7:=Y (N (G wD)) R2
lemma oZ:U mg uo 7:=Y (O (G wD)) R2
lemma Pu:c9 iu 5:=v9 (N (H (I i8))) a6 (E (G n6))
lemma A3:c9 pl 5:=d5 (Y (N (E wD)) (b9 Pu))
lemma F4:c9 rj 5:=d5 (Y (O (E wD)) (b9 A3))
lemma F6:c9 ox 5:=d5 (Y (N (H wD)) (b9 F4))
lemma t4:c9 gf 5:=d5 (Y (O (H wD)) (b9 F6))
abbrev wE:=I (G a7)
lemma J4:c9 od 5:=d5 (Y (N (I wE)) (b9 t4))
lemma pA:U fj uo 10:=e1 (O (H (I i8))) (F Pr (F (a4 (O (I wE)) Ay) (F oY (F oZ (F (a5 2015 J4) a6))))) (H (G n6))
lemma pB:Z b8 uo 14 uo:=g5 g2 g6 (N (G wE)) pA
lemma R3:c9 ez 5:=d5 (Y (O (G wE)) (b9 Pu))
lemma R4:U ez tO 6:=Y (N (E wE)) K8
lemma Az:c9 gv 5:=v9 (N (I (G i8))) a6 (I (E n6))
lemma R5:c9 rz 5:=d5 (Y (O (E wE)) (b9 Az))
lemma Ba:c9 fk 5:=d5 (Y (N (H wE)) (b9 R5))
lemma C1:c9 ig 5:=d5 (Y (O (H wE)) (b9 Ba))
abbrev wF:=G (G a7)
lemma t5:c9 mi 5:=d5 (Y (N (I wF)) (b9 F4))
lemma R6:c9 gw 5:=d5 (Y (O (I wF)) (b9 t5))
lemma L1:c9 ng 7:=v9 (O (I (G i8))) (F C1 (F t5 (F Ba (F R6 a6)))) (G (E n6))
lemma p7:c9 fc 7:=d5 (Y (N (G wF)) (b9 L1))
lemma Pv:U qw tO 4:=e1 (N (G (G i8))) a6 (E (E n6))
lemma Bb:U rq tM 4:=Y (O (G wF)) Pv
lemma Bc:U rt tI 4:=Y (N (E wF)) Bb
lemma R7:U gi tO 4:=Y (O (E wF)) Bc
lemma R8:U pN tO 4:=Y (N (H wF)) g9
lemma R9:U gv tM 6:=e1 (O (G (G i8))) (F Aw a6) (H (E n6))
lemma A4:U gh tO 6:=Y (O (H wF)) R9
abbrev wG:=E (G a7)
lemma A5:c9 pk 5:=d5 (Y (N (I wG)) (b9 R3))
lemma p8:c9 ej 5:=d5 (Y (O (I wG)) (b9 t5))
lemma x5:c9 io 5:=d5 (Y (N (G wG)) (b9 C1))
lemma L2:c9 pb 5:=d5 (Y (O (G wG)) (b9 x5))
lemma F5:c9 gz 5:=d5 (Y (N (E wG)) (b9 L2))
lemma p9:c9 fd 5:=d5 (Y (O (E wG)) (b9 F6))
lemma S0:U pO tO 4:=Y (N (H wG)) oX
lemma x6:U kk tI 4:=e1 (N (E (G i8))) a6 (I (H n6))
lemma L3:U oo tI 4:=Y (O (H wG)) x6
abbrev wh:=H (G a7)
lemma S1:U 86037 tO 4:=Y (N (I wh)) L3
lemma Bd:U nz tO 6:=Y (O (I wh)) A4
lemma Be:U rr tN 4:=Y (N (G wh)) Bc
lemma Bf:U jh tN 6:=Y (O (G wh)) F2
lemma Pw:U ie uj 8:=e1 (O (E (G i8))) (F (a4 (N (E wh)) Be) (F (a4 (N (E wh)) Bf) (F (a4 (N (E wh)) g9) a6))) (G (H n6))
lemma S2:U pP tT 8:=Y (O (E wh)) Pw
lemma Px:U fc tW 8:=Y (N (H wh)) S2
lemma Bg:U nz tW 7:=Y (O (H wh)) Pt
abbrev xl:=I (I c5)
lemma pC:Z dx tW 10 []:=c8 (c6 xl (I (I (I e6)))) (F (a4 vI R4) (F Px (F (a4 vI R7) (F (a4 vI R8) (F (a4 vI A4) (F (a5 3067 A5) (F (a5 3067 p8) (F (a5 3067 F5) (F (a5 3067 p9) (F (a4 vI K6) (F (a4 vI C2) (F (a4 vI S0) (F (a4 vI S1) (F (a4 vI K5) (F (a4 vI F3) (F Bg a6)))))))))))))))) (E (H n6))
abbrev xd:=I (E a7)
lemma Ll:U sF tL 4:=Y (N (I xd)) L3
lemma Lm:U ic uw 7:=e1 (N (H (G i8))) (F (a4 (O (I xd)) Ll) a6) (H (H n6))
lemma P8:U jh tV 7:=Y (N (G xd)) Lm
lemma Ok:U ez ul 7:=Y (O (G xd)) P8
set_option maxHeartbeats 0 in
lemma Xj:a8 dx ni pS ek jg sG 10 [ec] Kd ul=true:=by decide +kernel
abbrev vC:=E (I (E a7))
lemma nD:Z dx ul 10 [ec]:=c8 (c6 xl (G (I (I e6)))) (F Ok (F (a5 3070 p7) (F (a4 (N vC) R7) (F (a4 (N vC) R8) (F (a4 (N vC) A4) (F (a5 3070 A5) (F (a5 3070 p8) (F (a5 3070 F5) (F (a5 3070 p9) (F (a4 (N vC) K6) (F (a4 (N vC) C2) (F (a4 (N vC) S0) (F (a4 (N vC) S1) (F (a4 (N vC) K5) (F (a4 (N vC) F3) (F (a4 (N vC) Bd) (F (a4 (O vC) S3) (F (a4 (O vC) L3) a6)))))))))))))))))) Xj
lemma As:U ra tP 6:=Y (N (H xd)) A4
lemma Nd:U fu tI 6:=Y (O (H xd)) A4
abbrev xg:=G (E a7)
lemma Ak:U rz tP 6:=Y (N (I xg)) Nd
lemma D9:U mm tP 4:=Y (O (I xg)) s0
set_option maxHeartbeats 0 in
lemma Xo:a8 dx ni pS ek rD rC 10 [63,ec] Kq uv=true:=by decide +kernel
abbrev vw:=G (G (E a7))
lemma nV:Z dx uv 10 [63,ec]:=c8 (c6 xl (E (I (I e6)))) (F (a4 (N vw) R4) (F (a5 3069 p7) (F (a4 (N vw) R7) (F (a4 (N vw) R8) (F (a4 (N vw) A4) (F (a5 3069 A5) (F (a5 3069 p8) (F (a5 3069 F5) (F (a5 3069 p9) (F (a4 (N vw) K6) (F (a4 (N vw) C2) (F (a4 (N vw) S0) (F (a4 (N vw) S1) (F (a4 (N vw) K5) (F (a4 (N vw) F3) (F (a4 (N vw) Bd) (F (a4 (O vw) As) (F (a4 (O vw) Ak) (F (a4 (O vw) D9) a6))))))))))))))))))) Xo
set_option maxHeartbeats 0 in
lemma Xp:a8 dx ni pS ek em ta 10 [63,4032,ec] Kr tO=true:=by decide +kernel
lemma nW:Z dx tO 10 [63,4032,ec]:=c8 (c6 xl (H (I (I e6)))) (F R4 (F (a5 3071 p7) (F R7 (F R8 (F A4 (F (a5 3071 A5) (F (a5 3071 p8) (F (a5 3071 F5) (F (a5 3071 p9) (F K6 (F C2 (F S0 (F S1 (F K5 (F F3 (F Bd a6)))))))))))))))) Xp
lemma nE:Z dx tO 10 [63,ec]:=d4 4032 (N (E xg)) nV (d0 (O (E xg)) nW)
lemma pD:Z dx tO 10 [ec]:=d4 63 (N (H xg)) nD (d0 (O (H xg)) nE)
abbrev vY:=E (E a7)
lemma pE:Z dx tO 10 []:=d4 ec (N (I vY)) pC (d0 (O (I vY)) pD)
lemma v6:U dx tO 10:=k7 pE
lemma pF:Z b8 uC 14 uC:=g5 g2 g6 (N (G vY)) (a4 (O (G vY)) v6)
lemma X2:c9 tE 6:=v9 (O (H (G i8))) (F R5 a6) (N (I p6))
lemma Li:c9 nd 6:=d5 (Y (N (E vY)) (b9 X2))
lemma D6:c9 nf 6:=d5 (Y (O (E vY)) (b9 Li))
lemma D7:U oy tP 6:=Y (N (H vY)) R0
lemma D8:U oz tP 4:=Y (O (H vY)) x6
abbrev wH:=H (E a7)
lemma Yc:U it tP 6:=Y (N (I wH)) F2
lemma I6:U iq tP 8:=e1 (N (I (E i8))) (F D7 (F D8 (F D9 (F Yc a6)))) (N (O (I p6)))
lemma O4:U jf tL 8:=Y (O (I wH)) I6
lemma I7:U ff ub 7:=e1 (O (I (E i8))) a6 (O (O (I p6)))
lemma B6:U ll tU 7:=Y (N (G wH)) I7
lemma I8:U qe tU 7:=Y (O (G wH)) B6
lemma Yd:U 15036055566 uh 7:=Y (N (E wH)) I8
abbrev xm:=G (I c5)
lemma Ye:Z eg uh 9 []:=c8 (c6 xm (I (G (I e6)))) (F Yd a6) (I (G p6))
lemma Lj:U ou uc 7:=Y (O (E wH)) I8
lemma Yf:Z eg uc 9 [bL]:=c8 (c6 xm (G (G (I e6)))) (F Lj a6) (G (G p6))
lemma Lk:U ou uq 7:=Y (N (H wH)) I8
lemma Yg:Z eg uq 9 [bL,dp]:=c8 (c6 xm (E (G (I e6)))) (F Lk a6) (E (G p6))
lemma Yh:U sE uw 8:=e1 (N (G (E i8))) (F Lm a6) (H (G p6))
lemma Yi:U 7518028231 ui 8:=Y (O (H wH)) Yh
lemma Yj:Z eg ui 9 vp:=c8 (c6 xm (H (G (I e6)))) (F Yi a6) (I (E p6))
abbrev vO:=I (H a7)
lemma O5:U tB tI 4:=Y (N (I vO)) x6
lemma X3:U rx tI 4:=Y (O (I vO)) Ax
lemma Yk:U 6444023814 tI 4:=Y (N (G vO)) O5
set_option maxHeartbeats 0 in
lemma Wb:a8 eg qq pU fv eh 0x922924 9 [dn,dq,bL,dp] Eb tI=true:=by decide +kernel
lemma Yl:Z eg tI 9 [dn,dq,bL,dp]:=c8 (c6 xm (I (E (I e6)))) (F X3 (F O5 (F F2 (F Yk a6)))) Wb
lemma Ym:Z eg tI 9 vp:=d4 dq (O (G vO)) Yj (d0 (N (E vO)) Yl)
lemma Yn:Z eg tI 9 [bL,dp]:=d4 dn (O (E vO)) Yg (d0 (N (H vO)) Ym)
abbrev vS:=G (H a7)
lemma Yo:Z eg tI 9 [bL]:=d4 dp (O (H vO)) Yf (d0 (N (I vS)) Yn)
lemma Yp:Z eg tI 9 []:=d4 bL (O (I vS)) Ye (d0 (N (G vS)) Yo)
lemma I9:U eg tI 9:=k7 Yp
lemma X4:U qv tM 9:=Y (O (G vS)) I9
lemma Ln:U qv tL 9:=Y (N (E vS)) X4
lemma Yq:U 2396736 tL 4:=Y (O (E vS)) O5
lemma Yr:U 3194892 tL 4:=Y (N (H vS)) O5
lemma X5:U rh tL 4:=Y (O (H vS)) x6
abbrev wI:=E (H a7)
lemma Ys:U 10740039690 tL 4:=Y (N (I wI)) X5
lemma Yt:U 9666072576 tL 4:=Y (O (I wI)) X5
lemma Yu:U 13962104832 tL 6:=Y (N (G wI)) R0
lemma Yv:U 13962105664 tL 8:=Y (O (G wI)) I6
lemma Yw:U lk uB 7:=Y (N (E wI)) B6
lemma Yx:Z fp uB 8 []:=c8 (c6 (E (I c5)) (G (E (I e6)))) (F Yw a6) (G (E p6))
lemma Yy:U lk uC 7:=Y (O (E wI)) B6
lemma Yz:Z fp uC 8 [dp]:=c8 (c6 (E (I c5)) (E (E (I e6)))) (F Yy a6) (E (E p6))
lemma Za:U 18258067473 tR 4:=Y (N (H wI)) L3
lemma Lo:U li tR 6:=Y (O (H wI)) K7
abbrev vZ:=H (H a7)
lemma Zb:U ik tR 6:=Y (N (I vZ)) K8
set_option maxHeartbeats 0 in
lemma Wc:a8 fp s7 rN er fm sM 8 vs Ee tR=true:=by decide +kernel
lemma Zc:Z fp tR 8 vs:=c8 (c6 (E (I c5)) (H (E (I e6)))) (F Za (F Lo (F Zb a6))) Wc
lemma Zd:Z fp tR 8 [dp]:=d4 bR (O (I vZ)) Yz (d0 (N (G vZ)) Zc)
lemma Ze:Z fp tR 8 []:=d4 dp (O (G vZ)) Yx (d0 (N (E vZ)) Zd)
lemma X6:U fp tR 8:=k7 Ze
lemma Zf:U 7079643 tL 8:=Y (O (E vZ)) X6
lemma Zg:U 16110120960 tL 8:=Y (N (H vZ)) Zf
lemma Zh:U eg tL 9:=Y (O (H vZ)) I9
set_option maxHeartbeats 0 in
lemma Wd:a8 oq 5370830914 10739291021 td mo tx 11 [] Ef tL=true:=by decide +kernel
lemma O6:U oq tL 11:=e1 (O (G (E i8))) (F (a5 4087 D6) (F O4 (F Ln (F Ll (F Yq (F Yr (F X5 (F Ys (F Yt (F Yu (F R0 (F Yv (F Zg (F Zh a6)))))))))))))) Wd
abbrev wJ:=I (I a9)
lemma O7:U pG tS 11:=Y (N (I wJ)) O6
lemma Zi:Z b8 uB 14 uB:=g5 g2 g6 (O (I wJ)) (a4 (N (G wJ)) O7)
lemma O8:U dx tY 10:=Y (O (G wJ)) v6
lemma Zj:Z b8 (B 3807) 14 (B 3807):=g5 g2 g6 (N (E wJ)) (a4 (O (E wJ)) O8)
lemma B7:U dx tQ 10:=Y (N (H wJ)) v6
abbrev wK:=G (I a9)
lemma Zk:Z b8 uz 14 uz:=g5 g2 g6 (O (H wJ)) (a4 (N (I wK)) B7)
lemma Lp:U mh tQ 11:=e1 (N (E (E i8))) (F B7 a6) (H (E p6))
lemma Lq:U sy tR 11:=Y (O (I wK)) Lp
lemma Zl:Z b8 (B 3999) 14 (B 3999):=g5 g2 g6 (N (G wK)) (a4 (O (G wK)) Lq)
lemma Zm:Z b8 tR 14 tR:=g5 g2 g6 (N (E wK)) Lq
lemma X7:U jc tL 6:=Y (O (E wK)) R9
lemma X8:U lg tI 6:=Y (N (H wK)) X7
lemma E0:U gy tJ 6:=Y (O (H wK)) X8
abbrev vT:=E (I a9)
abbrev xn:=N (I vT)
lemma Lr:U qQ tX 8:=e1 (O (E (E i8))) (F (a4 xn Ay) (F (a5 2039 x5) a6)) (I (H p6))
lemma Zn:U 57797512512 ud 8:=Y (O (I vT)) Lr
lemma Ls:U qR tJ 5:=e1 (N (H (E i8))) a6 (G (H p6))
lemma O9:U rk tQ 5:=Y (N (G vT)) Ls
lemma P0:U sK tK 5:=Y (O (G vT)) O9
lemma X9:U gl tK 7:=e1 (O (H (E i8))) (F P0 a6) (E (H p6))
lemma Zo:U 15974460 tK 7:=Y (N (E vT)) X9
lemma Y0:U pu tJ 7:=e1 (N (I (H i8))) (F Ls a6) (H (H p6))
lemma P1:U pv tJ 7:=Y (O (E vT)) Y0
lemma Y1:U nj tK 7:=Y (N (H vT)) P1
lemma Lt:U 14945913 tK 7:=Y (O (H vT)) Y1
abbrev wL:=H (I a9)
lemma Zp:U rf tK 7:=Y (N (I wL)) X9
lemma Zq:U 783998976 tK 7:=Y (O (I wL)) Y0
lemma P2:U tD tK 7:=Y (N (G wL)) Zq
lemma Lu:U tj tK 5:=Y (O (G wL)) O9
lemma Y2:U tA tK 5:=Y (N (E wL)) Lu
lemma Lv:U s9 tK 8:=e1 (O (I (H i8))) (F P0 (F P2 (F Y2 a6))) (N (I r3))
lemma Lw:U s2 tK 10:=e1 (N (G (H i8))) (F Zo (F Y1 (F Lt (F Zp a6)))) (N (O (I r3)))
lemma Lx:U tn tK 10:=Y (O (E wL)) Lw
lemma Y3:U ot tS 6:=Y (N (H wL)) R4
lemma J0:c9 ic 5:=d5 (Y (O (H wL)) (b9 R3))
abbrev wc:=H (I c5)
lemma Zr:Z fb tS 8 []:=c8 (c6 (N wc) (I (H (I e6)))) (F Y3 (F (a5 3583 J0) a6)) (O (O (I r3)))
lemma P3:U jb tL 7:=e1 (O (G (H i8))) (F X7 a6) (N (G r3))
abbrev wd:=I (G a9)
lemma Zs:U mj tO 7:=Y (N (I wd)) P3
lemma Zt:Z fb tO 8 [dp]:=c8 (c6 (N wc) (G (H (I e6)))) (F Zs a6) (N (O (G r3)))
lemma P4:c9 ot 5:=d5 (Y (O (I wd)) (b9 A3))
lemma Ly:c9 gh 5:=d5 (Y (N (G wd)) (b9 L2))
lemma z7:c9 jd 5:=d5 (Y (O (G wd)) (b9 F4))
lemma Y4:c9 mj 6:=d5 (Y (N (E wd)) (b9 D6))
lemma Y5:U tC tS 4:=Y (O (E wd)) s1
lemma Y6:U pH tM 7:=e1 (N (E (H i8))) a6 (O (O (G r3)))
lemma Zu:Z fb tM 8 vs:=c8 (c6 (N wc) (E (H (I e6)))) (F (a5 4031 P4) (F (a5 4031 Ly) (F (a5 4031 z7) (F (a5 4031 J0) (F (a5 4031 Y4) (F Aw (F Y6 a6))))))) (N (E r3))
set_option maxHeartbeats 0 in
lemma We:a8 fb rv qV iv eu 0x218a28a2 8 [dn,dp,bR] Es a3=true:=by decide +kernel
lemma Zv:Z fb a3 8 [dn,dp,bR]:=c8 (c6 (N wc) (H (H (I e6)))) (F (b9 P4) (F (b9 Ly) (F (b9 z7) (F (b9 J0) (F (b9 Y4) a6))))) We
lemma Zw:Z fb a3 8 vs:=d4 dn (N (H wd)) Zu (d0 (O (H wd)) Zv)
abbrev vU:=G (G a9)
lemma Zx:Z fb a3 8 [dp]:=d4 bR (N (I vU)) Zt (d0 (N (G vZ)) Zw)
lemma Zy:Z fb a3 8 []:=d4 dp (O (I vU)) Zr (d0 (N (E vZ)) Zx)
lemma P5:c9 fb 8:=d5 (k7 Zy)
lemma Y7:c9 rd 8:=d5 (Y (N (G vU)) (b9 P5))
lemma Y8:c9 rc 8:=d5 (Y (O (G vU)) (b9 Y7))
lemma J1:c9 oc 5:=d5 (Y (N (E vU)) (b9 t4))
lemma Zz:c9 jb 6:=d5 (Y (O (E vU)) (b9 X2))
lemma aA:c9 48318566445 6:=d5 (Y (N (H vU)) (b9 Zz))
lemma Lz:c9 oa 6:=d5 (Y (O (H vU)) (b9 aA))
abbrev xe:=E (G a9)
lemma Y9:c9 qI 6:=d5 (Y (N (I xe)) (b9 Lz))
lemma v2:c9 fq 7:=d5 (Y (O (I xe)) (b9 p7))
lemma J2:c9 ma 8:=v9 (O (E (H i8))) (F J1 (F t4 (F Y9 (F v2 a6)))) (N (O (E r3)))
lemma E1:c9 ep 8:=d5 (Y (N (G xe)) (b9 J2))
lemma P6:U pT tQ 4:=Y (O (G xe)) x6
lemma P7:U rl tQ 4:=Y (N (E xe)) Y5
lemma Z0:U rF tQ 4:=Y (O (E xe)) x6
abbrev vy:=N (H (E (G a9)))
lemma Ma:U qT tV 8:=e1 (N (H (H i8))) (F (a4 vy Z0) a6) (O (O (E r3)))
lemma aB:U 32723435550 tV 8:=Y (O (H xe)) Ma
lemma aC:U sn tV 11:=e1 (O (H (H i8))) (F (a5 3951 Y8) (F (a5 3951 E1) (F (a4 vy P6) (F (a4 vy P7) (F (a4 vy O9) (F aB (F Ma (F (a5 3951 L2) a6)))))))) (I (H r3))
lemma aD:Z el tV 12 []:=c8 (c6 (O wc) (I (I (G e6)))) (F aC a6) (G (H r3))
abbrev vQ:=H (G a9)
lemma aE:U ff uu 7:=Y (N (I vQ)) B6
lemma aG:Z el uu 12 [dq]:=c8 (c6 (O wc) (G (I (G e6)))) (F aE a6) (E (H r3))
lemma aH:U ff uj 7:=Y (O (I vQ)) B6
lemma aI:Z el uj 12 [dq,dp]:=c8 (c6 (O wc) (E (I (G e6)))) (F aH a6) (H (H r3))
lemma Mb:U og tK 6:=Y (N (G vQ)) A4
lemma E2:c9 mf 5:=d5 (Y (O (G vQ)) (b9 A3))
lemma aJ:U 64440238140 tK 7:=Y (N (E vQ)) Y6
lemma Mc:U pd tL 4:=Y (O (E vQ)) K9
abbrev xh:=N (H vQ)
lemma Md:U qN tX 8:=e1 (N (I (I i9))) (F (a4 xh X7) (F (a4 xh K9) (F (a4 xn Ay) (F (a4 xh Mc) a6)))) (I (I n7))
lemma aK:U pM ua 8:=Y (O (H vQ)) Md
abbrev xo:=I (G c5)
lemma aL:Z ew ua 9 []:=c8 (c6 xo (H (I (G e6)))) (F aK a6) (G (I n7))
lemma aM:Z ew tW 9 [bL]:=c8 (c6 xo (I (G (G e6)))) (F Bg a6) (E (I n7))
abbrev wi:=I (E a9)
lemma u6:U gu tJ 4:=Y (N (I wi)) F7
abbrev vz:=O (I (I (E a9)))
lemma aO:U sc ua 8:=e1 (O (I (I i9))) (F (a4 vz u6) (F (a5 3835 x5) a6)) (H (I n7))
lemma Me:U ir uf 8:=Y (N (G wi)) aO
lemma aP:Z ew uf 9 [bL,bR]:=c8 (c6 xo (G (G (G e6)))) (F Me a6) (I (G n7))
lemma B8:U nz tJ 6:=Y (O (G wi)) X8
lemma Mf:U jf tJ 7:=Y (N (E wi)) Y6
lemma aQ:U iq tJ 7:=Y (O (E wi)) Mf
set_option maxHeartbeats 0 in
lemma Wf:a8 ew qu pR ln 2080 2146 9 vg Fe tJ=true:=by decide +kernel
lemma aR:Z ew tJ 9 vg:=c8 (c6 xo (E (G (G e6)))) (F B8 (F aQ a6)) Wf
lemma aS:Z ew tJ 9 [bL,bR]:=d4 dq (N (H wi)) aP (d0 (O (H wi)) aR)
abbrev vF:=G (E a9)
abbrev xp:=N (I vF)
lemma aT:Z ew tJ 9 [bL]:=d4 bR xp aM (d0 (O (I vF)) aS)
lemma aU:Z ew tJ 9 []:=d4 bL (N (G vF)) aL (d0 (N (G vS)) aT)
lemma aV:U ew tJ 9:=k7 aU
lemma Mg:U rM tK 9:=Y (O (G vF)) aV
lemma aW:U rL tK 10:=e1 (N (G (I i9))) (F Mb (F Lt (F aJ (F Mg a6)))) (G (G n7))
lemma Z1:U qL tK 10:=Y (N (E vF)) aW
abbrev xi:=O (E vF)
lemma aX:Z el ud 12 vl:=c8 (c6 (O wc) (H (G (G e6)))) (F (a4 xi Z1) a6) (E (G n7))
lemma aY:U rY tN 6:=e1 (O (G (I i9))) (F g9 a6) (H (G n7))
lemma Mh:U qG tT 8:=e1 (N (E (I i9))) (F (a5 3055 t4) a6) (I (E n7))
lemma aZ:U 55629840435 tT 8:=Y (N (H vF)) Mh
lemma J3:c9 oe 5:=d5 (Y (O (H vF)) (b9 L2))
abbrev vV:=E (E a9)
lemma J5:c9 oh 5:=d5 (Y (N (I vV)) (b9 E2))
lemma Mi:c9 rE 6:=v9 (O (E (I i9))) (F F6 a6) (G (E n7))
abbrev wt:=G (G c5)
lemma bA:Z ft tJ 8 []:=c8 (c6 (N wt) (I (E (G e6)))) (F (a5 4091 J3) (F (a5 4091 J4) (F (a5 4091 J5) (F (a5 4091 x5) (F (a5 4091 C1) (F (a5 4091 D6) (F Y0 a6))))))) (E (E n7))
lemma Nn:U fk tM 6:=Y (O (I vV)) R9
lemma Ol:U ig tQ 6:=Y (N (G vV)) Nn
lemma nN:Z ft tQ 8 [ec]:=c8 (c6 (N wt) (G (E (G e6)))) (F (a5 3967 J3) (F (a5 3967 J4) (F (a5 3967 J5) (F (a5 3967 x5) (F Ol (F (a5 3967 D6) a6)))))) (H (E n7))
set_option maxHeartbeats 0 in
lemma Xl:a8 ft sR sk ek gj 0x8628a28a2 8 [ec,dq] Kk a3=true:=by decide +kernel
lemma nO:Z ft a3 8 [ec,dq]:=c8 (c6 (N wt) (E (E (G e6)))) (F (b9 J3) (F (b9 J4) (F (b9 J5) (F (b9 x5) (F (b9 C1) (F (b9 D6) a6)))))) Xl
lemma bB:Z ft a3 8 [ec]:=d4 dq (O (G vV)) nN (d0 (N (E vV)) nO)
lemma bC:Z ft a3 8 []:=d4 ec (O (E vV)) bA (d0 (O (I vY)) bB)
lemma Mj:c9 ft 8:=d5 (k7 bC)
lemma Z2:c9 qP 8:=d5 (Y (N (H vV)) (b9 Mj))
lemma Mk:U rR tN 6:=Y (O (H vV)) aY
lemma Ml:U qF tN 9:=e1 (N (H (I i9))) (F (a5 4079 Z2) (F Mk (F (a5 4079 Y9) a6))) (I (H n7))
set_option maxHeartbeats 0 in
lemma Wg:a8 rO 5947678770 54045511685 dw ri 0x8628a29658a4 11 [] Fm tT=true:=by decide +kernel
abbrev wM:=H (E a9)
lemma bD:U rO tT 11:=e1 (O (H (I i9))) (F (a5 3055 Y9) (F (a5 3055 J2) (F (a5 3055 t4) (F (a5 3055 J1) (F (a5 3055 E1) (F aZ (F Mh (F (a4 (N (I wM)) Ml) a6)))))))) Wg
lemma bE:Z el tT 12 vc:=c8 (c6 (O wc) (H (E (G e6)))) (F bD a6) (G (H n7))
lemma bF:Z el tU 12 uW:=c8 (c6 (O wc) (I (H (G e6)))) (F B6 a6) (E (H n7))
lemma Z3:U pd tJ 4:=Y (O (I wM)) K9
lemma Z4:c9 qK 5:=d5 (Y (N (G wM)) (b9 t4))
lemma Z5:U pm tJ 9:=e1 (N (I (G i9))) (F Z3 (F (a5 4091 Z4) (F (a5 4091 E2) (F (a5 4091 F4) (F (a5 4091 p9) a6))))) (H (H n7))
lemma Z6:U qD tN 9:=Y (O (G wM)) Z5
lemma bG:U 3461965 tM 6:=e1 (O (I (G i9))) a6 (I (I n8))
lemma bH:U 30541874944 tO 6:=Y (N (E wM)) bG
lemma Mm:c9 sx 6:=d5 (Y (O (E wM)) (b9 X2))
lemma bI:c9 22900987200 6:=d5 (Y (N (H wM)) (b9 Mm))
lemma Mn:c9 sv 8:=d5 (Y (O (H wM)) (b9 P5))
lemma bJ:U su tO 9:=e1 (N (G (G i9))) (F bH (F (a5 3071 bI) (F (a5 3071 Mn) a6))) (G (I n8))
abbrev wu:=I (H a9)
lemma Mo:U tp tN 9:=Y (N (I wu)) bJ
lemma Mp:U so tN 9:=Y (O (I wu)) Mo
lemma Z7:c9 rI 5:=d5 (Y (N (G wu)) (b9 t5))
lemma bK:U 67628433470 tN 9:=Y (O (G wu)) Z6
lemma bM:c9 kl 8:=d5 (Y (N (E wu)) (b9 E1))
set_option maxHeartbeats 0 in
lemma Wh:a8 el nh lz eb ex 0x229a38e58e68a2 12 [dn,dq,bL,dp,bR,aN] Fs tN=true:=by decide +kernel
lemma bN:Z el tN 12 [dn,dq,bL,dp,bR,aN]:=c8 (c6 (O wc) (G (H (G e6)))) (F Z6 (F Mp (F (a5 4079 J1) (F (a5 4079 Z2) (F Mk (F (a5 4079 J2) (F (a5 4079 E1) (F (a5 4079 Z7) (F bK a6))))))))) Wh
lemma bO:Z el tN 12 uW:=d4 dn (O (E wu)) bF (d0 (N (H wu)) bN)
abbrev we:=G (H a9)
lemma bP:Z el tN 12 vc:=d4 bR (O (H wu)) bE (d0 (N (I we)) bO)
lemma bQ:Z el tN 12 vl:=d4 aN (O (I we)) aX (d0 (N (G we)) bP)
lemma bS:Z el tN 12 [dq,dp]:=d4 bL (O (G we)) aI (d0 (N (E we)) bQ)
lemma bT:Z el tN 12 [dq]:=d4 dp (O (E we)) aG (d0 (N (H we)) bS)
abbrev wf:=E (H a9)
lemma bU:Z el tN 12 []:=d4 dq (O (H we)) aD (d0 (N (I wf)) bT)
lemma Mq:U el tN 12:=k7 bU
lemma J6:U gl um 8:=e1 (O (G (G i9))) (F (a4 (O (I wf)) Bi) a6) (E (I n8))
lemma Mr:U rf tX 8:=Y (N (G wf)) J6
lemma bV:U 988286592 ud 8:=Y (O (G wf)) Mr
lemma Ms:U tm tN 4:=Y (N (E wf)) F7
lemma bW:U tk ud 7:=e1 (N (E (G i9))) (F (a4 (O (E wf)) Ms) (F (a4 (O (E wf)) F7) a6)) (H (I n8))
lemma bX:U 906194304 tK 7:=Y (N (H wf)) P2
lemma bY:U ti ud 8:=e1 (O (E (G i9))) (F (a4 xi bX) a6) (I (G n8))
lemma bZ:U 654473664 tK 7:=Y (O (H wf)) P2
lemma cA:U th ud 10:=e1 (N (H (G i9))) (F (a4 xi Lu) (F bW (F bY (F (a4 xi bZ) a6)))) (G (G n8))
abbrev Do:=k5 b8 fo Fx ud
noncomputable abbrev Vt:=B3 b8 fo gc dh eu
abbrev Xy:List h7:=[⟨0,Nat.sub 0x239618e5 (f1 Do),Do⟩]
lemma Wi:Xy.all (Vt 14)=true:=by decide +kernel
lemma cB:Z b8 ud 14 ud:=F9 (c6 (O wt) (E (H (G e6)))) (F Zn (F (a4 xi Lx) (F (a4 (O (E wf)) Mq) (F bV (F cA a6))))) Wi
abbrev wv:=H (H a9)
lemma Z8:U ow tT 7:=Y (N (I wv)) B6
lemma Z9:U qX tT 7:=Y (O (I wv)) Z8
lemma Aa:U qZ tO 7:=Y (N (G wv)) P3
lemma J7:c9 ol 5:=d5 (Y (O (G wv)) (b9 F6))
set_option maxHeartbeats 0 in
lemma Wj:a8 ip 5402264658 19679674757 ds eh 0x922862 10 [] Fy tT=true:=by decide +kernel
lemma Mt:U ip tT 10:=e1 (O (H (G i9))) (F Z9 (F S2 (F (a4 (N (E wv)) Aa) (F (a5 3055 J7) a6)))) Wj
lemma cC:Z b8 tT 14 tT:=g5 g2 g6 (O (E wv)) Mt
lemma cD:U pI uc 7:=Y (N (H wv)) Z9
lemma cE:U lk uc 7:=Y (O (H wv)) Z9
abbrev wN:=I (I b6)
lemma cF:U sL uc 7:=Y (N (I wN)) Z8
set_option maxHeartbeats 0 in
lemma Wk:a8 oj 5370822672 25775411213 fv eh 0x8a28a3 10 [] Fz uc=true:=by decide +kernel
lemma cG:U oj uc 10:=e1 (N (I (E i9))) (F (a4 (O (I wN)) K8) (F cD (F cE (F cF a6)))) Wk
lemma Mu:U sw uu 10:=Y (N (G wN)) cG
lemma cH:Z b8 uu 14 uu:=g5 g2 g6 (O (G wN)) Mu
lemma cI:U gg uj 10:=Y (N (E wN)) Mt
lemma cJ:Z b8 uj 14 uj:=g5 g2 g6 (O (E wN)) cI
lemma cK:U ff uz 7:=Y (N (H wN)) I7
abbrev xq:=E (G c5)
lemma cL:Z eo uz 9 []:=c8 (c6 xq (H (H (G e6)))) (F cK a6) (E (G n8))
lemma Ab:U rG tQ 4:=Y (O (H wN)) x6
abbrev wj:=G (I b6)
lemma Ac:U rH tQ 4:=Y (N (I wj)) x6
lemma Mv:U tv tN 4:=Y (O (I wj)) g9
lemma Mw:U ts tN 4:=Y (N (G wj)) g9
lemma Ad:U qY tQ 4:=Y (O (G wj)) s1
set_option maxHeartbeats 0 in
lemma Wl:a8 eo qt pL mt ex 0x24924924924924 9 [dm] Gb tV=true:=by decide +kernel
lemma cM:Z eo tV 9 [dm]:=c8 (c6 xq (I (I (E e6)))) (F (a4 vy Z0) (F (a4 vy Ab) (F (a4 vy Ac) (F (a4 vy P6) (F (a4 (N (E wj)) Mv) (F (a4 vy P7) (F (a4 (N (E wj)) g9) (F (a4 (N (E wj)) Mw) (F (a4 vy Ad) a6))))))))) Wl
lemma cN:U ff uy 7:=Y (O (E wj)) I7
lemma cO:Z eo uy 9 [fz,dm]:=c8 (c6 xq (G (I (E e6)))) (F cN a6) (H (G n8))
lemma cP:U ow ug 7:=Y (N (H wj)) I7
lemma cQ:Z eo ug 9 vj:=c8 (c6 xq (E (I (E e6)))) (F cP a6) (I (E n8))
set_option maxHeartbeats 0 in
lemma Wm:a8 eo qt pL mt gj 0x924924924 9 [4032,dr,fz,dm] Ge tQ=true:=by decide +kernel
lemma cR:Z eo tQ 9 [4032,dr,fz,dm]:=c8 (c6 xq (H (I (E e6)))) (F Z0 (F Ab (F Ac (F P6 (F P7 (F Ad a6)))))) Wm
abbrev ww:=E (I b6)
lemma cS:Z eo tQ 9 vj:=d4 4032 (O (H wj)) cQ (d0 (N (I ww)) cR)
lemma cT:Z eo tQ 9 [fz,dm]:=d4 dr (O (I ww)) cO (d0 (N (G ww)) cS)
lemma cU:Z eo tQ 9 [dm]:=d4 fz (O (G ww)) cM (d0 (N (E ww)) cT)
lemma cV:Z eo tQ 9 []:=d4 dm (O (E ww)) cL (d0 (N (H ww)) cU)
lemma Mx:U eo tQ 9:=k7 cV
lemma My:U ia tV 7:=Y (O (H ww)) P8
abbrev wO:=H (I b6)
lemma cW:U 187432960 tQ 4:=Y (N (I wO)) Y5
set_option maxHeartbeats 0 in
lemma Wn:a8 sp 5404361792 28409856896 fl ex 0x268e69a39a69a1 11 [] Gf tV=true:=by decide +kernel
lemma cX:U sp tV 11:=e1 (O (I (E i9))) (F (a4 vy Mx) (F (a4 vy Ad) (F (a4 vy P6) (F (a4 vy P7) (F P8 (F (a4 vy Ab) (F (a4 vy Ac) (F My (F (a4 vy cW) a6))))))))) Wn
lemma cY:Z b8 tV 14 tV:=g5 g2 g6 (O (I wO)) cX
lemma cZ:U pI ub 7:=Y (N (G wO)) Z8
lemma dA:U sL ub 7:=Y (O (G wO)) I7
lemma Mz:U lf ub 10:=e1 (N (G (E i9))) (F Ps (F cZ (F dA a6))) (G (E n8))
lemma dB:U pt tU 10:=Y (N (E wO)) Mz
lemma dC:Z b8 tU 14 tU:=g5 g2 g6 (O (E wO)) dB
lemma Na:c9 fj 8:=d5 (Y (N (H wO)) (b9 E1))
lemma Nb:c9 il 8:=d5 (Y (O (H wO)) (b9 Na))
abbrev wP:=I (G b6)
lemma Nc:c9 rZ 8:=d5 (Y (N (I wP)) (b9 Nb))
lemma dD:U 25081939392 tN 8:=Y (O (I wP)) X6
abbrev vE:=N (H (G c5))
lemma dE:Z dt um 9 []:=c8 (c6 vE (I (G (E e6)))) (F J6 a6) (E (E n8))
lemma dF:Z dt uc 9 [aN]:=c8 (c6 vE (G (G (E e6)))) (F Lj a6) (H (E n8))
lemma dG:Z dt uq 9 [dp,aN]:=c8 (c6 vE (E (G (E e6)))) (F Lk a6) (I (H n8))
lemma dH:U oi ui 8:=Y (N (G wP)) Lr
lemma dI:Z dt ui 9 vn:=c8 (c6 vE (H (G (E e6)))) (F dH a6) (G (H n8))
lemma Ae:c9 li 5:=d5 (Y (O (G wP)) (b9 E2))
set_option maxHeartbeats 0 in
lemma Wo:a8 dt gm fs ds eh 0x8a48e4 9 [dn,dq,dp,aN] Gl tI=true:=by decide +kernel
lemma dJ:Z dt tI 9 [dn,dq,dp,aN]:=c8 (c6 vE (I (E (E e6)))) (F X3 (F (a5 4094 Ae) (F Bi (F Nd a6)))) Wo
lemma dK:Z dt tI 9 vn:=d4 dq (O (G vO)) dI (d0 (N (E wP)) dJ)
lemma dL:Z dt tI 9 [dp,aN]:=d4 dn (O (E vO)) dG (d0 (O (E wP)) dK)
lemma dM:Z dt tI 9 [aN]:=d4 dp (O (H vO)) dF (d0 (N (H wP)) dL)
abbrev vA:=G (G b6)
lemma dN:Z dt tI 9 []:=d4 aN (O (H wP)) dE (d0 (N (I vA)) dM)
lemma E3:U dt tI 9:=k7 dN
lemma dO:U pt tN 9:=Y (O (I vA)) E3
abbrev xf:=O (H (G c5))
lemma dP:Z ey uj 9 []:=c8 (c6 xf (G (E (E e6)))) (F Pw a6) (E (H n8))
lemma x0:U fk tJ 6:=Y (N (G vA)) E0
lemma Nf:U gr ua 7:=e1 (O (G (E i9))) (F (a4 vz u6) a6) (H (H n8))
abbrev xr:=I (E c5)
lemma dQ:Z en ua 8 []:=c8 (c6 xr (E (E (E e6)))) (F (a4 vz u6) (F (a4 vz E0) (F (a4 vz x0) (F Nf a6)))) (I (I n9))
lemma Ar:U gr ue 7:=Y (O (G vA)) Nf
abbrev vL:=N (E vA)
lemma nP:Z en ue 8 [bL]:=c8 (c6 xr (H (E (E e6)))) (F (a4 vL u6) (F (a4 vL E0) (F (a4 vL x0) (F Ar a6)))) (G (I n9))
lemma Xm:a8 en qr py er fm sM 8 uR Km tJ=true:=by decide +kernel
lemma nQ:Z en tJ 8 uR:=c8 (c6 xr (I (H (E e6)))) (F u6 (F E0 (F x0 a6))) Xm
lemma dR:Z en tJ 8 [bL]:=d4 aN (O (E vA)) nP (d0 (N (H vA)) nQ)
lemma dS:Z en tJ 8 []:=d4 bL (N (G vF)) dQ (d0 (N (G vS)) dR)
lemma z8:U en tJ 8:=k7 dS
lemma Ng:U gq tK 8:=Y (O (H vA)) z8
abbrev wk:=E (G b6)
lemma P9:U lj tK 8:=Y (N (I wk)) Ng
lemma dT:U 40349358400 tK 8:=Y (O (I wk)) P9
lemma dU:Z ey ud 9 [bL]:=c8 (c6 xf (G (H (E e6)))) (F (a4 xi dT) a6) (E (I n9))
lemma dV:Z ey tU 9 uR:=c8 (c6 xf (E (H (E e6)))) (F R2 a6) (H (I n9))
lemma dW:Z ey tV 9 uF:=c8 (c6 xf (H (H (E e6)))) (F P8 a6) (I (G n9))
lemma dX:U en tQ 7:=e1 (c6 xr (I (I (H e6)))) (F (a5 3967 Ba) a6) (G (G n9))
lemma Af:U gq tL 7:=Y (N (G wk)) dX
set_option maxHeartbeats 0 in
lemma Wp:a8 ey qo px ds eh 0x8a48e4 9 [dn,dq,bL,aN] Gt tN=true:=by decide +kernel
lemma dY:Z ey tN 9 [dn,dq,bL,aN]:=c8 (c6 xf (G (I (H e6)))) (F F7 (F (a5 4079 L2) (F Be (F Bf a6)))) Wp
lemma dZ:Z ey tN 9 uF:=d4 dq (O (H we)) dW (d0 (O (G wk)) dY)
lemma eA:Z ey tN 9 uR:=d4 dn (O (E wu)) dV (d0 (N (E wk)) dZ)
lemma eB:Z ey tN 9 [bL]:=d4 aN (O (I we)) dU (d0 (N (H vA)) eA)
lemma eC:Z ey tN 9 []:=d4 bL (O (G we)) dP (d0 (N (G vS)) eB)
lemma Nh:U ey tN 9:=k7 eC
lemma eD:U eo tO 9:=Y (O (E wk)) Mx
lemma Ni:U eo tN 9:=Y (N (H wk)) eD
lemma eE:U sq tN 10:=e1 (N (E (E i9))) (F Ni a6) (E (G n9))
lemma eF:U sr tN 10:=e1 (O (E (E i9))) (F Ni a6) (H (G n9))
lemma eG:U 54761045184 ue 8:=Y (O (H wk)) Md
abbrev xt:=G (E c5)
lemma eH:Z ei ue 9 []:=c8 (c6 xt (E (I (H e6)))) (F eG a6) (I (E n9))
lemma eI:Z ei tW 9 [aN]:=c8 (c6 xt (H (I (H e6)))) (F Px a6) (G (E n9))
abbrev wx:=H (G b6)
lemma Nj:U fu tM 6:=Y (N (I wx)) R9
lemma Nk:U fd tM 6:=Y (O (I wx)) F2
lemma Nl:U gy tM 6:=Y (N (G wx)) E0
lemma v3:U lv tJ 4:=Y (O (G wx)) Q9
lemma B9:U nj tJ 7:=e1 (N (H (E i9))) (F R1 (F v3 a6)) (E (E n9))
lemma eJ:U pp tM 7:=Y (N (E wx)) B9
lemma Nm:U ei tM 9:=e1 (c6 xt (I (G (H e6)))) (F (a5 4031 p7) (F Nj (F Nk (F Nl (F eJ a6))))) (H (E n9))
lemma eK:Z ei ut 9 [bR,aN]:=I5 [bR,aN] (a4 (O (E wx)) Nm)
lemma eL:U ej uf 7:=Y (N (H wx)) My
lemma eM:Z ei uf 9 vo:=c8 (c6 xt (G (G (H e6)))) (F eL a6) (I (H n9))
lemma v4:U ej tJ 6:=Y (O (H wx)) Bf
set_option maxHeartbeats 0 in
lemma Wq:a8 ei qx po ds fm 0x228a3 9 uN Hb tJ=true:=by decide +kernel
lemma eN:Z ei tJ 9 uN:=c8 (c6 xt (E (G (H e6)))) (F (a5 4091 p9) (F E0 (F v4 a6))) Wq
abbrev wl:=I (E b6)
lemma eO:Z ei tJ 9 vo:=d4 dq (N (H wi)) eM (d0 (N (I wl)) eN)
lemma eP:Z ei tJ 9 [bR,aN]:=d4 dn (O (I wl)) eK (d0 (N (G wl)) eO)
lemma eQ:Z ei tJ 9 [aN]:=d4 bR xp eI (d0 (O (G wl)) eP)
lemma eR:Z ei tJ 9 []:=d4 aN (O (E vA)) eH (d0 (N (I vA)) eQ)
lemma x3:U ei tJ 9:=k7 eR
lemma eS:U 55616474355 tN 9:=Y (N (E wl)) x3
abbrev vW:=E (E c5)
lemma eT:Z dz tK 10 []:=c8 (c6 vW (H (G (H e6)))) (F P9 (F Ng a6)) (G (H n9))
lemma No:U en tM 8:=e1 (c6 xr (I (E (H e6)))) (F Nn (F S4 (F Bb (F Nl a6)))) (E (H n9))
lemma eU:U sh tM 9:=e1 (O (H (E i9))) (F K7 (F (a5 4031 C1) (F Nj (F (a5 4031 J3) (F No a6))))) (H (H n9))
lemma Np:U ee tY 9:=Y (O (E wl)) eU
lemma Nq:U gi tR 4:=Y (N (H wl)) Q9
lemma Ag:c9 qJ 5:=d5 (Y (O (H wl)) (b9 F5))
abbrev wm:=G (E b6)
lemma Nr:U gq tR 8:=Y (N (I wm)) No
lemma eV:U oa tR 7:=Y (O (I wm)) P3
lemma Q0:c9 pn 5:=d5 (Y (N (G wm)) (b9 t4))
lemma eW:U ij tR 9:=e1 (N (I (H i9))) (F Nq (F (a5 4063 Ag) (F Nr (F eV (F (a5 4063 Q0) a6))))) (I (I o2))
lemma eX:U ij tY 9:=Y (O (G wm)) eW
lemma eY:Z dz tY 10 [aN]:=c8 (c6 vW (G (E (H e6)))) (F Np (F eX a6)) (G (I o2))
lemma Ns:U ik tM 6:=Y (N (E wm)) K7
lemma eZ:U sN tY 8:=e1 (O (I (H i9))) (F (a5 3839 Li) (F (a5 3839 L1) (F (a5 3839 D6) a6))) (E (I o2))
lemma Nt:U sB tM 8:=Y (O (E wm)) eZ
lemma fA:Z ee ue 9 []:=c8 (c6 (N (H (E c5))) (E (E (H e6)))) (F (a4 (N (H wm)) P9) a6) (H (I o2))
lemma fB:Z ee ua 9 [aN]:=I5 [aN] (a4 (O (H wm)) Np)
abbrev vR:=E (E b6)
lemma Nu:U fq ut 8:=Y (N (I vR)) S2
lemma fC:Z ee ut 9 uR:=c8 (c6 (N (H (E c5))) (H (E (H e6)))) (F Nu a6) (I (G o2))
lemma Nv:U ee tI 9:=Y (O (I vR)) Nh
lemma Nw:U ee tO 9:=Y (N (G vR)) Nv
lemma fD:Z ee tW 9 uF:=I5 uF (a4 vI Nw)
lemma fE:Z ee tJ 9 vd:=c8 (c6 (N (H (E c5))) (I (H (H e6)))) (F (a5 4091 Ag) (F (a5 4091 R3) (F R1 (F (a5 4091 v2) a6)))) (G (G o2))
lemma fF:Z ee tJ 9 uF:=d4 bR xp fD (d0 (O (G vR)) fE)
lemma fG:Z ee tJ 9 uR:=d4 dn (O (I wl)) fC (d0 (N (E wk)) fF)
lemma fH:Z ee tJ 9 [aN]:=d4 bL (N (G vF)) fB (d0 (N (E vR)) fG)
lemma fI:Z ee tJ 9 []:=d4 aN (O (E vA)) fA (d0 (N (I vA)) fH)
lemma z9:U ee tJ 9:=k7 fI
lemma Nx:U ee tM 9:=Y (O (E vR)) z9
lemma Wr:a8 dz ii gn ed eu 0x228218e4 10 uR Hl uD=true:=by decide +kernel
lemma fJ:Z dz uD 10 uR:=c8 (c6 vW (G (H (H e6)))) (F (a5 4023 x5) (F (a4 (N (H vR)) Ns) (F (a4 (N (H vR)) Nt) (F (a4 (N (H vR)) Nx) (F (a4 (O (H vR)) Af) a6))))) Wr
lemma fK:Z dz tM 10 [dr,bL,aN]:=c8 (c6 vW (E (H (H e6)))) (F (a5 4031 x5) (F Ns (F Nt (F Nx a6)))) (E (G o2))
abbrev wQ:=H (E b6)
lemma fL:Z dz tM 10 uR:=d4 dr (N (I wQ)) fJ (d0 (O (I wQ)) fK)
set_option maxHeartbeats 0 in
lemma Ws:a8 rQ 5905583216 51891929349 ek fm 0x218e3 9 [] Hn tT=true:=by decide +kernel
lemma fM:U rQ tT 9:=e1 (N (G (H i9))) (F (a5 3055 J1) (F (a5 3055 t4) (F (a4 (N (E wv)) Aa) a6))) Ws
lemma fN:U mb ux 9:=Y (N (G wQ)) fM
lemma fO:Z dz ux 10 uF:=c8 (c6 vW (H (H (H e6)))) (F fN a6) (H (G o2))
lemma fP:c9 56922427445 8:=d5 (Y (O (G wQ)) (b9 J2))
lemma Ny:c9 ik 5:=d5 (Y (N (E wQ)) (b9 t4))
lemma fQ:U ij tL 8:=e1 (O (G (H i9))) (F (a5 4087 Lz) (F Af (F (a5 4087 Q0) a6))) (I (E o2))
lemma Ah:c9 mb 8:=d5 (Y (O (E wQ)) (b9 Mj))
lemma Ai:c9 mg 5:=d5 (Y (N (H wQ)) (b9 x5))
set_option maxHeartbeats 0 in
lemma Wt:a8 dz ii gn ed ex 0x24921862923921 10 vd Hq tL=true:=by decide +kernel
lemma fR:Z dz tL 10 vd:=c8 (c6 vW (I (I (I e7)))) (F (a5 4087 fP) (F (a5 4087 Ny) (F (a5 4087 Y4) (F (a5 4087 A5) (F Af (F fQ (F (a5 4087 Ah) (F (a5 4087 Ai) (F (a5 4087 Q0) a6))))))))) Wt
lemma fS:Z dz tL 10 uF:=d4 bR (O (H wQ)) fO (d0 (O (G vR)) fR)
lemma fT:Z dz tO 10 vb:=c8 (c6 vW (G (I (I e7)))) (F Nw a6) (G (E o2))
abbrev vH:=I (H b6)
lemma fU:U md tP 8:=Y (N (I vH)) z8
lemma fV:Z dz tP 10 uV:=c8 (c6 vW (E (I (I e7)))) (F fU a6) (E (E o2))
lemma fW:Z dz tJ 10 uQ:=c8 (c6 vW (H (I (I e7)))) (F z9 a6) (H (E o2))
lemma fX:Z dz tI 10 uL:=c8 (c6 vW (I (G (I e7)))) (F Nv a6) (I (H o2))
lemma fY:Z dz tR 10 uG:=c8 (c6 vW (G (G (I e7)))) (F Nr a6) (G (H o2))
lemma E4:c9 ml 7:=d5 (Y (O (I vH)) (b9 p7))
set_option maxHeartbeats 0 in
lemma Wu:a8 dz ii gn ed ex 0x229248649248a4 10 [63,4032,ec,dr,dm,dn,bL,bR,aN] Hw a3=true:=by decide +kernel
lemma fZ:Z dz a3 10 [63,4032,ec,dr,dm,dn,bL,bR,aN]:=c8 (c6 vW (E (G (I e7)))) (F (b9 J3) (F (b9 v2) (F (b9 Ag) (F (b9 Z4) (F (b9 A5) (F (b9 Ah) (F (b9 Q0) (F (b9 Ai) (F (b9 E4) a6))))))))) Wu
lemma gA:Z dz a3 10 uG:=d4 dm (N (G vH)) fY (d0 (O (G vH)) fZ)
lemma gB:Z dz a3 10 uL:=d4 63 (N (E vH)) fX (d0 (O (E vH)) gA)
lemma gC:Z dz a3 10 uQ:=d4 ec (O (E vV)) fW (d0 (N (H vH)) gB)
abbrev vJ:=G (H b6)
lemma gD:Z dz a3 10 uV:=d4 4032 (O (H vH)) fV (d0 (N (I vJ)) gC)
lemma gE:Z dz a3 10 vb:=d4 bR (N (I vU)) fT (d0 (O (I vJ)) gD)
abbrev xu:=N (G vJ)
lemma gF:Z dz a3 10 uF:=d4 dr xu fS (d0 (O (G vJ)) gE)
lemma gG:Z dz a3 10 uR:=d4 dn (N (H wd)) fL (d0 (N (E wk)) gF)
lemma gH:Z dz a3 10 [aN]:=d4 bL (N (E vJ)) eY (d0 (N (E vR)) gG)
lemma gI:Z dz a3 10 []:=d4 aN (O (E vJ)) eT (d0 (N (I vA)) gH)
lemma Nz:c9 dz 10:=d5 (k7 gI)
lemma Aj:c9 qH 10:=d5 (Y (N (H vJ)) (b9 Nz))
lemma Oa:c9 ss 8:=d5 (Y (O (H vJ)) (b9 Y7))
abbrev wR:=E (H b6)
lemma Q1:c9 pK 8:=d5 (Y (N (I wR)) (b9 Oa))
lemma C0:c9 qn 8:=d5 (Y (O (I wR)) (b9 Q1))
lemma Ob:c9 tq 8:=d5 (Y (N (G wR)) (b9 C0))
def W8:List J:=[⟨63,rn,kq,ro,kp,kr,qy,0,qy,0x1040001040000040041041040000001001041001000⟩,⟨4032,pg,kn,ph,km,ko,qa,0,qa,0x40000001040000040041041041001040001040041⟩,⟨0x3f000,mx,kg,my,kf,kh,pZ,0,pZ,0x1040000001001001040001040040001041000000⟩,⟨0xfc0000,lw,jy,lx,jx,jz,qB,0,qB,0x1041040001041000041000041001041000000041000⟩,⟨0xfc0000000,jj,lc,jk,ji,ld,qd,0,qd,0x41041040000041001041041041040041040041000⟩,⟨0x41041041,ks,jv,kt,ju,jw,qb,0,qb,0x41040040000040041041000041041041041041040⟩,⟨0x82082082,lp,kd,lq,kc,ke,qm,0,qm,0x1001040041041001041001041041041041001001041⟩,⟨0x104104104,jm,kv,jn,jl,kx,qc,0,qc,0x41041000001001001040041040041041041040000⟩,⟨0x208208208,mr,js,ms,jr,jt,qz,0,qz,0x1040040001001000041000041001041000000041000⟩,⟨0x410410410,qf,jp,qg,jo,jq,qA,0,qA,0x1041001040040040041041041000041041041001001⟩,⟨gj,kz,lr,la,ky,lu,ql,0,ql,0x1001001000000040001041000041000000040041041⟩]
set_option maxHeartbeats 0 in
lemma Vo:W8=k5 b8 fo Hx tN:=by decide +kernel
noncomputable abbrev Vu:=B3 b8 fo gc dh ef
abbrev X0:List h7:=[⟨0,Nat.sub pY (f1 W8),W8⟩]
abbrev t1:=X0.flatMap (fun s=>q9 b8 dh ef 13 (true,s))
noncomputable abbrev v0:=W4 b8 fo gc dh ef 13
noncomputable abbrev H8:=W4 b8 fo gc dh ef 12
set_option maxHeartbeats 0 in
lemma Us:(t1.take 2).all (v0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ut:((t1.drop 2).take 1).all (v0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uu:((t1.drop 3).take 4).all (v0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uv:((t1.drop 7).take 2).all (v0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uw:((t1.drop 9).take 3).all (v0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ux:((t1.drop 12).take 2).all (v0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uy:((t1.drop 14).take 3).all (v0)=true:=by decide +kernel
abbrev H6:=((t1.drop 17).take 1).flatMap (q9 b8 dh ef 12)
set_option maxHeartbeats 0 in
lemma Tf:(H6.take 4).all (H8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tg:((H6.drop 4).take 5).all (H8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Th:((H6.drop 9).take 11).all (H8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ti:(H6.drop 20).all (H8)=true:=by decide +kernel
lemma Tt:H6.all (H8)=true:=Bh Tf (m9 Tg (m9 Th Ti))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uz:((t1.drop 17).take 1).all (v0)=true:=Bq b8 fo gc dh ef 10 ((t1.drop 17).take 1) (by decide +kernel) Tt
set_option maxHeartbeats 0 in
lemma Va:(t1.drop 18).all (v0)=true:=by decide +kernel
lemma Vr:t1.all (v0)=true:=Bh Us (m9 Ut (m9 Uu (m9 Uv (m9 Uw (m9 Ux (m9 Uy (m9 Uz Va)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wv:X0.all (Vu 14)=true:=Bv b8 fo gc dh ef 11 X0 (by decide +kernel) Vr
lemma gJ:Z b8 tN 14 tN:=Bn Vo (c6 (O wt) (H (G (I e7)))) (F Ms (F F7 (F Z6 (F (a5 4079 Nc) (F (a5 4079 bM) (F (a5 4079 J2) (F (a5 4079 E1) (F dD (F Mo (F Mp (F dO (F Nh (F eE (F eF (F eS (F (a5 4079 Aj) (F Mq (F (a5 4079 Ob) (F Be (F (a5 4079 J1) (F (a5 4079 Z7) (F Mw (F Mv (F (a5 4079 J7) (F (a5 4079 t4) (F (a5 4079 Y8) (F Ml (F (a5 4079 P5) (F (a5 4079 Mi) a6))))))))))))))))))))))))))))) Wv
lemma gK:U gl tX 8:=Y (O (G wR)) J6
lemma Ww:a8 12247086 10641442 1605644 er 2080 2275 8 [] Hy tX=true:=by decide +kernel
lemma gL:U 12247086 tX 8:=e1 (N (E (H i9))) (F (a4 xh K9) (F (a4 xh Mc) a6)) Ww
lemma gM:U re tX 11:=e1 (O (E (H i9))) (F (a4 xn Lv) (F (a4 xn P0) (F (a4 xn Y2) (F gK (F Mr (F gL a6)))))) (E (H o2))
lemma gN:Z b8 tX 14 tX:=g5 g2 g6 (N (E wR)) gM
lemma gO:U oj ux 10:=Y (O (E wR)) Mu
lemma gP:Z b8 ux 14 ux:=g5 g2 g6 (N (H wR)) gO
lemma gQ:Z b8 uw 14 uw:=g5 g2 g6 (O (H wR)) (a4 (O (I xd)) O6)
abbrev wS:=H (H b6)
lemma gR:Z b8 ub 14 ub:=g5 g2 g6 (N (I wS)) Mz
lemma gS:Z b8 uy 14 uy:=g5 g2 g6 (O (I wS)) (a4 (N (G wS)) O6)
lemma gT:Z b8 uD 14 uD:=g5 g2 g6 (O (G wS)) (a4 (O (H vR)) O6)
lemma J8:U qC tP 4:=Y (N (E wS)) x6
lemma Oc:U tw tP 6:=Y (O (E wS)) F2
lemma Od:U nd tM 7:=Y (N (H wS)) Aa
lemma Oe:U se tI 7:=Y (O (H wS)) Od
abbrev wT:=I (I b4)
lemma gU:U 385877463 tP 7:=Y (N (I wT)) Oe
lemma E5:U kl tP 9:=e1 (N (H (H i9))) (F J8 (F D8 (F D7 (F Oc (F Ak (F gU (F (a5 4093 t5) a6))))))) (H (H o2))
lemma gV:U fj tR 9:=Y (O (I wT)) E5
lemma gW:U il tR 9:=Y (N (G wT)) E5
abbrev vD:=O (H (E c5))
lemma gX:Z dv tR 10 []:=c8 (c6 vD (I (E (I e7)))) (F gV (F gW a6)) (I (I o3))
lemma Al:U 2275 tP 4:=Y (O (G wT)) S3
lemma J9:c9 fu 5:=d5 (Y (N (E wT)) (b9 Az))
lemma Of:U gp tZ 8:=e1 (O (H (H i9))) (F (a4 (O (E wT)) Mb) (F (a4 (N (H wT)) Al) (F (a5 2045 J9) a6))) (G (I o3))
lemma gY:U rX tZ 9:=e1 (N (I q3)) (F Of a6) (E (I o3))
lemma gZ:Z dv tZ 10 [dm]:=c8 (c6 vD (G (E (I e7)))) (F gY a6) (H (I o3))
lemma hE:U tu tU 8:=e1 (N (O (I q3))) (F I8 a6) (I (G o3))
lemma hH:U 3933135 uA 8:=Y (O (H wT)) hE
lemma hJ:Z dv uA 10 [dm,aN]:=c8 (c6 vD (E (E (I e7)))) (F hH a6) (G (G o3))
abbrev wU:=G (I b4)
lemma hQ:U gp ur 8:=Y (N (I wU)) S2
lemma hU:U fj ur 9:=e1 (O (O (I q3))) (F hQ a6) (E (G o3))
lemma hV:Z dv ur 10 vq:=c8 (c6 vD (H (E (I e7)))) (F hU a6) (H (G o3))
lemma hW:U ou ug 7:=Y (O (I wU)) I8
lemma hX:Z dv ug 10 ve:=c8 (c6 vD (I (H (I e7)))) (F hW a6) (I (E o3))
lemma hY:U lh uk 8:=Y (N (G wU)) Of
lemma hZ:Z dv uk 10 uX:=c8 (c6 vD (G (H (I e7)))) (F hY a6) (G (E o3))
lemma Q2:c9 lh 7:=d5 (Y (O (G wU)) (b9 L1))
lemma Am:c9 gp 7:=d5 (Y (N (E wU)) (b9 Q2))
lemma iA:U 46182173376 tL 7:=Y (O (E wU)) Od
lemma iB:Z dt tL 8 []:=c8 (c6 vE (E (H (I e7)))) (F iA a6) (E (E o3))
lemma Og:U sj tR 6:=Y (N (H wU)) R1
lemma iC:Z dt tR 8 [dr]:=c8 (c6 vE (H (H (I e7)))) (F Lo (F Og a6)) (H (E o3))
lemma iD:Z dt tP 8 [dr,dm]:=c8 (c6 vE (I (I (G e7)))) (F Al a6) (I (H o3))
lemma Oh:U me tK 7:=Y (O (H wU)) Mf
lemma iE:Z dt tK 8 uJ:=c8 (c6 vE (G (I (G e7)))) (F Oh a6) (G (H o3))
lemma iH:Z dt tI 8 uZ:=c8 (c6 vE (E (I (G e7)))) (F Oe a6) (E (H o3))
abbrev wy:=E (I b4)
lemma Oi:c9 sg 5:=d5 (Y (N (I wy)) (b9 Az))
lemma iI:c9 sO 4:=v9 (I (G q3)) a6 (H (H o3))
lemma Oj:c9 sf 4:=d5 (Y (O (I wy)) (b9 iI))
lemma iJ:Z dt a3 8 [63,4032,dr,dm,aN]:=c8 (c6 vE (H (I (G e7)))) (F (b9 Oi) (F (b9 J9) (F (b9 Ae) (F (b9 Oj) a6)))) (I (I o4))
lemma iK:Z dt a3 8 uZ:=d4 63 (N (E vH)) iH (d0 (N (G wy)) iJ)
lemma iM:Z dt a3 8 uJ:=d4 aN (O (E vJ)) iE (d0 (O (G wy)) iK)
lemma iN:Z dt a3 8 [dr,dm]:=d4 4032 (O (H vH)) iD (d0 (N (E wy)) iM)
lemma iO:Z dt a3 8 [dr]:=d4 dm (N (G vH)) iC (d0 (O (E wy)) iN)
lemma iP:Z dt a3 8 []:=d4 dr xu iB (d0 (N (H wy)) iO)
lemma E6:c9 dt 8:=d5 (k7 iP)
set_option maxHeartbeats 0 in
lemma Wx:a8 dv fy fr du gj 0x9259218a2 10 [dm,dn,dq,bL,dp,aN] Is tP=true:=by decide +kernel
lemma iQ:Z dv tP 10 [dm,dn,dq,bL,dp,aN]:=c8 (c6 vD (I (G (G e7)))) (F (a5 4093 Am) (F (a5 4093 Q2) (F (a5 4093 E6) (F (a5 4093 R6) (F Al (F (a5 4093 J0) a6)))))) Wx
abbrev wn:=H (I b4)
lemma iR:Z dv tP 10 uX:=d4 dn (O (H wy)) hZ (d0 (N (I wn)) iQ)
lemma iS:Z dv tP 10 ve:=d4 dq (O (I wn)) hX (d0 (N (G wn)) iR)
lemma iT:Z dv tP 10 vq:=d4 bL (O (G wn)) hV (d0 (N (E wn)) iS)
lemma iU:Z dv tP 10 [dm,aN]:=d4 dp (O (E wn)) hJ (d0 (N (H wn)) iT)
abbrev wo:=I (G b4)
lemma iV:Z dv tP 10 [dm]:=d4 aN (O (H wn)) gZ (d0 (N (I wo)) iU)
lemma An:U dt tL 9:=Y (O (I wo)) E3
abbrev xv:=I (H c5)
lemma iW:Z ep ul 9 []:=c8 (c6 xv (G (G (G e7)))) (F Ok a6) (G (I o4))
lemma Om:U gz tI 6:=Y (N (G wo)) X8
lemma iX:Z ep ui 9 [bR]:=c8 (c6 xv (E (G (G e7)))) (F (a5 3966 p9) (F (a4 (O (G wo)) Ol) (F (a4 (N (E wo)) Om) (F (a5 3966 J7) a6)))) (E (I o4))
lemma iY:U 62415 tM 7:=e1 (G (G q3)) (F K7 a6) (H (I o4))
lemma iZ:U 22900985877 tI 7:=Y (O (E wo)) iY
lemma jA:Z ep uq 9 uS:=c8 (c6 xv (H (G (G e7)))) (F (a5 4030 C1) (F (a4 (N (H wo)) iZ) (F (a4 (O (H wo)) Nk) (F (a5 4030 J7) a6)))) (I (G o4))
lemma jB:U rS tU 8:=e1 (E (G q3)) (F R2 a6) (G (G o4))
abbrev vM:=G (G b4)
lemma jC:U pM uh 8:=Y (N (I vM)) jB
lemma jD:Z ep uh 9 vm:=c8 (c6 xv (I (E (G e7)))) (F jC a6) (E (G o4))
set_option maxHeartbeats 0 in
lemma Wy:a8 ep qp pQ ds eu 0x228e38a4 9 [dn,dq,bL,bR] Iz tI=true:=by decide +kernel
lemma jE:Z ep tI 9 [dn,dq,bL,bR]:=c8 (c6 xv (G (E (G e7)))) (F Bc (F Om (F (a5 4094 J7) (F (a5 4094 p9) (F K8 a6))))) Wy
lemma jF:Z ep tI 9 vm:=d4 bL (O (I vS)) jD (d0 (O (I vM)) jE)
lemma jG:Z ep tI 9 uS:=d4 dn (O (E vO)) jA (d0 (N (G vM)) jF)
lemma jH:Z ep tI 9 [bR]:=d4 dq (O (G vO)) iX (d0 (O (G vM)) jG)
lemma jI:Z ep tI 9 []:=d4 bR (N (E vM)) iW (d0 (O (E vM)) jH)
lemma jJ:U ep tI 9:=k7 jI
lemma On:U fj tI 9:=Y (N (H vM)) jJ
lemma Oo:U il tL 9:=Y (O (H vM)) On
lemma jK:Z dv tL 10 vu:=c8 (c6 vD (E (E (G e7)))) (F An (F Oo a6)) (H (G o4))
lemma jL:Z dv tI 10 uJ:=c8 (c6 vD (H (E (G e7)))) (F E3 (F On a6)) (I (E o4))
abbrev wV:=E (G b4)
lemma jM:U eg tS 9:=Y (N (I wV)) I9
lemma jN:Z dv tS 10 uI:=c8 (c6 vD (I (H (G e7)))) (F jM a6) (G (E o4))
lemma Op:U me tM 8:=Y (O (I wV)) I6
lemma jO:U 49404182574 tY 8:=Y (N (G wV)) Op
lemma jP:Z dv tY 10 uU:=c8 (c6 vD (G (H (G e7)))) (F jO a6) (E (E o4))
lemma jQ:U eg tQ 9:=Y (O (G wV)) X4
lemma jR:Z dv tQ 10 uO:=c8 (c6 vD (E (H (G e7)))) (F jQ a6) (H (E o4))
lemma jS:Z dv tM 10 uK:=c8 (c6 vD (H (H (G e7)))) (F Op a6) (I (H o4))
lemma jT:Z dt tX 9 []:=I5 [] (a4 xh An)
lemma jU:U gl tZ 8:=Y (N (E wV)) J6
lemma jV:Z dt tZ 9 [dr]:=c8 (c6 vE (I (I (E e7)))) (F jU a6) (G (H o4))
lemma jW:Z dt um 9 vt:=I5 vt (a4 (O (I wf)) E3)
lemma jX:Z dt uo 9 vh:=c8 (c6 vE (G (I (E e7)))) (F Pr a6) (E (H o4))
set_option maxHeartbeats 0 in
lemma Wz:a8 dt gm fs ds fm sM 9 uI Ji tK=true:=by decide +kernel
lemma jY:Z dt tK 9 uI:=c8 (c6 vE (E (I (E e7)))) (F P0 (F Oh (F X9 a6))) Wz
lemma jZ:Z dt tK 9 vh:=d4 dm (O (E wV)) jX (d0 (N (H wV)) jY)
abbrev wW:=H (G b4)
lemma kA:Z dt tK 9 vt:=d4 63 (O (H wV)) jW (d0 (N (I wW)) jZ)
lemma kB:Z dt tK 9 [dr]:=d4 4032 (O (I wW)) jV (d0 (N (G wW)) kA)
lemma kC:Z dt tK 9 []:=d4 dr (O (G wW)) jT (d0 (N (H wy)) kB)
lemma Q3:U dt tK 9:=k7 kC
lemma kD:Z dv tK 10 uH:=c8 (c6 vD (H (I (E e7)))) (F Q3 a6) (H (H o4))
lemma Oq:c9 si 5:=d5 (Y (N (E wW)) (b9 t4))
lemma kE:c9 47256177408 5:=d5 (Y (O (E wW)) (b9 t4))
set_option maxHeartbeats 0 in
lemma Xa:a8 dv fy fr du es tf 10 [63,4032,dr,dm,dn,dq,bL,dp,aN] Jk a3=true:=by decide +kernel
lemma kF:Z dv a3 10 [63,4032,dr,dm,dn,dq,bL,dp,aN]:=c8 (c6 vD (I (G (E e7)))) (F (b9 J9) (F (b9 Am) (F (b9 E6) (F (b9 Q2) (F (b9 Oj) (F (b9 Ae) (F (b9 J4) (F (b9 R6) (F (b9 Oi) (F (b9 J0) (F (b9 Oq) (F (b9 Ai) (F (b9 kE) (F (b9 Na) (F (b9 Nb) a6))))))))))))))) Xa
lemma kG:Z dv a3 10 uH:=d4 aN (O (E vJ)) kD (d0 (N (H wW)) kF)
lemma kH:Z dv a3 10 uK:=d4 dn (N (H wd)) jS (d0 (O (H wW)) kG)
abbrev wX:=I (E b4)
lemma kI:Z dv a3 10 uO:=d4 dq (O (G vV)) jR (d0 (N (I wX)) kH)
lemma kJ:Z dv a3 10 uU:=d4 bL (N (E vJ)) jP (d0 (O (I wX)) kI)
lemma kK:Z dv a3 10 uI:=d4 dp (O (I vU)) jN (d0 (N (G wX)) kJ)
lemma kL:Z dv a3 10 uJ:=d4 63 (N (E vH)) jL (d0 (O (G wX)) kK)
lemma kM:Z dv a3 10 vu:=d4 dr xu jK (d0 (N (E wX)) kL)
lemma kN:Z dv a3 10 [dm]:=d4 4032 (O (H vH)) iV (d0 (O (E wX)) kM)
lemma kO:Z dv a3 10 []:=d4 dm (N (G vH)) gX (d0 (N (H ww)) kN)
lemma Os:c9 dv 10:=d5 (k7 kO)
lemma Ot:c9 rK 10:=d5 (Y (N (H wX)) (b9 Os))
lemma Ao:c9 qO 10:=d5 (Y (O (H wX)) (b9 Nz))
abbrev wY:=G (E b4)
lemma kP:U 15270993920 tL 8:=Y (N (I wY)) O4
lemma kQ:U 443025050 tL 8:=Y (O (I wY)) O4
lemma kR:U 7722845 tL 9:=Y (N (G wY)) X4
lemma kS:U 28998217755 tL 9:=Y (O (G wY)) I9
lemma Ap:U qU tL 9:=Y (N (E wY)) I9
abbrev Dp:=k5 b8 fo Jl tL
noncomputable abbrev Vv:=B3 b8 fo gc dh pW
abbrev Xz:List h7:=[⟨0,Nat.sub 0x924924965963923 (f1 Dp),Dp⟩]
lemma Xb:Xz.all (Vv 14)=true:=by decide +kernel
lemma kT:Z b8 tL 14 tL:=F9 (c6 (O wt) (G (G (E e7)))) (F (a5 4087 Ot) (F Oo (F (a5 4087 Ao) (F kP (F O4 (F kQ (F kR (F kS (F Ln (F Ap a6)))))))))) Xb
lemma Ou:c9 sA 7:=d5 (Y (O (E wY)) (b9 Q2))
lemma A0:c9 je 7:=d5 (Y (N (H wY)) (b9 v2))
lemma Ov:c9 95703 7:=d5 (Y (O (H wY)) (b9 A0))
abbrev vx:=E (E b4)
lemma K0:c9 ir 7:=d5 (Y (N (I vx)) (b9 p7))
lemma Aq:c9 qW 7:=d5 (Y (O (I vx)) (b9 K0))
lemma K1:c9 dx 9:=v9 (c6 xl (E (G (E e7)))) (F E4 (F p7 (F Ou (F Ov (F L1 (F K0 (F t5 (F R6 (F p8 (F R3 (F p9 (F A5 (F A0 (F Aq a6)))))))))))))) (I (I o5))
abbrev wz:=G (H c5)
lemma kU:Z fh tW 9 []:=c8 (c6 (N wz) (H (G (E e7)))) (F (a5 3067 K0) (F (a4 vG S5) (F (a4 vG v5) (F (a4 vG v3) (F (a4 vG P1) (F Bg (F (a4 vI F3) a6))))))) (G (I o5))
abbrev vN:=N (G vx)
lemma nL:Z fh uf 9 [bR]:=c8 (c6 (N wz) (I (E (E e7)))) (F Me (F (a4 vN S5) (F (a4 vN v5) (F (a4 vN v3) (F (a4 vN P1) a6))))) (E (I o5))
set_option maxHeartbeats 0 in
lemma Xk:a8 fh sZ rT ds eu 0x21924921 9 uS Ki tJ=true:=by decide +kernel
lemma nM:Z fh tJ 9 uS:=c8 (c6 (N wz) (G (E (E e7)))) (F (a5 4091 K0) (F S5 (F v5 (F v3 (F P1 a6))))) Xk
lemma kV:Z fh tJ 9 [bR]:=d4 dq (N (H wi)) nL (d0 (O (G vM)) nM)
lemma kW:Z fh tJ 9 []:=d4 bR xp kU (d0 (O (E vM)) kV)
lemma E7:U fh tJ 9:=k7 kW
lemma kX:Z et tW 11 []:=c8 (c6 (O wz) (E (E (E e7)))) (F (a4 vG x3) (F (a4 vG z9) (F (a4 vI v6) (F (a4 vG v4) (F (a4 vG x0) (F (a4 vG B8) (F (a4 vG B9) (F (a5 3067 v2) (F (a5 3067 A0) (F (a4 vG z8) (F (a4 vG v5) (F (a4 vG v3) (F (a4 vG u6) (F (a5 3067 p9) (F (a5 3067 t5) (F (a4 vG E7) a6)))))))))))))))) (H (I o5))
lemma nH:Z et uf 11 [bR]:=c8 (c6 (O wz) (H (E (E e7)))) (F (a4 vN x3) (F (a4 vN z9) (F (a4 (O (G vx)) B7) (F (a4 vN v4) (F (a4 vN x0) (F (a4 vN B8) (F (a4 vN B9) (F (a5 3963 v2) (F (a5 3963 A0) (F (a4 vN z8) (F (a4 vN v5) (F (a4 vN v3) (F (a4 vN u6) (F (a5 3963 p9) (F (a5 3963 t5) (F (a4 vN E7) a6)))))))))))))))) (I (G o5))
lemma Xq:a8 et pc ob dy jg sH 11 uS Ks ue=true:=by decide +kernel
lemma nZ:Z et ue 11 uS:=c8 (c6 (O wz) (I (H (E e7)))) (F (a4 vL x3) (F (a4 vL z9) (F (a5 2043 K1) (F (a4 vL v4) (F (a4 vL x0) (F (a4 vL B8) (F (a4 vL B9) (F (a5 2043 v2) (F (a5 2043 A0) (F (a4 vL z8) (F (a4 vL v5) (F (a4 vL v3) (F (a4 vL u6) (F (a5 2043 p9) (F (a5 2043 t5) (F (a4 vL E7) (F (a4 (N (H wm)) P2) (F Ar a6)))))))))))))))))) Xq
abbrev vX:=N (E vx)
lemma oH:Z et ut 11 vk:=c8 (c6 (O wz) (G (H (E e7)))) (F (a4 vX x3) (F (a4 vX z9) (F (a5 4027 K1) (F (a4 vX v4) (F (a4 vX x0) (F (a4 vX B8) (F (a4 vX B9) (F Nu (F (a5 4027 A0) (F (a4 vX z8) (F (a4 vX v5) (F (a4 vX v3) (F (a4 vX u6) (F (a5 4027 p9) (F (a5 4027 t5) (F (a4 vX E7) (F (a4 (O (E wx)) Bb) a6))))))))))))))))) (G (G o5))
lemma oN:Z et ua 11 uN:=c8 (c6 (O wz) (E (H (E e7)))) (F (a4 vz x3) (F (a4 vz z9) (F (a4 (O (H wm)) O8) (F (a4 vz v4) (F (a4 vz x0) (F (a4 vz B8) (F (a4 vz B9) (F (a5 3835 v2) (F (a5 3835 A0) (F (a4 vz z8) (F (a4 vz v5) (F (a4 vz v3) (F (a4 vz u6) (F (a5 3835 p9) (F (a5 3835 t5) (F (a4 vz E7) a6)))))))))))))))) (E (G o5))
set_option maxHeartbeats 0 in
lemma Xu:a8 et pc ob dy em tc 11 [dn,dq,bL,bR,aN] Ld tJ=true:=by decide +kernel
lemma oO:Z et tJ 11 [dn,dq,bL,bR,aN]:=c8 (c6 (O wz) (H (H (E e7)))) (F x3 (F z9 (F (a5 4091 K1) (F v4 (F x0 (F B8 (F B9 (F (a5 4091 v2) (F (a5 4091 A0) (F z8 (F v5 (F v3 (F u6 (F (a5 4091 p9) (F (a5 4091 t5) (F E7 a6)))))))))))))))) Xu
lemma oI:Z et tJ 11 uN:=d4 bL (N (G vF)) oN (d0 (O (E vx)) oO)
lemma oA:Z et tJ 11 vk:=d4 dn (O (I wl)) oH (d0 (N (H vx)) oI)
lemma nI:Z et tJ 11 uS:=d4 aN (O (E vA)) nZ (d0 (O (H vx)) oA)
lemma kY:Z et tJ 11 [bR]:=d4 dq (N (H wi)) nH (d0 (O (G vM)) nI)
lemma kZ:Z et tJ 11 []:=d4 bR xp kX (d0 (O (E vM)) kY)
lemma Q4:U et tJ 11:=k7 kZ
abbrev wp:=H (E b4)
lemma lA:Z b8 ue 14 ue:=g5 g2 g6 (N (I wp)) (a4 vL Q4)
lemma lB:Z b8 tW 14 tW:=g5 g2 g6 (O (I wp)) (a4 vI v6)
lemma Ow:U 8255455 tS 11:=Y (N (G wp)) O7
lemma lC:Z b8 uE 14 uE:=g5 g2 g6 (O (G wp)) (a4 (N (E wp)) Ow)
lemma lD:Z b8 ua 14 ua:=g5 g2 g6 (O (E wp)) (a4 vz Q4)
lemma lE:Z b8 uf 14 uf:=g5 g2 g6 (N (H wp)) (a4 (O (G vx)) B7)
lemma lF:Z b8 ut 14 ut:=g5 g2 g6 (O (H wp)) (a4 vX Q4)
abbrev wA:=I (H b4)
lemma lG:Z b8 tJ 14 tJ:=g5 g2 g6 (N (I wA)) Q4
lemma lH:U gr uk 7:=Y (O (I wA)) Ar
lemma Ox:U gi tP 4:=Y (N (G wA)) C2
set_option maxHeartbeats 0 in
lemma Xc:a8 md 5368859712 51539677440 er eh 0x8a4921 9 [] Jp uk=true:=by decide +kernel
lemma Oy:U md uk 9:=e1 (H (G q3)) (F lH (F (a4 (O (G wA)) S4) (F (a4 (N (E wA)) Ox) (F (a4 (N (E wA)) As) a6)))) Xc
lemma lI:U lj tZ 9:=Y (O (E wA)) Oy
lemma lJ:U sd tZ 10:=e1 (N (E q3)) (F lI a6) (H (G o5))
lemma lK:Z b8 tZ 14 tZ:=g5 g2 g6 (N (H wA)) lJ
lemma lL:Z b8 uv 14 uv:=g5 g2 g6 (O (H wA)) (a4 (N vw) v6)
abbrev wZ:=G (H b4)
lemma lM:Z b8 uA 14 uA:=g5 g2 g6 (N (I wZ)) (a4 (O (I wZ)) Ow)
lemma E8:c9 ia 5:=d5 (Y (N (G wZ)) (b9 F6))
lemma E9:c9 ie 7:=d5 (Y (O (G wZ)) (b9 L1))
lemma K2:U qM tP 4:=Y (N (E wZ)) X3
lemma Q5:U ew tP 9:=e1 (c6 xo (I (I (H e7)))) (F I6 a6) (I (E o5))
lemma Q6:U gg tP 9:=e1 (N (O (E q3))) (F I6 (F Oc (F K2 (F (a5 4093 p8) (F Ox (F As (F (a5 4093 E8) a6))))))) (G (E o5))
lemma lN:U 21810382080 tR 4:=Y (O (E wZ)) g9
lemma lO:U 25082032128 tR 7:=Y (N (H wZ)) P3
set_option maxHeartbeats 0 in
lemma Xd:a8 gg sQ sC ds gj 0x8e1924861 9 [] Jt tR=true:=by decide +kernel
lemma lP:U gg tR 9:=e1 (O (O (E q3))) (F (a5 4063 Aq) (F (a5 4063 E9) (F Nq (F lN (F lO (F (a5 4063 E8) a6)))))) Xd
lemma Q7:U ip tP 9:=Y (O (H wZ)) lP
lemma lQ:Z fe uv 11 []:=c8 (c6 (E (H c5)) (G (I (H e7)))) (F (a4 (N vw) v6) (F (a5 3069 E8) (F (a5 3069 p8) (F (a5 3069 E9) (F (a5 3069 p7) (F (a5 3069 E4) (F (a4 (O vw) D9) (F (a4 (O vw) K2) (F (a4 (O vw) J8) (F (a4 (O vw) D8) (F (a4 (O vw) D7) (F (a4 (O vw) E5) (F (a4 (O vw) Q5) (F (a4 (O vw) Q6) (F (a4 (O vw) Q7) a6))))))))))))))) (E (E o5))
abbrev vB:=E (H b4)
abbrev wq:=O (I vB)
lemma nJ:Z fe ug 11 [bR]:=c8 (c6 (E (H c5)) (E (I (H e7)))) (F (a4 (N (I vB)) B7) (F (a5 3965 E8) (F (a5 3965 p8) (F (a5 3965 E9) (F (a5 3965 p7) (F (a5 3965 E4) (F (a4 wq D9) (F (a4 wq K2) (F (a4 wq J8) (F (a4 wq D8) (F (a4 wq D7) (F (a4 wq E5) (F (a4 wq Q5) (F (a4 wq Q6) (F (a4 wq Q7) a6))))))))))))))) (H (E o5))
abbrev wr:=O (G vB)
lemma oB:Z fe ur 11 uS:=c8 (c6 (E (H c5)) (H (I (H e7)))) (F (a4 (N (G vB)) O8) (F (a5 3837 E8) (F (a5 3837 p8) (F (a5 3837 E9) (F (a5 3837 p7) (F (a5 3837 E4) (F (a4 wr D9) (F (a4 wr K2) (F (a4 wr J8) (F (a4 wr D8) (F (a4 wr D7) (F (a4 wr E5) (F (a4 wr Q5) (F (a4 wr Q6) (F (a4 wr Q7) a6))))))))))))))) (I (H o5))
set_option maxHeartbeats 0 in
lemma Xr:a8 fe ru rb dy es tg 11 vg Ku tP=true:=by decide +kernel
lemma oC:Z fe tP 11 vg:=c8 (c6 (E (H c5)) (I (G (H e7)))) (F (a5 4093 K1) (F (a5 4093 E8) (F (a5 4093 p8) (F (a5 4093 E9) (F (a5 4093 p7) (F (a5 4093 E4) (F D9 (F K2 (F J8 (F D8 (F D7 (F E5 (F Q5 (F Q6 (F Q7 a6))))))))))))))) Xr
lemma nK:Z fe tP 11 uS:=d4 bL (O (G wn)) oB (d0 (N (E vB)) oC)
lemma lR:Z fe tP 11 [bR]:=d4 dq (O (I wn)) nJ (d0 (O (G vM)) nK)
lemma lS:Z fe tP 11 []:=d4 bR (O (E vB)) lQ (d0 (O (E vM)) lR)
lemma At:U fe tP 11:=k7 lS
lemma lT:Z b8 ur 14 ur:=g5 g2 g6 (N (H vB)) (a4 wr At)
lemma lU:Z b8 ug 14 ug:=g5 g2 g6 (O (H vB)) (a4 wq At)
abbrev wg:=H (H b4)
lemma lV:Z b8 uk 14 uk:=g5 g2 g6 (N (I wg)) Oy
lemma lW:Z b8 tP 14 tP:=g5 g2 g6 (O (I wg)) At
lemma Oz:U lf tK 9:=Y (N (G wg)) Q3
lemma lX:U 13844532 tK 5:=Y (O (G wg)) O9
set_option maxHeartbeats 0 in
lemma Xe:a8 s5 8544306 5832708 er 32 33 7 [] Jv tK=true:=by decide +kernel
lemma Pa:U s5 tK 7:=e1 (I (H q3)) (F lX a6) Xe
lemma lY:c9 212211 6:=v9 (G (H q3)) (F R5 a6) (G (H o5))
lemma lZ:U 13372659 tK 7:=Y (N (E wg)) Pa
set_option maxHeartbeats 0 in
lemma Xf:a8 s4 8547442 6099333 ed eu 0x218a2922 10 [] Jx tK=true:=by decide +kernel
lemma Pb:U s4 tK 10:=e1 (E (H q3)) (F Pa (F Y2 (F lZ (F Y1 (F Lv a6))))) Xf
lemma mA:U 50478379055 tK 10:=Y (O (E wg)) Z1
abbrev Dq:=k5 b8 fo Jy um
noncomputable abbrev Vw:=B3 b8 fo gc dh eu
abbrev Ya:List h7:=[⟨0,Nat.sub 0x23963925 (f1 Dq),Dq⟩]
lemma Xg:Ya.all (Vw 14)=true:=by decide +kernel
lemma mB:Z b8 um 14 um:=F9 (c6 (O wt) (G (G (H e7)))) (F (a4 (N (H wg)) P9) (F (a4 (N (H wg)) Oz) (F (a4 (N (H wg)) Pb) (F J6 (F (a4 (N (H wg)) mA) a6))))) Xg
lemma mC:Z b8 ul 14 ul:=g5 g2 g6 (O (H wg)) (a4 (N vC) v6)
lemma mD:Z b8 uc 14 uc:=g5 g2 g6 (N (I (I i6))) (a4 (O (I (I i6))) O7)
lemma Au:U dx tI 10:=Y (N (G (I i6))) v6
lemma mE:Z b8 uh 14 uh:=g5 g2 g6 (O (G (I i6))) (a4 (N (E (I i6))) Au)
lemma mF:Z b8 ui 14 ui:=g5 g2 g6 (O (E (I i6))) (a4 (O (G wo)) B7)
lemma mG:Z b8 uq 14 uq:=g5 g2 g6 (N (H (I i6))) (a4 (N (H wo)) Au)
lemma mH:Z b8 tI 14 tI:=g5 g2 g6 (O (H (I i6))) Au
lemma mI:U re tK 10:=Y (N (I (G i6))) Lx
abbrev Dr:=k5 b8 fo Jz tK
noncomputable abbrev Vx:=B3 b8 fo gc dh ex
abbrev Yb:List h7:=[⟨0,Nat.sub 0x238e48e39238e4 (f1 Dr),Dr⟩]
lemma Xh:Yb.all (Vx 14)=true:=by decide +kernel
lemma mJ:Z b8 tK 14 tK:=F9 (c6 (O wt) (E (G (H e7)))) (F Q3 (F (a5 2047 Ao) (F (a5 2047 Aj) (F Oz (F mI (F Lw (F Mg (F Pb (F Z1 a6))))))))) Xh
lemma mK:Z b8 tO 14 tO:=g5 g2 g6 (O (I (G i6))) v6
lemma mL:U rJ tS 12:=e1 (H (H q3)) (F O7 a6) (E (H o5))
lemma mM:Z b8 tS 14 tS:=g5 g2 g6 (N (G (G i6))) mL
lemma mN:Z b8 tY 14 tY:=g5 g2 g6 (O (G (G i6))) O8
lemma mO:Z b8 tQ 14 tQ:=g5 g2 g6 (N (E (G i6))) B7
lemma mP:U mh tM 11:=Y (O (E (G i6))) Lp
lemma mQ:Z b8 tM 14 tM:=g5 g2 g6 (N (H (G i6))) mP
lemma mR:c9 7989150 8:=d5 (Y (O (H (G i6))) (b9 C0))
lemma x4:c9 im 8:=d5 (Y (N (I (E i6))) (b9 E6))
lemma mS:c9 64440487680 8:=d5 (Y (O (I (E i6))) (b9 E6))
lemma mT:c9 15208122 6:=d5 (Y (N (G (E i6))) (b9 Mi))
set_option maxHeartbeats 0 in
lemma Xn:a8 ea iw gx dw ex 0x269218669258a2 11 [] Ko uE=true:=by decide +kernel
abbrev vK:=N (H (H c5))
abbrev xj:=O (G (E i6))
lemma nT:Z ea uE 11 []:=c8 (c6 vK (H (G (H e7)))) (F (a5 3579 x4) (F (a5 3579 C0) (F (a5 3579 E2) (F (a4 xj v4) (F (a4 xj Z3) (F (a4 xj Z5) (F (a4 xj x3) (F (a4 (N (E wp)) Y3) (F (a4 (N (E wp)) Y5) a6))))))))) Xn
lemma nU:Z ea tJ 11 [dp]:=c8 (c6 vK (I (E (H e7)))) (F (a5 4091 x4) (F (a5 4091 C0) (F (a5 4091 E2) (F v4 (F Z3 (F Z5 (F x3 a6))))))) (H (H o5))
lemma mU:Z ea tJ 11 []:=d4 dp (N (E (E i6))) nT (d0 (N (E vZ)) nU)
lemma mV:c9 pp 6:=d5 (Y (O (E (E i6))) (b9 mT))
lemma Pc:c9 rU 6:=d5 (Y (N (H (E i6))) (b9 mV))
abbrev xk:=O (H (H c5))
lemma mW:Z fa tJ 9 []:=c8 (c6 xk (G (E (H e7)))) (F (a5 4091 z7) (F v4 (F (a5 4091 x4) a6))) (N (I z6))
lemma nR:Z fa tL 9 [ec]:=c8 (c6 xk (E (E (H e7)))) (F (a5 4087 z7) (F (a5 4087 p8) (F (a5 4087 x4) (F Ap a6)))) (O (I z6))
lemma oD:Z fa tO 9 va:=c8 (c6 xk (H (E (H e7)))) (F (a5 3071 z7) (F (a5 3071 p8) (F (a5 3071 x4) (F Pv a6)))) (N (G z6))
lemma oE:Z fa a3 9 vi:=c8 (c6 xk (I (H (H e7)))) (F (b9 z7) (F (b9 p8) (F (b9 x4) a6))) (O (G z6))
lemma nS:Z fa a3 9 va:=d4 bR (N (I vU)) oD (d0 (O (H (E i6))) oE)
lemma mX:Z fa a3 9 [ec]:=d4 dr xu nR (d0 (N (I (H i6))) nS)
lemma mY:Z fa a3 9 []:=d4 ec (O (E vV)) mW (d0 (O (I vY)) mX)
lemma Q8:c9 fa 9:=d5 (k7 mY)
lemma nF:Z ea tL 11 [ec]:=c8 (c6 vK (G (H (H e7)))) (F An (F Ap a6)) (N (E z6))
set_option maxHeartbeats 0 in
lemma Xt:a8 ea iw gx dw ex 0x268669a59658e2 11 va Kz ul=true:=by decide +kernel
lemma oJ:Z ea ul 11 va:=c8 (c6 vK (E (H (H e7)))) (F (a5 3070 C0) (F (a5 3070 p7) (F (a5 3070 Ny) (F (a5 3070 F4) (F (a5 3070 A3) (F (a4 (O vC) S3) (F (a4 (O vC) L3) (F (a4 (O vC) E3) (F (a4 (N vC) C2) a6))))))))) Xt
lemma oK:Z ea tI 11 vi:=c8 (c6 vK (H (H (H e7)))) (F E3 a6) (O (E z6))
lemma nX:Z ea tI 11 va:=d4 bR (N (E vM)) oJ (d0 (O (H (E i6))) oK)
lemma Xs:a8 ea iw gx dw eu 0x248a18a5 11 vr Kx tR=true:=by decide +kernel
lemma oF:Z ea tR 11 vr:=c8 (c6 vK (I B4)) (F (a5 4063 J9) (F (a5 4063 Q1) (F (a5 4063 Q8) (F X6 (F Og a6))))) Xs
lemma oL:Z ea tK 11 vf:=c8 (c6 vK (N (G B4))) (F Q3 a6) (N (H z6))
lemma oP:Z ea tM 11 uY:=c8 (c6 vK (O (G B4))) (F Nm a6) (O (H z6))
set_option maxHeartbeats 0 in
lemma Xv:a8 ea iw gx dw eu 0x24864962 11 uT Lf tS=true:=by decide +kernel
lemma oR:Z ea tS 11 uT:=c8 (c6 vK (N (E B4))) (F (a5 3583 E6) (F (a5 3583 A3) (F (a5 3583 Mm) (F (a5 3583 Q8) (F Y3 a6))))) Xv
set_option maxHeartbeats 0 in
lemma Xw:a8 ea iw gx dw pW 0x9218a5965964962 11 uM Lg tP=true:=by decide +kernel
lemma oT:Z ea tP 11 uM:=c8 (c6 vK (O (E B4))) (F (a5 4093 x4) (F (a5 4093 J9) (F (a5 4093 Pc) (F (a5 4093 p8) (F (a5 4093 z7) (F (a5 4093 P4) (F (a5 4093 A3) (F (a5 4093 Q1) (F (a5 4093 Q8) (F Ak a6)))))))))) Xw
set_option maxHeartbeats 0 in
lemma Xx:a8 ea iw gx dw es te 11 [63,4032,ec,dr,dm,dn,dp,aN] Lh a3=true:=by decide +kernel
lemma oU:Z ea a3 11 [63,4032,ec,dr,dm,dn,dp,aN]:=c8 (c6 vK (N (H B4))) (F (b9 x4) (F (b9 E6) (F (b9 C0) (F (b9 p7) (F (b9 J5) (F (b9 Pc) (F (b9 p8) (F (b9 F4) (F (b9 z7) (F (b9 Z4) (F (b9 P4) (F (b9 A3) (F (b9 Q1) (F (b9 lY) (F (b9 Q8) a6))))))))))))))) Xx
lemma oS:Z ea a3 11 uM:=d4 4032 (O (H vH)) oT (d0 (O (I (H i6))) oU)
lemma oQ:Z ea a3 11 uT:=d4 dp (O (I vU)) oR (d0 (N (G (H i6))) oS)
lemma oM:Z ea a3 11 uY:=d4 dn (N (H wd)) oP (d0 (O (G (H i6))) oQ)
lemma oG:Z ea a3 11 vf:=d4 aN (O (E vJ)) oL (d0 (N (E (H i6))) oM)
lemma nY:Z ea a3 11 vr:=d4 dm (N (G vH)) oF (d0 (O (E (H i6))) oG)
lemma nG:Z ea a3 11 va:=d4 63 (N (E vH)) nX (d0 (N (H (H i6))) nY)
lemma mZ:Z ea a3 11 [ec]:=d4 dr xu nF (d0 (N (I (H i6))) nG)
lemma nA:Z ea a3 11 []:=d4 ec (O (E vV)) mU (d0 (O (I vY)) mZ)
lemma Pd:c9 ea 11:=d5 (k7 nA)
lemma nB:c9 66588503998 11:=d5 (Y (O (H (H i6))) (b9 Pd))
def W9:List J:=[⟨63,rn,kq,ro,kp,kr,nx,0,nx,0x40001041041040041041000040001041041000040041040041041040⟩,⟨4032,pg,kn,ph,km,ko,nt,0,nt,0x40000001040040041001041041041000041001041041040041041001⟩,⟨0x3f000,mx,kg,my,kf,kh,nr,0,nr,0x1041041000041041040041041041041001041001001041000041040⟩,⟨0xfc0000,lw,jy,lx,jx,jz,np,0,np,0x1040000041001041041041001041041041040000000001041000001⟩,⟨0x3f000000,0x1fffffff8000000000000000000000000000000000000000000003ffc0000000000000000,0x700380000000000f000e00f0003801e003c001c003801e000e003c002021ef00800800020800800,0x1fffffff800000000000000000000000000000000000000000000210c0000000000000000,0x7003801fffffff8f000e00f0003801e003c001c003801e000e003c00202210c0800800020800800,0x700380000000000f000e00f0003801e003c001c003801e000e003c0020200000800800020800800,nl,0,nl,0x1001000000000001000000040041000000001000001001⟩,⟨0xfc0000000,jj,lc,jk,ji,ld,pa,0,pa,0x41041040000000041041041041040041000041041041041041001041⟩,⟨0x41041041,ks,jv,kt,ju,jw,nq,0,nq,0x1040041000040040041001041041040040041041040041041041041⟩,⟨0x82082082,lp,kd,lq,kc,ke,ny,0,ny,0x40041041041001041001001041001041041041041041041000040000⟩,⟨0x104104104,jm,kv,jn,jl,kx,nv,0,nv,0x40001040000041001041040041040041001041041041001041041041⟩,⟨0x208208208,mr,js,ms,jr,jt,nn,0,nn,0x1000000041001041041041000041041041000000000001001000001⟩,⟨0x410410410,qf,jp,qg,jo,jq,nm,0,nm,0x1001041040041040040040041001041000001041040041041040⟩,⟨gj,kz,lr,la,ky,lu,os,0,os,0x41040000000000041041041001000000000040040000000040001041⟩]
set_option maxHeartbeats 0 in
lemma Vp:W9=k5 b8 fo Kc (B 4095):=by decide +kernel
noncomputable abbrev Vy:=B3 b8 fo gc dh ev
abbrev X1:List h7:=[⟨0,Nat.sub mz (f1 W9),W9⟩]
abbrev u5:=X1.flatMap (fun s=>q9 b8 dh ev 13 (true,s))
noncomputable abbrev u4:=W4 b8 fo gc dh ev 13
set_option maxHeartbeats 0 in
lemma Vb:(u5.take 2).all (u4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vc:((u5.drop 2).take 6).all (u4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vd:((u5.drop 8).take 2).all (u4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ve:((u5.drop 10).take 5).all (u4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vf:((u5.drop 15).take 1).all (u4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vg:((u5.drop 16).take 6).all (u4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vh:((u5.drop 22).take 2).all (u4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vi:((u5.drop 24).take 5).all (u4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vj:((u5.drop 29).take 3).all (u4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vk:(u5.drop 32).all (u4)=true:=by decide +kernel
lemma Vs:u5.all (u4)=true:=Bh Vb (m9 Vc (m9 Vd (m9 Ve (m9 Vf (m9 Vg (m9 Vh (m9 Vi (m9 Vj Vk))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xi:X1.all (Vy 14)=true:=Bv b8 fo gc dh ev 11 X1 (by decide +kernel) Vs
lemma nC:Z b8 (B 4095) 14 (B 4095):=Bn Vp (c6 (O wt) (O (H B4))) (F (a5 4095 Nc) (F (a5 4095 v2) (F (a5 4095 Aj) (F (a5 4095 Ov) (F (a5 4095 P5) (F (a5 4095 Ah) (F (a5 4095 Y8) (F (a5 4095 p7) (F (a5 4095 K0) (F (a5 4095 Ou) (F (a5 4095 Aq) (F (a5 4095 Am) (F (a5 4095 E9) (F (a5 4095 Z2) (F (a5 4095 mR) (F (a5 4095 Ob) (F (a5 4095 Oa) (F (a5 4095 Y7) (F (a5 4095 C0) (F (a5 4095 Mn) (F (a5 4095 Ao) (F (a5 4095 K1) (F (a5 4095 x4) (F (a5 4095 mS) (F (a5 4095 Os) (F (a5 4095 Ot) (F (a5 4095 nB) (F (a5 4095 Pd) (F (a5 4095 Z7) (F (a5 4095 A5) (F (a5 4095 F6) (F (a5 4095 A3) (F (a5 4095 R5) (F (a5 4095 C1) (F (a5 4095 F5) (F (a5 4095 J5) (F (a5 4095 E2) (F (a5 4095 Oq) a6)))))))))))))))))))))))))))))))))))))) Xi
abbrev Ty:List ℕ:=[2015,3039,3551,3807,3935,3999,4063,2031,3055,3567,3823,3951,4015,4079,2039,3063,3575,3831,3959,4023,4087,2043,3067,3579,3835,3963,4027,4091,2045,3069,3581,3837,3965,4029,4093,2046,3070,3582,3838,3966,4030,4094,2047,3071,3583,3839,3967,4031,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uc:d6 b8 f8 gc dh 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Su:(u0 dh 0 0 14 [] b8 (k5 b8 f8 [] a3)).all (fun s=>Ty.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sy:c9 b8 14:=Sw Uc g2 Su (F pB (F pF (F Zi (F Zj (F Zk (F Zl (F Zm (F cB (F cC (F cH (F cJ (F cY (F dC (F gJ (F gN (F gP (F gQ (F gR (F gS (F gT (F kT (F lA (F lB (F lC (F lD (F lE (F lF (F lG (F lK (F lL (F lM (F lT (F lU (F lV (F lW (F mB (F mC (F mD (F mE (F mF (F mG (F mH (F mJ (F mK (F mM (F mN (F mO (F mQ (F nC a6)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,W5 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(5949779058:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j0 b8 (Av b8) (f9 w9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Ue i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f9 w9 i=0
      . exact Or.inl hx0
      . by_cases hx1:f9 w9 i=b8
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Tc Dk (Nat.le_of_not_lt h))
 have hfin:f9 (H9 C.gates w9) C.output=f8:=by
  rw [← Ud,f9,Tl,List.map_map]
  congr 1;unfold w9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=M8 (nu2:=1) (Tm C.gates hF G2.1 G2.2.1 12 w9 (Av b8) Dk Ur hinv C.output hfin) hs (by rw [Qe];exact hN)
 rw [← G2.2.2] at hb
 exact Sy hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Vq (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (5949779058:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124791__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def W6:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[5,9]⟩,⟨.or,[3,8]⟩,⟨.or,[0,7]⟩,⟨.or,[6,13]⟩,⟨.or,[8,14]⟩,⟨.or,[1,11]⟩,⟨.or,[1,15]⟩,⟨.or,[16,17]⟩,⟨.and,[16,18]⟩,⟨.and,[12,15]⟩,⟨.or,[12,20]⟩,⟨.not,[22]⟩,⟨.or,[2,23]⟩,⟨.and,[19,24]⟩,⟨.or,[21,25]⟩],26⟩
theorem Vn:PEqualNP.MetaComplexity.FanInTwo W6:=by
 intro g hg
 simp only [W6,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124791__k15_aux
open PEqualNP.Outside.V_meta_124791__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124791__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5949779058 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5949779058 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨W6, Vn, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Vq C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
