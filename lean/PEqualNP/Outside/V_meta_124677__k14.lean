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
namespace PEqualNP.Outside.V_meta_124677__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def j0:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>j0 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,j0 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,j0 k (nu - 1) (insert z av))
def k9:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>k9 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,k9 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,k9 u (un - 1) (insert z av0) av)
def Ad (e:Bool) (A:Finset α) (z:α):Prop :=
 match e with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def o6 (e:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Ad bop uop e A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def g8:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (o6 bop uop false s z s'/\g8 nu zs s') \/
   (0 < nu/\o6 bop uop true s z s'/\g8 (nu - 1) zs s')
variable {bop uop goal}
theorem y9 {k e nu2:ℕ} {av:Finset α} (h:j0 bop uop goal k e av) (f:e ≤ nu2) :
  j0 bop uop goal k nu2 av:=by
 induction k generalizing e nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip f)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,i,z,hz,ih tail f⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem A7 {k n e nu2:ℕ} {av:Finset α} (h:j0 bop uop goal k e av)
  (i:k ≤ n) (f:e ≤ nu2):j0 bop uop goal n nu2 av:=by
 have h1:j0 bop uop goal k nu2 av:=y9 h f
 induction i with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem A6 {k nu:ℕ} {f av2:Finset α} (h:j0 bop uop goal k nu f) (e:f ⊆ av2) :
  j0 bop uop goal k nu av2:=by
 induction k generalizing nu f av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,j,z,hz,tail⟩ | ⟨i,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,e ha,b,e hb,j,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
  . exact Or.inr (Or.inr ⟨i,a,e ha,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
theorem N5 {u un:ℕ} {e j av2:Finset α}
  (h:k9 bop uop u un e j) (f:av2 ⊆ j):k9 bop uop u un e av2:=by
 induction u generalizing un e with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,k,z,hz,tail⟩ | ⟨i,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,k,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨i,a,ha,z,hz,ih tail⟩)
theorem X6 {u un m mn:ℕ} {av0 av:Finset α}
  (hr:k9 bop uop u un av0 av) (hb:j0 bop uop goal m mn av) :
  j0 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using y9 (A6 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem W0 {u un:ℕ} {e av:Finset α} (h:k9 bop uop u un e av) :
 k9 bop uop (u+1) un e av:=Or.inl h
theorem W2 {u un:ℕ} {e av:Finset α} (h:k9 bop uop u un e av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (j:a≠b) (hz:z ∈ bop a b) :
  k9 bop uop (u+1) un e (insert z av):=by
 induction u generalizing un e with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,j,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,i,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,i,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨f,x,hx,w,hw,ih tail⟩)
theorem W3 {u un:ℕ} {e av:Finset α} (h:k9 bop uop u un e av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  k9 bop uop (u+1) (un+1) e (insert z av):=by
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
  (hr:k9 bop uop u un j s) (hs:o6 bop uop h s z s') :
  k9 bop uop (u+1) (un+h.toNat) j s':=by
 rcases hs with ⟨A,rest,i,_,e,rfl⟩
 have f:rest ⊆ s:=e ▸ Finset.subset_union_right
 cases h with
 | false =>
  rcases i with ⟨a,b,k,rfl,hz⟩
  have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  simpa using N5 (W2 hr ha hb k hz) (Finset.insert_subset_insert z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  simpa using N5 (W3 hr ha hz) (Finset.insert_subset_insert z f)
theorem V9 {e nu2:ℕ} {zs:List α} {s:Finset α}
  (h:g8 bop uop goal e zs s) (j:e ≤ nu2) :
  g8 bop uop goal nu2 zs s:=by
 induction zs generalizing e nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨i,f⟩ | ⟨hpos,i,f⟩⟩
  . exact ⟨s',Or.inl ⟨i,ih f j⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,i,ih f (by omega)⟩⟩
theorem O3 {k nu:ℕ} {av:Finset α} (h:j0 bop uop goal k nu av) :
  ∃ zs:List α,zs.length ≤ k/\∃ s ⊆ av,g8 bop uop goal nu zs s:=by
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
theorem V4 {nu:ℕ} {zs:List α} {s:Finset α} (h:g8 bop uop goal nu zs s) :
  j0 bop uop goal zs.length nu s:=by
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
theorem m5 {nu:ℕ} {zs:List α} {s:Finset α} (h:g8 bop uop goal nu zs s) :
  s.card ≤ zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,i⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,e,rfl,rfl⟩,i⟩⟩
  . have f:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=ih i;rw [Finset.card_insert_of_notMem f] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) rest;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;simp only [List.length_cons];omega
  . have f:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=ih i;rw [Finset.card_insert_of_notMem f] at ht;have hu:=Finset.card_union_le ({a}:Finset α) rest;simp only [Finset.card_singleton,List.length_cons] at hu ⊢;omega
theorem Fp (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:g8 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
theorem Fq (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:g8 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
theorem O0 (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:g8 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,e,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=m5 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) rest;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];simp only [List.length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih j hcard'
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases k a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . have i:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=m5 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) rest;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def E1 (e:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,Ad bop uop e A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def l6:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (E1 bop uop false ls s z s'/\l6 nu z zs s') \/
   (0 < nu/\E1 bop uop true ls s z s'/\l6 (nu - 1) z zs s')
variable {bop uop goal}
theorem m0 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:l6 bop uop goal nu ls zs s) :
  g8 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,f,_,hz,hs,hs'⟩,e⟩ | ⟨i,⟨A,rest,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',Or.inr ⟨i,⟨A,rest,f,hz,hs,hs'⟩,ih e⟩⟩
theorem Fx {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:l6 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  l6 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,k,l,e,hs,rfl⟩,j⟩ | ⟨_,⟨A,rest,k,_,e,hs,rfl⟩,j⟩⟩
  . have i:z ∉ rest:=fun hm=>e (hs ▸ Finset.mem_union_right _ hm)
    have ht:=m5 (m0 j);rw [Finset.card_insert_of_notMem i] at ht
    rcases k with ⟨a,b,m,rfl,hz⟩
    have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];rw [hs] at hc;simp only [List.length_cons] at hc;omega
    exact ⟨insert z rest,Or.inl ⟨⟨{a,b},rest,⟨a,b,m,rfl,hz⟩,l,e,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ rest:=fun hm=>e (hs ▸ Finset.mem_union_right _ hm)
    have ht:=m5 (m0 j);rw [Finset.card_insert_of_notMem i] at ht
    rcases k with ⟨a,rfl,_⟩
    have hu:=Finset.card_union_le ({a}:Finset ℕ) rest;rw [hs] at hc;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
lemma Gy {q p:Bool} {s0 s1 i2:Finset ℕ} {z1 z2:ℕ}
  (h1:o6 bop uop q s0 z1 s1) (h2:o6 bop uop p s1 z2 i2)
  (a1:¬ E1 bop uop p z1 s1 z2 i2) :
  (∃ s' ⊆ s0,o6 bop uop q s' z1 i2) \/
  (z2 < z1/\∃ sm,o6 bop uop p s0 z2 sm/\o6 bop uop q sm z1 i2):=by
 rcases h1 with ⟨A1,r1,y,k,hs0,hs1⟩
 rcases h2 with ⟨A2,r2,v,j,hs1',z⟩
 have aa:z1≠z2:=fun he=>j (hs1 ▸ he ▸ Finset.mem_insert_self _ _);have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  a1 ⟨A2,r2,v,hc,j,hs1',z⟩
 have i:z1 ∉ A2:=fun hm=>o (Or.inr (Or.inl hm));have ab:z2 < z1:=by
  have hle:z2 ≤ z1:=Nat.le_of_not_lt (fun h=>o (Or.inr (Or.inr h)));omega
 have t:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _;exact (Finset.mem_union.mp hm).resolve_left i
 let Q:=r2.erase z1
 have u:z1 ∉ Q:=Finset.notMem_erase z1 r2;have f:r2=insert z1 Q:=(Finset.insert_erase t).symm;have m:z1 ∉ r1:=fun hm=>k (hs0 ▸ Finset.mem_union_right _ hm);have e:r1=A2 ∪ Q:=by
  ext x
  have a2:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [← hs1,hs1',← f]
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
def B9:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\B9 xs ys)
 | _,_=>False
lemma Fw (e:List ℕ) {xs ys:List ℕ} (h:B9 xs ys) :
  B9 (e++xs) (e++ys):=by
 induction e with
 | nil=>exact h
 | cons a e ih=>exact Or.inr ⟨rfl,ih⟩
lemma Hk:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ B9 ys xs:=by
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
   | cons a tl=>exact ⟨a,tl,Nat.succ.inj f,hP⟩
  let a0:=Nat.find e
  have ha0:∃ tl:List ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec e;obtain ⟨tl0,i,l,h⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp [i],l,fun ys k m j=>?_⟩
  cases ys with
  | nil=>simp at k
  | cons b yt =>
   rcases j with n | ⟨rfl,hlex'⟩
   . exact Nat.find_min e n ⟨yt,Nat.succ.inj k,m⟩
   . exact h yt (Nat.succ.inj k) m hlex'
def p8 (f:ℕ->ℕ->Finset ℕ) (e:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (o6 f e false s0 z sm/\p8 f e un zs sm s) \/
   (0 < un/\o6 f e true s0 z sm/\p8 f e (un - 1) zs sm s)
lemma Gj {u1 u2:ℕ} {p q:List ℕ} {s0 s1 i2:Finset ℕ}
  (h1:p8 bop uop u1 p s0 s1) (h2:p8 bop uop u2 q s1 i2) :
  p8 bop uop (u1+u2) (p++q) s0 i2:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Gz {un:ℕ} {e:Bool} {p:List ℕ} {s0 s1 i2:Finset ℕ} {z:ℕ}
  (h1:p8 bop uop un p s0 s1) (h2:o6 bop uop e s1 z i2) :
  p8 bop uop (un+e.toNat) (p++[z]) s0 i2:=by
 apply Gj h1
 cases e with
 | false=>exact ⟨i2,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨i2,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Fi {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:p8 bop uop u1 p s0 s1) (h2:g8 bop uop goal u2 q s1) :
  g8 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Ft {un:ℕ} {p:List ℕ} {f s0 s:Finset ℕ}
  (l:s0 ⊆ f) (h:p8 bop uop un p s0 s) :
  k9 bop uop p.length un f s:=by
 have go:∀ (p:List ℕ) (u e un1:ℕ) (s1 i2:Finset ℕ),
   k9 bop uop u e f s1->p8 bop uop un1 p s1 i2 ->
   k9 bop uop (u+p.length) (e+un1) f i2:=by
  intro p;induction p with
  | nil =>
   intro u e un1 s1 i2 hr i
   rcases i with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u e un1 s1 i2 hr i
   rcases i with ⟨sm,⟨k,j⟩ | ⟨hpos,k,j⟩⟩
   . have hr':=V8 hr k
     have res:=ih (u+1) e un1 sm i2 (by simpa using hr') j
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=V8 hr k
     have res:=ih (u+1) (e+1) (un1 - 1) sm i2 (by simpa using hr') j
     have m:(e+1)+(un1 - 1)=e+un1:=by omega
     rw [m] at res;simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s l h
lemma Fk:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (h s:Finset ℕ),
  p8 bop uop un (L++[z1]) h s ->
  ∃ (i:Bool) (e:ℕ) (f:Finset ℕ),
   e+i.toNat=un/\p8 bop uop e L h f/\o6 bop uop i f z1 s:=by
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
lemma Gh {k t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (a2:∀ zs,zs.length < t->∀ s ⊆ av0,¬ g8 bop uop goal k zs s)
  (a1:∀ ys,ys.length=t->(∃ s' ⊆ av0,g8 bop uop goal k ys s')->¬ B9 ys full_zs) :
  ∀ (o:List ℕ) (p:List ℕ) (h f:ℕ) (s:Finset ℕ),
   h+f ≤ k ->
   p++o=full_zs ->
   full_zs.length=t ->
   p8 bop uop h p s0 s ->
   g8 bop uop goal f o s ->
   l6 bop uop goal f (p.getLastD 0) o s:=by
 intro o;induction o with
 | nil=>intro p h f s _ _ _ _ al;exact al
 | cons z2 o ih =>
  intro p h f s hsum j x n al;have r:∀ (m:Bool) (i:ℕ) (s_next:Finset ℕ),
    m.toNat+i ≤ f ->
    o6 bop uop m s z2 s_next ->
    g8 bop uop goal i o s_next ->
    E1 bop uop m (p.getLastD 0) s z2 s_next /\
    l6 bop uop goal i z2 o s_next:=by
   intro m i s_next hnu2 q e;have ai:E1 bop uop m (p.getLastD 0) s z2 s_next:=by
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
      Fk prev_rev.reverse h z1 s0 s (hp ▸ n)
     rcases Gy ao q hnot with ⟨s',hs'sub,l⟩ | ⟨av,sm,ac,ab⟩
     . have ah:k9 bop uop prev_rev.reverse.length u_prev av0 s' :=
        N5 (Ft hs0 u) hs'sub
       have v:g8 bop uop goal (isU1.toNat+i) (z1::o) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨l,by simpa using e⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,l,by simpa using e⟩⟩
       have ak:j0 bop uop goal (1+o.length) (isU1.toNat+i) s':=by
        simpa [Nat.add_comm] using V4 v
       have af:j0 bop uop goal (prev_rev.reverse.length+(1+o.length)) k av0 :=
        y9 (X6 ah ak) (by omega)
       obtain ⟨zs',hzs'_le,s_w,ap,ag⟩:=O3 af;have aj:zs'.length < t:=by
        rw [← j,hp] at x;simp only [List.length_append,List.length_cons,List.length_nil] at x;omega
       exact a2 zs' aj s_w ap ag
     . let ys:=prev_rev.reverse++(z2::z1::o)
       have z:g8 bop uop goal (m.toNat+(isU1.toNat+i)) (z2::z1::o) s_prev:=by
        have h1:g8 bop uop goal (isU1.toNat+i) (z1::o) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨ab,by simpa using e⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,ab,by simpa using e⟩⟩
        cases m with
        | false=>exact ⟨sm,Or.inl ⟨ac,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,ac,by simpa using h1⟩⟩
       have ae:g8 bop uop goal k ys s0 :=
        V9 (Fi u z) (by omega)
       have aa:ys.length=t:=by
        rw [← j,hp] at x;simp only [ys,List.length_append,List.length_cons,List.length_nil] at x ⊢;omega
       have ar:B9 ys full_zs:=by
        have an:full_zs=prev_rev.reverse++(z1::z2::o):=by rw [← j,hp];simp
        rw [an];exact Fw prev_rev.reverse (Or.inl av)
       exact a1 ys aa ⟨s0,hs0,ae⟩ ar
   have hreach':p8 bop uop (h+m.toNat) (p++[z2]) s0 s_next:=Gz n q;have heq':(p++[z2])++o=full_zs:=by simpa [List.append_assoc] using j
   have hlast':(p++[z2]).getLastD 0=z2:=by simp
   have htl_por:=ih (p++[z2]) (h+m.toNat) i s_next (by omega) heq' x hreach' e
   rw [hlast'] at htl_por;exact ⟨ai,htl_por⟩
  rcases al with ⟨s_next,⟨q,e⟩ | ⟨aq,q,e⟩⟩
  . obtain ⟨am,ad⟩:=r false f s_next (by simp) q e
    exact ⟨s_next,Or.inl ⟨am,ad⟩⟩
  . obtain ⟨am,ad⟩:=r true (f - 1) s_next (by simp;omega) q e
    exact ⟨s_next,Or.inr ⟨aq,am,ad⟩⟩
theorem Hc {k nu:ℕ} {j:Finset ℕ} (h:j0 bop uop goal k nu j) :
  ∃ zs:List ℕ,zs.length ≤ k/\∃ s ⊆ j,l6 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,p,s0,hs0,l⟩:=O3 h;have n:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ j,g8 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,l⟩
 let t:=Nat.find n
 have m:t ≤ k:=le_trans (Nat.find_min' n ⟨zs0,rfl,s0,hs0,l⟩) p;have i:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ j,g8 bop uop goal nu zs s:=Nat.find_spec n;have f:∀ zs,zs.length < t->∀ s ⊆ j,¬ g8 bop uop goal nu zs s:=by
  intro zs q s hs o;exact Nat.find_min n q ⟨zs,rfl,s,hs,o⟩
 obtain ⟨zs,e,⟨s,hs,o⟩,hlex_min⟩ :=
  Hk t (fun xs=>∃ s ⊆ j,g8 bop uop goal nu xs s) i
 refine ⟨zs,e ▸ m,s,hs,?_⟩;have hpor:=Gh hs f hlex_min zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ o
 simpa using hpor
end Por
section Lists
theorem Mi {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem Mx {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem l3 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Mi L f c h1 h2
theorem b6 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Mx L f s c h1 h2
theorem b7 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Mk {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem I2 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Z7 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
  ∃ l0 l1 post,ws=l0++(a::(l1++(b::post)))\/ws=l0++(b::(l1++(a::post))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only [List.mem_cons] at ha hb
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
lemma g3 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma g5 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma p9 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem c8 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def X (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma J4 (x l:ℕ):X x l=(x/64^l) % 64:=by
 unfold X;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma n0 (x:ℕ):X x 0=x % 64:=by rw [J4];simp
lemma m9 (x l:ℕ):X x (l+1)=X (x/64) l:=by
 rw [J4,J4,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma r0 (x y l:ℕ):X (x&&&y) l=X x l&&&X y l:=by
 unfold X;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma n1 (x y l:ℕ):X (x|||y) l=X x l|||X y l:=by
 unfold X;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma N6:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,X x l+X y l < 64) ->
  x+y < 64^L/\∀ l < L,X (x+y) l=X x l+X y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:x % 64+y % 64 < 64:=by simpa [n0] using e 0 (Nat.zero_lt_succ L)
  have f:∀ l < L,X (x/64) l+X (y/64) l < 64:=fun l hl=>by
   simpa [m9] using e (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [n0,n0,n0,i]
    | succ l=>rw [m9,m9,m9,j];exact h l (Nat.lt_of_succ_lt_succ hl)
lemma j8:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,X y l ≤ X x l) ->
  x - y < 64^L/\∀ l < L,X (x - y) l=X x l - X y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have p:x=0:=by simp at hx;omega
  have o:y=0:=by simp at hy;omega
  subst p o;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy n;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:y % 64 ≤ x % 64:=by simpa [n0] using n 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,X (y/64) l ≤ X (x/64) l:=fun l hl=>by
   simpa [m9] using n (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have hge_div:y/64 ≤ x/64:=by
   by_contra m
   have q:x/64 < y/64:=Nat.lt_of_not_le m
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,X b l ≤ X a l)->b ≤ a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64 ≤ a % 64:=by simpa [n0] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [m9] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [n0,n0,n0,i]
  | succ l=>rw [m9,m9,m9,j];exact f l (Nat.lt_of_succ_lt_succ hl)
def e5:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*e5 L
def j6 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j6 K rest
lemma q8:∀ (L x:ℕ),x < 64^L ->
  (x&&&e5 L=e5 L<->∀ l < L,32 ≤ X x l):=by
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
       . simp only [hr,decide_true,Bool.true_and];rw [← Nat.testBit_land,h]
       . simp [hr]
     . apply Nat.eq_of_testBit_eq;intro r
       have e:(64:ℕ)=2^6:=by decide
       rw [Nat.testBit_land,e,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,← Nat.testBit_land,h]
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
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32 ≤ v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [n0];exact h0
    | succ l=>rw [m9];exact k l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [n0] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [m9] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma I5 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K ≤ 30) (h:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 19+K) :
  j6 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,X (j6 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j6],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=h p (by simp)
  obtain ⟨hlt,e⟩:=ih (fun q hq=>h q (List.mem_cons_of_mem _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold j6;refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [n0];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [m9];have f:((32+K - p.2)+64*j6 K rest)/64=j6 K rest:=by omega
     rw [f];simpa [List.getD_cons_succ] using e l (Nat.lt_of_succ_lt_succ hl)
lemma q7 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Q9 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u|||v) ≤ 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma J7 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u&&&v) ≤ 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Hn {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Gr {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Hb {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Ho {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u|||x)|||(v&&&y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Hv {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u&&&x)|||(v|||y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma q1 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def l8:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*l8 n
lemma O7 (L:ℕ):l8 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold l8;rw [Nat.pow_succ,Nat.mul_comm];omega
lemma D5 (L l:ℕ) (hl:l < L):X (l8 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold l8
  cases l with
  | zero=>rw [n0];omega
  | succ l =>
   rw [m9];have e:(1+64*l8 L)/64=l8 L:=by omega
   rw [e];exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma Fj (L:ℕ):e5 L=32*l8 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold e5 l8;rw [ih];omega
lemma Gt (L:ℕ):Nat.shiftRight (e5 L) 5=l8 L:=by
 change (e5 L)>>>5=l8 L;rw [Nat.shiftRight_eq_div_pow,Fj];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma E5 (x y l:ℕ):X (x^^^y) l=X x l^^^X y l:=by
 unfold X;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Y1 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma W7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,X x l=X y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:x % 64=y % 64:=by simpa [n0] using e 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [m9] using e (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Hw {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d ≤ 1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Ie {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d ≤ 1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma P0 (a b:ℕ):a ≤ a|||b:=by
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
lemma O6 (a b:ℕ):a&&&b ≤ a:=by
 have h:a=(a&&&b)|||a:=by
  apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact P0 (a&&&b) a
lemma W8 (a b:ℕ):a&&&b ≤ b:=by
 rw [Nat.and_comm];exact O6 b a
end BitPacked
section MaskOps
def d7 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f0 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def i6 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Z3 (M a b:ℕ):d7 M a b=d7 M b a:=by
 simp [d7,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma p7 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma q4 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma E2 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma w6 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma W4 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:i6 M' av (a&&&M')) (hb:i6 M' av (b&&&M'))
  (hz:z ∈ d7 M a b) :
  i6 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ d7 M' a' b'):=by
 simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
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
     . rw [q4] at h0 h1 ⊢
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
lemma W5 {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:i6 M' av (a&&&M')) (hz:z ∈ f0 M a) :
  i6 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ f0 M' a'):=by
 simp only [f0,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [E2 e]
 rcases ha with ha0 | h | f
 . left;right;left;simp [ha0]
 . left;left;simp [h]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',f,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def e8 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma q9 (M' w:ℕ):e8 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold e8;simp
theorem N3 {M M' target:ℕ} (v:M'&&&M=M')
  (ad:target&&&M'≠0) (ac:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   g8 (d7 M) (f0 M) target nu zs s ->
   (∀ w ∈ s,i6 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>e8 M' w=true)).card ≤ zs.length /\
    j0 (d7 M') (f0 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av y i;change s={target} at y;subst y;have af:e8 M' target=false:=by
   cases h:e8 M' target
   . rfl
   . rcases (q9 M' target).mp h with h0 | h1
     . exact absurd h0 ad
     . exact absurd h1 ac
  have ag:({target}:Finset ℕ).filter (fun w=>e8 M' w=true)=∅:=by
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
    have f:∀ w ∈ rest,i6 M' av (w&&&M'):=fun w hw =>
     i w (hs ▸ Finset.mem_union_right _ hw)
    have o:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have u:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=i a o;have hb_inv:=i b u;have e:(s.filter (fun w=>e8 M' w=true)).card ≤
      (rest.filter (fun w=>e8 M' w=true)).card +
      (if e8 M' a=true then 1 else 0)+(if e8 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union];have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>e8 M' w=true))
      (rest.filter (fun w=>e8 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>e8 M' w=true)).card ≤
       (if e8 M' a=true then 1 else 0)+(if e8 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton];split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>e8 M' w=true)).card =
      (rest.filter (fun w=>e8 M' w=true)).card+(if e8 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert];split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>a1 (Finset.mem_filter.mp hm).1)]
     . simp
    have p:e8 M' a=true->e8 M' b=true->e8 M' z=true:=by
     intro k n;rw [q9] at k n ⊢;simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [p7]
       rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [q4]
       rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases q:e8 M' a=true\/e8 M' b=true\/e8 M' z=true
    . have j:i6 M' av (z&&&M'):=by
       rcases q with k | n | hfz
       . rcases (q9 M' a).mp k with h0 | h1
         . simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [p7,h0];left;simp
           . rw [q4,h0,Nat.zero_or];exact hb_inv
         . simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [p7,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [q4,h1,Nat.or_comm,w6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (q9 M' b).mp n with h0 | h1
         . simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [p7,h0];left;simp
           . rw [q4,h0,Nat.or_zero];exact ha_inv
         . simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [p7,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [q4,h1,w6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (q9 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,i6 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z rest) av r hinv';refine ⟨m',?_,hb'⟩;simp only [List.length_cons]
      cases k:e8 M' a <;> cases n:e8 M' b
      . simp only [k,n,Bool.false_eq_true,↓reduceIte] at e hcard_s';omega
      . simp only [k,n,Bool.false_eq_true,↓reduceIte] at e hcard_s';omega
      . simp only [k,n,Bool.false_eq_true,↓reduceIte] at e hcard_s';omega
      . have hfz:=p k n
        simp only [k,n,hfz,↓reduceIte] at e hcard_s';omega
    . push Not at q
      obtain ⟨k,n,hfz⟩:=q;have hfa':e8 M' a=false:=Bool.eq_false_iff.mpr k;have hfb':e8 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':e8 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at e hcard_s'
      rcases W4 av ha_inv hb_inv hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,i6 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) av r hinv';exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,i6 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) (insert (z&&&M') av) r hinv';exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have a1:z ∉ rest:=fun hm=>t (hs ▸ Finset.mem_union_right _ hm)
    have f:∀ w ∈ rest,i6 M' av (w&&&M'):=fun w hw =>
     i w (hs ▸ Finset.mem_union_right _ hw)
    have o:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=i a o;have aa:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1);have l:e8 M' z=e8 M' a:=by
     rw [aa,Bool.eq_iff_iff,q9,q9,E2 v];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have e:(s.filter (fun w=>e8 M' w=true)).card ≤
      (rest.filter (fun w=>e8 M' w=true)).card+(if e8 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton];have hu:=Finset.card_union_le (if e8 M' a=true then {a} else ∅)
      (rest.filter (fun w=>e8 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>e8 M' w=true)).card =
      (rest.filter (fun w=>e8 M' w=true)).card+(if e8 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,l];split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>a1 (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases k:e8 M' a=true
    . have j:i6 M' av (z&&&M'):=by
       rcases (q9 M' z).mp (l ▸ k) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,i6 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av r hinv';exact ⟨m',by simp only [List.length_cons];omega,y9 hb' (by omega)⟩
    . rcases W5 v av ha_inv hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,i6 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av r hinv';exact ⟨m',by simp only [List.length_cons];omega,y9 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z rest,i6 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) (insert (z&&&M') av) r hinv';exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inr ⟨ab,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def t6:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*t6 l
theorem Q4 (l:List Bool) (i:ℕ):(t6 l).testBit i=l.getD i false:=by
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
lemma K4 (w p:ℕ):Nat.beq (Nat.land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [Bool.not_false,beq_iff_eq];apply Nat.eq_of_testBit_eq;intro k
   rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [Bool.not_true,beq_eq_false_iff_ne];intro h0
   have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def p6 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (Nat.beq (Nat.land w (Nat.pow 2 pq.1)) 0)) pairs
def p5 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (Nat.beq (Nat.land w (Nat.pow 2 pq.2)) 0)) pairs
lemma Qm (pairs:List (ℕ×ℕ)) (w:ℕ):p6 pairs w=t6 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (p6 tl w))) (Nat.mul 2 (p6 tl w)) (Nat.beq (Nat.land w (Nat.pow 2 pq.1)) 0)=_;rw [K4,ih,List.map_cons,t6];cases w.testBit pq.1 <;> simp
lemma Ql (pairs:List (ℕ×ℕ)) (w:ℕ):p5 pairs w=t6 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (p5 tl w))) (Nat.mul 2 (p5 tl w)) (Nat.beq (Nat.land w (Nat.pow 2 pq.2)) 0)=_;rw [K4,ih,List.map_cons,t6];cases w.testBit pq.2 <;> simp
lemma X9 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma q3 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p6 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [Qm,Q4,X9]
lemma q2 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p5 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [Ql,Q4,X9]
lemma Ng (pairs:List (ℕ×ℕ)) (a b:ℕ):p6 pairs (a&&&b)=p6 pairs a&&&p6 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,q3,q3,q3];split_ifs <;> simp
lemma Oy (pairs:List (ℕ×ℕ)) (a b:ℕ):p6 pairs (a|||b)=p6 pairs a|||p6 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,q3,q3,q3];split_ifs <;> simp
lemma Nd (pairs:List (ℕ×ℕ)) (a b:ℕ):p5 pairs (a&&&b)=p5 pairs a&&&p5 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,q2,q2,q2];split_ifs <;> simp
lemma Nn (pairs:List (ℕ×ℕ)) (a b:ℕ):p5 pairs (a|||b)=p5 pairs a|||p5 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,q2,q2,q2];split_ifs <;> simp
lemma Nh {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  p6 pairs (M^^^a)=(2^pairs.length - 1)^^^p6 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,q3,q3]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Nf {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  p5 pairs (M^^^a)=(2^pairs.length - 1)^^^p5 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,q2,q2]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def E7 (M target:ℕ) (e:List ℕ):List (ℕ×ℕ) :=
 (e.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (e.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def Q5 (pq:ℕ×ℕ):Bool :=
 Nat.beq (pq.1/6) (pq.2/6)||Nat.beq (pq.1 % 6) (pq.2 % 6)
def r5 (M target:ℕ) (e:List ℕ):List (ℕ×ℕ) :=
 let pos:=e.filter fun b=>M.testBit b&&target.testBit b
 let neg:=e.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Q5 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Q5 (p,q)).map fun q=>(p,q))
lemma O5 (M target:ℕ) (e:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ r5 M target e<->pq ∈ E7 M target e:=by
 simp only [r5,E7,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Q5 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma P6 (M target:ℕ) (e:List ℕ) :
  ∀ pq ∈ r5 M target e,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq f;rw [O5] at f;simp only [E7,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at f
 rcases f with ⟨p,⟨_,k,i⟩,q,⟨_,j,h⟩,rfl⟩
 exact ⟨k,i,j,h⟩
end Encoding
structure B where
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
structure g6 where
 ls:ℕ
 pz:ℕ
 ws:List B
 deriving DecidableEq
inductive l9 where
 | nil:l9
 | cons:B->ℕ->l9->l9
inductive d4 where
 | nil:d4
 | cons:B->ℕ->ℕ->d4->d4
inductive c0 where
 | nil:c0
 | cons:B->Bool->ℕ->c0->c0
section FastEval
def e2 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def H6 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
theorem a4 (n:ℕ) (f:ℕ->Bool):e2 n f=f n:=rfl
theorem x9 {α:Type} (n:ℕ) (f:ℕ->α):H6 n f=f n:=rfl
theorem c5 (x y:Bool):Bool.rec (motive:=fun _=>Bool) y true x=(x||y):=by cases x <;> rfl
lemma n3 (x y:Bool):(if x=true then true else y)=(x||y):=by cases x <;> rfl
lemma f4 {c t:Bool} (h:Bool.rec (motive:=fun _=>Bool) false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma f7 {c t:Bool} (hc:c=true) (ht:t=true) :
 Bool.rec (motive:=fun _=>Bool) false t c=true:=by rw [hc];exact ht
def g4 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def x8 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Ni (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):g4 ls a b s=true:=by
 unfold g4;simp only [c8]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Ms (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):x8 ls a s=true:=by
 unfold x8;simp only [c8]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem m6 (ls a b s:ℕ):g4 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold g4;simp only [c8]
 by_cases h0:Nat.beq ls 0=true
 . simp [h0,Nat.beq_eq.mp h0]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have h0':ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   by_cases ha:Nat.beq a ls=true
   . simp [ha,Nat.beq_eq.mp ha]
   . simp only [ha,Bool.false_eq_true,↓reduceIte]
     have ha':a≠ls:=fun he=>ha (Nat.beq_eq.mpr he)
     by_cases hb:Nat.beq b ls=true
     . simp [hb,Nat.beq_eq.mp hb]
     . simp only [hb,Bool.false_eq_true,↓reduceIte]
       have hb':b≠ls:=fun he=>hb (Nat.beq_eq.mpr he)
       cases hble:Nat.ble s ls
       . have e:ls < s:=by
          by_contra hge
          have:Nat.ble s ls=true:=Nat.ble_eq.mpr (by omega)
          rw [this] at hble;cases hble
         simp [h0',ha',hb',e]
       . have hle:s ≤ ls:=Nat.ble_eq.mp hble
         simp [h0',ha',hb',show ¬ ls < s by omega]
def d5 (d:Bool) (w:B):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a6 (d:Bool) (ws:List B):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (d5 d w) ih) ws
theorem x4 (d:Bool):a6 d []=0:=rfl
theorem m1 (d:Bool) (w:B) (ws:List B):a6 d (w::ws)=(d5 d w)|||a6 d ws:=rfl
theorem w7 (d:Bool) (l1 l2:List B):a6 d (l1++l2)=a6 d l1|||a6 d l2:=by
 induction l1 with
 | nil=>simp [x4]
 | cons x xs ih=>simp [m1,ih,Nat.or_assoc]
theorem P2 (d:Bool) (l:List B):a6 d l.reverse=a6 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [List.reverse_cons,w7,ih,m1,m1,x4,Nat.or_zero,Nat.or_comm]
theorem k0 (d:Bool) (ws:List B) (r:ℕ) :
  (a6 d ws).testBit r=ws.any (fun w=>(d5 d w).testBit r):=by
 induction ws with
 | nil=>simp [x4]
 | cons w ws ih=>simp [m1,ih]
def O (ws:List B):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def U (ws:List B):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
def C3 (d:Bool):List B->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=C3 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,i2::_=>Nat.lor (d5 d w2) i2::rest
  | _,[]=>[0]
theorem Ko (d:Bool):∀ ws:List B,
  C3 d ws=match ws with | []=>[] | _::tl=>a6 d tl::C3 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold C3
   simp only [ih];rfl
theorem k8 (ws:List B):O ws=a6 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (O ws)=Nat.lor w.s0 (a6 false ws);rw [ih]
theorem j7 (ws:List B):U ws=a6 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (U ws)=Nat.lor w.s1 (a6 true ws);rw [ih]
def p4:List B->l9
 | []=>.nil
 | w::tl=>.cons w (O tl) (p4 tl)
def d6:List B->d4
 | []=>.nil
 | w::tl=>.cons w (U tl) (O tl) (d6 tl)
noncomputable def B8 (l:l9):List B :=
 l9.rec (motive:=fun _=>List B) [] (fun w _ _ ih=>w::ih) l
noncomputable def i3 (l:d4):List B :=
 d4.rec (motive:=fun _=>List B) [] (fun w _ _ _ ih=>w::ih) l
theorem O4 (ws:List B):B8 (p4 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::B8 (p4 tl)=w::tl;rw [ih]
theorem j3 (ws:List B):i3 (d6 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::i3 (d6 tl)=w::tl;rw [ih]
def R5 (ws:List B) (k:ℕ->d4->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->ℕ->d4->Bool)->Bool)
  (fun k=>k 0 0 .nil)
  (fun w _ ih k =>
   ih fun suf0 suf1 tl =>
    let nsuf0:=Nat.lor w.s0 suf0;
    let nsuf1:=Nat.lor w.s1 suf1;
     k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
  ws (fun suf0 _ l2=>k suf0 l2)
theorem Z6 (ws:List B) (k:ℕ->d4->Bool) :
  R5 ws k=k (O ws) (d6 ws):=by
 have go:∀ (l:List B) (k2:ℕ->ℕ->d4->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->d4->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let f:=Nat.lor w.s0 suf0;
      let e:=Nat.lor w.s1 suf1;
       k f e (.cons w suf1 suf0 tl))
    l k2=k2 (O l) (U l) (d6 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [a4];rfl
 exact go ws (fun suf0 _ l2=>k suf0 l2)
def e9 (pz e:ℕ):List B->c0
 | []=>.nil
 | w::tl=>.cons w (Nat.beq (Nat.land (Nat.sub pz w.c) e) e) (U tl) (e9 pz e tl)
noncomputable def m2 (l:c0):List B :=
 c0.rec (motive:=fun _=>List B) [] (fun w _ _ _ ih=>w::ih) l
theorem m8 (pz e:ℕ) (ws:List B):m2 (e9 pz e ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::m2 (e9 pz e tl)=w::tl;rw [ih]
def Ac (pz e:ℕ) (ws:List B) (k:ℕ->c0->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->ℕ->c0->Bool)->Bool)
  (fun k=>k 0 0 .nil)
  (fun w _ ih k =>
   ih fun suf0 suf1 tl =>
    let nsuf0:=Nat.lor w.s0 suf0;
    let nsuf1:=Nat.lor w.s1 suf1;
    Bool.rec (motive:=fun _=>Bool)
     (k nsuf0 nsuf1 (.cons w false suf1 tl))
     (k nsuf0 nsuf1 (.cons w true suf1 tl))
     (Nat.beq (Nat.land (Nat.sub pz w.c) e) e))
  ws (fun suf0 _ l1k=>k suf0 l1k)
theorem Z2 (pz e:ℕ) (ws:List B) (k:ℕ->c0->Bool) :
  Ac pz e ws k=k (O ws) (e9 pz e ws):=by
 have go:∀ (l:List B) (k2:ℕ->ℕ->c0->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->c0->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let i:=Nat.lor w.s0 suf0;
      let f:=Nat.lor w.s1 suf1;
      Bool.rec (motive:=fun _=>Bool)
       (k i f (.cons w false suf1 tl))
       (k i f (.cons w true suf1 tl))
       (Nat.beq (Nat.land (Nat.sub pz w.c) e) e))
    l k2=k2 (O l) (U l) (e9 pz e l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih]
   cases h:Nat.beq (Nat.land (Nat.sub pz w.c) e) e <;> simp only [e9,O,U,h]
 exact go ws (fun suf0 _ l1k=>k suf0 l1k)
def K1 (ws:List B) (k:ℕ->l9->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->l9->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun suf0 tl=>let ns:=Nat.lor w.s0 suf0;k ns (.cons w suf0 tl))
  ws k
theorem J8 (ws:List B):∀ k,K1 ws k=k (O ws) (p4 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change K1 tl _=_;rw [ih];simp only [a4];rfl
def f2:List B->ℕ
 | []=>0
 | w::tl=>w.s1|||f2 tl
def f9:List B->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f2 tl)|||f9 tl
lemma J1 (l1 l2:List B):f2 (l1++l2)=f2 l1|||f2 l2:=by
 induction l1 with
 | nil=>simp [f2]
 | cons w tl ih=>simp [f2,ih,Nat.or_assoc]
lemma Q2 (l1 l2:List B):f9 (l1++l2)=(f2 l1&&&f2 l2)|||f9 l1|||f9 l2:=by
 induction l1 with
 | nil=>simp [f2,f9]
 | cons w tl ih =>
  simp only [List.cons_append,f9,f2,J1,ih];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases w.s1.testBit r <;> cases (f2 tl).testBit r <;> cases (f2 l2).testBit r <;> cases (f9 tl).testBit r <;> cases (f9 l2).testBit r <;> rfl
lemma P8 (l:List B):f2 l.reverse=f2 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,J1,ih];simp [f2,Nat.or_comm]
lemma Y5 (l:List B):f9 l.reverse=f9 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [List.reverse_cons,Q2,P8,ih];simp only [f2,f9,Nat.or_zero,Nat.and_zero];rw [Nat.and_comm,Nat.or_comm]
lemma Y6 (ws:List B) (r:ℕ) :
  (f2 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f2]
 | cons w tl ih=>simp [f2,ih]
lemma I3 (ws:List B) (r:ℕ) :
  (f9 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [f9,Nat.testBit_lor,Nat.testBit_land,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h
  rcases List.mem_cons.mp f with rfl | hw1' <;> rcases List.mem_cons.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f2 tl).testBit r=true:=by
     rw [Y6,List.any_eq_true];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f2 tl).testBit r=true:=by
     rw [Y6,List.any_eq_true];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def t8 (ws:List B) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ ih s d=>ih (Nat.lor s w.s1) (Nat.lor d (Nat.land s w.s1)))
  ws s d
lemma z3 (ws:List B):∀ s d k,
  t8 ws s d k=k (s|||f2 ws) (d|||(s&&&f2 ws)|||f9 ws):=by
 induction ws with
 | nil=>intro s d k;simp [t8,f2,f9]
 | cons w tl ih =>
  intro s d k;change t8 tl (Nat.lor s w.s1) (Nat.lor d (Nat.land s w.s1)) k=_;rw [ih]
  congr 1
  . simp only [f2,g5,Nat.or_assoc]
  . simp only [f2,f9,g5,g3]
    apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f2 tl).testBit r <;> cases (f9 tl).testBit r <;> rfl
noncomputable def Z4 (ws:d4) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 d4.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ _ _ ih s d=>ih (Nat.lor s w.s1) (Nat.lor d (Nat.land s w.s1)))
  ws s d
lemma Hy (ws:d4):∀ s d k,Z4 ws s d k=t8 (i3 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def C1 (e:ℕ) (w:B):Bool :=
 Nat.beq (Nat.land e w.s0) 0||Nat.beq (Nat.land e w.a0) 0
def v3 (e:ℕ) (w:B):ℕ :=
 if Nat.beq (Nat.land e w.s0) 0 then
  (if Nat.beq (Nat.land e w.a0) 0 then w.s1 else w.a0)
 else w.s0
def m3 (e:ℕ):List B->ℕ
 | []=>0
 | w::tl=>v3 e w|||m3 e tl
lemma O8 (e:ℕ) (l1 l2:List B) :
  m3 e (l1++l2)=m3 e l1|||m3 e l2:=by
 induction l1 with
 | nil=>simp [m3]
 | cons w tl ih=>simp [m3,ih,Nat.or_assoc]
lemma X4 (e:ℕ) (l:List B):m3 e l.reverse=m3 e l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,O8,ih];simp [m3,Nat.or_comm]
lemma Hf (e:ℕ) (ws:List B) (r:ℕ) :
  (m3 e ws).testBit r=ws.any (fun w=>(v3 e w).testBit r):=by
 induction ws with
 | nil=>simp [m3]
 | cons w tl ih=>simp [m3,ih]
def n2 (e:ℕ) (ws:List B) (f:ℕ) (k:ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ ih f =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (Nat.lor f w.s0)) (Nat.beq (Nat.land e w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (Nat.lor f w.a0)) (ih (Nat.lor f w.s1)) (Nat.beq (Nat.land e w.a0) 0))
    (Nat.beq (Nat.land e w.s0) 0))
  ws f
lemma Q0 (e:ℕ) (ws:List B):∀ f k,
  n2 e ws f k=(ws.all (C1 e)&&k (f|||m3 e ws)):=by
 induction ws with
 | nil=>intro f k;simp [n2,m3]
 | cons w tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (n2 e tl (Nat.lor f w.s0) k) (Nat.beq (Nat.land e w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (n2 e tl (Nat.lor f w.a0) k) (n2 e tl (Nat.lor f w.s1) k) (Nat.beq (Nat.land e w.a0) 0))
   (Nat.beq (Nat.land e w.s0) 0)=_
  simp only [c8,ih,List.all_cons,C1,v3,m3,g5,Nat.or_assoc]
  cases Nat.beq (Nat.land e w.s0) 0 <;> cases Nat.beq (Nat.land e w.a0) 0 <;> simp
noncomputable def F1 (e:ℕ) (ws:d4) (f:ℕ) (k:ℕ->Bool):Bool :=
 d4.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ _ _ ih f =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (Nat.lor f w.s0)) (Nat.beq (Nat.land e w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (Nat.lor f w.a0)) (ih (Nat.lor f w.s1)) (Nat.beq (Nat.land e w.a0) 0))
    (Nat.beq (Nat.land e w.s0) 0))
  ws f
lemma Hx (e:ℕ) (ws:d4):∀ f k,F1 e ws f k=n2 e (i3 ws) f k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (F1 e tl (Nat.lor f w.s0) k) (Nat.beq (Nat.land e w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (F1 e tl (Nat.lor f w.a0) k) (F1 e tl (Nat.lor f w.s1) k) (Nat.beq (Nat.land e w.a0) 0))
   (Nat.beq (Nat.land e w.s0) 0)=_
  simp only [ih];rfl
def p0 (e:ℕ) (ws:List B):Bool :=
 t8 ws 0 0 fun _ d =>
  let once:=Nat.xor e d;
   n2 once ws 0 fun cov=>Nat.beq cov e
lemma Q1 (e:ℕ) (ws:List B) :
  p0 e ws=(ws.all (C1 (e^^^f9 ws))&&Nat.beq (m3 (e^^^f9 ws) ws) e):=by
 unfold p0;rw [z3,Q0];simp [p9]
noncomputable def I8 (l i h f:ℕ) (j k:List B) (e:d4):Bool :=
 t8 j h 0 fun s1 d1 =>
 t8 k s1 d1 fun i2 d2 =>
 Z4 e i2 d2 fun _ d3 =>
  let once:=Nat.xor l d3;
   let go (cov0:ℕ):Bool :=
    n2 once j cov0 fun c1 =>
    n2 once k c1 fun c2 =>
    F1 once e c2 fun c3=>Nat.beq c3 l
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (go i) (Nat.beq (Nat.land once f) 0))
    (Bool.rec (motive:=fun _=>Bool) (go f) (go h) (Nat.beq (Nat.land once f) 0))
    (Nat.beq (Nat.land once i) 0)
def y0 (f e j k h i:ℕ):Bool :=
 let M9:=Nat.lor e j;
  Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (let N0:=Nat.lor e k;
    Bool.rec (motive:=fun _=>Bool) (Nat.beq (Nat.lor N0 i) f) true (Nat.beq (Nat.lor N0 h) f)) true (Nat.beq (Nat.lor M9 i) f)) true (Nat.beq (Nat.lor M9 h) f)
def g2 (f h e:List B):List B:=f.reverse++(h.reverse++e)
lemma I4 (i:ℕ) (nw:B) (f h:List B) (e:d4) :
  I8 i nw.s0 nw.s1 nw.a0 f h e =
   p0 i (nw::g2 f h (i3 e)):=by
 unfold I8;rw [z3,z3,Hy,z3,Q1];have j :
   ((((0|||(nw.s1&&&f2 f)|||f9 f) |||
    ((nw.s1|||f2 f)&&&f2 h)|||f9 h) |||
    (((nw.s1|||f2 f)|||f2 h)&&&f2 (i3 e))|||f9 (i3 e))) =
   f9 (nw::g2 f h (i3 e)):=by
  simp only [g2,f9,f2,Q2,J1,Y5,P8,g3,g5];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land,Nat.zero_testBit]
  cases nw.s1.testBit r <;> cases (f2 f).testBit r <;> cases (f9 f).testBit r <;>
  cases (f2 h).testBit r <;> cases (f9 h).testBit r <;>
  cases (f2 (i3 e)).testBit r <;> cases (f9 (i3 e)).testBit r <;> rfl
 rw [show Nat.xor i _=i^^^f9 (nw::g2 f h (i3 e)) from congrArg (i^^^·) j]
 set once:=i^^^f9 (nw::g2 f h (i3 e))
 simp only [c8,Hx,Q0,g2,List.all_cons,List.all_append,List.all_reverse,
  C1,v3,m3,O8,X4,g5,Nat.or_assoc,Bool.and_assoc]
 cases Nat.beq (Nat.land once nw.s0) 0 <;> cases Nat.beq (Nat.land once nw.a0) 0 <;>
 simp [Nat.or_assoc]
noncomputable def Y9 (ws:c0) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 c0.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ _ _ ih s d=>ih (Nat.lor s w.s1) (Nat.lor d (Nat.land s w.s1)))
  ws s d
lemma Hq (ws:c0):∀ s d k,Y9 ws s d k=t8 (m2 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
noncomputable def z5 (e:ℕ) (ws:c0) (f:ℕ) (k:ℕ->Bool):Bool :=
 c0.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ _ _ ih f =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (Nat.lor f w.s0)) (Nat.beq (Nat.land e w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (Nat.lor f w.a0)) (ih (Nat.lor f w.s1)) (Nat.beq (Nat.land e w.a0) 0))
    (Nat.beq (Nat.land e w.s0) 0))
  ws f
lemma Hp (e:ℕ) (ws:c0):∀ f k,z5 e ws f k=n2 e (m2 ws) f k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (z5 e tl (Nat.lor f w.s0) k) (Nat.beq (Nat.land e w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (z5 e tl (Nat.lor f w.a0) k) (z5 e tl (Nat.lor f w.s1) k) (Nat.beq (Nat.land e w.a0) 0))
   (Nat.beq (Nat.land e w.s0) 0)=_
  simp only [ih];rfl
noncomputable def H9 (j m k l:ℕ) (e:B) (h i:List B) (f:c0):Bool :=
 t8 h (Nat.lor k e.s1) (Nat.land k e.s1) fun s1 d1 =>
 t8 i s1 d1 fun i2 d2 =>
 Y9 f i2 d2 fun _ d3 =>
 let once:=Nat.xor j d3;
  let go (cov0:ℕ):Bool :=
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false
     (n2 once h (Nat.lor cov0 e.s0) fun c1 =>
      n2 once i c1 fun c2 =>
      z5 once f c2 fun c3=>Nat.beq c3 j)
     (Nat.beq (Nat.land once e.a0) 0))
    (Bool.rec (motive:=fun _=>Bool)
     (n2 once h (Nat.lor cov0 e.a0) fun c1 =>
      n2 once i c1 fun c2 =>
      z5 once f c2 fun c3=>Nat.beq c3 j)
     (n2 once h (Nat.lor cov0 e.s1) fun c1 =>
      n2 once i c1 fun c2 =>
      z5 once f c2 fun c3=>Nat.beq c3 j)
     (Nat.beq (Nat.land once e.a0) 0))
    (Nat.beq (Nat.land once e.s0) 0)
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (go m) (Nat.beq (Nat.land once l) 0))
   (Bool.rec (motive:=fun _=>Bool) (go l) (go k) (Nat.beq (Nat.land once l) 0))
   (Nat.beq (Nat.land once m) 0)
lemma w4 (j:ℕ) (nw e:B) (h i:List B) (f:c0) :
  H9 j nw.s0 nw.s1 nw.a0 e h i f =
   p0 j (nw::e::g2 h i (m2 f)):=by
 unfold H9;rw [z3,z3,Hq,z3,Q1];have k :
   ((((Nat.land nw.s1 e.s1|||(Nat.lor nw.s1 e.s1&&&f2 h)|||f9 h) |||
    ((Nat.lor nw.s1 e.s1|||f2 h)&&&f2 i)|||f9 i) |||
    (((Nat.lor nw.s1 e.s1|||f2 h)|||f2 i)&&&f2 (m2 f))|||f9 (m2 f))) =
   f9 (nw::e::g2 h i (m2 f)):=by
  simp only [g2,f9,f2,Q2,J1,Y5,P8,g3,g5];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f2 h).testBit r <;>
  cases (f9 h).testBit r <;> cases (f2 i).testBit r <;> cases (f9 i).testBit r <;>
  cases (f2 (m2 f)).testBit r <;> cases (f9 (m2 f)).testBit r <;> rfl
 rw [show Nat.xor j _=j^^^f9 (nw::e::g2 h i (m2 f)) from congrArg (j^^^·) k]
 set once:=j^^^f9 (nw::e::g2 h i (m2 f))
 simp only [c8,Hp,Q0,g2,List.all_cons,List.all_append,List.all_reverse,
  C1,v3,m3,O8,X4,g5,Nat.or_assoc,Bool.and_assoc]
 cases Nat.beq (Nat.land once nw.s0) 0 <;> cases Nat.beq (Nat.land once nw.a0) 0 <;>
 cases Nat.beq (Nat.land once e.s0) 0 <;> cases Nat.beq (Nat.land once e.a0) 0 <;>
 simp [Nat.or_assoc]
def z8 (z:ℕ) (ws:List B):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Oz (z:ℕ) (ws:List B):z8 z ws=(ws.map B.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (z8 z xs) true (Nat.beq z x.tt)=_;rw [c8,ih,List.map_cons,List.contains_cons];have hq:Nat.beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def q5 (e z:ℕ) (ws:List B):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (z8 z ws))
   false (Nat.beq z e))
  false (Nat.beq z 0)
def k3 (z:ℕ) (ws:List B):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (z8 z ws))
  false (Nat.beq z 0)
def k4 (e z:ℕ) (ws:List B):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (z8 z ws))
  false (Nat.beq z e)
theorem Y0 {e z:ℕ} {ws:List B} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map B.tt) :
  q5 e z ws=true:=by
 unfold q5;simp only [c8,Oz];have b0:Nat.beq z 0=false:=by
  cases h:Nat.beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:Nat.beq z e=false:=by
  cases h:Nat.beq z e
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map B.tt).contains z=false:=by
  cases h:(ws.map B.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,Bool.false_eq_true,↓reduceIte]
theorem Fu {e z:ℕ} {ws:List B} (h:q5 e z ws=true) :
  k3 z ws=true:=by
 unfold q5 at h;unfold k3;simp only [c8] at h ⊢
 cases h0:Nat.beq z 0 <;> cases h1:Nat.beq z e <;> cases hm:z8 z ws <;> simp_all
theorem Gd {e z:ℕ} {ws:List B} (h:q5 e z ws=true) :
  k4 e z ws=true:=by
 unfold q5 at h;unfold k4;simp only [c8] at h ⊢
 cases h0:Nat.beq z 0 <;> cases h1:Nat.beq z e <;> cases hm:z8 z ws <;> simp_all
def e1 (xs e:List B) (k:List B->Bool):Bool :=
 List.rec (motive:=fun _=>List B->Bool) (fun e=>k e)
  (fun x _ ih e=>ih (x::e)) xs e
theorem j2 (xs:List B):∀ e k,e1 xs e k=k (xs.reverse++e):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro e k;change e1 xs (x::e) k=_;rw [ih];simp
def r4 (target:ℕ) (ws:List B):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem Z0 (target:ℕ) (ws:List B):r4 target ws=(ws.map B.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [r4];rfl
  | cons _ _=>simp [r4]
def r6 (nb:Bool) (target e:ℕ) (ws:List B):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt e) nb) true (Nat.beq a.tt target))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (Nat.beq (Nat.lor a.tt b.tt) target) true (Nat.beq (Nat.land a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def v4 (nb:Bool) (f target e:ℕ) (ws:List B):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt e) nb) true (Nat.beq a.tt target))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (let ab:=Nat.land a.tt b.tt;
     let aob:=Nat.lor a.tt b.tt;
      Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false
        (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (let na:=Nat.xor f a.tt;
         let nbw:=Nat.xor f b.tt;
          Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Nat.beq (Nat.lor a.tt nbw) target) true (Nat.beq (Nat.land a.tt nbw) target)) true (Nat.beq (Nat.lor na b.tt) target)) true (Nat.beq (Nat.land na b.tt) target)) true (Nat.beq aob e)) true (Nat.beq ab e))
        nb) true (Nat.beq aob target)) true (Nat.beq ab target)) true (Nat.beq b.tt target)) true (Nat.beq a.tt target))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (let ab:=Nat.land a.tt b.tt;
      let aob:=Nat.lor a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target) true (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)) true (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)) true (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)) true (Nat.beq (Nat.land aob c.tt) target)) true (Nat.beq (Nat.lor ab c.tt) target)) true (Nat.beq (Nat.lor aob c.tt) target)) true (Nat.beq (Nat.land ab c.tt) target)) true (Nat.beq c.tt target)) true (Nat.beq b.tt target)) true (Nat.beq a.tt target))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def g0 (ws:List B):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem t5 (ws:List B):g0 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g0 _+1=_+1;rw [ih]
def g9 (e tt i j h f l:ℕ) (a b:B) (k:B->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) false (fun tt _ =>
 Nat.rec (motive:=fun _=>Bool) false (fun i _ =>
 Nat.rec (motive:=fun _=>Bool) false (fun j _ =>
 Nat.rec (motive:=fun _=>Bool) false (fun h _ =>
 Nat.rec (motive:=fun _=>Bool) false (fun f _ =>
 Nat.rec (motive:=fun _=>Bool) false (fun l _ =>
 Nat.rec (motive:=fun _=>Bool) false (fun x _ =>
 Nat.rec (motive:=fun _=>Bool) false (fun y _ =>
 Nat.rec (motive:=fun _=>Bool) false (fun zc _ =>
 Nat.rec (motive:=fun _=>Bool) false (fun znc _ =>
  k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩)
  (Nat.add (Nat.xor e zc) 1)) (Nat.add (Nat.lor x y) 1))
  (Nat.add (Nat.land a.b b.b) 1)) (Nat.add (Nat.lor a.a b.a) 1))
  (Nat.add l 1)) (Nat.add f 1)) (Nat.add h 1)) (Nat.add j 1)) (Nat.add i 1)) (Nat.add tt 1)
def i0 (e tt i j h f l:ℕ) (a b:B) (k:B->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) false (fun tt _ =>
 Nat.rec (motive:=fun _=>Bool) false (fun i _ =>
 Nat.rec (motive:=fun _=>Bool) false (fun j _ =>
 Nat.rec (motive:=fun _=>Bool) false (fun h _ =>
 Nat.rec (motive:=fun _=>Bool) false (fun f _ =>
 Nat.rec (motive:=fun _=>Bool) false (fun l _ =>
 Nat.rec (motive:=fun _=>Bool) false (fun x _ =>
 Nat.rec (motive:=fun _=>Bool) false (fun y _ =>
 Nat.rec (motive:=fun _=>Bool) false (fun zc _ =>
 Nat.rec (motive:=fun _=>Bool) false (fun znc _ =>
  k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩)
  (Nat.add (Nat.xor e zc) 1)) (Nat.add (Nat.lor x y) 1))
  (Nat.add (Nat.lor a.b b.b) 1)) (Nat.add (Nat.land a.a b.a) 1))
  (Nat.add l 1)) (Nat.add f 1)) (Nat.add h 1)) (Nat.add j 1)) (Nat.add i 1)) (Nat.add tt 1)
def R1 (j k e ls pz:ℕ) (f:Bool) (h:ℕ->ℕ->List B->Bool) (ws:List B)
  (a:B) (l i:List B):Bool :=
 let tt:=Nat.xor j a.tt;
 Bool.rec (motive:=fun _=>Bool) false
  (let pz0:=Nat.sub pz a.c;
   Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (let baseZ0:=Nat.lor (Nat.lor (O l) (O i)) a.a0;
      Nat.rec (motive:=fun _=>Bool) false (fun tt _ =>
      Nat.rec (motive:=fun _=>Bool) false (fun zlo _ =>
      Nat.rec (motive:=fun _=>Bool) false (fun zhi _ =>
       e1 l i fun r =>
        let nw:B:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
        Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false
          (let pza:=Nat.sub pz0 a.c;
           Bool.rec (motive:=fun _=>Bool) false
            (Bool.rec (motive:=fun _=>Bool) false
             (Nat.rec (motive:=fun _=>Bool) false (fun pza _=>h tt pza (nw::a::r)) (Nat.add pza 1))
             (Nat.beq (Nat.lor baseZ0 a.s0) k))
            (Nat.beq (Nat.land pza e) e))
          f) true
         (Bool.rec (motive:=fun _=>Bool) false
          (Nat.rec (motive:=fun _=>Bool) false (fun pz0 _=>h tt pz0 (nw::r)) (Nat.add pz0 1))
          (Nat.beq baseZ0 k)))
       (Nat.add (Nat.xor k a.hi) 1)) (Nat.add (Nat.xor k a.lo) 1)) (Nat.add tt 1))
     (q5 j tt ws))
    (Nat.beq (Nat.land pz0 e) e))
  (x8 ls a.tt tt)
def z7 (j k i f ls pz:ℕ) (e:Bool) (h:ℕ->ℕ->List B->Bool) (ws:List B) :
  List B->List B->Bool :=
 fun rem pre =>
  List.rec (motive:=fun _=>List B->Bool) (fun _=>false)
   (fun a post ih pre =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre)) true
     (Bool.rec (motive:=fun _=>Bool) false
      (R1 j k i ls pz e h ws a pre post)
      (Nat.beq (Nat.lor f a.s1) k)))
   rem pre
noncomputable def E0 (o f e pz:ℕ) (j:ℕ->ℕ->List B->Bool) (ws:List B)
  (a b:B) (l h:ℕ) (k n:List B) (i:l9) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc));
  Bool.rec (motive:=fun _=>Bool) false
   (let zlo:=Nat.land a.lo b.lo;
    let zhi:=Nat.land a.hi b.hi;
    let zs1:=Nat.xor zlo zhi;
    let zs0:=Nat.land zlo zs1;
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (let za0:=Nat.xor zs1 zs0;
        g9 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         e1 n (B8 i) fun m=>e1 k m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pz0 _=>j nw.tt pz0 (nw::r)) (Nat.add pz0 1))
       (k3 tt ws))
      (Nat.beq (Nat.lor (Nat.lor l h) zs0) o))
   (Nat.beq (Nat.land pz0 f) f)
noncomputable def E3 (k p f e pz:ℕ) (j:ℕ->ℕ->List B->Bool) (ws:List B)
  (a b:B) (n h:ℕ) (l o:List B) (i:l9) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc));
  Bool.rec (motive:=fun _=>Bool) false
   (let zlo:=Nat.lor a.lo b.lo;
    let zhi:=Nat.lor a.hi b.hi;
    let zs1:=Nat.xor zlo zhi;
    let zs0:=Nat.land zlo zs1;
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (let za0:=Nat.xor zs1 zs0;
        i0 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         e1 o (B8 i) fun m=>e1 l m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pz0 _=>j nw.tt pz0 (nw::r)) (Nat.add pz0 1))
       (k4 k tt ws))
      (Nat.beq (Nat.lor (Nat.lor n h) zs0) p))
   (Nat.beq (Nat.land pz0 f) f)
noncomputable def E4 (k l h e ls pz:ℕ) (j:ℕ->ℕ->List B->Bool) (ws:List B)
  (m:l9) (i:List B) (f:ℕ):Bool :=
 l9.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
  (fun a _ rest ih i f =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::i) (Nat.lor f a.s0)) true (l9.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 post ih2 mid pm0 =>
      Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih2 (b::mid) (Nat.lor pm0 b.s0)) true (let tt:=Nat.lor a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (E3 k l h e pz j ws a b pm0 suf0 i mid post tt) (g4 ls a.tt b.tt tt))) true (let tt:=Nat.land a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (E0 l h e pz j ws a b pm0 suf0 i mid post tt) (g4 ls a.tt b.tt tt)))
     rest [] f))
  m i f
noncomputable def B4 (t q e f i sz pz:ℕ) (h:ℕ->ℕ->List B->Bool) (ws:List B)
  (n:Bool) (a b:B) (x s:ℕ) (u v:List B) (l:l9) (tt j o p:ℕ):Bool :=
 let zs1:=Nat.xor o p;
 let zs0:=Nat.land o zs1;
 let baseZ:=Nat.lor (Nat.lor x s) zs0;
  let mkC (k:B->List B->Bool):Bool :=
   Bool.rec (motive:=fun _=>Bool) false
    (let za0:=Nat.xor zs1 zs0;
     Bool.rec (motive:=fun _=>Bool)
      (g9 f tt o p zs0 zs1 za0 a b fun nw =>
       e1 v (B8 l) fun m=>e1 u m fun r=>k nw r)
      (i0 f tt o p zs0 zs1 za0 a b fun nw =>
       e1 v (B8 l) fun m=>e1 u m fun r=>k nw r)
      n)
    (Bool.rec (motive:=fun _=>Bool) (k3 tt ws) (k4 t tt ws) n)
  Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false
    (let pzab:=Nat.sub (Nat.sub j a.c) b.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>Nat.rec (motive:=fun _=>Bool) false (fun pzab _=>h nw.tt pzab (nw::a::b::r)) (Nat.add pzab 1)) (Nat.beq (Nat.land pzab e) e))
    (Nat.ble (Nat.succ sz) i)) true (Bool.rec (motive:=fun _=>Bool) false
    (let pzb:=Nat.sub j b.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>Nat.rec (motive:=fun _=>Bool) false (fun pzb _=>h nw.tt pzb (nw::b::r)) (Nat.add pzb 1)) (Nat.beq (Nat.land pzb e) e))
    (Nat.beq (Nat.lor baseZ b.s0) q))) true (Bool.rec (motive:=fun _=>Bool) false
    (let pza:=Nat.sub j a.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>Nat.rec (motive:=fun _=>Bool) false (fun pza _=>h nw.tt pza (nw::a::r)) (Nat.add pza 1)) (Nat.beq (Nat.land pza e) e))
    (Nat.beq (Nat.lor baseZ a.s0) q))) true (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>Nat.rec (motive:=fun _=>Bool) false (fun j _=>h nw.tt j (nw::r)) (Nat.add j 1)) (Nat.beq baseZ q))
noncomputable def J2 (l m e f h sz ls pz:ℕ) (k:ℕ->ℕ->List B->Bool) (ws:List B)
  (n:l9) (j:List B) (i:ℕ):Bool :=
 l9.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
  (fun a _ rest ih j i =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::j) (Nat.lor i a.s0)) true (l9.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 post ih2 mid pm0 =>
      Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih2 (b::mid) (Nat.lor pm0 b.s0)) true (let tt:=Nat.lor a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=Nat.lor a.lo b.lo;let zhi:=Nat.lor a.hi b.hi;
            B4 l m e f h sz pz k ws true a b pm0 suf0 j mid post tt pz0 zlo zhi)
           (Nat.beq (Nat.land pz0 e) e))
         (g4 ls a.tt b.tt tt))) true (let tt:=Nat.land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=Nat.land a.lo b.lo;let zhi:=Nat.land a.hi b.hi;
            B4 l m e f h sz pz k ws false a b pm0 suf0 j mid post tt pz0 zlo zhi)
           (Nat.beq (Nat.land pz0 e) e))
         (g4 ls a.tt b.tt tt)))
     rest [] i))
  n j i
noncomputable def x5 (ls:ℕ)
  (e f:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->d4->ℕ->Bool)
  (l2:d4):Bool :=
 let inFree (a:B) (pre:List B) (rem:d4) (pre1 pre0:ℕ):Bool :=
  d4.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0)) true (f a b pm1 suf1 pm0 suf0 pre mid post (Nat.lor a.tt b.tt))) true (e a b pm1 suf1 pm0 suf0 pre mid post (Nat.land a.tt b.tt)))
   rem [] pre1 pre0
 let inLt (a:B) (pre:List B) (rem:d4) (pre1 pre0:ℕ):Bool :=
  d4.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0)) true (Bool.rec (motive:=fun _=>Bool)
      (let tt:=Nat.lor a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (f a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls))
      (Bool.rec (motive:=fun _=>Bool) (f a b pm1 suf1 pm0 suf0 pre mid post (Nat.lor a.tt b.tt)) true (e a b pm1 suf1 pm0 suf0 pre mid post (Nat.land a.tt b.tt)))
      (Nat.beq b.tt ls)))
   rem [] pre1 pre0
 let inGt (a:B) (pre:List B) (rem:d4) (pre1 pre0:ℕ):Bool :=
  d4.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0)) true (f a b pm1 suf1 pm0 suf0 pre mid post (Nat.lor a.tt b.tt))) true (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (let tt:=Nat.land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) (e a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls))
       false (Nat.ble b.tt ls))
      (e a b pm1 suf1 pm0 suf0 pre mid post (Nat.land a.tt b.tt))
      (Nat.beq b.tt ls)))
   rem [] pre1 pre0
 let inLtNE (a:B) (pre:List B) (rem:d4) (pre1 pre0:ℕ):Bool :=
  d4.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0)) true (let tt:=Nat.lor a.tt b.tt;
      Bool.rec (motive:=fun _=>Bool) (f a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls)))
   rem [] pre1 pre0
 let inGtNE (a:B) (pre:List B) (rem:d4) (pre1 pre0:ℕ):Bool :=
  d4.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0)) true (f a b pm1 suf1 pm0 suf0 pre mid post (Nat.lor a.tt b.tt))) true (Bool.rec (motive:=fun _=>Bool)
      (let tt:=Nat.land a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (e a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls))
      false (Nat.ble b.tt ls)))
   rem [] pre1 pre0
 Bool.rec (motive:=fun _=>Bool)
  (d4.rec (motive:=fun _=>Bool) false
   (fun a _ _ rest _ =>
    Bool.rec (motive:=fun _=>Bool)
     (d4.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ rest ih pre pre1 pre0 =>
       Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor pre1 a.s1) (Nat.lor pre0 a.s0)) true (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (inGt a pre rest pre1 pre0) (inLt a pre rest pre1 pre0) (Nat.ble a.tt ls))
         (inFree a pre rest pre1 pre0)
         (Nat.beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (motive:=fun _=>Bool) (d4.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ rest2 ih pre pre1 pre0 =>
        Bool.rec (motive:=fun _=>Bool) (ih (a2::pre) (Nat.lor pre1 a2.s1) (Nat.lor pre0 a2.s0)) true (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 pre rest2 pre1 pre0) (inLtNE a2 pre rest2 pre1 pre0) (Nat.ble a2.tt ls)))
       rest [a] a.s1 a.s0) true (inFree a [] rest 0 0))
     (Nat.beq a.tt ls))
   l2)
  (d4.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ rest ih pre pre1 pre0 =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor pre1 a.s1) (Nat.lor pre0 a.s0)) true (inFree a pre rest pre1 pre0))
   l2 [] 0 0)
  (Nat.beq ls 0)
noncomputable def E8 (ls:ℕ)
  (e f:B->Bool->B->Bool->ℕ->ℕ->List B->List B->c0->ℕ->Bool)
  (l1:c0):Bool :=
 let inFree (a:B) (ka:Bool) (pre:List B) (rem:c0) (pre1:ℕ):Bool :=
  c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pm1 b.s1)) true (f a ka b kb pm1 suf1 pre mid post (Nat.lor a.tt b.tt))) true (e a ka b kb pm1 suf1 pre mid post (Nat.land a.tt b.tt)))
   rem [] pre1
 let inLt (a:B) (ka:Bool) (pre:List B) (rem:c0) (pre1:ℕ):Bool :=
  c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pm1 b.s1)) true (Bool.rec (motive:=fun _=>Bool)
      (let tt:=Nat.lor a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (f a ka b kb pm1 suf1 pre mid post tt) false (Nat.ble tt ls))
      (Bool.rec (motive:=fun _=>Bool) (f a ka b kb pm1 suf1 pre mid post (Nat.lor a.tt b.tt)) true (e a ka b kb pm1 suf1 pre mid post (Nat.land a.tt b.tt)))
      (Nat.beq b.tt ls)))
   rem [] pre1
 let inGt (a:B) (ka:Bool) (pre:List B) (rem:c0) (pre1:ℕ):Bool :=
  c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pm1 b.s1)) true (f a ka b kb pm1 suf1 pre mid post (Nat.lor a.tt b.tt))) true (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (let tt:=Nat.land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) (e a ka b kb pm1 suf1 pre mid post tt) false (Nat.ble tt ls))
       false (Nat.ble b.tt ls))
      (e a ka b kb pm1 suf1 pre mid post (Nat.land a.tt b.tt))
      (Nat.beq b.tt ls)))
   rem [] pre1
 let inLtNE (a:B) (ka:Bool) (pre:List B) (rem:c0) (pre1:ℕ):Bool :=
  c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pm1 b.s1)) true (let tt:=Nat.lor a.tt b.tt;
      Bool.rec (motive:=fun _=>Bool) (f a ka b kb pm1 suf1 pre mid post tt) false (Nat.ble tt ls)))
   rem [] pre1
 let inGtNE (a:B) (ka:Bool) (pre:List B) (rem:c0) (pre1:ℕ):Bool :=
  c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pm1 b.s1)) true (f a ka b kb pm1 suf1 pre mid post (Nat.lor a.tt b.tt))) true (Bool.rec (motive:=fun _=>Bool)
      (let tt:=Nat.land a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (e a ka b kb pm1 suf1 pre mid post tt) false (Nat.ble tt ls))
      false (Nat.ble b.tt ls)))
   rem [] pre1
 Bool.rec (motive:=fun _=>Bool)
  (c0.rec (motive:=fun _=>Bool) false
   (fun a ka _ rest _ =>
    Bool.rec (motive:=fun _=>Bool)
     (c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
      (fun a ka _ rest ih pre pre1 =>
       Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor pre1 a.s1)) true (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (inGt a ka pre rest pre1) (inLt a ka pre rest pre1) (Nat.ble a.tt ls))
         (inFree a ka pre rest pre1)
         (Nat.beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (motive:=fun _=>Bool) (c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
       (fun a2 ka2 _ rest2 ih pre pre1 =>
        Bool.rec (motive:=fun _=>Bool) (ih (a2::pre) (Nat.lor pre1 a2.s1)) true (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 ka2 pre rest2 pre1) (inLtNE a2 ka2 pre rest2 pre1) (Nat.ble a2.tt ls)))
       rest [a] a.s1) true (inFree a ka [] rest 0))
     (Nat.beq a.tt ls))
   l1)
  (c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun a ka _ rest ih pre pre1 =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor pre1 a.s1)) true (inFree a ka pre rest pre1))
   l1 [] 0)
  (Nat.beq ls 0)
noncomputable def E6 (e:ℕ) (i:ℕ->ℕ->List B->Bool) (ws:List B)
  (a b:B) (j k:List B) (h:c0) (tt f:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool) false
  (let zlo:=Nat.land a.lo b.lo;
   let zhi:=Nat.land a.hi b.hi;
   let zs1:=Nat.xor zlo zhi;
   let zs0:=Nat.land zlo zs1;
   let za0:=Nat.xor zs1 zs0;
    g9 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
     e1 k (m2 h) fun m=>e1 j m fun r =>
      Nat.rec (motive:=fun _=>Bool) false (fun f _=>i nw.tt f (nw::r)) (Nat.add f 1))
  (k3 tt ws)
noncomputable def F0 (j e:ℕ) (i:ℕ->ℕ->List B->Bool) (ws:List B)
  (a b:B) (k l:List B) (h:c0) (tt f:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool) false
  (let zlo:=Nat.lor a.lo b.lo;
   let zhi:=Nat.lor a.hi b.hi;
   let zs1:=Nat.xor zlo zhi;
   let zs0:=Nat.land zlo zs1;
   let za0:=Nat.xor zs1 zs0;
    i0 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
     e1 l (m2 h) fun m=>e1 k m fun r =>
      Nat.rec (motive:=fun _=>Bool) false (fun f _=>i nw.tt f (nw::r)) (Nat.add f 1))
  (k4 j tt ws)
noncomputable def z4 (q h f:ℕ) (l:ℕ->ℕ->List B->Bool) (ws:List B)
  (a b e:B) (i:ℕ) (o p:List B) (j:c0) (tt t n s k:ℕ):Bool :=
 let pzk:=Nat.sub t e.c;
 Bool.rec (motive:=fun _=>Bool) false
  (let zs0:=Nat.land n k;
   let za0:=Nat.xor k zs0;
   Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (g9 f tt n s zs0 k za0 a b fun nw =>
       e1 p (m2 j) fun m=>e1 o m fun r =>
        Nat.rec (motive:=fun _=>Bool) false (fun pzk _=>l nw.tt pzk (nw::e::r)) (Nat.add pzk 1))
      (k3 tt ws))
     (H9 q zs0 k za0 e o p j))
    (y0 q i zs0 za0 e.s0 e.a0))
  (Nat.beq (Nat.land pzk h) h)
noncomputable def z6 (n s h f:ℕ) (l:ℕ->ℕ->List B->Bool) (ws:List B)
  (a b e:B) (i:ℕ) (p q:List B) (j:c0) (tt u o t k:ℕ):Bool :=
 let pzk:=Nat.sub u e.c;
 Bool.rec (motive:=fun _=>Bool) false
  (let zs0:=Nat.land o k;
   let za0:=Nat.xor k zs0;
   Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (i0 f tt o t zs0 k za0 a b fun nw =>
       e1 q (m2 j) fun m=>e1 p m fun r =>
        Nat.rec (motive:=fun _=>Bool) false (fun pzk _=>l nw.tt pzk (nw::e::r)) (Nat.add pzk 1))
      (k4 n tt ws))
     (H9 s zs0 k za0 e p q j))
    (y0 s i zs0 za0 e.s0 e.a0))
  (Nat.beq (Nat.land pzk h) h)
noncomputable def P7 (l f e:ℕ) (j:ℕ->ℕ->List B->Bool) (ws:List B)
  (a b:B) (p q:List B) (i:c0) (tt o k n h:ℕ):Bool :=
 let pzab:=Nat.sub (Nat.sub o a.c) b.c;
 Bool.rec (motive:=fun _=>Bool) false
  (let zs0:=Nat.land k h;
   Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (let za0:=Nat.xor h zs0;
      g9 e tt k n zs0 h za0 a b fun nw =>
       e1 q (m2 i) fun m=>e1 p m fun r =>
        Nat.rec (motive:=fun _=>Bool) false (fun pzab _=>j nw.tt pzab (nw::a::b::r)) (Nat.add pzab 1))
     (k3 tt ws))
    (Nat.beq (Nat.lor l zs0) l))
  (Nat.beq (Nat.land pzab f) f)
noncomputable def P9 (k n f e:ℕ) (j:ℕ->ℕ->List B->Bool) (ws:List B)
  (a b:B) (q s:List B) (i:c0) (tt p l o h:ℕ):Bool :=
 let pzab:=Nat.sub (Nat.sub p a.c) b.c;
 Bool.rec (motive:=fun _=>Bool) false
  (let zs0:=Nat.land l h;
   Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (let za0:=Nat.xor h zs0;
      i0 e tt l o zs0 h za0 a b fun nw =>
       e1 s (m2 i) fun m=>e1 q m fun r =>
        Nat.rec (motive:=fun _=>Bool) false (fun pzab _=>j nw.tt pzab (nw::a::b::r)) (Nat.add pzab 1))
     (k4 k tt ws))
    (Nat.beq (Nat.lor n zs0) n))
  (Nat.beq (Nat.land pzab f) f)
noncomputable def D7 (n f e pz:ℕ)
  (j:ℕ->ℕ->List B->Bool) (ws:List B)
  (a b:B) (l h:ℕ) (k m:List B) (i:c0) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc));
 Bool.rec (motive:=fun _=>Bool) false
  (Bool.rec (motive:=fun _=>Bool) false
   (E6 e j ws a b k m i tt pz0)
   (Nat.beq (Nat.lor (Nat.lor l h) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi))) n))
  (Nat.beq (Nat.land pz0 f) f)
noncomputable def D9 (k o f e pz:ℕ)
  (j:ℕ->ℕ->List B->Bool) (ws:List B)
  (a b:B) (m h:ℕ) (l n:List B) (i:c0) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc));
 Bool.rec (motive:=fun _=>Bool) false
  (Bool.rec (motive:=fun _=>Bool) false
   (F0 k e j ws a b l n i tt pz0)
   (Nat.beq (Nat.lor (Nat.lor m h) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi))) o))
  (Nat.beq (Nat.land pz0 f) f)
noncomputable def u4 (k f e pz:ℕ)
  (j:ℕ->ℕ->List B->Bool) (ws:List B)
  (a b h:B) (o l:ℕ) (m n:List B) (i:c0) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc));
 Bool.rec (motive:=fun _=>Bool) false
  (let zlo:=Nat.land a.lo b.lo;
   let zhi:=Nat.land a.hi b.hi;
   let zs1:=Nat.xor zlo zhi;
   let other1:=Nat.lor o l;
   let baseZ:=Nat.lor other1 zs1;
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false
     (z4 k f e j ws a b h other1 m n i tt pz0 zlo zhi zs1)
     (Nat.beq (Nat.lor baseZ h.s1) k))
    true
    (Bool.rec (motive:=fun _=>Bool) false
     (E6 e j ws a b m n i tt pz0)
     (Nat.beq baseZ k)))
  (Nat.beq (Nat.land pz0 f) f)
noncomputable def u5 (k l f e pz:ℕ)
  (j:ℕ->ℕ->List B->Bool) (ws:List B)
  (a b h:B) (p m:ℕ) (n o:List B) (i:c0) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc));
 Bool.rec (motive:=fun _=>Bool) false
  (let zlo:=Nat.lor a.lo b.lo;
   let zhi:=Nat.lor a.hi b.hi;
   let zs1:=Nat.xor zlo zhi;
   let other1:=Nat.lor p m;
   let baseZ:=Nat.lor other1 zs1;
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false
     (z6 k l f e j ws a b h other1 n o i tt pz0 zlo zhi zs1)
     (Nat.beq (Nat.lor baseZ h.s1) l))
    true
    (Bool.rec (motive:=fun _=>Bool) false
     (F0 k e j ws a b n o i tt pz0)
     (Nat.beq baseZ l)))
  (Nat.beq (Nat.land pz0 f) f)
noncomputable def o2 (k f e pz:ℕ) (j:Bool)
  (i:ℕ->ℕ->List B->Bool) (ws:List B)
  (a:B) (ka:Bool) (b:B) (kb:Bool) (o n:ℕ) (l m:List B) (h:c0) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc));
 Bool.rec (motive:=fun _=>Bool) false
  (let zlo:=Nat.land a.lo b.lo;
   let zhi:=Nat.land a.hi b.hi;
   let zs1:=Nat.xor zlo zhi;
   let other1:=Nat.lor o n;
   let baseZ:=Nat.lor other1 zs1;
    Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) false
        (P7 k f e i ws a b l m h tt pz0 zlo zhi zs1) j)
       true
       (Bool.rec (motive:=fun _=>Bool) false
        (Bool.rec (motive:=fun _=>Bool) false
         (z4 k f e i ws a b b other1 l m h tt pz0 zlo zhi zs1)
         (Nat.beq (Nat.lor baseZ b.s1) k)) kb))
      true
      (Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (z4 k f e i ws a b a other1 l m h tt pz0 zlo zhi zs1)
        (Nat.beq (Nat.lor baseZ a.s1) k)) ka))
     true
     (Bool.rec (motive:=fun _=>Bool) false
      (E6 e i ws a b l m h tt pz0)
      (Nat.beq baseZ k)))
  (Nat.beq (Nat.land pz0 f) f)
noncomputable def o4 (j l f e pz:ℕ) (k:Bool)
  (i:ℕ->ℕ->List B->Bool) (ws:List B)
  (a:B) (ka:Bool) (b:B) (kb:Bool) (p o:ℕ) (m n:List B) (h:c0) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc));
 Bool.rec (motive:=fun _=>Bool) false
  (let zlo:=Nat.lor a.lo b.lo;
   let zhi:=Nat.lor a.hi b.hi;
   let zs1:=Nat.xor zlo zhi;
   let other1:=Nat.lor p o;
   let baseZ:=Nat.lor other1 zs1;
    Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) false
        (P9 j l f e i ws a b m n h tt pz0 zlo zhi zs1) k)
       true
       (Bool.rec (motive:=fun _=>Bool) false
        (Bool.rec (motive:=fun _=>Bool) false
         (z6 j l f e i ws a b b other1 m n h tt pz0 zlo zhi zs1)
         (Nat.beq (Nat.lor baseZ b.s1) l)) kb))
      true
      (Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (z6 j l f e i ws a b a other1 m n h tt pz0 zlo zhi zs1)
        (Nat.beq (Nat.lor baseZ a.s1) l)) ka))
     true
     (Bool.rec (motive:=fun _=>Bool) false
      (F0 j e i ws a b m n h tt pz0)
      (Nat.beq baseZ l)))
  (Nat.beq (Nat.land pz0 f) f)
noncomputable def Q3 (i j f e ls pz:ℕ) (h:ℕ->ℕ->List B->Bool) (ws:List B) (l1:c0):Bool :=
 let doA (a:B) (ka:Bool) (b:B) (kb:Bool) (pm1 suf1:ℕ) (pre mid:List B) (post:c0) (tt:ℕ):Bool :=
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (D7 j f e pz h ws a b pm1 suf1 pre mid post tt)
    (u4 j f e pz h ws a b b pm1 suf1 pre mid post tt)
    kb)
   (Bool.rec (motive:=fun _=>Bool)
    (u4 j f e pz h ws a b a pm1 suf1 pre mid post tt)
    (o2 j f e pz false h ws a true b true pm1 suf1 pre mid post tt)
    kb)
   ka
 let doO (a:B) (ka:Bool) (b:B) (kb:Bool) (pm1 suf1:ℕ) (pre mid:List B) (post:c0) (tt:ℕ):Bool :=
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (D9 i j f e pz h ws a b pm1 suf1 pre mid post tt)
    (u5 i j f e pz h ws a b b pm1 suf1 pre mid post tt)
    kb)
   (Bool.rec (motive:=fun _=>Bool)
    (u5 i j f e pz h ws a b a pm1 suf1 pre mid post tt)
    (o4 i j f e pz false h ws a true b true pm1 suf1 pre mid post tt)
    kb)
   ka
 let inFree (a:B) (ka:Bool) (pre:List B) (rem:c0) (pre1:ℕ):Bool :=
  c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pm1 b.s1)) true
      (doO a ka b kb pm1 suf1 pre mid post (Nat.lor a.tt b.tt)))
     true
     (doA a ka b kb pm1 suf1 pre mid post (Nat.land a.tt b.tt)))
   rem [] pre1
 let inLt (a:B) (ka:Bool) (pre:List B) (rem:c0) (pre1:ℕ):Bool :=
  c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pm1 b.s1)) true (Bool.rec (motive:=fun _=>Bool)
      (let tt:=Nat.lor a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (doO a ka b kb pm1 suf1 pre mid post tt) false (Nat.ble tt ls))
      (Bool.rec (motive:=fun _=>Bool) (doO a ka b kb pm1 suf1 pre mid post (Nat.lor a.tt b.tt)) true (doA a ka b kb pm1 suf1 pre mid post (Nat.land a.tt b.tt)))
      (Nat.beq b.tt ls)))
   rem [] pre1
 let inGt (a:B) (ka:Bool) (pre:List B) (rem:c0) (pre1:ℕ):Bool :=
  c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pm1 b.s1)) true (doO a ka b kb pm1 suf1 pre mid post (Nat.lor a.tt b.tt))) true (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (let tt:=Nat.land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) (doA a ka b kb pm1 suf1 pre mid post tt) false (Nat.ble tt ls))
       false (Nat.ble b.tt ls))
      (doA a ka b kb pm1 suf1 pre mid post (Nat.land a.tt b.tt))
      (Nat.beq b.tt ls)))
   rem [] pre1
 let inLtNE (a:B) (ka:Bool) (pre:List B) (rem:c0) (pre1:ℕ):Bool :=
  c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pm1 b.s1)) true (let tt:=Nat.lor a.tt b.tt;
      Bool.rec (motive:=fun _=>Bool) (doO a ka b kb pm1 suf1 pre mid post tt) false (Nat.ble tt ls)))
   rem [] pre1
 let inGtNE (a:B) (ka:Bool) (pre:List B) (rem:c0) (pre1:ℕ):Bool :=
  c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pm1 b.s1)) true (doO a ka b kb pm1 suf1 pre mid post (Nat.lor a.tt b.tt))) true (Bool.rec (motive:=fun _=>Bool)
      (let tt:=Nat.land a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (doA a ka b kb pm1 suf1 pre mid post tt) false (Nat.ble tt ls))
      false (Nat.ble b.tt ls)))
   rem [] pre1
 Bool.rec (motive:=fun _=>Bool)
  (c0.rec (motive:=fun _=>Bool) false
   (fun a ka _ rest _ =>
    Bool.rec (motive:=fun _=>Bool)
     (c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
      (fun a ka _ rest ih pre pre1 =>
       Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor pre1 a.s1)) true (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (inGt a ka pre rest pre1) (inLt a ka pre rest pre1) (Nat.ble a.tt ls))
         (inFree a ka pre rest pre1)
         (Nat.beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (motive:=fun _=>Bool) (c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
       (fun a2 ka2 _ rest2 ih pre pre1 =>
        Bool.rec (motive:=fun _=>Bool) (ih (a2::pre) (Nat.lor pre1 a2.s1)) true (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 ka2 pre rest2 pre1) (inLtNE a2 ka2 pre rest2 pre1) (Nat.ble a2.tt ls)))
       rest [a] a.s1) true (inFree a ka [] rest 0))
     (Nat.beq a.tt ls))
   l1)
  (c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun a ka _ rest ih pre pre1 =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor pre1 a.s1)) true (inFree a ka pre rest pre1))
   l1 [] 0)
  (Nat.beq ls 0)
noncomputable def C4 (j k f e i ls pz:ℕ) (h:ℕ->ℕ->List B->Bool) (ws:List B) (l:c0):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Q3 j k f e ls pz h ws l)
  (E8 ls (o2 k f e pz true h ws) (o4 j k f e pz true h ws) l)
  (Nat.beq i k)
noncomputable def G0 (i j f e ls pz:ℕ) (h:ℕ->ℕ->List B->Bool) (ws:List B) (l2:d4):Bool :=
 let bOneG (isOr:Bool) (a b:B) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List B) (post:d4) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=Nat.xor zlo zhi;
  let zs0:=Nat.land zlo zs1;
  let base0:=Nat.lor (Nat.lor pm0 suf0) zs0;
   Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=Nat.xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (g9 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e1 mid (i3 post) fun m=>e1 pre m fun r=>h tt pzb (nw::b::r))
          (i0 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e1 mid (i3 post) fun m=>e1 pre m fun r=>h tt pzb (nw::b::r))
          isOr)
        (Bool.rec (motive:=fun _=>Bool) (k3 tt ws) (k4 i tt ws) isOr))
       (Nat.beq (Nat.land pzb f) f))
     (Nat.beq (Nat.lor base0 b.s0) j)) true (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=Nat.xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (g9 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e1 mid (i3 post) fun m=>e1 pre m fun r=>h tt pza (nw::a::r))
          (i0 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e1 mid (i3 post) fun m=>e1 pre m fun r=>h tt pza (nw::a::r))
          isOr)
        (Bool.rec (motive:=fun _=>Bool) (k3 tt ws) (k4 i tt ws) isOr))
       (Nat.beq (Nat.land pza f) f))
     (Nat.beq (Nat.lor base0 a.s0) j))) true (let other1:=Nat.lor pm1 suf1;
     Bool.rec (motive:=fun _=>Bool) false
      (let za0:=Nat.xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool) false
        (Bool.rec (motive:=fun _=>Bool) false
         (Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool)
           (g9 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            e1 mid (i3 post) fun m=>e1 pre m fun r=>h tt pz0 (nw::r))
           (i0 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            e1 mid (i3 post) fun m=>e1 pre m fun r=>h tt pz0 (nw::r))
           isOr)
          (Bool.rec (motive:=fun _=>Bool) (k3 tt ws) (k4 i tt ws) isOr))
         (I8 j zs0 zs1 za0 pre mid post))
        (Bool.rec (motive:=fun _=>Bool) (Nat.beq (Nat.lor other1 za0) j) true (Nat.beq (Nat.lor other1 zs0) j)))
      (Nat.beq (Nat.lor other1 zs1) j))
 let doAnd (a b:B) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List B) (post:d4) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=Nat.land a.lo b.lo;let zhi:=Nat.land a.hi b.hi;
     bOneG false a b pm1 suf1 pm0 suf0 pre mid post tt pz0 zlo zhi)
    (Nat.beq (Nat.land pz0 f) f)
 let doOr (a b:B) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List B) (post:d4) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=Nat.lor a.lo b.lo;let zhi:=Nat.lor a.hi b.hi;
     bOneG true a b pm1 suf1 pm0 suf0 pre mid post tt pz0 zlo zhi)
    (Nat.beq (Nat.land pz0 f) f)
 x5 ls doAnd doOr l2
noncomputable def G1 (l j e f ls pz:ℕ) (i:Bool) (h:ℕ->ℕ->List B->Bool) (ws:List B) (l2:d4):Bool :=
 let bOneG (isOr:Bool) (a b:B) (pm1 suf1:ℕ) (pre mid:List B) (post:d4) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=Nat.xor zlo zhi;
  let baseZ:=Nat.lor (Nat.lor pm1 suf1) zs1;
   let mkC (k:B->List B->Bool):Bool :=
    Bool.rec (motive:=fun _=>Bool) false
     (let zs0:=Nat.land zlo zs1;
      let za0:=Nat.xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool)
        (g9 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
         e1 mid (i3 post) fun m=>e1 pre m fun r=>k nw r)
        (i0 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
         e1 mid (i3 post) fun m=>e1 pre m fun r=>k nw r)
        isOr)
     (Bool.rec (motive:=fun _=>Bool) (k3 tt ws) (k4 l tt ws) isOr)
   Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c;
     Bool.rec (motive:=fun _=>Bool) false
      (mkC fun nw r =>
       Bool.rec (motive:=fun _=>Bool)
        (h tt pzab (nw::a::b::r))
        (Bool.rec (motive:=fun _=>Bool) false (h tt pzab (nw::a::b::r)) (p0 j (nw::a::b::r)))
        i)
      (Nat.beq (Nat.land pzab e) e)) true (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pzb (nw::b::r)) (Nat.beq (Nat.land pzb e) e))
     (Nat.beq (Nat.lor baseZ b.s1) j))) true (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pza (nw::a::r)) (Nat.beq (Nat.land pza e) e))
     (Nat.beq (Nat.lor baseZ a.s1) j))) true (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pz0 (nw::r)) (Nat.beq baseZ j))
 let doAnd (a b:B) (pm1 suf1 _ _:ℕ) (pre mid:List B) (post:d4) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=Nat.land a.lo b.lo;let zhi:=Nat.land a.hi b.hi;
     bOneG false a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (Nat.beq (Nat.land pz0 e) e)
 let doOr (a b:B) (pm1 suf1 _ _:ℕ) (pre mid:List B) (post:d4) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=Nat.lor a.lo b.lo;let zhi:=Nat.lor a.hi b.hi;
     bOneG true a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (Nat.beq (Nat.land pz0 e) e)
 x5 ls doAnd doOr l2
noncomputable def J5 (i target j h e nk:ℕ)
  (f:ℕ->ℕ->List B->Bool) (ls pz:ℕ) (ws:List B):Bool :=
 let sz:=g0 ws;
  let maxNext:=Nat.succ nk;
   Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false
     (K1 ws fun wsCut0 l0 =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool)
        (J2 i j h e maxNext sz ls pz f ws l0 [] 0)
        (E4 i j h e ls pz f ws l0 [] 0)
        (Nat.beq sz (Nat.succ maxNext)))
       (Nat.beq wsCut0 j))
     (Nat.ble sz (Nat.succ maxNext))) true (r4 target ws)
noncomputable def J9 (h target k f e nk:ℕ)
  (i j:ℕ->ℕ->List B->Bool) (ls pz:ℕ) (ws:List B):Bool :=
 let sz:=g0 ws;
  let maxNext:=Nat.succ nk;
   Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool)
        (R5 ws fun wsCut0 l2 =>
         Bool.rec (motive:=fun _=>Bool) (z7 h k f wsCut0 ls pz true i ws ws []) true (G1 h k f e ls pz (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) j ws l2))
        (Ac pz f ws fun wsCut0 l1k =>
         Bool.rec (motive:=fun _=>Bool) (z7 h k f wsCut0 ls pz true i ws ws []) true (C4 h k f e wsCut0 ls pz j ws l1k))
        (Nat.beq (Nat.succ sz) maxNext))
       (R5 ws fun wsCut0 l2 =>
        Bool.rec (motive:=fun _=>Bool) (z7 h k f wsCut0 ls pz false i ws ws []) true (G0 h k f e ls pz j ws l2))
       (Nat.beq sz maxNext))
      (K1 ws fun wsCut0 l0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (E4 h k f e ls pz i ws l0 [] 0)
        (Nat.beq wsCut0 k))
      (Nat.beq sz (Nat.succ maxNext)))
     (Nat.ble sz (Nat.succ maxNext))) true (r4 target ws)
noncomputable def t1 (h target e i f:ℕ) :
  ℕ->(ℕ->ℕ->List B->Bool)×(ℕ->ℕ->List B->Bool) :=
 let laneOnes:=Nat.shiftRight f 5;
  Nat.rec (motive:=fun _=>(ℕ->ℕ->List B->Bool)×(ℕ->ℕ->List B->Bool))
   (fun _ _ ws=>r4 target ws,fun _ _ ws=>r4 target ws)
   (fun k ih =>
    Nat.rec (motive:=fun _=>(ℕ->ℕ->List B->Bool)×(ℕ->ℕ->List B->Bool))
     (fun _ _ ws=>r6 false target e ws,fun _ _ ws=>r6 true target e ws)
     (fun k1 _ =>
      Nat.rec (motive:=fun _=>(ℕ->ℕ->List B->Bool)×(ℕ->ℕ->List B->Bool))
       (fun _ _ ws=>v4 false h target e ws,fun _ _ ws=>v4 true h target e ws)
       (fun k2 _ =>
        Prod.rec (motive:=fun _=>(ℕ->ℕ->List B->Bool)×(ℕ->ℕ->List B->Bool))
         (fun ih0 ih1 =>
          (J5 h target i f laneOnes (Nat.succ (Nat.succ k2)) ih0,
           J9 h target i f laneOnes (Nat.succ (Nat.succ k2)) ih0 ih1))
         ih)
       k1)
     k)
noncomputable def i4 (h target e i f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List B):Bool :=
 if nb then (t1 h target e i f k).2 ls pz ws
 else (t1 h target e i f k).1 ls pz ws
theorem I6 (h target f i e k:ℕ) :
  t1 h target f i e (k+3) =
   (J5 h target i e (Nat.shiftRight e 5) (k+2)
    (t1 h target f i e (k+2)).1,
    J9 h target i e (Nat.shiftRight e 5) (k+2)
    (t1 h target f i e (k+2)).1
    (t1 h target f i e (k+2)).2):=by
 rfl
def x7 (h:ℕ) (e f:Bool) (ls pz:ℕ) (c:List B):List g6 :=
 if e then (if Nat.beq (a6 false c) h then [⟨ls,pz,c⟩] else [])
 else if f then (if p0 h c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def i7 (l i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List B)
  (a b:B) (sa sb j:ℕ) (r k:List B) (h:Bool):List g6 :=
 let tt:=if h then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !g4 ls a.tt b.tt tt then [] else
 let pz0:=if h then Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))
       else Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))
 if !Nat.beq (Nat.land pz0 f) f then [] else
 if !(if h then k4 l tt ws else k3 tt ws) then [] else
 let x:=if h then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if h then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let laneOnes:=Nat.shiftRight f 5
 let znc:=Nat.xor laneOnes zc
 let zlo:=if h then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if h then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let za0:=Nat.xor zs1 zs0
 let nw:B:=⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
 let other:=Nat.lor j (a6 d k)
 let baseZ:=Nat.lor other (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) e&&Nat.beq baseZ i &&
   (!(d&&Nat.beq sz e)||(Nat.beq (Nat.lor other zs0) i||Nat.beq (Nat.lor other za0) i))
  then x7 i false (d&&Nat.beq sz e) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz e&&Nat.beq (Nat.land pza f) f &&
   ((d&&Nat.beq sz e)||Nat.beq (Nat.lor baseZ sa) i) &&
   (!(d&&Nat.beq (Nat.succ sz) e)||y0 i other zs0 za0 a.s0 a.a0)
  then x7 i (d&&Nat.beq sz e) (d&&Nat.beq (Nat.succ sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz e&&Nat.beq (Nat.land pzb f) f &&
   ((d&&Nat.beq sz e)||Nat.beq (Nat.lor baseZ sb) i) &&
   (!(d&&Nat.beq (Nat.succ sz) e)||y0 i other zs0 za0 b.s0 b.a0)
  then x7 i (d&&Nat.beq sz e) (d&&Nat.beq (Nat.succ sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) e&&Nat.beq (Nat.land pzab f) f
  then x7 i (d&&Nat.beq (Nat.succ sz) e) (d&&Nat.beq (Nat.succ (Nat.succ sz)) e) tt pzab (nw::a::b::r) else [])
def i9 (h i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List B) (a:B) (sa:ℕ) (j:List B) :
  List B->List B->ℕ->List g6
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=d5 d b
  let r:=g2 j mid post
  i7 h i f d e sz ls pz ws a b sa sb pmCut r post false ++
  i7 h i f d e sz ls pz ws a b sa sb pmCut r post true ++
  i9 h i f d e sz ls pz ws a sa j post (b::mid) (Nat.lor pmCut sb)
def g7 (h i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List B):List B->List B->ℕ->List g6
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=d5 d a
  i9 h i f d e sz ls pz ws a sa pre rest [] preCut ++
  g7 h i f d e sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
def B3 (i j e:ℕ) (f sz ls pz:ℕ) (ws:List B) (a:B) (h:ℕ) (r k:List B):List g6 :=
 let tt:=Nat.xor i a.tt
 if !x8 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 e) e then [] else
 if !q5 i tt ws then [] else
 let zlo:=Nat.xor j a.lo
 let zhi:=Nat.xor j a.hi
 let nw:B:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=Nat.lor (Nat.lor h (a6 false k)) a.a0
 (if Nat.ble sz f&&Nat.beq baseZ0 j then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) f&&Nat.beq (Nat.land pza e) e&&Nat.beq (Nat.lor baseZ0 a.s0) j
  then [⟨tt,pza,nw::a::r⟩] else [])
def r7 (h i f:ℕ) (e sz ls pz:ℕ) (ws:List B):List B->List B->ℕ->List g6
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  B3 h i f e sz ls pz ws a preCut0 (pre.reverse++post) post ++
  r7 h i f e sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
def i8 (f h e nk:ℕ) (p:Bool×g6):List (Bool×g6) :=
 let sz:=g0 p.2.ws
 let maxNext:=Nat.succ nk
 if !p.1||Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (a6 false p.2.ws) h then
   (g7 f h e false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (g7 f h e true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (r7 f h e maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma j4 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma j5 (i:ℕ) (e h:Bool) (ls pz:ℕ) (c:List B) (f:g6->Bool) :
  (x7 i e h ls pz c).any f =
   if e then (Nat.beq (a6 false c) i&&f ⟨ls,pz,c⟩)
   else if h then (p0 i c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold x7;cases e <;> cases h <;> cases Nat.beq (a6 false c) i <;> cases p0 i c <;> simp
lemma I0 (nw a b:B) (f h e:List B) :
  a6 false (nw::a::b::g2 f h e) =
   Nat.lor (O (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g2,k8,m1,w7,P2,d5,c8,g5];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (a6 false f).testBit r <;> cases (a6 false h).testBit r <;> cases (a6 false e).testBit r <;> rfl
lemma w5 (nw a:B) (f h e:List B) :
  a6 false (nw::a::g2 f h e) =
   Nat.lor (Nat.lor (Nat.lor (Nat.lor (O f) (O h)) (O e)) nw.s0) a.s0:=by
 simp only [g2,k8,m1,w7,P2,d5,c8,g5];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (a6 false f).testBit r <;> cases (a6 false h).testBit r <;> cases (a6 false e).testBit r <;> rfl
theorem Ha (p o f e ls pz:ℕ) (m:ℕ->ℕ->List B->Bool)
  (ws:List B) (a b:B) (n:ℕ) (q r i:List B) :
  (Bool.rec (motive:=fun _=>Bool) false
   (E0 o f (Nat.shiftRight f 5) pz m ws a b n (O i) q r (p4 i) (Nat.land a.tt b.tt))
   (g4 ls a.tt b.tt (Nat.land a.tt b.tt))) =
  (i7 p o f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 n (g2 q r i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold E0 g9 i7 g2;simp only [a4,c8,j2,O4,k8,j5,Bool.false_and,Bool.false_eq_true,↓reduceIte];have l:Nat.ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 ≤ e;omega)
 have k:Nat.ble (Nat.succ e) e=false:=by
  cases h:Nat.ble (Nat.succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:Nat.ble (Nat.succ (Nat.succ e)) e=false:=by
  cases h:Nat.ble (Nat.succ (Nat.succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases g4 ls a.tt b.tt (Nat.land a.tt b.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) f) f
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases k3 (Nat.land a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,l,k,j,
        Bool.true_and,Bool.false_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true,
        List.any_append,List.any_nil,Bool.or_false,j4,j5]
       cases Nat.beq (Nat.lor (Nat.lor n (a6 false i)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) o <;> simp
theorem Hh (m p f e ls pz:ℕ) (n:ℕ->ℕ->List B->Bool)
  (ws:List B) (a b:B) (o:ℕ) (q r i:List B) :
  (Bool.rec (motive:=fun _=>Bool) false
   (E3 m p f (Nat.shiftRight f 5) pz n ws a b o (O i) q r (p4 i) (Nat.lor a.tt b.tt))
   (g4 ls a.tt b.tt (Nat.lor a.tt b.tt))) =
  (i7 m p f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 o (g2 q r i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold E3 i0 i7 g2;simp only [a4,c8,j2,O4,k8,j5,Bool.false_and,Bool.false_eq_true,↓reduceIte];have l:Nat.ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 ≤ e;omega)
 have k:Nat.ble (Nat.succ e) e=false:=by
  cases h:Nat.ble (Nat.succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:Nat.ble (Nat.succ (Nat.succ e)) e=false:=by
  cases h:Nat.ble (Nat.succ (Nat.succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases g4 ls a.tt b.tt (Nat.lor a.tt b.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))) f) f
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases k4 m (Nat.lor a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,l,k,j,
        Bool.true_and,Bool.false_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true,
        List.any_append,List.any_nil,Bool.or_false,j4,j5]
       cases Nat.beq (Nat.lor (Nat.lor o (a6 false i)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) p <;> simp
theorem I7 (i n e f ls pz:ℕ) (h:ℕ->ℕ->List B->Bool) (ws:List B) :
  ∀ o j m,
   E4 i n e (Nat.shiftRight e 5) ls pz h ws (p4 o) j m =
    (g7 i n e false f (Nat.succ f) ls pz ws o j m).any (fun s=>h s.ls s.pz s.ws):=by
 have p:∀ a j o l k,
   l9.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
    (fun b suf0 post ih2 l k =>
     Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih2 (b::l) (Nat.lor k b.s0)) true (e2 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (E3 i n e (Nat.shiftRight e 5) pz h ws a b k suf0 j l post tt) (g4 ls a.tt b.tt tt))) true (e2 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (E0 n e (Nat.shiftRight e 5) pz h ws a b k suf0 j l post tt) (g4 ls a.tt b.tt tt)))
    (p4 o) l k =
   (i9 i n e false f (Nat.succ f) ls pz ws a a.s0 j o l k).any (fun s=>h s.ls s.pz s.ws):=by
  intro a j o;induction o with
  | nil=>intro _ _;rfl
  | cons b post ih =>
   intro l k
   change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e2 (Nat.lor a.tt b.tt) fun tt=>Bool.rec false (E3 i n e (Nat.shiftRight e 5) pz h ws a b k (O post) j l (p4 post) tt) (g4 ls a.tt b.tt tt))) true (e2 (Nat.land a.tt b.tt) fun tt=>Bool.rec false (E0 n e (Nat.shiftRight e 5) pz h ws a b k (O post) j l (p4 post) tt) (g4 ls a.tt b.tt tt))=_
   rw [c5,c5,ih];simp only [i9,d5,List.any_append];rw [Bool.or_assoc]
   congr 1
   . rw [a4];simpa only [g2,List.append_assoc] using Ha i n e f ls pz h ws a b k j l post
   . congr 1
     rw [a4];simpa only [g2,List.append_assoc] using Hh i n e f ls pz h ws a b k j l post
 intro o;induction o with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro j m
  conv_lhs=>unfold E4
  change Bool.rec (motive:=fun _=>Bool) (E4 i n e (Nat.shiftRight e 5) ls pz h ws (p4 rest) (a::j) (Nat.lor m a.s0)) true _=_;rw [c5,ih];simp only [g7,d5,List.any_append]
  congr 1
  exact p a j rest [] m
theorem X8 (j q e f sz ls pz:ℕ) (k:ℕ->ℕ->List B->Bool) (ws:List B)
  (x:sz ≤ f) :
  ∀ v l o,
   J2 j q e (Nat.shiftRight e 5) f sz ls pz k ws (p4 v) l o =
    (g7 j q e false f sz ls pz ws v l o).any (fun s=>k s.ls s.pz s.ws):=by
 have u:Nat.ble (Nat.sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1 ≤ f;omega)
 have t:Nat.ble sz f=true:=Nat.ble_eq.mpr x;have r:∀ (i:Bool) (a b:B) (m:ℕ) (l n h:List B),
   (Bool.rec (motive:=fun _=>Bool) false
    (e2 (Nat.sub pz (if i then Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc) else Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) fun pz0 =>
     Bool.rec (motive:=fun _=>Bool) false
      (e2 (if i then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) fun zlo =>
       e2 (if i then Nat.lor a.hi b.hi else Nat.land a.hi b.hi) fun zhi =>
        B4 j q e (Nat.shiftRight e 5) f sz pz k ws i a b m (O h) l n (p4 h)
         (if i then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) pz0 zlo zhi)
      (Nat.beq (Nat.land pz0 e) e))
    (g4 ls a.tt b.tt (if i then Nat.lor a.tt b.tt else Nat.land a.tt b.tt))) =
   (i7 j q e false f sz ls pz ws a b a.s0 b.s0 m (g2 l n h) h i).any (fun s=>k s.ls s.pz s.ws):=by
  intro i a b m l n h;unfold B4 g9 i0 i7 g2;simp only [a4,c8,n3,j2,c5,O4,k8,u,t,
   Bool.false_and,Bool.true_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true]
  cases i <;> simp only [↓reduceIte,Bool.false_eq_true]
  . cases g4 ls a.tt b.tt (Nat.land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
        cases k3 (Nat.land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,j4,j5,Bool.or_assoc]
          have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc]
          congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
  . cases g4 ls a.tt b.tt (Nat.lor a.tt b.tt)
    . simp
    . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))) e) e
      . simp
      . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
        cases k4 j (Nat.lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,j4,j5,Bool.or_assoc]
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
  conv_lhs=>unfold J2
  change Bool.rec (motive:=fun _=>Bool) (J2 j q e (Nat.shiftRight e 5) f sz ls pz k ws (p4 rest) (a::l) (Nat.lor o a.s0)) true _=_;rw [c5,ih];simp only [g7,d5,List.any_append]
  congr 1
  clear ih;have y:∀ p n m,
    l9.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 h ih2 n m =>
      Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih2 (b::n) (Nat.lor m b.s0)) true (e2 (Nat.lor a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (e2 (Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (e2 (Nat.lor a.lo b.lo) fun zlo=>e2 (Nat.lor a.hi b.hi) fun zhi =>
            B4 j q e (Nat.shiftRight e 5) f sz pz k ws true a b m suf0 l n h tt pz0 zlo zhi)
           (Nat.beq (Nat.land pz0 e) e))
         (g4 ls a.tt b.tt tt))) true (e2 (Nat.land a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (e2 (Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (e2 (Nat.land a.lo b.lo) fun zlo=>e2 (Nat.land a.hi b.hi) fun zhi =>
            B4 j q e (Nat.shiftRight e 5) f sz pz k ws false a b m suf0 l n h tt pz0 zlo zhi)
           (Nat.beq (Nat.land pz0 e) e))
         (g4 ls a.tt b.tt tt)))
     (p4 p) n m =
    (i9 j q e false f sz ls pz ws a a.s0 l p n m).any (fun s=>k s.ls s.pz s.ws):=by
   intro p;induction p with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro n m;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e2 (Nat.lor a.tt b.tt) _)) true (e2 (Nat.land a.tt b.tt) _)=_;rw [c5,c5,ih2];simp only [i9,d5,List.any_append,List.append_assoc]
    congr 1
    . rw [a4]
      have hF:=r false a b m l n h;simp only [Bool.false_eq_true,↓reduceIte,g2,List.append_assoc] at hF;exact hF
    . congr 1
      rw [a4];have hT:=r true a b m l n h;simp only [Bool.false_eq_true,↓reduceIte,g2,List.append_assoc] at hT;exact hT
  exact y rest [] o
theorem P5 (k o i j f sz ls pz:ℕ) (e:Bool)
  (m:ℕ->ℕ->List B->Bool) (ws:List B)
  (u:sz ≤ f) (v:e=Nat.ble (Nat.succ sz) f) :
  ∀ q l,
   z7 k o i j ls pz e m ws q l=true ->
    (r7 k o i f sz ls pz ws q l (O l)).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have p:Nat.ble sz f=true:=Nat.ble_eq.mpr u;intro q;induction q with
 | nil=>intro _ h;cases h
 | cons a post ih =>
  intro l h;change Bool.rec (motive:=fun _=>Bool) (z7 k o i j ls pz e m ws post (a::l)) true _=true at h;rw [c5,Bool.or_eq_true] at h;simp only [r7,List.any_append,Bool.or_eq_true]
  rcases h with h1 | h2
  . left
    unfold B3;simp only [R1,a4,c8,j2,c5,k8] at h1
    by_cases hw:Nat.beq (Nat.lor j a.s1) o=true
    . simp only [hw,↓reduceIte,a4,c8] at h1
      by_cases hp:x8 ls a.tt (Nat.xor k a.tt)=true
      . simp only [hp,↓reduceIte,a4,c8] at h1
        by_cases hg:Nat.beq (Nat.land (Nat.sub pz a.c) i) i=true
        . simp only [hg,↓reduceIte,a4,c8] at h1
          by_cases hf:q5 k (Nat.xor k a.tt) ws=true
          . simp only [hf,↓reduceIte,a4,c8,n3,j2,c5,k8,Bool.or_eq_true] at h1
            simp only [hp,hg,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,
             j4,List.any_cons,List.any_nil,Bool.or_false,p,Bool.true_and,
             ← v,k8,Bool.or_eq_true]
            rcases h1 with hd | hk
            . left
              by_cases hb:Nat.beq (Nat.lor (Nat.lor (a6 false l) (a6 false post)) a.a0) o=true
              . simp only [hb,↓reduceIte] at hd;exact Bool.and_eq_true_iff.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:e=true
              . simp only [ha,↓reduceIte,a4,c8] at hk
                by_cases n:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) i) i=true
                . simp only [n,↓reduceIte,a4,c8] at hk
                  by_cases r:Nat.beq (Nat.lor (Nat.lor (Nat.lor (a6 false l) (a6 false post)) a.a0) a.s0) o=true
                  . simp only [r,↓reduceIte] at hk
                    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ha,n⟩,r⟩,hk⟩
                  . simp only [r,↓reduceIte] at hk;cases hk
                . simp only [n,↓reduceIte] at hk;cases hk
              . simp only [ha,↓reduceIte] at hk;cases hk
          . simp only [hf,↓reduceIte] at h1;cases h1
        . simp only [hg,↓reduceIte] at h1;cases h1
      . simp only [hp,↓reduceIte] at h1;cases h1
    . simp only [hw,↓reduceIte] at h1;cases h1
  . right
    have t:O (a::l)=Nat.lor (O l) a.s0:=by
     change a.s0|||O l=O l|||a.s0;exact Nat.or_comm _ _
    rw [← t];exact ih (a::l) h2
noncomputable abbrev C7 (doAnd doOr:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->d4->ℕ->Bool) (a:B) (pre:List B) (l:d4) (mid:List B) (pm1 pm0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0)) true (e2 (Nat.lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (e2 (Nat.land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
noncomputable abbrev G9 (ls:ℕ) (doAnd doOr:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->d4->ℕ->Bool) (a:B) (pre:List B) (l:d4) (mid:List B) (pm1 pm0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0)) true (Bool.rec (motive:=fun _=>Bool)
    (e2 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) (e2 (Nat.lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (e2 (Nat.land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (Nat.beq b.tt ls))) l mid pm1 pm0
noncomputable abbrev G8 (ls:ℕ) (doAnd doOr:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->d4->ℕ->Bool) (a:B) (pre:List B) (l:d4) (mid:List B) (pm1 pm0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0)) true (e2 (Nat.lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (e2 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls)) false (Nat.ble b.tt ls))
    (e2 (Nat.land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (Nat.beq b.tt ls))) l mid pm1 pm0
noncomputable abbrev G3 (ls:ℕ) (doOr:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->d4->ℕ->Bool) (a:B) (pre:List B) (l:d4) (mid:List B) (pm1 pm0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0)) true (e2 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls))) l mid pm1 pm0
noncomputable abbrev G2 (ls:ℕ) (doAnd doOr:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->d4->ℕ->Bool) (a:B) (pre:List B) (l:d4) (mid:List B) (pm1 pm0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0)) true (e2 (Nat.lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (motive:=fun _=>Bool) (e2 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls)) false (Nat.ble b.tt ls))) l mid pm1 pm0
noncomputable abbrev K5 (doAnd doOr:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->d4->ℕ->Bool) (l:d4) (pre:List B) (pre1 pre0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor pre1 a.s1) (Nat.lor pre0 a.s0)) true (C7 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
noncomputable abbrev K6 (ls:ℕ) (doAnd doOr:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->d4->ℕ->Bool) (l:d4) (pre:List B) (pre1 pre0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor pre1 a.s1) (Nat.lor pre0 a.s0)) true (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (G8 ls doAnd doOr a pre rest [] pre1 pre0) (G9 ls doAnd doOr a pre rest [] pre1 pre0) (Nat.ble a.tt ls))
    (C7 doAnd doOr a pre rest [] pre1 pre0) (Nat.beq a.tt ls))) l pre pre1 pre0
noncomputable abbrev K7 (ls:ℕ) (doAnd doOr:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->d4->ℕ->Bool) (l:d4) (pre:List B) (pre1 pre0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a2::pre) (Nat.lor pre1 a2.s1) (Nat.lor pre0 a2.s0)) true (Bool.rec (motive:=fun _=>Bool) (G2 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (G3 ls doOr a2 pre rest2 [] pre1 pre0) (Nat.ble a2.tt ls))) l pre pre1 pre0
theorem P4 (v a1 n k sz ls pz:ℕ) (t:ℕ->ℕ->List B->Bool) (ws:List B)
  (q u:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->d4->ℕ->Bool)
  (aa:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   g4 ls a.tt b.tt (Nat.land a.tt b.tt)=true ->
   q a b (Nat.lor (U e) (U f)) (U post) (Nat.lor (O e) (O f)) (O post) e f (d6 post) (Nat.land a.tt b.tt)=true ->
   (i7 v a1 n true k sz ls pz ws a b a.s1 b.s1 (Nat.lor (U e) (U f)) (g2 e f post) post false).any (fun s=>t s.ls s.pz s.ws)=true)
  (ai:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   g4 ls a.tt b.tt (Nat.lor a.tt b.tt)=true ->
   u a b (Nat.lor (U e) (U f)) (U post) (Nat.lor (O e) (O f)) (O post) e f (d6 post) (Nat.lor a.tt b.tt)=true ->
   (i7 v a1 n true k sz ls pz ws a b a.s1 b.s1 (Nat.lor (U e) (U f)) (g2 e f post) post true).any (fun s=>t s.ls s.pz s.ws)=true) :
  x5 ls q u (d6 ws)=true ->
   (g7 v a1 n true k sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true:=by
 have l:∀ (x:B) (xs:List B),Nat.lor (U xs) x.s1=U (x::xs):=fun x xs=>by
  change U xs|||x.s1=x.s1|||U xs;exact Nat.or_comm _ _
 have r:∀ (x:B) (xs:List B),Nat.lor (O xs) x.s0=O (x::xs):=fun x xs=>by
  change O xs|||x.s0=x.s0|||O xs;exact Nat.or_comm _ _
 have j:∀ (e f:List B) (b:B),Nat.lor (Nat.lor (U e) (U f)) b.s1=Nat.lor (U e) (U (b::f)):=fun e f b=>by
  change (U e|||U f)|||b.s1=U e|||(b.s1|||U f);rw [Nat.or_assoc,Nat.or_comm (U f) b.s1]
 have o:∀ (e f:List B) (b:B),Nat.lor (Nat.lor (O e) (O f)) b.s0=Nat.lor (O e) (O (b::f)):=fun e f b=>by
  change (O e|||O f)|||b.s0=O e|||(b.s0|||O f);rw [Nat.or_assoc,Nat.or_comm (O f) b.s0]
 have i:∀ x y:ℕ,Nat.ble x y=false->y < x:=by
  intro x y h;by_contra hle;have:=Nat.ble_eq.mpr (Nat.le_of_not_lt hle);rw [this] at h;cases h
 unfold x5;dsimp only;have ab:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   (ls=0\/a.tt=ls) ->
   C7 q u a e (d6 m) f (Nat.lor (U e) (U f)) (Nat.lor (O e) (O f))=true ->
   (i9 v a1 n true k sz ls pz ws a a.s1 e m f (Nat.lor (U e) (U f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p an h
   change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e2 (Nat.lor a.tt b.tt) fun tt=>u a b (Nat.lor (U e) (U f)) (U post) (Nat.lor (O e) (O f)) (O post) e f (d6 post) tt)) true (e2 (Nat.land a.tt b.tt) fun tt=>q a b (Nat.lor (U e) (U f)) (U post) (Nat.lor (O e) (O f)) (O post) e f (d6 post) tt)=true at h
   rw [c5,c5,a4,a4,Bool.or_eq_true,Bool.or_eq_true] at h;simp only [i9,d5,c8,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left;exact aa a b e f post p (m6 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact ai a b e f post p (m6 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) an h3
 have au:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   G9 ls q u a e (d6 m) f (Nat.lor (U e) (U f)) (Nat.lor (O e) (O f))=true ->
   (i9 v a1 n true k sz ls pz ws a a.s1 e m f (Nat.lor (U e) (U f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f p h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [c5,Bool.or_eq_true] at h;simp only [i9,d5,c8,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2
   . simp only [c5,a4,c8,n3] at h1
     by_cases af:Nat.beq b.tt ls=true
     . simp only [af,↓reduceIte,a4,Bool.or_eq_true] at h1
       have ap:b.tt=ls:=Nat.beq_eq.mp af
       rcases h1 with ar | aq
       . left;left;exact aa a b e f post p (m6 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl ap)))) ar
       . left;right;exact ai a b e f post p (m6 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl ap)))) aq
     . simp only [af,Bool.false_eq_true,↓reduceIte,a4,c8] at h1
       cases hble:Nat.ble (Nat.lor a.tt b.tt) ls
       . simp only [hble,Bool.false_eq_true,↓reduceIte,a4,c8] at h1
         left;right;exact ai a b e f post p (m6 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hble))))) h1
       . simp only [hble,↓reduceIte] at h1;cases h1
   . right;rw [j,o] at h2;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have av:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls < a.tt ->
   G8 ls q u a e (d6 m) f (Nat.lor (U e) (U f)) (Nat.lor (O e) (O f))=true ->
   (i9 v a1 n true k sz ls pz ws a a.s1 e m f (Nat.lor (U e) (U f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p aj h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true at h;rw [c5,c5,Bool.or_eq_true,Bool.or_eq_true] at h;simp only [i9,d5,c8,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left
     simp only [c5,a4,c8,n3] at h1
     by_cases af:Nat.beq b.tt ls=true
     . simp only [af,↓reduceIte,a4] at h1
       exact aa a b e f post p (m6 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl (Nat.beq_eq.mp af))))) h1
     . simp only [af,Bool.false_eq_true,↓reduceIte,a4,c8] at h1
       cases hb1:Nat.ble b.tt ls
       . simp only [hb1,Bool.false_eq_true,↓reduceIte] at h1
         cases hb2:Nat.ble (Nat.land a.tt b.tt) ls
         . simp only [hb2,Bool.false_eq_true,↓reduceIte] at h1
           exact aa a b e f post p (m6 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hb2))))) h1
         . simp only [hb2,↓reduceIte] at h1;cases h1
       . simp only [hb1,↓reduceIte] at h1;cases h1
   . left;right
     rw [a4] at h2;have z:ls < Nat.lor a.tt b.tt:=lt_of_lt_of_le aj (P0 a.tt b.tt);exact ai a b e f post p (m6 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z)))) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) aj h3
 have al:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   G3 ls u a e (d6 m) f (Nat.lor (U e) (U f)) (Nat.lor (O e) (O f))=true ->
   (i9 v a1 n true k sz ls pz ws a a.s1 e m f (Nat.lor (U e) (U f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f p h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [c5,Bool.or_eq_true] at h;simp only [i9,d5,c8,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2
   . simp only [c5,a4,c8,n3] at h1
     cases hble:Nat.ble (Nat.lor a.tt b.tt) ls
     . simp only [hble,Bool.false_eq_true,↓reduceIte,a4,c8] at h1
       left;right;exact ai a b e f post p (m6 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hble))))) h1
     . simp only [hble,↓reduceIte] at h1;cases h1
   . right;rw [j,o] at h2;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have am:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls < a.tt ->
   G2 ls q u a e (d6 m) f (Nat.lor (U e) (U f)) (Nat.lor (O e) (O f))=true ->
   (i9 v a1 n true k sz ls pz ws a a.s1 e m f (Nat.lor (U e) (U f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p aj h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true at h;rw [c5,c5,Bool.or_eq_true,Bool.or_eq_true] at h;simp only [i9,d5,c8,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left
     simp only [c5,a4,c8,n3] at h1
     cases hb1:Nat.ble b.tt ls
     . simp only [hb1,Bool.false_eq_true,↓reduceIte,a4,c8] at h1
       cases hb2:Nat.ble (Nat.land a.tt b.tt) ls
       . simp only [hb2,Bool.false_eq_true,↓reduceIte] at h1
         exact aa a b e f post p (m6 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hb2))))) h1
       . simp only [hb2,↓reduceIte] at h1;cases h1
     . simp only [hb1,↓reduceIte] at h1;cases h1
   . left;right
     rw [a4] at h2;have z:ls < Nat.lor a.tt b.tt:=lt_of_lt_of_le aj (P0 a.tt b.tt);exact ai a b e f post p (m6 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z)))) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) aj h3
 have ac:∀ m e,
   ws=e.reverse++m ->
   ls=0 ->
   K5 q u (d6 m) e (U e) (O e)=true ->
   (g7 v a1 n true k sz ls pz ws m e (U e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons a rest ih =>
   intro e p an h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [c5,Bool.or_eq_true] at h;simp only [g7,d5,c8,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2
   . left
     have ae:U e=Nat.lor (U e) (U []):=by change U e=U e|||0;simp
     have ak:O e=Nat.lor (O e) (O []):=by change O e=O e|||0;simp
     rw [ae,ak] at h1;rw [ae];exact ab a e rest [] (by simpa using p) (Or.inl an) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using p) an h2
 have ad:∀ m e,
   ws=e.reverse++m ->
   K6 ls q u (d6 m) e (U e) (O e)=true ->
   (g7 v a1 n true k sz ls pz ws m e (U e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a rest ih =>
   intro e p h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [c5,Bool.or_eq_true] at h;simp only [g7,d5,c8,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2
   . left
     have ae:U e=Nat.lor (U e) (U []):=by change U e=U e|||0;simp
     have ak:O e=Nat.lor (O e) (O []):=by change O e=O e|||0;simp
     rw [ae,ak] at h1;rw [ae];rw [c8] at h1
     by_cases ag:Nat.beq a.tt ls=true
     . simp only [ag,↓reduceIte] at h1
       exact ab a e rest [] (by simpa using p) (Or.inr (Nat.beq_eq.mp ag)) h1
     . simp only [ag,Bool.false_eq_true,↓reduceIte] at h1
       rw [c8] at h1
       cases hble:Nat.ble a.tt ls
       . simp only [hble,Bool.false_eq_true,↓reduceIte] at h1
         exact av a e rest [] (by simpa using p) (i _ _ hble) h1
       . simp only [hble,↓reduceIte] at h1
         exact au a e rest [] (by simpa using p) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have ah:∀ m e,
   ws=e.reverse++m ->
   K7 ls q u (d6 m) e (U e) (O e)=true ->
   (g7 v a1 n true k sz ls pz ws m e (U e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a2 rest2 ih =>
   intro e p h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [c5,Bool.or_eq_true] at h;simp only [g7,d5,c8,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2
   . left
     have ae:U e=Nat.lor (U e) (U []):=by change U e=U e|||0;simp
     have ak:O e=Nat.lor (O e) (O []):=by change O e=O e|||0;simp
     rw [ae,ak] at h1;rw [ae];rw [c8] at h1
     cases hble:Nat.ble a2.tt ls
     . simp only [hble,Bool.false_eq_true,↓reduceIte] at h1
       exact am a2 e rest2 [] (by simpa using p) (i _ _ hble) h1
     . simp only [hble,↓reduceIte] at h1
       exact al a2 e rest2 [] (by simpa using p) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 intro h;rw [c8] at h
 by_cases h0:Nat.beq ls 0=true
 . simp only [h0,↓reduceIte] at h
   exact ac ws [] rfl (Nat.beq_eq.mp h0) h
 . simp only [h0,Bool.false_eq_true,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a rest =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (Nat.beq a.tt ls)=true at h;rw [c8] at h
    by_cases ag:Nat.beq a.tt ls=true
    . simp only [ag,↓reduceIte] at h;rw [c5,Bool.or_eq_true] at h
      simp only [g7,d5,c8,List.any_append,Bool.or_eq_true]
      rcases h with h1 | h2
      . left
        exact ab a [] rest [] rfl (Or.inr (Nat.beq_eq.mp ag)) h1
      . right
        have aw:U [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have ax:O [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have ao:Nat.lor 0 a.s1=U [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [← aw,← ax] at h2;rw [ao];exact ah rest [a] rfl h2
    . simp only [ag,Bool.false_eq_true,↓reduceIte] at h
      exact ad (a::rest) [] rfl h
theorem N8 (aa ac p k sz ls pz:ℕ) (z:ℕ->ℕ->List B->Bool) (ws:List B)
  (b1:(ws.map B.tt).Nodup)
  (t a1:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->d4->ℕ->Bool)
  (ag:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   (i7 aa ac p true k sz ls pz ws a b a.s1 b.s1 (Nat.lor (U e) (U f)) (g2 e f post) post false).any (fun s=>z s.ls s.pz s.ws)=true ->
   g4 ls a.tt b.tt (Nat.land a.tt b.tt)=true /\
   t a b (Nat.lor (U e) (U f)) (U post) (Nat.lor (O e) (O f)) (O post) e f (d6 post) (Nat.land a.tt b.tt)=true)
  (av:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   (i7 aa ac p true k sz ls pz ws a b a.s1 b.s1 (Nat.lor (U e) (U f)) (g2 e f post) post true).any (fun s=>z s.ls s.pz s.ws)=true ->
   g4 ls a.tt b.tt (Nat.lor a.tt b.tt)=true /\
   a1 a b (Nat.lor (U e) (U f)) (U post) (Nat.lor (O e) (O f)) (O post) e f (d6 post) (Nat.lor a.tt b.tt)=true) :
  (g7 aa ac p true k sz ls pz ws ws [] 0).any (fun s=>z s.ls s.pz s.ws)=true ->
   x5 ls t a1 (d6 ws)=true:=by
 have l:∀ (x:B) (xs:List B),Nat.lor (U xs) x.s1=U (x::xs):=fun x xs=>by
  change U xs|||x.s1=x.s1|||U xs;exact Nat.or_comm _ _
 have v:∀ (x:B) (xs:List B),Nat.lor (O xs) x.s0=O (x::xs):=fun x xs=>by
  change O xs|||x.s0=x.s0|||O xs;exact Nat.or_comm _ _
 have j:∀ (e f:List B) (b:B),Nat.lor (Nat.lor (U e) (U f)) b.s1=Nat.lor (U e) (U (b::f)):=fun e f b=>by
  change (U e|||U f)|||b.s1=U e|||(b.s1|||U f);rw [Nat.or_assoc,Nat.or_comm (U f) b.s1]
 have q:∀ (e f:List B) (b:B),Nat.lor (Nat.lor (O e) (O f)) b.s0=Nat.lor (O e) (O (b::f)):=fun e f b=>by
  change (O e|||O f)|||b.s0=O e|||(b.s0|||O f);rw [Nat.or_assoc,Nat.or_comm (O f) b.s0]
 have i:∀ x y:ℕ,y < x->Nat.ble x y=false:=by
  intro x y h;cases hb:Nat.ble x y
  . rfl
  . have:=Nat.ble_eq.mp hb;omega
 unfold x5;dsimp only;have ah:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   (i9 aa ac p true k sz ls pz ws a a.s1 e m f (Nat.lor (U e) (U f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   C7 t a1 a e (d6 m) f (Nat.lor (U e) (U f)) (Nat.lor (O e) (O f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f u h;simp only [i9,d5,c8,List.any_append,Bool.or_eq_true] at h
   change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e2 (Nat.lor a.tt b.tt) fun tt=>a1 a b (Nat.lor (U e) (U f)) (U post) (Nat.lor (O e) (O f)) (O post) e f (d6 post) tt)) true (e2 (Nat.land a.tt b.tt) fun tt=>t a b (Nat.lor (U e) (U f)) (U post) (Nat.lor (O e) (O f)) (O post) e f (d6 post) tt)=true
   rw [c5,c5,a4,a4,Bool.or_eq_true,Bool.or_eq_true]
   rcases h with (h1 | h2) | h3
   . left;exact (ag a b e f post u h1).2
   . right;left;simpa only [a4] using (av a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) h3
 have ba:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->a.tt ≤ ls ->
   (i9 aa ac p true k sz ls pz ws a a.s1 e m f (Nat.lor (U e) (U f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   G9 ls t a1 a e (d6 m) f (Nat.lor (U e) (U f)) (Nat.lor (O e) (O f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r af h;simp only [i9,d5,c8,List.any_append,Bool.or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [c5,Bool.or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [c5,a4,c8,n3];have ⟨o,ad⟩:=ag a b e f post u h1;have hpor':=(m6 _ _ _ _).mp o;have ak:Nat.land a.tt b.tt ≤ ls:=le_trans (O6 a.tt b.tt) af
     have b2:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact h | omega
     simp only [Nat.beq_eq.mpr b2,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,a4,ad,true_or,or_true]
   . left
     simp only [c5,a4,c8,n3];have ⟨o,ad⟩:=av a b e f post u h2
     by_cases ap:Nat.beq b.tt ls=true
     . simp only [ap,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,a4,ad,true_or,or_true]
     . have ab:b.tt≠ls:=fun he=>ap (Nat.beq_eq.mpr he)
       have hpor':=(m6 _ _ _ _).mp o;have aj:ls < Nat.lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
       simp only [ap,i _ _ aj,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,a4,c8,ad,true_or,or_true]
   . right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r af h3
 have bb:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls ->
   (i9 aa ac p true k sz ls pz ws a a.s1 e m f (Nat.lor (U e) (U f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   G8 ls t a1 a e (d6 m) f (Nat.lor (U e) (U f)) (Nat.lor (O e) (O f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r h;simp only [i9,d5,c8,List.any_append,Bool.or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true;rw [c5,c5,Bool.or_eq_true,Bool.or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [c5,a4,c8,n3];have ⟨o,ad⟩:=ag a b e f post u h1
     by_cases ap:Nat.beq b.tt ls=true
     . simp only [ap,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,a4,ad,true_or,or_true]
     . have ab:b.tt≠ls:=fun he=>ap (Nat.beq_eq.mpr he)
       have hpor':=(m6 _ _ _ _).mp o;have aj:ls < Nat.land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
       have ar:ls < b.tt:=lt_of_lt_of_le aj (W8 a.tt b.tt);simp only [ap,i _ _ ar,i _ _ aj,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,a4,c8,ad,true_or,or_true]
   . right;left;simpa only [a4] using (av a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r h3
 have ay:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->a.tt ≤ ls->(∀ b ∈ m,b.tt≠ls) ->
   (i9 aa ac p true k sz ls pz ws a a.s1 e m f (Nat.lor (U e) (U f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   G3 ls a1 a e (d6 m) f (Nat.lor (U e) (U f)) (Nat.lor (O e) (O f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r af am h;have ab:b.tt≠ls:=am b (by simp)
   simp only [i9,d5,c8,List.any_append,Bool.or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [c5,Bool.or_eq_true]
   rcases h with (h1 | h2) | h3
   . exfalso
     have hpor':=(m6 _ _ _ _).mp (ag a b e f post u h1).1;have ak:Nat.land a.tt b.tt ≤ ls:=le_trans (O6 a.tt b.tt) af
     rcases hpor' with h | h | h | h <;> first | exact n h | exact r h | exact ab h | omega
   . left
     simp only [c5,a4,c8,n3];have ⟨o,ad⟩:=av a b e f post u h2;have hpor':=(m6 _ _ _ _).mp o;have aj:ls < Nat.lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
     simp only [i _ _ aj,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,a4,c8,ad,true_or,or_true]
   . right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r af (fun x hx=>am x (by simp [hx])) h3
 have az:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->(∀ b ∈ m,b.tt≠ls) ->
   (i9 aa ac p true k sz ls pz ws a a.s1 e m f (Nat.lor (U e) (U f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   G2 ls t a1 a e (d6 m) f (Nat.lor (U e) (U f)) (Nat.lor (O e) (O f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r am h;have ab:b.tt≠ls:=am b (by simp)
   simp only [i9,d5,c8,List.any_append,Bool.or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true;rw [c5,c5,Bool.or_eq_true,Bool.or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [c5,a4,c8,n3];have ⟨o,ad⟩:=ag a b e f post u h1;have hpor':=(m6 _ _ _ _).mp o;have aj:ls < Nat.land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
     have ar:ls < b.tt:=lt_of_lt_of_le aj (W8 a.tt b.tt);simp only [i _ _ ar,i _ _ aj,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,a4,c8,ad,true_or,or_true]
   . right;left;simpa only [a4] using (av a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r (fun x hx=>am x (by simp [hx])) h3
 have ai:∀ m e,
   ws=e.reverse++m ->
   (g7 aa ac p true k sz ls pz ws m e (U e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   K5 t a1 (d6 m) e (U e) (O e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a rest ih =>
   intro e u h;simp only [g7,d5,c8,List.any_append,Bool.or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [c5,Bool.or_eq_true]
   rcases h with h1 | h2
   . left
     have an:U e=Nat.lor (U e) (U []):=by change U e=U e|||0;simp
     have aw:O e=Nat.lor (O e) (O []):=by change O e=O e|||0;simp
     rw [an] at h1;rw [an,aw];exact ah a e rest [] (by simpa using u) h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using u) h2
 have al:∀ m e,
   ws=e.reverse++m ->
   ls≠0 ->
   (g7 aa ac p true k sz ls pz ws m e (U e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   K6 ls t a1 (d6 m) e (U e) (O e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons a rest ih =>
   intro e u n h;simp only [g7,d5,c8,List.any_append,Bool.or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [c5,Bool.or_eq_true]
   rcases h with h1 | h2
   . left
     have an:U e=Nat.lor (U e) (U []):=by change U e=U e|||0;simp
     have aw:O e=Nat.lor (O e) (O []):=by change O e=O e|||0;simp
     rw [an] at h1;rw [an,aw];rw [c8]
     by_cases aq:Nat.beq a.tt ls=true
     . simp only [aq,↓reduceIte]
       exact ah a e rest [] (by simpa using u) h1
     . simp only [aq,Bool.false_eq_true,↓reduceIte]
       have r:a.tt≠ls:=fun he=>aq (Nat.beq_eq.mpr he)
       cases hble:Nat.ble a.tt ls
       . simp only [hble,Bool.false_eq_true,↓reduceIte]
         exact bb a e rest [] (by simpa using u) n r h1
       . simp only [hble,↓reduceIte]
         exact ba a e rest [] (by simpa using u) n r (Nat.ble_eq.mp hble) h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using u) n h2
 have au:∀ m e,
   ws=e.reverse++m ->
   ls≠0->(∀ x ∈ m,x.tt≠ls) ->
   (g7 aa ac p true k sz ls pz ws m e (U e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   K7 ls t a1 (d6 m) e (U e) (O e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 rest2 ih =>
   intro e u n am h;have ao:a2.tt≠ls:=am a2 (by simp)
   have ae:∀ x ∈ rest2,x.tt≠ls:=fun x hx=>am x (by simp [hx])
   simp only [g7,d5,c8,List.any_append,Bool.or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [c5,Bool.or_eq_true]
   rcases h with h1 | h2
   . left
     have an:U e=Nat.lor (U e) (U []):=by change U e=U e|||0;simp
     have aw:O e=Nat.lor (O e) (O []):=by change O e=O e|||0;simp
     rw [an] at h1;rw [an,aw]
     cases hble:Nat.ble a2.tt ls
     . simp only [hble,Bool.false_eq_true,↓reduceIte]
       exact az a2 e rest2 [] (by simpa using u) n ao ae h1
     . simp only [hble,↓reduceIte]
       exact ay a2 e rest2 [] (by simpa using u) n ao (Nat.ble_eq.mp hble) ae h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using u) n ae h2
 intro h;rw [c8]
 by_cases h0:Nat.beq ls 0=true
 . simp only [h0,↓reduceIte]
   exact ai ws [] rfl h
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have n:ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a rest =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (Nat.beq a.tt ls)=true;rw [c8]
    by_cases aq:Nat.beq a.tt ls=true
    . simp only [aq,↓reduceIte];rw [c5,Bool.or_eq_true]
      simp only [g7,d5,c8,List.any_append,Bool.or_eq_true] at h
      rcases h with h1 | h2
      . left
        exact ah a [] rest [] rfl h1
      . right
        have bc:U [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have bd:O [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have b0:Nat.lor 0 a.s1=U [a]:=by change 0|||a.s1=a.s1|||0;simp
        have ax:a.tt ∉ rest.map B.tt:=(List.nodup_cons.mp b1).1;have ae:∀ x ∈ rest,x.tt≠ls:=fun x hx he =>
         ax (List.mem_map.mpr ⟨x,hx,he.trans (Nat.beq_eq.mp aq).symm⟩)
        rw [b0] at h2;rw [← bc,← bd];exact au rest [a] rfl n ae h2
    . simp only [aq,Bool.false_eq_true,↓reduceIte]
      exact al (a::rest) [] rfl n h
theorem W9 (pz h ls:ℕ)
  (n p:B->Bool->B->Bool->ℕ->ℕ->List B->List B->c0->ℕ->Bool)
  (o q:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->d4->ℕ->Bool)
  (hA:∀ a b j e f post tt,
   n a (Nat.beq (Nat.land (Nat.sub pz a.c) h) h) b (Nat.beq (Nat.land (Nat.sub pz b.c) h) h) j (U post) e f (e9 pz h post) tt =
   o a b j (U post) (Nat.lor (O e) (O f)) (O post) e f (d6 post) tt)
  (hO:∀ a b j e f post tt,
   p a (Nat.beq (Nat.land (Nat.sub pz a.c) h) h) b (Nat.beq (Nat.land (Nat.sub pz b.c) h) h) j (U post) e f (e9 pz h post) tt =
   q a b j (U post) (Nat.lor (O e) (O f)) (O post) e f (d6 post) tt)
  (ws:List B) :
  E8 ls n p (e9 pz h ws)=x5 ls o q (d6 ws):=by
 have m:∀ (x:B) (xs:List B),Nat.lor (O xs) x.s0=O (x::xs):=fun x xs=>by
  change O xs|||x.s0=x.s0|||O xs;exact Nat.or_comm _ _
 have l:∀ (e f:List B) (b:B),Nat.lor (Nat.lor (O e) (O f)) b.s0=Nat.lor (O e) (O (b::f)):=fun e f b=>by
  change (O e|||O f)|||b.s0=O e|||(b.s0|||O f);rw [Nat.or_assoc,Nat.or_comm (O f) b.s0]
 have aa:∀ e:List B,O e=Nat.lor (O e) (O []):=fun e=>by change O e=O e|||0;simp
 have ad:∀ a:B,a.s0=O [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let ck (w:B):=Nat.beq (Nat.land (Nat.sub pz w.c) h) h
 let iF (a:B) (ka:Bool) (e:List B) (k:c0):=c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih (b::f) (Nat.lor j b.s1)) true (p a ka b kb j suf1 e f post (Nat.lor a.tt b.tt))) true (n a ka b kb j suf1 e f post (Nat.land a.tt b.tt))) k
 let iL (a:B) (ka:Bool) (e:List B) (k:c0):=c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (motive:=fun _=>Bool) (ih (b::f) (Nat.lor j b.s1)) true (Bool.rec (motive:=fun _=>Bool) (let tt:=Nat.lor a.tt b.tt;Bool.rec (motive:=fun _=>Bool) (p a ka b kb j suf1 e f post tt) false (Nat.ble tt ls)) (Bool.rec (motive:=fun _=>Bool) (p a ka b kb j suf1 e f post (Nat.lor a.tt b.tt)) true (n a ka b kb j suf1 e f post (Nat.land a.tt b.tt))) (Nat.beq b.tt ls))) k
 let iG (a:B) (ka:Bool) (e:List B) (k:c0):=c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih (b::f) (Nat.lor j b.s1)) true (p a ka b kb j suf1 e f post (Nat.lor a.tt b.tt))) true (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (let tt:=Nat.land a.tt b.tt;Bool.rec (motive:=fun _=>Bool) (n a ka b kb j suf1 e f post tt) false (Nat.ble tt ls)) false (Nat.ble b.tt ls)) (n a ka b kb j suf1 e f post (Nat.land a.tt b.tt)) (Nat.beq b.tt ls))) k
 let z (a:B) (ka:Bool) (e:List B) (k:c0):=c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (motive:=fun _=>Bool) (ih (b::f) (Nat.lor j b.s1)) true (let tt:=Nat.lor a.tt b.tt;Bool.rec (motive:=fun _=>Bool) (p a ka b kb j suf1 e f post tt) false (Nat.ble tt ls))) k
 let a1 (a:B) (ka:Bool) (e:List B) (k:c0):=c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih (b::f) (Nat.lor j b.s1)) true (p a ka b kb j suf1 e f post (Nat.lor a.tt b.tt))) true (Bool.rec (motive:=fun _=>Bool) (let tt:=Nat.land a.tt b.tt;Bool.rec (motive:=fun _=>Bool) (n a ka b kb j suf1 e f post tt) false (Nat.ble tt ls)) false (Nat.ble b.tt ls))) k
 have r:∀ a e k f j,iF a (ck a) e (e9 pz h k) f j=C7 o q a e (d6 k) f j (Nat.lor (O e) (O f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [iF,ck,e9,d6,C7] at ih ⊢;rw [hA,hO,l,ih (b::f) (Nat.lor j b.s1)];rfl
 have ab:∀ a e k f j,iL a (ck a) e (e9 pz h k) f j=G9 ls o q a e (d6 k) f j (Nat.lor (O e) (O f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [iL,ck,e9,d6,G9] at ih ⊢;rw [hA,hO,l,ih (b::f) (Nat.lor j b.s1)];rfl
 have ac:∀ a e k f j,iG a (ck a) e (e9 pz h k) f j=G8 ls o q a e (d6 k) f j (Nat.lor (O e) (O f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [iG,ck,e9,d6,G8] at ih ⊢;rw [hA,hO,l,ih (b::f) (Nat.lor j b.s1)];rfl
 have v:∀ a e k f j,z a (ck a) e (e9 pz h k) f j=G3 ls q a e (d6 k) f j (Nat.lor (O e) (O f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [z,ck,e9,d6,G3] at ih ⊢;rw [hO,l,ih (b::f) (Nat.lor j b.s1)];rfl
 have y:∀ a e k f j,a1 a (ck a) e (e9 pz h k) f j=G2 ls o q a e (d6 k) f j (Nat.lor (O e) (O f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [a1,ck,e9,d6,G2] at ih ⊢;rw [hA,hO,l,ih (b::f) (Nat.lor j b.s1)];rfl
 have u:∀ k e i,c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false) (fun a ka _ rest ih e i=>Bool.rec (motive:=fun _=>Bool) (ih (a::e) (Nat.lor i a.s1)) true (iF a ka e rest [] i)) (e9 pz h k) e i=K5 o q (d6 k) e i (O e):=by
  intro k;induction k with | nil=>intro _ _;rfl | cons a rest ih=>intro e i;dsimp only [e9,d6,K5];rw [r,m,← aa e,ih (a::e) (Nat.lor i a.s1)]
 have t:∀ k e i,c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false) (fun a ka _ rest ih e i=>Bool.rec (motive:=fun _=>Bool) (ih (a::e) (Nat.lor i a.s1)) true (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (iG a ka e rest [] i) (iL a ka e rest [] i) (Nat.ble a.tt ls)) (iF a ka e rest [] i) (Nat.beq a.tt ls))) (e9 pz h k) e i=K6 ls o q (d6 k) e i (O e):=by
  intro k;induction k with | nil=>intro _ _;rfl | cons a rest ih=>intro e i;dsimp only [e9,d6,K6];rw [ac,ab,r,m,← aa e,ih (a::e) (Nat.lor i a.s1)]
 have s:∀ k e i,c0.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false) (fun a2 ka2 _ rest2 ih e i=>Bool.rec (motive:=fun _=>Bool) (ih (a2::e) (Nat.lor i a2.s1)) true (Bool.rec (motive:=fun _=>Bool) (a1 a2 ka2 e rest2 [] i) (z a2 ka2 e rest2 [] i) (Nat.ble a2.tt ls))) (e9 pz h k) e i=K7 ls o q (d6 k) e i (O e):=by
  intro k;induction k with | nil=>intro _ _;rfl | cons a2 rest2 ih=>intro e i;dsimp only [e9,d6,K7];rw [y,v,m,← aa e,ih (a2::e) (Nat.lor i a2.s1)]
 unfold E8 x5;dsimp only
 cases Nat.beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a rest=>change Bool.rec (motive:=fun _=>Bool) _ _ (Nat.beq a.tt ls)=_;have hF:=r a [] rest [] 0;dsimp only [iF,ck] at hF;rw [t (a::rest) [] 0,s rest [a] a.s1,hF,← ad a];rfl
 . exact u ws [] 0
lemma Ga (n f e pz:ℕ) (j:ℕ->ℕ->List B->Bool) (ws:List B)
  (a:B) (ka:Bool) (b:B) (kb:Bool) (l h:ℕ) (k m:List B) (i:c0) (tt:ℕ) :
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (D7 n f e pz j ws a b l h k m i tt)
    (u4 n f e pz j ws a b b l h k m i tt)
    kb)
   (Bool.rec (motive:=fun _=>Bool)
    (u4 n f e pz j ws a b a l h k m i tt)
    (o2 n f e pz false j ws a true b true l h k m i tt)
    kb)
   ka =
  o2 n f e pz false j ws a ka b kb l h k m i tt:=by
 cases ka <;> cases kb <;> simp [D7,u4,o2,c8,n3]
lemma Gk (k o f e pz:ℕ) (j:ℕ->ℕ->List B->Bool) (ws:List B)
  (a:B) (ka:Bool) (b:B) (kb:Bool) (m h:ℕ) (l n:List B) (i:c0) (tt:ℕ) :
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (D9 k o f e pz j ws a b m h l n i tt)
    (u5 k o f e pz j ws a b b m h l n i tt)
    kb)
   (Bool.rec (motive:=fun _=>Bool)
    (u5 k o f e pz j ws a b a m h l n i tt)
    (o4 k o f e pz false j ws a true b true m h l n i tt)
    kb)
   ka =
  o4 k o f e pz false j ws a ka b kb m h l n i tt:=by
 cases ka <;> cases kb <;> simp [D9,u5,o4,c8,n3]
lemma X2 (j k f e l ls pz:ℕ) (i:ℕ->ℕ->List B->Bool) (ws:List B) :
  C4 j k f e l ls pz i ws (e9 pz f ws) =
  E8 ls
   (o2 k f e pz (Nat.beq l k) i ws)
   (o4 j k f e pz (Nat.beq l k) i ws)
   (e9 pz f ws):=by
 unfold C4
 cases h:Nat.beq l k
 . change Q3 j k f e ls pz i ws (e9 pz f ws)=_
   have h1:Q3 j k f e ls pz i ws (e9 pz f ws) =
    E8 ls
     (fun a ka b kb pm1 suf1 pre mid post tt =>
      Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool)
        (D7 k f e pz i ws a b pm1 suf1 pre mid post tt)
        (u4 k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
       (Bool.rec (motive:=fun _=>Bool)
        (u4 k f e pz i ws a b a pm1 suf1 pre mid post tt)
        (o2 k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka)
     (fun a ka b kb pm1 suf1 pre mid post tt =>
      Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool)
        (D9 j k f e pz i ws a b pm1 suf1 pre mid post tt)
        (u5 j k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
       (Bool.rec (motive:=fun _=>Bool)
        (u5 j k f e pz i ws a b a pm1 suf1 pre mid post tt)
        (o4 j k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka)
     (e9 pz f ws):=rfl
   rw [h1];have hA:(fun a ka b kb pm1 suf1 pre mid post tt =>
     Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (D7 k f e pz i ws a b pm1 suf1 pre mid post tt)
       (u4 k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
      (Bool.rec (motive:=fun _=>Bool)
       (u4 k f e pz i ws a b a pm1 suf1 pre mid post tt)
       (o2 k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka) =
     o2 k f e pz false i ws:=by
    funext a ka b kb pm1 suf1 pre mid post tt;exact Ga ..
   have hO:(fun a ka b kb pm1 suf1 pre mid post tt =>
     Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (D9 j k f e pz i ws a b pm1 suf1 pre mid post tt)
       (u5 j k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
      (Bool.rec (motive:=fun _=>Bool)
       (u5 j k f e pz i ws a b a pm1 suf1 pre mid post tt)
       (o4 j k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka) =
     o4 j k f e pz false i ws:=by
    funext a ka b kb pm1 suf1 pre mid post tt;exact Gk ..
   rw [hA,hO]
 . rfl
abbrev f1 (guard:ℕ) (isOr:Bool) (a b:B):B :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 let lo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let hi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a0:=Nat.xor s1 s0
 let xa:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let yb:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,Nat.xor (Nat.shiftRight guard 5) zc⟩
noncomputable abbrev w9 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List B->Bool) (ws:List B) (isOr:Bool) (a b:B) (pre mid post:List B):Bool :=
 e2 (Nat.sub pz (if isOr then Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc) else Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (e2 (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) fun zlo =>
    e2 (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi) fun zhi =>
    e2 (Nat.xor zlo zhi) fun zs1 =>
    e2 (Nat.land zlo zs1) fun zs0 =>
    e2 (Nat.lor (Nat.lor (Nat.lor (O pre) (O mid)) (O post)) zs0) fun base0 =>
     let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
     Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (e2 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (e2 (Nat.xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g9 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e1 mid (i3 (d6 post)) fun m=>e1 pre m fun r=>next tt pzb (nw::b::r)) (i0 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e1 mid (i3 (d6 post)) fun m=>e1 pre m fun r=>next tt pzb (nw::b::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (k3 tt ws) (k4 cell tt ws) isOr)) (Nat.beq (Nat.land pzb guard) guard)) (Nat.beq (Nat.lor base0 b.s0) m60)) true (Bool.rec (motive:=fun _=>Bool) false (e2 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (e2 (Nat.xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g9 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e1 mid (i3 (d6 post)) fun m=>e1 pre m fun r=>next tt pza (nw::a::r)) (i0 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e1 mid (i3 (d6 post)) fun m=>e1 pre m fun r=>next tt pza (nw::a::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (k3 tt ws) (k4 cell tt ws) isOr)) (Nat.beq (Nat.land pza guard) guard)) (Nat.beq (Nat.lor base0 a.s0) m60))) true (e2 (Nat.lor (Nat.lor (U pre) (U mid)) (U post)) fun other1=>Bool.rec (motive:=fun _=>Bool) false (e2 (Nat.xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g9 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e1 mid (i3 (d6 post)) fun m=>e1 pre m fun r=>next tt pz0 (nw::r)) (i0 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e1 mid (i3 (d6 post)) fun m=>e1 pre m fun r=>next tt pz0 (nw::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (k3 tt ws) (k4 cell tt ws) isOr)) (I8 m60 zs0 zs1 za0 pre mid (d6 post))) (Bool.rec (motive:=fun _=>Bool) (Nat.beq (Nat.lor other1 za0) m60) true (Nat.beq (Nat.lor other1 zs0) m60))) (Nat.beq (Nat.lor other1 zs1) m60)))
   (Nat.beq (Nat.land pz0 guard) guard)
noncomputable abbrev x0 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List B->Bool) (ws:List B) (isOr:Bool) (a b:B) (pre mid post:List B):Bool :=
 e2 (Nat.sub pz (if isOr then Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc) else Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (e2 (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) fun zlo =>
    e2 (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi) fun zhi =>
    e2 (Nat.xor zlo zhi) fun zs1 =>
    e2 (Nat.lor (Nat.lor (Nat.lor (U pre) (U mid)) (U post)) zs1) fun baseZ =>
     let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
     let mkC (k:B->List B->Bool):Bool :=
      Bool.rec (motive:=fun _=>Bool) false (e2 (Nat.land zlo zs1) fun zs0=>e2 (Nat.xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g9 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e1 mid (i3 (d6 post)) fun m=>e1 pre m fun r=>k nw r) (i0 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e1 mid (i3 (d6 post)) fun m=>e1 pre m fun r=>k nw r) isOr) (Bool.rec (motive:=fun _=>Bool) (k3 tt ws) (k4 cell tt ws) isOr)
     Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (e2 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>Bool.rec (motive:=fun _=>Bool) (next tt pzab (nw::a::b::r)) (Bool.rec (motive:=fun _=>Bool) false (next tt pzab (nw::a::b::r)) (p0 m60 (nw::a::b::r))) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext)) (Nat.beq (Nat.land pzab guard) guard)) true (Bool.rec (motive:=fun _=>Bool) false (e2 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>next tt pzb (nw::b::r)) (Nat.beq (Nat.land pzb guard) guard)) (Nat.beq (Nat.lor baseZ b.s1) m60))) true (Bool.rec (motive:=fun _=>Bool) false (e2 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>next tt pza (nw::a::r)) (Nat.beq (Nat.land pza guard) guard)) (Nat.beq (Nat.lor baseZ a.s1) m60))) true (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>next tt pz0 (nw::r)) (Nat.beq baseZ m60)))
   (Nat.beq (Nat.land pz0 guard) guard)
theorem Mu (o l e f sz ls pz:ℕ) (m:ℕ->ℕ->List B->Bool) (ws:List B)
  (ag:Nat.succ sz=f) :
  C4 o l e (Nat.shiftRight e 5) (O ws) ls pz m ws (e9 pz e ws)=true ->
   (g7 o l e true f sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have a1:Nat.ble (Nat.sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1 ≤ f;omega)
 have z:Nat.ble sz f=true:=Nat.ble_eq.mpr (by omega)
 have y:Nat.ble (Nat.succ sz) f=true:=Nat.ble_eq.mpr (by omega)
 have ab:Nat.beq sz f=false:=by cases h:Nat.beq sz f with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have aa:Nat.beq (Nat.succ sz) f=true:=Nat.beq_eq.mpr ag;have a2:Nat.beq (Nat.succ (Nat.succ sz)) f=false:=by cases h:Nat.beq (Nat.succ (Nat.succ sz)) f with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (p:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   g4 ls a.tt b.tt (if p then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true ->
   (if p then o4 o l e (Nat.shiftRight e 5) pz (Nat.beq (O ws) l) m ws
    a (Nat.beq (Nat.land (Nat.sub pz a.c) e) e) b (Nat.beq (Nat.land (Nat.sub pz b.c) e) e)
    (Nat.lor (U j) (U k)) (U i) j k (e9 pz e i) (Nat.lor a.tt b.tt)
    else o2 l e (Nat.shiftRight e 5) pz (Nat.beq (O ws) l) m ws
    a (Nat.beq (Nat.land (Nat.sub pz a.c) e) e) b (Nat.beq (Nat.land (Nat.sub pz b.c) e) e)
    (Nat.lor (U j) (U k)) (U i) j k (e9 pz e i) (Nat.land a.tt b.tt))=true ->
   (i7 o l e true f sz ls pz ws a b a.s1 b.s1 (Nat.lor (U j) (U k)) (g2 j k i) i p).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro p a b j k i t n h
  cases p <;> (
   simp only [o2,o4,Bool.false_eq_true,↓reduceIte] at n h;obtain ⟨ah,h⟩:=f4 h;rw [c5,c5,c5,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true] at h;unfold i7;simp only [Bool.false_eq_true,↓reduceIte,n,ah,Bool.not_true,a1,z,y,ab,aa,a2,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    j7,List.any_append,j4,j5,Bool.or_eq_true]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f4 h1
     first | unfold E6 at h1 | unfold F0 at h1
     obtain ⟨hf,h1⟩:=f4 h1;simp only [j7] at hb
     (first | unfold g9 at h1 | unfold i0 at h1)
     simp only [j2,m8] at h1;simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j4,j5,Bool.or_eq_true];left;left;left;exact Bool.and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f4 h2;obtain ⟨hb,h2⟩:=f4 h2
     simp only [j7] at hb
     first | unfold z4 at h2 | unfold z6 at h2
     obtain ⟨af,h2⟩:=f4 h2;obtain ⟨u,h2⟩:=f4 h2;simp only [j7] at u;obtain ⟨r,h2⟩:=f4 h2;obtain ⟨hf,h2⟩:=f4 h2
     (first | unfold g9 at h2 | unfold i0 at h2);simp only [j2,m8] at h2
     simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j4,j5,Bool.or_eq_true]
     first
     | (have hd:=w4 l (f1 e false a b) a j k (e9 pz e i);simp only [f1,Bool.false_eq_true,↓reduceIte,m8] at hd;rw [hd] at r)
     | (have hd:=w4 l (f1 e true a b) a j k (e9 pz e i);simp only [f1,Bool.false_eq_true,↓reduceIte,m8] at hd;rw [hd] at r)
     left;left;right;exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨af,hb⟩,u⟩,Bool.and_eq_true_iff.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f4 h3;obtain ⟨hb,h3⟩:=f4 h3
     simp only [j7] at hb
     first | unfold z4 at h3 | unfold z6 at h3
     obtain ⟨ae,h3⟩:=f4 h3;obtain ⟨u,h3⟩:=f4 h3;simp only [j7] at u;obtain ⟨r,h3⟩:=f4 h3;obtain ⟨hf,h3⟩:=f4 h3
     (first | unfold g9 at h3 | unfold i0 at h3);simp only [j2,m8] at h3
     simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j4,j5,Bool.or_eq_true]
     first
     | (have hd:=w4 l (f1 e false a b) b j k (e9 pz e i);simp only [f1,Bool.false_eq_true,↓reduceIte,m8] at hd;rw [hd] at r)
     | (have hd:=w4 l (f1 e true a b) b j k (e9 pz e i);simp only [f1,Bool.false_eq_true,↓reduceIte,m8] at hd;rw [hd] at r)
     left;right;exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ae,hb⟩,u⟩,Bool.and_eq_true_iff.mpr ⟨r,h3⟩⟩
   . obtain ⟨ad,h4⟩:=f4 h4
     have x:O ws=l:=Nat.beq_eq.mp ad
     first | unfold P7 at h4 | unfold P9 at h4
     obtain ⟨v,h4⟩:=f4 h4;obtain ⟨ac,h4⟩:=f4 h4;obtain ⟨hf,h4⟩:=f4 h4
     conv at ac=>arg 1;arg 1;rw [← x]
     (first | unfold g9 at h4 | unfold i0 at h4);simp only [j2,m8] at h4
     simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j4,j5,Bool.or_eq_true]
     first
     | (have hc:=(I0 (f1 e false a b) a b j k i).symm;simp only [f1,Bool.false_eq_true,↓reduceIte] at hc;rw [← t] at hc;rw [hc] at ac)
     | (have hc:=(I0 (f1 e true a b) a b j k i).symm;simp only [f1,Bool.false_eq_true,↓reduceIte] at hc;rw [← t] at hc;rw [hc] at ac)
     right;exact Bool.and_eq_true_iff.mpr ⟨v,Bool.and_eq_true_iff.mpr ⟨ac,h4⟩⟩)
 rw [X2];rw [W9 pz e ls _ _
  (fun a b pm1 suf1 _ _ j k i tt=>o2 l e (Nat.shiftRight e 5) pz (Nat.beq (O ws) l) m ws a (Nat.beq (Nat.land (Nat.sub pz a.c) e) e) b (Nat.beq (Nat.land (Nat.sub pz b.c) e) e) pm1 suf1 j k (e9 pz e (i3 i)) tt)
  (fun a b pm1 suf1 _ _ j k i tt=>o4 o l e (Nat.shiftRight e 5) pz (Nat.beq (O ws) l) m ws a (Nat.beq (Nat.land (Nat.sub pz a.c) e) e) b (Nat.beq (Nat.land (Nat.sub pz b.c) e) e) pm1 suf1 j k (e9 pz e (i3 i)) tt)
  (fun a b pm1 j k i tt=>by simp only [j3])
  (fun a b pm1 j k i tt=>by simp only [j3])
  ws]
 exact P4 o l e f sz ls pz m ws _ _
  (fun a b j k i t n h=>q false a b j k i t n (by simpa only [j3,Bool.false_eq_true,↓reduceIte] using h))
  (fun a b j k i t n h=>q true a b j k i t n (by simpa only [j3,↓reduceIte] using h))
theorem Mt (o q f e ls pz:ℕ) (m:ℕ->ℕ->List B->Bool) (ws:List B) :
  G0 o q f (Nat.shiftRight f 5) ls pz m ws (d6 ws)=true ->
   (g7 o q f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:Nat.ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 ≤ e;omega)
 have u:Nat.ble e e=true:=Nat.ble_eq.mpr (le_refl _);have t:Nat.ble (Nat.succ e) e=false:=by cases h:Nat.ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have y:Nat.beq e e=true:=Nat.beq_eq.mpr rfl;have x:Nat.beq (Nat.succ e) e=false:=by cases h:Nat.beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   g4 ls a.tt b.tt (if n then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true ->
   w9 o q f pz m ws n a b j k i=true ->
   (i7 o q f true e e ls pz ws a b a.s1 b.s1 (Nat.lor (U j) (U k)) (g2 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [w9,Bool.false_eq_true,↓reduceIte] at l h;rw [a4] at h;obtain ⟨ab,h⟩:=f4 h;rw [a4,a4,a4,a4,a4,c5,c5,Bool.or_eq_true,Bool.or_eq_true] at h;unfold i7;simp only [Bool.false_eq_true,↓reduceIte,l,ab,Bool.not_true,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    j7,List.any_append,List.any_nil,j4,j5,Bool.or_eq_true]
   rcases h with h1 | h2 | h3
   . rw [a4] at h1;obtain ⟨hb,h1⟩:=f4 h1;simp only [j7] at hb;rw [a4] at h1
     obtain ⟨z,h1⟩:=f4 h1;simp only [j7] at z;obtain ⟨a1,h1⟩:=f4 h1;obtain ⟨hf,h1⟩:=f4 h1
     (first | unfold g9 at h1 | unfold i0 at h1);simp only [a4,j2,j3] at h1
     simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_nil,j4,j5,Bool.or_eq_true,Bool.or_false]
     first
     | (have hd:=I4 q (f1 f false a b) j k (d6 i);simp only [f1,Bool.false_eq_true,↓reduceIte,j3] at hd;rw [hd] at a1)
     | (have hd:=I4 q (f1 f true a b) j k (d6 i);simp only [f1,Bool.false_eq_true,↓reduceIte,j3] at hd;rw [hd] at a1)
     rw [c5] at z;left;left;exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hb,z⟩,Bool.and_eq_true_iff.mpr ⟨a1,h1⟩⟩
   . obtain ⟨r,h2⟩:=f4 h2;rw [a4] at h2
     obtain ⟨aa,h2⟩:=f4 h2;obtain ⟨hf,h2⟩:=f4 h2;rw [a4] at h2;(first | unfold g9 at h2 | unfold i0 at h2);simp only [a4,j2,j3] at h2
     simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_nil,j4,j5,Bool.or_eq_true,Bool.or_false]
     first
     | (have hc:=(w5 (f1 f false a b) a j k i).symm;simp only [f1,Bool.false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     | (have hc:=(w5 (f1 f true a b) a j k i).symm;simp only [f1,Bool.false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     left;right;exact Bool.and_eq_true_iff.mpr ⟨aa,Bool.and_eq_true_iff.mpr ⟨r,h2⟩⟩
   . obtain ⟨r,h3⟩:=f4 h3;rw [a4] at h3
     obtain ⟨a2,h3⟩:=f4 h3;obtain ⟨hf,h3⟩:=f4 h3;rw [a4] at h3;(first | unfold g9 at h3 | unfold i0 at h3);simp only [a4,j2,j3] at h3
     simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_nil,j4,j5,Bool.or_eq_true,Bool.or_false]
     first
     | (have hc:=(w5 (f1 f false a b) b j k i).symm;simp only [f1,Bool.false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     | (have hc:=(w5 (f1 f true a b) b j k i).symm;simp only [f1,Bool.false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     right;exact Bool.and_eq_true_iff.mpr ⟨a2,Bool.and_eq_true_iff.mpr ⟨r,h3⟩⟩)
 unfold G0;exact P4 o q f e e ls pz m ws _ _
  (fun a b j k i hws l h=>p false a b j k i hws l (by simpa only [w9,a4,Bool.false_eq_true,↓reduceIte] using h))
  (fun a b j k i hws l h=>p true a b j k i hws l (by simpa only [w9,a4,↓reduceIte] using h))
theorem Mv (m q f e sz ls pz:ℕ) (k:ℕ->ℕ->List B->Bool) (ws:List B)
  (hsz:Nat.succ sz < e) :
  G1 m q f (Nat.shiftRight f 5) ls pz (Nat.beq (Nat.succ (Nat.succ sz)) e) k ws (d6 ws)=true ->
   (g7 m q f true e sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have v:Nat.ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 ≤ e;omega)
 have u:Nat.ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have t:Nat.ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have y:Nat.beq sz e=false:=by cases h:Nat.beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:Nat.beq (Nat.succ sz) e=false:=by cases h:Nat.beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (l:Bool) a b n o i,
   ws=n.reverse++a::(o.reverse++b::i) ->
   g4 ls a.tt b.tt (if l then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true ->
   x0 m q f e sz pz k ws l a b n o i=true ->
   (i7 m q f true e sz ls pz ws a b a.s1 b.s1 (Nat.lor (U n) (U o)) (g2 n o i) i l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b n o i _ j h
  cases l <;> (
   simp only [x0,Bool.false_eq_true,↓reduceIte] at j h;rw [a4] at h;obtain ⟨a2,h⟩:=f4 h;rw [a4,a4,a4,a4,c5,c5,c5,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true] at h;unfold i7
   simp only [Bool.false_eq_true,↓reduceIte,j,a2,Bool.not_true,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    j7,List.any_append,j4,j5,Bool.or_eq_true]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f4 h1;obtain ⟨hf,h1⟩:=f4 h1
     simp only [j7] at hb;rw [a4,a4] at h1;(first | unfold g9 at h1 | unfold i0 at h1);simp only [a4,j2,j3] at h1;simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j4,j5,Bool.or_eq_true]
     left;left;left;exact Bool.and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f4 h2;simp only [j7] at hb;rw [a4] at h2;obtain ⟨a1,h2⟩:=f4 h2;obtain ⟨hf,h2⟩:=f4 h2
     rw [a4,a4] at h2;(first | unfold g9 at h2 | unfold i0 at h2);simp only [a4,j2,j3] at h2;simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j4,j5,Bool.or_eq_true]
     left;left;right;exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a1,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f4 h3;simp only [j7] at hb;rw [a4] at h3;obtain ⟨z,h3⟩:=f4 h3;obtain ⟨hf,h3⟩:=f4 h3
     rw [a4,a4] at h3;(first | unfold g9 at h3 | unfold i0 at h3);simp only [a4,j2,j3] at h3;simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j4,j5,Bool.or_eq_true]
     left;right;exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨z,hb⟩,h3⟩
   . rw [a4] at h4;obtain ⟨r,h4⟩:=f4 h4;obtain ⟨hf,h4⟩:=f4 h4
     rw [a4,a4] at h4;(first | unfold g9 at h4 | unfold i0 at h4);simp only [a4,j2,j3] at h4;simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j4,j5,Bool.or_eq_true];right;rw [Bool.and_eq_true];refine ⟨r,?_⟩
     cases hc:Nat.beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,Bool.false_eq_true,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨aa,h4⟩:=f4 h4;exact Bool.and_eq_true_iff.mpr ⟨aa,h4⟩)
 unfold G1;exact P4 m q f e sz ls pz k ws _ _
  (fun a b n o i hws j h=>p false a b n o i hws j (by simpa only [x0,a4,Bool.false_eq_true,↓reduceIte] using h))
  (fun a b n o i hws j h=>p true a b n o i hws j (by simpa only [x0,a4,↓reduceIte] using h))
theorem Me (i target k j f k2:ℕ) (p:Bool×g6) :
  i4 i target k j f (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (r4 target p.2.ws||(i8 i j f (Nat.succ (Nat.succ k2)) p).any
    (fun q=>i4 i target k j f (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases hnb:p.1
 . unfold i4 i8
   simp only [hnb,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,I6];unfold J5;simp only [a4,c5,J8,k8,Bool.or_eq_true];intro h
   rcases h with hg | e
   . exact Or.inl hg
   . right
     obtain ⟨m,e⟩:=f4 e;obtain ⟨l,e⟩:=f4 e;simp only [l,↓reduceIte,List.any_map,Function.comp_def]
     cases hsz:Nat.beq (g0 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . rw [hsz] at e
       have s:g0 p.2.ws ≤ Nat.succ (Nat.succ (Nat.succ k2)):=by
        have h1:=Nat.ble_eq.mp m;have hne:g0 p.2.ws≠Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=fun he=>by
         rw [Nat.beq_eq.mpr he] at hsz;cases hsz
        omega
       rw [X8 i j f (Nat.succ (Nat.succ (Nat.succ k2))) (g0 p.2.ws) p.2.ls p.2.pz _ p.2.ws s] at e;exact e
     . rw [hsz] at e
       rw [Nat.beq_eq.mp hsz];rw [I7 i j f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold i4 i8
   simp only [hnb,↓reduceIte,Bool.not_true,Bool.false_or,I6];unfold J9;simp only [a4,c5,J8,Z6,Z2,k8,Bool.or_eq_true];intro h
   rcases h with hg | e
   . exact Or.inl hg
   . right
     obtain ⟨m,e⟩:=f4 e;have hle_all:g0 p.2.ws ≤ Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=Nat.ble_eq.mp m
     cases hszT:Nat.beq (g0 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . rw [hszT] at e
       simp only [hszT,↓reduceIte,Bool.false_eq_true,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true];have hneT:g0 p.2.ws≠Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=fun he=>by
        rw [Nat.beq_eq.mpr he] at hszT;cases hszT
       cases hsz0:Nat.beq (g0 p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2)))
       . rw [hsz0] at e
         have hne0:g0 p.2.ws≠Nat.succ (Nat.succ (Nat.succ k2)):=fun he=>by
          rw [Nat.beq_eq.mpr he] at hsz0;cases hsz0
         cases hsz1:Nat.beq (Nat.succ (g0 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2)))
         . rw [hsz1] at e
           rw [Bool.or_eq_true] at e;have hne1:Nat.succ (g0 p.2.ws)≠Nat.succ (Nat.succ (Nat.succ k2)):=fun he=>by
            rw [Nat.beq_eq.mpr he] at hsz1;cases hsz1
           have r:Nat.succ (g0 p.2.ws) < Nat.succ (Nat.succ (Nat.succ k2)):=by omega
           rcases e with hb | hu
           . left;exact Mv i j f (Nat.succ (Nat.succ (Nat.succ k2))) (g0 p.2.ws) p.2.ls p.2.pz _ p.2.ws r hb
           . right;exact P5 i j f (a6 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (g0 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw [hsz1] at e
           rw [Bool.or_eq_true] at e;have n:Nat.succ (g0 p.2.ws)=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp hsz1
           rcases e with hb | hu
           . left;exact Mu i j f (Nat.succ (Nat.succ (Nat.succ k2))) (g0 p.2.ws) p.2.ls p.2.pz _ p.2.ws n (by simpa [k8] using hb)
           . right;exact P5 i j f (a6 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (g0 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw [hsz0] at e
         rw [Bool.or_eq_true] at e;have o:g0 p.2.ws=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp hsz0
         rcases e with hb | hu
         . left;rw [o];exact Mt i j f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have t:false=Nat.ble (Nat.succ (g0 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))):=by
            cases hb2:Nat.ble (Nat.succ (g0 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))) with
            | false=>rfl
            | true=>have:=Nat.ble_eq.mp hb2;omega
           exact P5 i j f (a6 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (g0 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) t p.2.ws [] hu
     . rw [hszT] at e
       obtain ⟨l,e⟩:=f4 e;simp only [hszT,l,↓reduceIte,List.any_map,Function.comp_def];rw [Nat.beq_eq.mp hszT];rw [I7 i j f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
theorem m4 (i target f l e k2:ℕ) (ps:List (Bool×g6))
  (k:ps.all (fun p=>!r4 target p.2.ws)=true)
  (j:(ps.flatMap (i8 i l e (Nat.succ (Nat.succ k2)))).all
   (fun q=>!i4 i target f l e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!i4 i target f l e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at k j ⊢;intro p hp;have hg:r4 target p.2.ws=false:=by simpa using k p hp
 rw [Bool.not_eq_true']
 cases h:i4 i target f l e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso
   have m:=Me i target f l e k2 p h;rw [hg,Bool.false_or,List.any_eq_true] at m;obtain ⟨q,hq,n⟩:=m;have hm:q ∈ ps.flatMap (i8 i l e (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩
   have:=j q hm
   simp [n] at this
theorem I1 (h target f k e k2:ℕ) (rs:List g6)
  (j:rs.all (fun s=>!r4 target s.ws)=true)
  (i:(rs.flatMap (fun s=>i8 h k e (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!i4 h target f k e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!i4 h target f k e (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=m4 h target f k e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using j)
  (by simpa [List.flatMap_map,Function.comp] using i)
 simpa [List.all_map,Function.comp] using h1
def e6 (ws:List B):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def t9 (h e f k:ℕ) (l:List B):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub f (e6 l)) e) e &&
 Nat.beq (a6 (!Nat.beq l.length (k+1)) l) h &&
 (if Nat.beq l.length k then p0 h l else true)
end FastEval
section Soundness
def F6 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,X x l ≤ 1/\(X x l=1->P l)
structure c6 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:B):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=p6 pairs w.tt
 hhi:w.hi=p5 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:F6 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:F6 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=l8 lanes.length^^^w.c
lemma l5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:B}
  (hw:c6 M pairs lanes w) :
  F6 w.c lanes.length (fun l=>e8 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q1 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,n1];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Q9 i f;refine ⟨h1,fun he=>(q9 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (h ha)
 . exact Or.inr (e hb)
lemma l7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:B}
  (hw:c6 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,q3,q2];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma l4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:B}
  (hw:c6 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,q3,q2];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma r9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:B}
  (hw:c6 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_xor,q3,q2];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Hu {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:B}
  (hw:c6 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_xor,Nat.testBit_land]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Nl {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:B}
  (ha:c6 M pairs lanes a) (hb:c6 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  c6 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,l8 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [p7,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Ng]
 . rw [ha.hhi,hb.hhi,Nd]
 . refine ⟨q1 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [n1];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Q9 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [p7]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨q7 ha.hb.1,fun l hl=>?_⟩
   rw [r0];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=J7 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [p7,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Pa {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:B}
  (ha:c6 M pairs lanes a) (hb:c6 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  c6 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,l8 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q4,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Oy]
 . rw [ha.hhi,hb.hhi,Nn]
 . refine ⟨q7 ha.ha.1,fun l hl=>?_⟩
   rw [r0];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=J7 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q4,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q1 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [n1];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Q9 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q4]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,w6 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,w6 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Nm {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:B}
  (i:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (e:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:c6 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  c6 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub;simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢;revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Nh (fun pq h=>(i pq h).1)]
 . rw [ha.hhi,Nf (fun pq h=>(i pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,q3,q2]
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
   dsimp only;rw [E2 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩;have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [E2 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
 . exact ha.hnc
lemma Km {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:B} {pz:ℕ}
  (s:∀ p ∈ lanes,p.1≠0)
  (ha:c6 M pairs lanes a) (hb:c6 M pairs lanes b)
  (i:pz < 64^lanes.length)
  (f:∀ l < lanes.length,32 ≤ X pz l)
  (q:∀ l < lanes.length,X pz l ≤ 62)
  (m:Bool) :
  (if m then Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))
   else Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have j:∀ (w:B),c6 M pairs lanes w->∀ l < lanes.length,¬(X w.a l=1/\X w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩;have v:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact s _ v (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ Y1 (O7 _) (l5 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ Y1 (O7 _) (l5 hb).1;have r:a.c < 64^lanes.length:=(l5 ha).1;have hbc_lt:b.c < 64^lanes.length:=(l5 hb).1
 have hadd:=N6 lanes.length pz (a.c&&&b.c) i (q7 r) (fun l hl=>by
  rw [r0];have:=q l hl;have:=((l5 ha).2 l hl).1;have:=((l5 hb).2 l hl).1
  have:=(J7 (by omega:X a.c l ≤ 1) (by omega:X b.c l ≤ 1)).1;omega)
 cases m <;> simp only [↓reduceIte,Bool.false_eq_true,g3,g5]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have k:d < 64^lanes.length:=q1 (q7 ha.ha.1) (q7 hb.ha.1);have h:zc < 64^lanes.length:=q1 (q1 ha.ha.1 hb.ha.1) (q7 ha.hb.1);have e:∀ l < lanes.length,X d l ≤ 1/\X d l+X (a.c&&&b.c) l=X zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=j a ha l hl;have h6:=j b hb l hl;have hbit:=Hw h1 h2 h3 h4 h5 h6;have o:X a.nc l=1^^^(X a.a l|||X a.b l):=by
     rw [ha.hnc,ha.hc,E5,D5 _ _ hl,n1]
    have n:X b.nc l=1^^^(X b.a l|||X b.b l):=by
     rw [hb.hnc,hb.hc,E5,D5 _ _ hl,n1]
    have u:X a.c l=X a.a l|||X a.b l:=by rw [ha.hc,n1]
    have t:X b.c l=X b.a l|||X b.b l:=by rw [hb.hc,n1]
    simpa [d,zc,n1,r0,o,n,u,t] using hbit
   have hsub1:=j8 lanes.length pz d i k (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have hsub2:=j8 lanes.length (pz+(a.c&&&b.c)) zc hadd.1 h (fun l hl=>by
    rw [hadd.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact W7 lanes.length _ _ hsub1.1 hsub2.1 (fun l hl=>by
    change X (pz - d) l=X (pz+(a.c&&&b.c) - zc) l;rw [hsub1.2 l hl,hsub2.2 l hl,hadd.2 l hl]
    have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have k:d < 64^lanes.length:=q1 (q7 ha.hb.1) (q7 hb.hb.1);have h:zc < 64^lanes.length:=q1 (q7 ha.ha.1) (q1 ha.hb.1 hb.hb.1);have e:∀ l < lanes.length,X d l ≤ 1/\X d l+X (a.c&&&b.c) l=X zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=j a ha l hl;have h6:=j b hb l hl;have hbit:=Ie h1 h2 h3 h4 h5 h6;have o:X a.nc l=1^^^(X a.a l|||X a.b l):=by
     rw [ha.hnc,ha.hc,E5,D5 _ _ hl,n1]
    have n:X b.nc l=1^^^(X b.a l|||X b.b l):=by
     rw [hb.hnc,hb.hc,E5,D5 _ _ hl,n1]
    have u:X a.c l=X a.a l|||X a.b l:=by rw [ha.hc,n1]
    have t:X b.c l=X b.a l|||X b.b l:=by rw [hb.hc,n1]
    simpa [d,zc,n1,r0,o,n,u,t] using hbit
   have hsub1:=j8 lanes.length pz d i k (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have hsub2:=j8 lanes.length (pz+(a.c&&&b.c)) zc hadd.1 h (fun l hl=>by
    rw [hadd.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact W7 lanes.length _ _ hsub1.1 hsub2.1 (fun l hl=>by
    change X (pz - d) l=X (pz+(a.c&&&b.c) - zc) l;rw [hsub1.2 l hl,hsub2.2 l hl,hadd.2 l hl]
    have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Gb {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:B}
  (ha:c6 M pairs lanes a) (hb:c6 M pairs lanes b) (e:Bool) :
  ∀ l < lanes.length,
   let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   X (a.c&&&b.c) l ≤ X zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,Bool.false_eq_true,r0,n1]
 . exact Gr h1 h2 h3 h4
 . exact Hb h1 h2 h3 h4
lemma Mz (M p q a b z:ℕ) (hz:z ∈ d7 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Nk (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ f0 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [f0,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma B5 (M p q a b z:ℕ) (hz:z ∈ d7 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Ml (M p q a b z:ℕ) (hz:z ∈ d7 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma A4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List B} (f:∀ w ∈ ws,c6 M pairs lanes w)
  (h:g8 (d7 M) (f0 M) target nu zs (ws.map B.tt).toFinset) :
  a6 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [k0,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have i:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Fp (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    i (Mz M pairs[r].1 pairs[r].2) (Nk M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [l4 (f w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d5 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at e;rw [l4 (f w hw)] at e;simp [hr] at e
lemma O1 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List B} (f:∀ w ∈ ws,c6 M pairs lanes w)
  (h:g8 (d7 M) (f0 M) target 0 zs (ws.map B.tt).toFinset) :
  a6 false ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [k0,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have i:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩;obtain ⟨t,ht,hd⟩:=Fq (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    i (B5 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l7 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d5 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at e;rw [l7 (f w hw)] at e;simp [hr] at e
lemma y8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List B} (j:(ws.map B.tt).Nodup)
  (i:∀ w ∈ ws,c6 M pairs lanes w)
  (h:g8 (d7 M) (f0 M) target nu zs (ws.map B.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k+1) :
  a6 false ws=2^pairs.length - 1:=by
 have hcard_le:=m5 h;rw [List.toFinset_card_of_nodup j,List.length_map,hc] at hcard_le;have f:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r;rw [k0,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have l:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩;obtain ⟨t,ht,hd⟩:=O0 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    l (B5 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup j,List.length_map,hc,f])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l7 (i w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d5 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at e;rw [l7 (i w hw)] at e;simp [hr] at e
theorem N2 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),g8 (d7 M) (f0 M) target nu zs s->s.card=zs.length ->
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
    have htcard:=m5 q;rw [Finset.card_insert_of_notMem p] at htcard;have hs':s=insert a (insert b rest):=by rw [hs];ext x;simp
    by_cases k:a ∈ rest\/b ∈ rest
    . have hrc:rest.card ≥ zs.length:=by
       rw [hs'] at hc;simp only [List.length_cons] at hc
       rcases k with ha' | hb'
       . rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc
         have:=Finset.card_insert_le b rest;omega
       . rw [Finset.insert_eq_of_mem hb'] at hc
         have:=Finset.card_insert_le a rest;omega
      have j:(insert z rest).card=zs.length+1:=by
       rw [Finset.card_insert_of_notMem p];omega
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have hpr:=hp _ (List.getElem_mem hr);obtain ⟨w,hw,hd⟩:=O0 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (B5 M pairs[r].1 pairs[r].2) q j
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases B5 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
        . exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
      . exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at k;obtain ⟨i,m⟩:=k
      have ai:s.card=rest.card+2:=by
       rw [hs',Finset.card_insert_of_notMem (by simp [aj,i]),Finset.card_insert_of_notMem m]
      have j:(insert z rest).card=zs.length:=by
       rw [Finset.card_insert_of_notMem p];simp only [List.length_cons] at hc;omega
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
              rcases B5 M pairs[r].1 pairs[r].2 a b w hz a2 with h1 | h2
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
                rcases Ml M pairs[r].1 pairs[r].2 a b w hz a1 with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [t,hw],a1⟩
        . have f:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>ab (he ▸ hu))
          have e:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>aa (he ▸ hu));exact ⟨R',S',f.trans (fun u hu=>hs' ▸ by simp [hu]),e.trans (fun u hu=>hs' ▸ by simp [hu]),l,o⟩
  . have p:z ∉ rest:=fun hm=>n (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=m5 q;rw [Finset.card_insert_of_notMem p] at htcard;have hs':s=insert a rest:=by rw [hs];ext x;simp
    have i:a ∉ rest:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [List.length_cons] at hc;omega
    have ai:s.card=rest.card+1:=by rw [hs',Finset.card_insert_of_notMem i]
    have j:(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem p];simp only [List.length_cons] at hc;omega
    have ag:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1;refine ⟨rest,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have hpr:=hp _ (List.getElem_mem hr);obtain ⟨w,hw,hd⟩:=O0 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (B5 M pairs[r].1 pairs[r].2) q j
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [ag,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma W1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List B) (j:∀ w ∈ ws,c6 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map B.tt).toFinset) (hS:S ⊆ (ws.map B.tt).toFinset) (l:Disjoint R S)
  (t:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  p0 (2^pairs.length - 1) ws=true:=by
 rw [Q1,Bool.and_eq_true]
 set m60:=2^pairs.length - 1
 set once:=m60^^^f9 ws
 have q:∀ w ∈ ws,Nat.land once w.s0≠0->w.tt ∈ R:=by
  intro w hw s;have v:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra hno;push Not at hno
   apply s;apply Nat.eq_of_testBit_eq;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (hno r)
   rw [g3,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=v;rw [Nat.testBit_land,Bool.and_eq_true] at e;have hws0:=e.2;rw [l7 (j w hw)] at hws0;split_ifs at hws0 with hr;rw [Bool.and_eq_true,Bool.not_eq_true'] at hws0
  have h:w.s1.testBit r=true:=by rw [l4 (j w hw)];simp [hr,hws0.1,hws0.2]
  have i:(f9 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hr,decide_true] at ho
   cases hd:(f9 ws).testBit r <;> simp [hd] at ho ⊢
  rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
    have hw'_s1:w'.s1.testBit r=true:=by rw [l4 (j w' hw')];simp [hr,f,k]
    have heq:=I3 ws r i w hw w' hw' h hw'_s1;exact heq ▸ hu
  . exfalso
    obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l4 (j w' hw')];simp [hr,f,k]
    have heq:=I3 ws r i w hw w' hw' h hw'_s1;rw [← heq,hws0.1] at f;cases f
 have p:∀ w ∈ ws,Nat.land once w.a0≠0->w.tt ∈ S:=by
  intro w hw s;have v:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra hno;push Not at hno
   apply s;apply Nat.eq_of_testBit_eq;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (hno r)
   rw [g3,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=v;rw [Nat.testBit_land,Bool.and_eq_true] at e;have hwa0:=e.2;rw [r9 (j w hw)] at hwa0;split_ifs at hwa0 with hr;rw [Bool.and_eq_true,Bool.not_eq_true'] at hwa0
  have h:w.s1.testBit r=true:=by rw [l4 (j w hw)];simp [hr,hwa0.1,hwa0.2]
  have i:(f9 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hr,decide_true] at ho
   cases hd:(f9 ws).testBit r <;> simp [hd] at ho ⊢
  rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
  . exfalso
    obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l4 (j w' hw')];simp [hr,f,k]
    have heq:=I3 ws r i w hw w' hw' h hw'_s1;rw [← heq,hwa0.1] at f;cases f
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
    have hw'_s1:w'.s1.testBit r=true:=by rw [l4 (j w' hw')];simp [hr,f,k]
    have heq:=I3 ws r i w hw w' hw' h hw'_s1;exact heq ▸ hu
 constructor
 . rw [List.all_eq_true];intro w hw
   unfold C1;rw [Bool.or_eq_true]
   by_cases h1:Nat.land once w.s0=0
   . exact Or.inl (Nat.beq_eq.mpr h1)
   . right;apply Nat.beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp l (q w hw h1) (p w hw h2)
 . rw [Nat.beq_eq];apply Nat.eq_of_testBit_eq;intro r
   rw [Hf,Nat.testBit_two_pow_sub_one]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,List.any_eq_true]
     rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
       refine ⟨w,hw,?_⟩;have m:Nat.beq (Nat.land once w.a0) 0=true:=Nat.beq_eq.mpr (by
        by_contra s;exact Finset.disjoint_left.mp l hu (p w hw s))
       unfold v3;simp only [m,↓reduceIte]
       by_cases n:Nat.beq (Nat.land once w.s0) 0=true
       . simp only [n,↓reduceIte];rw [l4 (j w hw)];simp [hr,f,k]
       . simp only [n,Bool.false_eq_true,↓reduceIte];rw [l7 (j w hw)];simp [hr,f,k]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
       refine ⟨w,hw,?_⟩;have n:Nat.beq (Nat.land once w.s0) 0=true:=Nat.beq_eq.mpr (by
        by_contra s;exact Finset.disjoint_right.mp l hu (q w hw s))
       unfold v3;simp only [n,↓reduceIte]
       by_cases m:Nat.beq (Nat.land once w.a0) 0=true
       . simp only [m,↓reduceIte];rw [l4 (j w hw)];simp [hr,f,k]
       . simp only [m,Bool.false_eq_true,↓reduceIte];rw [r9 (j w hw)];simp [hr,f,k]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(v3 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,o⟩:=List.any_eq_true.mp ha
       unfold v3 at o;split_ifs at o
       . rw [l4 (j w hw)] at o;simp [hr] at o
       . rw [r9 (j w hw)] at o;simp [hr] at o
       . rw [l7 (j w hw)] at o;simp [hr] at o
lemma N7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List B} (j:(ws.map B.tt).Nodup)
  (i:∀ w ∈ ws,c6 M pairs lanes w)
  (h:g8 (d7 M) (f0 M) target nu zs (ws.map B.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k) :
  p0 (2^pairs.length - 1) ws=true:=by
 have hcard_le:=m5 h;rw [List.toFinset_card_of_nodup j,List.length_map,hc] at hcard_le
 by_cases htight:zs.length+1=k
 . have hcut0:=y8 hp j i h (Nat.le_refl _) (by omega)
   refine W1 ws i (ws.map B.tt).toFinset ∅ (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have hbit:=congrArg (fun x=>x.testBit r) hcut0;rw [k0,Nat.testBit_two_pow_sub_one] at hbit
   simp only [hr,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,e⟩:=hbit;change w.s0.testBit r=true at e;rw [l7 (i w hw)] at e;simp only [hr,↓reduceDIte,Bool.and_eq_true,Bool.not_eq_true'] at e
   exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have l:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,f,m⟩ :=
    N2 hp zs nu (ws.map B.tt).toFinset h (by rw [List.toFinset_card_of_nodup j,List.length_map,hc,l])
   exact W1 ws i R S hR hS f m
lemma Hg {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw:B} {r:List B} (v:((nw::r).map B.tt).Nodup)
  (t:∀ w ∈ nw::r,c6 M pairs lanes w)
  (h:g8 (d7 M) (f0 M) target nu zs ((nw::r).map B.tt).toFinset)
  (hle:zs.length ≤ k) (hc:(nw::r).length=k) :
  (Nat.beq (Nat.lor (a6 true r) nw.s0) (2^pairs.length - 1) ||
   Nat.beq (Nat.lor (a6 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have hcard_le:=m5 h;rw [List.toFinset_card_of_nodup v,List.length_map,hc] at hcard_le;have n:∃ R S:Finset ℕ,R ⊆ ((nw::r).map B.tt).toFinset/\S ⊆ ((nw::r).map B.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have hcut0:=y8 hp v t h (Nat.le_refl _) (by omega)
    refine ⟨((nw::r).map B.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have hbit:=congrArg (fun x=>x.testBit i) hcut0;rw [k0,Nat.testBit_two_pow_sub_one] at hbit
    simp only [hi,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,j⟩:=hbit;change w.s0.testBit i=true at j;rw [l7 (t w hw)] at j;simp only [hi,↓reduceDIte,Bool.and_eq_true,Bool.not_eq_true'] at j
    exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),j.1,j.2⟩
  . exact N2 hp zs nu _ h (by rw [List.toFinset_card_of_nodup v,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,s,q⟩:=n;have hwf_nw:=t nw (by simp)
 have e:∀ w ∈ r,c6 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have p:∀ i,pairs.length ≤ i->(a6 true r).testBit i=false:=fun i hi=>by
  rw [k0];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l4 (e w hw)];simp [show ¬ i < pairs.length by omega]
 rw [Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq]
 by_cases o:nw.tt ∈ R
 . left;apply Nat.eq_of_testBit_eq;intro i
   rw [g5,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,Bool.or_eq_true]
     rcases q i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
       rcases List.mem_cons.mp hw with rfl | f
       . right;rw [l7 hwf_nw];simp [hi,m,l]
       . left;rw [k0,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l4 (e w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
       rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu (Finset.disjoint_left.mp s o)
       . left;rw [k0,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l4 (e w f)];simp [hi,m,l]
   . simp only [hi,decide_false,p i (Nat.le_of_not_lt hi),Bool.false_or]
     rw [l7 hwf_nw];simp [hi]
 . right;apply Nat.eq_of_testBit_eq;intro i
   rw [g5,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,Bool.or_eq_true]
     rcases q i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
       rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu o
       . left;rw [k0,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l4 (e w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
       rcases List.mem_cons.mp hw with rfl | f
       . right;rw [r9 hwf_nw];simp [hi,m,l]
       . left;rw [k0,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l4 (e w f)];simp [hi,m,l]
   . simp only [hi,decide_false,p i (Nat.le_of_not_lt hi),Bool.false_or]
     rw [r9 hwf_nw];simp [hi]
lemma X7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw kw:B} {r:List B} (v:((nw::kw::r).map B.tt).Nodup)
  (q:∀ w ∈ nw::kw::r,c6 M pairs lanes w)
  (h:g8 (d7 M) (f0 M) target nu zs ((nw::kw::r).map B.tt).toFinset)
  (hle:zs.length ≤ k) (hc:(nw::kw::r).length=k) :
  y0 (2^pairs.length - 1) (a6 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have hcard_le:=m5 h;rw [List.toFinset_card_of_nodup v,List.length_map,hc] at hcard_le;have o:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map B.tt).toFinset/\S ⊆ ((nw::kw::r).map B.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have hcut0:=y8 hp v q h (Nat.le_refl _) (by omega)
    refine ⟨((nw::kw::r).map B.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have hbit:=congrArg (fun x=>x.testBit i) hcut0;rw [k0,Nat.testBit_two_pow_sub_one] at hbit
    simp only [hi,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,j⟩:=hbit;change w.s0.testBit i=true at j;rw [l7 (q w hw)] at j;simp only [hi,↓reduceDIte,Bool.and_eq_true,Bool.not_eq_true'] at j
    exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),j.1,j.2⟩
  . exact N2 hp zs nu _ h (by rw [List.toFinset_card_of_nodup v,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,f,z⟩:=o;have hwf_nw:=q nw (by simp)
 have hwf_kw:=q kw (by simp)
 have l:∀ w ∈ r,c6 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have y:∀ i,pairs.length ≤ i->(a6 true r).testBit i=false:=fun i hi=>by
  rw [k0];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l4 (l w hw)];simp [show ¬ i < pairs.length by omega]
 have e:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   Nat.lor (Nat.lor (a6 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 a1 a2 aa ab;apply Nat.eq_of_testBit_eq;intro i;rw [g5,g5,Nat.testBit_lor,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,Bool.or_eq_true]
    rcases z i hi with ⟨u,hu,n,m⟩ | ⟨u,hu,n,m⟩
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (a2 rfl)
        . left;right;simp only [↓reduceIte,Bool.false_eq_true];rw [l7 hwf_nw];simp [hi,n,m]
      . rcases List.mem_cons.mp hw' with rfl | p
        . cases b2;· exact absurd hu (ab rfl)
          . right;simp only [↓reduceIte,Bool.false_eq_true];rw [l7 hwf_kw];simp [hi,n,m]
        . left;left;rw [k0,List.any_eq_true];refine ⟨w,p,?_⟩
          change w.s1.testBit i=true;rw [l4 (l w p)];simp [hi,n,m]
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,Bool.false_eq_true];rw [r9 hwf_nw];simp [hi,n,m]
        . exact absurd hu (a1 rfl)
      . rcases List.mem_cons.mp hw' with rfl | p
        . cases b2;· right;simp only [↓reduceIte,Bool.false_eq_true];rw [r9 hwf_kw];simp [hi,n,m]
          . exact absurd hu (aa rfl)
        . left;left;rw [k0,List.any_eq_true];refine ⟨w,p,?_⟩
          change w.s1.testBit i=true;rw [l4 (l w p)];simp [hi,n,m]
  . simp only [hi,decide_false,y i (Nat.le_of_not_lt hi),Bool.false_or]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,Bool.false_eq_true]
    . rw [r9 hwf_nw,r9 hwf_kw];simp [hi]
    . rw [r9 hwf_nw,l7 hwf_kw];simp [hi]
    . rw [l7 hwf_nw,r9 hwf_kw];simp [hi]
    . rw [l7 hwf_nw,l7 hwf_kw];simp [hi]
 unfold y0;simp only [a4,c5,Bool.or_eq_true,Nat.beq_eq]
 by_cases s:nw.tt ∈ R <;> by_cases t:kw.tt ∈ R
 . left;exact e true true (fun _=>Finset.disjoint_left.mp f s) (by simp) (fun _=>Finset.disjoint_left.mp f t) (by simp)
 . right;left;exact e true false (fun _=>Finset.disjoint_left.mp f s) (by simp) (by simp) (fun _=>t)
 . right;right;left;exact e false true (by simp) (fun _=>s) (fun _=>Finset.disjoint_left.mp f t) (by simp)
 . right;right;right;exact e false false (by simp) (fun _=>s) (by simp) (fun _=>t)
lemma O2 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List B}
  (j:(ws.map B.tt).Nodup)
  (h:g8 (d7 M) (f0 M) target nb.toNat zs (ws.map B.tt).toFinset) (t:zs.length ≤ 1) :
  r6 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=I2 j h;simp [r6,c5,ha]
 | cons z zs =>
  have p:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at t;omega)
  subst p
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,v,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,rest,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z rest={target} at f
    have k:z ∉ rest:=fun hm=>i (hs ▸ Finset.mem_union_right _ hm);have m:rest=∅:=by
     have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem k,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=target:=Finset.singleton_injective (by simpa using f)
    subst l;have hs':(ws.map B.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw [← List.length_map B.tt,← List.toFinset_card_of_nodup j,hs',Finset.card_pair v]
    match ws,o,hs' with
    | [x,y],_,hs' =>
     have e:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have q:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=e ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=e ▸ by simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy;have r:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp j).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [r6,c5,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [r6,c5,Bool.or_eq_true,Nat.beq_eq,g3];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [r6,c5,Bool.or_eq_true,Nat.beq_eq,g5];right;rw [h1,h2,Nat.or_comm,← he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z rest={target} at f;have k:z ∉ rest:=fun hm=>i (hs ▸ Finset.mem_union_right _ hm);have m:rest=∅:=by
      have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem k,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=target:=Finset.singleton_injective (by simpa using f)
     subst l;have hs':(ws.map B.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=I2 j hs';simp only [f0,Finset.mem_filter,Finset.mem_singleton] at hz;have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
     simp [r6,c5,hx,u]
lemma X1 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List B}
  (bg:(ws.map B.tt).Nodup) (ap:∀ w ∈ ws,w.tt&&&M=w.tt) (bf:target≠0) (be:target≠M)
  (h:g8 (d7 M) (f0 M) target nb.toNat zs (ws.map B.tt).toFinset) (hle:zs.length ≤ 2) :
  v4 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha;simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_xor] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length ≤ 1
 . have hr1:=O2 bg h h1
   cases ws with
   | nil=>simp [r6] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [v4,r6] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [r6,c5,Bool.or_eq_true,Nat.beq_eq] at hr1;simp only [v4,a4,c5,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [r6] at hr1
 . have an:zs.length=2:=by omega
   have hcard_ws:=m5 h;rw [List.toFinset_card_of_nodup bg,List.length_map,an] at hcard_ws
   match zs,an with
   | [z1,z2],_ =>
    have bm:∃ isU1 isU2 s1 i2,
      isU1.toNat+isU2.toNat ≤ nb.toNat /\
      o6 (d7 M) (f0 M) isU1 (ws.map B.tt).toFinset z1 s1 /\
      o6 (d7 M) (f0 M) isU2 s1 z2 i2/\i2={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨i2,⟨ao,ah⟩ | ⟨bo,ao,ah⟩⟩⟩ | ⟨bp,hs1,⟨i2,⟨ao,ah⟩ | ⟨bo,ao,ah⟩⟩⟩⟩
     . exact ⟨false,false,s1,i2,by simp,hs1,ao,ah⟩
     . exact ⟨false,true,s1,i2,by simp;omega,hs1,ao,ah⟩
     . exact ⟨true,false,s1,i2,by simp;omega,hs1,ao,ah⟩
     . exact ⟨true,true,s1,i2,by cases nb <;> simp at bp bo,hs1,ao,ah⟩
    obtain ⟨isU1,isU2,s1,i2,a2,⟨A1,rest1,s,b2,hs0,rfl⟩,⟨A2,rest2,o,b1,hs1,rfl⟩,ah⟩:=bm;have bk:z2 ∉ rest2:=fun hm=>b1 (hs1 ▸ Finset.mem_union_right _ hm);have bl:rest2=∅:=by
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
       simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m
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
      rw [← az] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     cases isU1 with
     | false =>
      rcases s with ⟨a,b,ax,rfl,ag⟩
      have aw:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (Finset.mem_union_left _ (by simp))
       have hb:=i b (Finset.mem_union_left _ (by simp))
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl ax | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
      have ad:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at ag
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
       obtain ⟨w,hw,ab⟩:=a1;simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m;have al:target=z1&&&w\/target=z1|||w:=by
        rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m.1
        . rcases m.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [v4,a4,c5,Bool.or_eq_true,Nat.beq_eq,g3,g5]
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
         have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp m).1;rw [← b0] at h1
         have:=congrArg (M^^^·) h1;simpa [← Nat.xor_assoc] using this.symm
        simp only [v4,a4,c5,Bool.or_eq_true,Nat.beq_eq,g3,g5,p9]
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
        obtain ⟨w,hw,ab⟩:=a1;simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m;have al:target=z1&&&w\/target=z1|||w:=by
         rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact m.1
         . rcases m.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [v4,a4,c5,Bool.or_eq_true,Nat.beq_eq,g3,g5,p9]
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
      rw [← ay,Finset.card_insert_of_notMem (by simp [aq.1,aq.2.1]),
        Finset.card_insert_of_notMem (by simp [aq.2.2]),Finset.card_singleton]
     cases isU1 with
     | true =>
      exfalso;rcases s with ⟨a,rfl,_⟩;have ae:rest1.card ≤ 1:=by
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
       simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at ag m;have al:target=z1&&&c\/target=z1|||c:=by
        rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m.1
        . rcases m.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [v4,a4,c5,Bool.or_eq_true,Nat.beq_eq,g3,g5];have bh:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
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
        simp [← h]
    | _::_::_::_::_,hc,_=>simp only [List.length_cons] at hc;omega
def g1 (ws:List B) (l:ℕ):ℕ:=(ws.map fun w=>X w.c l).sum
lemma Gi {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List B} (f:(ws.map B.tt).Nodup) (h:∀ w ∈ ws,c6 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  g1 ws l ≤ ((ws.map B.tt).toFinset.filter (fun t=>e8 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [g1]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp f;have hwf_w:=h w (by simp)
  have e:∀ x ∈ rest,c6 M pairs lanes x:=fun x hx=>h x (List.mem_cons_of_mem _ hx);have iht:=ih hnd'.2 e;have ⟨hc1,j⟩:=(l5 hwf_w).2 l hl;simp only [g1,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have i:w.tt ∉ (rest.map B.tt).toFinset.filter (fun t=>e8 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:e8 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem i];unfold g1 at iht;omega
  . have k:X w.c l=0:=by
     by_contra hne;exact hf (j (by omega))
    simp only [hf,k,Nat.zero_add];exact iht
def o9 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List B):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  X pz l ≤ 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu ≤ 1 /\
   k9 (d7 M_l) (f0 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,i6 M_l av (w.tt&&&M_l)) /\
   X pz l+lb_l+g1 ws l=32+u+k
lemma Gs {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k e nu2 pz:ℕ} {ws:List B}
  (h:o9 avM_fn lanes k nu2 pz ws) (hle:e ≤ nu2) :
  o9 avM_fn lanes k e pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,f⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,f⟩
lemma A5 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (q:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ j0 (d7 p.1) (f0 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List B}
  (a1:(ws.map B.tt).Nodup) (v:∀ w ∈ ws,c6 M pairs lanes w)
  (i:o9 avM_fn lanes k nu pz ws)
  (y:g8 (d7 M) (f0 M) target nu zs (ws.map B.tt).toFinset) (hle:zs.length ≤ k) :
  pz&&&e5 lanes.length=e5 lanes.length:=by
 rw [q8 lanes.length pz i.1];intro l hl;have r:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨e,n,j,hlb1,z⟩:=q _ r;obtain ⟨_,u,un,av,x,o,f,heq⟩:=i.2 l hl;have h:∀ t ∈ (ws.map B.tt).toFinset,i6 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact f w hw
 obtain ⟨m,hm_le,s⟩:=N3 e n j zs nu (ws.map B.tt).toFinset av y h;have hb_all:=X6 o s;have hge_lb:(lanes.getD l (0,0)).2 ≤ u+m:=by
  by_contra hlt
  exact z (A7 hb_all (by omega) x)
 have hfc:=Gi a1 v hl;omega
lemma Ge {j m i:ℕ} {d:Bool} {e sz ls pz:ℕ} {ws l:List B} {a b:B} :
  ∀ (l1 k:List B) (accCut:ℕ) (f:List B) (c:g6),
   (c ∈ i7 j m i d e sz ls pz ws a b (d5 d a) (d5 d b)
      (Nat.lor accCut (a6 d l1)) (g2 l (l1.reverse++k) f) f false \/
    c ∈ i7 j m i d e sz ls pz ws a b (d5 d a) (d5 d b)
      (Nat.lor accCut (a6 d l1)) (g2 l (l1.reverse++k) f) f true) ->
   c ∈ i9 j m i d e sz ls pz ws a (d5 d a) l (l1++(b::f)) k accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro k accCut f c hc;simp only [List.nil_append,i9,List.mem_append,List.reverse_nil,x4,g5,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro k accCut f c hc;simp only [List.cons_append,i9,List.mem_append];right;apply ih (y::k) (Nat.lor accCut (d5 d y)) f c;simpa [List.reverse_cons,List.append_assoc,m1,g5,Nat.or_assoc] using hc
lemma Gf {i k h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List B} {a b:B} :
  ∀ (l0 j:List B) (accCut:ℕ) (l1 e:List B) (c:g6),
   (c ∈ i7 i k h d f sz ls pz ws a b (d5 d a) (d5 d b)
      (Nat.lor (Nat.lor accCut (a6 d l0)) (a6 d l1)) (g2 (l0.reverse++j) l1.reverse e) e false \/
    c ∈ i7 i k h d f sz ls pz ws a b (d5 d a) (d5 d b)
      (Nat.lor (Nat.lor accCut (a6 d l0)) (a6 d l1)) (g2 (l0.reverse++j) l1.reverse e) e true) ->
   c ∈ g7 i k h d f sz ls pz ws (l0++(a::(l1++(b::e)))) j accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro j accCut l1 e c hc;simp only [List.nil_append,g7,List.mem_append,List.reverse_nil,x4,g5,Nat.or_zero] at hc ⊢;left;exact Ge l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro j accCut l1 e c hc;simp only [List.cons_append,g7,List.mem_append];right;apply ih (y::j) (Nat.lor accCut (d5 d y)) l1 e c;simpa [List.reverse_cons,List.append_assoc,m1,g5,Nat.or_assoc] using hc
lemma Hl {j k h:ℕ} {e sz ls pz:ℕ} {ws:List B} {a:B} :
  ∀ (l0 i:List B) (accCut:ℕ) (f:List B) (c:g6),
   c ∈ B3 j k h e sz ls pz ws a (Nat.lor accCut (a6 false l0)) ((l0.reverse++i).reverse++f) f ->
   c ∈ r7 j k h e sz ls pz ws (l0++(a::f)) i accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro i accCut f c hc;simp only [List.nil_append,r7,List.mem_append,List.reverse_nil,x4,g5,Nat.or_zero] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro i accCut f c hc;simp only [List.cons_append,r7,List.mem_append];right;apply ih (y::i) (Nat.lor accCut y.s0) f c;simpa [List.reverse_cons,List.append_assoc,m1,d5,g5,Nat.or_assoc] using hc
lemma Y2 {l1 l2:List B} (hp:l1.Perm l2) (l:ℕ):g1 l1 l=g1 l2 l :=
 (hp.map _).sum_eq
lemma Fo {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List B} {a b nw:B} (j:Bool)
  (i:c6 M pairs lanes a) (m:c6 M pairs lanes b)
  (p:nw.tt=if j then a.tt|||b.tt else a.tt&&&b.tt)
  (ab:nw.c=(if j then a.a&&&b.a else a.a|||b.a)|||(if j then a.b|||b.b else a.b&&&b.b))
  (ak:nw.tt ∈ d7 M a.tt b.tt)
  (s:ws.Perm (a::b::r))
  (ad:o9 avM_fn lanes (k+1) nu pz ws)
  (ah:∀ l < lanes.length,32 ≤ X pz l)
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
  (pz0 < 64^lanes.length/\∀ l < lanes.length,X pz0 l ≤ 62 /\
   X pz0 l+X nw.c l=X pz l+X (a.c&&&b.c) l):=by
 have hac_bl:=l5 i;have hbc_bl:=l5 m;have af:a.c&&&b.c < 64^lanes.length:=q7 hac_bl.1;have aj:nw.c < 64^lanes.length:=by
  rw [ab];cases j <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact q1 (q1 i.ha.1 m.ha.1) (q7 i.hb.1)
  . exact q1 (q7 i.ha.1) (q1 i.hb.1 m.hb.1)
 have t:∀ l < lanes.length,X nw.c l ≤ 1:=by
  intro l hl;rw [ab];have h1:=(i.ha.2 l hl).1;have h2:=(i.hb.2 l hl).1;have h3:=(m.ha.2 l hl).1;have h4:=(m.hb.2 l hl).1
  cases j <;> simp only [↓reduceIte,Bool.false_eq_true,r0,n1]
  . exact Ho h1 h2 h3 h4
  . exact Hv h1 h2 h3 h4
 have ac:∀ l < lanes.length,X (a.c&&&b.c) l ≤ 1:=by
  intro l hl;rw [r0];have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1;exact (J7 h1 h2).1
 have hadd:=N6 lanes.length pz (a.c&&&b.c) ad.1 af (fun l hl=>by
  have:=(ad.2 l hl).1;have:=ac l hl;omega)
 have hsub0:=j8 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 aj (fun l hl=>by
  rw [hadd.2 l hl];have:=ah l hl;have:=t l hl;omega)
 have hcl:=Gb i m j;have e:∀ l < lanes.length,X ((pz+(a.c&&&b.c)) - nw.c) l ≤ 62 /\
   31 ≤ X ((pz+(a.c&&&b.c)) - nw.c) l /\
   X ((pz+(a.c&&&b.c)) - nw.c) l+X nw.c l=X pz l+X (a.c&&&b.c) l:=by
  intro l hl;rw [hsub0.2 l hl,hadd.2 l hl];have h62:=(ad.2 l hl).1;have h32:=ah l hl;have hcz:=t l hl;have hle_cz:X (a.c&&&b.c) l ≤ X nw.c l:=by rw [ab];exact hcl l hl
  omega
 have h:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu ≤ 1 /\
    k9 (d7 M_l) (f0 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),i6 M_l av' (w.tt&&&M_l)) /\
    X ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g1 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,v,aa,f,ag⟩:=ad.2 l hl;have o:a ∈ ws:=s.mem_iff.mpr (by simp)
  have n:b ∈ ws:=s.mem_iff.mpr (by simp)
  have a2:∀ x ∈ r,x ∈ ws:=fun x hx=>s.mem_iff.mpr (by simp [hx])
  have hsum_ws:g1 ws l=X a.c l+X b.c l+g1 r l:=by
   rw [Y2 s l];simp only [g1,List.map_cons,List.sum_cons];omega
  have hsum_nwr:g1 (nw::r) l=X nw.c l+g1 r l:=by
   simp only [g1,List.map_cons,List.sum_cons]
  have ⟨_,_,ae⟩:=e l hl;have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases q:X a.c l=0/\X b.c l=0
  . rcases W4 av (f a o) (f b n) ak with a1 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,v,W0 aa,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | am | al | ao
        . exact a1
        . rw [am];exact f a o
        . rw [al];exact f b n
        . exact f w (a2 w ao)
      . have aq:X (a.c&&&b.c) l=0:=by rw [r0,q.1,q.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,v,W2 aa ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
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
      . have aq:X (a.c&&&b.c) l=0:=by rw [r0,q.1,q.2];rfl
        omega
  . have ap:X a.c l=1\/X b.c l=1:=by omega
    have a1:i6 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases ap with hca | hcb
     . rcases (q9 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [p];cases j <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [p7,h0];left;simp
         . rw [q4,h0,Nat.zero_or];exact f b n
       . rw [p];cases j <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [p7,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact f b n
         . rw [q4,h1,Nat.or_comm,w6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (q9 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [p];cases j <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [p7,h0];left;simp
         . rw [q4,h0,Nat.or_zero];exact f a o
       . rw [p];cases j <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [p7,h1,Nat.and_assoc,Nat.and_self];exact f a o
         . rw [q4,h1,w6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,v,aa,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | am | al | ao
      . exact a1
      . rw [am];exact f a o
      . rw [al];exact f b n
      . exact f w (a2 w ao)
    . have hrel:=(Hn hca1 hcb1).2 ap
      rw [r0] at ae;omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases z <;> cases y
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=j8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hcb:=(hbc_bl.2 l hl).1;rw [hsb.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have an:g1 (nw::b::r) l=X b.c l+g1 (nw::r) l:=by
    simp only [g1,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [an];omega
 . have hsa:=j8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hca:=(hac_bl.2 l hl).1;rw [hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have an:g1 (nw::a::r) l=X a.c l+g1 (nw::r) l:=by
    simp only [g1,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [an];omega
 . have hsa:=j8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=j8 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1;rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have an:g1 (nw::a::b::r) l=X a.c l+X b.c l+g1 (nw::r) l:=by
    simp only [g1,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [an];omega
lemma Fv {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (t:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List B} {a nw:B}
  (aa:c6 M pairs lanes a)
  (y:nw.tt=M^^^a.tt) (ab:nw.c=a.c)
  (v:nw.tt ∈ f0 M a.tt)
  (s:ws.Perm (a::r))
  (j:o9 avM_fn lanes (k+1) 1 pz ws)
  (h:∀ l < lanes.length,32 ≤ X pz l)
  (m:Bool) :
  let pz0:=pz - a.c
  let pz':=if m then pz0 - a.c else pz0
  let cws:=if m then nw::a::r else nw::r
  o9 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,X pz0 l ≤ 62/\X pz0 l=X pz l - X a.c l):=by
 have hac_bl:=l5 aa;have hsub0:=j8 lanes.length pz a.c j.1 hac_bl.1 (fun l hl=>by
  have:=h l hl;have:=(hac_bl.2 l hl).1;omega)
 have f:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 ≤ 1 /\
    k9 (d7 M_l) (f0 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),i6 M_l av' (w.tt&&&M_l)) /\
    X (pz - a.c) l+lb_l+g1 (nw::r) l=32+u'+k:=by
  intro l hl;have a2:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,ac,q,e,ad⟩:=j.2 l hl;have i:a ∈ ws:=s.mem_iff.mpr (by simp)
  have o:∀ x ∈ r,x ∈ ws:=fun x hx=>s.mem_iff.mpr (by simp [hx])
  have hsum_ws:g1 ws l=X a.c l+g1 r l:=by
   rw [Y2 s l];simp only [g1,List.map_cons,List.sum_cons]
  have hsum_nwr:g1 (nw::r) l=X a.c l+g1 r l:=by
   simp only [g1,List.map_cons,List.sum_cons,ab]
  have hca1:=(hac_bl.2 l hl).1;have h32:=h l hl;rw [hsub0.2 l hl]
  by_cases hca0:X a.c l=0
  . rcases W5 (t _ a2) av (e a i) v with n | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,W0 q,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | z | a1
      . exact n
      . rw [z];exact e a i
      . exact e w (o w a1)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,W3 q ha' hz',?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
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
  . have hca1':X a.c l=1:=by omega
    have n:i6 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [y,E2 (t _ a2)]
     rcases (q9 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,q,?_,by omega⟩
    intro w hw;simp only [List.mem_cons] at hw
    rcases hw with rfl | z | a1
    . exact n
    . rw [z];exact e a i
    . exact e w (o w a1)
 refine ⟨?_,hsub0.1,fun l hl=>⟨by rw [hsub0.2 l hl];have:=(j.2 l hl).1;omega,hsub0.2 l hl⟩⟩
 cases m <;> simp only [↓reduceIte,Bool.false_eq_true]
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=f l hl;exact ⟨by rw [hsub0.2 l hl];have:=(j.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsa:=j8 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=h l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=f l hl;have h62:=(j.2 l hl).1;have h32:=h l hl;have hca:=(hac_bl.2 l hl).1;rw [hsa.2 l hl,hsub0.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g1 (nw::a::r) l=X a.c l+g1 (nw::r) l:=by
    simp only [g1,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq';omega
theorem N9 {M:ℕ} {pairs lanes:List (ℕ×ℕ)}
  (i f sz ls pz:ℕ) (e:Bool) (m:ℕ->ℕ->List B->Bool) (ws:List B)
  (a2:∀ w ∈ ws,c6 M pairs lanes w)
  (aa:sz ≤ f) (ad:e=Nat.ble (Nat.succ sz) f) :
  ∀ p l,
   ws=l.reverse++p ->
   (r7 M (2^pairs.length - 1) i f sz ls pz ws p l (O l)).any (fun s=>m s.ls s.pz s.ws)=true ->
    z7 M (2^pairs.length - 1) i (O ws) ls pz e m ws p l=true:=by
 have t:Nat.ble sz f=true:=Nat.ble_eq.mpr aa;intro p;induction p with
 | nil=>intro _ _ h;cases h
 | cons a post ih =>
  intro l y h;simp only [r7,List.any_append,Bool.or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (z7 M (2^pairs.length - 1) i (O ws) ls pz e m ws post (a::l)) true _=true;rw [c5,Bool.or_eq_true]
  rcases h with h1 | h2
  . left
    unfold B3 at h1
    cases hp':x8 ls a.tt (Nat.xor M a.tt)
    . simp only [hp',Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h1
    cases hg':Nat.beq (Nat.land (Nat.sub pz a.c) i) i
    . simp only [hp',hg',Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h1
    cases hf':q5 M (Nat.xor M a.tt) ws
    . simp only [hp',hg',hf',Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h1
    simp only [hp',hg',hf',Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j4,List.any_cons,List.any_nil,Bool.or_false,t,Bool.true_and,← ad,k8,Bool.or_eq_true] at h1;simp only [R1,a4,c8,n3,j2,c5,k8]
    have n:Nat.beq (Nat.lor (a6 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have u:a ∈ ws:=y ▸ by simp
     have hwf_a:=a2 a u;have ab:∀ r,pairs.length ≤ r->(a6 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [Nat.testBit_lor,k0,l4 hwf_a];have h1:ws.any (fun w=>(d5 false w).testBit r)=false:=by
       simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [l7 (a2 w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have k:∀ (x:ℕ),Nat.lor (Nat.lor (a6 false l) (a6 false post)) a.a0=x ->
       (x=2^pairs.length - 1\/Nat.lor x a.s0=2^pairs.length - 1) ->
       Nat.lor (a6 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx v;apply Nat.eq_of_testBit_eq;intro r;rw [g5,Nat.testBit_two_pow_sub_one]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have q:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw [Nat.testBit_lor,Nat.testBit_two_pow_sub_one];simp [hr]
         . rw [← g5,v,Nat.testBit_two_pow_sub_one];simp [hr]
        rw [← hx] at q;have o:a6 false ws|||a.s1=((a6 false l|||a6 false post)|||a.a0)|||a.s0:=by
         rw [y,w7,P2,m1,← Hu hwf_a];apply Nat.eq_of_testBit_eq;intro j;simp only [Nat.testBit_lor,d5,c8]
         cases (a6 false l).testBit j <;> cases (a6 false post).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
        rw [o];exact q
      . simp only [hr,decide_false];exact ab r (Nat.le_of_not_lt hr)
     apply Nat.beq_eq.mpr
     rcases h1 with hd | hk
     . have hb:=(Bool.and_eq_true_iff.mp hd).1
       exact k _ rfl (Or.inl (Nat.beq_eq.mp hb))
     . have hb:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hk).1).2
       exact k _ rfl (Or.inr (Nat.beq_eq.mp hb))
    simp only [n,hp',hg',hf',↓reduceIte];rw [Bool.or_eq_true]
    rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=Bool.and_eq_true_iff.mp hd;simp only [hb,hn,↓reduceIte]
    . right
      obtain ⟨h1',hn⟩:=Bool.and_eq_true_iff.mp hk;obtain ⟨h2',ac⟩:=Bool.and_eq_true_iff.mp h1';obtain ⟨ha,z⟩:=Bool.and_eq_true_iff.mp h2';simp only [ha,z,ac,hn,↓reduceIte]
  . right
    have a1:O (a::l)=Nat.lor (O l) a.s0:=by
     change a.s0|||O l=O l|||a.s0;exact Nat.or_comm _ _
    rw [← a1] at h2;exact ih (a::l) (by simpa [List.reverse_cons,List.append_assoc] using y) h2
lemma H8 {L pz δ c:ℕ}
  (k:pz < 64^L) (h:∀ l < L,32 ≤ X pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,X δ l ≤ 1)
  (i:c < 64^L) (j:∀ l < L,X c l ≤ 1)
  (h1:Nat.beq (Nat.land (Nat.sub pz δ) (e5 L)) (e5 L)=true)
  (h2:Nat.beq (Nat.land (Nat.sub (Nat.sub pz δ) c) (e5 L)) (e5 L)=true) :
  Nat.beq (Nat.land (Nat.sub pz c) (e5 L)) (e5 L)=true:=by
 have hsub1:=j8 L pz δ k hδ_lt (fun l hl=>by have:=h l hl;have:=hδ_le l hl;omega)
 have f:∀ l < L,32 ≤ X (pz - δ) l :=
  (q8 L (pz - δ) hsub1.1).mp (by simpa [g3,Nat.beq_eq] using h1)
 have hsub2:=j8 L (pz - δ) c hsub1.1 i (fun l hl=>by have:=f l hl;have:=j l hl;omega)
 have e:∀ l < L,32 ≤ X (pz - δ - c) l :=
  (q8 L (pz - δ - c) hsub2.1).mp (by simpa [g3,Nat.beq_eq] using h2)
 have hsubc:=j8 L pz c k i (fun l hl=>by have:=h l hl;have:=j l hl;omega)
 exact Nat.beq_eq.mpr ((q8 L (pz - c) hsubc.1).mpr fun l hl=>by
  have hA:=hsub1.2 l hl;have hB:=hsub2.2 l hl;have hC:=hsubc.2 l hl;have hG:=e l hl;omega)
lemma W6 {L x1 y1 x2 y2:ℕ}
  (j:x1 < 64^L/\∀ l < L,X x1 l ≤ 1)
  (h:y1 < 64^L/\∀ l < L,X y1 l ≤ 1)
  (i:x2 < 64^L/\∀ l < L,X x2 l ≤ 1)
  (f:y2 < 64^L/\∀ l < L,X y2 l ≤ 1) :
  Nat.lor (Nat.land x1 y1) (Nat.land x2 y2) < 64^L /\
  ∀ l < L,X (Nat.lor (Nat.land x1 y1) (Nat.land x2 y2)) l ≤ 1:=by
 have e:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have k:(64:ℕ)^L=2^(6*L):=by rw [Nat.pow_mul]
  rw [k] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(e x1 y1 j.1 h.1).1;have h2:=(e x2 y2 i.1 f.1).1;refine ⟨(e _ _ h1 h2).2,fun l hl=>?_⟩;simp only [g5,g3,n1,r0];have a1:=j.2 l hl;have b1:=h.2 l hl;have a2:=i.2 l hl;have b2:=f.2 l hl
 have:∀ p q r s:ℕ,p ≤ 1->q ≤ 1->r ≤ 1->s ≤ 1->((p&&&q)|||(r&&&s)) ≤ 1:=by
  intro p q r s hp hq hr hs
  interval_cases p <;> interval_cases q <;> interval_cases r <;> interval_cases s <;> decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma J6 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {w:B} (hw:c6 M pairs lanes w) :
  w.nc < 64^lanes.length/\∀ l < lanes.length,X w.nc l ≤ 1:=by
 have hc:=l5 hw;have h1:l8 lanes.length < 64^lanes.length:=O7 lanes.length;have e:(64:ℕ)^lanes.length=2^(6*lanes.length):=by rw [Nat.pow_mul]
 rw [hw.hnc];refine ⟨by rw [e];exact Nat.xor_lt_two_pow (e ▸ h1) (e ▸ hc.1),fun l hl=>?_⟩
 rw [E5,D5 lanes.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases X w.c l <;> decide
lemma V7 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List B} {a b:B} (e:Bool)
  (i:∀ w ∈ ws,c6 M pairs lanes w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:Nat.lor (O ws) (Nat.land (if e then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
   (Nat.xor (if e then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
        (if e then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)))=2^pairs.length - 1) :
  O ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;have ha':=i a ha;have hb':=i b hb;have hws_r:=congrArg (fun x=>x.testBit r) h;rw [g5,g3,p9,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_xor] at hws_r;rw [← hws_r]
 cases hb_ws:(O ws).testBit r
 . simp only [Bool.false_or]
   have k:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r <;> simp_all
    have f:(O ws).testBit r=true:=by
     rw [k8,k0,List.any_eq_true];exact ⟨a,ha,ht⟩
    rw [f] at hb_ws;cases hb_ws
   have j:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r <;> simp_all
    have f:(O ws).testBit r=true:=by
     rw [k8,k0,List.any_eq_true];exact ⟨b,hb,ht⟩
    rw [f] at hb_ws;cases hb_ws
   rw [ha'.hs0,ha'.hs1,Nat.testBit_land,Nat.testBit_xor] at k;rw [hb'.hs0,hb'.hs1,Nat.testBit_land,Nat.testBit_xor] at j
   cases e <;> simp only [Bool.false_eq_true,↓reduceIte,g3,g5,Nat.testBit_land,Nat.testBit_lor] <;>
   cases hal:a.lo.testBit r <;> cases hah:a.hi.testBit r <;> cases hbl:b.lo.testBit r <;> cases hbh:b.hi.testBit r <;> simp_all
 . simp
theorem Hs {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (e sz ls pz:ℕ)
  (m:ℕ->ℕ->List B->Bool) (ws:List B)
  (al:(ws.map B.tt).Nodup) (aj:∀ w ∈ ws,c6 M pairs lanes w)
  (n:pz < 64^lanes.length) (q:∀ l < lanes.length,32 ≤ X pz l)
  (ak:Nat.succ sz=e) :
  (g7 M (2^pairs.length - 1) (e5 lanes.length) true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   C4 M (2^pairs.length - 1) (e5 lanes.length) (Nat.shiftRight (e5 lanes.length) 5) (O ws) ls pz m ws (e9 pz (e5 lanes.length) ws)=true:=by
 let guard:=e5 lanes.length
 let m60:=2^pairs.length - 1
 have af:Nat.ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 ≤ e;omega)
 have ae:Nat.ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have ad:Nat.ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have ai:Nat.beq sz e=false:=by cases h:Nat.beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have ah:Nat.beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr ak;have ag:Nat.beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:Nat.beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have y:∀ (r:Bool) a b i j f,
   ws=i.reverse++a::(j.reverse++b::f) ->
   (i7 M m60 guard true e sz ls pz ws a b a.s1 b.s1 (Nat.lor (U i) (U j)) (g2 i j f) f r).any (fun s=>m s.ls s.pz s.ws)=true ->
   g4 ls a.tt b.tt (if r then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true /\
   (if r then o4 M m60 guard (Nat.shiftRight guard 5) pz (Nat.beq (O ws) m60) m ws
    a (Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard) b (Nat.beq (Nat.land (Nat.sub pz b.c) guard) guard)
    (Nat.lor (U i) (U j)) (U f) i j (e9 pz guard f) (Nat.lor a.tt b.tt)
    else o2 m60 guard (Nat.shiftRight guard 5) pz (Nat.beq (O ws) m60) m ws
    a (Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard) b (Nat.beq (Nat.land (Nat.sub pz b.c) guard) guard)
    (Nat.lor (U i) (U j)) (U f) i j (e9 pz guard f) (Nat.land a.tt b.tt))=true:=by
  intro r a b i j f v h;have u:a ∈ ws:=v ▸ by simp
  have t:b ∈ ws:=v ▸ by simp
  have hwf_a:=aj a u;have hwf_b:=aj b t;have p:a.c < 64^lanes.length/\∀ l < lanes.length,X a.c l ≤ 1 :=
   ⟨(l5 hwf_a).1,fun l hl=>((l5 hwf_a).2 l hl).1⟩
  have o:b.c < 64^lanes.length/\∀ l < lanes.length,X b.c l ≤ 1 :=
   ⟨(l5 hwf_b).1,fun l hl=>((l5 hwf_b).2 l hl).1⟩
  have hδ_and:=W6
   ⟨hwf_a.ha.1,fun l hl=>(hwf_a.ha.2 l hl).1⟩ (J6 hwf_b)
   ⟨hwf_b.ha.1,fun l hl=>(hwf_b.ha.2 l hl).1⟩ (J6 hwf_a)
  have hδ_or:=W6
   ⟨hwf_a.hb.1,fun l hl=>(hwf_a.hb.2 l hl).1⟩ (J6 hwf_b)
   ⟨hwf_b.hb.1,fun l hl=>(hwf_b.hb.2 l hl).1⟩ (J6 hwf_a)
  cases r <;> (
   unfold i7 at h;simp only [Bool.false_eq_true,↓reduceIte,af,ae,ad,ai,ah,ag,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,j7] at h
   first
   | (
    cases k:g4 ls a.tt b.tt (Nat.land a.tt b.tt)
    . simp only [k,Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h
    cases hgd:Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) guard) guard
    . simp only [k,hgd,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    cases hf:k3 (Nat.land a.tt b.tt) ws
    . simp only [k,hgd,hf,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    simp only [k,hgd,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j4,j5,Bool.or_eq_true] at h)
   | (
    cases k:g4 ls a.tt b.tt (Nat.lor a.tt b.tt)
    . simp only [k,Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h
    cases hgd:Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))) guard) guard
    . simp only [k,hgd,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    cases hf:k4 M (Nat.lor a.tt b.tt) ws
    . simp only [k,hgd,hf,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    simp only [k,hgd,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j4,j5,Bool.or_eq_true] at h)
   refine ⟨k,?_⟩;simp only [o2,o4,Bool.false_eq_true,↓reduceIte];apply f7 hgd;rw [c5,c5,c5,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true]
   rcases h with ((h1 | h2) | h3) | h4
   . left
     obtain ⟨hb,hn⟩:=Bool.and_eq_true_iff.mp h1;simp only [← j7] at hb;apply f7 hb
     first | unfold E6 | unfold F0
     apply f7 hf
     (first | unfold g9 | unfold i0);simp only [j2,m8];exact hn
   . right;left
     obtain ⟨h1',h2'⟩:=Bool.and_eq_true_iff.mp h2;obtain ⟨h1'',ac⟩:=Bool.and_eq_true_iff.mp h1';obtain ⟨ab,hb⟩:=Bool.and_eq_true_iff.mp h1'';obtain ⟨a1,hn⟩:=Bool.and_eq_true_iff.mp h2'
     have an:Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard=true:=by
      first
      | exact H8 n q hδ_and.1 hδ_and.2 p.1 p.2 hgd ab
      | exact H8 n q hδ_or.1 hδ_or.2 p.1 p.2 hgd ab
     apply f7 an;simp only [← j7] at hb;apply f7 hb
     first | unfold z4 | unfold z6
     apply f7 ab;simp only [← j7] at ac;apply f7 ac
     first
     | (have hd:=w4 m60 (f1 guard false a b) a i j (e9 pz guard f);simp only [f1,Bool.false_eq_true,↓reduceIte,m8] at hd;rw [← hd] at a1)
     | (have hd:=w4 m60 (f1 guard true a b) a i j (e9 pz guard f);simp only [f1,Bool.false_eq_true,↓reduceIte,m8] at hd;rw [← hd] at a1)
     apply f7 a1;apply f7 hf;(first | unfold g9 | unfold i0);simp only [j2,m8];exact hn
   . right;right;left
     obtain ⟨h1',h2'⟩:=Bool.and_eq_true_iff.mp h3;obtain ⟨h1'',ac⟩:=Bool.and_eq_true_iff.mp h1';obtain ⟨aa,hb⟩:=Bool.and_eq_true_iff.mp h1'';obtain ⟨a1,hn⟩:=Bool.and_eq_true_iff.mp h2'
     have am:Nat.beq (Nat.land (Nat.sub pz b.c) guard) guard=true:=by
      first
      | exact H8 n q hδ_and.1 hδ_and.2 o.1 o.2 hgd aa
      | exact H8 n q hδ_or.1 hδ_or.2 o.1 o.2 hgd aa
     apply f7 am;simp only [← j7] at hb;apply f7 hb
     first | unfold z4 | unfold z6
     apply f7 aa;simp only [← j7] at ac;apply f7 ac
     first
     | (have hd:=w4 m60 (f1 guard false a b) b i j (e9 pz guard f);simp only [f1,Bool.false_eq_true,↓reduceIte,m8] at hd;rw [← hd] at a1)
     | (have hd:=w4 m60 (f1 guard true a b) b i j (e9 pz guard f);simp only [f1,Bool.false_eq_true,↓reduceIte,m8] at hd;rw [← hd] at a1)
     apply f7 a1;apply f7 hf;(first | unfold g9 | unfold i0);simp only [j2,m8];exact hn
   . right;right;right
     obtain ⟨z,h2'⟩:=Bool.and_eq_true_iff.mp h4;obtain ⟨x,hn⟩:=Bool.and_eq_true_iff.mp h2'
     first
     | (have hc:=(I0 (f1 guard false a b) a b i j f).symm;simp only [f1,Bool.false_eq_true,↓reduceIte] at hc;rw [← v] at hc;rw [← hc] at x;have hws_eq:=V7 false aj u t (Nat.beq_eq.mp x);have a2:Nat.beq (O ws) m60=true:=Nat.beq_eq.mpr hws_eq;apply f7 a2;unfold P7;apply f7 z;rw [hws_eq] at x;apply f7 x)
     | (have hc:=(I0 (f1 guard true a b) a b i j f).symm;simp only [f1,Bool.false_eq_true,↓reduceIte] at hc;rw [← v] at hc;rw [← hc] at x;have hws_eq:=V7 true aj u t (Nat.beq_eq.mp x);have a2:Nat.beq (O ws) m60=true:=Nat.beq_eq.mpr hws_eq;apply f7 a2;unfold P9;apply f7 z;rw [hws_eq] at x;apply f7 x)
     apply f7 hf;(first | unfold g9 | unfold i0);simp only [j2,m8];exact hn)
 change _->C4 M m60 guard (Nat.shiftRight guard 5) (O ws) ls pz m ws (e9 pz guard ws)=true;rw [X2];rw [W9 pz guard ls _ _
  (fun a b pm1 suf1 _ _ i j f tt=>o2 m60 guard (Nat.shiftRight guard 5) pz (Nat.beq (O ws) m60) m ws a (Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard) b (Nat.beq (Nat.land (Nat.sub pz b.c) guard) guard) pm1 suf1 i j (e9 pz guard (i3 f)) tt)
  (fun a b pm1 suf1 _ _ i j f tt=>o4 M m60 guard (Nat.shiftRight guard 5) pz (Nat.beq (O ws) m60) m ws a (Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard) b (Nat.beq (Nat.land (Nat.sub pz b.c) guard) guard) pm1 suf1 i j (e9 pz guard (i3 f)) tt)
  (fun a b pm1 i j f tt=>by simp only [j3])
  (fun a b pm1 i j f tt=>by simp only [j3])
  ws]
 exact N8 M m60 guard e sz ls pz m ws al _ _
  (fun a b i j f v h=>by have ⟨hp,hd⟩:=y false a b i j f v h;exact ⟨hp,by simpa only [j3,Bool.false_eq_true,↓reduceIte] using hd⟩)
  (fun a b i j f v h=>by have ⟨hp,hd⟩:=y true a b i j f v h;exact ⟨hp,by simpa only [j3,↓reduceIte] using hd⟩)
theorem Hr (m q f e ls pz:ℕ) (n:ℕ->ℕ->List B->Bool) (ws:List B)
  (ab:(ws.map B.tt).Nodup) :
  (g7 m q f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   G0 m q f (Nat.shiftRight f 5) ls pz n ws (d6 ws)=true:=by
 have v:Nat.ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 ≤ e;omega)
 have u:Nat.ble e e=true:=Nat.ble_eq.mpr (le_refl _);have t:Nat.ble (Nat.succ e) e=false:=by cases h:Nat.ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have y:Nat.beq e e=true:=Nat.beq_eq.mpr rfl;have x:Nat.beq (Nat.succ e) e=false:=by cases h:Nat.beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (i7 m q f true e e ls pz ws a b a.s1 b.s1 (Nat.lor (U k) (U l)) (g2 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   g4 ls a.tt b.tt (if o then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true /\
   w9 m q f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold i7 at h;simp only [Bool.false_eq_true,↓reduceIte,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,j7] at h
   first
   | (
    cases j:g4 ls a.tt b.tt (Nat.land a.tt b.tt)
    . simp only [j,Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h
    cases hgd:Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) f) f
    . simp only [j,hgd,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    cases hf:k3 (Nat.land a.tt b.tt) ws
    . simp only [j,hgd,hf,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    simp only [j,hgd,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_nil,j4,j5,Bool.or_eq_true,Bool.or_false] at h)
   | (
    cases j:g4 ls a.tt b.tt (Nat.lor a.tt b.tt)
    . simp only [j,Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h
    cases hgd:Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))) f) f
    . simp only [j,hgd,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    cases hf:k4 m (Nat.lor a.tt b.tt) ws
    . simp only [j,hgd,hf,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    simp only [j,hgd,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_nil,j4,j5,Bool.or_eq_true,Bool.or_false] at h)
   refine ⟨j,?_⟩;simp only [w9,Bool.false_eq_true,↓reduceIte];rw [a4];apply f7 hgd;rw [a4,a4,a4,a4,a4,c5,c5,Bool.or_eq_true,Bool.or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     obtain ⟨h1',h2'⟩:=Bool.and_eq_true_iff.mp h1;obtain ⟨hb,z⟩:=Bool.and_eq_true_iff.mp h1';obtain ⟨a1,hn⟩:=Bool.and_eq_true_iff.mp h2';rw [a4];simp only [← j7] at hb;apply f7 hb;rw [a4];simp only [← j7] at z;rw [← c5] at z;apply f7 z
     first
     | (have hd:=I4 q (f1 f false a b) k l (d6 i);simp only [f1,Bool.false_eq_true,↓reduceIte,j3] at hd;rw [← hd] at a1)
     | (have hd:=I4 q (f1 f true a b) k l (d6 i);simp only [f1,Bool.false_eq_true,↓reduceIte,j3] at hd;rw [← hd] at a1)
     apply f7 a1;apply f7 hf;(first | unfold g9 | unfold i0);simp only [a4,j2,j3];exact hn
   . right;left
     obtain ⟨aa,h2'⟩:=Bool.and_eq_true_iff.mp h2;obtain ⟨r,hn⟩:=Bool.and_eq_true_iff.mp h2'
     first
     | (have hc:=(w5 (f1 f false a b) a k l i).symm;simp only [f1,Bool.false_eq_true,↓reduceIte] at hc;rw [← hc] at r)
     | (have hc:=(w5 (f1 f true a b) a k l i).symm;simp only [f1,Bool.false_eq_true,↓reduceIte] at hc;rw [← hc] at r)
     apply f7 r;rw [a4];apply f7 aa;apply f7 hf;rw [a4]
     (first | unfold g9 | unfold i0);simp only [a4,j2,j3];exact hn
   . right;right
     obtain ⟨a2,h2'⟩:=Bool.and_eq_true_iff.mp h3;obtain ⟨r,hn⟩:=Bool.and_eq_true_iff.mp h2'
     first
     | (have hc:=(w5 (f1 f false a b) b k l i).symm;simp only [f1,Bool.false_eq_true,↓reduceIte] at hc;rw [← hc] at r)
     | (have hc:=(w5 (f1 f true a b) b k l i).symm;simp only [f1,Bool.false_eq_true,↓reduceIte] at hc;rw [← hc] at r)
     apply f7 r;rw [a4];apply f7 a2;apply f7 hf;rw [a4]
     (first | unfold g9 | unfold i0);simp only [a4,j2,j3];exact hn)
 unfold G0;exact N8 m q f e e ls pz n ws ab _ _
  (fun a b k l i hws h=>by
   have ⟨hp,hd⟩:=p false a b k l i hws h;exact ⟨hp,by simpa only [w9,a4,Bool.false_eq_true,↓reduceIte] using hd⟩)
  (fun a b k l i hws h=>by
   have ⟨hp,hd⟩:=p true a b k l i hws h;exact ⟨hp,by simpa only [w9,a4,↓reduceIte] using hd⟩)
theorem Ht (k q f e sz ls pz:ℕ) (l:ℕ->ℕ->List B->Bool) (ws:List B)
  (a2:(ws.map B.tt).Nodup) (hsz:Nat.succ sz < e) :
  (g7 k q f true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   G1 k q f (Nat.shiftRight f 5) ls pz (Nat.beq (Nat.succ (Nat.succ sz)) e) l ws (d6 ws)=true:=by
 have v:Nat.ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 ≤ e;omega)
 have u:Nat.ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have t:Nat.ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have y:Nat.beq sz e=false:=by cases h:Nat.beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:Nat.beq (Nat.succ sz) e=false:=by cases h:Nat.beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (m:Bool) a b n o j,
   ws=n.reverse++a::(o.reverse++b::j) ->
   (i7 k q f true e sz ls pz ws a b a.s1 b.s1 (Nat.lor (U n) (U o)) (g2 n o j) j m).any (fun s=>l s.ls s.pz s.ws)=true ->
   g4 ls a.tt b.tt (if m then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true /\
   x0 k q f e sz pz l ws m a b n o j=true:=by
  intro m a b n o j _ h
  cases m <;> (
   unfold i7 at h;simp only [Bool.false_eq_true,↓reduceIte,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,j7] at h
   first
   | (
    cases i:g4 ls a.tt b.tt (Nat.land a.tt b.tt)
    . simp only [i,Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h
    cases hgd:Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) f) f
    . simp only [i,hgd,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    cases hf:k3 (Nat.land a.tt b.tt) ws
    . simp only [i,hgd,hf,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    simp only [i,hgd,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j4,j5,Bool.or_eq_true] at h)
   | (
    cases i:g4 ls a.tt b.tt (Nat.lor a.tt b.tt)
    . simp only [i,Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h
    cases hgd:Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))) f) f
    . simp only [i,hgd,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    cases hf:k4 k (Nat.lor a.tt b.tt) ws
    . simp only [i,hgd,hf,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    simp only [i,hgd,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j4,j5,Bool.or_eq_true] at h)
   refine ⟨i,?_⟩;simp only [x0,Bool.false_eq_true,↓reduceIte];rw [a4];apply f7 hgd;rw [a4,a4,a4,a4,c5,c5,c5,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true]
   rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=Bool.and_eq_true_iff.mp h1
     simp only [← j7] at hb;apply f7 hb;apply f7 hf;rw [a4,a4]
     (first | unfold g9 | unfold i0);simp only [a4,j2,j3];exact hn
   . right;left;obtain ⟨h1',hn⟩:=Bool.and_eq_true_iff.mp h2;obtain ⟨a1,hb⟩:=Bool.and_eq_true_iff.mp h1'
     simp only [← j7] at hb;apply f7 hb;rw [a4];apply f7 a1;apply f7 hf;rw [a4,a4]
     (first | unfold g9 | unfold i0);simp only [a4,j2,j3];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=Bool.and_eq_true_iff.mp h3;obtain ⟨z,hb⟩:=Bool.and_eq_true_iff.mp h1'
     simp only [← j7] at hb;apply f7 hb;rw [a4];apply f7 z;apply f7 hf;rw [a4,a4]
     (first | unfold g9 | unfold i0);simp only [a4,j2,j3];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=Bool.and_eq_true_iff.mp h4
     rw [a4];apply f7 r;apply f7 hf;rw [a4,a4]
     (first | unfold g9 | unfold i0);simp only [a4,j2,j3]
     cases hc:Nat.beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,Bool.false_eq_true,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨aa,hn⟩:=Bool.and_eq_true_iff.mp h2';exact f7 aa hn)
 unfold G1;exact N8 k q f e sz ls pz l ws a2 _ _
  (fun a b n o j hws h=>by
   have ⟨hp,hd⟩:=p false a b n o j hws h;exact ⟨hp,by simpa only [x0,a4,Bool.false_eq_true,↓reduceIte] using hd⟩)
  (fun a b n o j hws h=>by
   have ⟨hp,hd⟩:=p true a b n o j hws h;exact ⟨hp,by simpa only [x0,a4,↓reduceIte] using hd⟩)
theorem Hm {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (i k:ℕ) (nb:Bool) (e:g6)
  (p:(e.ws.map B.tt).Nodup) (o:∀ w ∈ e.ws,c6 M pairs lanes w)
  (j:e.pz < 64^lanes.length) (n:∀ l < lanes.length,32 ≤ X e.pz l)
  (s:e.ws.length ≤ k+4) :
  (r4 target e.ws||(i8 M (2^pairs.length - 1) (e5 lanes.length) (k+2) (nb,e)).any
   (fun q=>i4 M target i (2^pairs.length - 1) (e5 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   i4 M target i (2^pairs.length - 1) (e5 lanes.length) (k+3) nb e.ls e.pz e.ws=true:=by
 have m:Nat.ble (g0 e.ws) (Nat.succ (Nat.succ (k+2)))=true:=by
  rw [t5];exact Nat.ble_eq.mpr s
 cases nb
 . unfold i4 i8
   simp only [Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,I6];unfold J5;simp only [a4,c5,c8,n3,J8,k8,m,↓reduceIte,Bool.or_eq_true];intro h
   rcases h with hg | f
   . exact Or.inl hg
   . right
     cases hc:Nat.beq (a6 false e.ws) (2^pairs.length - 1)
     . simp [hc] at f
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at f ⊢
       cases hsz:Nat.beq (g0 e.ws) (Nat.succ (Nat.succ (k+2)))
       . simp only [hsz,↓reduceIte,Bool.false_eq_true]
         have x:g0 e.ws ≤ Nat.succ (k+2):=by
          rw [t5] at hsz ⊢;have hne:e.ws.length≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at hsz;cases hsz
          omega
         rw [X8 M (2^pairs.length - 1) (e5 lanes.length) (Nat.succ (k+2)) (g0 e.ws) e.ls e.pz _ e.ws x];exact f
       . simp only [hsz,↓reduceIte]
         rw [Nat.beq_eq.mp hsz] at f;rw [I7 M (2^pairs.length - 1) (e5 lanes.length) (Nat.succ (k+2)) e.ls e.pz _ e.ws];exact f
 . unfold i4 i8
   simp only [↓reduceIte,Bool.not_true,Bool.false_or,I6];unfold J9;simp only [a4,c5,c8,n3,J8,Z6,Z2,k8,m,↓reduceIte,Bool.or_eq_true];intro h
   rcases h with hg | f
   . exact Or.inl hg
   . right
     cases hszT:Nat.beq (g0 e.ws) (Nat.succ (Nat.succ (k+2)))
     . simp only [hszT,↓reduceIte,Bool.false_eq_true,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true] at f ⊢
       have r:g0 e.ws≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at hszT;cases hszT
       rw [t5] at r
       cases hsz0:Nat.beq (g0 e.ws) (Nat.succ (k+2))
       . simp only [hsz0,↓reduceIte,Bool.false_eq_true]
         have hne0:e.ws.length≠k+3:=fun he=>by rw [t5,Nat.beq_eq.mpr he] at hsz0;cases hsz0
         cases hsz1:Nat.beq (Nat.succ (g0 e.ws)) (Nat.succ (k+2))
         . simp only [hsz1,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true]
           have hne1:Nat.succ e.ws.length≠k+3:=fun he=>by rw [t5,Nat.beq_eq.mpr he] at hsz1;cases hsz1
           have v:Nat.succ (g0 e.ws) < Nat.succ (k+2):=by rw [t5];omega
           rcases f with hb | hu
           . left;exact Ht M (2^pairs.length - 1) (e5 lanes.length) (Nat.succ (k+2)) (g0 e.ws) e.ls e.pz _ e.ws p v hb
           . right;rw [← k8];exact N9 (e5 lanes.length) (Nat.succ (k+2)) (g0 e.ws) e.ls e.pz true _ e.ws o (by rw [t5];omega) (Nat.ble_eq.mpr (by rw [t5];omega)).symm e.ws [] rfl hu
         . simp only [hsz1,↓reduceIte,Bool.or_eq_true]
           have t:Nat.succ (g0 e.ws)=Nat.succ (k+2):=Nat.beq_eq.mp hsz1
           rcases f with hb | hu
           . left;rw [← k8];exact Hs (Nat.succ (k+2)) (g0 e.ws) e.ls e.pz _ e.ws p o j n t hb
           . right;rw [← k8];exact N9 (e5 lanes.length) (Nat.succ (k+2)) (g0 e.ws) e.ls e.pz true _ e.ws o (by rw [t5];omega) (Nat.ble_eq.mpr (by rw [t5];omega)).symm e.ws [] rfl hu
       . simp only [hsz0,↓reduceIte,Bool.or_eq_true]
         have u:g0 e.ws=Nat.succ (k+2):=Nat.beq_eq.mp hsz0
         rcases f with hb | hu
         . left;rw [u] at hb;exact Hr M (2^pairs.length - 1) (e5 lanes.length) (Nat.succ (k+2)) e.ls e.pz _ e.ws p hb
         . right
           have y:false=Nat.ble (Nat.succ (g0 e.ws)) (Nat.succ (k+2)):=by
            cases hb2:Nat.ble (Nat.succ (g0 e.ws)) (Nat.succ (k+2))
            . rfl
            . have:=Nat.ble_eq.mp hb2;omega
           rw [← k8];exact N9 (e5 lanes.length) (Nat.succ (k+2)) (g0 e.ws) e.ls e.pz false _ e.ws o (by omega) y e.ws [] rfl hu
     . simp only [hszT,↓reduceIte] at f ⊢
       cases hc:Nat.beq (a6 false e.ws) (2^pairs.length - 1)
       . simp [hc] at f
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at f ⊢
         rw [Nat.beq_eq.mp hszT] at f;rw [I7 M (2^pairs.length - 1) (e5 lanes.length) (Nat.succ (k+2)) e.ls e.pz _ e.ws];exact f
lemma Kp {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (ax:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ j0 (d7 p.1) (f0 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List B}
  (ci:(ws.map B.tt).Nodup) (cd:∀ w ∈ ws,c6 M pairs lanes w)
  (bl:o9 avM_fn lanes (k+3) nb.toNat pz ws)
  (ba:l6 (d7 M) (f0 M) target nb.toNat ls zs (ws.map B.tt).toFinset)
  (bj:zs.length ≤ k+3) (dl:ws.map B.tt≠[target]) :
  ∃ (c:g6) (nb':Bool),
   (if !nb||Nat.beq ws.length (k+4) then
     a6 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ g7 M (2^pairs.length - 1) (e5 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ g7 M (2^pairs.length - 1) (e5 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ r7 M (2^pairs.length - 1) (e5 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length ≤ k+2 /\
    (c.ws.map B.tt).Nodup/\(∀ w ∈ c.ws,c6 M pairs lanes w) /\
    o9 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    l6 (d7 M) (f0 M) target nb'.toNat c.ls zs' (c.ws.map B.tt).toFinset:=by
 have htr:=m0 ba
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=I2 ci ba;exact absurd (by simp [hx]) dl
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=e5 lanes.length
  have b2:∀ l < lanes.length,32 ≤ X pz l :=
   (q8 lanes.length pz bl.1).mp (A5 ax ci cd bl htr bj)
  have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at bj;omega
  have ai:∀ (cw:ℕ) (rest:Finset ℕ) (htl_tr:g8 (d7 M) (f0 M) target cw zs' (insert z rest))
    (bx bz:Bool) (dd cpz:ℕ) (cws:List B),
    (cws.map B.tt).Nodup->(∀ w ∈ cws,c6 M pairs lanes w) ->
    (cws.map B.tt).toFinset=insert z rest ->
    (bx=true->cws.length=k+3)->(bz=true->cws.length=k+2) ->
    ⟨dd,cpz,cws⟩ ∈ x7 m60 bx bz dd cpz cws:=by
   intro cw rest htl_tr bx bz dd cpz cws hnc n ak hT hS;unfold x7;cases bx
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases bz
     . simp
     . have hd:=N7 hp hnc n (ak ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=y8 hp hnc n (ak ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases ba with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,cv,rfl,hz⟩,bc,b0,hs,rfl⟩,y⟩ |
            ⟨di,⟨A,rest,⟨a_tt,rfl,hz⟩,bc,b0,hs,rfl⟩,y⟩⟩
  . have htl_tr:=m0 y
    have bo:z ∉ rest:=fun hm=>b0 (hs ▸ Finset.mem_union_right _ hm);have htr_card:=m5 htl_tr;rw [Finset.card_insert_of_notMem bo] at htr_card;have be:a_tt ∈ ws.map B.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have cu:b_tt ∈ ws.map B.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,bt,rfl⟩:=List.mem_map.mp be;obtain ⟨wb,bs,rfl⟩:=List.mem_map.mp cu;have cx:wa≠wb:=fun he=>cv (congrArg B.tt he);have go:∀ {d:Bool} {nu_out:ℕ} {a b:B} {l0 l1 post:List B},
      nu_out ≤ nb.toNat ->
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map B.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ d7 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      l6 (d7 M) (f0 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List B,(cws.map B.tt).Nodup->(∀ w ∈ cws,c6 M pairs lanes w) ->
       (cws.map B.tt).toFinset=insert z rest->a6 d cws=m60) ->
      ∃ c ∈ g7 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length ≤ k+2 /\
        (c.ws.map B.tt).Nodup/\(∀ w ∈ c.ws,c6 M pairs lanes w) /\
        o9 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        l6 (d7 M) (f0 M) target nu_out c.ls zs' (c.ws.map B.tt).toFinset:=by
     intro d nu_out a b l0 l1 post cs bi cl hz' ca aj ct;have htl_tr_out:=m0 aj
     let r:=l0++l1++post
     have q:ws.Perm (a::b::r):=by
      rw [bi];have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle;have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have al:((a::b::r).map B.tt).Nodup:=(q.map B.tt).nodup_iff.mp ci;have aw:a.tt ∉ r.map B.tt:=fun hm=>(List.nodup_cons.mp al).1 (List.mem_cons_of_mem _ hm);have br:b.tt ∉ r.map B.tt:=(List.nodup_cons.mp (List.nodup_cons.mp al).2).1
     have ap:(r.map B.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp al).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp al).1 (by simp [he])
     have cp:ws.length=r.length+2:=by simpa using q.length_eq
     have a2:c6 M pairs lanes a:=cd a (q.mem_iff.mpr (by simp))
     have ao:c6 M pairs lanes b:=cd b (q.mem_iff.mpr (by simp))
     have an:∀ w ∈ r,c6 M pairs lanes w:=fun w hw=>cd w (q.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz';have ce:q5 M z ws=true :=
      Y0 hz_props.2.1 hz_props.2.2 (fun hm=>b0 (List.mem_toFinset.mpr hm))
     have cr:g4 ls a.tt b.tt z=true:=Ni ls a.tt b.tt z ca;have cz:∃ isOr:Bool,z=if isOr then a.tt|||b.tt else a.tt&&&b.tt:=by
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
     let znc:=l8 lanes.length^^^zc
     let nw:B:=⟨z,zlo,zhi,zs0,zs1,za0,za,zb,zc,znc⟩
     have ac:c6 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at ag zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst ag;exact Nl a2 ao
      . subst ag;exact Pa a2 ao
     have ah:∀ v,v ∈ r.map B.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v;have bq:(ws.map B.tt).toFinset=insert a.tt (insert b.tt (r.map B.tt).toFinset):=by
       ext x;simp [(q.map B.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map B.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
       rw [← bq,← cl]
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
     have hli:=Fo (nw:=nw) isOr a2 ao ag rfl hz' q (Gs bl cs) b2 e af;have hstep_inv:=hli.1;have hpz0_lt:=hli.2.1;have bn:∃ cws cpz,
       cws=(match e,af with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match e,af with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map B.tt).Nodup/\(∀ w ∈ cws,c6 M pairs lanes w) /\
       (cws.map B.tt).toFinset=insert z rest/\cws.length ≤ k+3:=by
      have am:z ∉ r.map B.tt:=fun hm=>bo (ah z |>.mp hm).1;have bf:z≠a.tt:=fun he=>b0 (cl ▸ by simp [he])
      have cf:z≠b.tt:=fun he=>b0 (cl ▸ by simp [he])
      cases hka:e <;> cases hkb:af
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        have hb':b.tt ∉ rest:=by simpa [af] using hkb
        have m:((nw::r).map B.tt).Nodup:=List.nodup_cons.mpr ⟨am,ap⟩;have ab:((nw::r).map B.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have f:(nw::r).length ≤ k+3:=by
         rw [← List.length_map B.tt,← List.toFinset_card_of_nodup m,ab,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::r,pz0,rfl,rfl,m,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact ac;exact an w hw,ab,f⟩
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        have hb':b.tt ∈ rest:=by simpa [af] using hkb
        have m:((nw::b::r).map B.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,cf,am],List.nodup_cons.mpr ⟨br,ap⟩⟩
        have ab:((nw::b::r).map B.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have f:(nw::b::r).length ≤ k+3:=by
         rw [← List.length_map B.tt,← List.toFinset_card_of_nodup m,ab,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,m,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact ac;rcases List.mem_cons.mp hw with rfl | hw;exact ao;exact an w hw,ab,f⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        have hb':b.tt ∉ rest:=by simpa [af] using hkb
        have m:((nw::a::r).map B.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,bf,am],List.nodup_cons.mpr ⟨aw,ap⟩⟩
        have ab:((nw::a::r).map B.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have f:(nw::a::r).length ≤ k+3:=by
         rw [← List.length_map B.tt,← List.toFinset_card_of_nodup m,ab,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,m,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact ac;rcases List.mem_cons.mp hw with rfl | hw;exact a2;exact an w hw,ab,f⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        have hb':b.tt ∈ rest:=by simpa [af] using hkb
        have m:((nw::a::b::r).map B.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,bf,cf,am],List.nodup_cons.mpr ⟨by simp [hab',aw],List.nodup_cons.mpr ⟨br,ap⟩⟩⟩
        have ab:((nw::a::b::r).map B.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
         constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . by_cases h2:v=b.tt
             . exact Or.inr (Or.inr (Or.inl h2))
             . exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
        have f:(nw::a::b::r).length ≤ k+3:=by
         rw [← List.length_map B.tt,← List.toFinset_card_of_nodup m,ab,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,m,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact ac;rcases List.mem_cons.mp hw with rfl | hw;exact a2;rcases List.mem_cons.mp hw with rfl | hw;exact ao;exact an w hw,ab,f⟩
     obtain ⟨cws,cpz,ad,a1,hnc,n,ak,f⟩:=bn;have hstep_inv':o9 avM_fn lanes (k+2) nu_out cpz cws:=by rw [ad,a1];exact hstep_inv
     have o:cpz&&&gd=gd:=A5 ax hnc n hstep_inv' (ak ▸ htl_tr_out) hle';have az:pz0&&&gd=gd:=by
      rw [q8 lanes.length pz0 hpz0_lt];intro l hl;have h32c:=(q8 lanes.length cpz hstep_inv'.1).mp o l hl;have hsub_le:X cpz l ≤ X pz0 l:=by
       rw [a1];have hac_bl:=l5 a2;have hbc_bl:=l5 ao;have db:∀ j < lanes.length,31 ≤ X pz0 j:=by
        intro j hj;have hq:X pz0 j+X nw.c j=X pz j+X (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=b2 j hj
        have:=(l5 ac).2 j hj |>.1
        omega
       cases e <;> cases af
       . exact le_refl _
       . rw [(j8 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=db j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(j8 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=db j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=j8 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=db j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=j8 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=db j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have cn:a6 d cws=m60:=ct cws hnc n ak;have ae:Nat.lor (Nat.lor (Nat.lor 0 (a6 d l0)) (a6 d l1)) (a6 d post)=a6 d r:=by
      simp [r,w7,Nat.or_assoc]
     have cy:⟨z,cpz,cws⟩ ∈ i7 M m60 gd d (k+3) ws.length ls pz ws a b (d5 d a) (d5 d b)
       (Nat.lor (Nat.lor 0 (a6 d l0)) (a6 d l1)) r post isOr:=by
      unfold i7;have hpor':g4 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at ag ⊢ <;> simpa [g3,g5,← ag] using cr
      have hfr':(if isOr then k4 M z ws else k3 z ws)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
       . exact Fu ce
       . exact Gd ce
      have d3:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(ax p hp).2.1 (by rw [h0,Nat.and_zero])
      have c3:(if isOr then Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))
        else Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc)))=pz0:=by
       have h1:=Km d3 a2 ao bl.1 b2 (fun l hl=>(bl.2 l hl).1) isOr;simpa [pz0,nw,zc,za,zb] using h1
      have bm:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr az;simp only [hpor',c3,bm,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      have ar:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a6 d l0)) (a6 d l1)) (a6 d post)) (if d then zs1 else zs0) =
        d5 d nw|||a6 d r:=by
       rw [ae,g5,Nat.or_comm];cases d <;> rfl
      have bd:(⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
        if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
        if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
        Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
        Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
        Nat.xor (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)) (Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))),
        if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
        if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
        Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b),
        Nat.xor (Nat.shiftRight gd 5) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))⟩:B)=nw:=by
       have df:gd>>>5=l8 lanes.length:=Gt lanes.length
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at ag ⊢ <;> simp [nw,ag,zlo,zhi,zs1,zs0,za0,za,zb,zc,znc,df,g3,g5,p9]
      have d1:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       cases isOr <;> simp [ag]
      have c1:Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
        (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))=nw.s0:=by
       cases isOr <;> rfl
      have c2:Nat.xor (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))
        (Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)))=nw.a0:=by
       cases isOr <;> rfl
      have bw:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a6 d l0)) (a6 d l1)) (a6 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        d5 d nw|||a6 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,g3,g5,p9] using ar
      rw [bd,d1,bw,ae,c2,c1];simp only [hfr',Bool.not_true,Bool.false_eq_true,↓reduceIte,List.mem_append]
      cases hka:e <;> cases hkb:af <;> simp only [hka,hkb] at ad a1
      . subst ad;subst a1
        left;left;left;have aa:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k+3;simp at f;omega)
        have u:Nat.beq (d5 d nw|||a6 d r) m60=true:=by simpa [Nat.beq_eq,m1] using cn
        have de:(!(d&&Nat.beq ws.length (k+3))||(Nat.beq (Nat.lor (a6 d r) nw.s0) m60||Nat.beq (Nat.lor (a6 d r) nw.a0) m60))=true:=by
         cases hcd:d&&Nat.beq ws.length (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,cg⟩:=Bool.and_eq_true_iff.mp hcd;have hlen0':=Nat.beq_eq.mp cg;exact Hg hp hnc n (ak ▸ htl_tr_out) hle' (by simp;omega)
        simp only [aa,u,de,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc n ak (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst ad;subst a1
        left;right;have aa:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:Nat.beq (Nat.lor (d5 d nw|||a6 d r) (d5 d b)) m60=true:=by
         rw [Nat.beq_eq,g5,← cn,m1,m1];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d5 d nw).testBit i <;> cases (a6 d r).testBit i <;> cases (d5 d b).testBit i <;> rfl
        have cj:(!(d&&Nat.beq (Nat.succ ws.length) (k+3))||y0 m60 (a6 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases hcd:d&&Nat.beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,b1⟩:=Bool.and_eq_true_iff.mp hcd;have hlen1':=Nat.beq_eq.mp b1;exact X7 hp hnc n (ak ▸ htl_tr_out) hle' (by simp;omega)
        simp only [aa,aq,u,cj,Bool.or_true,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc n ak
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst ad;subst a1
        left;left;right;have aa:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:Nat.beq (Nat.lor (d5 d nw|||a6 d r) (d5 d a)) m60=true:=by
         rw [Nat.beq_eq,g5,← cn,m1,m1];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d5 d nw).testBit i <;> cases (a6 d r).testBit i <;> cases (d5 d a).testBit i <;> rfl
        have cj:(!(d&&Nat.beq (Nat.succ ws.length) (k+3))||y0 m60 (a6 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases hcd:d&&Nat.beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,b1⟩:=Bool.and_eq_true_iff.mp hcd;have hlen1':=Nat.beq_eq.mp b1;exact X7 hp hnc n (ak ▸ htl_tr_out) hle' (by simp;omega)
        simp only [aa,aq,u,cj,Bool.or_true,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc n ak
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst ad;subst a1
        right;have aa:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr o;simp only [aa,aq,Bool.and_self,↓reduceIte]
        exact ai nu_out rest htl_tr_out (d&&Nat.beq (Nat.succ ws.length) (k+3)) (d&&Nat.beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc n ak
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
     have bv:⟨z,cpz,cws⟩ ∈ g7 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have ck:⟨z,cpz,cws⟩ ∈ g7 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Gf l0 [] 0 l1 post ⟨z,cpz,cws⟩;have dg:g2 (l0.reverse++[]) l1.reverse post=r:=by simp [g2,r]
       rw [dg]
       cases isOr
       . exact Or.inl cy
       . exact Or.inr cy
      rwa [← bi] at ck
     exact ⟨⟨z,cpz,cws⟩,bv,zs',hle',hnc,n,hstep_inv',ak ▸ aj⟩
    have ay:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases bc with h0 | hm | dc
     . exact Or.inl h0
     . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
       rcases hm with h | h
       . exact Or.inr (Or.inl h)
       . exact Or.inr (Or.inr (Or.inl h))
     . exact Or.inr (Or.inr (Or.inr dc))
    by_cases av:(!nb||Nat.beq ws.length (k+4))=true
    . have bh:a6 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp av with cm | bb
       . cases nb with
         | false=>exact O1 hp cd htr
         | true=>simp at cm
       . exact y8 hp ci cd htr bj (Nat.beq_eq.mp bb)
      have t:l6 (d7 M) (f0 M) target 0 z zs' (insert z rest):=by
       rcases Bool.or_eq_true_iff.mp av with cm | bb
       . cases nb with
         | false=>simpa using y
         | true=>simp at cm
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp bb
         have hwr:ws.length ≤ rest.card+2:=by
          rw [← List.length_map B.tt,← List.toFinset_card_of_nodup ci,hs];have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest;have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have d2:(insert z rest).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem bo];omega
         exact Fx y d2
      have au:∀ (cws:List B),(cws.map B.tt).Nodup->(∀ w ∈ cws,c6 M pairs lanes w) ->
        (cws.map B.tt).toFinset=insert z rest->a6 false cws=m60:=fun cws _ n ak =>
       O1 hp n (ak ▸ m0 t)
      obtain ⟨l0,l1,post,bi | bi⟩:=Z7 bt bs cx
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) bi hs hz ay t au
        exact ⟨c,false,by simp [av,bh,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) bi (by rw [hs,Finset.pair_comm]) (Z3 M wa.tt wb.tt ▸ hz) (by tauto) t au
        exact ⟨c,false,by simp [av,bh,hc,m60,gd],rest_ex⟩
    . have dj:nb=true:=by
       cases nb with
       | false=>simp at av
       | true=>rfl
      subst dj;have bg:Nat.beq ws.length (k+4)=false:=by
       cases hb:Nat.beq ws.length (k+4)
       . rfl
       . exfalso;exact av (by simp [hb])
      obtain ⟨l0,l1,post,bi | bi⟩:=Z7 bt bs cx
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) bi hs hz ay y (fun _ _ n ak=>A4 hp n (ak ▸ htl_tr))
        exact ⟨c,true,by simp [bg,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) bi (by rw [hs,Finset.pair_comm]) (Z3 M wa.tt wb.tt ▸ hz) (by tauto) y (fun _ _ n ak=>A4 hp n (ak ▸ htl_tr))
        exact ⟨c,true,by simp [bg,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at di
    | true =>
     have t:l6 (d7 M) (f0 M) target 0 z zs' (insert z rest):=by simpa using y
     have htl_tr0:=m0 t;have bo:z ∉ rest:=fun hm=>b0 (hs ▸ Finset.mem_union_right _ hm);have htr_card:=m5 htl_tr0;rw [Finset.card_insert_of_notMem bo] at htr_card
     have be:a_tt ∈ ws.map B.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,ch,rfl⟩:=List.mem_map.mp be;have hz_props:=Finset.mem_filter.mp hz;have bk:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1;have co:ws.length ≤ k+3:=by
      rw [← List.length_map B.tt,← List.toFinset_card_of_nodup ci,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have ce:q5 M z ws=true :=
      Y0 hz_props.2.1 hz_props.2.2 (fun hm=>b0 (List.mem_toFinset.mpr hm))
     have cq:x8 ls a.tt z=true:=Ms ls a.tt z (by
      rcases bc with h0 | hm | dc
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr dc))
     obtain ⟨l0,post,bi⟩:=List.append_of_mem ch
     let r:=l0++post
     have q:ws.Perm (a::r):=by rw [bi];exact List.perm_middle
     have bu:((a::r).map B.tt).Nodup:=(q.map B.tt).nodup_iff.mp ci;have aw:a.tt ∉ r.map B.tt:=(List.nodup_cons.mp bu).1;have ap:(r.map B.tt).Nodup:=(List.nodup_cons.mp bu).2;have cp:ws.length=r.length+1:=by simpa using q.length_eq
     have a2:c6 M pairs lanes a:=cd a ch;have an:∀ w ∈ r,c6 M pairs lanes w:=fun w hw=>cd w (q.mem_iff.mpr (by simp [hw]))
     let nw:B:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have ac:c6 M pairs lanes nw:=by
      subst bk;exact Nm (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(ax p h).1) a2
     have ah:∀ v,v ∈ r.map B.tt<->v ∈ rest/\v≠a.tt:=by
      intro v;have bq:(ws.map B.tt).toFinset=insert a.tt (r.map B.tt).toFinset:=by
       ext x;simp [(q.map B.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map B.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← bq,← hs]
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
     have hli:=Fv (nw:=nw) (fun p h=>(ax p h).1) a2 bk rfl hz q bl b2 e;have hstep_inv:=hli.1;have hpz0_lt:=hli.2.1;have am:z ∉ r.map B.tt:=fun hm=>bo (ah z |>.mp hm).1;have bf:z≠a.tt:=fun he=>b0 (hs ▸ by simp [he])
     let cws:=if e then nw::a::r else nw::r
     let cpz:=if e then (pz - a.c) - a.c else pz - a.c
     have m:(cws.map B.tt).Nodup:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . exact List.nodup_cons.mpr ⟨am,ap⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,bf,am],List.nodup_cons.mpr ⟨aw,ap⟩⟩
     have n:∀ w ∈ cws,c6 M pairs lanes w:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact ac;exact an w hw
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact ac;rcases List.mem_cons.mp hw with rfl | hw;exact a2;exact an w hw
     have ak:(cws.map B.tt).toFinset=insert z rest:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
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
     have f:cws.length ≤ k+3:=by
      rw [← List.length_map B.tt,← List.toFinset_card_of_nodup m,ak,Finset.card_insert_of_notMem bo];omega
     have o:cpz&&&gd=gd:=A5 ax m n hstep_inv (ak ▸ htl_tr0) hle';have az:(pz - a.c)&&&gd=gd:=by
      rw [q8 lanes.length (pz - a.c) hpz0_lt];intro l hl;have h32c:=(q8 lanes.length cpz hstep_inv.1).mp o l hl
      cases hka:e <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=l5 a2
        have hsa:=j8 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=b2 j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have bp:a6 false cws=m60:=O1 hp n (ak ▸ htl_tr0);have ae:Nat.lor (Nat.lor 0 (a6 false l0)) (a6 false post)=a6 false r:=by
      simp [r,w7]
     have dk:⟨z,cpz,cws⟩ ∈ B3 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (a6 false l0)) r post:=by
      unfold B3;have hpor':x8 ls a.tt (Nat.xor M a.tt)=true:=by simpa [p9,← bk] using cq
      have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr az;have hfr':q5 M (Nat.xor M a.tt) ws=true:=by simpa [p9,← bk] using ce
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append];have bd:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:B)=nw:=by
       simp [nw,bk,p9]
      have ar:Nat.lor (Nat.lor (Nat.lor 0 (a6 false l0)) (a6 false post)) a.a0 =
        d5 false nw|||a6 false r:=by
       rw [ae,g5,Nat.or_comm];rfl
      rw [bd,ar,show Nat.xor M a.tt=z from bk.symm]
      cases hka:e <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at m n ak f o bp ⊢
      . left
        have aa:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr co;have u:Nat.beq (d5 false nw|||a6 false r) m60=true:=by simpa [Nat.beq_eq,m1] using bp
        simp [aa,u]
      . right
        have aa:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:Nat.beq (Nat.lor (d5 false nw|||a6 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,g5,← bp,m1,m1];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor];change ((d5 false nw).testBit i||(a6 false r).testBit i||(d5 false a).testBit i) =
             ((d5 false nw).testBit i||((d5 false a).testBit i||(a6 false r).testBit i))
         cases (d5 false nw).testBit i <;> cases (a6 false r).testBit i <;> cases (d5 false a).testBit i <;> rfl
        simp only [aa,aq,u,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have cc:⟨z,cpz,cws⟩ ∈ r7 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have ck:⟨z,cpz,cws⟩ ∈ r7 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply Hl l0 [] 0 post ⟨z,cpz,cws⟩;simpa [r] using dk
      rwa [← bi] at ck
     have cb:Nat.beq ws.length (k+4)=false:=by
      cases hb:Nat.beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [cb,cc,m60,gd],zs',hle',m,n,hstep_inv,ak ▸ t⟩
theorem X5 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (a2:target≠0) (a1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ j0 (d7 p.1) (f0 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List B),
   (ws.map B.tt).Nodup->(∀ w ∈ ws,c6 M pairs lanes w) ->
   o9 avM_fn lanes k nb.toNat pz ws ->
   l6 (d7 M) (f0 M) target nb.toNat ls zs (ws.map B.tt).toFinset ->
   zs.length ≤ k ->
   i4 M target (M^^^target) (2^pairs.length - 1) (e5 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws h _ _ e f;have aa:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst aa;obtain ⟨x,rfl,hx⟩:=I2 h e
  cases nb <;> simp [i4,t1,x9,Z0,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws h _ _ e f
   cases nb
   . unfold i4 t1;simp only [x9,Bool.false_eq_true,↓reduceIte];exact O2 h (m0 e) f
   . unfold i4 t1;simp only [x9,↓reduceIte];exact O2 h (m0 e) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws h y _ e f
    cases nb
    . unfold i4 t1;simp only [x9,Bool.false_eq_true,↓reduceIte];exact X1 h (fun w hw=>(y w hw).sub) a2 a1 (m0 e) f
    . unfold i4 t1;simp only [x9,↓reduceIte];exact X1 h (fun w hw=>(y w hw).sub) a2 a1 (m0 e) f
   | succ k =>
    intro nb ls pz zs ws h y o e f;have q:ws.length ≤ k+4:=by
     have hc:=m5 (m0 e);rw [List.toFinset_card_of_nodup h,List.length_map] at hc;omega
    have m:∀ l < lanes.length,32 ≤ X pz l :=
     (q8 lanes.length pz o.1).mp (A5 t h y o (m0 e) f)
    apply Hm (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     h y o.1 m q
    rw [Bool.or_eq_true]
    by_cases hg:ws.map B.tt=[target]
    . left;simp [Z0,hg]
    . right
      obtain ⟨c,nb',n,zs',hle',hnc,u,j,i⟩:=Kp hp t h y o e f hg;unfold i8;simp only [t5]
      by_cases s:(!nb||Nat.beq ws.length (k+4))=true
      . simp only [s,↓reduceIte] at n ⊢
        obtain ⟨r,rfl,z⟩:=n;have v:Nat.beq (a6 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr r;simp only [v,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true];exact ⟨c,z,ih false c.ls c.pz zs' c.ws hnc u j i hle'⟩
      . simp only [s,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true,List.any_eq_true] at n ⊢
        rcases n with ⟨rfl,z⟩ | ⟨rfl,ab⟩
        . left;exact ⟨c,z,ih true c.ls c.pz zs' c.ws hnc u j i hle'⟩
        . right;exact ⟨c,ab,ih false c.ls c.pz zs' c.ws hnc u j i hle'⟩
def u8 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*u8 tt rest
def u9 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*u9 tt rest
lemma Gm (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  F6 (u8 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [u8],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold u8;have e:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n0];simp only [List.getD_cons_zero];have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*u8 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [Nat.beq_eq,g3] using he
    | succ l =>
     rw [m9];have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*u8 tt rest)/64 =
       u8 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Gn (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  F6 (u9 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [u9],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold u9;have e:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n0];simp only [List.getD_cons_zero];have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*u9 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [Nat.beq_eq,g3] using he
    | succ l =>
     rw [m9];have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*u9 tt rest)/64 =
       u9 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma E9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List B} (j:∀ w ∈ ws,c6 M pairs lanes w) (f:ws.length ≤ 63) :
  e6 ws < 64^lanes.length /\
  ∀ l < lanes.length,X (e6 ws) l=g1 ws l/\g1 ws l ≤ ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [e6,g1,J4],by simp [g1]⟩⟩
 | cons w rest ih =>
  have hwf_w:=j w (by simp)
  have h:∀ x ∈ rest,c6 M pairs lanes x:=fun x hx=>j x (List.mem_cons_of_mem _ hx);have ⟨i,e⟩:=ih h (by simp only [List.length_cons] at f;omega)
  have hc_bl:=l5 hwf_w;have hadd:=N6 lanes.length w.c (e6 rest) hc_bl.1 i (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(e l hl).1;have:=(e l hl).2
   simp only [List.length_cons] at f;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩;change X (w.c+e6 rest) l=X w.c l+g1 rest l /\
   X w.c l+g1 rest l ≤ rest.length+1
  rw [hadd.2 l hl,(e l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(e l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i1:ℕ:=36
def a3:ℕ:=68719476735
def e7:ℕ:=1300479422
lemma Mm:a3=2^i1 - 1:=by decide +kernel
lemma w8 (r:ℕ):a3.testBit r=decide (r < i1):=by
 rw [Mm,Nat.testBit_two_pow_sub_one]
def Z8:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Pu (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def v5:List (List Bool):=Z8.map Pu
def N:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def T5 (M:ℕ):Finset ℕ:=(N.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def c9 (M k:ℕ):Prop:=¬ j0 (d7 M) (f0 M) (e7&&&M) k 1 (T5 M)
def C0 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:B):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (p6 pairs w.tt)&&Nat.beq w.hi (p5 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a0 (Nat.xor w.s1 w.s0) &&
 Nat.beq w.a (u8 w.tt lanes)&&Nat.beq w.b (u9 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)&&Nat.beq w.nc (Nat.xor (l8 lanes.length) w.c)
def C6 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):B :=
 let lo:=p6 pairs w
 let hi:=p5 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a0:=Nat.xor s1 s0
 let a:=u8 w lanes
 let b:=u9 w lanes
 let c:=Nat.lor a b
 let nc:=Nat.xor (l8 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def r3:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then r3 xs acc else r3 xs (x::acc)
lemma J3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:B}
  (h:C0 M pairs lanes w=true):c6 M pairs lanes w:=by
 unfold C0 at h;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,g3,g5,p9] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Gm w.tt lanes
 . rw [hb];exact Gn w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f6 (B:List (List Bool)) (i:ℕ):ℕ:=t6 (B.map fun w=>w.getD i false)
theorem Hz (B:List (List Bool)) (i r:ℕ) :
  (B.map fun w=>w.getD i false).getD r false=(B.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases B[r]? <;> simp
theorem t0 (B:List (List Bool)) (i r:ℕ) :
  (f6 B i).testBit r=(B.getD r []).getD i false:=by
 rw [f6,Q4,Hz]
theorem Q8 {B:List (List Bool)} {r:ℕ} (h:r < B.length):B.getD r [] ∈ B:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_mem h
theorem Q7 {B:List (List Bool)} {r:ℕ} (h:B.length ≤ r):B.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Ib {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Ia {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Y7 (B:List (List Bool)) (g:Gate) (r:ℕ) :
  (B.map (fun w=>step w g)).getD r []=if r < B.length then step (B.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < B.length
 . simp [h]
 . simp [h]
theorem R2 {B:List (List Bool)} {L:ℕ} (hl:∀ w ∈ B,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f6 (B.map (fun w=>step w g)) i=f6 B i:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [t0,t0,Y7]
 by_cases h:r < B.length
 . simp only [h,↓reduceIte];rw [Ib (by rw [hl _ (Q8 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [Q7 (Nat.le_of_not_lt h)]
theorem Kr {B:List (List Bool)} {L:ℕ} (hl:∀ w ∈ B,w.length=L) {i:ℕ}
  (hi:L ≤ i):f6 B i=0:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [t0,Nat.zero_testBit]
 by_cases h:r < B.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (Q8 h)];exact hi)
 . rw [Q7 (Nat.le_of_not_lt h)];rfl
theorem My {B:List (List Bool)} (hN:B.length=i1) (i r:ℕ) (hr:i1 ≤ r) :
  (f6 B i).testBit r=false:=by
 rw [t0,Q7 (by omega)];rfl
lemma Z5 {x:ℕ} (hx:∀ r,i1 ≤ r->x.testBit r=false):x&&&a3=x:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,w8]
 by_cases h:r < i1 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Z9 {x:ℕ} (hx:∀ r,i1 ≤ r->x.testBit r=false):x|||a3=a3:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,w8]
 by_cases h:r < i1 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def R3 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2
theorem v2 {B:List (List Bool)} {L:ℕ} (hl:∀ w ∈ B,w.length=L)
  (hN:B.length=i1) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i1->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(B.getD r []).getD i false)) /\
   (i1 ≤ r->z.testBit r=false)) :
  f6 (B.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [t0,Y7]
 by_cases h:r < B.length
 . simp only [h,↓reduceIte]
   have:=Ia (w:=B.getD r []) (g:=g)
   rw [hl _ (Q8 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Ab:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def t4 (gs:List Gate):ℕ :=
 (gs.filter fun g=>Ab g.op).length
lemma Fl (C:Circuit):t4 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold t4 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem Kt {B:List (List Bool)} {L:ℕ} (hl:∀ w ∈ B,w.length=L)
  (hN:B.length=i1) (av:Finset ℕ) (e:∀ i,i6 a3 av (f6 B i))
  (g:Gate) (hg:R3 g) :
  ∃ z,(i6 a3 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ d7 a3 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ f0 a3 a)) /\
   f6 (B.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨o,n⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at o;simp only at n;have hi:=My hN;have l:∀ r,i1 ≤ r->a3.testBit r=false:=fun r hr=>by rw [w8];simp;omega
 have hmk':∀ r,r < i1->a3.testBit r=true:=fun r hr=>by rw [w8];simp;omega
 match inputs,n with
 | [],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨a3,Or.inl (Or.inr (Or.inl rfl)),v2 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],l r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),v2 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨a3,Or.inl (Or.inr (Or.inl rfl)),v2 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],l r⟩
 | [i],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨f6 B i,Or.inl (e i),v2 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [t0,GateOp.eval],hi i r⟩
  . refine ⟨f6 B i,Or.inl (e i),v2 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [t0,GateOp.eval],hi i r⟩
  . refine ⟨a3^^^f6 B i,?_,v2 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | m
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a3^^^f6 B i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a3^^^f6 B i=a3
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f6 B i,m,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,t0,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,l r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨f6 B i&&&f6 B j,?_,v2 hl hN _ _ ?_⟩
    . by_cases k:f6 B i&&&f6 B j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f6 B i&&&f6 B j=a3
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with v | u | t
          . simp [v] at k
          . left;rw [u,Nat.and_comm,Z5 (hi j)];exact e j
          . rcases e j with s | q | p
            . simp [s] at k
            . left;rw [q,Z5 (hi i)];exact e i
            . by_cases he:f6 B i=f6 B j
              . left;rw [he,Nat.and_self];exact e j
              . exact Or.inr (Or.inl ⟨_,t,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [t0,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨f6 B i|||f6 B j,?_,v2 hl hN _ _ ?_⟩
    . by_cases k:f6 B i|||f6 B j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f6 B i|||f6 B j=a3
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with v | u | t
          . left;rw [v,Nat.zero_or];exact e j
          . rw [u,Nat.or_comm,Z9 (hi j)] at f;exact absurd rfl f
          . rcases e j with s | q | p
            . left;rw [s,Nat.or_zero];exact e i
            . rw [q,Z9 (hi i)] at f;exact absurd rfl f
            . by_cases he:f6 B i=f6 B j
              . left;rw [he,Nat.or_self];exact e j
              . exact Or.inr (Or.inl ⟨_,t,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [t0,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨a3^^^f6 B i,?_,v2 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | m
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a3^^^f6 B i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a3^^^f6 B i=a3
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f6 B i,m,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,t0,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,l r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def F8 (gs:List Gate) (B:List (List Bool)):List (List Bool) :=
 gs.foldl (fun B g=>B.map (fun w=>step w g)) B
theorem Mf (gs:List Gate) :
  ∀ B,F8 gs B=B.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro B;simp [F8]
 | cons g gs ih=>intro B;show F8 gs (B.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Mg (gs:List Gate) (hg:∀ g ∈ gs,R3 g)
  (p:e7≠0) (n:e7≠a3) :
  ∀ (L:ℕ) (B:List (List Bool)) (av:Finset ℕ),(∀ w ∈ B,w.length=L)->B.length=i1 ->
   (∀ i,i6 a3 av (f6 B i))->∀ o,f6 (F8 gs B) o=e7 ->
   j0 (d7 a3) (f0 a3) e7 gs.length (t4 gs) av:=by
 induction gs with
 | nil =>
  intro L B av _ _ e o ho
  rcases (ho ▸ e o) with h0 | h1 | l
  . exact absurd h0 p
  . exact absurd h1 n
  . exact l
 | cons g gs ih =>
  intro L B av hl hN e o ho;obtain ⟨z,hz,h⟩:=Kt hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ B.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,m,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 m]
  have hN':(B.map (fun w=>step w g)).length=i1:=by simp [hN]
  have f:t4 gs ≤ t4 (g::gs):=by
   unfold t4;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons]
  rcases hz with q | ⟨a,ha,b,hb,r,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,i6 a3 av (f6 (B.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact q
     . rw [R2 hl g hi];exact e i
    exact Or.inl (y9 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,i6 a3 (insert z av) (f6 (B.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [R2 hl g hi]
       rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,r,z,hz,
     y9 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,i6 a3 (insert z av) (f6 (B.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [R2 hl g hi]
       rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:t4 (g::gs)=t4 gs+1:=by
     unfold t4;rw [List.filter_cons,if_pos (by simp [Ab,k])];simp
    have j:t4 (g::gs) - 1=t4 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Pb:v5.length=i1:=by decide +kernel
lemma Aa:∀ w ∈ v5,w.length=12:=by decide +kernel
lemma D8:e7≠0/\e7≠a3/\e7&&&a3=e7:=by decide +kernel
lemma Nc:(List.range 12).all (fun i =>
 let x:=f6 v5 i
 Nat.beq x 0||Nat.beq x a3||(N.map (fun u=>Nat.land u a3)).contains x)=true:=by decide +kernel
lemma Nb:t6 (Z8.map (fun p=>(1300479422:ℕ).testBit (6*p.1.val+p.2.val)))=e7:=by decide +kernel
def J0 (i j w:Nat):Nat :=
 H6 (Nat.pow 2 i) fun pi=>H6 (Nat.pow 2 j) fun pj =>
  Bool.rec (motive:=fun _=>Nat) (Nat.xor w (Nat.lor pi pj)) w (Bool.beq (Nat.beq (Nat.land w pi) 0) (Nat.beq (Nat.land w pj) 0))
lemma Yo (i j w:Nat):J0 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold J0;rw [x9,x9,K4,K4];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Gx (i j w k:Nat) :
  (J0 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [Yo]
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
def k7:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>J0 i j (k7 xs w)
def P3:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (P3 xs)
theorem D6 (xs:List (Nat×Nat)) (w k:Nat) :
  (k7 xs w).testBit k=w.testBit (P3 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Gx i j _ k).trans (ih _)
theorem Gv (xs:List (Nat×Nat)):Function.Injective (k7 xs):=by
 intro x y eq;apply Nat.eq_of_testBit_eq;intro k;obtain ⟨j,rfl⟩:=(P3 xs).surjective k;simpa only [D6] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Gu (xs:List (Nat×Nat)) (a b:Nat) :
  k7 xs (a&&&b)=k7 xs a&&&k7 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [D6,Nat.testBit_land]
theorem Hd (xs:List (Nat×Nat)) (a b:Nat) :
  k7 xs (a|||b)=k7 xs a|||k7 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [D6,Nat.testBit_lor]
theorem Gw (xs:List (Nat×Nat)) (a b:Nat) :
  k7 xs (a^^^b)=k7 xs a^^^k7 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [D6,Nat.testBit_xor]
theorem Go (xs:List (Nat×Nat)):k7 xs 0=0:=by
 apply Nat.eq_of_testBit_eq;intro j;simp [D6]
theorem Fy (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  j0 (d7 m) (f0 m) g k nu s ->
  j0 (d7 (k7 xs m)) (f0 (k7 xs m))
   (k7 xs g) k nu (s.image (k7 xs)):=by
 let f:=k7 xs
 have fi:Function.Injective f:=Gv xs;have z0:f 0=0:=Go xs;have i {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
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
      . exact Finset.mem_insert.mpr (Or.inl (Gu xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Hd xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,i pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Gw xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def j1 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ j0 (d7 M) (f0 M) (e7&&&M) k 1 (j1 M A)
def x6:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::x6 xs (am/2) else x6 xs (am/2)
def E (am:ℕ):List ℕ:=x6 N am
theorem Gq {M k:ℕ} (h:c9 M k):V M N k:=h
theorem X3 {M k:ℕ} (h:V M N k):c9 M k:=h
theorem Mj {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):j1 M A ⊆ j1 M A':=by
 intro x hx;simp only [j1,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem V6 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (A6 hb (Mj h))
theorem Gg {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':V M A' k):V M A k :=
 V6 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem I9 (L:List ℕ):∀ (am a:ℕ),a ∈ x6 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [x6] at ha
 | cons x xs ih =>
  intro am a ha;simp only [x6] at ha;split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Fm (am:ℕ) {M k:ℕ} (h:c9 M k):V M (E am) k :=
 V6 (fun a ha=>I9 N am a ha) h
def Y (M:ℕ) (A:List ℕ) (K:ℕ) (e:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K->S ⊆ j1 M A->(∀ r ∈ e,r&&&M ∈ S) ->
  ¬ l6 (d7 M) (f0 M) (e7&&&M) 1 0 zs S
theorem H7 {M K:ℕ} {A:List ℕ} (h:Y M A K []) :
  V M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Hc hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
theorem s6 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:Y M A' K req) (h2:Y M A K (w::req)):Y M A K req:=by
 intro zs S i hS e f
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S i hS ?_ f
   intro r hr
   rcases List.mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact e r hr'
 . refine h1 zs S i ?_ e f
   intro x hx;have hxA:=hS hx;simp only [j1,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | h
   . exact absurd hx hw
   . exact h
def F9 (M:ℕ) (e:List ℕ) (l:List B):Bool :=
 e.all (fun r=>(l.map B.tt).contains (Nat.land r M))
def j9 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List B :=
 let pairs:=r5 M target (List.range i1)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (r3 raw []).map (C6 pairs lanes)
def u6 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (e:List B)
  (A:List ℕ):Bool :=
 let pairs:=r5 M target (List.range i1)
 Nat.beq (Nat.land M a3) M &&
 Nat.beq target (Nat.land e7 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (e5 lanes.length) &&
 Nat.beq binit (j6 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e7 p.1) 0&&!Nat.beq (Nat.land e7 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K)) &&
 decide (e.map B.tt).Nodup &&
 e.all (C0 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(e.map B.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def b3 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=r5 M target (List.range i1)
 Nat.beq (Nat.land M a3) M &&
 Nat.beq target (Nat.land e7 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (e5 lanes.length) &&
 Nat.beq binit (j6 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e7 p.1) 0&&!Nat.beq (Nat.land e7 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K))
theorem Hi (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (e:List B)
  (A:List ℕ) :
  u6 M target ngoal m60 guard binit K lanes e A =
   (b3 M target ngoal m60 guard binit K lanes &&
   decide (e.map B.tt).Nodup &&
   e.all (C0 M (r5 M target (List.range i1)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(e.map B.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem Y4:∀ (xs e:List ℕ) (y:ℕ),y ∈ r3 xs e<->y ∈ xs\/y ∈ e:=by
 intro xs
 induction xs with
 | nil=>intro e y;simp [r3]
 | cons x xs ih =>
  intro e y
  by_cases hc:e.contains x=true
  . have hx:x ∈ e:=List.contains_iff_mem.mp hc
    rw [r3,if_pos hc,ih,List.mem_cons];constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [r3,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Hj:∀ (xs e:List ℕ),e.Nodup->(r3 xs e).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro e h;rw [r3];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro e h
  by_cases hc:e.contains x=true
  . rw [r3,if_pos hc];exact ih e h
  . rw [r3,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Pt (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(C6 pairs lanes w).tt=w:=rfl
theorem Md (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (C6 pairs lanes)).map B.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Pt]
theorem Z1 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (j9 M target lanes A).map B.tt =
   r3 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Md _ _ _
theorem Ks {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  C0 M pairs lanes (C6 pairs lanes y)=true:=by
 unfold C0 C6;simp only [hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem Y8 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:B}
  (hw:w ∈ j9 M target lanes A) :
  ∃ x ∈ A,w=C6 (r5 M target (List.range i1)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [j9,List.mem_map] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Y4 _ [] y).mp hy;simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem P1 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:b3 M target ngoal m60 guard binit K lanes=true) :
  u6 M target ngoal m60 guard binit K lanes (j9 M target lanes A) A=true:=by
 rw [Hi,h,Bool.true_and];simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Z1];exact Hj _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=Y8 hw;exact Ks (by rw [g3,g3,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((j9 M target lanes A).map B.tt).contains (Nat.land x M))=true
   rw [Z1]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr;apply (Y4 _ _ _).mpr;left;simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=Y8 hw;exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem F {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Mk ha hl
theorem Fs {M k1 k2:ℕ} {A:List ℕ} (e:k1 ≤ k2)
  (h:V M A k2):V M A k1 :=
 fun hb=>h (A7 hb e (le_refl 1))
theorem Gp {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:Y M A K req'):Y M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp e r hr))) hpor
theorem Fn {M M' K:ℕ} {A:List ℕ}
  (e:Nat.beq (Nat.land M' M) M'=true)
  (j:!Nat.beq (Nat.land e7 M') 0=true)
  (i:!Nat.beq (Nat.land e7 M') M'=true)
  (h:V M' A K):V M A K:=by
 have hsub':M'&&&M=M':=by simpa [g3] using Nat.beq_eq.mp e
 have ht0':e7&&&M'≠0:=by
  intro he;simp [g3,he] at j
 have ht1':e7&&&M'≠M':=by
  intro he;simp [g3,he] at i
 intro hb;obtain ⟨zs,hle,S,hS,l⟩:=O3 hb;have f:(e7&&&M)&&&M'=e7&&&M':=by
  rw [Nat.and_assoc,Nat.and_comm M M',hsub']
 obtain ⟨m,hm,hb'⟩:=N3 hsub' (f ▸ ht0') (f ▸ ht1') zs 1 S (j1 M' A) l (by
  intro w hw;have hwa:=hS hw;simp only [j1,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hwa;obtain ⟨⟨a,ha,rfl⟩,_,_⟩:=hwa;have k:(a&&&M)&&&M'=a&&&M':=by rw [Nat.and_assoc,Nat.and_comm M M',hsub']
  rw [k]
  by_cases h0:a&&&M'=0
  . exact Or.inl h0
  . by_cases h1:a&&&M'=M'
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩),h0,h1⟩)))
 exact h (A7 (f ▸ hb') (by omega) (le_refl 1))
theorem q6 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:V M A K) :
  Y M A K req:=by
 intro zs S f hS _ e;exact h (A6 (A7 (V4 (m0 e)) f (le_refl 1)) hS)
theorem Y3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List B}
  {A req:List ℕ}
  (ag:u6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (am:∀ l ∈ inpw.sublists.filter (fun l=>F9 M req l&&t9 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length ≤ K->¬ l6 (d7 M) (f0 M) target 1 0 zs (l.map B.tt).toFinset) :
  Y M A K req:=by
 unfold u6 at ag;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,g3,p9,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at ag
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a2,i⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=ag
 have be:target≠0:=fun he=>by simp [he] at ht0_b
 have bd:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=r5 M target (List.range i1)
 have k:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=P6 M target (List.range i1)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ j0 (d7 p.1) (f0 p.1) (target&&&p.1) (p.2 - 1) 1 (j1 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨a1,aw⟩,htp1⟩,au⟩,_⟩:=hL_chk p hp;have t:target&&&p.1=e7&&&p.1:=by
   rw [i,Nat.and_assoc,Nat.and_comm M p.1,a1]
  refine ⟨a1,?_,?_,au,?_⟩
  . rw [t];intro he;simp [he] at aw
  . rw [t];intro he;simp [he] at htp1
  . rw [t];exact hL p hp
 have m:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S j al ax y;rw [← i] at y
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have aj:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist;have v:(l.map B.tt).Nodup:=by
  have aq:(l.map B.tt).Sublist (inpw.map B.tt):=List.Sublist.map B.tt List.filter_sublist;exact hnd_inpw.sublist aq
 have f:∀ w ∈ l,c6 M pairs lanes w:=fun w hw =>
  J3 (hwf_inpw w (List.mem_filter.mp hw).1)
 have af:(l.map B.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,bb⟩,rfl⟩;exact bb
  . intro b0
    have hx_av:=al b0;simp only [j1,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,z,rfl⟩,b2,b1⟩
    rcases hcov_inpw u z with (h0 | h1) | o
    . exact absurd h0 b2
    . exact absurd h1 b1
    . obtain ⟨w,ao,ae⟩:=List.mem_map.mp o
      exact ⟨w,⟨ao,ae.symm ▸ b0⟩,ae⟩
 have hpor':l6 (d7 M) (f0 M) target 1 0 zs (l.map B.tt).toFinset:=af ▸ y;have htr':=m0 hpor';have ad:l.length ≤ K+1:=by
  have:=m5 htr'
  rw [List.toFinset_card_of_nodup v,List.length_map] at this;omega
 have hbi:=I5 K lanes (by omega)
  (fun p hp=>⟨(m p hp).1,by have:=(m p hp).2;omega⟩)
 have hsc:=E9 f (by omega)
 have hsub_bi:=j8 lanes.length (j6 K lanes) (e6 l) hbi.1 hsc.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=m _ o
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have ak:o9 (fun M'=>j1 M' A) lanes K 1 (binit - e6 l) l:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=s _ o;have hlb:=m _ o;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,j1 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;have ab:w ∈ inpw:=(List.mem_filter.mp hw).1;obtain ⟨u,z,ap⟩:=List.mem_map.mp (hsub_inpw w ab);have ba:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← ap,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [ba]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have ar:(binit - e6 l)&&&guard=guard:=by
  rw [hguard];exact A5 (avM_fn:=fun M'=>j1 M' A) s v f ak htr' j
 have bl:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=A4 k f htr';rw [hl,x4] at h1;have ai:0 < pairs.length:=by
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
         rw [Nat.testBit_land,w8] at this;simp [hb'] at this;exact this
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
         rw [Nat.testBit_land,w8] at this;simp [hb'] at this;exact this
        rw [i,Nat.testBit_land,aa,Bool.and_false]
     obtain ⟨p,au,bj,bi⟩:=ay;obtain ⟨q,bh,bg,bf⟩:=az;have o:(p,q) ∈ pairs:=by
      simp only [pairs,O5,E7,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨au,bj,bi⟩,q,⟨bh,bg,bf⟩,rfl⟩
     exact List.length_pos_of_mem o
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt ai) (by decide)
    omega
  . rfl
 have bk:t9 m60 guard binit K l=true:=by
  unfold t9;simp only [bl,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,g3];refine ⟨⟨⟨ad,ar⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact A4 k f htr'
    . simp only [Bool.not_true];exact y8 k v f htr' j (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact N7 k v f htr' j h
    . rfl
 have ah:F9 M req l=true:=by
  simp only [F9,List.all_eq_true,g3,List.contains_iff_mem];intro r hr;have hrS:=ax r hr;rw [← af] at hrS;exact List.mem_toFinset.mp hrS
 have ac:l ∈ inpw.sublists.filter (fun l=>F9 M req l&&t9 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨aj,by simp [ah,bk]⟩
 exact am l ac zs j hpor'
theorem Fz {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List B}
  {A:List ℕ}
  (ae:u6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (ac:t9 m60 guard binit K inpw=true ->
   !i4 M target ngoal m60 guard K true 0 (Nat.sub binit (e6 inpw)) inpw=true) :
  Y M A K A:=by
 unfold u6 at ae;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,g3,p9,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at ae
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a2,k⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=ae
 have aw:target≠0:=fun he=>by simp [he] at ht0_b
 have av:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=r5 M target (List.range i1)
 have i:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=P6 M target (List.range i1)
 have j:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ j0 (d7 p.1) (f0 p.1) (target&&&p.1) (p.2 - 1) 1 (j1 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z,ao⟩,htp1⟩,am⟩,_⟩:=hL_chk p hp;have t:target&&&p.1=e7&&&p.1:=by
   rw [k,Nat.and_assoc,Nat.and_comm M p.1,z]
  refine ⟨z,?_,?_,am,?_⟩
  . rw [t];intro he;simp [he] at ao
  . rw [t];intro he;simp [he] at htp1
  . rw [t];exact hL p hp
 have o:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S m ag ap v;rw [← k] at v
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have ak:l=inpw:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,s,y⟩:=List.mem_map.mp (hsub_inpw w hw);have hru:=ap u s;rw [y] at hru;exact decide_eq_true hru
 have f:∀ w ∈ inpw,c6 M pairs lanes w:=fun w hw=>J3 (hwf_inpw w hw);have aj:(inpw.map B.tt).toFinset=S:=by
  rw [← ak]
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,b0⟩,rfl⟩;exact b0
  . intro au
    have hx_av:=ag au;simp only [j1,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,s,rfl⟩,ay,ax⟩
    rcases hcov_inpw u s with (h0 | h1) | r
    . exact absurd h0 ay
    . exact absurd h1 ax
    . obtain ⟨w,ai,ad⟩:=List.mem_map.mp r
      exact ⟨w,⟨ai,ad.symm ▸ au⟩,ad⟩
 have hpor':l6 (d7 M) (f0 M) target 1 0 zs (inpw.map B.tt).toFinset:=aj ▸ v;have htr':=m0 hpor';have ab:inpw.length ≤ K+1:=by
  have:=m5 htr'
  rw [List.toFinset_card_of_nodup hnd_inpw,List.length_map] at this;omega
 have hbi:=I5 K lanes (by omega)
  (fun p hp=>⟨(o p hp).1,by have:=(o p hp).2;omega⟩)
 have hsc:=E9 f (by omega)
 have hsub_bi:=j8 lanes.length (j6 K lanes) (e6 inpw) hbi.1 hsc.1 (fun idx e=>by
  have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=o _ r
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have a1:o9 (fun M'=>j1 M' A) lanes K 1 (binit - e6 inpw) inpw:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=j _ r;have hlb:=o _ r;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,j1 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;obtain ⟨u,s,y⟩:=List.mem_map.mp (hsub_inpw w hw);have az:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← y,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [az]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,s,rfl⟩),h0,h1⟩))
 have al:(binit - e6 inpw)&&&guard=guard:=by
  rw [hguard];exact A5 (avM_fn:=fun M'=>j1 M' A) j hnd_inpw f a1 htr' m
 have bf:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=A4 i f htr';rw [hl,x4] at h1;have af:0 < pairs.length:=by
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
         rw [Nat.testBit_land,w8] at this;simp [hb'] at this;exact this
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
         rw [Nat.testBit_land,w8] at this;simp [hb'] at this;exact this
        rw [k,Nat.testBit_land,aa,Bool.and_false]
     obtain ⟨p,am,bd,bc⟩:=aq;obtain ⟨q,bb,ba,b2⟩:=ar;have r:(p,q) ∈ pairs:=by
      simp only [pairs,O5,E7,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨am,bd,bc⟩,q,⟨bb,ba,b2⟩,rfl⟩
     exact List.length_pos_of_mem r
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt af) (by decide)
    omega
  . rfl
 have be:t9 m60 guard binit K inpw=true:=by
  unfold t9;simp only [bf,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,g3];refine ⟨⟨⟨ab,al⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq inpw.length (K+1)
    . simp only [Bool.not_false];exact A4 i f htr'
    . simp only [Bool.not_true];exact y8 i hnd_inpw f htr' m (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact N7 i hnd_inpw f htr' m h
    . rfl
 have h1:=X5 (avM_fn:=fun M'=>j1 M' A) aw av i j K true 0
  (binit - e6 inpw) zs inpw hnd_inpw f a1 hpor' m
 rw [← hngoal,← hm60,← hguard] at h1;have h2:=ac be;change !i4 M target ngoal m60 guard K true 0 (binit - e6 inpw) inpw=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem Fr {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (f:b3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (e:([⟨0,Nat.sub binit (e6 (j9 M target lanes A)),j9 M target lanes A⟩]:List g6).all
   (fun s=>!i4 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K A :=
 Fz (P1 f) hL (fun _=>by simpa using e)
theorem Gc {K m:ℕ}
  (f:N.all (fun x=>(Nat.land x a3==x)&&(x != 0)&&(x != a3))=true)
  (h:Y a3 (E m) K (E m)) (zs:List ℕ) (hk:zs.length ≤ K) :
  ¬ l6 (d7 a3) (f0 a3) e7 1 0 zs (E m).toFinset:=by
 have e {x:ℕ} (hx:x ∈ E m):x&&&a3=x/\x≠0/\x≠a3:=by
  have hp:=List.all_eq_true.mp f x (I9 N m x hx);simpa [Bool.and_eq_true,g3,and_assoc] using hp
 have ht:e7&&&a3=e7:=D8.2.2;rw [← ht];apply h zs (E m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx;have hp:=e hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(e hx).1];exact List.mem_toFinset.mpr hx
theorem a8 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':V M A' k):V M A k:=Gg h h'
theorem a9 (am:ℕ) {M k:ℕ} (h:c9 M k):V M (E am) k:=Fm am h
theorem bK {M k1 k2:ℕ} {A:List ℕ} (e:k1 ≤ k2) (h:V M A k2):V M A k1:=Fs e h
theorem d8 {M k:ℕ} (h:c9 M k):V M N k:=h
theorem f3 {M k:ℕ} (h:V M N k):c9 M k:=h
theorem k6 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:Y M A' K req) (h2:Y M A K (w::req)):Y M A K req:=s6 w hA h1 h2
theorem k5 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:Y M A K req'):Y M A K req:=Gp e h
theorem So {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:V M A K):Y M A K req:=q6 req h
theorem y6 {M K:ℕ} {A:List ℕ} (h:Y M A K []):V M A K:=H7 h
theorem n9 {a b:Bool} (h:(a&&b)=true):a=true:=(Bool.and_eq_true a b ▸ h).1
theorem m7 {a b:Bool} (h:(a&&b)=true):b=true:=(Bool.and_eq_true a b ▸ h).2
theorem J {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=n9 (n9 (n9 h))
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=m7 (n9 (n9 h))
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=m7 (n9 h)
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=m7 h
def K0 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>Nat.land a M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
lemma V2 {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ K0 M A<->x ∈ j1 M A:=by
 simp only [K0,j1,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,g3]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def a5 (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::a5 (n/4096)
def Z (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (k7 xs M) M' &&
 Nat.beq (k7 xs (Nat.land e7 M)) (Nat.land e7 M') &&
 (K0 M A).all (fun x=>(K0 M' A').contains (k7 xs x))
theorem a7 {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:Z xs M M' A A'=true)
  (h:V M' A' k):V M A k:=by
 unfold Z at e;simp only [Bool.and_eq_true,Nat.beq_eq,g3,List.all_eq_true,List.contains_iff_mem] at e;obtain ⟨⟨hM,hT⟩,h12⟩:=e;intro hb;have hb':=Fy xs M (e7&&&M) k 1 (j1 M A) hb;rw [hM,hT] at hb';apply h;apply A6 hb';intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact V2.mp (h12 x (V2.mpr hx))
lemma O9:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(x6 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [List.nodup_cons] at e;unfold x6;split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun f=>e.1 (I9 xs (m/2) x f),O9 xs (m/2) e.2⟩
  . exact O9 xs (m/2) e.2
def d9 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 Nat.beq (Nat.land M_sub a3) M_sub &&
 !Nat.beq (Nat.land e7 M_sub) 0 &&
 !Nat.beq (Nat.land e7 M_sub) M_sub &&
 Nat.ble K ((A.filter (fun u=>e8 M_sub u)).length+K_sub)
theorem e3 {M_sub K_sub K m:ℕ}
  (r:N.all (fun x=>(Nat.land x a3==x)&&(x != 0)&&(x != a3))=true)
  (a2:N.Nodup)
  (e:d9 M_sub K_sub K (E m)=true)
  (hL:V M_sub (E m) K_sub) :
  Y a3 (E m) K (E m):=by
 unfold d9 at e;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,g3] at e;obtain ⟨⟨⟨n,q⟩,ht1_b⟩,hlen_ge⟩:=e;have a1:e7&&&M_sub≠0:=fun h=>by simp [h] at q
 have z:e7&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:e7&&&a3=e7:=D8.2.2;have j {x:ℕ} (hx:x ∈ E m):x&&&a3=x/\x≠0/\x≠a3:=by
  have hp:=List.all_eq_true.mp r x (I9 N m x hx);simpa [Bool.and_eq_true,g3,and_assoc] using hp
 intro zs S hzs_le l y o;rw [ht] at o;have v:S=(E m).toFinset:=by
  ext x
  constructor
  . intro hx
    have hav:=l hx;simp only [j1,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hav
    rcases hav with ⟨⟨u,hu,rfl⟩,_,_⟩
    rw [(j hu).1];exact List.mem_toFinset.mpr hu
  . intro hx
    have hu:=List.mem_toFinset.mp hx;have hr:=y x hu
    rwa [(j hu).1] at hr
 subst v;have htr:=m0 o;have k:∀ t ∈ (E m).toFinset,i6 M_sub (j1 M_sub (E m)) (t&&&M_sub):=by
  intro t p;have hu:=List.mem_toFinset.mp p
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,aa⟩:=N3 n a1 z zs 1 (E m).toFinset (j1 M_sub (E m)) htr k;have s:(E m).Nodup:=O9 N m a2;have i:((E m).toFinset.filter (fun w=>e8 M_sub w=true)) =
   ((E m).filter (fun w=>e8 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((E m).toFinset.filter (fun w=>e8 M_sub w=true)).card =
   ((E m).filter (fun w=>e8 M_sub w)).length:=by
  rw [i,List.toFinset_card_of_nodup (s.filter _)]
 have f:mc ≤ K_sub:=by omega
 exact hL (A7 aa f (le_refl 1))
def A8 (f e K:ℕ) (h:List ℕ) (M:ℕ) :
  List B->List ℕ->ℕ->ℕ->ℕ->List B->List g6
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List g6) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List g6) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (p0 f l) (Nat.beq len K))
       (Nat.beq (a6 false l) f)
       (Nat.beq len (K+1))))
    (!acc.isEmpty&&Nat.beq cut1 f)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List g6) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List g6)
       (Bool.rec (motive:=fun _=>List g6) []
        (A8 f e K h M ws sufsTl len pz cut1 acc)
        (Nat.beq (Nat.lor cut1 suf) f))
       []
       (h.any (fun r=>Nat.beq (Nat.land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List g6) []
       (H6 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List g6) []
         (H6 (Nat.lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List g6) []
           (A8 f e K h M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (Nat.beq (Nat.lor cut1' suf) f))
         (Nat.beq (Nat.land pz' e) e))
       (Nat.ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def p3 (j f h K:ℕ) (i:List ℕ) (M:ℕ) (e:List B):List g6 :=
 A8 j f K i M e (C3 true e) 0 h 0 []
lemma Kq (l1 l2:List B):e6 (l1++l2)=e6 l1+e6 l2:=by
 induction l1 with
 | nil=>simp [e6]
 | cons w ws ih=>change w.c+e6 (ws++l2)=(w.c+e6 ws)+e6 l2;omega
lemma Mh {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:B}
  (hw:c6 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,q3,q2];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma N4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List B} (e:∀ w ∈ ws,c6 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r) :
  (a6 d ws).testBit r=false:=by
 rw [k0];simp only [List.any_eq_false];intro w hw;have h1:=Mh (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(e w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma V5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List B} (f:∀ w ∈ ws,c6 M pairs lanes w) (h:a6 false ws=2^pairs.length - 1) :
  a6 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,k0,List.any_eq_true] at hf;obtain ⟨w,hw,e⟩:=hf;rw [k0,List.any_eq_true];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,Nat.testBit_land,Bool.and_eq_true] at e
   exact e.2
 . have i:pairs.length ≤ r:=by omega
   rw [N4 f r i,Nat.testBit_two_pow_sub_one];simp [hr]
lemma V0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List B} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,c6 M pairs lanes w) (f:∀ w ∈ ws,c6 M pairs lanes w)
  (e:a6 true (l1++l2)=2^pairs.length - 1) :
  Nat.lor (a6 true l1) (a6 true ws)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;change ((a6 true l1)|||(a6 true ws)).testBit r=_;rw [Nat.testBit_lor]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,w7,Nat.testBit_lor,Bool.or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [k0,List.any_eq_true] at h2
     obtain ⟨w,hw,l⟩:=h2;have k:(a6 true ws).testBit r=true:=by
      rw [k0,List.any_eq_true];exact ⟨w,i.subset hw,l⟩
     rw [k,Bool.or_true]
 . have j:pairs.length ≤ r:=by omega
   rw [N4 h r j,N4 f r j,Nat.testBit_two_pow_sub_one];simp [hr]
lemma Gl {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K ≤ 15) (f:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K)
  {p q:List B} (h:∀ w ∈ p,c6 M pairs lanes w) (j:∀ w ∈ q,c6 M pairs lanes w)
  (l:(p++q).length ≤ K+1)
  (hg:(j6 K lanes - e6 (p++q))&&&e5 lanes.length=e5 lanes.length) :
  (j6 K lanes - e6 p)&&&e5 lanes.length=e5 lanes.length:=by
 have hbi:=I5 K lanes (by omega)
  (fun r hr=>⟨(f r hr).1,by have:=(f r hr).2;omega⟩)
 have i:∀ w ∈ p++q,c6 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact h w hp
  . exact j w hq
 have hsc_pq:=E9 i (by omega)
 have hsc_p:=E9 h (by simp at l;omega)
 have hsub_pq:=j8 lanes.length (j6 K lanes) (e6 (p++q)) hbi.1 hsc_pq.1 (fun idx e=>by
  have k:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ k
  rw [hbi.2 idx e,(hsc_pq.2 idx e).1];have:=(hsc_pq.2 idx e).2;omega)
 have hsub_p:=j8 lanes.length (j6 K lanes) (e6 p) hbi.1 hsc_p.1 (fun idx e=>by
  have k:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ k
  rw [hbi.2 idx e,(hsc_p.2 idx e).1];have:=(hsc_p.2 idx e).2;simp at l;omega)
 rw [q8 lanes.length _ hsub_pq.1] at hg;rw [q8 lanes.length _ hsub_p.1];intro idx e;have h1:=hg idx e;rw [hsub_pq.2 idx e,(hsc_pq.2 idx e).1] at h1;rw [hsub_p.2 idx e,(hsc_p.2 idx e).1];have hle_sl:g1 p idx ≤ g1 (p++q) idx:=by
  clear h1 hsub_pq hsub_p hsc_pq hsc_p hbi hg i h j l
  induction p with
  | nil=>simp [g1]
  | cons w ws ih=>simp only [List.cons_append,g1];exact Nat.add_le_add_left ih _
 omega
lemma V1 {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {ao:List ℕ}
  (aq:K ≤ 15) (ag:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K) :
  ∀ (ws acc l2:List B),
   l2.Sublist ws ->
   ((acc.reverse++ws).map B.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,c6 M pairs lanes w) ->
   F9 M ao (acc.reverse++l2)=true ->
   t9 (2^pairs.length - 1) (e5 lanes.length) (j6 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,j6 K lanes - e6 (acc.reverse++l2),acc.reverse++l2⟩:g6) ∈
    A8 (2^pairs.length - 1) (e5 lanes.length) K ao M ws (C3 true ws)
     acc.length (j6 K lanes - e6 acc.reverse) (a6 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 e _ n _ z
  cases e
  simp only [List.append_nil] at n z ⊢;unfold t9 at z;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,g3] at z;obtain ⟨⟨⟨⟨au,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=z;have v:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at au
   | cons _ _=>rfl
  have an:a6 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact V5 n hnc
  unfold A8;have af:(!acc.isEmpty&&Nat.beq (a6 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [v,an]
  have ae:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (p0 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
    (Nat.beq (a6 false acc.reverse) (2^pairs.length - 1))
    (Nat.beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [c8,Bool.false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [c8,↓reduceIte]
       have ap:acc.length=K:=Nat.beq_eq.mp h2;simp [ap] at hdj;exact hdj
   . simp only [c8,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [af];change (⟨0,j6 K lanes - e6 acc.reverse,acc.reverse⟩:g6) ∈
   Bool.rec (motive:=fun _=>List g6) [] [⟨0,j6 K lanes - e6 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (p0 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
     (Nat.beq (a6 false acc.reverse) (2^pairs.length - 1))
     (Nat.beq acc.length (K+1)))
  rw [ae];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 e a1 n a2 z;have f:∀ x ∈ acc.reverse,c6 M pairs lanes x:=fun x hx=>n x (List.mem_append_left _ hx);have ai:c6 M pairs lanes w:=n w (List.mem_append_right _ (List.mem_cons_self))
  have i:∀ x ∈ ws,c6 M pairs lanes x:=fun x hx=>n x (List.mem_append_right _ (List.mem_cons_of_mem _ hx));have aj:∀ x ∈ acc.reverse++l2,c6 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact f x ha
   . exact n x (List.mem_append_right _ (e.subset hl))
  have hok_u:=z;unfold t9 at hok_u;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,g3] at hok_u;have h:a6 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact V5 aj hnc
  rw [Ko true (w::ws)];unfold A8;simp only [List.mem_append]
  cases e with
  | cons _ hsub' =>
   left;have q:ao.any (fun r=>Nat.beq (Nat.land r M) w.tt)=false:=by
    cases hr_any:ao.any (fun r=>Nat.beq (Nat.land r M) w.tt)
    . rfl
    . exfalso
      obtain ⟨r,ak,al⟩:=List.any_eq_true.mp hr_any;have hreq_all:=List.all_eq_true.mp a2 r ak;rw [List.contains_iff_mem] at hreq_all;have aa:Nat.land r M=w.tt:=Nat.beq_eq.mp al;rw [aa] at hreq_all
      rw [List.map_append,List.nodup_append] at a1;obtain ⟨hnd1,ah,am⟩:=a1;rw [List.map_cons,List.nodup_cons] at ah;rw [List.map_append,List.mem_append] at hreq_all
      rcases hreq_all with u | y
      . exact am w.tt u w.tt (List.mem_cons_self) rfl
      . exact ah.1 ((List.Sublist.map B.tt hsub').subset y)
   have j:Nat.lor (a6 true acc.reverse) (a6 true ws)=2^pairs.length - 1 :=
    V0 hsub' f i h
   simp only [q,j,Nat.beq_refl,c8,Bool.false_eq_true,↓reduceIte];have hnd':((acc.reverse++ws).map B.tt).Nodup:=by
    have o:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact a1.sublist (o.map B.tt)
   have hwf':∀ x ∈ acc.reverse++ws,c6 M pairs lanes x:=fun x hx=>by
    rcases List.mem_append.mp hx with ha | ar
    . exact f x ha
    . exact i x ar
   exact ih acc l2 hsub' hnd' hwf' a2 z
  | cons_cons _ hsub' =>
   rename_i l2';right;have m:Nat.ble (Nat.succ acc.length) (K+1)=true:=by
    apply Nat.ble_eq.mpr;have hl:=hok_u.1.1.1.2;simp only [List.length_append,List.length_reverse,List.length_cons] at hl;omega
   have l:(w::acc).reverse++l2'=acc.reverse++(w::l2'):=by simp
   have ac:e6 (w::acc).reverse=e6 acc.reverse+w.c:=by
    rw [List.reverse_cons,Kq];change e6 acc.reverse+(w.c+0)=_;omega
   have ad:Nat.sub (j6 K lanes - e6 acc.reverse) w.c =
     j6 K lanes - e6 (w::acc).reverse:=by
    rw [ac];exact Nat.sub_sub _ _ _
   have k:∀ x ∈ (w::acc).reverse,c6 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact f x ha
    . exact ai
   have hwf_l2':∀ x ∈ l2',c6 M pairs lanes x:=fun x hx=>i x (hsub'.subset hx);have s:(j6 K lanes - e6 (w::acc).reverse)&&&e5 lanes.length =
     e5 lanes.length:=by
    apply Gl aq ag k hwf_l2'
    . rw [l];exact hok_u.1.1.1.2
    . rw [l];exact hok_u.1.1.2
   have t:Nat.lor (a6 true acc.reverse) w.s1=a6 true (w::acc).reverse:=by
    rw [List.reverse_cons,w7];change (a6 true acc.reverse)|||w.s1=(a6 true acc.reverse)|||(w.s1|||0);simp
   have j:Nat.lor (a6 true (w::acc).reverse) (a6 true ws)=2^pairs.length - 1:=by
    apply V0 hsub' k i;rw [l];exact h
   simp only [m,c8,↓reduceIte,x9,ad,g3,s,Nat.beq_refl,t,j];have hnd':(((w::acc).reverse++ws).map B.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using a1
   have hwf':∀ x ∈ (w::acc).reverse++ws,c6 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using n
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [l];exact a2) (by rw [l];exact z)
   simpa [l] using hres
theorem He {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List B}
  {A req:List ℕ}
  (t:u6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (ab:(p3 m60 guard binit K req M inpw).all
   (fun s=>!i4 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K req:=by
 have hchk0:=t;unfold u6 at t;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,g3,p9,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at t
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ae⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,k⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=t
 have ak:target≠0:=fun he=>by simp [he] at ht0_b
 have aj:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=r5 M target (List.range i1)
 have a2:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=P6 M target (List.range i1)
 have i:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ j0 (d7 p.1) (f0 p.1) (target&&&p.1) (p.2 - 1) 1 (j1 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨o,ag⟩,htp1⟩,al⟩,_⟩:=k p hp;have j:target&&&p.1=e7&&&p.1:=by
   rw [ae,Nat.and_assoc,Nat.and_comm M p.1,o]
  refine ⟨o,?_,?_,al,?_⟩
  . rw [j];intro he;simp [he] at ag
  . rw [j];intro he;simp [he] at htp1
  . rw [j];exact hL p hp
 have f:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=fun p hp=>⟨(k p hp).1.2,(k p hp).2⟩;have n:∀ w ∈ inpw,c6 M pairs lanes w:=fun w hw=>J3 (hwf_inpw w hw);apply Y3 hchk0 hL;intro l hl zs z hpor';obtain ⟨m,v⟩:=List.mem_filter.mp hl
 have h:l.Sublist inpw:=List.mem_sublists.mp m;obtain ⟨a1,af⟩:=Bool.and_eq_true _ _ ▸ v;have q:(⟨0,binit - e6 l,l⟩:g6) ∈ p3 m60 guard binit K req M inpw:=by
  unfold p3;rw [hm60,hguard,hbinit];have h1:=V1 hK15 f inpw [] l h
   (by simpa using hnd_inpw) (by simpa using n)
   (by simpa using a1) (by simpa [hm60,hguard,hbinit] using af)
  simpa [e6,a6] using h1
 have x:∀ w ∈ l,c6 M pairs lanes w:=fun w hw=>n w (h.subset hw);have y:(l.map B.tt).Nodup:=hnd_inpw.sublist (h.map B.tt);have htr':=m0 hpor';have hcard_l:l.length ≤ K+1:=by
  have:=m5 htr'
  rw [List.toFinset_card_of_nodup y,List.length_map] at this;omega
 have hbi:=I5 K lanes (by omega)
  (fun p hp=>⟨(f p hp).1,by have:=(f p hp).2;omega⟩)
 have hsc:=E9 x (by omega)
 have hsub_bi:=j8 lanes.length (j6 K lanes) (e6 l) hbi.1 hsc.1 (fun idx e=>by
  have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ r
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have aa:o9 (fun M'=>j1 M' A) lanes K 1 (binit - e6 l) l:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=i _ r;have hlb:=f _ r;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,j1 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;obtain ⟨u,ac,ad⟩:=List.mem_map.mp (hsub_inpw w (h.subset hw));have ah:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← ad,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [ah]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,ac,rfl⟩),h0,h1⟩))
 have h1:=X5 (avM_fn:=fun M'=>j1 M' A) ak aj a2 i K true 0
  (binit - e6 l) zs l y x aa hpor' z
 rw [← hngoal,← hm60,← hguard] at h1;have h2:=List.all_eq_true.mp ab ⟨0,binit - e6 l,l⟩ q;change !i4 M target ngoal m60 guard K true 0 (binit - e6 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem i5 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (f:b3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (e:(p3 m60 guard binit K req M (j9 M target lanes A)).all
   (fun s=>!i4 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K req :=
 He (P1 f) hL e
theorem f8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (f:b3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (e:(p3 m60 guard binit K [] M (j9 M target lanes A)).all
   (fun s=>!i4 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  V M A K :=
 H7 (i5 f hL e)
theorem o5 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (f:b3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,c9 p.1 (p.2 - 1))
  (e:(p3 m60 guard binit K [] M (j9 M target lanes N)).all
   (fun s=>!i4 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  c9 M K :=
 X3 (f8 f (fun p hp=>Gq (hL p hp)) e)
theorem V3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {e:List B}
  (hI:e=j9 M target lanes A)
  (h:b3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (f:([⟨0,Nat.sub binit (e6 e),e⟩]:List g6).all
   (fun s=>!i4 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K A:=by
 subst hI;exact Fr h hL f
theorem X0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {f:List B}
  (hI:f=j9 M target lanes A)
  (h:b3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (e:(p3 m60 guard binit K [] M f).all
   (fun s=>!i4 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  V M A K:=by
 subst hI;exact f8 h hL e
noncomputable abbrev C2 (cell target ngoal m60 guard k:ℕ) (s:g6):Bool :=
 !i4 cell target ngoal m60 guard k true s.ls s.pz s.ws
noncomputable abbrev F7 (cell target ngoal m60 guard k:ℕ) (q:Bool×g6):Bool :=
 !i4 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
noncomputable abbrev b8 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (p3 M60 GD BI K req M (j9 M T L A)).all (C2 M T NG M60 GD K)
theorem If {K m60 ngoal:ℕ} {n:List ℕ}
  (v:b3 a3 e7 ngoal m60 0 0 K []=true)
  (q:N.all (fun x=>(Nat.land x a3==x)&&(x != 0)&&(x != a3))=true)
  (u:(p3 m60 0 0 K [] a3 (j9 a3 e7 [] N)).all
   (fun s=>n.any (fun m=>s.ws.map B.tt==E m))=true)
  (t:∀ m ∈ n,Y a3 (E m) K (E m)) :
  c9 a3 K:=by
 have hchkA:=P1 (A:=N) v;have hchk0:=hchkA;unfold u6 at hchkA;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,g3,p9,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=r5 a3 e7 (List.range i1)
 have j:∀ w ∈ j9 a3 e7 [] N,c6 a3 pairs [] w :=
  fun w hw=>J3 (hwf_inpw w hw)
 apply X3;apply H7;apply Y3 hchk0 b7;intro l hl zs hz hp;obtain ⟨f,k⟩:=List.mem_filter.mp hl;have p:l.Sublist (j9 a3 e7 [] N):=List.mem_sublists.mp f;obtain ⟨o,r⟩:=Bool.and_eq_true _ _ ▸ k;have i:(⟨0,0 - e6 l,l⟩:g6) ∈
   p3 m60 0 0 K [] a3 (j9 a3 e7 [] N):=by
  unfold p3;have h1:=V1 (lanes:=[]) hK15 (fun _ h=>by cases h)
   (j9 a3 e7 [] N) [] l p
   (by simpa using hnd_inpw) (by simpa using j)
   (by simpa using o) (by simpa [hm60,e5,j6] using r)
  rw [hm60];simpa [e6,a6,e5,j6] using h1
 have h:=List.all_eq_true.mp u ⟨0,0 - e6 l,l⟩ i;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Gc q (t m hm) zs hz hp
abbrev aF (x:ℕ):=Z (a5 x)
abbrev aN:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev bL:=0x820820820820820820820820820820820820820820820820
abbrev bQ:=51266911215
abbrev bR:=0x7fffffffffffffff
abbrev bS:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev bT:=49966498369
abbrev bU:=1056964608
abbrev bV:=1300412846
abbrev bW:=664694823
abbrev bX:=0xffffffffffffffffffffffff
abbrev bY:=11995710144
abbrev bZ:=0x20820820820820820820820
abbrev cA:=251720655
abbrev cB:=16515072
abbrev cC:=16357786575
abbrev cD:=2181570690
abbrev cE:=67645734912
abbrev cF:=0x2c01812021c32442857466076886496ca70b44c44d44f4508d27938147d58568976d871975b75c89e8df8a18e2
abbrev cG:=16357848015
abbrev cH:=117469191
abbrev cI:=8726282760
abbrev cJ:=0xfffffffffffffffffffffffff
abbrev cK:=7516221447
abbrev cL:=50343939
abbrev cM:=42540625959
abbrev cN:=41886314535
abbrev cO:=0xffffffffffffffff
abbrev cP:=596377635
abbrev cQ:=0x820820820820820
abbrev cR:=0x820820820820
abbrev cS:=119304199
abbrev cT:=0x89f71959340d287101
abbrev cU:=0x7fffffffffffff
abbrev cV:=0x7ffffffffffffffffffffffff
abbrev cW:=0x20820820820820820820
abbrev cX:=766955565
abbrev cY:=0x7ffffffff
abbrev cZ:=255652815
abbrev dh:=184550091
abbrev dm:=11811160779
abbrev dn:=572276737
abbrev dp:=218149262
abbrev dq:=0xfffffffffffffff
abbrev dr:=0x3803413023c34044453063473883c940a44b38c51269881e
abbrev ds:=0x8120760c68d64e6cf7107516126536946d571675769981f
abbrev dt:=630607909
abbrev du:=117440519
abbrev dv:=92418086
abbrev dw:=42540466215
abbrev dx:=16357848000
abbrev dy:=0x6406c16827037446056c670768874960a64b34c3cd40f4507d28538148958d679771875971b75c85e89f8e18e2
abbrev dz:=7518056455
abbrev dA:=1090785345
abbrev dB:=0x20820820
abbrev dC:=1863687
abbrev dD:=0xfffff
abbrev dE:=258048
abbrev dF:=37590138915
abbrev dG:=15065940545
abbrev dH:=0xfffffffff
abbrev dI:=7633633287
abbrev dJ:=4363141380
abbrev dK:=3221237763
abbrev dL:=647651328
abbrev dM:=596520995
abbrev dN:=7633661959
abbrev dO:=16106189775
abbrev dP:=13958697805
abbrev dQ:=1291891086
abbrev dR:=1291846030
abbrev dS:=11995709451
abbrev dT:=0x3803013423c34044453463873083c940a44b68c60d64e6cf71075151251369869981e81f
abbrev dU:=0x10110328728940d40f59359571971b89f8a1
abbrev dV:=630607872
abbrev dW:=630456357
abbrev dX:=234939264
abbrev dY:=0x20820820820820
abbrev dZ:=784001920
abbrev ea:=28679
abbrev eb:=15065956929
abbrev ec:=11811160768
abbrev ed:=117469632
abbrev ee:=0x3803413023c340444520651269881e
abbrev ef:=167772810
abbrev eg:=49085340480
abbrev eh:=33571393
abbrev ei:=31625054045
abbrev ej:=0x3803413c23034044453c634730838940a44b5125546986da81e860
abbrev ek:=0x1801c12022432842c5
abbrev el:=54093
abbrev em:=620908581
abbrev en:=540295169
abbrev eo:=226660396
abbrev ep:=100687878
abbrev er:=1166159910
abbrev es:=0x9e8a28a28a28a28a289e79e79a69238a39249249249249a6
abbrev et:=0x1802812021c32442c524728940d40f59359571971b89f8a1
abbrev eu:=0x41041040041041040041000001000040000041000000001
abbrev ev:=0x41041040000000001001040040040000040040040040000
abbrev ew:=0x41040001040001041040041000000000000000000040041
abbrev ex:=0x41000000000041000040041000001000000000041040041
abbrev ey:=0x40041041041040001001040040000000041040041000000
abbrev ez:=0x1041041041041041000001041041041000000000001041
abbrev eA:=0x1041041041041041000001001041001000000000001041
abbrev eB:=62415
abbrev eC:=42540625920
abbrev eD:=41374466049
abbrev eE:=40804040705
abbrev eF:=10770973248
abbrev eG:=0x820820820
abbrev eH:=0x3ffff
abbrev eI:=0x20820
abbrev eJ:=0x1000001001040041000000000000000001000000000
abbrev eK:=715655808
abbrev eL:=184595147
abbrev eM:=0x820820
abbrev eN:=0x41041040040041000000000001001001001000040
abbrev eO:=7635468295
abbrev eP:=1082273830
abbrev eQ:=0xffffffff
abbrev eR:=0x1000000001000041041000000041000000001000
abbrev eS:=67418997313
abbrev eT:=41886314496
abbrev eU:=39268122624
abbrev eV:=35442266112
abbrev eW:=11995710155
abbrev eX:=0x10128740d59371989f
abbrev eY:=755161965
abbrev eZ:=749912108
abbrev fa:=749912064
abbrev fb:=698781737
abbrev fc:=698613801
abbrev fd:=2884299
abbrev fe:=184549387
abbrev ff:=0xc11032472893cd40f5535956d971b85f8a1
abbrev fg:=0xc12473cd5536d985f
abbrev fh:=0x20820820820
abbrev fj:=7633662400
abbrev fk:=7516192775
abbrev fl:=3271557123
abbrev fm:=1300479422
abbrev fo:=83906565
abbrev fp:=83898374
abbrev fq:=37503553
abbrev fr:=3461133
abbrev fs:=0x60c08120768d51339981f6cf710751
abbrev ft:=0x2401c12021832842c53cc5526d885e
abbrev fu:=0x2400c63cc5526d885e1c12022842c5
abbrev fv:=732871403
abbrev fw:=647651366
abbrev fx:=357912597
abbrev fy:=238609280
abbrev fz:=184550080
abbrev fA:=117440960
abbrev fB:=100688256
abbrev fC:=62174527545
abbrev fD:=57811406144
abbrev fE:=42540628416
abbrev fF:=40358906176
abbrev fG:=22548665664
abbrev fH:=16357847055
abbrev fI:=16357786560
abbrev fJ:=15267324814
abbrev fK:=11995755200
abbrev fL:=1331205
abbrev fM:=7635496960
abbrev fN:=7516221888
abbrev fO:=3221237952
abbrev fP:=1224736896
abbrev fQ:=1073754118
abbrev fR:=0xe31fc63f888421e010082249
abbrev fS:=0xe007c00f800000f81c0e0000
abbrev fT:=0xe007c00f800000e010080000
abbrev fU:=0x9fffc80110108005ac200802
abbrev fV:=0x800008011010800250200802
abbrev fW:=0x800008011010800000200802
abbrev fX:=0x54faa0847b4bec4041186008
abbrev fY:=0x5402a08403480c40a1198030
abbrev fZ:=0x5402a08403480c4001180000
abbrev ga:=0x4400bfff8108040022e68010
abbrev gb:=0x440080000108040021188010
abbrev gc:=0x440080000108040020008010
abbrev gf:=0x3fa47f48c47e528201004440
abbrev gg:=0x22304460ff84631108859880
abbrev gh:=0x223044608004631108846680
abbrev gi:=0x223044608004631108840080
abbrev gj:=0x218e28e2
abbrev gk:=0x20a44148c402528502804580
abbrev gl:=0x20a44148c402528000004400
abbrev gm:=0x1fffc00000000007fc000000
abbrev gn:=0x1fffc00000000005ac000000
abbrev gp:=0x1f003e00007c0007038001c0
abbrev gq:=0x1f003e00007c000201000040
abbrev gr:=0x3180630088421180c062249
abbrev gu:=0x31806300884210000002249
abbrev gv:=0x289249249679e7924925967
abbrev gw:=0x248a69a59e39a69a2924921
abbrev gx:=0xf800007803e000e001e038
abbrev gy:=0xf800007803e00040006008
abbrev gz:=0x1041041040041041001041
abbrev gA:=0x1040040000001001040001
abbrev gB:=0x1040001001000000001041
abbrev gC:=0x1001040041041000041000
abbrev gD:=0x1001040041041000040000
abbrev gE:=0x1001001040001001000000
abbrev gF:=0x1000040001041041000001
abbrev gG:=0x1000001041041040000000
abbrev gH:=0x1000000001041040000000
abbrev gI:=732695275
abbrev gJ:=664535079
abbrev gK:=573309505
abbrev gL:=571211777
abbrev gM:=53261
abbrev gN:=494262109
abbrev gO:=234939278
abbrev gP:=201367950
abbrev gQ:=167813760
abbrev gR:=5591061
abbrev gS:=0x41001001000000001041
abbrev gT:=0x40000000040040000000
abbrev gU:=0x3fff8000000003fe0000
abbrev gV:=0x3fff8000000002e60000
abbrev gW:=0x248629658e4924861963
abbrev gX:=0x218629658e4924861963
abbrev gY:=0x208629658e4924861963
abbrev gZ:=0x1040041000000040040
abbrev hE:=0x1000040040000041000
abbrev hH:=0x1000001040040000040
abbrev hJ:=E 3967
abbrev hQ:=E 4094
abbrev hU:=E 4031
abbrev hV:=E 4091
abbrev hW:=E 4087
abbrev hX:=E 3959
abbrev hY:=E 3966
abbrev hZ:=E 4079
abbrev ia:=E 3951
abbrev ib:=E 2943
abbrev ic:=E 3965
abbrev ie:=E 3071
abbrev ig:=E 3963
abbrev ii:=E 4093
abbrev ij:=E 4063
abbrev ik:=E 4027
abbrev il:=E 4023
abbrev im:=E 3935
abbrev io:=E 3063
abbrev ip:=E 4030
abbrev iq:=E 4015
abbrev ir:=E 3835
abbrev it:=E 3583
abbrev iu:=E 3582
abbrev iv:=E 3579
abbrev iw:=E 2047
abbrev ix:=E 3067
abbrev iy:=E 2942
abbrev iz:=E 2941
abbrev iA:=E 2939
abbrev iB:=E 2935
abbrev iC:=E 2927
abbrev iD:=E 2911
abbrev iE:=[4032,bU,cE]
abbrev iH:=[dE,cB,bU]
abbrev iI:=[cD,dJ,cI]
lemma e0:N.all (fun x=>(Nat.land x a3==x)&&(x != 0)&&(x != a3))=true:=by decide +kernel
lemma e4:N.Nodup:=by decide +kernel
abbrev Fd:List (ℕ×ℕ):=[]
abbrev Fe:List (ℕ×ℕ):=[]
abbrev Fg:List (ℕ×ℕ):=[]
abbrev Ff:=[(el,6),(3408717,4),(fr,5)]
abbrev Fh:List (ℕ×ℕ):=[]
abbrev Dn:=[(dm,6),(bY,6),(dS,6),(dh,6)]
abbrev Do:=[(cP,6),(dF,6),(dI,6),(40358903845,8),(eO,7)]
abbrev Dp:=[(cP,6)]
abbrev Dq:List (ℕ×ℕ):=[]
abbrev Dr:List (ℕ×ℕ):=[]
abbrev Ds:List (ℕ×ℕ):=[]
abbrev Dt:=[(dV,6),(dW,6),(613416996,5),(562434048,5)]
abbrev Du:=[(cP,6),(dM,7),(dV,6),(dW,6),(dL,6),(fw,7),(cH,6),(dt,8)]
abbrev Dv:List (ℕ×ℕ):=[]
abbrev Dw:=[(cP,6),(dM,7),(dV,6),(dW,6),(dL,6),(fw,7),(cH,6),(ea,5),(em,6),(du,5)]
abbrev Dx:=[(cP,6),(dM,7),(dV,6),(dW,6),(dL,6),(fw,7),(cH,6),(em,6)]
abbrev Dy:List (ℕ×ℕ):=[]
abbrev Dz:List (ℕ×ℕ):=[]
abbrev Ea:=[(dL,6),(40358903808,7)]
abbrev Eb:List (ℕ×ℕ):=[]
abbrev Ec:=[(gR,6)]
abbrev Ed:=[(eO,7),(dC,5),(dw,9),(bW,9),(dF,6),(dL,6),(cP,6),(dz,7),(eU,5),(eV,5),(dt,8),(eC,9),(cS,9)]
abbrev Ee:List (ℕ×ℕ):=[]
abbrev Ef:=[(ec,5),(fz,5)]
abbrev Eg:=[(bY,8)]
abbrev Eh:=[(dM,9)]
abbrev Ei:=[(cS,9)]
abbrev Ej:=[(du,5),(ep,5)]
abbrev Ek:=[(cH,8)]
abbrev El:=[(cS,9)]
abbrev Em:=[(bY,7),(234881920,5),(fz,5),(10905191040,5),(fA,5)]
abbrev En:=[(gJ,9)]
abbrev Eo:=[(dV,6),(dW,6),(fo,5),(cL,5),(cP,7),(151589,5),(du,5)]
abbrev Ep:=[(eO,7),(dC,5),(dw,9),(bW,9),(dF,6),(dL,6),(cP,6),(dz,7),(eU,5),(eV,5),(dt,8),(eC,9),(bW,10)]
abbrev Eq:=[(eO,7),(dC,5),(dw,9),(bW,9),(dF,6),(dL,6),(cP,6),(dz,7),(eU,5),(eV,5),(dt,8),(eC,9),(39738146853,6)]
abbrev Er:List (ℕ×ℕ):=[]
abbrev Es:=[(dI,7),(cK,7),(cL,5),(ea,5),(5452595205,5),(dK,5),(du,5),(fo,5)]
abbrev Ag:=[(dX,8)]
abbrev Ah:=[(58240,5),(29120,5),(ea,5),(el,7)]
abbrev Ai:=[(eB,8),(ea,5),(29120,5),(cH,8),(dX,8),(ed,8),(gQ,5),(eL,8),(cL,5)]
abbrev Aj:=[(fe,5),(ef,5)]
abbrev Ak:=[(dh,8)]
abbrev Al:=[(eB,9)]
abbrev Am:=[(ed,8)]
abbrev An:=[(el,7),(58240,5),(ea,5),(83906880,5),(gM,5),(201376512,5)]
abbrev Ao:=[(dS,6),(bY,7),(dI,6),(dm,7)]
abbrev Ap:=[(dh,8)]
abbrev Aq:=[(bY,8)]
abbrev Ar:=[(dh,7),(ef,5),(dm,6),(dI,7),(dS,7)]
abbrev As:=[(dh,7),(ec,5),(fe,5),(ef,5),(dI,6),(bY,7),(fA,5)]
abbrev At:=[(cC,10),(bY,7),(dm,7),(ec,5),(dK,5),(fN,6),(dS,6),(15267324800,9),(dN,8),(fO,5)]
abbrev Au:=[(dh,8),(fe,5),(fz,5),(cP,7),(596379840,7),(eK,7),(51118272,5),(ef,5)]
abbrev Av:=[(gI,11)]
abbrev Aw:=[(cK,7)]
abbrev Ax:List (ℕ×ℕ):=[]
abbrev Ay:=[(dC,6),(3728256,6),(fd,5)]
abbrev Az:=[(187433675,8),(3728256,6),(dC,6),(cS,9),(fy,9),(3994575,9)]
abbrev Ba:=[(bY,8),(ed,8),(dX,8)]
abbrev Bb:=[(el,6)]
abbrev Bp:List (ℕ×ℕ):=[]
abbrev Bq:=[(20805,4)]
abbrev Bd:List (ℕ×ℕ):=[]
abbrev Bc:=[(cK,6),(fN,6),(dm,6),(11811205835,7),(eB,7),(dP,8),(29127,5),(fk,4)]
abbrev Be:=[(ef,5),(ep,5)]
abbrev Bf:=[(gO,8)]
abbrev Bg:=[(cC,10),(dh,7),(dS,7),(dI,7),(dO,9),(ef,5),(dK,5),(ep,5),(cH,8),(fk,4),(dm,6),(fl,5),(ea,5),(fJ,9),(cK,7)]
abbrev Bh:=[(119304192,5)]
abbrev Bi:=[(dF,6),(dC,5),(eT,6),(dK,5),(dC,6)]
abbrev Bj:=[(dF,6),(dC,5),(eT,6),(dK,5),(cK,7)]
abbrev Bk:=[(dF,6),(dC,5),(eT,6),(dK,5),(dz,7)]
abbrev Bl:=[(cA,10),(fy,9),(cS,9)]
abbrev Bm:=[(cA,10)]
abbrev Bn:=[(fr,5),(dV,6),(dW,6),(fa,6),(em,6),(fc,6),(fb,7),(eZ,7),(fL,5),(gM,5)]
abbrev Bo:=[(fr,5),(dV,6),(dW,6),(fa,6),(em,6),(fc,6),(fb,7),(eZ,7),(gM,5)]
abbrev Bv:=[(fr,5),(dV,6),(dW,6),(fa,6),(em,6),(fc,6),(fb,7),(eZ,7),(dt,9)]
abbrev Bw:=[(fr,5),(dV,6),(dW,6),(fa,6),(em,6),(fc,6),(fb,7),(eZ,7)]
abbrev Br:=[(dh,7),(bY,7),(dO,9),(46903590955,9),(42540468672,9),(dw,9),(dZ,9),(bW,9),(41886316992,9),(cN,9),(dx,10),(cZ,11),(cC,10),(fH,9),(eB,7),(dz,7),(dm,6),(dF,6),(dL,6),(eK,6),(dK,5),(gQ,5),(ef,5),(fA,5),(fB,5),(50344128,5),(fO,5),(117469184,5),(ep,5),(cL,5),(fe,5),(cP,6)]
abbrev Bs:List (ℕ×ℕ):=[]
abbrev Bt:=[(9663677001,5),(13958696973,7),(el,7)]
abbrev Bu:=[(cH,6),(dP,8),(eW,8),(fC,9),(bW,9),(dZ,9),(dL,6),(eK,6),(469878528,6),(fF,8),(dx,9),(cX,9),(49073359725,9),(fH,9),(238608384,5)]
abbrev Bx:=[(cG,12)]
abbrev By:=[(dx,11)]
abbrev Bz:=[(cA,11)]
abbrev Ca:=[(cZ,12)]
abbrev Cb:=[(fv,12)]
abbrev Cc:=[(cG,12)]
abbrev Cd:List (ℕ×ℕ):=[]
abbrev Ce:List (ℕ×ℕ):=[]
abbrev Cf:List (ℕ×ℕ):=[]
abbrev Cg:List (ℕ×ℕ):=[]
lemma b5:((((((((((aF 0x8120738d51369981f 3408717 fd N N)&&(aF fg fr dC N N))&&(aF 0x3803c13023434044458068477887c988a8cb5125537987d981a85b89c8dd81e85f dz 3461965 N N))&&(aF fs eO dz N N))&&((((aF 0x7987d981a85b89c8dd dF cP N N)&&(aF 0x3803c13023434044458068477887c988a8cb7927d38148558968d781885979a7db89c8dd cK el N N))&&(aF 0x60c61208120768d39351981f50e6946cf6d5710716751757 dI cK N N))&&(aF 0xc11031443063c738840944a34b48c54d50e58f5d04d15d35d55d679885981a89b8dc7dd89f8e1 dm cP N N)))&&((((aF 0x60101930d49319f7876822206c32617452e37042a2 bY dm N N)&&(aF 0xc26da3ce554860248 dS dI N N))&&(aF ds dh el N N))&&(aF 0x8120748c50d4ce54f5905d16126936546d571675769981f dP eW N N)))&&((((aF 0x1802032c22452841c18218e060c68f74e6d171064d1922d52542172961d375b75a fF dP N N)&&(aF 0x4704d08808e0c90cf14b15100600c10a110 40358903845 fF N N))&&(aF 0x3803414423033c44055064c75c848954a58b68c64d74e60f6d07117126536d475569661781e8e08e18e2 dV el N N))&&(aF 0x1421431444864c75c850954a58b60c64d74e68f6d07115945d571a75b8e08e18e2 dW el N N)))&&(((((((aF dr dL cP N N)&&(aF ee fw dM N N))&&(aF 0x5005c14824c35445852062c72c92ca48c58d50e5cf4d05515125535955d669875975b75c81e8df8e18e2 613416996 cL hW hQ))&&(aF 0x6401c604c3524d87de68120708d39351981f38250e6946c36cf6d5704710716745751757 du ea hJ hU))&&((((aF 0x5c14994cd51355f58744231a50e3e040874048c6de70614375b5cf4551611098c588b884590 562434048 du hW hJ)&&(aF 0x1908d0d315f10731a3d44604086d275e7065e158988b ea ep hQ hJ))&&(aF 0x811421431442072c82c92ca60c68d74e64f6d07115135d45d55d675971a71b75c81f8e08e18e2 em cH N N))&&(aF ds du ea hQ hQ)))&&((((N.all (fun a=>a==63||hQ.contains a))&&([63,cB].all (63::[cB]).contains))&&(N.all (fun a=>a==cB||hW.contains a)))&&([cB].all (cB::[]).contains)))&&((((aF 0x5004815c24c35445855c65075884894ca54b68c60d74e64f6d07118127938d47d58568978588997da8db81c79d eU fL hW hQ)&&(aF 0x4805c14c25035445854865875c84c950a54b44d44e44f4505535945d55d67988d97da81b85c89d89f8e08a18e2 eV cL hW hQ))&&(aF 0x1411421431444865c74c850954a58b48c58d5ce4cf5105515535945d55d675975a75b75c8df8e08e18e2 40358903808 bY hW ii))&&(aF ff cS fx hX io))))&&(((((((hX.all (fun a=>hW.contains a))&&(aF 0x7c01c23434c464580638950a68b78c7cd80e78f4906118527d38147957966d78987d981a85b79c79d8de8a1 ec fL hJ hQ))&&(aF 0x6401c11c23434c47c568620738950a80b70c50d4ce40f5908917528137d48955d68d769971b75c79d81f8e1 fz fl hJ hQ))&&(ic.all (fun a=>hJ.contains a)))&&((((aF cF dM fK iq ic)&&(aF 0x38020668c51209881e68120708d51339981f3c36cf404710445751 cS cS il hX))&&(hY.all (fun a=>hJ.contains a)))&&(aF 0x3803013423c340444520620768c60d64e6cf71075151251381e81f cS cS ik hY)))&&((((aF 0x6802018033845056467c934a4cb70c88f5917528d579b bY bY hJ ii)&&(aF 0x30160218348478560638768868950a80b64e64f4d07d16126536d469569685771a89d8a08a1 cL ea hU hQ))&&(aF 0x64060668c7126d875e1c16c720d2932592df6c22486ce1140da1602436cf41546128470a7105e22c574b751 234881920 cL hZ hU))&&(aF 0x68161974d71361f6c701a14e1140200c80c01982cc2926de2468cf8952612dd4172e329c2a2 10905191040 ec hZ hJ)))&&((((aF 0x1c11cd1d31df20220e21422018018c19219e24324f2552612c52d12d72e32842902962a2 fA du hJ hJ)&&(ia.all (fun a=>hJ.contains a)))&&(ia.all (fun a=>hZ.contains a)))&&(aF cF gJ fI ip ia))))&&(((((((aF fs fo cL hU hU)&&(aF 0x8068120250338480520660748930a78b50c6cd48e54f55085171359589781875979a89b85c8dd8df cP bY hU ii))&&(aF 0x1412c744d5d37598df1432c944f5d575b8e11442ca4505d675c8e2 151589 ea hU hU))&&(aF 0x60101930d49379f1876826c3745704 du du hU hJ))&&((((hU.all (fun a=>a==63||ip.contains a))&&([63,dE,cB,bU].all (63::iH).contains))&&(hU.all (fun a=>a==dE||ik.contains a)))&&(iH.all (dE::[cB,bU]).contains)))&&((((hU.all (fun a=>a==cB||il.contains a))&&([cB,bU].all (cB::[bU]).contains))&&(hU.all (fun a=>a==bU||iq.contains a)))&&([bU].all (bU::[]).contains)))&&((((il.all (fun a=>hW.contains a))&&(il.all (fun a=>hU.contains a)))&&(aF 0x48648c1415c72cd4537598df1424485ce2d475a8e01432c944f5d575b8e11445ca2d045675c8e244b5d1 39738146853 dm N N))&&(hW.all (fun a=>a==dA||il.contains a)))))=true:=by decide +kernel
lemma b9:(((((((((([dA,cD].all (dA::[cD]).contains)&&(hW.all (fun a=>a==cD||hX.contains a)))&&([cD].all (cD::[]).contains))&&(aF ek fE cM hW hW))&&((((aF 0x55f2596c73cd8530c152021a4a319d60b3117970055a229c eg fE ij hW)&&(d9 eg 10 13 (E 2015)))&&((E 2015).all (fun a=>ij.contains a)))&&(aF ds dI cK hQ hQ)))&&((((aF 0x8120760c68d64e6cf7107516126536946d57167577988197da85b89c8dd 5452595205 cL hQ hQ)&&(aF 0x7987d981a85b89c8dd dK cL hQ hQ))&&(aF 0x8120760c68d64e6cf71075151381f fo cL hQ hQ))&&(aF 0x7406016826436c47052c62c72c92ca44c44d44f4508d27938147d585689771875971b75c89e8df8a18e2 dt dN hZ hQ)))&&((((d9 dt 8 13 (E 2031))&&((E 2031).all (fun a=>hZ.contains a)))&&(d9 cM 10 13 (E 2039)))&&((E 2039).all (fun a=>hW.contains a))))&&(((((((aF 0x3803c13423034044453463073c838940a44b68c6cd64e60f71075151255355481e85f860 dX cH iv hY)&&(aF ej 58240 ea hV hQ))&&(aF dr 29120 ea hV hQ))&&(aF ee ea ea hV hQ))&&((((aF 0x6401c23434c47c568638950a80b6cc5508517128977587d981a85b89c8dd8de dh cK hJ hQ)&&(aF 0x3c139945341f3076c27547206082402d229e1551215a3 el dh hV hJ))&&(aF ee cH cH ig hY))&&(aF ft dX cH ic hY)))&&((((aF 0x3476da5543c886024e0c244b30640a dX dX ig ic)&&(aF dr ed cH ig hY))&&(aF 0x64004634c4d21d87de6c10c73cd55325985f0c22483ce5546da8606c36c970470a74574b gQ cL hJ hU))&&(aF 0x8403c10c26c32445457c63473c864934a4cb78c78d84e60f7d04918128536d46956166d78987d97da71b79c89d8de81f8a1 11995754507 eB hU hV)))&&((((aF 0x6404c634c7d20581de7c77d36825088146c354985570458a8967455cb8d7 eL 11995754507 hJ hU)&&(aF 0x6401c634c4d20587de6826c3704745 cL cL hJ hU))&&(ig.all (fun a=>hV.contains a)))&&(ig.all (fun a=>hJ.contains a)))))&&(((((((aF 0xc26da3ce554860248 fe du hJ hJ)&&(aF 0x64034604c4d21d87de6c13c70cd55325985f3c26c824e5540da86070440a71074544b751 ef cL hJ hU))&&(aF 0x2403c15426c484530748860a78b4ce6507d16126535946d571689771a81d8a0 eB eL ir ia))&&(aF dT ed cH ik hY))&&((((aF dT 83906880 cL hV hQ)&&(aF fg gM ea hQ hQ))&&(aF 0x3803c330244540434181e512206698 gM gM hV hQ))&&(aF 0x3803c13023434044453063473883c940a44b68c6cd60e64f71075151255381e85f 201376512 cL hV hQ)))&&((((hV.all (fun a=>a==dA||ik.contains a))&&([dA,cD,dJ,cI].all (dA::iI).contains))&&(hV.all (fun a=>a==dJ||ir.contains a)))&&(iI.all (dJ::[cD,cI]).contains)))&&((((hV.all (fun a=>a==cD||ig.contains a))&&([cD,cI].all (cD::[cI]).contains))&&(hV.all (fun a=>a==cI||iv.contains a)))&&([cI].all (cI::[]).contains))))&&(((((((aF 0x2403c16c254484530760848a78b78c44d74e84f5d08d17928d36548558d67d775975c81d8e2 eY cA iw hV)&&(d9 eY 9 13 (E 2043)))&&((E 2043).all (fun a=>iw.contains a)))&&(d9 eY 9 13 (E 2045)))&&(((((E 2045).all (fun a=>iw.contains a))&&(d9 eY 9 13 (E 2046)))&&((E 2046).all (fun a=>iw.contains a)))&&(d9 eY 9 13 iw)))&&((((aF 0x3403013823c34044457c678780884988a8cb4cc48d50e54f5905d16526136946d5716757 dm bY ij ii)&&(im.all (fun a=>hJ.contains a)))&&(im.all (fun a=>ij.contains a)))&&(aF 0xc10c224724860c6cd64e68f7107516126936d465571675785f860 dS cK hQ hQ)))&&((((hY.all (fun a=>hQ.contains a))&&(hJ.all (fun a=>a==63||hY.contains a)))&&([63,4032,bU,cE].all (63::iE).contains))&&(hJ.all (fun a=>a==4032||ic.contains a)))))=true:=by decide +kernel
lemma d0:((((((((((iE.all (4032::[bU,cE]).contains)&&(hJ.all (fun a=>a==bU||ia.contains a)))&&([bU,cE].all (bU::[cE]).contains))&&(hJ.all (fun a=>a==cE||im.contains a)))&&(((([cE].all (cE::[]).contains)&&(aF 0x7c01c634c4d205865e6417d980281a84385b88489c8c58dd dK cL hJ hU))&&(aF ek fN cK N N))&&(aF fu fy cS hX hX)))&&((((aF 0x7d38148558d7792896 15267324800 fy im hX)&&(aF 0x6c10d93cd85355f2476828140c06d83cc55285e24674315b44f8d55e12c9704896 dN dt ij hW))&&(aF 0x6400461cc4d23587de68108720d51339981f20238868e6c36c96cf70470a71074574b751 fB cL hJ hU))&&(aF 0x7d97d334779a6143084a018e00249b79518962130f00361d49730b7a319100579879289c89640a fO fB hJ hJ)))&&((((d9 cG 11 13 iD)&&(iD.all (fun a=>im.contains a)))&&(aF cF cP bY hZ ii))&&(aF 0x65f75960768d6d37017608da78874e85488245d30b3d74056e13db48958361e31828072241c 596379840 bY hZ hJ)))&&(((((((aF 0x1400c11421447466c760864968a70b44c3cd44e4508d28537947d581689771875a89e8e0 eK bY hZ ii)&&(aF 0x6996d360769f74d70181a8547888ce88285b4895cf5838dd30b40579828089c 51118272 ec hZ hJ))&&(d9 fv 11 13 iC))&&(iC.all (fun a=>ia.contains a)))&&((((aF 0x3017821834846053c784854a6cb7ce4d06518947178da cK cK hU hQ)&&(aF 0x6406c16026837047453463c730838940a44b6cc68d64e60f7107514d25535547d885979a81b89c8dd7de85f860 187433675 dz hJ hU))&&(aF ff dC gR hX io))&&(aF fu 3728256 dC hX hX)))&&((((hX.all (fun a=>hJ.contains a))&&(d9 cZ 11 13 iB))&&(iB.all (fun a=>hX.contains a)))&&(d9 cA 10 13 iA)))&&((((iA.all (fun a=>ig.contains a))&&(aF ek ed cH ic hY))&&(d9 dx 10 13 iz))&&(iz.all (fun a=>ic.contains a)))))&&(((((((aF 0xc11031444865475085895ca4cb3cd40f4505935d579885981a89b8dc7dd89f8e1 11811205835 dM N N)&&(d9 cG 11 13 iy))&&(iy.all (fun a=>hY.contains a)))&&(aF eX 31138633565 dO N N))&&((((aF et fD dw N N)&&(aF 0x10a11004704d08920f51569b38382100600c38808e14b151 fC fD N N))&&(aF dU 57811402805 dw N N))&&(aF ej dZ bW N N)))&&((((aF dU 903303221 bW N N)&&(aF 0x6406016826c37047456066476886c970a74b34c4d26587de 119304192 dC N N))&&(aF 0x3c08415422446c540688758870b78d48e6118136978d9 eT fM N N))&&(hJ.all (fun a=>a==cB||hX.contains a))))&&((((aF et 56922430784 cN ie hJ)&&(aF dU 56922427445 cN ie hJ))&&(aF dy dx bW hJ hU))&&(aF 0x2403c16c254484530760848a78b64e4d07d171489781d cA cA hJ hV))))&&(((((((aF eX gN cZ ie hJ)&&(aF eX ei cC ie hJ))&&(aF 0x3803014423c33444055064875c85494ca58b68c60d74e6cf6507117127536546d569661781e81f8e08e2 fa el N N))&&(aF 0x1421444864c75c854950a58b60c64d74e6cf6907115945d671a75c8e08e2 fc el N N))&&((((aF 0x5403c16c224484548630760854948a78b5cc44d74e84f7908d14d28d36548555d67d765875975c81d7de8e2 fb eB N N)&&(aF 0x5400c16c23c32448455066c768838968a80b5cc84d74e44f8108d15536145d56167977988d98da85b85c7dd8608e2 eZ eB N N))&&(N.all (fun a=>a==bU||hZ.contains a)))&&([63,dE,bU].all (bU::[63,dE]).contains)))&&((((N.all (fun a=>a==dE||hV.contains a))&&([63,dE].all (dE::[63]).contains))&&([63].all (63::[]).contains))&&(aF 0x6407016826c37446051c62872ca34c40d4507d28938148558d679771875989e8df fH cX N N)))&&((((aF 0x3478606da3c824e5540c244b30640a eK dL N N)&&(aF 0x3803c14023033444454063073483893ca44b68c6cd70e60f6507515125535945956d87196da71b81e85f8a08a1 469878528 cH N N))&&(aF 0x6406c16826037047456c660768864970a74b34c3cd4d25537de85f 238608384 dC N N))&&(aF 0x6403421c34c47c57064c740828958a88b68c40f5108116126536947156167976d885d85e8a1 369188886 29127 N N))))=true:=by decide +kernel
lemma c4:((((((((((aF 0x6401c11c23434c47c57062874c840958a88b60c70d64e60f4907916925946558176d869971a85d85e89f8a0 318767123 20805 N N)&&(aF cT dO 31138633565 N N))&&(aF cT 46903590955 fC N N))&&(aF cT 42540468672 fD N N))&&((((aF cT dw 57811402805 N N)&&(aF cT bW 903303221 N N))&&(aF cT 41886316992 56922430784 hJ ie))&&(aF cT cN 56922427445 hJ ie)))&&((((aF cT cZ gN hJ ie)&&(aF 0x34761a4943087a018e00261b4951897a130f00361d49730b7a319100540a 50344128 fB hJ hJ))&&(aF 0x64004634c1d24d87de4c16476826886946c36c96d570470a71674574b757 117469184 ea hJ hU))&&(ib.all (fun a=>hJ.contains a))))&&((((d9 ei 9 13 (E 3039))&&((E 3039).all (fun a=>ie.contains a)))&&(d9 ei 9 13 (E 3055)))&&((E 3055).all (fun a=>ie.contains a))))&&(((((((d9 fx 8 13 io)&&(d9 gN 10 13 ix))&&(ix.all (fun a=>ie.contains a)))&&(d9 ei 9 13 (E 3069)))&&(((((E 3069).all (fun a=>ie.contains a))&&(d9 ei 9 13 (E 3070)))&&((E 3070).all (fun a=>ie.contains a)))&&(d9 ei 9 13 ie)))&&((((d9 eg 10 13 (E 3551))&&((E 3551).all (fun a=>ij.contains a)))&&(aF ft dZ bW it hU))&&(d9 dZ 9 13 (E 3567))))&&(((((E 3567).all (fun a=>it.contains a))&&(d9 dZ 9 13 (E 3575)))&&((E 3575).all (fun a=>it.contains a)))&&(d9 dX 7 13 iv))))&&(((((((d9 dZ 9 13 (E 3581))&&((E 3581).all (fun a=>it.contains a)))&&(aF 0x590930c701f14d10111a1146c862074e7020db0d51a12cf28371d11728b4a311158501801200c88059c110 9663677001 ec hQ hJ))&&(aF fg 13958696973 cK hQ hQ))&&((((aF 0x3ca0d05566dc8442620c784d5536d92413df84984f84338608c51269880021e08880e44b1518c5 el fG iu ix)&&(iu.all (fun a=>hQ.contains a)))&&(d9 dP 8 13 iu))&&(d9 dZ 9 13 it)))&&((((d9 eg 10 13 (E 3807))&&((E 3807).all (fun a=>ij.contains a)))&&(d9 dt 8 13 (E 3823)))&&((E 3823).all (fun a=>hZ.contains a))))&&((((d9 cM 10 13 (E 3831))&&((E 3831).all (fun a=>hW.contains a)))&&(d9 eB 8 13 ir))&&(aF ek fj dN ii hQ))))&&(((((((d9 fj 8 13 (E 3837))&&((E 3837).all (fun a=>ii.contains a)))&&(d9 dN 8 13 (E 3838)))&&((E 3838).all (fun a=>hQ.contains a)))&&((((aF 0x2406c13c254484560730848a78b68d5108116126536946d56567d771989d89f 486659933 cA (E 3839) hV)&&(d9 486659933 9 13 (E 3839)))&&(d9 cC 9 13 im))&&(d9 dh 7 13 ia)))&&((((d9 cS 8 13 hX)&&(d9 cH 7 13 ig))&&(d9 bY 7 13 ic))&&(d9 cH 7 13 hY)))&&((((d9 cA 9 13 hJ)&&(d9 eg 10 13 (E 3999)))&&((E 3999).all (fun a=>ij.contains a)))&&(d9 dM 8 13 iq))))=true:=by decide +kernel
lemma q0:(((((d9 cS 8 13 il)&&((d9 ed 7 13 ik)&&(d9 fj 8 13 (E 4029))))&&(((((E 4029).all (fun a=>ii.contains a))&&(d9 gJ 8 13 ip))&&(d9 bW 9 13 hU))&&(d9 eg 10 13 ij)))&&((d9 dt 8 13 hZ)&&((d9 fE 10 13 hW)&&(d9 cA 9 13 hV))))&&((((d9 fj 8 13 ii)&&(d9 dN 8 13 hQ))&&(aF dy dx bW N N))&&(aF 0x60c61208120768d39351981f1422c874e4545da8e06cf6d51442ca4505d675c8e2751757 49073359725 dO N N)))=true:=by decide +kernel
lemma n4:(((((((b3 el 37132 16961 dD 0 0 5 Fd)&&(b3 fd 138 2884161 eH 0 0 3 Fe))&&(b3 dC 12294 1851393 dD 0 0 4 Fg))&&(b3 3461965 37132 3424833 cY eI 0x218a0 6 Ff))&&((((b3 cP 25165858 gL dD 0 0 5 Fh)&&(b3 eW 1224736906 10770973249 dH eM 0x861861 7 Dn))&&(b3 dw 1166016550 41374449665 bR dB 0x218228a2 8 Do))&&(b3 dM 25309218 gL cY 32 32 6 Dp)))&&((((b3 cH fp 33570817 eH 0 0 5 Dq)&&(b3 cL 16789506 33554433 255 0 0 4 Dr))&&(b3 ea 12294 16385 255 0 0 4 Ds))&&(b3 dt 92409892 538198017 cY eM 0x8a2861 7 Dt)))&&((((b3 bW dv dn bR cR 0x8228628a2862 8 Du)&&(b3 ep 67117062 33570816 255 0 0 4 Dv))&&(b3 bW dv dn bR cQ 0x8e28e28628a2862 8 Dw))&&(b3 bW dv dn bR cR 0x8a28628a2862 8 Dx)))=true:=by decide +kernel
lemma n5:(((((((b3 fL 4100 1327105 255 0 0 4 Dy)&&(b3 bY fP eF dD 0 0 6 Dz))&&(b3 eC 1166159872 41374466048 bR 2080 2146 8 Ea))&&(b3 gR 69652 5521409 dD 0 0 5 Eb))&&((((b3 fx 83955732 273956865 dH 32 34 8 Ec)&&(b3 cM er eD cJ cW gX 10 Ed))&&(b3 fl 1090519042 2181038081 511 0 0 4 Ee))&&(b3 bY fP eF dD 2080 2210 7 Ef)))&&((((b3 fK 1224781952 eF cY 32 32 8 Eg)&&(b3 bW dv dn bR 32 32 9 Eh))&&(b3 bW dv dn bR 32 32 9 Ei))&&(b3 cH fp 33570817 eH 2080 2210 7 Ej)))&&((((b3 cS fp 35405825 dH 32 32 8 Ek)&&(b3 bW dv dn bR 32 32 9 El))&&(b3 fI 1291846016 15065940544 dH dB 0x238e38e1 8 Em))&&(b3 bW dv dn bR 32 32 9 En)))=true:=by decide +kernel
lemma n6:(((((((b3 bW dv dn bR fh 0x249229248e3 9 Eo)&&(b3 cM er eD cJ cW gY 10 Ep))&&(b3 cM er eD cJ cW gW 10 Eq))&&(b3 cK fQ 6442467329 dD 0 0 6 Er))&&((((b3 dN 1157640198 6476021761 cY cR 0x8e38e38e3861 8 Es)&&(b3 cA dp eh cU 32 33 9 Ag))&&(b3 eB 45454 16961 eQ eM 0x8228a2 7 Ah))&&(b3 cA dp eh cU dY 0x258a58a28a5962 10 Ai)))&&((((b3 dh 150995082 33555009 dD 2080 2210 7 Aj)&&(b3 eL 151040138 33555009 eQ 32 32 8 Ak))&&(b3 cA dp eh cU 32 32 9 Al))&&(b3 cA dp eh cU 32 33 9 Am)))&&((((b3 cA dp eh cU eG 0x924924922 9 An)&&(b3 cC dR dG bR eM 0x8a38a3 9 Ao))&&(b3 cC dR dG bR 32 33 9 Ap))&&(b3 cC dR dG bR 32 33 9 Aq)))=true:=by decide +kernel
lemma n7:(((((((b3 cC dR dG bR dB 0x228a3922 9 Ar)&&(b3 cC dR dG bR fh 0x248a3924922 9 As))&&(b3 cG dQ eb bX cQ 0x9a38a59669a4921 11 At))&&(b3 gI 159385770 gK cO cR 0x9658e38e5962 10 Au))&&((((b3 fv 159561898 gK bX 32 32 11 Av)&&(b3 dz fQ 6444302337 cY 32 32 7 Aw))&&(b3 fd 138 2884161 eH 0 0 4 Ax))&&(b3 3994575 45454 3949121 cO eI 0x238a2 8 Ay)))&&((((b3 cZ dp fq cV eG 0x8a28a5963 11 Az)&&(b3 dx 1291891072 15065956928 bR eI 0x228a2 10 Ba))&&(b3 eB 45454 16961 eQ 32 32 6 Bb))&&(b3 20805 4356 16449 511 0 0 3 Bp)))&&((((b3 29127 12678 16449 eH 32 32 4 Bq)&&(b3 fk 1073741830 6442450945 511 0 0 3 Bd))&&(b3 dO 1073787278 15032402497 bR cR 0x9238218628a2 8 Bc))&&(b3 gO gP 33571328 0x7ffffff 2080 2210 7 Be)))=true:=by decide +kernel
lemma n8:(((((((b3 fJ gP 15065956864 0x3fffffffffffff 32 32 8 Bf)&&(b3 cG dQ eb bX bZ gw 11 Bg))&&(b3 fM 1157640192 6477856768 cY 32 32 5 Bh))&&(b3 cN eP eE cO dB 0x228e28e2 8 Bi))&&((((b3 cN eP eE cO dB gj 8 Bj)&&(b3 cN eP eE cO dB gj 8 Bk))&&(b3 cZ dp fq cV eI 0x21860 10 Bl))&&(b3 cZ dp fq cV 32 32 10 Bm)))&&((((b3 cX eo en dq cQ 0x8e38618a28a28a3 8 Bn)&&(b3 cX eo en dq dY 0x238618a28a28a3 8 Bo))&&(b3 cX eo en dq dY 0x1f8618a28a28a3 8 Bv))&&(b3 cX eo en dq cR 0x8618a28a28a3 8 Bw)))&&((((b3 bQ bV bT aN bL es 13 Br)&&(b3 fG 1073812736 21474852928 dD 0 0 6 Bs))&&(b3 dP 1073778956 12884918849 dH eI 0x21863 8 Bt))&&(b3 a3 fm eS bS bZ gv 13 Bu)))=true:=by decide +kernel
lemma u0:(((((b3 bQ bV bT aN 32 33 13 Bx)&&(b3 bQ bV bT aN 32 34 13 By))&&((b3 bQ bV bT aN 32 34 13 Bz)&&((b3 bQ bV bT aN 32 33 13 Ca)&&(b3 bQ bV bT aN 32 33 13 Cb))))&&((b3 bQ bV bT aN 32 33 13 Cc)&&(b3 bQ bV bT aN 0 0 13 Cd)))&&((b3 bQ bV bT aN 0 0 13 Ce)&&((b3 bQ bV bT aN 0 0 13 Cf)&&(b3 bQ bV bT aN 0 0 13 Cg))))=true:=by decide +kernel
lemma M9:b8 el 37132 16961 dD 0 0 5 [] Fd N=true:=by decide +kernel
lemma s0:c9 el 5:=o5 (J (J n4)) b7 M9
lemma N0:b8 fd 138 2884161 eH 0 0 3 [] Fe N=true:=by decide +kernel
lemma s1:c9 fd 3:=o5 (I (J n4)) b7 N0
lemma i2:c9 3408717 3:=f3 (a7 (J (J (J b5))) (d8 s1))
lemma bN:b8 dC 12294 1851393 dD 0 0 4 [] Fg N=true:=by decide +kernel
lemma w3:c9 dC 4:=o5 (G (J n4)) b7 bN
lemma G7:c9 fr 4:=f3 (a7 (I (J (J b5))) (d8 w3))
lemma bM:b8 3461965 37132 3424833 cY eI 0x218a0 6 [] Ff N=true:=by decide +kernel
lemma bP:c9 3461965 6:=o5 (H (J n4)) (F s0 (F i2 (F G7 b7))) bM
lemma D4:c9 dz 6:=f3 (a7 (G (J (J b5))) (d8 bP))
lemma N1:c9 eO 6:=f3 (a7 (H (J (J b5))) (d8 D4))
lemma bO:b8 cP 25165858 gL dD 0 0 5 [] Fh N=true:=by decide +kernel
lemma r8:c9 cP 5:=o5 (J (I n4)) b7 bO
lemma y7:c9 dF 5:=f3 (a7 (J (I (J b5))) (d8 r8))
lemma T8:c9 cK 5:=f3 (a7 (I (I (J b5))) (d8 s0))
lemma M4:c9 dI 5:=f3 (a7 (G (I (J b5))) (d8 T8))
lemma A0:c9 dm 5:=f3 (a7 (H (I (J b5))) (d8 r8))
lemma Zw:c9 bY 5:=f3 (a7 (J (G (J b5))) (d8 A0))
lemma T9:c9 dS 5:=f3 (a7 (I (G (J b5))) (d8 M4))
lemma Zx:c9 dh 5:=f3 (a7 (G (G (J b5))) (d8 s0))
lemma Yq:b8 eW 1224736906 10770973249 dH eM 0x861861 7 [] Dn N=true:=by decide +kernel
lemma Et:c9 eW 7:=o5 (I (I n4)) (F A0 (F Zw (F T9 (F Zx b7)))) Yq
lemma U0:c9 dP 7:=f3 (a7 (H (G (J b5))) (d8 Et))
lemma Eu:c9 fF 7:=f3 (a7 (J (H (J b5))) (d8 U0))
lemma Zy:c9 40358903845 7:=f3 (a7 (I (H (J b5))) (d8 Eu))
lemma Yr:b8 dw 1166016550 41374449665 bR dB 0x218228a2 8 [] Do N=true:=by decide +kernel
lemma H0:c9 dw 8:=o5 (G (I n4)) (F r8 (F y7 (F M4 (F Zy (F N1 b7))))) Yr
lemma Ys:b8 dM 25309218 gL cY 32 32 6 [] Dp N=true:=by decide +kernel
lemma H1:c9 dM 6:=o5 (H (I n4)) (F r8 b7) Ys
lemma v6:c9 dV 5:=f3 (a7 (G (H (J b5))) (d8 s0))
lemma v7:c9 dW 5:=f3 (a7 (H (H (J b5))) (d8 s0))
lemma u3:c9 dL 5:=f3 (a7 (J (J (I b5))) (d8 r8))
lemma U1:c9 fw 6:=f3 (a7 (I (J (I b5))) (d8 H1))
lemma Yt:b8 cH fp 33570817 eH 0 0 5 [] Dq N=true:=by decide +kernel
lemma C8:c9 cH 5:=o5 (J (G n4)) b7 Yt
lemma Yu:b8 cL 16789506 33554433 255 0 0 4 [] Dr hQ=true:=by decide +kernel
lemma y3:V cL hQ 4:=f8 (I (G n4)) b7 Yu
lemma Zz:V 613416996 hW 4:=a7 (G (J (I b5))) y3
lemma Yv:b8 ea 12294 16385 255 0 0 4 [] Ds hU=true:=by decide +kernel
lemma U2:V ea hU 4:=f8 (G (G n4)) b7 Yv
lemma H2:V du hJ 4:=a7 (H (J (I b5))) U2
lemma aA:V 562434048 hW 4:=a7 (J (I (I b5))) H2
lemma Yw:b8 dt 92409892 538198017 cY eM 0x8a2861 7 [] Dt hW=true:=by decide +kernel
lemma H3:V dt hW 7:=f8 (H (G n4)) (F (a9 4087 v6) (F (a9 4087 v7) (F Zz (F aA b7)))) Yw
lemma Yx:b8 bW dv dn bR cR 0x8228628a2862 8 [] Du hW=true:=by decide +kernel
lemma aB:Y bW hW 8 []:=i5 (J (H n4)) (F (a9 4087 r8) (F (a9 4087 H1) (F (a9 4087 v6) (F (a9 4087 v7) (F (a9 4087 u3) (F (a9 4087 U1) (F (a9 4087 C8) (F H3 b7)))))))) Yx
lemma Yy:b8 ep 67117062 33570816 255 0 0 4 [] Dv hJ=true:=by decide +kernel
lemma H4:V ep hJ 4:=f8 (I (H n4)) b7 Yy
lemma v8:V ea hQ 4:=a7 (I (I (I b5))) H4
lemma C9:c9 em 5:=f3 (a7 (G (I (I b5))) (d8 C8))
lemma Ev:V du hQ 4:=a7 (H (I (I b5))) v8
lemma Yz:b8 bW dv dn bR cQ 0x8e28e28628a2862 8 [cB] Dw hQ=true:=by decide +kernel
lemma aC:Y bW hQ 8 [cB]:=i5 (G (H n4)) (F (a9 4094 r8) (F (a9 4094 H1) (F (a9 4094 v6) (F (a9 4094 v7) (F (a9 4094 u3) (F (a9 4094 U1) (F (a9 4094 C8) (F v8 (F (a9 4094 C9) (F Ev b7)))))))))) Yz
lemma Za:b8 bW dv dn bR cR 0x8a28628a2862 8 [63,cB] Dx N=true:=by decide +kernel
lemma aD:Y bW N 8 [63,cB]:=i5 (H (H n4)) (F (d8 r8) (F (d8 H1) (F (d8 v6) (F (d8 v7) (F (d8 u3) (F (d8 U1) (F (d8 C8) (F (d8 C9) b7)))))))) Za
abbrev iP:=G (I b5)
lemma aE:Y bW N 8 [cB]:=k6 63 (J iP) aC (k5 (I iP) aD)
lemma aG:Y bW N 8 []:=k6 cB (G iP) aB (k5 (H iP) aE)
lemma A3:c9 bW 8:=f3 (y6 aG)
lemma Zb:b8 fL 4100 1327105 255 0 0 4 [] Dy hQ=true:=by decide +kernel
lemma U3:V fL hQ 4:=f8 (J (J n5)) b7 Zb
lemma U4:V eU hW 4:=a7 (J (H (I b5))) U3
lemma U5:V eV hW 4:=a7 (I (H (I b5))) y3
lemma Zc:b8 bY fP eF dD 0 0 6 [] Dz ii=true:=by decide +kernel
lemma D0:V bY ii 6:=f8 (I (J n5)) b7 Zc
lemma aH:V 40358903808 hW 6:=a7 (G (H (I b5))) D0
lemma Zd:b8 eC 1166159872 41374466048 bR 2080 2146 8 [] Ea hW=true:=by decide +kernel
lemma U6:V eC hW 8:=f8 (G (J n5)) (F (a9 4087 u3) (F aH b7)) Zd
lemma Ze:b8 gR 69652 5521409 dD 0 0 5 [] Eb io=true:=by decide +kernel
lemma Ew:V gR io 5:=f8 (H (J n5)) b7 Ze
lemma Zf:b8 fx 83955732 273956865 dH 32 34 8 [] Ec io=true:=by decide +kernel
lemma Ex:V fx io 8:=f8 (J (I n5)) (F Ew b7) Zf
lemma D1:V cS hX 8:=a7 (H (H (I b5))) Ex
lemma Zg:b8 cM er eD cJ cW gX 10 [] Ed hX=true:=by decide +kernel
abbrev iQ:=J (G b5)
lemma aI:Y cM hX 10 []:=i5 (I (I n5)) (F (a9 3959 N1) (F (a9 3959 w3) (F (a9 3959 H0) (F (a9 3959 A3) (F (a9 3959 y7) (F (a9 3959 u3) (F (a9 3959 r8) (F (a9 3959 D4) (F (a8 (J iQ) U4) (F (a8 (J iQ) U5) (F (a8 (J iQ) H3) (F (a8 (J iQ) U6) (F D1 b7))))))))))))) Zg
lemma D2:V ec hJ 4:=a7 (I iQ) U3
lemma Zh:b8 fl 1090519042 2181038081 511 0 0 4 [] Ee hQ=true:=by decide +kernel
lemma Ey:V fl hQ 4:=f8 (G (I n5)) b7 Zh
lemma U7:V fz hJ 4:=a7 (G iQ) Ey
lemma Zi:b8 bY fP eF dD 2080 2210 7 [] Ef ic=true:=by decide +kernel
lemma M5:V bY ic 7:=f8 (H (I n5)) (F (a8 (H iQ) D2) (F (a8 (H iQ) U7) b7)) Zi
lemma Zj:b8 fK 1224781952 eF cY 32 32 8 [] Eg ic=true:=by decide +kernel
lemma aJ:V fK ic 8:=f8 (J (G n5)) (F M5 b7) Zj
lemma Ez:V dM iq 8:=a7 (J (I (G b5))) aJ
lemma Zk:b8 bW dv dn bR 32 32 9 [] Eh iq=true:=by decide +kernel
lemma aK:Y bW iq 9 []:=i5 (I (G n5)) (F Ez b7) Zk
lemma Fa:V cS il 8:=a7 (I (I (G b5))) D1
lemma Zl:b8 bW dv dn bR 32 32 9 [bU] Ei il=true:=by decide +kernel
lemma aL:Y bW il 9 [bU]:=i5 (G (G n5)) (F Fa b7) Zl
lemma Zm:b8 cH fp 33570817 eH 2080 2210 7 [] Ej hY=true:=by decide +kernel
abbrev iK:=G (I (G b5))
lemma v9:V cH hY 7:=f8 (H (G n5)) (F (a8 iK H2) (F (a8 iK H4) b7)) Zm
lemma Zn:b8 cS fp 35405825 dH 32 32 8 [] Ek hY=true:=by decide +kernel
lemma aM:V cS hY 8:=f8 (J (H n5)) (F v9 b7) Zn
lemma aO:V cS ik 8:=a7 (H (I (G b5))) aM
lemma Zo:b8 bW dv dn bR 32 32 9 [cB,bU] El ik=true:=by decide +kernel
lemma aP:Y bW ik 9 [cB,bU]:=i5 (I (H n5)) (F aO b7) Zo
lemma D3:V bY hJ 6:=a7 (J (G (G b5))) D0
lemma y4:V cL hU 4:=a7 (I (G (G b5))) v8
lemma aQ:V 234881920 hZ 4:=a7 (G (G (G b5))) y4
lemma Xs:V 10905191040 hZ 4:=a7 (H (G (G b5))) D2
abbrev iM:=H (G b5)
lemma S8:V fA hJ 4:=a7 (J iM) H2
lemma Zp:b8 fI 1291846016 15065940544 dH dB 0x238e38e1 8 [] Em ia=true:=by decide +kernel
lemma aR:V fI ia 8:=f8 (G (H n5)) (F (a8 (I iM) D3) (F (a8 (G iM) aQ) (F (a8 (I iM) U7) (F (a8 (G iM) Xs) (F (a8 (I iM) S8) b7))))) Zp
lemma Fb:V gJ ip 8:=a7 (H iM) aR
lemma Zq:b8 bW dv dn bR 32 32 9 iH En ip=true:=by decide +kernel
lemma aS:Y bW ip 9 iH:=i5 (H (H n5)) (F Fb b7) Zq
lemma aT:V fo hU 4:=a7 (J (J (H b5))) y4
lemma aU:V cP hU 6:=a7 (I (J (H b5))) D0
lemma aV:V 151589 hU 4:=a7 (G (J (H b5))) U2
lemma aW:V du hU 4:=a7 (H (J (H b5))) H2
set_option maxHeartbeats 0 in
lemma Zr:b8 bW dv dn bR fh 0x249229248e3 9 [63,dE,cB,bU] Eo hU=true:=by decide +kernel
lemma aX:Y bW hU 9 [63,dE,cB,bU]:=i5 (J (J n6)) (F (a9 4031 v6) (F (a9 4031 v7) (F aT (F y4 (F aU (F aV (F aW b7))))))) Zr
lemma aY:Y bW hU 9 iH:=k6 63 (J (I (H b5))) aS (k5 (I (I (H b5))) aX)
lemma aZ:Y bW hU 9 [cB,bU]:=k6 dE (G (I (H b5))) aP (k5 (H (I (H b5))) aY)
lemma bA:Y bW hU 9 [bU]:=k6 cB (J (G (H b5))) aL (k5 (I (G (H b5))) aZ)
lemma bB:Y bW hU 9 []:=k6 bU (G (G (H b5))) aK (k5 (H (G (H b5))) bA)
lemma M6:V bW hU 9:=y6 bB
lemma Zs:b8 cM er eD cJ cW gY 10 [cD] Ep il=true:=by decide +kernel
abbrev iS:=H (H b5)
lemma bC:Y cM il 10 [cD]:=i5 (I (J n6)) (F (a9 4023 N1) (F (a9 4023 w3) (F (a9 4023 H0) (F (a9 4023 A3) (F (a9 4023 y7) (F (a9 4023 u3) (F (a9 4023 r8) (F (a9 4023 D4) (F (a8 (J iS) U4) (F (a8 (J iS) U5) (F (a8 (J iS) H3) (F (a8 (J iS) U6) (F (a8 (I iS) M6) b7))))))))))))) Zs
lemma Xr:c9 39738146853 5:=f3 (a7 (G iS) (d8 A0))
abbrev Yp:=j9 cM er Eq hW
noncomputable abbrev T6:=C2 cM er eD cJ cW
abbrev T7:=p3 cJ cW gW 10 [dA,cD] cM Yp
set_option maxHeartbeats 0 in
lemma Qa:(T7.take 2).all (T6 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qb:(T7.drop 2).all (T6 10)=true:=by decide +kernel
lemma Zt:T7.all (T6 10)=true:=l3 Qa Qb
lemma bD:Y cM hW 10 [dA,cD]:=i5 (G (J n6)) (F (a9 4087 N1) (F (a9 4087 w3) (F (a9 4087 H0) (F (a9 4087 A3) (F (a9 4087 y7) (F (a9 4087 u3) (F (a9 4087 r8) (F (a9 4087 D4) (F U4 (F U5 (F H3 (F U6 (F (a9 4087 Xr) b7))))))))))))) Zt
lemma bE:Y cM hW 10 [cD]:=k6 dA (H iS) bC (k5 (J (J (J b9))) bD)
lemma bF:Y cM hW 10 []:=k6 cD (I (J (J b9))) aI (k5 (G (J (J b9))) bE)
lemma U8:V cM hW 10:=y6 bF
lemma Fc:V fE hW 10:=a7 (H (J (J b9))) U8
lemma H5:V eg ij 10:=a7 (J (I (J b9))) Fc
lemma bG:Y a3 (E 2015) 13 (E 2015):=e3 e0 e4 (I (I (J b9))) (a8 (G (I (J b9))) H5)
lemma Zu:b8 cK fQ 6442467329 dD 0 0 6 [] Er hQ=true:=by decide +kernel
lemma y5:V cK hQ 6:=f8 (H (J n6)) b7 Zu
lemma U9:V dI hQ 6:=a7 (H (I (J b9))) y5
lemma bH:V 5452595205 hQ 4:=a7 (J (G (J b9))) y3
lemma bI:V dK hQ 4:=a7 (I (G (J b9))) y3
lemma bJ:V fo hQ 4:=a7 (G (G (J b9))) y3
lemma Zv:b8 dN 1157640198 6476021761 cY cR 0x8e38e38e3861 8 [] Es hQ=true:=by decide +kernel
lemma M7:V dN hQ 8:=f8 (J (I n6)) (F U9 (F y5 (F y3 (F v8 (F bH (F bI (F Ev (F bJ b7)))))))) Zv
lemma M8:V dt hZ 8:=a7 (H (G (J b9))) M7
lemma Sp:Y a3 (E 2031) 13 (E 2031):=e3 e0 e4 (J (H (J b9))) (a8 (I (H (J b9))) M8)
lemma Sq:Y a3 (E 2039) 13 (E 2039):=e3 e0 e4 (G (H (J b9))) (a8 (H (H (J b9))) U8)
lemma Ch:V dX iv 7:=a7 (J (J (I b9))) v9
lemma Qn:b8 cA dp eh cU 32 33 9 [] Ag iv=true:=by decide +kernel
lemma Sr:Y cA iv 9 []:=i5 (I (I n6)) (F Ch b7) Qn
lemma Ci:V 58240 hV 4:=a7 (I (J (I b9))) v8
lemma Cj:V 29120 hV 4:=a7 (G (J (I b9))) v8
lemma S6:V ea hV 4:=a7 (H (J (I b9))) v8
lemma G4:V dh hJ 6:=a7 (J (I (I b9))) y5
lemma Ck:V el hV 6:=a7 (I (I (I b9))) G4
lemma Qo:b8 eB 45454 16961 eQ eM 0x8228a2 7 [] Ah hV=true:=by decide +kernel
lemma Cl:V eB hV 7:=f8 (G (I n6)) (F Ci (F Cj (F S6 (F Ck b7)))) Qo
lemma Cm:V cH ig 7:=a7 (G (I (I b9))) v9
lemma Cn:V dX ic 7:=a7 (H (I (I b9))) v9
lemma Ss:V dX ig 7:=a7 (J (G (I b9))) Cn
lemma Su:V ed ig 7:=a7 (I (G (I b9))) v9
lemma Co:V gQ hJ 4:=a7 (G (G (I b9))) y4
lemma Vc:V 11995754507 hU 7:=a7 (H (G (I b9))) Cl
abbrev iR:=H (I b9)
lemma Xt:V eL hJ 7:=a7 (J iR) Vc
lemma Dm:V cL hJ 4:=a7 (I iR) y4
lemma Qp:b8 cA dp eh cU dY 0x258a58a28a5962 10 [] Ai ig=true:=by decide +kernel
lemma S7:V cA ig 10:=f8 (H (I n6)) (F (a8 (G iR) Cl) (F (a8 (G iR) S6) (F (a8 (G iR) Cj) (F Cm (F Ss (F Su (F (a8 (H iR) Co) (F (a8 (H iR) Xt) (F (a8 (H iR) Dm) b7))))))))) Qp
lemma Sv:Y cA ig 9 [cI]:=So [cI] (bK (by decide) (S7))
lemma K8:V fe hJ 4:=a7 (J (J (G b9))) H2
lemma z9:V ef hJ 4:=a7 (I (J (G b9))) y4
lemma Qq:b8 dh 150995082 33555009 dD 2080 2210 7 [] Aj ia=true:=by decide +kernel
lemma K9:V dh ia 7:=f8 (J (G n6)) (F (a8 (I iM) K8) (F (a8 (I iM) z9) b7)) Qq
lemma Qr:b8 eL 151040138 33555009 eQ 32 32 8 [] Ak ia=true:=by decide +kernel
lemma Sw:V eL ia 8:=f8 (I (G n6)) (F K9 b7) Qr
lemma Cp:V eB ir 8:=a7 (G (J (G b9))) Sw
lemma Qs:b8 cA dp eh cU 32 32 9 [cD,cI] Al ir=true:=by decide +kernel
lemma Sx:Y cA ir 9 [cD,cI]:=i5 (G (G n6)) (F Cp b7) Qs
lemma Cq:V ed ik 7:=a7 (H (J (G b9))) v9
lemma Qt:b8 cA dp eh cU 32 33 9 iI Am ik=true:=by decide +kernel
lemma Sy:Y cA ik 9 iI:=i5 (H (G n6)) (F Cq b7) Qt
lemma Sz:V 83906880 hV 4:=a7 (J (I (G b9))) y3
lemma Cr:V gM hQ 4:=a7 (I (I (G b9))) v8
lemma Cs:V gM hV 4:=a7 (G (I (G b9))) Cr
lemma Ta:V 201376512 hV 4:=a7 (H (I (G b9))) y3
lemma Qu:b8 cA dp eh cU eG 0x924924922 9 [dA,cD,dJ,cI] An hV=true:=by decide +kernel
lemma Tb:Y cA hV 9 [dA,cD,dJ,cI]:=i5 (J (H n6)) (F Ck (F Ci (F S6 (F Sz (F Cs (F Ta b7)))))) Qu
lemma Tc:Y cA hV 9 iI:=k6 dA (J (G (G b9))) Sy (k5 (I (G (G b9))) Tb)
lemma Td:Y cA hV 9 [cD,cI]:=k6 dJ (G (G (G b9))) Sx (k5 (H (G (G b9))) Tc)
lemma Te:Y cA hV 9 [cI]:=k6 cD (J (H (G b9))) Sv (k5 (I (H (G b9))) Td)
lemma Tf:Y cA hV 9 []:=k6 cI (G (H (G b9))) Sr (k5 (H (H (G b9))) Te)
lemma L2:V cA hV 9:=y6 Tf
lemma L4:V eY iw 9:=a7 (J (J (H b9))) L2
lemma Tg:Y a3 (E 2043) 13 (E 2043):=e3 e0 e4 (I (J (H b9))) (a8 (G (J (H b9))) L4)
lemma Th:Y a3 (E 2045) 13 (E 2045):=e3 e0 e4 (H (J (H b9))) (a8 (J (I (H b9))) L4)
lemma Ti:Y a3 (E 2046) 13 (E 2046):=e3 e0 e4 (I (I (H b9))) (a8 (G (I (H b9))) L4)
lemma Tj:Y a3 iw 13 iw:=e3 e0 e4 (H (I (H b9))) L4
abbrev iN:=G (H b9)
lemma Ct:V dm ij 6:=a7 (J iN) D0
lemma Qv:b8 cC dR dG bR eM 0x8a38a3 9 [] Ao im=true:=by decide +kernel
lemma Tk:Y cC im 9 []:=i5 (I (H n6)) (F (a9 3935 T9) (F (a8 (I iN) D3) (F (a9 3935 M4) (F (a8 (G iN) Ct) b7)))) Qv
lemma Qw:b8 cC dR dG bR 32 33 9 [cE] Ap ia=true:=by decide +kernel
lemma Tl:Y cC ia 9 [cE]:=i5 (G (H n6)) (F K9 b7) Qw
lemma Qx:b8 cC dR dG bR 32 33 9 [bU,cE] Aq ic=true:=by decide +kernel
lemma Tm:Y cC ic 9 [bU,cE]:=i5 (H (H n6)) (F M5 b7) Qx
lemma Da:V dS hQ 6:=a7 (H iN) y5
lemma Qy:b8 cC dR dG bR dB 0x228a3922 9 iE Ar hY=true:=by decide +kernel
abbrev iO:=H (H b9)
lemma Tn:Y cC hY 9 iE:=i5 (J (J n7)) (F (a8 iK G4) (F (a8 iK z9) (F (a9 3966 A0) (F (a8 (J iO) U9) (F (a8 (J iO) Da) b7))))) Qy
lemma Qz:b8 cC dR dG bR fh 0x248a3924922 9 [63,4032,bU,cE] As hJ=true:=by decide +kernel
lemma To:Y cC hJ 9 [63,4032,bU,cE]:=i5 (I (J n7)) (F G4 (F D2 (F K8 (F z9 (F (a9 3967 M4) (F D3 (F S8 b7))))))) Qz
lemma Tp:Y cC hJ 9 iE:=k6 63 (I iO) Tn (k5 (G iO) To)
lemma Tq:Y cC hJ 9 [bU,cE]:=k6 4032 (H iO) Tm (k5 (J (J (J d0))) Tp)
lemma Tr:Y cC hJ 9 [cE]:=k6 bU (I (J (J d0))) Tl (k5 (G (J (J d0))) Tq)
lemma Ts:Y cC hJ 9 []:=k6 cE (H (J (J d0))) Tk (k5 (J (I (J d0))) Tr)
lemma G5:V cC hJ 9:=y6 Ts
lemma C5:V dK hJ 4:=a7 (I (I (J d0))) y4
lemma Cu:c9 fN 5:=f3 (a7 (G (I (J d0))) (d8 T8))
lemma S9:V fy hX 8:=a7 (H (I (J d0))) D1
lemma Tt:V 15267324800 im 8:=a7 (J (G (J d0))) S9
lemma Tu:V dN ij 7:=a7 (I (G (J d0))) H3
lemma T4:V fB hJ 4:=a7 (G (G (J d0))) y4
lemma Dl:V fO hJ 4:=a7 (H (G (J d0))) T4
def Ae:List B:=[⟨15,0x7fff00000001ff,0x10802100880000804020049,0x7fff00000001b6,0x108021008ffff08040201b6,0x10802100880000804020000,0x40040040040040,0,0x40040040040040,0x1001001001001⟩,⟨960,0x7f8000000001fe00,gh,0x7f80000000019800,gg,gi,0x1001001000000,0,0x1001001000000,0x40040040041041⟩,⟨61440,gU,gb,gV,ga,gc,0x1000041041,0,0x1000041041,0x41040041000000⟩,⟨0xf000000,gm,fV,gn,fU,fW,0x40000041041000,0,0x40000041041000,0x1041000000041⟩,⟨0x41001041,fS,gr,fT,fR,gu,0x40000000000,0,0x40000000000,0x41001041041041⟩,⟨0x104004104,gx,fY,gy,fX,fZ,0x40001001041040,0,0x40001001041040,0x1040040000001⟩,⟨0x208008208,gp,gk,gq,gf,gl,0x41000041000000,0,0x41000041000000,0x41000041041⟩]
set_option maxHeartbeats 0 in
lemma Pw:Ae=j9 cG dQ At im:=by rfl
noncomputable abbrev Qh:=C2 cG dQ eb bX cQ
abbrev S2:=p3 bX cQ 0x9a38a59669a4921 11 [] cG Ae
abbrev S0:=S2.flatMap (fun s=>i8 cG bX cQ 10 (true,s))
noncomputable abbrev R6:=F7 cG dQ eb bX cQ 10
set_option maxHeartbeats 0 in
lemma Pc:(S0.take 10).all (R6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pd:(S0.drop 10).all (R6)=true:=by decide +kernel
lemma Qd:S0.all (R6)=true:=l3 Pc Pd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ra:S2.all (Qh 11)=true:=I1 cG dQ eb bX cQ 8 S2 (by decide +kernel) Qd
lemma Cv:V cG im 11:=X0 Pw (G (J n7)) (F (a8 (I iN) G5) (F (a8 (I iN) D3) (F (a8 (G iN) Ct) (F (a8 (I iN) D2) (F (a8 (I iN) C5) (F (a9 3935 Cu) (F (a9 3935 T9) (F Tt (F (a8 (G iN) Tu) (F (a8 (I iN) Dl) b7)))))))))) Ra
abbrev iV:=H (J d0)
lemma Tv:Y a3 iD 13 iD:=e3 e0 e4 (J iV) (a8 (I iV) Cv)
lemma Tw:V cP hZ 6:=a7 (G iV) D0
lemma Tx:V 596379840 hZ 6:=a7 (H iV) D3
abbrev iW:=J (I d0)
lemma Ty:V eK hZ 6:=a7 (J iW) D0
lemma Tz:V 51118272 hZ 4:=a7 (I iW) D2
set_option maxHeartbeats 0 in
lemma Rb:b8 gI 159385770 gK cO cR 0x9658e38e5962 10 [] Au ia=true:=by decide +kernel
lemma Ua:V gI ia 10:=f8 (H (J n7)) (F K9 (F (a8 (I iM) K8) (F (a8 (I iM) U7) (F (a8 (G iM) Tw) (F (a8 (G iM) Tx) (F (a8 (G iM) Ty) (F (a8 (G iM) Tz) (F (a8 (I iM) z9) b7)))))))) Rb
lemma Rc:b8 fv 159561898 gK bX 32 32 11 [] Av ia=true:=by decide +kernel
lemma Cw:V fv ia 11:=f8 (J (I n7)) (F Ua b7) Rc
lemma Ub:Y a3 iC 13 iC:=e3 e0 e4 (G iW) (a8 (H iW) Cw)
lemma Uc:V cK hU 6:=a7 (J (I (I d0))) y5
lemma Rd:b8 dz fQ 6444302337 cY 32 32 7 [] Aw hU=true:=by decide +kernel
lemma Ud:V dz hU 7:=f8 (I (I n7)) (F Uc b7) Rd
lemma Ue:V 187433675 hJ 7:=a7 (I (I (I d0))) Ud
lemma L5:V dC hX 5:=a7 (G (I (I d0))) Ew
lemma Cx:V 3728256 hX 5:=a7 (H (I (I d0))) L5
lemma Re:b8 fd 138 2884161 eH 0 0 4 [] Ax hX=true:=by decide +kernel
lemma Uf:V fd hX 4:=f8 (G (I n7)) b7 Re
lemma Rf:b8 3994575 45454 3949121 cO eI 0x238a2 8 [] Ay hX=true:=by decide +kernel
lemma Ug:V 3994575 hX 8:=f8 (H (I n7)) (F L5 (F Cx (F Uf b7))) Rf
set_option maxHeartbeats 0 in
lemma Rg:b8 cZ dp fq cV eG 0x8a28a5963 11 [] Az hX=true:=by decide +kernel
abbrev iT:=G (I d0)
lemma Cy:V cZ hX 11:=f8 (J (G n7)) (F (a8 (J iT) Ue) (F Cx (F L5 (F D1 (F S9 (F Ug b7)))))) Rg
lemma Uh:Y a3 iB 13 iB:=e3 e0 e4 (I iT) (a8 (G iT) Cy)
abbrev iU:=H (I d0)
lemma Ui:Y a3 iA 13 iA:=e3 e0 e4 (H iT) (a8 (J iU) S7)
lemma Uj:V ed ic 7:=a7 (I iU) v9
lemma Rh:b8 dx 1291891072 15065956928 bR eI 0x228a2 10 [] Ba ic=true:=by decide +kernel
lemma Cz:V dx ic 10:=f8 (I (G n7)) (F M5 (F Uj (F Cn b7))) Rh
lemma Uk:Y a3 iz 13 iz:=e3 e0 e4 (G iU) (a8 (H iU) Cz)
abbrev iX:=J (G d0)
lemma Ul:c9 11811205835 6:=f3 (a7 (J iX) (d8 H1))
lemma Ri:b8 eB 45454 16961 eQ 32 32 6 [] Bb N=true:=by decide +kernel
lemma L6:c9 eB 6:=o5 (G (G n7)) (F s0 b7) Ri
lemma Rw:b8 20805 4356 16449 511 0 0 3 [] Bp N=true:=by decide +kernel
lemma Vo:c9 20805 3:=o5 (H (G n7)) b7 Rw
lemma Rx:b8 29127 12678 16449 eH 32 32 4 [] Bq N=true:=by decide +kernel
lemma Vp:c9 29127 4:=o5 (J (H n7)) (F Vo b7) Rx
lemma Rk:b8 fk 1073741830 6442450945 511 0 0 3 [] Bd N=true:=by decide +kernel
lemma Db:c9 fk 3:=o5 (I (H n7)) b7 Rk
lemma Rj:b8 dO 1073787278 15032402497 bR cR 0x9238218628a2 8 [] Bc N=true:=by decide +kernel
lemma T0:c9 dO 8:=o5 (G (H n7)) (F T8 (F Cu (F A0 (F Ul (F L6 (F U0 (F Vp (F Db b7)))))))) Rj
lemma Rl:b8 gO gP 33571328 0x7ffffff 2080 2210 7 [] Be hY=true:=by decide +kernel
lemma Um:V gO hY 7:=f8 (H (H n7)) (F (a8 iK z9) (F (a8 iK H4) b7)) Rl
lemma Rm:b8 fJ gP 15065956864 0x3fffffffffffff 32 32 8 [] Bf hY=true:=by decide +kernel
lemma Un:V fJ hY 8:=f8 (J (J n8)) (F Um b7) Rm
def Af:List B:=[⟨960,0x7f8000000001fe00,gh,0x7f80000000019800,gg,gi,gC,0,gC,0x40001000000041000041⟩,⟨61440,gU,gb,gV,ga,gc,0x41040000040041041,0,0x41040000040041041,0x1041000001041001000000⟩,⟨0xf000000,gm,fV,gn,fU,fW,gE,0,gE,0x40040001040040041041⟩,⟨0x3c0000000,0xe0000000000000f800000000,0x18c7318e666318e482411124,0xe00000000000001800000000,0xf8c7318e6663181c82411124,0x18c7318e6663180482411124,hH,0,hH,0x1040041040001001041001⟩,⟨0x41001041,fS,gr,fT,fR,gu,gT,0,gT,0x1001041041001001041041⟩,⟨0x104004104,gx,fY,gy,fX,fZ,0x41000001040001040,0,0x41000001040001040,0x1041000041040001040001⟩,⟨0x208008208,gp,gk,gq,gf,gl,gD,0,gD,0x40001000000041001041⟩]
set_option maxHeartbeats 0 in
lemma Px:Af=j9 cG dQ Bg hY:=by rfl
noncomputable abbrev Qi:=C2 cG dQ eb bX bZ
abbrev S3:=p3 bX bZ gw 11 [] cG Af
abbrev K3:=S3.flatMap (fun s=>i8 cG bX bZ 10 (true,s))
noncomputable abbrev K2:=F7 cG dQ eb bX bZ 10
set_option maxHeartbeats 0 in
lemma Pe:(K3.take 4).all (K2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pf:((K3.drop 4).take 8).all (K2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pg:(K3.drop 12).all (K2)=true:=by decide +kernel
lemma Qe:K3.all (K2)=true:=l3 Pe (b6 Pf Pg)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rn:S3.all (Qi 11)=true:=I1 cG dQ eb bX bZ 8 S3 (by decide +kernel) Qe
lemma Dc:V cG hY 11:=X0 Px (I (J n8)) (F (a8 iK G5) (F (a8 iK G4) (F (a8 (J iO) Da) (F (a8 (J iO) U9) (F (a9 3966 T0) (F (a8 iK z9) (F (a8 iK C5) (F (a8 iK H4) (F v9 (F (a9 3966 Db) (F (a9 3966 A0) (F (a8 (J iO) Ey) (F (a8 (J iO) v8) (F Un (F (a8 (J iO) y5) b7))))))))))))))) Rn
lemma Uo:Y a3 iy 13 iy:=e3 e0 e4 (I iX) (a8 (G iX) Dc)
lemma Up:c9 31138633565 8:=f3 (a7 (H iX) (d8 T0))
lemma Dd:c9 fD 8:=f3 (a7 (J (I (G d0))) (d8 H0))
lemma De:c9 fC 8:=f3 (a7 (I (I (G d0))) (d8 Dd))
lemma Uq:c9 57811402805 8:=f3 (a7 (G (I (G d0))) (d8 H0))
lemma Df:c9 dZ 8:=f3 (a7 (H (I (G d0))) (d8 A3))
abbrev iY:=G (G d0)
lemma Ur:c9 903303221 8:=f3 (a7 (J iY) (d8 A3))
lemma Us:c9 119304192 4:=f3 (a7 (I iY) (d8 w3))
lemma Ro:b8 fM 1157640192 6477856768 cY 32 32 5 [] Bh N=true:=by decide +kernel
lemma Ut:c9 fM 5:=o5 (G (J n8)) (F Us b7) Ro
lemma T1:c9 eT 5:=f3 (a7 (G iY) (d8 Ut))
lemma Rp:b8 cN eP eE cO dB 0x228e28e2 8 [] Bi hX=true:=by decide +kernel
lemma Uu:Y cN hX 8 []:=i5 (H (J n8)) (F (a9 3959 y7) (F (a9 3959 w3) (F (a9 3959 T1) (F (a8 (J iT) C5) (F L5 b7))))) Rp
lemma Rq:b8 cN eP eE cO dB gj 8 [cB] Bj hY=true:=by decide +kernel
lemma Uv:Y cN hY 8 [cB]:=i5 (J (I n8)) (F (a9 3966 y7) (F (a9 3966 w3) (F (a9 3966 T1) (F (a8 iK C5) (F (a8 (J iO) y5) b7))))) Rq
lemma Rr:b8 cN eP eE cO dB gj 8 [63,cB] Bk hJ=true:=by decide +kernel
lemma Uw:Y cN hJ 8 [63,cB]:=i5 (I (I n8)) (F (a9 3967 y7) (F (a9 3967 w3) (F (a9 3967 T1) (F C5 (F (a9 3967 D4) b7))))) Rr
lemma Ux:Y cN hJ 8 [cB]:=k6 63 (I iO) Uv (k5 (I iP) Uw)
lemma Uy:Y cN hJ 8 []:=k6 cB (H iY) Uu (k5 (H iP) Ux)
lemma Dg:V cN hJ 8:=y6 Uy
lemma Uz:V 56922430784 ie 8:=a7 (J (H (G d0))) Dg
lemma Va:V 56922427445 ie 8:=a7 (I (H (G d0))) Dg
lemma Vb:V dx hJ 9:=a7 (G (H (G d0))) M6
lemma T2:V cA hJ 9:=a7 (H (H (G d0))) L2
lemma Rs:b8 cZ dp fq cV eI 0x21860 10 [] Bl hX=true:=by decide +kernel
lemma Vd:Y cZ hX 10 []:=i5 (G (I n8)) (F (a8 (J iT) T2) (F S9 (F D1 b7))) Rs
lemma Rt:b8 cZ dp fq cV 32 32 10 [cB] Bm hJ=true:=by decide +kernel
lemma Ve:Y cZ hJ 10 [cB]:=i5 (H (I n8)) (F T2 b7) Rt
lemma Vf:Y cZ hJ 10 []:=k6 cB (H iY) Vd (k5 (H iP) Ve)
lemma Vg:V cZ hJ 10:=y6 Vf
lemma Dh:V gN ie 10:=a7 (J (J (H d0))) Vg
lemma G6:V ei ie 9:=a7 (I (J (H d0))) G5
lemma L9:c9 fa 5:=f3 (a7 (G (J (H d0))) (d8 s0))
lemma M0:c9 fc 5:=f3 (a7 (H (J (H d0))) (d8 s0))
lemma M1:c9 fb 6:=f3 (a7 (J (I (H d0))) (d8 L6))
lemma M2:c9 eZ 6:=f3 (a7 (I (I (H d0))) (d8 L6))
lemma Ru:b8 cX eo en dq cQ 0x8e38618a28a28a3 8 [] Bn hQ=true:=by decide +kernel
lemma Vh:Y cX hQ 8 []:=i5 (J (G n8)) (F (a9 4094 G7) (F (a9 4094 v6) (F (a9 4094 v7) (F (a9 4094 L9) (F (a9 4094 C9) (F (a9 4094 M0) (F (a9 4094 M1) (F (a9 4094 M2) (F U3 (F Cr b7)))))))))) Ru
lemma Rv:b8 cX eo en dq dY 0x238618a28a28a3 8 [63] Bo hV=true:=by decide +kernel
lemma Vi:Y cX hV 8 [63]:=i5 (I (G n8)) (F (a9 4091 G7) (F (a9 4091 v6) (F (a9 4091 v7) (F (a9 4091 L9) (F (a9 4091 C9) (F (a9 4091 M0) (F (a9 4091 M1) (F (a9 4091 M2) (F Cs b7))))))))) Rv
lemma Sc:b8 cX eo en dq dY 0x1f8618a28a28a3 8 [63,dE] Bv hZ=true:=by decide +kernel
lemma Xu:Y cX hZ 8 [63,dE]:=i5 (G (G n8)) (F (a9 4079 G7) (F (a9 4079 v6) (F (a9 4079 v7) (F (a9 4079 L9) (F (a9 4079 C9) (F (a9 4079 M0) (F (a9 4079 M1) (F (a9 4079 M2) (F M8 b7))))))))) Sc
lemma Sd:b8 cX eo en dq cR 0x8618a28a28a3 8 [63,dE,bU] Bw N=true:=by decide +kernel
lemma Xv:Y cX N 8 [63,dE,bU]:=i5 (H (G n8)) (F (d8 G7) (F (d8 v6) (F (d8 v7) (F (d8 L9) (F (d8 C9) (F (d8 M0) (F (d8 M1) (F (d8 M2) b7)))))))) Sd
lemma Vj:Y cX N 8 [63,dE]:=k6 bU (G (I (H d0))) Xu (k5 (H (I (H d0))) Xv)
lemma Vk:Y cX N 8 [63]:=k6 dE (J (G (H d0))) Vi (k5 (I (G (H d0))) Vj)
lemma Vl:Y cX N 8 []:=k6 63 (J iP) Vh (k5 (G (G (H d0))) Vk)
lemma Di:c9 cX 8:=f3 (y6 Vl)
lemma Dj:c9 fH 8:=f3 (a7 (H (G (H d0))) (d8 Di))
lemma Dk:c9 eK 5:=f3 (a7 (J (H (H d0))) (d8 u3))
lemma Vm:c9 469878528 5:=f3 (a7 (I (H (H d0))) (d8 C8))
lemma Vn:c9 238608384 4:=f3 (a7 (G (H (H d0))) (d8 w3))
lemma Xw:c9 dO 8:=f3 (a7 (I (J (J c4))) (d8 Up))
lemma Xx:c9 46903590955 8:=f3 (a7 (G (J (J c4))) (d8 De))
lemma Xy:c9 42540468672 8:=f3 (a7 (H (J (J c4))) (d8 Dd))
lemma Xz:c9 dw 8:=f3 (a7 (J (I (J c4))) (d8 Uq))
lemma Ya:c9 bW 8:=f3 (a7 (I (I (J c4))) (d8 Ur))
lemma Yb:V 41886316992 hJ 8:=a7 (G (I (J c4))) Uz
lemma Yc:V cN hJ 8:=a7 (H (I (J c4))) Va
lemma Yd:V cZ hJ 10:=a7 (J (G (J c4))) Dh
lemma Xo:V 50344128 hJ 4:=a7 (I (G (J c4))) T4
lemma Xp:V 117469184 hJ 4:=a7 (G (G (J c4))) U2
def R8:List B:=[⟨47,0x1ffffffffff000000000000007fff,0x10080004008020080000804020000000000020004000020001111,0x1ffffffffff000000000000006eee,0x1008000400802008000080403ffffffffff020004000020006eee,0x10080004008020080000804020000000000020004000020000000,eN,0,eN,0x41041000000001001000041041041040040040040041001⟩,⟨3008,0x1ffffffe000000000000000000001fff8000,0x20203004180300403002000000000c0100c03041008002046318200,0x1ffffffe0000000000000000000019ce0000,0x20203004180300403003ffffffe00c0100c03041008002059ce0200,0x20203004180300403002000000000c0100c03041008002040000200,ev,0,ev,0x1041041040040001001001041001001001001041⟩,⟨0x2f000,0x3fffffffffe000000000000000000000000fffe0000000,0x4040000820000000000001000040100200004000080024280400020,0x3fffffffffe000000000000000000000000dbd60000000,0x4040000823fffffffffe010000401002000040000800dbd60400020,0x4040000820000000000001000040100200004000080000000400020,ex,0,ex,0x41041041000041001000041040041041041000001000⟩,⟨0xbc0000,0x3fc000000000000000000000000000000003f00000000000,0x38381c070003c0381c01c1e038381e01c07038082110f08500820442,0x3fc000000000000000000000000000000003000000000000,0x38381c073fc3c0381c01c1e038381e01c07038082113008500820442,0x38381c070003c0381c01c1e038381e01c07038082110008500820442,eA,0,eA,0x40000000000000000041040040000040041041041040000⟩,⟨0x2f000000,0x1ffffffc0000000000000000000000000000001fffc000000000000,0xc0000000040400c020060200c040200601804000c661040808042004,0x1ffffffc0000000000000000000000000000001399c000000000000,0xc1ffffffc40400c020060200c040200601804001399d040808042004,0xc0000000040400c020060200c0402006018040000001040808042004,eR,0,eR,0x41041040041041040041000000041041000041041040041⟩,⟨0xbc0000000,0xfe000000000000000000000000000000000000fe0000000000000000,0x1c0e07838380701c0781c070381c0380e0380f10802091011084888,0xfe0000000000000000000000000000000000000e0000000000000000,0xffc0e07838380701c0781c070381c0380e03800f0802091011084888,0x1c0e07838380701c0781c070381c0380e0380010802091011084888,eu,0,eu,0x1000000001000041040041001041000041041040⟩,⟨0x41041041,0xfe00007fc0000000007fe00000000000000000fe007c0001e0000000,0xb058000c0580e058000280c0a02405014090e001c100162109111,0xfe00007fc0000000007fe00000000000000000f00060000080000000,0xfe0b05ffc0c0580e05ffe0280c0a0240501409f00060100082109111,0xb058000c0580e058000280c0a0240501409000000100002109111,eJ,0,eJ,0x41040041040040001000041041041041041040041041041⟩,⟨0x104104104,0xff800000000000000007fc0000000ffc00000f80000001f000f0,0x14a40012921102204810889000948911200094200980424281c000e0,0xff800000000000000007fc0000000ffc00000600000000300010,0x14a4ff929211022048108897fc9489112ffc94200600424280300010,0x14a40012921102204810889000948911200094200000424280000000,ew,0,ew,0x1040001040000001000041041041041041041001000⟩,⟨0x208208208,0x1ff0000000007fe000000000000003ff0000001f00001e000000f00,0x2200522461222000922131022121108004492241300081a004210e00,0x1ff0000000007fe000000000000003ff0000000c000004000000100,0x23ff5224612227fe92213102212110bff4492240c000804004210100,0x22005224612220009221310221211080044922400000800004210000,ey,0,ey,0x1000000000001040040001001041041000001000041041⟩,⟨eG,0x3ffff80000001ff80001ffc0000000000003fe001e007000,0x810080400000048120440004824000240902408084430c0018006000,0x3ffff80000001ff80001ffc0000000000000f20006001000,0x810080403ffffc8120441ffc8241ffe4090240808440f20006001000,0x81008040000004812044000482400024090240808440000000000000,ez,0,ez,0x40000000000000000041040000000000041041041040000⟩]
set_option maxHeartbeats 0 in
lemma Py:R8=j9 bQ bV Br ib:=by rfl
noncomputable abbrev Qj:=C2 bQ bV bT aN bL
abbrev S4:List g6:=[⟨0,Nat.sub es (e6 R8),R8⟩]
abbrev c7:=S4.flatMap (fun s=>i8 bQ aN bL 12 (true,s))
noncomputable abbrev f5:=F7 bQ bV bT aN bL 12
noncomputable abbrev b4:=F7 bQ bV bT aN bL 11
abbrev v0:=(c7.take 1).flatMap (i8 bQ aN bL 11)
set_option maxHeartbeats 0 in
lemma Ku:(v0.take 1).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kv:((v0.drop 1).take 4).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kw:((v0.drop 5).take 3).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kx:((v0.drop 8).take 3).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ky:((v0.drop 11).take 3).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kz:((v0.drop 14).take 8).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma La:((v0.drop 22).take 7).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lb:(v0.drop 29).all (b4)=true:=by decide +kernel
lemma Mn:v0.all (b4)=true:=l3 Ku (b6 Kv (b6 Kw (b6 Kx (b6 Ky (b6 Kz (b6 La Lb))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ph:(c7.take 1).all (f5)=true:=m4 bQ bV bT aN bL 9 (c7.take 1) (by decide +kernel) Mn
abbrev B6:=((c7.drop 1).take 1).flatMap (i8 bQ aN bL 11)
set_option maxHeartbeats 0 in
lemma Lg:(B6.take 5).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lh:((B6.drop 5).take 5).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Li:((B6.drop 10).take 3).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lj:((B6.drop 13).take 5).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lk:(B6.drop 18).all (b4)=true:=by decide +kernel
lemma Mo:B6.all (b4)=true:=l3 Lg (b6 Lh (b6 Li (b6 Lj Lk)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pi:((c7.drop 1).take 1).all (f5)=true:=m4 bQ bV bT aN bL 9 ((c7.drop 1).take 1) (by decide +kernel) Mo
abbrev B7:=((c7.drop 2).take 1).flatMap (i8 bQ aN bL 11)
set_option maxHeartbeats 0 in
lemma Lq:(B7.take 8).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lr:((B7.drop 8).take 6).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ls:((B7.drop 14).take 4).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lt:((B7.drop 18).take 9).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lu:(B7.drop 27).all (b4)=true:=by decide +kernel
lemma Mp:B7.all (b4)=true:=l3 Lq (b6 Lr (b6 Ls (b6 Lt Lu)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pj:((c7.drop 2).take 1).all (f5)=true:=m4 bQ bV bT aN bL 9 ((c7.drop 2).take 1) (by decide +kernel) Mp
set_option maxHeartbeats 0 in
lemma Pk:((c7.drop 3).take 1).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pl:((c7.drop 4).take 1).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pm:((c7.drop 5).take 1).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pn:((c7.drop 6).take 2).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Po:((c7.drop 8).take 1).all (f5)=true:=by decide +kernel
abbrev F5:=((c7.drop 9).take 1).flatMap (i8 bQ aN bL 11)
set_option maxHeartbeats 0 in
lemma Lx:(F5.take 5).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ly:((F5.drop 5).take 5).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lz:((F5.drop 10).take 10).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ma:(F5.drop 20).all (b4)=true:=by decide +kernel
lemma Mq:F5.all (b4)=true:=l3 Lx (b6 Ly (b6 Lz Ma))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pp:((c7.drop 9).take 1).all (f5)=true:=m4 bQ bV bT aN bL 9 ((c7.drop 9).take 1) (by decide +kernel) Mq
abbrev R0:=((c7.drop 10).take 1).flatMap (i8 bQ aN bL 11)
set_option maxHeartbeats 0 in
lemma Mb:(R0.take 9).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mc:(R0.drop 9).all (b4)=true:=by decide +kernel
lemma Mr:R0.all (b4)=true:=l3 Mb Mc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pq:((c7.drop 10).take 1).all (f5)=true:=m4 bQ bV bT aN bL 9 ((c7.drop 10).take 1) (by decide +kernel) Mr
abbrev F2:=((c7.drop 11).take 1).flatMap (i8 bQ aN bL 11)
set_option maxHeartbeats 0 in
lemma Ig:(F2.take 10).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ih:((F2.drop 10).take 3).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ii:((F2.drop 13).take 10).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ij:(F2.drop 23).all (b4)=true:=by decide +kernel
lemma Lc:F2.all (b4)=true:=l3 Ig (b6 Ih (b6 Ii Ij))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma No:((c7.drop 11).take 1).all (f5)=true:=m4 bQ bV bT aN bL 9 ((c7.drop 11).take 1) (by decide +kernel) Lc
set_option maxHeartbeats 0 in
lemma Np:((c7.drop 12).take 1).all (f5)=true:=by decide +kernel
abbrev A9:=((c7.drop 13).take 1).flatMap (i8 bQ aN bL 11)
set_option maxHeartbeats 0 in
lemma Ik:(A9.take 10).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Il:((A9.drop 10).take 5).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Im:((A9.drop 15).take 5).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma In:((A9.drop 20).take 18).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Io:(A9.drop 38).all (b4)=true:=by decide +kernel
lemma Ld:A9.all (b4)=true:=l3 Ik (b6 Il (b6 Im (b6 In Io)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nq:((c7.drop 13).take 1).all (f5)=true:=m4 bQ bV bT aN bL 9 ((c7.drop 13).take 1) (by decide +kernel) Ld
set_option maxHeartbeats 0 in
lemma Nr:((c7.drop 14).take 1).all (f5)=true:=by decide +kernel
abbrev F3:=((c7.drop 15).take 1).flatMap (i8 bQ aN bL 11)
set_option maxHeartbeats 0 in
lemma Ip:(F3.take 3).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Iq:((F3.drop 3).take 3).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ir:((F3.drop 6).take 11).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Is:(F3.drop 17).all (b4)=true:=by decide +kernel
lemma Le:F3.all (b4)=true:=l3 Ip (b6 Iq (b6 Ir Is))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ns:((c7.drop 15).take 1).all (f5)=true:=m4 bQ bV bT aN bL 9 ((c7.drop 15).take 1) (by decide +kernel) Le
set_option maxHeartbeats 0 in
lemma Nt:((c7.drop 16).take 1).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nu:((c7.drop 17).take 1).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nv:((c7.drop 18).take 1).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nw:((c7.drop 19).take 2).all (f5)=true:=by decide +kernel
abbrev F4:=((c7.drop 21).take 1).flatMap (i8 bQ aN bL 11)
set_option maxHeartbeats 0 in
lemma It:(F4.take 10).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Iu:((F4.drop 10).take 5).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Iv:((F4.drop 15).take 15).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Iw:(F4.drop 30).all (b4)=true:=by decide +kernel
lemma Lf:F4.all (b4)=true:=l3 It (b6 Iu (b6 Iv Iw))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nx:((c7.drop 21).take 1).all (f5)=true:=m4 bQ bV bT aN bL 9 ((c7.drop 21).take 1) (by decide +kernel) Lf
abbrev t7:=((c7.drop 22).take 1).flatMap (i8 bQ aN bL 11)
set_option maxHeartbeats 0 in
lemma Ix:(t7.take 1).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Iy:((t7.drop 1).take 3).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Iz:((t7.drop 4).take 2).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ja:((t7.drop 6).take 5).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jb:((t7.drop 11).take 2).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jc:((t7.drop 13).take 8).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jd:((t7.drop 21).take 1).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Je:((t7.drop 22).take 14).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jf:(t7.drop 36).all (b4)=true:=by decide +kernel
lemma Ll:t7.all (b4)=true:=l3 Ix (b6 Iy (b6 Iz (b6 Ja (b6 Jb (b6 Jc (b6 Jd (b6 Je Jf)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ny:((c7.drop 22).take 1).all (f5)=true:=m4 bQ bV bT aN bL 9 ((c7.drop 22).take 1) (by decide +kernel) Ll
abbrev u7:=((c7.drop 23).take 1).flatMap (i8 bQ aN bL 11)
set_option maxHeartbeats 0 in
lemma Jg:(u7.take 6).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jh:((u7.drop 6).take 2).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ji:((u7.drop 8).take 5).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jj:((u7.drop 13).take 2).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jk:((u7.drop 15).take 9).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jl:((u7.drop 24).take 1).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jm:((u7.drop 25).take 18).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jn:(u7.drop 43).all (b4)=true:=by decide +kernel
lemma Lm:u7.all (b4)=true:=l3 Jg (b6 Jh (b6 Ji (b6 Jj (b6 Jk (b6 Jl (b6 Jm Jn))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nz:((c7.drop 23).take 1).all (f5)=true:=m4 bQ bV bT aN bL 9 ((c7.drop 23).take 1) (by decide +kernel) Lm
set_option maxHeartbeats 0 in
lemma Oa:((c7.drop 24).take 1).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ob:((c7.drop 25).take 1).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oc:((c7.drop 26).take 2).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Od:((c7.drop 28).take 1).all (f5)=true:=by decide +kernel
abbrev x3:=((c7.drop 29).take 1).flatMap (i8 bQ aN bL 11)
set_option maxHeartbeats 0 in
lemma Jo:(x3.take 2).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jp:((x3.drop 2).take 2).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jq:((x3.drop 4).take 3).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jr:((x3.drop 7).take 5).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Js:((x3.drop 12).take 4).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jt:((x3.drop 16).take 16).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ju:(x3.drop 32).all (b4)=true:=by decide +kernel
lemma Ln:x3.all (b4)=true:=l3 Jo (b6 Jp (b6 Jq (b6 Jr (b6 Js (b6 Jt Ju)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oe:((c7.drop 29).take 1).all (f5)=true:=m4 bQ bV bT aN bL 9 ((c7.drop 29).take 1) (by decide +kernel) Ln
abbrev B0:=((c7.drop 30).take 1).flatMap (i8 bQ aN bL 11)
set_option maxHeartbeats 0 in
lemma Jv:(B0.take 7).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jw:((B0.drop 7).take 9).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jx:((B0.drop 16).take 22).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jy:((B0.drop 38).take 6).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jz:(B0.drop 44).all (b4)=true:=by decide +kernel
lemma Lo:B0.all (b4)=true:=l3 Jv (b6 Jw (b6 Jx (b6 Jy Jz)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Of:((c7.drop 30).take 1).all (f5)=true:=m4 bQ bV bT aN bL 9 ((c7.drop 30).take 1) (by decide +kernel) Lo
abbrev B1:=((c7.drop 31).take 1).flatMap (i8 bQ aN bL 11)
set_option maxHeartbeats 0 in
lemma Ka:(B1.take 8).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kb:((B1.drop 8).take 2).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kc:((B1.drop 10).take 11).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kd:((B1.drop 21).take 8).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ke:(B1.drop 29).all (b4)=true:=by decide +kernel
lemma Lp:B1.all (b4)=true:=l3 Ka (b6 Kb (b6 Kc (b6 Kd Ke)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Og:((c7.drop 31).take 1).all (f5)=true:=m4 bQ bV bT aN bL 9 ((c7.drop 31).take 1) (by decide +kernel) Lp
set_option maxHeartbeats 0 in
lemma Oh:((c7.drop 32).take 1).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oi:((c7.drop 33).take 1).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oj:((c7.drop 34).take 2).all (f5)=true:=by decide +kernel
abbrev B2:=((c7.drop 36).take 1).flatMap (i8 bQ aN bL 11)
set_option maxHeartbeats 0 in
lemma Kf:(B2.take 7).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kg:((B2.drop 7).take 8).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kh:((B2.drop 15).take 6).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ki:((B2.drop 21).take 15).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kj:(B2.drop 36).all (b4)=true:=by decide +kernel
lemma Lv:B2.all (b4)=true:=l3 Kf (b6 Kg (b6 Kh (b6 Ki Kj)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ok:((c7.drop 36).take 1).all (f5)=true:=m4 bQ bV bT aN bL 9 ((c7.drop 36).take 1) (by decide +kernel) Lv
set_option maxHeartbeats 0 in
lemma Ol:((c7.drop 37).take 1).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Om:((c7.drop 38).take 1).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma On:((c7.drop 39).take 4).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oo:((c7.drop 43).take 6).all (f5)=true:=by decide +kernel
abbrev Q6:=((c7.drop 49).take 1).flatMap (i8 bQ aN bL 11)
set_option maxHeartbeats 0 in
lemma Kk:(Q6.take 16).all (b4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kl:(Q6.drop 16).all (b4)=true:=by decide +kernel
lemma Lw:Q6.all (b4)=true:=l3 Kk Kl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Op:((c7.drop 49).take 1).all (f5)=true:=m4 bQ bV bT aN bL 9 ((c7.drop 49).take 1) (by decide +kernel) Lw
set_option maxHeartbeats 0 in
lemma Oq:((c7.drop 50).take 1).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Os:((c7.drop 51).take 1).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ot:((c7.drop 52).take 1).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ou:((c7.drop 53).take 1).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ov:((c7.drop 54).take 2).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ow:((c7.drop 56).take 1).all (f5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ox:(c7.drop 57).all (f5)=true:=by decide +kernel
lemma Qf:c7.all (f5)=true:=l3 Ph (b6 Pi (b6 Pj (b6 Pk (b6 Pl (b6 Pm (b6 Pn (b6 Po (b6 Pp (b6 Pq (b6 No (b6 Np (b6 Nq (b6 Nr (b6 Ns (b6 Nt (b6 Nu (b6 Nv (b6 Nw (b6 Nx (b6 Ny (b6 Nz (b6 Oa (b6 Ob (b6 Oc (b6 Od (b6 Oe (b6 Of (b6 Og (b6 Oh (b6 Oi (b6 Oj (b6 Ok (b6 Ol (b6 Om (b6 On (b6 Oo (b6 Op (b6 Oq (b6 Os (b6 Ot (b6 Ou (b6 Ov (b6 Ow Ox)))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ry:S4.all (Qj 13)=true:=I1 bQ bV bT aN bL 10 S4 (by decide +kernel) Qf
abbrev iJ:=H (G (J c4))
lemma Nj:Y bQ ib 13 ib:=V3 Py (J (H n8)) (F (a8 iJ G4) (F (a8 iJ D3) (F (a9 2943 Xw) (F (a9 2943 Xx) (F (a9 2943 Xy) (F (a9 2943 Xz) (F (a9 2943 Df) (F (a9 2943 Ya) (F (a8 iJ Yb) (F (a8 iJ Yc) (F (a8 iJ Vb) (F (a8 iJ Yd) (F (a8 iJ G5) (F (a9 2943 Dj) (F (a9 2943 L6) (F (a9 2943 D4) (F (a9 2943 A0) (F (a9 2943 y7) (F (a9 2943 u3) (F (a9 2943 Dk) (F (a8 iJ C5) (F (a8 iJ Co) (F (a8 iJ z9) (F (a8 iJ S8) (F (a8 iJ T4) (F (a8 iJ Xo) (F (a8 iJ Dl) (F (a8 iJ Xp) (F (a8 iJ H4) (F (a8 iJ Dm) (F (a8 iJ K8) (F (a9 2943 r8) b7)))))))))))))))))))))))))))))))) Ry
lemma Vr:Y a3 (E 3039) 13 (E 3039):=e3 e0 e4 (J (H (J c4))) (a8 (I (H (J c4))) G6)
lemma Vs:Y a3 (E 3055) 13 (E 3055):=e3 e0 e4 (G (H (J c4))) (a8 (H (H (J c4))) G6)
lemma Vt:Y a3 io 13 io:=e3 e0 e4 (J (J (I c4))) Ex
lemma Vu:Y a3 ix 13 ix:=e3 e0 e4 (I (J (I c4))) (a8 (G (J (I c4))) Dh)
lemma Vv:Y a3 (E 3069) 13 (E 3069):=e3 e0 e4 (H (J (I c4))) (a8 (J (I (I c4))) G6)
lemma Vw:Y a3 (E 3070) 13 (E 3070):=e3 e0 e4 (I (I (I c4))) (a8 (G (I (I c4))) G6)
lemma Vx:Y a3 ie 13 ie:=e3 e0 e4 (H (I (I c4))) G6
lemma Vy:Y a3 (E 3551) 13 (E 3551):=e3 e0 e4 (J (G (I c4))) (a8 (I (G (I c4))) H5)
lemma M3:V dZ it 9:=a7 (G (G (I c4))) M6
lemma Vz:Y a3 (E 3567) 13 (E 3567):=e3 e0 e4 (H (G (I c4))) (a8 (J (H (I c4))) M3)
lemma Wa:Y a3 (E 3575) 13 (E 3575):=e3 e0 e4 (I (H (I c4))) (a8 (G (H (I c4))) M3)
lemma Wb:Y a3 iv 13 iv:=e3 e0 e4 (H (H (I c4))) Ch
lemma Wc:Y a3 (E 3581) 13 (E 3581):=e3 e0 e4 (J (J (G c4))) (a8 (I (J (G c4))) M3)
lemma Wd:V 9663677001 hQ 4:=a7 (G (J (G c4))) D2
lemma We:V 13958696973 hQ 6:=a7 (H (J (G c4))) y5
lemma Rz:b8 fG 1073812736 21474852928 dD 0 0 6 [] Bs ix=true:=by decide +kernel
lemma Wf:V fG ix 6:=f8 (I (H n8)) b7 Rz
abbrev iZ:=I (G c4)
lemma Wg:V el iu 6:=a7 (J iZ) Wf
lemma Sa:b8 dP 1073778956 12884918849 dH eI 0x21863 8 [] Bt iu=true:=by decide +kernel
lemma Wh:V dP iu 8:=f8 (G (H n8)) (F (a8 (I iZ) Wd) (F (a8 (I iZ) We) (F Wg b7))) Sa
lemma Wi:Y a3 iu 13 iu:=e3 e0 e4 (G iZ) Wh
lemma Wj:Y a3 it 13 it:=e3 e0 e4 (H iZ) M3
lemma Wk:Y a3 (E 3807) 13 (E 3807):=e3 e0 e4 (J (G (G c4))) (a8 (I (G (G c4))) H5)
lemma Wl:Y a3 (E 3823) 13 (E 3823):=e3 e0 e4 (G (G (G c4))) (a8 (H (G (G c4))) M8)
lemma Wm:Y a3 (E 3831) 13 (E 3831):=e3 e0 e4 (J (H (G c4))) (a8 (I (H (G c4))) U8)
lemma Wn:Y a3 ir 13 ir:=e3 e0 e4 (G (H (G c4))) Cp
lemma T3:V fj ii 8:=a7 (H (H (G c4))) M7
lemma Wo:Y a3 (E 3837) 13 (E 3837):=e3 e0 e4 (J (J (H c4))) (a8 (I (J (H c4))) T3)
lemma Wp:Y a3 (E 3838) 13 (E 3838):=e3 e0 e4 (G (J (H c4))) (a8 (H (J (H c4))) M7)
lemma Wq:V 486659933 (E 3839) 9:=a7 (J (I (H c4))) L2
lemma Wr:Y a3 (E 3839) 13 (E 3839):=e3 e0 e4 (I (I (H c4))) Wq
lemma Ws:Y a3 im 13 im:=e3 e0 e4 (G (I (H c4))) (a8 (I iN) G5)
lemma Wt:Y a3 ia 13 ia:=e3 e0 e4 (H (I (H c4))) K9
lemma Wu:Y a3 hX 13 hX:=e3 e0 e4 (J (G (H c4))) D1
lemma Wv:Y a3 ig 13 ig:=e3 e0 e4 (I (G (H c4))) Cm
lemma Ww:Y a3 ic 13 ic:=e3 e0 e4 (G (G (H c4))) M5
lemma Wx:Y a3 hY 13 hY:=e3 e0 e4 (H (G (H c4))) v9
lemma Wy:Y a3 hJ 13 hJ:=e3 e0 e4 (J (H (H c4))) T2
lemma Wz:Y a3 (E 3999) 13 (E 3999):=e3 e0 e4 (I (H (H c4))) (a8 (G (H (H c4))) H5)
lemma Xa:Y a3 iq 13 iq:=e3 e0 e4 (H (H (H c4))) Ez
lemma Xb:Y a3 il 13 il:=e3 e0 e4 (n9 (J q0)) Fa
lemma Xc:Y a3 ik 13 ik:=e3 e0 e4 (n9 (m7 (J q0))) Cq
lemma Xd:Y a3 (E 4029) 13 (E 4029):=e3 e0 e4 (m7 (m7 (J q0))) (a8 (J (I q0)) T3)
lemma Xe:Y a3 ip 13 ip:=e3 e0 e4 (I (I q0)) Fb
lemma Xf:Y a3 hU 13 hU:=e3 e0 e4 (G (I q0)) M6
lemma Xg:Y a3 ij 13 ij:=e3 e0 e4 (H (I q0)) H5
lemma Xh:Y a3 hZ 13 hZ:=e3 e0 e4 (n9 (G q0)) M8
lemma Xi:Y a3 hW 13 hW:=e3 e0 e4 (n9 (m7 (G q0))) Fc
lemma Xj:Y a3 hV 13 hV:=e3 e0 e4 (m7 (m7 (G q0))) L2
lemma Xk:Y a3 ii 13 ii:=e3 e0 e4 (J (H q0)) T3
lemma Xl:Y a3 hQ 13 hQ:=e3 e0 e4 (I (H q0)) M7
lemma Xm:c9 dx 8:=f3 (a7 (G (H q0)) (d8 A3))
lemma Xq:c9 49073359725 8:=f3 (a7 (H (H q0)) (d8 T0))
def R9:List B:=[⟨63,0xffffffffffffffffc000000000000000007ffff,0x8010000080020010008004000001001001001000000000000000000400010000004000011111,0xffffffffffffffffc000000000000000006eeee,0x8010000080020010008004000001001001001ffffffffffffffffc040001000000400006eeee,0x8010000080020010008004000001001001001000000000000000000400010000004000000000,gG,0,gG,0x41040000000001041041⟩,⟨4032,0x1ffffffffffff000000000000000000000000000003ffff80000,0x40100600203000c0060010018002000000000000000c006001001800c0810020000408c63180200,0x1ffffffffffff00000000000000000000000000000339ce00000,0x40100600203000c0060010018003ffffffffffff000c006001001800c081002000040b39ce00200,0x40100600203000c0060010018002000000000000000c006001001800c0810020000408000000200,gA,0,gA,0x1001041040040001040⟩,⟨0x3f000,0x7fffffffffffffffe0000000000000000000000000000000000001ffffc000000000,0x8020000040400000000000000000002002000002001000800200000100000400044850004000020,0x7fffffffffffffffe0000000000000000000000000000000000001bb7ac000000000,0x802000004047fffffffffffffffe0020020000020010008002000001000004001bb7ac004000020,0x8020000040400000000000000000002002000002001000800200000100000400000000004000020,hE,0,hE,0x1040041001001041000041⟩,⟨0xfc0000,0x1ff8000000000000000000000000000000000000000000000000000fe00000000000000,0xf03c0780780001f007801e01e003c07c03c01e03c03e00f003c01e01e01020843e090a0088202442,0x1ff8000000000000000000000000000000000000000000000000000c000000000000000,0xf03c078079ff81f007801e01e003c07c03c01e03c03e00f003c01e01e0102084c0090a0088202442,0xf03c0780780001f007801e01e003c07c03c01e03c03e00f003c01e01e010208400090a0088202442,gS,0,gS,0x1000040040041041040000⟩,⟨0x3f000000,0x3fffffffe00000000000000000000000000000000000000000000000003ffff0000000000000000,0x700000000001806001800e006001c01800c00e00c00c003001c00e0060001c7384090101100424004,0x3fffffffe0000000000000000000000000000000000000000000000000238c70000000000000000,0x703fffffffe1806001800e006001c01800c00e00c00c003001c00e006000238c74090101100424004,0x700000000001806001800e006001c01800c00e00c00c003001c00e006000000004090101100424004,64,0,64,0x1041041041041041041001⟩,⟨0xfc0000000,0x7fc00000000000000000000000000000000000000000000000000000003fc00000000000000000000,0x3c0780f81e07801e00f007803e01e00f00f00f00f003c01e00f007803e208008122202210848888,0x7fc000000000000000000000000000000000000000000000000000000001c00000000000000000000,0x7ffc0780f81e07801e00f007803e01e00f00f00f00f003c01e00f0078001e08008122202210848888,0x3c0780f81e07801e00f007803e01e00f00f00f00f003c01e00f0078000208008122202210848888,gF,0,gF,0x41001040000000041040⟩,⟨0x41041041,0x7fc00000ffe0000000000000003ffe00000000000000000000000000003fc003f000003c000000000,0x580b00001801600b003802c000005005003005002401200500280241c0007020002c421091111,0x7fc00000ffe0000000000000003ffe00000000000000000000000000003e000380000010000000000,0x7fc0580bffe01801600b003802fffe00500500300500240120050028027e000380200010421091111,0x580b00001801600b003802c000005005003005002401200500280240000000200000421091111,gH,0,gH,0x41041040000001041041⟩,⟨0x82082082,0x7ffc000000000000fff00000000000007ffc00000000003c0000f8000f,0x11048090088280a202901240000244288148124000144052024812400002041080400380000e0000e,0x7ffc000000000000fff00000000000007ffc0000000000040000180001,0x11048090088280a202901247ffc244288148124fff14405202481247ffc2041080400040000180001,0x11048090088280a202901240000244288148124000144052024812400002041080400000000000000,gZ,0,gZ,0x1040001000041041001001⟩,⟨0x104104104,0x7ff0000000000000000000000000000fff0000000000000fff8000000fc0000000001f0000f0,0x2892000114441040420208084040841221200010a209084841200008504008c0084485001c0000e0,0x7ff0000000000000000000000000000fff0000000000000fff80000007000000000003000010,0x28927ff1144410404202080840408412212fff10a2090848412fff88504007000844850003000010,0x2892000114441040420208084040841221200010a209084841200008504000000844850000000000,0x40000041000,0,0x40000041000,0x1041041041001041000041⟩,⟨0x208208208,0x3ff800000000000000fff80000000000000000000000001fff000000003f0000003c00000000f00,0x44001242228220888440001090812820420208210410908400020910888230001003400842100e00,0x3ff800000000000000fff80000000000000000000000001fff000000001c0000000800000000100,0x47ff924222822088844fff90908128204202082104109085fff209108881c0001000800842100100,0x44001242228220888440001090812820420208210410908400020910888000001000000842100000,0x40001001000001,0,0x40001001000001,0x1041041001040040041040⟩,⟨0x410410410,0x1fff0000000000000fff0000000003ffe0000000000000000003c0003e000f000,0x2812024044110450000045023010a11400004504608a000008a04502301008210203800038000e000,0x1fff0000000000000fff0000000003ffe00000000000000000004000060001000,0x28120240441104501fff45023010a1140fff4504608a03ffe8a045023010082102004000060001000,0x2812024044110450000045023010a11400004504608a000008a045023010082102000000000000000,gz,0,gz,0x1000000040000⟩,⟨eG,0x1fffffe0000000000001fff000000000fffc0000000000000000000ffc0003c00070000,0x40200400800000001100880440210000088088088000022011008804402010420c180003000060000,0x1fffffe0000000000001fff000000000fffc00000000000000000003e40000c00010000,0x40200400801ffffff1008804402101fff880880880fffe20110088044020104203e40000c00010000,0x402004008000000011008804402100000880880880000220110088044020104200000000000000000,gB,0,gB,0x1040040041041040000⟩]
set_option maxHeartbeats 0 in
lemma Pz:R9=j9 a3 fm Bu (E 4095):=by rfl
noncomputable abbrev Qk:=C2 a3 fm eS bS bZ
abbrev S5:List g6:=[⟨0,Nat.sub gv (e6 R9),R9⟩]
abbrev S1:=S5.flatMap (fun s=>i8 a3 bS bZ 12 (true,s))
noncomputable abbrev R7:=F7 a3 fm eS bS bZ 12
set_option maxHeartbeats 0 in
lemma Pr:(S1.take 24).all (R7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ps:(S1.drop 24).all (R7)=true:=by decide +kernel
lemma Qg:S1.all (R7)=true:=l3 Pr Ps
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sb:S5.all (Qk 13)=true:=I1 a3 fm eS bS bZ 10 S5 (by decide +kernel) Qg
lemma Xn:Y a3 (E 4095) 13 (E 4095):=V3 Pz (H (H n8)) (F (a9 4095 C8) (F (a9 4095 U0) (F (a9 4095 Et) (F (a9 4095 De) (F (a9 4095 A3) (F (a9 4095 Df) (F (a9 4095 u3) (F (a9 4095 Dk) (F (a9 4095 Vm) (F (a9 4095 Eu) (F (a9 4095 Xm) (F (a9 4095 Di) (F (a9 4095 Xq) (F (a9 4095 Dj) (F (a9 4095 Vn) b7))))))))))))))) Sb
lemma Se:b8 bQ bV bT aN 32 33 13 [] Bx iy=true:=by decide +kernel
lemma Ye:V bQ iy 13:=f8 (n9 (J u0)) (F (a8 (G iX) Dc) b7) Se
lemma Sf:b8 bQ bV bT aN 32 34 13 [] By iz=true:=by decide +kernel
lemma Yf:V bQ iz 13:=f8 (m7 (J u0)) (F (a8 (H iU) Cz) b7) Sf
lemma Sg:b8 bQ bV bT aN 32 34 13 [] Bz iA=true:=by decide +kernel
lemma Yg:V bQ iA 13:=f8 (n9 (I u0)) (F (a8 (J iU) S7) b7) Sg
lemma Sh:b8 bQ bV bT aN 32 33 13 [] Ca iB=true:=by decide +kernel
lemma Yh:V bQ iB 13:=f8 (n9 (m7 (I u0))) (F (a8 (G iT) Cy) b7) Sh
lemma Si:b8 bQ bV bT aN 32 33 13 [] Cb iC=true:=by decide +kernel
lemma Yi:V bQ iC 13:=f8 (m7 (m7 (I u0))) (F (a8 (H iW) Cw) b7) Si
lemma Sj:b8 bQ bV bT aN 32 33 13 [] Cc iD=true:=by decide +kernel
lemma Yj:V bQ iD 13:=f8 (n9 (G u0)) (F (a8 (I iV) Cv) b7) Sj
lemma Sk:b8 bQ bV bT aN 0 0 13 [] Cd (E 2879)=true:=by decide +kernel
lemma Yk:V bQ (E 2879) 13:=f8 (m7 (G u0)) b7 Sk
lemma Sl:b8 bQ bV bT aN 0 0 13 [] Ce (E 2687)=true:=by decide +kernel
lemma Yl:V bQ (E 2687) 13:=f8 (n9 (H u0)) b7 Sl
lemma Sm:b8 bQ bV bT aN 0 0 13 [] Cf (E 2431)=true:=by decide +kernel
lemma Ym:V bQ (E 2431) 13:=f8 (n9 (m7 (H u0))) b7 Sm
lemma Sn:b8 bQ bV bT aN 0 0 13 [] Cg (E 895)=true:=by decide +kernel
lemma Yn:V bQ (E 895) 13:=f8 (m7 (m7 (H u0))) b7 Sn
lemma Id:V bQ ib 13:=by have h0:Y bQ ib 13 ib:=Nj;change Y bQ ib 13 [N[0],N[1],N[2],N[3],N[4],N[5],N[6],N[8],N[9],N[11]] at h0;have h1:Y bQ ib 13 [N[1],N[2],N[3],N[4],N[5],N[6],N[8],N[9],N[11]]:=s6 (N[0]) (by decide +kernel) (q6 [N[1],N[2],N[3],N[4],N[5],N[6],N[8],N[9],N[11]] Ye) h0;have h2:Y bQ ib 13 [N[2],N[3],N[4],N[5],N[6],N[8],N[9],N[11]]:=s6 (N[1]) (by decide +kernel) (q6 [N[2],N[3],N[4],N[5],N[6],N[8],N[9],N[11]] Yf) h1;have h3:Y bQ ib 13 [N[3],N[4],N[5],N[6],N[8],N[9],N[11]]:=s6 (N[2]) (by decide +kernel) (q6 [N[3],N[4],N[5],N[6],N[8],N[9],N[11]] Yg) h2;have h4:Y bQ ib 13 [N[4],N[5],N[6],N[8],N[9],N[11]]:=s6 (N[3]) (by decide +kernel) (q6 [N[4],N[5],N[6],N[8],N[9],N[11]] Yh) h3;have h5:Y bQ ib 13 [N[5],N[6],N[8],N[9],N[11]]:=s6 (N[4]) (by decide +kernel) (q6 [N[5],N[6],N[8],N[9],N[11]] Yi) h4;have h6:Y bQ ib 13 [N[6],N[8],N[9],N[11]]:=s6 (N[5]) (by decide +kernel) (q6 [N[6],N[8],N[9],N[11]] Yj) h5;have h7:Y bQ ib 13 [N[8],N[9],N[11]]:=s6 (N[6]) (by decide +kernel) (q6 [N[8],N[9],N[11]] Yk) h6;have h8:Y bQ ib 13 [N[9],N[11]]:=s6 (N[8]) (by decide +kernel) (q6 [N[9],N[11]] Yl) h7;have h9:Y bQ ib 13 [N[11]]:=s6 (N[9]) (by decide +kernel) (q6 [N[11]] Ym) h8;have h10:Y bQ ib 13 []:=s6 (N[11]) (by decide +kernel) (q6 [] Yn) h9;exact H7 h10
lemma Vq:Y a3 ib 13 ib:=q6 ib (Fn (by decide +kernel) (by decide +kernel) (by decide +kernel) Id)
abbrev Mw:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,2911,2927,2935,2939,2941,2942,2943,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Na:b3 a3 e7 eS bS 0 0 13 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ic:(p3 bS 0 0 13 [] a3 (j9 a3 e7 [] N)).all (fun s=>Mw.any (fun m=>s.ws.map B.tt==E m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kn:c9 a3 13:=If Na e0 Ic (F bG (F Sp (F Sq (F Tg (F Th (F Ti (F Tj (F Tv (F Ub (F Uh (F Ui (F Uk (F Uo (F Vq (F Vr (F Vs (F Vt (F Vu (F Vv (F Vw (F Vx (F Vy (F Vz (F Wa (F Wb (F Wc (F Wi (F Wj (F Wk (F Wl (F Wm (F Wn (F Wo (F Wp (F Wr (F Ws (F Wt (F Wu (F Wv (F Ww (F Wx (F Wy (F Wz (F Xa (F Xb (F Xc (F Xd (F Xe (F Xf (F Xg (F Xh (F Xi (F Xj (F Xk (F Xl (F Xn b7))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,R3 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(1300479422:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,i6 a3 (T5 a3) (f6 v5 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Nc i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f6 v5 i=0
      . exact Or.inl hx0
      . by_cases hx1:f6 v5 i=a3
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Kr Aa (Nat.le_of_not_lt h))
 have hfin:f6 (F8 C.gates v5) C.output=e7:=by
  rw [← Nb,f6,Mf,List.map_map]
  congr 1;unfold v5;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=A7 (nu2:=1) (Mg C.gates hF D8.1 D8.2.1 12 v5 (T5 a3) Aa Pb hinv C.output hfin) hs (by rw [Fl];exact hN)
 rw [← D8.2.2] at hb
 exact Kn hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Qc (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (1300479422:ℕ).testBit (6*u.val+v.val)) C):14 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124677__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def R4:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[0,1]⟩,⟨.or,[2,6]⟩,⟨.or,[0,4]⟩,⟨.or,[9,13]⟩,⟨.or,[3,8]⟩,⟨.or,[9,16]⟩,⟨.or,[11,14]⟩,⟨.or,[12,16]⟩,⟨.or,[12,13]⟩,⟨.and,[15,19]⟩,⟨.not,[21]⟩,⟨.and,[20,22]⟩,⟨.and,[17,18]⟩,⟨.or,[23,24]⟩],25⟩
theorem Pv:PEqualNP.MetaComplexity.FanInTwo R4:=by
 intro g hg
 simp only [R4,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124677__k14_aux
open PEqualNP.Outside.V_meta_124677__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124677__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1300479422 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1300479422 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨R4, Pv, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Qc C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
