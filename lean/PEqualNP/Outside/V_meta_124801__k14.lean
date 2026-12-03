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
extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT3).
-/
namespace PEqualNP.Outside.V_meta_124801__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def i6:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>i6 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,i6 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,i6 k (nu - 1) (insert z av))
def k0:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>k0 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,k0 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,k0 u (un - 1) (insert z av0) av)
def W2 (e:Bool) (A:Finset α) (z:α):Prop :=
 match e with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def n4 (e:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,W2 bop uop e A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def g9:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (n4 bop uop false s z s'/\g9 nu zs s') \/
   (0 < nu/\n4 bop uop true s z s'/\g9 (nu - 1) zs s')
variable {bop uop goal}
theorem x6 {k e nu2:ℕ} {av:Finset α} (h:i6 bop uop goal k e av) (f:e ≤ nu2) :
  i6 bop uop goal k nu2 av:=by
 induction k generalizing e nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip f)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,i,z,hz,ih tail f⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem F8 {k n e nu2:ℕ} {av:Finset α} (h:i6 bop uop goal k e av)
  (i:k ≤ n) (f:e ≤ nu2):i6 bop uop goal n nu2 av:=by
 have h1:i6 bop uop goal k nu2 av:=x6 h f
 induction i with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem y9 {k nu:ℕ} {f av2:Finset α} (h:i6 bop uop goal k nu f) (e:f ⊆ av2) :
  i6 bop uop goal k nu av2:=by
 induction k generalizing nu f av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,j,z,hz,tail⟩ | ⟨i,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,e ha,b,e hb,j,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
  . exact Or.inr (Or.inr ⟨i,a,e ha,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
theorem J2 {u un:ℕ} {e j av2:Finset α}
  (h:k0 bop uop u un e j) (f:av2 ⊆ j):k0 bop uop u un e av2:=by
 induction u generalizing un e with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,k,z,hz,tail⟩ | ⟨i,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,k,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨i,a,ha,z,hz,ih tail⟩)
theorem T6 {u un m mn:ℕ} {av0 av:Finset α}
  (hr:k0 bop uop u un av0 av) (hb:i6 bop uop goal m mn av) :
  i6 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using x6 (y9 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem S1 {u un:ℕ} {e av:Finset α} (h:k0 bop uop u un e av) :
 k0 bop uop (u+1) un e av:=Or.inl h
theorem S3 {u un:ℕ} {e av:Finset α} (h:k0 bop uop u un e av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (j:a≠b) (hz:z ∈ bop a b) :
  k0 bop uop (u+1) un e (insert z av):=by
 induction u generalizing un e with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,j,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,i,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,i,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨f,x,hx,w,hw,ih tail⟩)
theorem S4 {u un:ℕ} {e av:Finset α} (h:k0 bop uop u un e av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  k0 bop uop (u+1) (un+1) e (insert z av):=by
 induction u generalizing un e with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have i:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [i] using ih tail⟩)
theorem R9 {u un:ℕ} {j s s':Finset α} {z:α} {h:Bool}
  (hr:k0 bop uop u un j s) (hs:n4 bop uop h s z s') :
  k0 bop uop (u+1) (un+h.toNat) j s':=by
 rcases hs with ⟨A,rest,i,_,e,rfl⟩
 have f:rest ⊆ s:=e ▸ Finset.subset_union_right
 cases h with
 | false =>
  rcases i with ⟨a,b,k,rfl,hz⟩
  have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  simpa using J2 (S3 hr ha hb k hz) (Finset.insert_subset_insert z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  simpa using J2 (S4 hr ha hz) (Finset.insert_subset_insert z f)
theorem S0 {e nu2:ℕ} {zs:List α} {s:Finset α}
  (h:g9 bop uop goal e zs s) (j:e ≤ nu2) :
  g9 bop uop goal nu2 zs s:=by
 induction zs generalizing e nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨i,f⟩ | ⟨hpos,i,f⟩⟩
  . exact ⟨s',Or.inl ⟨i,ih f j⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,i,ih f (by omega)⟩⟩
theorem T3 {k nu:ℕ} {av:Finset α} (h:i6 bop uop goal k nu av) :
  ∃ zs:List α,zs.length ≤ k/\∃ s ⊆ av,g9 bop uop goal nu zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,S0 l (by omega)⟩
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
theorem R6 {nu:ℕ} {zs:List α} {s:Finset α} (h:g9 bop uop goal nu zs s) :
  i6 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,j,_,e,rfl⟩,i⟩ | ⟨k,⟨A,rest,j,_,e,rfl⟩,i⟩⟩
  . have hb:=ih i
    have f:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right)
    rcases j with ⟨a,b,l,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,e ▸ Finset.mem_union_left _ (by simp),
     b,e ▸ Finset.mem_union_left _ (by simp),l,z,hz,y9 hb f⟩)
  . have hb:=ih i
    have f:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right)
    rcases j with ⟨a,rfl,hz⟩
    exact Or.inr (Or.inr ⟨k,a,e ▸ Finset.mem_union_left _ (by simp),z,hz,y9 hb f⟩)
theorem l9 {nu:ℕ} {zs:List α} {s:Finset α} (h:g9 bop uop goal nu zs s) :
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
theorem Fa (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:g9 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
theorem Fb (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:g9 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
theorem J7 (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:g9 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,e,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=l9 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) rest;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];simp only [List.length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih j hcard'
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases k a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . have i:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=l9 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) rest;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def C0 (e:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,W2 bop uop e A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def k9:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (C0 bop uop false ls s z s'/\k9 nu z zs s') \/
   (0 < nu/\C0 bop uop true ls s z s'/\k9 (nu - 1) z zs s')
variable {bop uop goal}
theorem l8 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:k9 bop uop goal nu ls zs s) :
  g9 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,f,_,hz,hs,hs'⟩,e⟩ | ⟨i,⟨A,rest,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',Or.inr ⟨i,⟨A,rest,f,hz,hs,hs'⟩,ih e⟩⟩
theorem Fh {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:k9 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  k9 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,k,l,e,hs,rfl⟩,j⟩ | ⟨_,⟨A,rest,k,_,e,hs,rfl⟩,j⟩⟩
  . have i:z ∉ rest:=fun hm=>e (hs ▸ Finset.mem_union_right _ hm)
    have ht:=l9 (l8 j);rw [Finset.card_insert_of_notMem i] at ht
    rcases k with ⟨a,b,m,rfl,hz⟩
    have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];rw [hs] at hc;simp only [List.length_cons] at hc;omega
    exact ⟨insert z rest,Or.inl ⟨⟨{a,b},rest,⟨a,b,m,rfl,hz⟩,l,e,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ rest:=fun hm=>e (hs ▸ Finset.mem_union_right _ hm)
    have ht:=l9 (l8 j);rw [Finset.card_insert_of_notMem i] at ht
    rcases k with ⟨a,rfl,_⟩
    have hu:=Finset.card_union_le ({a}:Finset ℕ) rest;rw [hs] at hc;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
lemma Gg {q p:Bool} {s0 s1 g5:Finset ℕ} {z1 z2:ℕ}
  (h1:n4 bop uop q s0 z1 s1) (h2:n4 bop uop p s1 z2 g5)
  (a2:¬ C0 bop uop p z1 s1 z2 g5) :
  (∃ s' ⊆ s0,n4 bop uop q s' z1 g5) \/
  (z2 < z1/\∃ sm,n4 bop uop p s0 z2 sm/\n4 bop uop q sm z1 g5):=by
 rcases h1 with ⟨A1,r1,y,k,hs0,hs1⟩
 rcases h2 with ⟨A2,r2,v,j,hs1',z⟩
 have ab:z1≠z2:=fun he=>j (hs1 ▸ he ▸ Finset.mem_insert_self _ _);have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  a2 ⟨A2,r2,v,hc,j,hs1',z⟩
 have i:z1 ∉ A2:=fun hm=>o (Or.inr (Or.inl hm));have ac:z2 < z1:=by
  have hle:z2 ≤ z1:=Nat.le_of_not_lt (fun h=>o (Or.inr (Or.inr h)));omega
 have t:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _;exact (Finset.mem_union.mp hm).resolve_left i
 let Q:=r2.erase z1
 have u:z1 ∉ Q:=Finset.notMem_erase z1 r2;have f:r2=insert z1 Q:=(Finset.insert_erase t).symm;have m:z1 ∉ r1:=fun hm=>k (hs0 ▸ Finset.mem_union_right _ hm);have e:r1=A2 ∪ Q:=by
  ext x
  have aa:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [← hs1,hs1',← f]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [m,i,u]
  . simpa [Finset.mem_insert,hx] using aa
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
   refine ⟨ac,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,v,n,?_,rfl⟩,
    ⟨A1,insert z2 Q,y,?_,?_,?_⟩⟩
   . rw [hs0,e];ext x;simp only [Finset.mem_union];tauto
   . intro hm;rcases Finset.mem_insert.mp hm with he | hm'
     . exact ab he
     . exact k (hs0 ▸ (Finset.union_subset_union_right (e ▸ Finset.subset_union_right)) hm')
   . rw [Finset.union_insert]
   . rw [z,f,Finset.insert_comm]
def A0:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\A0 xs ys)
 | _,_=>False
lemma Fg (e:List ℕ) {xs ys:List ℕ} (h:A0 xs ys) :
  A0 (e++xs) (e++ys):=by
 induction e with
 | nil=>exact h
 | cons a e ih=>exact Or.inr ⟨rfl,ih⟩
lemma Gs:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ A0 ys xs:=by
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
def o7 (f:ℕ->ℕ->Finset ℕ) (e:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (n4 f e false s0 z sm/\o7 f e un zs sm s) \/
   (0 < un/\n4 f e true s0 z sm/\o7 f e (un - 1) zs sm s)
lemma Fs {u1 u2:ℕ} {p q:List ℕ} {s0 s1 g5:Finset ℕ}
  (h1:o7 bop uop u1 p s0 s1) (h2:o7 bop uop u2 q s1 g5) :
  o7 bop uop (u1+u2) (p++q) s0 g5:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Gh {un:ℕ} {e:Bool} {p:List ℕ} {s0 s1 g5:Finset ℕ} {z:ℕ}
  (h1:o7 bop uop un p s0 s1) (h2:n4 bop uop e s1 z g5) :
  o7 bop uop (un+e.toNat) (p++[z]) s0 g5:=by
 apply Fs h1
 cases e with
 | false=>exact ⟨g5,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨g5,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Eu {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:o7 bop uop u1 p s0 s1) (h2:g9 bop uop goal u2 q s1) :
  g9 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Fd {un:ℕ} {p:List ℕ} {f s0 s:Finset ℕ}
  (l:s0 ⊆ f) (h:o7 bop uop un p s0 s) :
  k0 bop uop p.length un f s:=by
 have go:∀ (p:List ℕ) (u e un1:ℕ) (s1 g5:Finset ℕ),
   k0 bop uop u e f s1->o7 bop uop un1 p s1 g5 ->
   k0 bop uop (u+p.length) (e+un1) f g5:=by
  intro p;induction p with
  | nil =>
   intro u e un1 s1 g5 hr i
   rcases i with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u e un1 s1 g5 hr i
   rcases i with ⟨sm,⟨k,j⟩ | ⟨hpos,k,j⟩⟩
   . have hr':=R9 hr k
     have res:=ih (u+1) e un1 sm g5 (by simpa using hr') j
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=R9 hr k
     have res:=ih (u+1) (e+1) (un1 - 1) sm g5 (by simpa using hr') j
     have m:(e+1)+(un1 - 1)=e+un1:=by omega
     rw [m] at res;simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s l h
lemma Ew:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (h s:Finset ℕ),
  o7 bop uop un (L++[z1]) h s ->
  ∃ (i:Bool) (e:ℕ) (f:Finset ℕ),
   e+i.toNat=un/\o7 bop uop e L h f/\n4 bop uop i f z1 s:=by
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
lemma Fq {k t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (aa:∀ zs,zs.length < t->∀ s ⊆ av0,¬ g9 bop uop goal k zs s)
  (a2:∀ ys,ys.length=t->(∃ s' ⊆ av0,g9 bop uop goal k ys s')->¬ A0 ys full_zs) :
  ∀ (o:List ℕ) (p:List ℕ) (h f:ℕ) (s:Finset ℕ),
   h+f ≤ k ->
   p++o=full_zs ->
   full_zs.length=t ->
   o7 bop uop h p s0 s ->
   g9 bop uop goal f o s ->
   k9 bop uop goal f (p.getLastD 0) o s:=by
 intro o;induction o with
 | nil=>intro p h f s _ _ _ _ am;exact am
 | cons z2 o ih =>
  intro p h f s hsum j x n am;have r:∀ (m:Bool) (i:ℕ) (s_next:Finset ℕ),
    m.toNat+i ≤ f ->
    n4 bop uop m s z2 s_next ->
    g9 bop uop goal i o s_next ->
    C0 bop uop m (p.getLastD 0) s z2 s_next /\
    k9 bop uop goal i z2 o s_next:=by
   intro m i s_next hnu2 q e;have aj:C0 bop uop m (p.getLastD 0) s z2 s_next:=by
    cases hpeq:p.reverse with
    | nil =>
     have hp:p=[]:=List.reverse_eq_nil_iff.mp hpeq;subst hp
     rcases q with ⟨A,rest,av,hz,hs,hs'⟩
     exact ⟨A,rest,av,Or.inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:p=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse hpeq;simpa using this
     have y:p.getLastD 0=z1:=by rw [hp];simp
     rw [y]
     by_contra hnot
     obtain ⟨isU1,u_prev,s_prev,hu_eq,u,ap⟩ :=
      Ew prev_rev.reverse h z1 s0 s (hp ▸ n)
     rcases Gg ap q hnot with ⟨s',hs'sub,l⟩ | ⟨aw,sm,ad,ac⟩
     . have ai:k0 bop uop prev_rev.reverse.length u_prev av0 s' :=
        J2 (Fd hs0 u) hs'sub
       have v:g9 bop uop goal (isU1.toNat+i) (z1::o) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨l,by simpa using e⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,l,by simpa using e⟩⟩
       have al:i6 bop uop goal (1+o.length) (isU1.toNat+i) s':=by
        simpa [Nat.add_comm] using R6 v
       have ag:i6 bop uop goal (prev_rev.reverse.length+(1+o.length)) k av0 :=
        x6 (T6 ai al) (by omega)
       obtain ⟨zs',hzs'_le,s_w,aq,ah⟩:=T3 ag;have ak:zs'.length < t:=by
        rw [← j,hp] at x;simp only [List.length_append,List.length_cons,List.length_nil] at x;omega
       exact aa zs' ak s_w aq ah
     . let ys:=prev_rev.reverse++(z2::z1::o)
       have z:g9 bop uop goal (m.toNat+(isU1.toNat+i)) (z2::z1::o) s_prev:=by
        have h1:g9 bop uop goal (isU1.toNat+i) (z1::o) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨ac,by simpa using e⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,ac,by simpa using e⟩⟩
        cases m with
        | false=>exact ⟨sm,Or.inl ⟨ad,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,ad,by simpa using h1⟩⟩
       have af:g9 bop uop goal k ys s0 :=
        S0 (Eu u z) (by omega)
       have ab:ys.length=t:=by
        rw [← j,hp] at x;simp only [ys,List.length_append,List.length_cons,List.length_nil] at x ⊢;omega
       have au:A0 ys full_zs:=by
        have ao:full_zs=prev_rev.reverse++(z1::z2::o):=by rw [← j,hp];simp
        rw [ao];exact Fg prev_rev.reverse (Or.inl aw)
       exact a2 ys ab ⟨s0,hs0,af⟩ au
   have hreach':o7 bop uop (h+m.toNat) (p++[z2]) s0 s_next:=Gh n q;have heq':(p++[z2])++o=full_zs:=by simpa [List.append_assoc] using j
   have hlast':(p++[z2]).getLastD 0=z2:=by simp
   have htl_por:=ih (p++[z2]) (h+m.toNat) i s_next (by omega) heq' x hreach' e
   rw [hlast'] at htl_por;exact ⟨aj,htl_por⟩
  rcases am with ⟨s_next,⟨q,e⟩ | ⟨ar,q,e⟩⟩
  . obtain ⟨an,ae⟩:=r false f s_next (by simp) q e
    exact ⟨s_next,Or.inl ⟨an,ae⟩⟩
  . obtain ⟨an,ae⟩:=r true (f - 1) s_next (by simp;omega) q e
    exact ⟨s_next,Or.inr ⟨ar,an,ae⟩⟩
theorem Gk {k nu:ℕ} {j:Finset ℕ} (h:i6 bop uop goal k nu j) :
  ∃ zs:List ℕ,zs.length ≤ k/\∃ s ⊆ j,k9 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,p,s0,hs0,l⟩:=T3 h;have n:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ j,g9 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,l⟩
 let t:=Nat.find n
 have m:t ≤ k:=le_trans (Nat.find_min' n ⟨zs0,rfl,s0,hs0,l⟩) p;have i:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ j,g9 bop uop goal nu zs s:=Nat.find_spec n;have f:∀ zs,zs.length < t->∀ s ⊆ j,¬ g9 bop uop goal nu zs s:=by
  intro zs q s hs o;exact Nat.find_min n q ⟨zs,rfl,s,hs,o⟩
 obtain ⟨zs,e,⟨s,hs,o⟩,hlex_min⟩ :=
  Gs t (fun xs=>∃ s ⊆ j,g9 bop uop goal nu xs s) i
 refine ⟨zs,e ▸ m,s,hs,?_⟩;have hpor:=Fq hs f hlex_min zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ o
 simpa using hpor
end Por
section Lists
theorem Nm {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem Of {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem k5 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Nm L f c h1 h2
theorem a3 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Of L f s c h1 h2
theorem b6 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem No {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem E9 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma V7 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma h7 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma g3 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma p0 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem c4 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a4 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma G3 (x l:ℕ):a4 x l=(x/64^l) % 64:=by
 unfold a4;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma m2 (x:ℕ):a4 x 0=x % 64:=by rw [G3];simp
lemma m1 (x l:ℕ):a4 x (l+1)=a4 (x/64) l:=by
 rw [G3,G3,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma q7 (x y l:ℕ):a4 (x&&&y) l=a4 x l&&&a4 y l:=by
 unfold a4;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma n2 (x y l:ℕ):a4 (x|||y) l=a4 x l|||a4 y l:=by
 unfold a4;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma J3:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a4 x l+a4 y l < 64) ->
  x+y < 64^L/\∀ l < L,a4 (x+y) l=a4 x l+a4 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:x % 64+y % 64 < 64:=by simpa [m2] using e 0 (Nat.zero_lt_succ L)
  have f:∀ l < L,a4 (x/64) l+a4 (y/64) l < 64:=fun l hl=>by
   simpa [m1] using e (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [m2,m2,m2,i]
    | succ l=>rw [m1,m1,m1,j];exact h l (Nat.lt_of_succ_lt_succ hl)
lemma j7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a4 y l ≤ a4 x l) ->
  x - y < 64^L/\∀ l < L,a4 (x - y) l=a4 x l - a4 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have p:x=0:=by simp at hx;omega
  have o:y=0:=by simp at hy;omega
  subst p o;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy n;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:y % 64 ≤ x % 64:=by simpa [m2] using n 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,a4 (y/64) l ≤ a4 (x/64) l:=fun l hl=>by
   simpa [m1] using n (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have hge_div:y/64 ≤ x/64:=by
   by_contra m
   have q:x/64 < y/64:=Nat.lt_of_not_le m
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,a4 b l ≤ a4 a l)->b ≤ a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64 ≤ a % 64:=by simpa [m2] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [m1] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [m2,m2,m2,i]
  | succ l=>rw [m1,m1,m1,j];exact f l (Nat.lt_of_succ_lt_succ hl)
def f6:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f6 L
def j4 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j4 K rest
lemma v4:∀ (L x:ℕ),x < 64^L ->
  (x&&&f6 L=f6 L<->∀ l < L,32 ≤ a4 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [f6]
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
  rw [f];unfold f6;have hm:(32+64*f6 L) % 64=32:=by omega
  have hd:(32+64*f6 L)/64=f6 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32 ≤ v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [m2];exact h0
    | succ l=>rw [m1];exact k l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [m2] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [m1] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma F2 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K ≤ 30) (h:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 19+K) :
  j4 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a4 (j4 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j4],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=h p (by simp)
  obtain ⟨hlt,e⟩:=ih (fun q hq=>h q (List.mem_cons_of_mem _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold j4;refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [m2];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [m1];have f:((32+K - p.2)+64*j4 K rest)/64=j4 K rest:=by omega
     rw [f];simpa [List.getD_cons_succ] using e l (Nat.lt_of_succ_lt_succ hl)
lemma p8 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma M5 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u|||v) ≤ 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma G5 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u&&&v) ≤ 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Gw {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Fz {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Gj {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Gx {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u|||x)|||(v&&&y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Hc {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u&&&x)|||(v|||y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma p5 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def l5:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*l5 n
lemma T5 (L:ℕ):l5 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold l5;rw [Nat.pow_succ,Nat.mul_comm];omega
lemma E6 (L l:ℕ) (hl:l < L):a4 (l5 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold l5
  cases l with
  | zero=>rw [m2];omega
  | succ l =>
   rw [m1];have e:(1+64*l5 L)/64=l5 L:=by omega
   rw [e];exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma Ev (L:ℕ):f6 L=32*l5 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f6 l5;rw [ih];omega
lemma Gb (L:ℕ):Nat.shiftRight (f6 L) 5=l5 L:=by
 change (f6 L)>>>5=l5 L;rw [Nat.shiftRight_eq_div_pow,Ev];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma G0 (x y l:ℕ):a4 (x^^^y) l=a4 x l^^^a4 y l:=by
 unfold a4;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma U2 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma S7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a4 x l=a4 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:x % 64=y % 64:=by simpa [m2] using e 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [m1] using e (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Hd {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d ≤ 1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Hm {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d ≤ 1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma K5 (a b:ℕ):a ≤ a|||b:=by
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
lemma K2 (a b:ℕ):a&&&b ≤ a:=by
 have h:a=(a&&&b)|||a:=by
  apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact K5 (a&&&b) a
lemma S8 (a b:ℕ):a&&&b ≤ b:=by
 rw [Nat.and_comm];exact K2 b a
end BitPacked
section MaskOps
def d7 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def e8 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def i3 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma V4 (M a b:ℕ):d7 M a b=d7 M b a:=by
 simp [d7,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma o5 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma p6 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma C1 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma v6 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma S5 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:i3 M' av (a&&&M')) (hb:i3 M' av (b&&&M'))
  (hz:z ∈ d7 M a b) :
  i3 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ d7 M' a' b'):=by
 simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [o5] at h0 h1 ⊢
       rcases ha with ha0 | j | f
       . simp [ha0] at h0
       . left;rw [j,Nat.and_comm,o5];simpa [Nat.and_self] using hb
       . rcases hb with i | h | e
         . simp [i] at h0
         . left;rw [h,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [p6] at h0 h1 ⊢
       rcases ha with ha0 | j | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [j,Nat.or_comm,v6 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with i | h | e
         . left;rw [i,Nat.or_zero];exact Or.inr (Or.inr f)
         . rw [h,v6 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma S6 {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:i3 M' av (a&&&M')) (hz:z ∈ e8 M a) :
  i3 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ e8 M' a'):=by
 simp only [e8,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [C1 e]
 rcases ha with ha0 | h | f
 . left;right;left;simp [ha0]
 . left;left;simp [h]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',f,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def e7 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma p9 (M' w:ℕ):e7 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold e7;simp
theorem R4 {M M' target:ℕ} (v:M'&&&M=M')
  (ae:target&&&M'≠0) (ad:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   g9 (d7 M) (e8 M) target nu zs s ->
   (∀ w ∈ s,i3 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>e7 M' w=true)).card ≤ zs.length /\
    i6 (d7 M') (e8 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av y i;change s={target} at y;subst y;have ag:e7 M' target=false:=by
   cases h:e7 M' target
   . rfl
   . rcases (p9 M' target).mp h with h0 | h1
     . exact absurd h0 ae
     . exact absurd h1 ad
  have ah:({target}:Finset ℕ).filter (fun w=>e7 M' w=true)=∅:=by
   ext x;simp only [Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
   rintro rfl;simp [ag]
  refine ⟨0,by simp [ah],?_⟩
  rcases i target (Finset.mem_singleton_self _) with h0 | h1 | hm
  . exact absurd h0 ae
  . exact absurd h1 ad
  . exact hm
 | cons z zs ih =>
  intro nu s av y i
  rcases y with ⟨s',⟨⟨A,rest,⟨a,b,af,rfl,hz⟩,t,hs,rfl⟩,r⟩ |
            ⟨ac,⟨A,rest,⟨a,rfl,hz⟩,t,hs,rfl⟩,r⟩⟩
  . have a2:z ∉ rest:=fun hm=>t (hs ▸ Finset.mem_union_right _ hm)
    have f:∀ w ∈ rest,i3 M' av (w&&&M'):=fun w hw =>
     i w (hs ▸ Finset.mem_union_right _ hw)
    have o:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have u:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=i a o;have hb_inv:=i b u;have e:(s.filter (fun w=>e7 M' w=true)).card ≤
      (rest.filter (fun w=>e7 M' w=true)).card +
      (if e7 M' a=true then 1 else 0)+(if e7 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union];have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>e7 M' w=true))
      (rest.filter (fun w=>e7 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>e7 M' w=true)).card ≤
       (if e7 M' a=true then 1 else 0)+(if e7 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton];split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>e7 M' w=true)).card =
      (rest.filter (fun w=>e7 M' w=true)).card+(if e7 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert];split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>a2 (Finset.mem_filter.mp hm).1)]
     . simp
    have p:e7 M' a=true->e7 M' b=true->e7 M' z=true:=by
     intro k n;rw [p9] at k n ⊢;simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [o5]
       rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [p6]
       rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases q:e7 M' a=true\/e7 M' b=true\/e7 M' z=true
    . have j:i3 M' av (z&&&M'):=by
       rcases q with k | n | hfz
       . rcases (p9 M' a).mp k with h0 | h1
         . simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [o5,h0];left;simp
           . rw [p6,h0,Nat.zero_or];exact hb_inv
         . simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [o5,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [p6,h1,Nat.or_comm,v6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (p9 M' b).mp n with h0 | h1
         . simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [o5,h0];left;simp
           . rw [p6,h0,Nat.or_zero];exact ha_inv
         . simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [o5,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [p6,h1,v6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (p9 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,i3 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z rest) av r hinv';refine ⟨m',?_,hb'⟩;simp only [List.length_cons]
      cases k:e7 M' a <;> cases n:e7 M' b
      . simp only [k,n,Bool.false_eq_true,↓reduceIte] at e hcard_s';omega
      . simp only [k,n,Bool.false_eq_true,↓reduceIte] at e hcard_s';omega
      . simp only [k,n,Bool.false_eq_true,↓reduceIte] at e hcard_s';omega
      . have hfz:=p k n
        simp only [k,n,hfz,↓reduceIte] at e hcard_s';omega
    . push Not at q
      obtain ⟨k,n,hfz⟩:=q;have hfa':e7 M' a=false:=Bool.eq_false_iff.mpr k;have hfb':e7 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':e7 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at e hcard_s'
      rcases S5 av ha_inv hb_inv hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,i3 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) av r hinv';exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,i3 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) (insert (z&&&M') av) r hinv';exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have a2:z ∉ rest:=fun hm=>t (hs ▸ Finset.mem_union_right _ hm)
    have f:∀ w ∈ rest,i3 M' av (w&&&M'):=fun w hw =>
     i w (hs ▸ Finset.mem_union_right _ hw)
    have o:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=i a o;have ab:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1);have l:e7 M' z=e7 M' a:=by
     rw [ab,Bool.eq_iff_iff,p9,p9,C1 v];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have e:(s.filter (fun w=>e7 M' w=true)).card ≤
      (rest.filter (fun w=>e7 M' w=true)).card+(if e7 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton];have hu:=Finset.card_union_le (if e7 M' a=true then {a} else ∅)
      (rest.filter (fun w=>e7 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>e7 M' w=true)).card =
      (rest.filter (fun w=>e7 M' w=true)).card+(if e7 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,l];split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>a2 (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases k:e7 M' a=true
    . have j:i3 M' av (z&&&M'):=by
       rcases (p9 M' z).mp (l ▸ k) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,i3 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av r hinv';exact ⟨m',by simp only [List.length_cons];omega,x6 hb' (by omega)⟩
    . rcases S6 v av ha_inv hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,i3 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av r hinv';exact ⟨m',by simp only [List.length_cons];omega,x6 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z rest,i3 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) (insert (z&&&M') av) r hinv';exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inr ⟨ac,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def r6:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*r6 l
theorem M0 (l:List Bool) (i:ℕ):(r6 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [r6]
 | cons b l ih =>
  cases i with
  | zero=>simp only [r6,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [r6];cases b
   . simp
   . simp;omega
lemma H2 (w p:ℕ):Nat.beq (Nat.land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [Bool.not_false,beq_iff_eq];apply Nat.eq_of_testBit_eq;intro k
   rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [Bool.not_true,beq_eq_false_iff_ne];intro h0
   have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def o3 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (Nat.beq (Nat.land w (Nat.pow 2 pq.1)) 0)) pairs
def o2 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (Nat.beq (Nat.land w (Nat.pow 2 pq.2)) 0)) pairs
lemma Rk (pairs:List (ℕ×ℕ)) (w:ℕ):o3 pairs w=r6 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (o3 tl w))) (Nat.mul 2 (o3 tl w)) (Nat.beq (Nat.land w (Nat.pow 2 pq.1)) 0)=_;rw [H2,ih,List.map_cons,r6];cases w.testBit pq.1 <;> simp
lemma Rj (pairs:List (ℕ×ℕ)) (w:ℕ):o2 pairs w=r6 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (o2 tl w))) (Nat.mul 2 (o2 tl w)) (Nat.beq (Nat.land w (Nat.pow 2 pq.2)) 0)=_;rw [H2,ih,List.map_cons,r6];cases w.testBit pq.2 <;> simp
lemma U0 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma n1 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (o3 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [Rk,M0,U0]
lemma n0 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (o2 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [Rj,M0,U0]
lemma On (pairs:List (ℕ×ℕ)) (a b:ℕ):o3 pairs (a&&&b)=o3 pairs a&&&o3 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,n1,n1,n1];split_ifs <;> simp
lemma Px (pairs:List (ℕ×ℕ)) (a b:ℕ):o3 pairs (a|||b)=o3 pairs a|||o3 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,n1,n1,n1];split_ifs <;> simp
lemma Ol (pairs:List (ℕ×ℕ)) (a b:ℕ):o2 pairs (a&&&b)=o2 pairs a&&&o2 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,n0,n0,n0];split_ifs <;> simp
lemma Ou (pairs:List (ℕ×ℕ)) (a b:ℕ):o2 pairs (a|||b)=o2 pairs a|||o2 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,n0,n0,n0];split_ifs <;> simp
lemma Oo {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  o3 pairs (M^^^a)=(2^pairs.length - 1)^^^o3 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,n1,n1]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Om {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  o2 pairs (M^^^a)=(2^pairs.length - 1)^^^o2 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,n0,n0]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def C4 (M target:ℕ) (e:List ℕ):List (ℕ×ℕ) :=
 (e.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (e.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def M2 (pq:ℕ×ℕ):Bool :=
 Nat.beq (pq.1/6) (pq.2/6)||Nat.beq (pq.1 % 6) (pq.2 % 6)
def q2 (M target:ℕ) (e:List ℕ):List (ℕ×ℕ) :=
 let pos:=e.filter fun b=>M.testBit b&&target.testBit b
 let neg:=e.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>M2 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!M2 (p,q)).map fun q=>(p,q))
lemma K1 (M target:ℕ) (e:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ q2 M target e<->pq ∈ C4 M target e:=by
 simp only [q2,C4,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:M2 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma L2 (M target:ℕ) (e:List ℕ) :
  ∀ pq ∈ q2 M target e,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq f;rw [K1] at f;simp only [C4,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at f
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
structure g7 where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
inductive l3 where
 | nil:l3
 | cons:E->ℕ->l3->l3
inductive c6 where
 | nil:c6
 | cons:E->ℕ->ℕ->c6->c6
section FastEval
def c8 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def E5 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
theorem O (n:ℕ) (f:ℕ->Bool):c8 n f=f n:=rfl
theorem x2 {α:Type} (n:ℕ) (f:ℕ->α):E5 n f=f n:=rfl
def b3 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem c0 (x y:Bool):b3 x y=(x||y):=by cases x <;> rfl
lemma f2 {c t:Bool} (h:Bool.rec (motive:=fun _=>Bool) false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma g1 {c t:Bool} (hc:c=true) (ht:t=true) :
 Bool.rec (motive:=fun _=>Bool) false t c=true:=by rw [hc];exact ht
def g4 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def x1 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Op (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):g4 ls a b s=true:=by
 unfold g4;simp only [c4]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Oa (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):x1 ls a s=true:=by
 unfold x1;simp only [c4]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem m0 (ls a b s:ℕ):g4 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold g4;simp only [c4]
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
def c9 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a6 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (c9 d w) ih) ws
theorem w7 (d:Bool):a6 d []=0:=rfl
theorem l6 (d:Bool) (w:E) (ws:List E):a6 d (w::ws)=(c9 d w)|||a6 d ws:=rfl
theorem v7 (d:Bool) (l1 l2:List E):a6 d (l1++l2)=a6 d l1|||a6 d l2:=by
 induction l1 with
 | nil=>simp [w7]
 | cons x xs ih=>simp [l6,ih,Nat.or_assoc]
theorem K7 (d:Bool) (l:List E):a6 d l.reverse=a6 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [List.reverse_cons,v7,ih,l6,l6,w7,Nat.or_zero,Nat.or_comm]
theorem j8 (d:Bool) (ws:List E) (r:ℕ) :
  (a6 d ws).testBit r=ws.any (fun w=>(c9 d w).testBit r):=by
 induction ws with
 | nil=>simp [w7]
 | cons w ws ih=>simp [l6,ih]
def Y (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def V (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
def A5 (d:Bool):List E->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=A5 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,g5::_=>Nat.lor (c9 d w2) g5::rest
  | _,[]=>[0]
theorem Kh (d:Bool):∀ ws:List E,
  A5 d ws=match ws with | []=>[] | _::tl=>a6 d tl::A5 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold A5
   simp only [ih];rfl
theorem k8 (ws:List E):Y ws=a6 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (Y ws)=Nat.lor w.s0 (a6 false ws);rw [ih]
theorem j5 (ws:List E):V ws=a6 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (V ws)=Nat.lor w.s1 (a6 true ws);rw [ih]
def n9:List E->l3
 | []=>.nil
 | w::tl=>.cons w (Y tl) (n9 tl)
def d6:List E->c6
 | []=>.nil
 | w::tl=>.cons w (V tl) (Y tl) (d6 tl)
noncomputable def z9 (l:l3):List E :=
 l3.rec (motive:=fun _=>List E) [] (fun w _ _ ih=>w::ih) l
noncomputable def e5 (l:c6):List E :=
 c6.rec (motive:=fun _=>List E) [] (fun w _ _ _ ih=>w::ih) l
theorem K0 (ws:List E):z9 (n9 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::z9 (n9 tl)=w::tl;rw [ih]
theorem h9 (ws:List E):e5 (d6 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::e5 (d6 tl)=w::tl;rw [ih]
def H0 (ws:List E) (k:ℕ->c6->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->ℕ->c6->Bool)->Bool)
  (fun k=>k 0 0 .nil)
  (fun w _ ih k =>
   ih fun suf0 suf1 tl =>
    let nsuf0:=Nat.lor w.s0 suf0;
    let nsuf1:=Nat.lor w.s1 suf1;
     k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
  ws (fun suf0 _ l2=>k suf0 l2)
theorem V6 (ws:List E) (k:ℕ->c6->Bool) :
  H0 ws k=k (Y ws) (d6 ws):=by
 have go:∀ (l:List E) (k2:ℕ->ℕ->c6->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->c6->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let f:=Nat.lor w.s0 suf0;
      let e:=Nat.lor w.s1 suf1;
       k f e (.cons w suf1 suf0 tl))
    l k2=k2 (Y l) (V l) (d6 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [O];rfl
 exact go ws (fun suf0 _ l2=>k suf0 l2)
def G9 (ws:List E) (k:ℕ->l3->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->l3->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun suf0 tl=>let ns:=Nat.lor w.s0 suf0;k ns (.cons w suf0 tl))
  ws k
theorem G6 (ws:List E):∀ k,G9 ws k=k (Y ws) (n9 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change G9 tl _=_;rw [ih];simp only [O];rfl
def f0:List E->ℕ
 | []=>0
 | w::tl=>w.s1|||f0 tl
def f3:List E->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f0 tl)|||f3 tl
lemma F9 (l1 l2:List E):f0 (l1++l2)=f0 l1|||f0 l2:=by
 induction l1 with
 | nil=>simp [f0]
 | cons w tl ih=>simp [f0,ih,Nat.or_assoc]
lemma L8 (l1 l2:List E):f3 (l1++l2)=(f0 l1&&&f0 l2)|||f3 l1|||f3 l2:=by
 induction l1 with
 | nil=>simp [f0,f3]
 | cons w tl ih =>
  simp only [List.cons_append,f3,f0,F9,ih];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases w.s1.testBit r <;> cases (f0 tl).testBit r <;> cases (f0 l2).testBit r <;> cases (f3 tl).testBit r <;> cases (f3 l2).testBit r <;> rfl
lemma L3 (l:List E):f0 l.reverse=f0 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,F9,ih];simp [f0,Nat.or_comm]
lemma U8 (l:List E):f3 l.reverse=f3 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [List.reverse_cons,L8,L3,ih];simp only [f0,f3,Nat.or_zero,Nat.and_zero];rw [Nat.and_comm,Nat.or_comm]
lemma U9 (ws:List E) (r:ℕ) :
  (f0 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f0]
 | cons w tl ih=>simp [f0,ih]
lemma F0 (ws:List E) (r:ℕ) :
  (f3 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [f3,Nat.testBit_lor,Nat.testBit_land,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h
  rcases List.mem_cons.mp f with rfl | hw1' <;> rcases List.mem_cons.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f0 tl).testBit r=true:=by
     rw [U9,List.any_eq_true];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f0 tl).testBit r=true:=by
     rw [U9,List.any_eq_true];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def u3 (ws:List E) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ ih s d=>ih (Nat.lor s w.s1) (Nat.lor d (Nat.land s w.s1)))
  ws s d
lemma x7 (ws:List E):∀ s d k,
  u3 ws s d k=k (s|||f0 ws) (d|||(s&&&f0 ws)|||f3 ws):=by
 induction ws with
 | nil=>intro s d k;simp [u3,f0,f3]
 | cons w tl ih =>
  intro s d k;change u3 tl (Nat.lor s w.s1) (Nat.lor d (Nat.land s w.s1)) k=_;rw [ih]
  congr 1
  . simp only [f0,g3,Nat.or_assoc]
  . simp only [f0,f3,g3,h7]
    apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f0 tl).testBit r <;> cases (f3 tl).testBit r <;> rfl
noncomputable def M1 (ws:c6) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 c6.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ _ _ ih s d=>ih (Nat.lor s w.s1) (Nat.lor d (Nat.land s w.s1)))
  ws s d
lemma U7 (ws:c6):∀ s d k,M1 ws s d k=u3 (e5 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def A4 (e:ℕ) (w:E):Bool :=
 Nat.beq (Nat.land e w.s0) 0||Nat.beq (Nat.land e w.a0) 0
def u7 (e:ℕ) (w:E):ℕ :=
 if Nat.beq (Nat.land e w.s0) 0 then
  (if Nat.beq (Nat.land e w.a0) 0 then w.s1 else w.a0)
 else w.s0
def l7 (e:ℕ):List E->ℕ
 | []=>0
 | w::tl=>u7 e w|||l7 e tl
lemma K3 (e:ℕ) (l1 l2:List E) :
  l7 e (l1++l2)=l7 e l1|||l7 e l2:=by
 induction l1 with
 | nil=>simp [l7]
 | cons w tl ih=>simp [l7,ih,Nat.or_assoc]
lemma T2 (e:ℕ) (l:List E):l7 e l.reverse=l7 e l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,K3,ih];simp [l7,Nat.or_comm]
lemma Gn (e:ℕ) (ws:List E) (r:ℕ) :
  (l7 e ws).testBit r=ws.any (fun w=>(u7 e w).testBit r):=by
 induction ws with
 | nil=>simp [l7]
 | cons w tl ih=>simp [l7,ih]
def n6 (e:ℕ) (ws:List E) (f:ℕ) (k:ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ ih f =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (Nat.lor f w.s0)) (Nat.beq (Nat.land e w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (Nat.lor f w.a0)) (ih (Nat.lor f w.s1)) (Nat.beq (Nat.land e w.a0) 0))
    (Nat.beq (Nat.land e w.s0) 0))
  ws f
lemma L5 (e:ℕ) (ws:List E):∀ f k,
  n6 e ws f k=(ws.all (A4 e)&&k (f|||l7 e ws)):=by
 induction ws with
 | nil=>intro f k;simp [n6,l7]
 | cons w tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (n6 e tl (Nat.lor f w.s0) k) (Nat.beq (Nat.land e w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (n6 e tl (Nat.lor f w.a0) k) (n6 e tl (Nat.lor f w.s1) k) (Nat.beq (Nat.land e w.a0) 0))
   (Nat.beq (Nat.land e w.s0) 0)=_
  simp only [c4,ih,List.all_cons,A4,u7,l7,g3,Nat.or_assoc]
  cases Nat.beq (Nat.land e w.s0) 0 <;> cases Nat.beq (Nat.land e w.a0) 0 <;> simp
noncomputable def w5 (e:ℕ) (ws:c6) (f:ℕ) (k:ℕ->Bool):Bool :=
 c6.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ _ _ ih f =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (Nat.lor f w.s0)) (Nat.beq (Nat.land e w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (Nat.lor f w.a0)) (ih (Nat.lor f w.s1)) (Nat.beq (Nat.land e w.a0) 0))
    (Nat.beq (Nat.land e w.s0) 0))
  ws f
lemma U6 (e:ℕ) (ws:c6):∀ f k,w5 e ws f k=n6 e (e5 ws) f k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (w5 e tl (Nat.lor f w.s0) k) (Nat.beq (Nat.land e w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (w5 e tl (Nat.lor f w.a0) k) (w5 e tl (Nat.lor f w.s1) k) (Nat.beq (Nat.land e w.a0) 0))
   (Nat.beq (Nat.land e w.s0) 0)=_
  simp only [ih];rfl
def n7 (e:ℕ) (ws:List E):Bool :=
 u3 ws 0 0 fun _ d =>
  let once:=Nat.xor e d;
   n6 once ws 0 fun cov=>Nat.beq cov e
lemma L7 (e:ℕ) (ws:List E) :
  n7 e ws=(ws.all (A4 (e^^^f3 ws))&&Nat.beq (l7 (e^^^f3 ws) ws) e):=by
 unfold n7;rw [x7,L5];simp [p0]
noncomputable def y8 (j m k l:ℕ) (e:E) (h i:List E) (f:c6):Bool :=
 u3 h (Nat.lor k e.s1) (Nat.land k e.s1) fun s1 d1 =>
 u3 i s1 d1 fun g5 d2 =>
 M1 f g5 d2 fun _ d3 =>
 let once:=Nat.xor j d3;
  let go (cov0:ℕ):Bool :=
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false
     (n6 once h (Nat.lor cov0 e.s0) fun c1 =>
      n6 once i c1 fun c2 =>
      w5 once f c2 fun c3=>Nat.beq c3 j)
     (Nat.beq (Nat.land once e.a0) 0))
    (Bool.rec (motive:=fun _=>Bool)
     (n6 once h (Nat.lor cov0 e.a0) fun c1 =>
      n6 once i c1 fun c2 =>
      w5 once f c2 fun c3=>Nat.beq c3 j)
     (n6 once h (Nat.lor cov0 e.s1) fun c1 =>
      n6 once i c1 fun c2 =>
      w5 once f c2 fun c3=>Nat.beq c3 j)
     (Nat.beq (Nat.land once e.a0) 0))
    (Nat.beq (Nat.land once e.s0) 0)
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (go m) (Nat.beq (Nat.land once l) 0))
   (Bool.rec (motive:=fun _=>Bool) (go l) (go k) (Nat.beq (Nat.land once l) 0))
   (Nat.beq (Nat.land once m) 0)
noncomputable def F5 (l i h f:ℕ) (j k:List E) (e:c6):Bool :=
 u3 j h 0 fun s1 d1 =>
 u3 k s1 d1 fun g5 d2 =>
 M1 e g5 d2 fun _ d3 =>
  let once:=Nat.xor l d3;
   let go (cov0:ℕ):Bool :=
    n6 once j cov0 fun c1 =>
    n6 once k c1 fun c2 =>
    w5 once e c2 fun c3=>Nat.beq c3 l
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (go i) (Nat.beq (Nat.land once f) 0))
    (Bool.rec (motive:=fun _=>Bool) (go f) (go h) (Nat.beq (Nat.land once f) 0))
    (Nat.beq (Nat.land once i) 0)
def t1 (f e j k h i:ℕ):Bool :=
 let o0:=Nat.lor e j;
  b3 (Nat.beq (Nat.lor o0 h) f)
  (b3 (Nat.beq (Nat.lor o0 i) f)
   (let I8:=Nat.lor e k;
    b3 (Nat.beq (Nat.lor I8 h) f)
      (Nat.beq (Nat.lor I8 i) f)))
def f8 (f h e:List E):List E:=f.reverse++(h.reverse++e)
lemma v3 (j:ℕ) (nw e:E) (h i:List E) (f:c6) :
  y8 j nw.s0 nw.s1 nw.a0 e h i f =
   n7 j (nw::e::f8 h i (e5 f)):=by
 unfold y8;rw [x7,x7,U7,x7,L7];have k :
   ((((Nat.land nw.s1 e.s1|||(Nat.lor nw.s1 e.s1&&&f0 h)|||f3 h) |||
    ((Nat.lor nw.s1 e.s1|||f0 h)&&&f0 i)|||f3 i) |||
    (((Nat.lor nw.s1 e.s1|||f0 h)|||f0 i)&&&f0 (e5 f))|||f3 (e5 f))) =
   f3 (nw::e::f8 h i (e5 f)):=by
  simp only [f8,f3,f0,L8,F9,U8,L3,h7,g3];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f0 h).testBit r <;>
  cases (f3 h).testBit r <;> cases (f0 i).testBit r <;> cases (f3 i).testBit r <;>
  cases (f0 (e5 f)).testBit r <;> cases (f3 (e5 f)).testBit r <;> rfl
 rw [show Nat.xor j _=j^^^f3 (nw::e::f8 h i (e5 f)) from congrArg (j^^^·) k]
 set once:=j^^^f3 (nw::e::f8 h i (e5 f))
 simp only [c4,U6,L5,f8,List.all_cons,List.all_append,List.all_reverse,
  A4,u7,l7,K3,T2,g3,Nat.or_assoc,Bool.and_assoc]
 cases Nat.beq (Nat.land once nw.s0) 0 <;> cases Nat.beq (Nat.land once nw.a0) 0 <;>
 cases Nat.beq (Nat.land once e.s0) 0 <;> cases Nat.beq (Nat.land once e.a0) 0 <;>
 simp [Nat.or_assoc]
lemma F1 (i:ℕ) (nw:E) (f h:List E) (e:c6) :
  F5 i nw.s0 nw.s1 nw.a0 f h e =
   n7 i (nw::f8 f h (e5 e)):=by
 unfold F5;rw [x7,x7,U7,x7,L7];have j :
   ((((0|||(nw.s1&&&f0 f)|||f3 f) |||
    ((nw.s1|||f0 f)&&&f0 h)|||f3 h) |||
    (((nw.s1|||f0 f)|||f0 h)&&&f0 (e5 e))|||f3 (e5 e))) =
   f3 (nw::f8 f h (e5 e)):=by
  simp only [f8,f3,f0,L8,F9,U8,L3,h7,g3];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land,Nat.zero_testBit]
  cases nw.s1.testBit r <;> cases (f0 f).testBit r <;> cases (f3 f).testBit r <;>
  cases (f0 h).testBit r <;> cases (f3 h).testBit r <;>
  cases (f0 (e5 e)).testBit r <;> cases (f3 (e5 e)).testBit r <;> rfl
 rw [show Nat.xor i _=i^^^f3 (nw::f8 f h (e5 e)) from congrArg (i^^^·) j]
 set once:=i^^^f3 (nw::f8 f h (e5 e))
 simp only [c4,U6,L5,f8,List.all_cons,List.all_append,List.all_reverse,
  A4,u7,l7,K3,T2,g3,Nat.or_assoc,Bool.and_assoc]
 cases Nat.beq (Nat.land once nw.s0) 0 <;> cases Nat.beq (Nat.land once nw.a0) 0 <;>
 simp [Nat.or_assoc]
def y3 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Py (z:ℕ) (ws:List E):y3 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (y3 z xs) true (Nat.beq z x.tt)=_;rw [c4,ih,List.map_cons,List.contains_cons];have hq:Nat.beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def p7 (e z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (y3 z ws))
   false (Nat.beq z e))
  false (Nat.beq z 0)
def i9 (z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (y3 z ws))
  false (Nat.beq z 0)
def j0 (e z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (y3 z ws))
  false (Nat.beq z e)
theorem U1 {e z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map E.tt) :
  p7 e z ws=true:=by
 unfold p7;simp only [c4,Py];have b0:Nat.beq z 0=false:=by
  cases h:Nat.beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:Nat.beq z e=false:=by
  cases h:Nat.beq z e
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map E.tt).contains z=false:=by
  cases h:(ws.map E.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,Bool.false_eq_true,↓reduceIte]
theorem Fe {e z:ℕ} {ws:List E} (h:p7 e z ws=true) :
  i9 z ws=true:=by
 unfold p7 at h;unfold i9;simp only [c4] at h ⊢
 cases h0:Nat.beq z 0 <;> cases h1:Nat.beq z e <;> cases hm:y3 z ws <;> simp_all
theorem Fm {e z:ℕ} {ws:List E} (h:p7 e z ws=true) :
  j0 e z ws=true:=by
 unfold p7 at h;unfold j0;simp only [c4] at h ⊢
 cases h0:Nat.beq z 0 <;> cases h1:Nat.beq z e <;> cases hm:y3 z ws <;> simp_all
def c5 (xs e:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun e=>k e)
  (fun x _ ih e=>ih (x::e)) xs e
theorem i8 (xs:List E):∀ e k,c5 xs e k=k (xs.reverse++e):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro e k;change c5 xs (x::e) k=_;rw [ih];simp
def q1 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem V2 (target:ℕ) (ws:List E):q1 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [q1];rfl
  | cons _ _=>simp [q1]
def q3 (nb:Bool) (target e:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (b3 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt e) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (b3 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def u8 (nb:Bool) (f target e:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (b3 (Nat.beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt e) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (let ab:=Nat.land a.tt b.tt;
     let aob:=Nat.lor a.tt b.tt;
      b3 (Nat.beq a.tt target)
      (b3 (Nat.beq b.tt target)
      (b3 (Nat.beq ab target)
      (b3 (Nat.beq aob target)
       (Bool.rec (motive:=fun _=>Bool) false
        (b3 (Nat.beq ab e)
        (b3 (Nat.beq aob e)
         (let na:=Nat.xor f a.tt;
         let nbw:=Nat.xor f b.tt;
          b3 (Nat.beq (Nat.land na b.tt) target)
          (b3 (Nat.beq (Nat.lor na b.tt) target)
          (b3 (Nat.beq (Nat.land a.tt nbw) target)
             (Nat.beq (Nat.lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (let ab:=Nat.land a.tt b.tt;
      let aob:=Nat.lor a.tt b.tt;
       b3 (Nat.beq a.tt target)
       (b3 (Nat.beq b.tt target)
       (b3 (Nat.beq c.tt target)
       (b3 (Nat.beq (Nat.land ab c.tt) target)
       (b3 (Nat.beq (Nat.lor aob c.tt) target)
       (b3 (Nat.beq (Nat.lor ab c.tt) target)
       (b3 (Nat.beq (Nat.land aob c.tt) target)
       (b3 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (b3 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (b3 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def f4 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem r5 (ws:List E):f4 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change f4 _+1=_+1;rw [ih]
def f9 (e tt i j h f l:ℕ) (a b:E) (k:E->Bool):Bool :=
 let x:=Nat.lor a.a b.a;
 let y:=Nat.land a.b b.b;
 let zc:=Nat.lor x y;
 let znc:=Nat.xor e zc;
  k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩
def g0 (e tt i j h f l:ℕ) (a b:E) (k:E->Bool):Bool :=
 let x:=Nat.land a.a b.a;
 let y:=Nat.lor a.b b.b;
 let zc:=Nat.lor x y;
 let znc:=Nat.xor e zc;
  k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩
def y0 (k j e i ls pz:ℕ) (f:Bool) (h:ℕ->ℕ->List E->Bool) (ws:List E) :
  List E->List E->Bool :=
 fun rem pre =>
  List.rec (motive:=fun _=>List E->Bool) (fun _=>false)
   (fun a post ih pre =>
    b3
     (Bool.rec (motive:=fun _=>Bool) false
      (let tt:=Nat.xor k a.tt;
       Bool.rec (motive:=fun _=>Bool) false
        (let pz0:=Nat.sub pz a.c;
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (let baseZ0:=Nat.lor (Nat.lor (Y pre) (Y post)) a.a0;
            let zlo:=Nat.xor j a.lo;
            let zhi:=Nat.xor j a.hi;
             c5 pre post fun r =>
              let nw:E:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
              b3
               (Bool.rec (motive:=fun _=>Bool) false (h tt pz0 (nw::r)) (Nat.beq baseZ0 j))
               (Bool.rec (motive:=fun _=>Bool) false
                (let pza:=Nat.sub pz0 a.c;
                 Bool.rec (motive:=fun _=>Bool) false
                  (Bool.rec (motive:=fun _=>Bool) false (h tt pza (nw::a::r)) (Nat.beq (Nat.lor baseZ0 a.s0) j))
                  (Nat.beq (Nat.land pza e) e))
                f))
           (p7 k tt ws))
          (Nat.beq (Nat.land pz0 e) e))
        (x1 ls a.tt tt))
      (Nat.beq (Nat.lor i a.s1) j))
     (ih (a::pre)))
   rem pre
noncomputable def B9 (o f e pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (l h:ℕ) (k n:List E) (i:l3) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc));
  Bool.rec (motive:=fun _=>Bool) false
   (let zlo:=Nat.land a.lo b.lo;
    let zhi:=Nat.land a.hi b.hi;
    let zs1:=Nat.xor zlo zhi;
    let zs0:=Nat.land zlo zs1;
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (let za0:=Nat.xor zs1 zs0;
        f9 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         c5 n (z9 i) fun m=>c5 k m fun r=>j tt pz0 (nw::r))
       (i9 tt ws))
      (Nat.beq (Nat.lor (Nat.lor l h) zs0) o))
   (Nat.beq (Nat.land pz0 f) f)
noncomputable def C2 (k p f e pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (n h:ℕ) (l o:List E) (i:l3) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc));
  Bool.rec (motive:=fun _=>Bool) false
   (let zlo:=Nat.lor a.lo b.lo;
    let zhi:=Nat.lor a.hi b.hi;
    let zs1:=Nat.xor zlo zhi;
    let zs0:=Nat.land zlo zs1;
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (let za0:=Nat.xor zs1 zs0;
        g0 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         c5 o (z9 i) fun m=>c5 l m fun r=>j tt pz0 (nw::r))
       (j0 k tt ws))
      (Nat.beq (Nat.lor (Nat.lor n h) zs0) p))
   (Nat.beq (Nat.land pz0 f) f)
noncomputable def C3 (k l h e ls pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E)
  (m:l3) (i:List E) (f:ℕ):Bool :=
 l3.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a _ rest ih i f =>
   b3
    (l3.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 post ih2 mid pm0 =>
      b3 (let tt:=Nat.land a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (B9 l h e pz j ws a b pm0 suf0 i mid post tt) (g4 ls a.tt b.tt tt))
      (b3 (let tt:=Nat.lor a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (C2 k l h e pz j ws a b pm0 suf0 i mid post tt) (g4 ls a.tt b.tt tt))
       (ih2 (b::mid) (Nat.lor pm0 b.s0))))
     rest [] f)
    (ih (a::i) (Nat.lor f a.s0)))
  m i f
noncomputable def z6 (t q e f i sz pz:ℕ) (h:ℕ->ℕ->List E->Bool) (ws:List E)
  (l:Bool) (a b:E) (x s:ℕ) (u v:List E) (j:l3) (tt o n p:ℕ):Bool :=
 let zs1:=Nat.xor n p;
 let zs0:=Nat.land n zs1;
 let baseZ:=Nat.lor (Nat.lor x s) zs0;
  let mkC (k:E->List E->Bool):Bool :=
   Bool.rec (motive:=fun _=>Bool) false
    (let za0:=Nat.xor zs1 zs0;
     Bool.rec (motive:=fun _=>Bool)
      (f9 f tt n p zs0 zs1 za0 a b fun nw =>
       c5 v (z9 j) fun m=>c5 u m fun r=>k nw r)
      (g0 f tt n p zs0 zs1 za0 a b fun nw =>
       c5 v (z9 j) fun m=>c5 u m fun r=>k nw r)
      l)
    (Bool.rec (motive:=fun _=>Bool) (i9 tt ws) (j0 t tt ws) l)
  b3 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt o (nw::r)) (Nat.beq baseZ q))
  (b3
   (Bool.rec (motive:=fun _=>Bool) false
    (let pza:=Nat.sub o a.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pza (nw::a::r)) (Nat.beq (Nat.land pza e) e))
    (Nat.beq (Nat.lor baseZ a.s0) q))
  (b3
   (Bool.rec (motive:=fun _=>Bool) false
    (let pzb:=Nat.sub o b.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pzb (nw::b::r)) (Nat.beq (Nat.land pzb e) e))
    (Nat.beq (Nat.lor baseZ b.s0) q))
   (Bool.rec (motive:=fun _=>Bool) false
    (let pzab:=Nat.sub (Nat.sub o a.c) b.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pzab (nw::a::b::r)) (Nat.beq (Nat.land pzab e) e))
    (Nat.ble (Nat.succ sz) i))))
noncomputable def G1 (l m e f h sz ls pz:ℕ) (k:ℕ->ℕ->List E->Bool) (ws:List E)
  (n:l3) (j:List E) (i:ℕ):Bool :=
 l3.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a _ rest ih j i =>
   b3
    (l3.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 post ih2 mid pm0 =>
      b3
       (let tt:=Nat.land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=Nat.land a.lo b.lo;let zhi:=Nat.land a.hi b.hi;
            z6 l m e f h sz pz k ws false a b pm0 suf0 j mid post tt pz0 zlo zhi)
           (Nat.beq (Nat.land pz0 e) e))
         (g4 ls a.tt b.tt tt))
      (b3
       (let tt:=Nat.lor a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=Nat.lor a.lo b.lo;let zhi:=Nat.lor a.hi b.hi;
            z6 l m e f h sz pz k ws true a b pm0 suf0 j mid post tt pz0 zlo zhi)
           (Nat.beq (Nat.land pz0 e) e))
         (g4 ls a.tt b.tt tt))
       (ih2 (b::mid) (Nat.lor pm0 b.s0))))
     rest [] i)
    (ih (a::j) (Nat.lor i a.s0)))
  n j i
noncomputable def x9 (ls:ℕ)
  (e f:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c6->ℕ->Bool)
  (l2:c6):Bool :=
 let inFree (a:E) (pre:List E) (rem:c6) (pre1 pre0:ℕ):Bool :=
  c6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    b3 (let tt:=Nat.land a.tt b.tt;e a b pm1 suf1 pm0 suf0 pre mid post tt)
    (b3 (let tt:=Nat.lor a.tt b.tt;f a b pm1 suf1 pm0 suf0 pre mid post tt)
     (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLt (a:E) (pre:List E) (rem:c6) (pre1 pre0:ℕ):Bool :=
  c6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    b3
     (Bool.rec (motive:=fun _=>Bool)
      (let tt:=Nat.lor a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (f a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls))
      (b3 (let tt:=Nat.land a.tt b.tt;e a b pm1 suf1 pm0 suf0 pre mid post tt)
         (let tt:=Nat.lor a.tt b.tt;f a b pm1 suf1 pm0 suf0 pre mid post tt))
      (Nat.beq b.tt ls))
     (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGt (a:E) (pre:List E) (rem:c6) (pre1 pre0:ℕ):Bool :=
  c6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    b3
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (let tt:=Nat.land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) (e a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls))
       false (Nat.ble b.tt ls))
      (let tt:=Nat.land a.tt b.tt;e a b pm1 suf1 pm0 suf0 pre mid post tt)
      (Nat.beq b.tt ls))
    (b3 (let tt:=Nat.lor a.tt b.tt;f a b pm1 suf1 pm0 suf0 pre mid post tt)
     (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLtNE (a:E) (pre:List E) (rem:c6) (pre1 pre0:ℕ):Bool :=
  c6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    b3
     (let tt:=Nat.lor a.tt b.tt;
      Bool.rec (motive:=fun _=>Bool) (f a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls))
     (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGtNE (a:E) (pre:List E) (rem:c6) (pre1 pre0:ℕ):Bool :=
  c6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    b3
     (Bool.rec (motive:=fun _=>Bool)
      (let tt:=Nat.land a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (e a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls))
      false (Nat.ble b.tt ls))
    (b3 (let tt:=Nat.lor a.tt b.tt;f a b pm1 suf1 pm0 suf0 pre mid post tt)
     (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0))))
   rem [] pre1 pre0
 Bool.rec (motive:=fun _=>Bool)
  (c6.rec (motive:=fun _=>Bool) false
   (fun a _ _ rest _ =>
    Bool.rec (motive:=fun _=>Bool)
     (c6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ rest ih pre pre1 pre0 =>
       b3
        (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (inGt a pre rest pre1 pre0) (inLt a pre rest pre1 pre0) (Nat.ble a.tt ls))
         (inFree a pre rest pre1 pre0)
         (Nat.beq a.tt ls))
        (ih (a::pre) (Nat.lor pre1 a.s1) (Nat.lor pre0 a.s0)))
      l2 [] 0 0)
     (b3 (inFree a [] rest 0 0)
      (c6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ rest2 ih pre pre1 pre0 =>
        b3
         (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 pre rest2 pre1 pre0) (inLtNE a2 pre rest2 pre1 pre0) (Nat.ble a2.tt ls))
         (ih (a2::pre) (Nat.lor pre1 a2.s1) (Nat.lor pre0 a2.s0)))
       rest [a] a.s1 a.s0))
     (Nat.beq a.tt ls))
   l2)
  (c6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ rest ih pre pre1 pre0 =>
    b3 (inFree a pre rest pre1 pre0) (ih (a::pre) (Nat.lor pre1 a.s1) (Nat.lor pre0 a.s0)))
   l2 [] 0 0)
  (Nat.beq ls 0)
noncomputable def D3 (k j f e i ls pz:ℕ) (h:ℕ->ℕ->List E->Bool) (ws:List E) (l2:c6):Bool :=
 let bOneG (isOr:Bool) (a b:E) (pm1 suf1:ℕ) (pre mid:List E) (post:c6) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=Nat.xor zlo zhi;
  let other1:=Nat.lor pm1 suf1;
  let baseZ:=Nat.lor other1 zs1;
   b3
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (let zs0:=Nat.land zlo zs1;
       let za0:=Nat.xor zs1 zs0;
        Bool.rec (motive:=fun _=>Bool)
         (f9 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          c5 mid (e5 post) fun m=>c5 pre m fun r=>h tt pz0 (nw::r))
         (g0 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          c5 mid (e5 post) fun m=>c5 pre m fun r=>h tt pz0 (nw::r))
         isOr)
      (Bool.rec (motive:=fun _=>Bool) (i9 tt ws) (j0 k tt ws) isOr))
     (Nat.beq baseZ j))
   (b3
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false
       (let zs0:=Nat.land zlo zs1;
        let za0:=Nat.xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (Bool.rec (motive:=fun _=>Bool) false
            (Bool.rec (motive:=fun _=>Bool)
             (f9 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              c5 mid (e5 post) fun m=>c5 pre m fun r=>h tt pza (nw::a::r))
             (g0 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              c5 mid (e5 post) fun m=>c5 pre m fun r=>h tt pza (nw::a::r))
             isOr)
            (Bool.rec (motive:=fun _=>Bool) (i9 tt ws) (j0 k tt ws) isOr))
           (y8 j zs0 zs1 za0 a pre mid post))
          (t1 j other1 zs0 za0 a.s0 a.a0))
       (Nat.beq (Nat.land pza f) f))
     (Nat.beq (Nat.lor baseZ a.s1) j))
   (b3
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false
       (let zs0:=Nat.land zlo zs1;
        let za0:=Nat.xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (Bool.rec (motive:=fun _=>Bool) false
            (Bool.rec (motive:=fun _=>Bool)
             (f9 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              c5 mid (e5 post) fun m=>c5 pre m fun r=>h tt pzb (nw::b::r))
             (g0 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              c5 mid (e5 post) fun m=>c5 pre m fun r=>h tt pzb (nw::b::r))
             isOr)
            (Bool.rec (motive:=fun _=>Bool) (i9 tt ws) (j0 k tt ws) isOr))
           (y8 j zs0 zs1 za0 b pre mid post))
          (t1 j other1 zs0 za0 b.s0 b.a0))
       (Nat.beq (Nat.land pzb f) f))
     (Nat.beq (Nat.lor baseZ b.s1) j))
    (Bool.rec (motive:=fun _=>Bool) false
     (let zs0:=Nat.land zlo zs1;
      Bool.rec (motive:=fun _=>Bool) false
       (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c;
        Bool.rec (motive:=fun _=>Bool) false
         (Bool.rec (motive:=fun _=>Bool) false
          (let za0:=Nat.xor zs1 zs0;
           Bool.rec (motive:=fun _=>Bool)
            (f9 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             c5 mid (e5 post) fun m=>c5 pre m fun r=>h tt pzab (nw::a::b::r))
            (g0 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             c5 mid (e5 post) fun m=>c5 pre m fun r=>h tt pzab (nw::a::b::r))
            isOr)
          (Bool.rec (motive:=fun _=>Bool) (i9 tt ws) (j0 k tt ws) isOr))
         (Nat.beq (Nat.land pzab f) f))
       (Nat.beq (Nat.lor i zs0) j))
     (Nat.beq (Nat.lor i zs1) j))))
 let doAnd (a b:E) (pm1 suf1 _ _:ℕ) (pre mid:List E) (post:c6) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=Nat.land a.lo b.lo;
     let zhi:=Nat.land a.hi b.hi;
      bOneG false a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (Nat.beq (Nat.land pz0 f) f)
 let doOr (a b:E) (pm1 suf1 _ _:ℕ) (pre mid:List E) (post:c6) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=Nat.lor a.lo b.lo;
     let zhi:=Nat.lor a.hi b.hi;
      bOneG true a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (Nat.beq (Nat.land pz0 f) f)
 x9 ls doAnd doOr l2
noncomputable def D2 (i j f e ls pz:ℕ) (h:ℕ->ℕ->List E->Bool) (ws:List E) (l2:c6):Bool :=
 let bOneG (isOr:Bool) (a b:E) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List E) (post:c6) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=Nat.xor zlo zhi;
  let zs0:=Nat.land zlo zs1;
  let base0:=Nat.lor (Nat.lor pm0 suf0) zs0;
   b3
    (let other1:=Nat.lor pm1 suf1;
     Bool.rec (motive:=fun _=>Bool) false
      (let za0:=Nat.xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool) false
        (Bool.rec (motive:=fun _=>Bool) false
         (Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool)
           (f9 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            c5 mid (e5 post) fun m=>c5 pre m fun r=>h tt pz0 (nw::r))
           (g0 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            c5 mid (e5 post) fun m=>c5 pre m fun r=>h tt pz0 (nw::r))
           isOr)
          (Bool.rec (motive:=fun _=>Bool) (i9 tt ws) (j0 i tt ws) isOr))
         (F5 j zs0 zs1 za0 pre mid post))
        (b3 (Nat.beq (Nat.lor other1 zs0) j) (Nat.beq (Nat.lor other1 za0) j)))
      (Nat.beq (Nat.lor other1 zs1) j))
   (b3
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=Nat.xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (f9 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           c5 mid (e5 post) fun m=>c5 pre m fun r=>h tt pza (nw::a::r))
          (g0 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           c5 mid (e5 post) fun m=>c5 pre m fun r=>h tt pza (nw::a::r))
          isOr)
        (Bool.rec (motive:=fun _=>Bool) (i9 tt ws) (j0 i tt ws) isOr))
       (Nat.beq (Nat.land pza f) f))
     (Nat.beq (Nat.lor base0 a.s0) j))
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=Nat.xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (f9 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           c5 mid (e5 post) fun m=>c5 pre m fun r=>h tt pzb (nw::b::r))
          (g0 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           c5 mid (e5 post) fun m=>c5 pre m fun r=>h tt pzb (nw::b::r))
          isOr)
        (Bool.rec (motive:=fun _=>Bool) (i9 tt ws) (j0 i tt ws) isOr))
       (Nat.beq (Nat.land pzb f) f))
     (Nat.beq (Nat.lor base0 b.s0) j)))
 let doAnd (a b:E) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List E) (post:c6) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=Nat.land a.lo b.lo;let zhi:=Nat.land a.hi b.hi;
     bOneG false a b pm1 suf1 pm0 suf0 pre mid post tt pz0 zlo zhi)
    (Nat.beq (Nat.land pz0 f) f)
 let doOr (a b:E) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List E) (post:c6) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=Nat.lor a.lo b.lo;let zhi:=Nat.lor a.hi b.hi;
     bOneG true a b pm1 suf1 pm0 suf0 pre mid post tt pz0 zlo zhi)
    (Nat.beq (Nat.land pz0 f) f)
 x9 ls doAnd doOr l2
noncomputable def D4 (l j e f ls pz:ℕ) (i:Bool) (h:ℕ->ℕ->List E->Bool) (ws:List E) (l2:c6):Bool :=
 let bOneG (isOr:Bool) (a b:E) (pm1 suf1:ℕ) (pre mid:List E) (post:c6) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=Nat.xor zlo zhi;
  let baseZ:=Nat.lor (Nat.lor pm1 suf1) zs1;
   let mkC (k:E->List E->Bool):Bool :=
    Bool.rec (motive:=fun _=>Bool) false
     (let zs0:=Nat.land zlo zs1;
      let za0:=Nat.xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool)
        (f9 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
         c5 mid (e5 post) fun m=>c5 pre m fun r=>k nw r)
        (g0 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
         c5 mid (e5 post) fun m=>c5 pre m fun r=>k nw r)
        isOr)
     (Bool.rec (motive:=fun _=>Bool) (i9 tt ws) (j0 l tt ws) isOr)
   b3 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pz0 (nw::r)) (Nat.beq baseZ j))
   (b3
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pza (nw::a::r)) (Nat.beq (Nat.land pza e) e))
     (Nat.beq (Nat.lor baseZ a.s1) j))
   (b3
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pzb (nw::b::r)) (Nat.beq (Nat.land pzb e) e))
     (Nat.beq (Nat.lor baseZ b.s1) j))
    (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c;
     Bool.rec (motive:=fun _=>Bool) false
      (mkC fun nw r =>
       Bool.rec (motive:=fun _=>Bool)
        (h tt pzab (nw::a::b::r))
        (Bool.rec (motive:=fun _=>Bool) false (h tt pzab (nw::a::b::r)) (n7 j (nw::a::b::r)))
        i)
      (Nat.beq (Nat.land pzab e) e))))
 let doAnd (a b:E) (pm1 suf1 _ _:ℕ) (pre mid:List E) (post:c6) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=Nat.land a.lo b.lo;let zhi:=Nat.land a.hi b.hi;
     bOneG false a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (Nat.beq (Nat.land pz0 e) e)
 let doOr (a b:E) (pm1 suf1 _ _:ℕ) (pre mid:List E) (post:c6) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=Nat.lor a.lo b.lo;let zhi:=Nat.lor a.hi b.hi;
     bOneG true a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (Nat.beq (Nat.land pz0 e) e)
 x9 ls doAnd doOr l2
noncomputable def G4 (i target j h e nk:ℕ)
  (f:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 let sz:=f4 ws;
  let maxNext:=Nat.succ nk;
   b3 (q1 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (G9 ws fun wsCut0 l0 =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool)
        (G1 i j h e maxNext sz ls pz f ws l0 [] 0)
        (C3 i j h e ls pz f ws l0 [] 0)
        (Nat.beq sz (Nat.succ maxNext)))
       (Nat.beq wsCut0 j))
     (Nat.ble sz (Nat.succ maxNext)))
noncomputable def G7 (h target k f e nk:ℕ)
  (i j:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 let sz:=f4 ws;
  let maxNext:=Nat.succ nk;
   b3 (q1 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool)
        (H0 ws fun wsCut0 l2 =>
         b3 (D4 h k f e ls pz (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) j ws l2)
           (y0 h k f wsCut0 ls pz true i ws ws []))
        (H0 ws fun wsCut0 l2 =>
         b3 (D3 h k f e wsCut0 ls pz j ws l2)
           (y0 h k f wsCut0 ls pz true i ws ws []))
        (Nat.beq (Nat.succ sz) maxNext))
       (H0 ws fun wsCut0 l2 =>
        b3 (D2 h k f e ls pz j ws l2)
          (y0 h k f wsCut0 ls pz false i ws ws []))
       (Nat.beq sz maxNext))
      (G9 ws fun wsCut0 l0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (C3 h k f e ls pz i ws l0 [] 0)
        (Nat.beq wsCut0 k))
      (Nat.beq sz (Nat.succ maxNext)))
     (Nat.ble sz (Nat.succ maxNext)))
noncomputable def q9 (h target e i f:ℕ) :
  ℕ->(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool) :=
 let laneOnes:=Nat.shiftRight f 5;
  Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
   (fun _ _ ws=>q1 target ws,fun _ _ ws=>q1 target ws)
   (fun k ih =>
    Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
     (fun _ _ ws=>q3 false target e ws,fun _ _ ws=>q3 true target e ws)
     (fun k1 _ =>
      Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
       (fun _ _ ws=>u8 false h target e ws,fun _ _ ws=>u8 true h target e ws)
       (fun k2 _ =>
        Prod.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
         (fun ih0 ih1 =>
          (G4 h target i f laneOnes (Nat.succ (Nat.succ k2)) ih0,
           G7 h target i f laneOnes (Nat.succ (Nat.succ k2)) ih0 ih1))
         ih)
       k1)
     k)
noncomputable def i1 (h target e i f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List E):Bool :=
 if nb then (q9 h target e i f k).2 ls pz ws
 else (q9 h target e i f k).1 ls pz ws
theorem F3 (h target f i e k:ℕ) :
  q9 h target f i e (k+3) =
   (G4 h target i e (Nat.shiftRight e 5) (k+2)
    (q9 h target f i e (k+2)).1,
    G7 h target i e (Nat.shiftRight e 5) (k+2)
    (q9 h target f i e (k+2)).1
    (q9 h target f i e (k+2)).2):=by
 rfl
def x0 (h:ℕ) (e f:Bool) (ls pz:ℕ) (c:List E):List g7 :=
 if e then (if Nat.beq (a6 false c) h then [⟨ls,pz,c⟩] else [])
 else if f then (if n7 h c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def i4 (l i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb j:ℕ) (r k:List E) (h:Bool):List g7 :=
 let tt:=if h then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !g4 ls a.tt b.tt tt then [] else
 let pz0:=if h then Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))
       else Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))
 if !Nat.beq (Nat.land pz0 f) f then [] else
 if !(if h then j0 l tt ws else i9 tt ws) then [] else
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
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
 let other:=Nat.lor j (a6 d k)
 let baseZ:=Nat.lor other (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) e&&Nat.beq baseZ i &&
   (!(d&&Nat.beq sz e)||(Nat.beq (Nat.lor other zs0) i||Nat.beq (Nat.lor other za0) i))
  then x0 i false (d&&Nat.beq sz e) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz e&&Nat.beq (Nat.land pza f) f &&
   ((d&&Nat.beq sz e)||Nat.beq (Nat.lor baseZ sa) i) &&
   (!(d&&Nat.beq (Nat.succ sz) e)||t1 i other zs0 za0 a.s0 a.a0)
  then x0 i (d&&Nat.beq sz e) (d&&Nat.beq (Nat.succ sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz e&&Nat.beq (Nat.land pzb f) f &&
   ((d&&Nat.beq sz e)||Nat.beq (Nat.lor baseZ sb) i) &&
   (!(d&&Nat.beq (Nat.succ sz) e)||t1 i other zs0 za0 b.s0 b.a0)
  then x0 i (d&&Nat.beq sz e) (d&&Nat.beq (Nat.succ sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) e&&Nat.beq (Nat.land pzab f) f
  then x0 i (d&&Nat.beq (Nat.succ sz) e) (d&&Nat.beq (Nat.succ (Nat.succ sz)) e) tt pzab (nw::a::b::r) else [])
def i5 (h i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (j:List E) :
  List E->List E->ℕ->List g7
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=c9 d b
  let r:=f8 j mid post
  i4 h i f d e sz ls pz ws a b sa sb pmCut r post false ++
  i4 h i f d e sz ls pz ws a b sa sb pmCut r post true ++
  i5 h i f d e sz ls pz ws a sa j post (b::mid) (Nat.lor pmCut sb)
def g8 (h i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List g7
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=c9 d a
  i5 h i f d e sz ls pz ws a sa pre rest [] preCut ++
  g8 h i f d e sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
def z5 (i j e:ℕ) (f sz ls pz:ℕ) (ws:List E) (a:E) (h:ℕ) (r k:List E):List g7 :=
 let tt:=Nat.xor i a.tt
 if !x1 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 e) e then [] else
 if !p7 i tt ws then [] else
 let zlo:=Nat.xor j a.lo
 let zhi:=Nat.xor j a.hi
 let nw:E:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=Nat.lor (Nat.lor h (a6 false k)) a.a0
 (if Nat.ble sz f&&Nat.beq baseZ0 j then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) f&&Nat.beq (Nat.land pza e) e&&Nat.beq (Nat.lor baseZ0 a.s0) j
  then [⟨tt,pza,nw::a::r⟩] else [])
def q4 (h i f:ℕ) (e sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List g7
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  z5 h i f e sz ls pz ws a preCut0 (pre.reverse++post) post ++
  q4 h i f e sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
def i0 (f h e nk:ℕ) (p:Bool×g7):List (Bool×g7) :=
 let sz:=f4 p.2.ws
 let maxNext:=Nat.succ nk
 if !p.1||Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (a6 false p.2.ws) h then
   (g8 f h e false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (g8 f h e true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (q4 f h e maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma j2 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma j3 (i:ℕ) (e h:Bool) (ls pz:ℕ) (c:List E) (f:g7->Bool) :
  (x0 i e h ls pz c).any f =
   if e then (Nat.beq (a6 false c) i&&f ⟨ls,pz,c⟩)
   else if h then (n7 i c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold x0;cases e <;> cases h <;> cases Nat.beq (a6 false c) i <;> cases n7 i c <;> simp
lemma E7 (nw a b:E) (f h e:List E) :
  a6 false (nw::a::b::f8 f h e) =
   Nat.lor (Y (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [f8,k8,l6,v7,K7,c9,c4,g3];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (a6 false f).testBit r <;> cases (a6 false h).testBit r <;> cases (a6 false e).testBit r <;> rfl
lemma v5 (nw a:E) (f h e:List E) :
  a6 false (nw::a::f8 f h e) =
   Nat.lor (Nat.lor (Nat.lor (Nat.lor (Y f) (Y h)) (Y e)) nw.s0) a.s0:=by
 simp only [f8,k8,l6,v7,K7,c9,c4,g3];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (a6 false f).testBit r <;> cases (a6 false h).testBit r <;> cases (a6 false e).testBit r <;> rfl
theorem Gi (p o f e ls pz:ℕ) (m:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (n:ℕ) (q r i:List E) :
  (Bool.rec (motive:=fun _=>Bool) false
   (B9 o f (Nat.shiftRight f 5) pz m ws a b n (Y i) q r (n9 i) (Nat.land a.tt b.tt))
   (g4 ls a.tt b.tt (Nat.land a.tt b.tt))) =
  (i4 p o f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 n (f8 q r i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold B9 f9 i4 f8;simp only [O,c4,i8,K0,k8,j3,Bool.false_and,Bool.false_eq_true,↓reduceIte];have l:Nat.ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 ≤ e;omega)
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
     cases i9 (Nat.land a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,l,k,j,
        Bool.true_and,Bool.false_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true,
        List.any_append,List.any_nil,Bool.or_false,j2,j3]
       cases Nat.beq (Nat.lor (Nat.lor n (a6 false i)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) o <;> simp
theorem Gp (m p f e ls pz:ℕ) (n:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (o:ℕ) (q r i:List E) :
  (Bool.rec (motive:=fun _=>Bool) false
   (C2 m p f (Nat.shiftRight f 5) pz n ws a b o (Y i) q r (n9 i) (Nat.lor a.tt b.tt))
   (g4 ls a.tt b.tt (Nat.lor a.tt b.tt))) =
  (i4 m p f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 o (f8 q r i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold C2 g0 i4 f8;simp only [O,c4,i8,K0,k8,j3,Bool.false_and,Bool.false_eq_true,↓reduceIte];have l:Nat.ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 ≤ e;omega)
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
     cases j0 m (Nat.lor a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,l,k,j,
        Bool.true_and,Bool.false_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true,
        List.any_append,List.any_nil,Bool.or_false,j2,j3]
       cases Nat.beq (Nat.lor (Nat.lor o (a6 false i)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) p <;> simp
theorem F4 (i n e f ls pz:ℕ) (h:ℕ->ℕ->List E->Bool) (ws:List E) :
  ∀ o j m,
   C3 i n e (Nat.shiftRight e 5) ls pz h ws (n9 o) j m =
    (g8 i n e false f (Nat.succ f) ls pz ws o j m).any (fun s=>h s.ls s.pz s.ws):=by
 have p:∀ a j o l k,
   l3.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
    (fun b suf0 post ih2 l k =>
     b3 (c8 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (B9 n e (Nat.shiftRight e 5) pz h ws a b k suf0 j l post tt) (g4 ls a.tt b.tt tt))
     (b3 (c8 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (C2 i n e (Nat.shiftRight e 5) pz h ws a b k suf0 j l post tt) (g4 ls a.tt b.tt tt))
      (ih2 (b::l) (Nat.lor k b.s0))))
    (n9 o) l k =
   (i5 i n e false f (Nat.succ f) ls pz ws a a.s0 j o l k).any (fun s=>h s.ls s.pz s.ws):=by
  intro a j o;induction o with
  | nil=>intro _ _;rfl
  | cons b post ih =>
   intro l k;change b3 (c8 (Nat.land a.tt b.tt) fun tt=>Bool.rec false (B9 n e (Nat.shiftRight e 5) pz h ws a b k (Y post) j l (n9 post) tt) (g4 ls a.tt b.tt tt))
    (b3 (c8 (Nat.lor a.tt b.tt) fun tt=>Bool.rec false (C2 i n e (Nat.shiftRight e 5) pz h ws a b k (Y post) j l (n9 post) tt) (g4 ls a.tt b.tt tt))
     _)=_
   rw [c0,c0,ih];simp only [i5,c9,List.any_append];rw [Bool.or_assoc]
   congr 1
   . rw [O];simpa only [f8,List.append_assoc] using Gi i n e f ls pz h ws a b k j l post
   . congr 1
     rw [O];simpa only [f8,List.append_assoc] using Gp i n e f ls pz h ws a b k j l post
 intro o;induction o with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro j m
  conv_lhs=>unfold C3
  change b3 _ (C3 i n e (Nat.shiftRight e 5) ls pz h ws (n9 rest) (a::j) (Nat.lor m a.s0))=_;rw [c0,ih];simp only [g8,c9,List.any_append]
  congr 1
  exact p a j rest [] m
theorem T9 (j q e f sz ls pz:ℕ) (k:ℕ->ℕ->List E->Bool) (ws:List E)
  (x:sz ≤ f) :
  ∀ v l o,
   G1 j q e (Nat.shiftRight e 5) f sz ls pz k ws (n9 v) l o =
    (g8 j q e false f sz ls pz ws v l o).any (fun s=>k s.ls s.pz s.ws):=by
 have u:Nat.ble (Nat.sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1 ≤ f;omega)
 have t:Nat.ble sz f=true:=Nat.ble_eq.mpr x;have r:∀ (i:Bool) (a b:E) (m:ℕ) (l n h:List E),
   (Bool.rec (motive:=fun _=>Bool) false
    (c8 (Nat.sub pz (if i then Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc) else Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) fun pz0 =>
     Bool.rec (motive:=fun _=>Bool) false
      (c8 (if i then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) fun zlo =>
       c8 (if i then Nat.lor a.hi b.hi else Nat.land a.hi b.hi) fun zhi =>
        z6 j q e (Nat.shiftRight e 5) f sz pz k ws i a b m (Y h) l n (n9 h)
         (if i then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) pz0 zlo zhi)
      (Nat.beq (Nat.land pz0 e) e))
    (g4 ls a.tt b.tt (if i then Nat.lor a.tt b.tt else Nat.land a.tt b.tt))) =
   (i4 j q e false f sz ls pz ws a b a.s0 b.s0 m (f8 l n h) h i).any (fun s=>k s.ls s.pz s.ws):=by
  intro i a b m l n h;unfold z6 f9 g0 i4 f8;simp only [O,c4,i8,c0,K0,k8,u,t,
   Bool.false_and,Bool.true_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true]
  cases i <;> simp only [↓reduceIte,Bool.false_eq_true]
  . cases g4 ls a.tt b.tt (Nat.land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
        cases i9 (Nat.land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,j2,j3,Bool.or_assoc]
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
        cases j0 j (Nat.lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,j2,j3,Bool.or_assoc]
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
  conv_lhs=>unfold G1
  change b3 _ (G1 j q e (Nat.shiftRight e 5) f sz ls pz k ws (n9 rest) (a::l) (Nat.lor o a.s0))=_;rw [c0,ih];simp only [g8,c9,List.any_append]
  congr 1
  clear ih;have y:∀ p n m,
    l3.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 h ih2 n m =>
      b3
       (c8 (Nat.land a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (c8 (Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (c8 (Nat.land a.lo b.lo) fun zlo=>c8 (Nat.land a.hi b.hi) fun zhi =>
            z6 j q e (Nat.shiftRight e 5) f sz pz k ws false a b m suf0 l n h tt pz0 zlo zhi)
           (Nat.beq (Nat.land pz0 e) e))
         (g4 ls a.tt b.tt tt))
      (b3
       (c8 (Nat.lor a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (c8 (Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (c8 (Nat.lor a.lo b.lo) fun zlo=>c8 (Nat.lor a.hi b.hi) fun zhi =>
            z6 j q e (Nat.shiftRight e 5) f sz pz k ws true a b m suf0 l n h tt pz0 zlo zhi)
           (Nat.beq (Nat.land pz0 e) e))
         (g4 ls a.tt b.tt tt))
       (ih2 (b::n) (Nat.lor m b.s0))))
     (n9 p) n m =
    (i5 j q e false f sz ls pz ws a a.s0 l p n m).any (fun s=>k s.ls s.pz s.ws):=by
   intro p;induction p with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro n m;change b3 (c8 (Nat.land a.tt b.tt) _) (b3 (c8 (Nat.lor a.tt b.tt) _) _)=_;rw [c0,c0,ih2];simp only [i5,c9,List.any_append,List.append_assoc]
    congr 1
    . rw [O]
      have hF:=r false a b m l n h;simp only [Bool.false_eq_true,↓reduceIte,f8,List.append_assoc] at hF;exact hF
    . congr 1
      rw [O];have hT:=r true a b m l n h;simp only [Bool.false_eq_true,↓reduceIte,f8,List.append_assoc] at hT;exact hT
  exact y rest [] o
theorem L0 (k o i j f sz ls pz:ℕ) (e:Bool)
  (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (u:sz ≤ f) (v:e=Nat.ble (Nat.succ sz) f) :
  ∀ q l,
   y0 k o i j ls pz e m ws q l=true ->
    (q4 k o i f sz ls pz ws q l (Y l)).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have p:Nat.ble sz f=true:=Nat.ble_eq.mpr u;intro q;induction q with
 | nil=>intro _ h;cases h
 | cons a post ih =>
  intro l h;change b3 _ (y0 k o i j ls pz e m ws post (a::l))=true at h;rw [c0,Bool.or_eq_true] at h;simp only [q4,List.any_append,Bool.or_eq_true]
  rcases h with h1 | h2
  . left
    unfold z5;simp only [O,c4,i8,c0,k8] at h1
    by_cases hw:Nat.beq (Nat.lor j a.s1) o=true
    . simp only [hw,↓reduceIte,O,c4] at h1
      by_cases hp:x1 ls a.tt (Nat.xor k a.tt)=true
      . simp only [hp,↓reduceIte,O,c4] at h1
        by_cases hg:Nat.beq (Nat.land (Nat.sub pz a.c) i) i=true
        . simp only [hg,↓reduceIte,O,c4] at h1
          by_cases hf:p7 k (Nat.xor k a.tt) ws=true
          . simp only [hf,↓reduceIte,O,c4,i8,c0,k8,Bool.or_eq_true] at h1
            simp only [hp,hg,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,
             j2,List.any_cons,List.any_nil,Bool.or_false,p,Bool.true_and,
             ← v,k8,Bool.or_eq_true]
            rcases h1 with hd | hk
            . left
              by_cases hb:Nat.beq (Nat.lor (Nat.lor (a6 false l) (a6 false post)) a.a0) o=true
              . simp only [hb,↓reduceIte] at hd;exact Bool.and_eq_true_iff.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:e=true
              . simp only [ha,↓reduceIte,O,c4] at hk
                by_cases n:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) i) i=true
                . simp only [n,↓reduceIte,O,c4] at hk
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
    have t:Y (a::l)=Nat.lor (Y l) a.s0:=by
     change a.s0|||Y l=Y l|||a.s0;exact Nat.or_comm _ _
    rw [← t];exact ih (a::l) h2
noncomputable abbrev I0 (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c6->ℕ->Bool) (a:E) (pre:List E) (l:c6) (mid:List E) (pm1 pm0:ℕ):Bool :=
 c6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   b3 (c8 (Nat.land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)
   (b3 (c8 (Nat.lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0)))) l mid pm1 pm0
noncomputable abbrev P8 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c6->ℕ->Bool) (a:E) (pre:List E) (l:c6) (mid:List E) (pm1 pm0:ℕ):Bool :=
 c6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   b3 (Bool.rec (motive:=fun _=>Bool)
    (c8 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls))
    (b3 (c8 (Nat.land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (c8 (Nat.lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt))
    (Nat.beq b.tt ls)) (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0))) l mid pm1 pm0
noncomputable abbrev P7 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c6->ℕ->Bool) (a:E) (pre:List E) (l:c6) (mid:List E) (pm1 pm0:ℕ):Bool :=
 c6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   b3 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (c8 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls)) false (Nat.ble b.tt ls))
    (c8 (Nat.land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (Nat.beq b.tt ls))
   (b3 (c8 (Nat.lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0)))) l mid pm1 pm0
noncomputable abbrev N4 (ls:ℕ) (doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c6->ℕ->Bool) (a:E) (pre:List E) (l:c6) (mid:List E) (pm1 pm0:ℕ):Bool :=
 c6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   b3 (c8 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls))
   (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0))) l mid pm1 pm0
noncomputable abbrev N3 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c6->ℕ->Bool) (a:E) (pre:List E) (l:c6) (mid:List E) (pm1 pm0:ℕ):Bool :=
 c6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   b3 (Bool.rec (motive:=fun _=>Bool) (c8 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (Nat.ble tt ls)) false (Nat.ble b.tt ls))
   (b3 (c8 (Nat.lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) (ih (b::mid) (Nat.lor pm1 b.s1) (Nat.lor pm0 b.s0)))) l mid pm1 pm0
noncomputable abbrev Bb (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c6->ℕ->Bool) (l:c6) (pre:List E) (pre1 pre0:ℕ):Bool :=
 c6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>b3 (I0 doAnd doOr a pre rest [] pre1 pre0) (ih (a::pre) (Nat.lor pre1 a.s1) (Nat.lor pre0 a.s0))) l pre pre1 pre0
noncomputable abbrev Bc (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c6->ℕ->Bool) (l:c6) (pre:List E) (pre1 pre0:ℕ):Bool :=
 c6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   b3 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (P7 ls doAnd doOr a pre rest [] pre1 pre0) (P8 ls doAnd doOr a pre rest [] pre1 pre0) (Nat.ble a.tt ls))
    (I0 doAnd doOr a pre rest [] pre1 pre0) (Nat.beq a.tt ls)) (ih (a::pre) (Nat.lor pre1 a.s1) (Nat.lor pre0 a.s0))) l pre pre1 pre0
noncomputable abbrev Bd (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c6->ℕ->Bool) (l:c6) (pre:List E) (pre1 pre0:ℕ):Bool :=
 c6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   b3 (Bool.rec (motive:=fun _=>Bool) (N3 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (N4 ls doOr a2 pre rest2 [] pre1 pre0) (Nat.ble a2.tt ls))
   (ih (a2::pre) (Nat.lor pre1 a2.s1) (Nat.lor pre0 a2.s0))) l pre pre1 pre0
theorem K9 (v aa n k sz ls pz:ℕ) (t:ℕ->ℕ->List E->Bool) (ws:List E)
  (q u:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c6->ℕ->Bool)
  (ab:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   g4 ls a.tt b.tt (Nat.land a.tt b.tt)=true ->
   q a b (Nat.lor (V e) (V f)) (V post) (Nat.lor (Y e) (Y f)) (Y post) e f (d6 post) (Nat.land a.tt b.tt)=true ->
   (i4 v aa n true k sz ls pz ws a b a.s1 b.s1 (Nat.lor (V e) (V f)) (f8 e f post) post false).any (fun s=>t s.ls s.pz s.ws)=true)
  (aj:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   g4 ls a.tt b.tt (Nat.lor a.tt b.tt)=true ->
   u a b (Nat.lor (V e) (V f)) (V post) (Nat.lor (Y e) (Y f)) (Y post) e f (d6 post) (Nat.lor a.tt b.tt)=true ->
   (i4 v aa n true k sz ls pz ws a b a.s1 b.s1 (Nat.lor (V e) (V f)) (f8 e f post) post true).any (fun s=>t s.ls s.pz s.ws)=true) :
  x9 ls q u (d6 ws)=true ->
   (g8 v aa n true k sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true:=by
 have l:∀ (x:E) (xs:List E),Nat.lor (V xs) x.s1=V (x::xs):=fun x xs=>by
  change V xs|||x.s1=x.s1|||V xs;exact Nat.or_comm _ _
 have r:∀ (x:E) (xs:List E),Nat.lor (Y xs) x.s0=Y (x::xs):=fun x xs=>by
  change Y xs|||x.s0=x.s0|||Y xs;exact Nat.or_comm _ _
 have j:∀ (e f:List E) (b:E),Nat.lor (Nat.lor (V e) (V f)) b.s1=Nat.lor (V e) (V (b::f)):=fun e f b=>by
  change (V e|||V f)|||b.s1=V e|||(b.s1|||V f);rw [Nat.or_assoc,Nat.or_comm (V f) b.s1]
 have o:∀ (e f:List E) (b:E),Nat.lor (Nat.lor (Y e) (Y f)) b.s0=Nat.lor (Y e) (Y (b::f)):=fun e f b=>by
  change (Y e|||Y f)|||b.s0=Y e|||(b.s0|||Y f);rw [Nat.or_assoc,Nat.or_comm (Y f) b.s0]
 have i:∀ x y:ℕ,Nat.ble x y=false->y < x:=by
  intro x y h;by_contra hle;have:=Nat.ble_eq.mpr (Nat.le_of_not_lt hle);rw [this] at h;cases h
 unfold x9;dsimp only;have ac:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   (ls=0\/a.tt=ls) ->
   I0 q u a e (d6 m) f (Nat.lor (V e) (V f)) (Nat.lor (Y e) (Y f))=true ->
   (i5 v aa n true k sz ls pz ws a a.s1 e m f (Nat.lor (V e) (V f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p ao h;change b3 (c8 (Nat.land a.tt b.tt) fun tt=>q a b (Nat.lor (V e) (V f)) (V post) (Nat.lor (Y e) (Y f)) (Y post) e f (d6 post) tt)
    (b3 (c8 (Nat.lor a.tt b.tt) fun tt=>u a b (Nat.lor (V e) (V f)) (V post) (Nat.lor (Y e) (Y f)) (Y post) e f (d6 post) tt) _)=true at h
   rw [c0,c0,O,O,Bool.or_eq_true,Bool.or_eq_true] at h;simp only [i5,c9,c4,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left;exact ab a b e f post p (m0 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact aj a b e f post p (m0 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) ao h3
 have av:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   P8 ls q u a e (d6 m) f (Nat.lor (V e) (V f)) (Nat.lor (Y e) (Y f))=true ->
   (i5 v aa n true k sz ls pz ws a a.s1 e m f (Nat.lor (V e) (V f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f p h;change b3 _ _=true at h;rw [c0,Bool.or_eq_true] at h;simp only [i5,c9,c4,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2
   . simp only [c0,O,c4] at h1
     by_cases ag:Nat.beq b.tt ls=true
     . simp only [ag,↓reduceIte,O,Bool.or_eq_true] at h1
       have aq:b.tt=ls:=Nat.beq_eq.mp ag
       rcases h1 with au | ar
       . left;left;exact ab a b e f post p (m0 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl aq)))) au
       . left;right;exact aj a b e f post p (m0 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl aq)))) ar
     . simp only [ag,Bool.false_eq_true,↓reduceIte,O,c4] at h1
       cases hble:Nat.ble (Nat.lor a.tt b.tt) ls
       . simp only [hble,Bool.false_eq_true,↓reduceIte,O,c4] at h1
         left;right;exact aj a b e f post p (m0 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hble))))) h1
       . simp only [hble,↓reduceIte] at h1;cases h1
   . right;rw [j,o] at h2;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have aw:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls < a.tt ->
   P7 ls q u a e (d6 m) f (Nat.lor (V e) (V f)) (Nat.lor (Y e) (Y f))=true ->
   (i5 v aa n true k sz ls pz ws a a.s1 e m f (Nat.lor (V e) (V f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p ak h;change b3 _ (b3 _ _)=true at h;rw [c0,c0,Bool.or_eq_true,Bool.or_eq_true] at h;simp only [i5,c9,c4,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left
     simp only [c0,O,c4] at h1
     by_cases ag:Nat.beq b.tt ls=true
     . simp only [ag,↓reduceIte,O] at h1
       exact ab a b e f post p (m0 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl (Nat.beq_eq.mp ag))))) h1
     . simp only [ag,Bool.false_eq_true,↓reduceIte,O,c4] at h1
       cases hb1:Nat.ble b.tt ls
       . simp only [hb1,Bool.false_eq_true,↓reduceIte] at h1
         cases hb2:Nat.ble (Nat.land a.tt b.tt) ls
         . simp only [hb2,Bool.false_eq_true,↓reduceIte] at h1
           exact ab a b e f post p (m0 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hb2))))) h1
         . simp only [hb2,↓reduceIte] at h1;cases h1
       . simp only [hb1,↓reduceIte] at h1;cases h1
   . left;right
     rw [O] at h2;have z:ls < Nat.lor a.tt b.tt:=lt_of_lt_of_le ak (K5 a.tt b.tt);exact aj a b e f post p (m0 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z)))) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) ak h3
 have am:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   N4 ls u a e (d6 m) f (Nat.lor (V e) (V f)) (Nat.lor (Y e) (Y f))=true ->
   (i5 v aa n true k sz ls pz ws a a.s1 e m f (Nat.lor (V e) (V f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f p h;change b3 _ _=true at h;rw [c0,Bool.or_eq_true] at h;simp only [i5,c9,c4,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2
   . simp only [c0,O,c4] at h1
     cases hble:Nat.ble (Nat.lor a.tt b.tt) ls
     . simp only [hble,Bool.false_eq_true,↓reduceIte,O,c4] at h1
       left;right;exact aj a b e f post p (m0 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hble))))) h1
     . simp only [hble,↓reduceIte] at h1;cases h1
   . right;rw [j,o] at h2;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have an:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls < a.tt ->
   N3 ls q u a e (d6 m) f (Nat.lor (V e) (V f)) (Nat.lor (Y e) (Y f))=true ->
   (i5 v aa n true k sz ls pz ws a a.s1 e m f (Nat.lor (V e) (V f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p ak h;change b3 _ (b3 _ _)=true at h;rw [c0,c0,Bool.or_eq_true,Bool.or_eq_true] at h;simp only [i5,c9,c4,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left
     simp only [c0,O,c4] at h1
     cases hb1:Nat.ble b.tt ls
     . simp only [hb1,Bool.false_eq_true,↓reduceIte,O,c4] at h1
       cases hb2:Nat.ble (Nat.land a.tt b.tt) ls
       . simp only [hb2,Bool.false_eq_true,↓reduceIte] at h1
         exact ab a b e f post p (m0 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hb2))))) h1
       . simp only [hb2,↓reduceIte] at h1;cases h1
     . simp only [hb1,↓reduceIte] at h1;cases h1
   . left;right
     rw [O] at h2;have z:ls < Nat.lor a.tt b.tt:=lt_of_lt_of_le ak (K5 a.tt b.tt);exact aj a b e f post p (m0 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z)))) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) ak h3
 have ad:∀ m e,
   ws=e.reverse++m ->
   ls=0 ->
   Bb q u (d6 m) e (V e) (Y e)=true ->
   (g8 v aa n true k sz ls pz ws m e (V e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons a rest ih =>
   intro e p ao h;change b3 _ _=true at h;rw [c0,Bool.or_eq_true] at h;simp only [g8,c9,c4,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2
   . left
     have af:V e=Nat.lor (V e) (V []):=by change V e=V e|||0;simp
     have al:Y e=Nat.lor (Y e) (Y []):=by change Y e=Y e|||0;simp
     rw [af,al] at h1;rw [af];exact ac a e rest [] (by simpa using p) (Or.inl ao) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using p) ao h2
 have ae:∀ m e,
   ws=e.reverse++m ->
   Bc ls q u (d6 m) e (V e) (Y e)=true ->
   (g8 v aa n true k sz ls pz ws m e (V e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a rest ih =>
   intro e p h;change b3 _ _=true at h;rw [c0,Bool.or_eq_true] at h;simp only [g8,c9,c4,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2
   . left
     have af:V e=Nat.lor (V e) (V []):=by change V e=V e|||0;simp
     have al:Y e=Nat.lor (Y e) (Y []):=by change Y e=Y e|||0;simp
     rw [af,al] at h1;rw [af];rw [c4] at h1
     by_cases ah:Nat.beq a.tt ls=true
     . simp only [ah,↓reduceIte] at h1
       exact ac a e rest [] (by simpa using p) (Or.inr (Nat.beq_eq.mp ah)) h1
     . simp only [ah,Bool.false_eq_true,↓reduceIte] at h1
       rw [c4] at h1
       cases hble:Nat.ble a.tt ls
       . simp only [hble,Bool.false_eq_true,↓reduceIte] at h1
         exact aw a e rest [] (by simpa using p) (i _ _ hble) h1
       . simp only [hble,↓reduceIte] at h1
         exact av a e rest [] (by simpa using p) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have ai:∀ m e,
   ws=e.reverse++m ->
   Bd ls q u (d6 m) e (V e) (Y e)=true ->
   (g8 v aa n true k sz ls pz ws m e (V e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a2 rest2 ih =>
   intro e p h;change b3 _ _=true at h;rw [c0,Bool.or_eq_true] at h;simp only [g8,c9,c4,List.any_append,Bool.or_eq_true]
   rcases h with h1 | h2
   . left
     have af:V e=Nat.lor (V e) (V []):=by change V e=V e|||0;simp
     have al:Y e=Nat.lor (Y e) (Y []):=by change Y e=Y e|||0;simp
     rw [af,al] at h1;rw [af];rw [c4] at h1
     cases hble:Nat.ble a2.tt ls
     . simp only [hble,Bool.false_eq_true,↓reduceIte] at h1
       exact an a2 e rest2 [] (by simpa using p) (i _ _ hble) h1
     . simp only [hble,↓reduceIte] at h1
       exact am a2 e rest2 [] (by simpa using p) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 intro h;rw [c4] at h
 by_cases h0:Nat.beq ls 0=true
 . simp only [h0,↓reduceIte] at h
   exact ad ws [] rfl (Nat.beq_eq.mp h0) h
 . simp only [h0,Bool.false_eq_true,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a rest =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (Nat.beq a.tt ls)=true at h;rw [c4] at h
    by_cases ah:Nat.beq a.tt ls=true
    . simp only [ah,↓reduceIte] at h;rw [c0,Bool.or_eq_true] at h
      simp only [g8,c9,c4,List.any_append,Bool.or_eq_true]
      rcases h with h1 | h2
      . left
        exact ac a [] rest [] rfl (Or.inr (Nat.beq_eq.mp ah)) h1
      . right
        have ax:V [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have ay:Y [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have ap:Nat.lor 0 a.s1=V [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [← ax,← ay] at h2;rw [ap];exact ai rest [a] rfl h2
    . simp only [ah,Bool.false_eq_true,↓reduceIte] at h
      exact ae (a::rest) [] rfl h
theorem J5 (ab ad p k sz ls pz:ℕ) (z:ℕ->ℕ->List E->Bool) (ws:List E)
  (b2:(ws.map E.tt).Nodup)
  (t aa:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c6->ℕ->Bool)
  (ah:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   (i4 ab ad p true k sz ls pz ws a b a.s1 b.s1 (Nat.lor (V e) (V f)) (f8 e f post) post false).any (fun s=>z s.ls s.pz s.ws)=true ->
   g4 ls a.tt b.tt (Nat.land a.tt b.tt)=true /\
   t a b (Nat.lor (V e) (V f)) (V post) (Nat.lor (Y e) (Y f)) (Y post) e f (d6 post) (Nat.land a.tt b.tt)=true)
  (aw:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   (i4 ab ad p true k sz ls pz ws a b a.s1 b.s1 (Nat.lor (V e) (V f)) (f8 e f post) post true).any (fun s=>z s.ls s.pz s.ws)=true ->
   g4 ls a.tt b.tt (Nat.lor a.tt b.tt)=true /\
   aa a b (Nat.lor (V e) (V f)) (V post) (Nat.lor (Y e) (Y f)) (Y post) e f (d6 post) (Nat.lor a.tt b.tt)=true) :
  (g8 ab ad p true k sz ls pz ws ws [] 0).any (fun s=>z s.ls s.pz s.ws)=true ->
   x9 ls t aa (d6 ws)=true:=by
 have l:∀ (x:E) (xs:List E),Nat.lor (V xs) x.s1=V (x::xs):=fun x xs=>by
  change V xs|||x.s1=x.s1|||V xs;exact Nat.or_comm _ _
 have v:∀ (x:E) (xs:List E),Nat.lor (Y xs) x.s0=Y (x::xs):=fun x xs=>by
  change Y xs|||x.s0=x.s0|||Y xs;exact Nat.or_comm _ _
 have j:∀ (e f:List E) (b:E),Nat.lor (Nat.lor (V e) (V f)) b.s1=Nat.lor (V e) (V (b::f)):=fun e f b=>by
  change (V e|||V f)|||b.s1=V e|||(b.s1|||V f);rw [Nat.or_assoc,Nat.or_comm (V f) b.s1]
 have q:∀ (e f:List E) (b:E),Nat.lor (Nat.lor (Y e) (Y f)) b.s0=Nat.lor (Y e) (Y (b::f)):=fun e f b=>by
  change (Y e|||Y f)|||b.s0=Y e|||(b.s0|||Y f);rw [Nat.or_assoc,Nat.or_comm (Y f) b.s0]
 have i:∀ x y:ℕ,y < x->Nat.ble x y=false:=by
  intro x y h;cases hb:Nat.ble x y
  . rfl
  . have:=Nat.ble_eq.mp hb;omega
 unfold x9;dsimp only;have ai:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   (i5 ab ad p true k sz ls pz ws a a.s1 e m f (Nat.lor (V e) (V f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   I0 t aa a e (d6 m) f (Nat.lor (V e) (V f)) (Nat.lor (Y e) (Y f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f u h;simp only [i5,c9,c4,List.any_append,Bool.or_eq_true] at h;change b3 (c8 (Nat.land a.tt b.tt) fun tt=>t a b (Nat.lor (V e) (V f)) (V post) (Nat.lor (Y e) (Y f)) (Y post) e f (d6 post) tt)
    (b3 (c8 (Nat.lor a.tt b.tt) fun tt=>aa a b (Nat.lor (V e) (V f)) (V post) (Nat.lor (Y e) (Y f)) (Y post) e f (d6 post) tt) _)=true
   rw [c0,c0,O,O,Bool.or_eq_true,Bool.or_eq_true]
   rcases h with (h1 | h2) | h3
   . left;exact (ah a b e f post u h1).2
   . right;left;simpa only [O] using (aw a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) h3
 have bb:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->a.tt ≤ ls ->
   (i5 ab ad p true k sz ls pz ws a a.s1 e m f (Nat.lor (V e) (V f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   P8 ls t aa a e (d6 m) f (Nat.lor (V e) (V f)) (Nat.lor (Y e) (Y f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r ag h;simp only [i5,c9,c4,List.any_append,Bool.or_eq_true] at h;change b3 _ _=true;rw [c0,Bool.or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [c0,O,c4];have ⟨o,ae⟩:=ah a b e f post u h1;have hpor':=(m0 _ _ _ _).mp o;have al:Nat.land a.tt b.tt ≤ ls:=le_trans (K2 a.tt b.tt) ag
     have ba:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact h | omega
     simp only [Nat.beq_eq.mpr ba,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,O,ae,true_or,or_true]
   . left
     simp only [c0,O,c4];have ⟨o,ae⟩:=aw a b e f post u h2
     by_cases aq:Nat.beq b.tt ls=true
     . simp only [aq,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,O,ae,true_or,or_true]
     . have ac:b.tt≠ls:=fun he=>aq (Nat.beq_eq.mpr he)
       have hpor':=(m0 _ _ _ _).mp o;have ak:ls < Nat.lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ac | exact h
       simp only [aq,i _ _ ak,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,O,c4,ae,true_or,or_true]
   . right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r ag h3
 have bc:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls ->
   (i5 ab ad p true k sz ls pz ws a a.s1 e m f (Nat.lor (V e) (V f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   P7 ls t aa a e (d6 m) f (Nat.lor (V e) (V f)) (Nat.lor (Y e) (Y f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r h;simp only [i5,c9,c4,List.any_append,Bool.or_eq_true] at h;change b3 _ (b3 _ _)=true;rw [c0,c0,Bool.or_eq_true,Bool.or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [c0,O,c4];have ⟨o,ae⟩:=ah a b e f post u h1
     by_cases aq:Nat.beq b.tt ls=true
     . simp only [aq,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,O,ae,true_or,or_true]
     . have ac:b.tt≠ls:=fun he=>aq (Nat.beq_eq.mpr he)
       have hpor':=(m0 _ _ _ _).mp o;have ak:ls < Nat.land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ac | exact h
       have au:ls < b.tt:=lt_of_lt_of_le ak (S8 a.tt b.tt);simp only [aq,i _ _ au,i _ _ ak,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,O,c4,ae,true_or,or_true]
   . right;left;simpa only [O] using (aw a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r h3
 have az:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->a.tt ≤ ls->(∀ b ∈ m,b.tt≠ls) ->
   (i5 ab ad p true k sz ls pz ws a a.s1 e m f (Nat.lor (V e) (V f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   N4 ls aa a e (d6 m) f (Nat.lor (V e) (V f)) (Nat.lor (Y e) (Y f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r ag an h;have ac:b.tt≠ls:=an b (by simp)
   simp only [i5,c9,c4,List.any_append,Bool.or_eq_true] at h;change b3 _ _=true;rw [c0,Bool.or_eq_true]
   rcases h with (h1 | h2) | h3
   . exfalso
     have hpor':=(m0 _ _ _ _).mp (ah a b e f post u h1).1;have al:Nat.land a.tt b.tt ≤ ls:=le_trans (K2 a.tt b.tt) ag
     rcases hpor' with h | h | h | h <;> first | exact n h | exact r h | exact ac h | omega
   . left
     simp only [c0,O,c4];have ⟨o,ae⟩:=aw a b e f post u h2;have hpor':=(m0 _ _ _ _).mp o;have ak:ls < Nat.lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ac | exact h
     simp only [i _ _ ak,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,O,c4,ae,true_or,or_true]
   . right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r ag (fun x hx=>an x (by simp [hx])) h3
 have b0:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->(∀ b ∈ m,b.tt≠ls) ->
   (i5 ab ad p true k sz ls pz ws a a.s1 e m f (Nat.lor (V e) (V f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   N3 ls t aa a e (d6 m) f (Nat.lor (V e) (V f)) (Nat.lor (Y e) (Y f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r an h;have ac:b.tt≠ls:=an b (by simp)
   simp only [i5,c9,c4,List.any_append,Bool.or_eq_true] at h;change b3 _ (b3 _ _)=true;rw [c0,c0,Bool.or_eq_true,Bool.or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [c0,O,c4];have ⟨o,ae⟩:=ah a b e f post u h1;have hpor':=(m0 _ _ _ _).mp o;have ak:ls < Nat.land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ac | exact h
     have au:ls < b.tt:=lt_of_lt_of_le ak (S8 a.tt b.tt);simp only [i _ _ au,i _ _ ak,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true,O,c4,ae,true_or,or_true]
   . right;left;simpa only [O] using (aw a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r (fun x hx=>an x (by simp [hx])) h3
 have aj:∀ m e,
   ws=e.reverse++m ->
   (g8 ab ad p true k sz ls pz ws m e (V e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   Bb t aa (d6 m) e (V e) (Y e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a rest ih =>
   intro e u h;simp only [g8,c9,c4,List.any_append,Bool.or_eq_true] at h;change b3 _ _=true;rw [c0,Bool.or_eq_true]
   rcases h with h1 | h2
   . left
     have ao:V e=Nat.lor (V e) (V []):=by change V e=V e|||0;simp
     have ax:Y e=Nat.lor (Y e) (Y []):=by change Y e=Y e|||0;simp
     rw [ao] at h1;rw [ao,ax];exact ai a e rest [] (by simpa using u) h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using u) h2
 have am:∀ m e,
   ws=e.reverse++m ->
   ls≠0 ->
   (g8 ab ad p true k sz ls pz ws m e (V e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   Bc ls t aa (d6 m) e (V e) (Y e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons a rest ih =>
   intro e u n h;simp only [g8,c9,c4,List.any_append,Bool.or_eq_true] at h;change b3 _ _=true;rw [c0,Bool.or_eq_true]
   rcases h with h1 | h2
   . left
     have ao:V e=Nat.lor (V e) (V []):=by change V e=V e|||0;simp
     have ax:Y e=Nat.lor (Y e) (Y []):=by change Y e=Y e|||0;simp
     rw [ao] at h1;rw [ao,ax];rw [c4]
     by_cases ar:Nat.beq a.tt ls=true
     . simp only [ar,↓reduceIte]
       exact ai a e rest [] (by simpa using u) h1
     . simp only [ar,Bool.false_eq_true,↓reduceIte]
       have r:a.tt≠ls:=fun he=>ar (Nat.beq_eq.mpr he)
       cases hble:Nat.ble a.tt ls
       . simp only [hble,Bool.false_eq_true,↓reduceIte]
         exact bc a e rest [] (by simpa using u) n r h1
       . simp only [hble,↓reduceIte]
         exact bb a e rest [] (by simpa using u) n r (Nat.ble_eq.mp hble) h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using u) n h2
 have av:∀ m e,
   ws=e.reverse++m ->
   ls≠0->(∀ x ∈ m,x.tt≠ls) ->
   (g8 ab ad p true k sz ls pz ws m e (V e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   Bd ls t aa (d6 m) e (V e) (Y e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 rest2 ih =>
   intro e u n an h;have ap:a2.tt≠ls:=an a2 (by simp)
   have af:∀ x ∈ rest2,x.tt≠ls:=fun x hx=>an x (by simp [hx])
   simp only [g8,c9,c4,List.any_append,Bool.or_eq_true] at h;change b3 _ _=true;rw [c0,Bool.or_eq_true]
   rcases h with h1 | h2
   . left
     have ao:V e=Nat.lor (V e) (V []):=by change V e=V e|||0;simp
     have ax:Y e=Nat.lor (Y e) (Y []):=by change Y e=Y e|||0;simp
     rw [ao] at h1;rw [ao,ax]
     cases hble:Nat.ble a2.tt ls
     . simp only [hble,Bool.false_eq_true,↓reduceIte]
       exact b0 a2 e rest2 [] (by simpa using u) n ap af h1
     . simp only [hble,↓reduceIte]
       exact az a2 e rest2 [] (by simpa using u) n ap (Nat.ble_eq.mp hble) af h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using u) n af h2
 intro h;rw [c4]
 by_cases h0:Nat.beq ls 0=true
 . simp only [h0,↓reduceIte]
   exact aj ws [] rfl h
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have n:ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a rest =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (Nat.beq a.tt ls)=true;rw [c4]
    by_cases ar:Nat.beq a.tt ls=true
    . simp only [ar,↓reduceIte];rw [c0,Bool.or_eq_true]
      simp only [g8,c9,c4,List.any_append,Bool.or_eq_true] at h
      rcases h with h1 | h2
      . left
        exact ai a [] rest [] rfl h1
      . right
        have bd:V [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have be:Y [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have b1:Nat.lor 0 a.s1=V [a]:=by change 0|||a.s1=a.s1|||0;simp
        have ay:a.tt ∉ rest.map E.tt:=(List.nodup_cons.mp b2).1;have af:∀ x ∈ rest,x.tt≠ls:=fun x hx he =>
         ay (List.mem_map.mpr ⟨x,hx,he.trans (Nat.beq_eq.mp ar).symm⟩)
        rw [b1] at h2;rw [← bd,← be];exact av rest [a] rfl n af h2
    . simp only [ar,Bool.false_eq_true,↓reduceIte]
      exact am (a::rest) [] rfl n h
abbrev e9 (guard:ℕ) (isOr:Bool) (a b:E):E :=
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
noncomputable abbrev w3 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E) (isOr:Bool) (a b:E) (pre mid post:List E):Bool :=
 c8 (Nat.sub pz (if isOr then Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc) else Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (c8 (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) fun zlo =>
    c8 (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi) fun zhi =>
    c8 (Nat.xor zlo zhi) fun zs1 =>
    c8 (Nat.lor (Nat.lor (V pre) (V mid)) (V post)) fun other1 =>
    c8 (Nat.lor other1 zs1) fun baseZ =>
     let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
     b3 (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (c8 (Nat.land zlo zs1) fun zs0=>c8 (Nat.xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (f9 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c5 mid (e5 (d6 post)) fun m=>c5 pre m fun r=>next tt pz0 (nw::r)) (g0 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c5 mid (e5 (d6 post)) fun m=>c5 pre m fun r=>next tt pz0 (nw::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (i9 tt ws) (j0 cell tt ws) isOr)) (Nat.beq baseZ m60))
     (b3 (Bool.rec (motive:=fun _=>Bool) false (c8 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (c8 (Nat.land zlo zs1) fun zs0=>c8 (Nat.xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (f9 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c5 mid (e5 (d6 post)) fun m=>c5 pre m fun r=>next tt pza (nw::a::r)) (g0 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c5 mid (e5 (d6 post)) fun m=>c5 pre m fun r=>next tt pza (nw::a::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (i9 tt ws) (j0 cell tt ws) isOr)) (y8 m60 zs0 zs1 za0 a pre mid (d6 post))) (t1 m60 other1 zs0 za0 a.s0 a.a0)) (Nat.beq (Nat.land pza guard) guard)) (Nat.beq (Nat.lor baseZ a.s1) m60))
     (b3 (Bool.rec (motive:=fun _=>Bool) false (c8 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (c8 (Nat.land zlo zs1) fun zs0=>c8 (Nat.xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (f9 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c5 mid (e5 (d6 post)) fun m=>c5 pre m fun r=>next tt pzb (nw::b::r)) (g0 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c5 mid (e5 (d6 post)) fun m=>c5 pre m fun r=>next tt pzb (nw::b::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (i9 tt ws) (j0 cell tt ws) isOr)) (y8 m60 zs0 zs1 za0 b pre mid (d6 post))) (t1 m60 other1 zs0 za0 b.s0 b.a0)) (Nat.beq (Nat.land pzb guard) guard)) (Nat.beq (Nat.lor baseZ b.s1) m60))
      (Bool.rec (motive:=fun _=>Bool) false (c8 (Nat.land zlo zs1) fun zs0=>Bool.rec (motive:=fun _=>Bool) false (c8 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (c8 (Nat.xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (f9 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c5 mid (e5 (d6 post)) fun m=>c5 pre m fun r=>next tt pzab (nw::a::b::r)) (g0 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c5 mid (e5 (d6 post)) fun m=>c5 pre m fun r=>next tt pzab (nw::a::b::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (i9 tt ws) (j0 cell tt ws) isOr)) (Nat.beq (Nat.land pzab guard) guard)) (Nat.beq (Nat.lor (Y ws) zs0) m60)) (Nat.beq (Nat.lor (Y ws) zs1) m60)))))
   (Nat.beq (Nat.land pz0 guard) guard)
noncomputable abbrev v9 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E) (isOr:Bool) (a b:E) (pre mid post:List E):Bool :=
 c8 (Nat.sub pz (if isOr then Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc) else Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (c8 (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) fun zlo =>
    c8 (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi) fun zhi =>
    c8 (Nat.xor zlo zhi) fun zs1 =>
    c8 (Nat.land zlo zs1) fun zs0 =>
    c8 (Nat.lor (Nat.lor (Nat.lor (Y pre) (Y mid)) (Y post)) zs0) fun base0 =>
     let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
     b3 (c8 (Nat.lor (Nat.lor (V pre) (V mid)) (V post)) fun other1=>Bool.rec (motive:=fun _=>Bool) false (c8 (Nat.xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (f9 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c5 mid (e5 (d6 post)) fun m=>c5 pre m fun r=>next tt pz0 (nw::r)) (g0 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c5 mid (e5 (d6 post)) fun m=>c5 pre m fun r=>next tt pz0 (nw::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (i9 tt ws) (j0 cell tt ws) isOr)) (F5 m60 zs0 zs1 za0 pre mid (d6 post))) (b3 (Nat.beq (Nat.lor other1 zs0) m60) (Nat.beq (Nat.lor other1 za0) m60))) (Nat.beq (Nat.lor other1 zs1) m60))
     (b3 (Bool.rec (motive:=fun _=>Bool) false (c8 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (c8 (Nat.xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (f9 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c5 mid (e5 (d6 post)) fun m=>c5 pre m fun r=>next tt pza (nw::a::r)) (g0 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c5 mid (e5 (d6 post)) fun m=>c5 pre m fun r=>next tt pza (nw::a::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (i9 tt ws) (j0 cell tt ws) isOr)) (Nat.beq (Nat.land pza guard) guard)) (Nat.beq (Nat.lor base0 a.s0) m60))
      (Bool.rec (motive:=fun _=>Bool) false (c8 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (c8 (Nat.xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (f9 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c5 mid (e5 (d6 post)) fun m=>c5 pre m fun r=>next tt pzb (nw::b::r)) (g0 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c5 mid (e5 (d6 post)) fun m=>c5 pre m fun r=>next tt pzb (nw::b::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (i9 tt ws) (j0 cell tt ws) isOr)) (Nat.beq (Nat.land pzb guard) guard)) (Nat.beq (Nat.lor base0 b.s0) m60))))
   (Nat.beq (Nat.land pz0 guard) guard)
noncomputable abbrev w4 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E) (isOr:Bool) (a b:E) (pre mid post:List E):Bool :=
 c8 (Nat.sub pz (if isOr then Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc) else Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (c8 (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) fun zlo =>
    c8 (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi) fun zhi =>
    c8 (Nat.xor zlo zhi) fun zs1 =>
    c8 (Nat.lor (Nat.lor (Nat.lor (V pre) (V mid)) (V post)) zs1) fun baseZ =>
     let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
     let mkC (k:E->List E->Bool):Bool :=
      Bool.rec (motive:=fun _=>Bool) false (c8 (Nat.land zlo zs1) fun zs0=>c8 (Nat.xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (f9 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c5 mid (e5 (d6 post)) fun m=>c5 pre m fun r=>k nw r) (g0 (Nat.shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c5 mid (e5 (d6 post)) fun m=>c5 pre m fun r=>k nw r) isOr) (Bool.rec (motive:=fun _=>Bool) (i9 tt ws) (j0 cell tt ws) isOr)
     b3 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>next tt pz0 (nw::r)) (Nat.beq baseZ m60))
     (b3 (Bool.rec (motive:=fun _=>Bool) false (c8 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>next tt pza (nw::a::r)) (Nat.beq (Nat.land pza guard) guard)) (Nat.beq (Nat.lor baseZ a.s1) m60))
     (b3 (Bool.rec (motive:=fun _=>Bool) false (c8 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>next tt pzb (nw::b::r)) (Nat.beq (Nat.land pzb guard) guard)) (Nat.beq (Nat.lor baseZ b.s1) m60))
      (c8 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>Bool.rec (motive:=fun _=>Bool) (next tt pzab (nw::a::b::r)) (Bool.rec (motive:=fun _=>Bool) false (next tt pzab (nw::a::b::r)) (n7 m60 (nw::a::b::r))) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext)) (Nat.beq (Nat.land pzab guard) guard)))))
   (Nat.beq (Nat.land pz0 guard) guard)
theorem Oc (o p f e sz ls pz:ℕ) (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (af:Nat.succ sz=e) :
  D3 o p f (Nat.shiftRight f 5) (Y ws) ls pz m ws (d6 ws)=true ->
   (g8 o p f true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have z:Nat.ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 ≤ e;omega)
 have y:Nat.ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have x:Nat.ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have ab:Nat.beq sz e=false:=by cases h:Nat.beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have aa:Nat.beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr af;have a2:Nat.beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:Nat.beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   g4 ls a.tt b.tt (if n then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true ->
   w3 o p f pz m ws n a b j k i=true ->
   (i4 o p f true e sz ls pz ws a b a.s1 b.s1 (Nat.lor (V j) (V k)) (f8 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i t l h
  cases n <;> (
   simp only [w3,Bool.false_eq_true,↓reduceIte] at l h;rw [O] at h;obtain ⟨ag,h⟩:=f2 h;rw [O,O,O,O,O,c0,c0,c0,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true] at h;unfold i4
   simp only [Bool.false_eq_true,↓reduceIte,l,ag,Bool.not_true,z,y,x,ab,aa,a2,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    j5,List.any_append,j2,j3,Bool.or_eq_true]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f2 h1;obtain ⟨hf,h1⟩:=f2 h1
     simp only [j5] at hb;rw [O,O] at h1
     (first | unfold f9 at h1 | unfold g0 at h1)
     simp only [O,i8,h9] at h1;simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j2,j3,Bool.or_eq_true];left;left;left;exact Bool.and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f2 h2;simp only [j5] at hb;rw [O] at h2
     obtain ⟨ae,h2⟩:=f2 h2;rw [O,O] at h2;obtain ⟨u,h2⟩:=f2 h2;simp only [j5] at u;obtain ⟨r,h2⟩:=f2 h2;obtain ⟨hf,h2⟩:=f2 h2
     (first | unfold f9 at h2 | unfold g0 at h2);simp only [O,i8,h9] at h2
     simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j2,j3,Bool.or_eq_true]
     first
     | (have hd:=v3 p (e9 f false a b) a j k (d6 i);simp only [e9,Bool.false_eq_true,↓reduceIte,h9] at hd;rw [hd] at r)
     | (have hd:=v3 p (e9 f true a b) a j k (d6 i);simp only [e9,Bool.false_eq_true,↓reduceIte,h9] at hd;rw [hd] at r)
     left;left;right;exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ae,hb⟩,u⟩,Bool.and_eq_true_iff.mpr ⟨r,h2⟩⟩
   . obtain ⟨hb,h3⟩:=f2 h3;simp only [j5] at hb;rw [O] at h3
     obtain ⟨ad,h3⟩:=f2 h3;rw [O,O] at h3;obtain ⟨u,h3⟩:=f2 h3;simp only [j5] at u;obtain ⟨r,h3⟩:=f2 h3;obtain ⟨hf,h3⟩:=f2 h3
     (first | unfold f9 at h3 | unfold g0 at h3);simp only [O,i8,h9] at h3
     simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j2,j3,Bool.or_eq_true]
     first
     | (have hd:=v3 p (e9 f false a b) b j k (d6 i);simp only [e9,Bool.false_eq_true,↓reduceIte,h9] at hd;rw [hd] at r)
     | (have hd:=v3 p (e9 f true a b) b j k (d6 i);simp only [e9,Bool.false_eq_true,↓reduceIte,h9] at hd;rw [hd] at r)
     left;right;exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ad,hb⟩,u⟩,Bool.and_eq_true_iff.mpr ⟨r,h3⟩⟩
   . obtain ⟨_,h4⟩:=f2 h4;rw [O] at h4
     obtain ⟨ac,h4⟩:=f2 h4;rw [O] at h4;obtain ⟨v,h4⟩:=f2 h4;obtain ⟨hf,h4⟩:=f2 h4;rw [O] at h4;(first | unfold f9 at h4 | unfold g0 at h4);simp only [O,i8,h9] at h4
     simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j2,j3,Bool.or_eq_true]
     first
     | (have hc:=(E7 (e9 f false a b) a b j k i).symm;simp only [e9,Bool.false_eq_true,↓reduceIte] at hc;rw [← t] at hc;rw [hc] at ac)
     | (have hc:=(E7 (e9 f true a b) a b j k i).symm;simp only [e9,Bool.false_eq_true,↓reduceIte] at hc;rw [← t] at hc;rw [hc] at ac)
     right;exact Bool.and_eq_true_iff.mpr ⟨v,Bool.and_eq_true_iff.mpr ⟨ac,h4⟩⟩)
 unfold D3;exact K9 o p f e sz ls pz m ws _ _
  (fun a b j k i t l h=>q false a b j k i t l (by simpa only [w3,O,Bool.false_eq_true,↓reduceIte] using h))
  (fun a b j k i t l h=>q true a b j k i t l (by simpa only [w3,O,↓reduceIte] using h))
theorem Ob (o q f e ls pz:ℕ) (m:ℕ->ℕ->List E->Bool) (ws:List E) :
  D2 o q f (Nat.shiftRight f 5) ls pz m ws (d6 ws)=true ->
   (g8 o q f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:Nat.ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 ≤ e;omega)
 have u:Nat.ble e e=true:=Nat.ble_eq.mpr (le_refl _);have t:Nat.ble (Nat.succ e) e=false:=by cases h:Nat.ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have y:Nat.beq e e=true:=Nat.beq_eq.mpr rfl;have x:Nat.beq (Nat.succ e) e=false:=by cases h:Nat.beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   g4 ls a.tt b.tt (if n then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true ->
   v9 o q f pz m ws n a b j k i=true ->
   (i4 o q f true e e ls pz ws a b a.s1 b.s1 (Nat.lor (V j) (V k)) (f8 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [v9,Bool.false_eq_true,↓reduceIte] at l h;rw [O] at h;obtain ⟨ac,h⟩:=f2 h;rw [O,O,O,O,O,c0,c0,Bool.or_eq_true,Bool.or_eq_true] at h;unfold i4;simp only [Bool.false_eq_true,↓reduceIte,l,ac,Bool.not_true,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    j5,List.any_append,List.any_nil,j2,j3,Bool.or_eq_true]
   rcases h with h1 | h2 | h3
   . rw [O] at h1;obtain ⟨hb,h1⟩:=f2 h1;simp only [j5] at hb;rw [O] at h1
     obtain ⟨z,h1⟩:=f2 h1;simp only [j5] at z;obtain ⟨a2,h1⟩:=f2 h1;obtain ⟨hf,h1⟩:=f2 h1
     (first | unfold f9 at h1 | unfold g0 at h1);simp only [O,i8,h9] at h1
     simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_nil,j2,j3,Bool.or_eq_true,Bool.or_false]
     first
     | (have hd:=F1 q (e9 f false a b) j k (d6 i);simp only [e9,Bool.false_eq_true,↓reduceIte,h9] at hd;rw [hd] at a2)
     | (have hd:=F1 q (e9 f true a b) j k (d6 i);simp only [e9,Bool.false_eq_true,↓reduceIte,h9] at hd;rw [hd] at a2)
     rw [c0] at z;left;left;exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hb,z⟩,Bool.and_eq_true_iff.mpr ⟨a2,h1⟩⟩
   . obtain ⟨r,h2⟩:=f2 h2;rw [O] at h2
     obtain ⟨ab,h2⟩:=f2 h2;obtain ⟨hf,h2⟩:=f2 h2;rw [O] at h2;(first | unfold f9 at h2 | unfold g0 at h2);simp only [O,i8,h9] at h2
     simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_nil,j2,j3,Bool.or_eq_true,Bool.or_false]
     first
     | (have hc:=(v5 (e9 f false a b) a j k i).symm;simp only [e9,Bool.false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     | (have hc:=(v5 (e9 f true a b) a j k i).symm;simp only [e9,Bool.false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     left;right;exact Bool.and_eq_true_iff.mpr ⟨ab,Bool.and_eq_true_iff.mpr ⟨r,h2⟩⟩
   . obtain ⟨r,h3⟩:=f2 h3;rw [O] at h3
     obtain ⟨aa,h3⟩:=f2 h3;obtain ⟨hf,h3⟩:=f2 h3;rw [O] at h3;(first | unfold f9 at h3 | unfold g0 at h3);simp only [O,i8,h9] at h3
     simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_nil,j2,j3,Bool.or_eq_true,Bool.or_false]
     first
     | (have hc:=(v5 (e9 f false a b) b j k i).symm;simp only [e9,Bool.false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     | (have hc:=(v5 (e9 f true a b) b j k i).symm;simp only [e9,Bool.false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     right;exact Bool.and_eq_true_iff.mpr ⟨aa,Bool.and_eq_true_iff.mpr ⟨r,h3⟩⟩)
 unfold D2;exact K9 o q f e e ls pz m ws _ _
  (fun a b j k i hws l h=>p false a b j k i hws l (by simpa only [v9,O,Bool.false_eq_true,↓reduceIte] using h))
  (fun a b j k i hws l h=>p true a b j k i hws l (by simpa only [v9,O,↓reduceIte] using h))
theorem Od (m q f e sz ls pz:ℕ) (k:ℕ->ℕ->List E->Bool) (ws:List E)
  (hsz:Nat.succ sz < e) :
  D4 m q f (Nat.shiftRight f 5) ls pz (Nat.beq (Nat.succ (Nat.succ sz)) e) k ws (d6 ws)=true ->
   (g8 m q f true e sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have v:Nat.ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 ≤ e;omega)
 have u:Nat.ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have t:Nat.ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have y:Nat.beq sz e=false:=by cases h:Nat.beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:Nat.beq (Nat.succ sz) e=false:=by cases h:Nat.beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (l:Bool) a b n o i,
   ws=n.reverse++a::(o.reverse++b::i) ->
   g4 ls a.tt b.tt (if l then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true ->
   w4 m q f e sz pz k ws l a b n o i=true ->
   (i4 m q f true e sz ls pz ws a b a.s1 b.s1 (Nat.lor (V n) (V o)) (f8 n o i) i l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b n o i _ j h
  cases l <;> (
   simp only [w4,Bool.false_eq_true,↓reduceIte] at j h;rw [O] at h;obtain ⟨aa,h⟩:=f2 h;rw [O,O,O,O,c0,c0,c0,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true] at h;unfold i4
   simp only [Bool.false_eq_true,↓reduceIte,j,aa,Bool.not_true,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    j5,List.any_append,j2,j3,Bool.or_eq_true]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f2 h1;obtain ⟨hf,h1⟩:=f2 h1
     simp only [j5] at hb;rw [O,O] at h1;(first | unfold f9 at h1 | unfold g0 at h1);simp only [O,i8,h9] at h1;simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j2,j3,Bool.or_eq_true]
     left;left;left;exact Bool.and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f2 h2;simp only [j5] at hb;rw [O] at h2;obtain ⟨a2,h2⟩:=f2 h2;obtain ⟨hf,h2⟩:=f2 h2
     rw [O,O] at h2;(first | unfold f9 at h2 | unfold g0 at h2);simp only [O,i8,h9] at h2;simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j2,j3,Bool.or_eq_true]
     left;left;right;exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a2,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f2 h3;simp only [j5] at hb;rw [O] at h3;obtain ⟨z,h3⟩:=f2 h3;obtain ⟨hf,h3⟩:=f2 h3
     rw [O,O] at h3;(first | unfold f9 at h3 | unfold g0 at h3);simp only [O,i8,h9] at h3;simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j2,j3,Bool.or_eq_true]
     left;right;exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨z,hb⟩,h3⟩
   . rw [O] at h4;obtain ⟨r,h4⟩:=f2 h4;obtain ⟨hf,h4⟩:=f2 h4
     rw [O,O] at h4;(first | unfold f9 at h4 | unfold g0 at h4);simp only [O,i8,h9] at h4;simp only [hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j2,j3,Bool.or_eq_true];right;rw [Bool.and_eq_true];refine ⟨r,?_⟩
     cases hc:Nat.beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,Bool.false_eq_true,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨ab,h4⟩:=f2 h4;exact Bool.and_eq_true_iff.mpr ⟨ab,h4⟩)
 unfold D4;exact K9 m q f e sz ls pz k ws _ _
  (fun a b n o i hws j h=>p false a b n o i hws j (by simpa only [w4,O,Bool.false_eq_true,↓reduceIte] using h))
  (fun a b n o i hws j h=>p true a b n o i hws j (by simpa only [w4,O,↓reduceIte] using h))
theorem Ni (i target k j f k2:ℕ) (p:Bool×g7) :
  i1 i target k j f (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (q1 target p.2.ws||(i0 i j f (Nat.succ (Nat.succ k2)) p).any
    (fun q=>i1 i target k j f (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases hnb:p.1
 . unfold i1 i0
   simp only [hnb,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,F3];unfold G4;simp only [O,c0,G6,k8,Bool.or_eq_true];intro h
   rcases h with hg | e
   . exact Or.inl hg
   . right
     obtain ⟨m,e⟩:=f2 e;obtain ⟨l,e⟩:=f2 e;simp only [l,↓reduceIte,List.any_map,Function.comp_def]
     cases hsz:Nat.beq (f4 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . rw [hsz] at e
       have s:f4 p.2.ws ≤ Nat.succ (Nat.succ (Nat.succ k2)):=by
        have h1:=Nat.ble_eq.mp m;have hne:f4 p.2.ws≠Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=fun he=>by
         rw [Nat.beq_eq.mpr he] at hsz;cases hsz
        omega
       rw [T9 i j f (Nat.succ (Nat.succ (Nat.succ k2))) (f4 p.2.ws) p.2.ls p.2.pz _ p.2.ws s] at e;exact e
     . rw [hsz] at e
       rw [Nat.beq_eq.mp hsz];rw [F4 i j f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold i1 i0
   simp only [hnb,↓reduceIte,Bool.not_true,Bool.false_or,F3];unfold G7;simp only [O,c0,G6,V6,k8,Bool.or_eq_true];intro h
   rcases h with hg | e
   . exact Or.inl hg
   . right
     obtain ⟨m,e⟩:=f2 e;have hle_all:f4 p.2.ws ≤ Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=Nat.ble_eq.mp m
     cases hszT:Nat.beq (f4 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . rw [hszT] at e
       simp only [hszT,↓reduceIte,Bool.false_eq_true,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true];have hneT:f4 p.2.ws≠Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=fun he=>by
        rw [Nat.beq_eq.mpr he] at hszT;cases hszT
       cases hsz0:Nat.beq (f4 p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2)))
       . rw [hsz0] at e
         have hne0:f4 p.2.ws≠Nat.succ (Nat.succ (Nat.succ k2)):=fun he=>by
          rw [Nat.beq_eq.mpr he] at hsz0;cases hsz0
         cases hsz1:Nat.beq (Nat.succ (f4 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2)))
         . rw [hsz1] at e
           rw [Bool.or_eq_true] at e;have hne1:Nat.succ (f4 p.2.ws)≠Nat.succ (Nat.succ (Nat.succ k2)):=fun he=>by
            rw [Nat.beq_eq.mpr he] at hsz1;cases hsz1
           have r:Nat.succ (f4 p.2.ws) < Nat.succ (Nat.succ (Nat.succ k2)):=by omega
           rcases e with hb | hu
           . left;exact Od i j f (Nat.succ (Nat.succ (Nat.succ k2))) (f4 p.2.ws) p.2.ls p.2.pz _ p.2.ws r hb
           . right;exact L0 i j f (a6 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f4 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw [hsz1] at e
           rw [Bool.or_eq_true] at e;have n:Nat.succ (f4 p.2.ws)=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp hsz1
           rcases e with hb | hu
           . left;exact Oc i j f (Nat.succ (Nat.succ (Nat.succ k2))) (f4 p.2.ws) p.2.ls p.2.pz _ p.2.ws n (by simpa [k8] using hb)
           . right;exact L0 i j f (a6 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f4 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw [hsz0] at e
         rw [Bool.or_eq_true] at e;have o:f4 p.2.ws=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp hsz0
         rcases e with hb | hu
         . left;rw [o];exact Ob i j f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have t:false=Nat.ble (Nat.succ (f4 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))):=by
            cases hb2:Nat.ble (Nat.succ (f4 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))) with
            | false=>rfl
            | true=>have:=Nat.ble_eq.mp hb2;omega
           exact L0 i j f (a6 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f4 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) t p.2.ws [] hu
     . rw [hszT] at e
       obtain ⟨l,e⟩:=f2 e;simp only [hszT,l,↓reduceIte,List.any_map,Function.comp_def];rw [Nat.beq_eq.mp hszT];rw [F4 i j f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
theorem l4 (i target f l e k2:ℕ) (ps:List (Bool×g7))
  (k:ps.all (fun p=>!q1 target p.2.ws)=true)
  (j:(ps.flatMap (i0 i l e (Nat.succ (Nat.succ k2)))).all
   (fun q=>!i1 i target f l e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!i1 i target f l e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at k j ⊢;intro p hp;have hg:q1 target p.2.ws=false:=by simpa using k p hp
 rw [Bool.not_eq_true']
 cases h:i1 i target f l e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso
   have m:=Ni i target f l e k2 p h;rw [hg,Bool.false_or,List.any_eq_true] at m;obtain ⟨q,hq,n⟩:=m;have hm:q ∈ ps.flatMap (i0 i l e (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩
   have:=j q hm
   simp [n] at this
theorem E8 (h target f k e k2:ℕ) (rs:List g7)
  (j:rs.all (fun s=>!q1 target s.ws)=true)
  (i:(rs.flatMap (fun s=>i0 h k e (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!i1 h target f k e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!i1 h target f k e (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=l4 h target f k e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using j)
  (by simpa [List.flatMap_map,Function.comp] using i)
 simpa [List.all_map,Function.comp] using h1
def e6 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def t0 (h e f k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub f (e6 l)) e) e &&
 Nat.beq (a6 (!Nat.beq l.length (k+1)) l) h &&
 (if Nat.beq l.length k then n7 h l else true)
end FastEval
section Soundness
def C7 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a4 x l ≤ 1/\(a4 x l=1->P l)
structure b9 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=o3 pairs w.tt
 hhi:w.hi=o2 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:C7 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:C7 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=l5 lanes.length^^^w.c
lemma m9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) :
  C7 w.c lanes.length (fun l=>e7 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ p5 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,n2];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=M5 i f;refine ⟨h1,fun he=>(p9 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (h ha)
 . exact Or.inr (e hb)
lemma k6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,n1,n0];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma k7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,n1,n0];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma q6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_xor,n1,n0];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Hb {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_xor,Nat.testBit_land]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Os {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  b9 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,l5 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [o5,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,On]
 . rw [ha.hhi,hb.hhi,Ol]
 . refine ⟨p5 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [n2];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=M5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [o5]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨p8 ha.hb.1,fun l hl=>?_⟩
   rw [q7];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=G5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [o5,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Pz {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  b9 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,l5 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [p6,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Px]
 . rw [ha.hhi,hb.hhi,Ou]
 . refine ⟨p8 ha.ha.1,fun l hl=>?_⟩
   rw [q7];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=G5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [p6,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨p5 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [n2];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=M5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [p6]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,v6 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,v6 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Ot {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (i:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (e:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:b9 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  b9 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub;simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢;revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Oo (fun pq h=>(i pq h).1)]
 . rw [ha.hhi,Om (fun pq h=>(i pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,n1,n0]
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
   dsimp only;rw [C1 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩;have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [C1 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
 . exact ha.hnc
lemma Kf {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E} {pz:ℕ}
  (s:∀ p ∈ lanes,p.1≠0)
  (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b)
  (i:pz < 64^lanes.length)
  (f:∀ l < lanes.length,32 ≤ a4 pz l)
  (q:∀ l < lanes.length,a4 pz l ≤ 62)
  (m:Bool) :
  (if m then Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))
   else Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have j:∀ (w:E),b9 M pairs lanes w->∀ l < lanes.length,¬(a4 w.a l=1/\a4 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩;have v:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact s _ v (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ U2 (T5 _) (m9 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ U2 (T5 _) (m9 hb).1;have r:a.c < 64^lanes.length:=(m9 ha).1;have hbc_lt:b.c < 64^lanes.length:=(m9 hb).1
 have hadd:=J3 lanes.length pz (a.c&&&b.c) i (p8 r) (fun l hl=>by
  rw [q7];have:=q l hl;have:=((m9 ha).2 l hl).1;have:=((m9 hb).2 l hl).1
  have:=(G5 (by omega:a4 a.c l ≤ 1) (by omega:a4 b.c l ≤ 1)).1;omega)
 cases m <;> simp only [↓reduceIte,Bool.false_eq_true,h7,g3]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have k:d < 64^lanes.length:=p5 (p8 ha.ha.1) (p8 hb.ha.1);have h:zc < 64^lanes.length:=p5 (p5 ha.ha.1 hb.ha.1) (p8 ha.hb.1);have e:∀ l < lanes.length,a4 d l ≤ 1/\a4 d l+a4 (a.c&&&b.c) l=a4 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=j a ha l hl;have h6:=j b hb l hl;have hbit:=Hd h1 h2 h3 h4 h5 h6;have o:a4 a.nc l=1^^^(a4 a.a l|||a4 a.b l):=by
     rw [ha.hnc,ha.hc,G0,E6 _ _ hl,n2]
    have n:a4 b.nc l=1^^^(a4 b.a l|||a4 b.b l):=by
     rw [hb.hnc,hb.hc,G0,E6 _ _ hl,n2]
    have u:a4 a.c l=a4 a.a l|||a4 a.b l:=by rw [ha.hc,n2]
    have t:a4 b.c l=a4 b.a l|||a4 b.b l:=by rw [hb.hc,n2]
    simpa [d,zc,n2,q7,o,n,u,t] using hbit
   have hsub1:=j7 lanes.length pz d i k (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have hsub2:=j7 lanes.length (pz+(a.c&&&b.c)) zc hadd.1 h (fun l hl=>by
    rw [hadd.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact S7 lanes.length _ _ hsub1.1 hsub2.1 (fun l hl=>by
    change a4 (pz - d) l=a4 (pz+(a.c&&&b.c) - zc) l;rw [hsub1.2 l hl,hsub2.2 l hl,hadd.2 l hl]
    have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have k:d < 64^lanes.length:=p5 (p8 ha.hb.1) (p8 hb.hb.1);have h:zc < 64^lanes.length:=p5 (p8 ha.ha.1) (p5 ha.hb.1 hb.hb.1);have e:∀ l < lanes.length,a4 d l ≤ 1/\a4 d l+a4 (a.c&&&b.c) l=a4 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=j a ha l hl;have h6:=j b hb l hl;have hbit:=Hm h1 h2 h3 h4 h5 h6;have o:a4 a.nc l=1^^^(a4 a.a l|||a4 a.b l):=by
     rw [ha.hnc,ha.hc,G0,E6 _ _ hl,n2]
    have n:a4 b.nc l=1^^^(a4 b.a l|||a4 b.b l):=by
     rw [hb.hnc,hb.hc,G0,E6 _ _ hl,n2]
    have u:a4 a.c l=a4 a.a l|||a4 a.b l:=by rw [ha.hc,n2]
    have t:a4 b.c l=a4 b.a l|||a4 b.b l:=by rw [hb.hc,n2]
    simpa [d,zc,n2,q7,o,n,u,t] using hbit
   have hsub1:=j7 lanes.length pz d i k (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have hsub2:=j7 lanes.length (pz+(a.c&&&b.c)) zc hadd.1 h (fun l hl=>by
    rw [hadd.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact S7 lanes.length _ _ hsub1.1 hsub2.1 (fun l hl=>by
    change a4 (pz - d) l=a4 (pz+(a.c&&&b.c) - zc) l;rw [hsub1.2 l hl,hsub2.2 l hl,hadd.2 l hl]
    have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Fk {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b) (e:Bool) :
  ∀ l < lanes.length,
   let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a4 (a.c&&&b.c) l ≤ a4 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,Bool.false_eq_true,q7,n2]
 . exact Fz h1 h2 h3 h4
 . exact Gj h1 h2 h3 h4
lemma Oh (M p q a b z:ℕ) (hz:z ∈ d7 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Oq (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ e8 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [e8,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma z7 (M p q a b z:ℕ) (hz:z ∈ d7 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Np (M p q a b z:ℕ) (hz:z ∈ d7 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma y7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List E} (f:∀ w ∈ ws,b9 M pairs lanes w)
  (h:g9 (d7 M) (e8 M) target nu zs (ws.map E.tt).toFinset) :
  a6 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [j8,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have i:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Fa (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    i (Oh M pairs[r].1 pairs[r].2) (Oq M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [k7 (f w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c9 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at e;rw [k7 (f w hw)] at e;simp [hr] at e
lemma J8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (f:∀ w ∈ ws,b9 M pairs lanes w)
  (h:g9 (d7 M) (e8 M) target 0 zs (ws.map E.tt).toFinset) :
  a6 false ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [j8,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have i:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩;obtain ⟨t,ht,hd⟩:=Fb (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    i (z7 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [k6 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c9 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at e;rw [k6 (f w hw)] at e;simp [hr] at e
lemma x5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List E} (j:(ws.map E.tt).Nodup)
  (i:∀ w ∈ ws,b9 M pairs lanes w)
  (h:g9 (d7 M) (e8 M) target nu zs (ws.map E.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k+1) :
  a6 false ws=2^pairs.length - 1:=by
 have hcard_le:=l9 h;rw [List.toFinset_card_of_nodup j,List.length_map,hc] at hcard_le;have f:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r;rw [j8,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have l:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩;obtain ⟨t,ht,hd⟩:=J7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    l (z7 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup j,List.length_map,hc,f])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [k6 (i w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c9 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at e;rw [k6 (i w hw)] at e;simp [hr] at e
theorem J0 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),g9 (d7 M) (e8 M) target nu zs s->s.card=zs.length ->
  ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < pairs.length),
    (∃ w ∈ R,w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false) \/
    (∃ w ∈ S,w.testBit pairs[r].1=false/\w.testBit pairs[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro nu s ai hc
  rcases ai with ⟨s',⟨⟨A,rest,⟨a,b,ak,rfl,hz⟩,n,hs,rfl⟩,q⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,hz⟩,n,hs,rfl⟩,q⟩⟩
  . have p:z ∉ rest:=fun hm=>n (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=l9 q;rw [Finset.card_insert_of_notMem p] at htcard;have hs':s=insert a (insert b rest):=by rw [hs];ext x;simp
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
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have hpr:=hp _ (List.getElem_mem hr);obtain ⟨w,hw,hd⟩:=J7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (z7 M pairs[r].1 pairs[r].2) q j
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases z7 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
        . exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
      . exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at k;obtain ⟨i,m⟩:=k
      have aj:s.card=rest.card+2:=by
       rw [hs',Finset.card_insert_of_notMem (by simp [ak,i]),Finset.card_insert_of_notMem m]
      have j:(insert z rest).card=zs.length:=by
       rw [Finset.card_insert_of_notMem p];simp only [List.length_cons] at hc;omega
      obtain ⟨R',S',hR',hS',l,o⟩:=ih nu (insert z rest) q j;have y:R'.erase z ⊆ rest:=fun u hu =>
       (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      have v:S'.erase z ⊆ rest:=fun u hu =>
       (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      by_cases ac:z ∈ R'
      . have ab:z ∉ S':=Finset.disjoint_left.mp l ac
        have e:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>ab (he ▸ hu));refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b y),
         e.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
        . rw [Finset.disjoint_left];intro u hu ad
          rcases Finset.mem_insert.mp hu with rfl | ag
          . exact i (e ad)
          . rcases Finset.mem_insert.mp ag with rfl | af
            . exact m (e ad)
            . exact Finset.disjoint_left.mp l (Finset.mem_erase.mp af).2 ad
        . rcases o r hr with ⟨w,hw,aa⟩ | ⟨w,hw,a2⟩
          . by_cases t:w=z
            . subst t
              rcases z7 M pairs[r].1 pairs[r].2 a b w hz aa with h1 | h2
              . exact Or.inl ⟨a,by simp,h1⟩
              . exact Or.inl ⟨b,by simp,h2⟩
            . exact Or.inl ⟨w,by simp [t,hw],aa⟩
          . exact Or.inr ⟨w,hw,a2⟩
      . by_cases ab:z ∈ S'
        . have f:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>ac (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           f.trans (fun u hu=>hs' ▸ by simp [hu]),
           hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b v),?_,fun r hr=>?_⟩
          . rw [Finset.disjoint_right];intro u hu ae
            rcases Finset.mem_insert.mp hu with rfl | ag
            . exact i (f ae)
            . rcases Finset.mem_insert.mp ag with rfl | af
              . exact m (f ae)
              . exact Finset.disjoint_right.mp l (Finset.mem_erase.mp af).2 ae
          . rcases o r hr with ⟨w,hw,aa⟩ | ⟨w,hw,a2⟩
            . exact Or.inl ⟨w,hw,aa⟩
            . by_cases t:w=z
              . subst t
                rcases Np M pairs[r].1 pairs[r].2 a b w hz a2 with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [t,hw],a2⟩
        . have f:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>ac (he ▸ hu))
          have e:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>ab (he ▸ hu));exact ⟨R',S',f.trans (fun u hu=>hs' ▸ by simp [hu]),e.trans (fun u hu=>hs' ▸ by simp [hu]),l,o⟩
  . have p:z ∉ rest:=fun hm=>n (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=l9 q;rw [Finset.card_insert_of_notMem p] at htcard;have hs':s=insert a rest:=by rw [hs];ext x;simp
    have i:a ∉ rest:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [List.length_cons] at hc;omega
    have aj:s.card=rest.card+1:=by rw [hs',Finset.card_insert_of_notMem i]
    have j:(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem p];simp only [List.length_cons] at hc;omega
    have ah:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1;refine ⟨rest,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have hpr:=hp _ (List.getElem_mem hr);obtain ⟨w,hw,hd⟩:=J7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (z7 M pairs[r].1 pairs[r].2) q j
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [ah,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma S2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List E) (j:∀ w ∈ ws,b9 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map E.tt).toFinset) (hS:S ⊆ (ws.map E.tt).toFinset) (l:Disjoint R S)
  (t:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  n7 (2^pairs.length - 1) ws=true:=by
 rw [L7,Bool.and_eq_true]
 set m60:=2^pairs.length - 1
 set once:=m60^^^f3 ws
 have q:∀ w ∈ ws,Nat.land once w.s0≠0->w.tt ∈ R:=by
  intro w hw s;have v:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra hno;push Not at hno
   apply s;apply Nat.eq_of_testBit_eq;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (hno r)
   rw [h7,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=v;rw [Nat.testBit_land,Bool.and_eq_true] at e;have hws0:=e.2;rw [k6 (j w hw)] at hws0;split_ifs at hws0 with hr;rw [Bool.and_eq_true,Bool.not_eq_true'] at hws0
  have h:w.s1.testBit r=true:=by rw [k7 (j w hw)];simp [hr,hws0.1,hws0.2]
  have i:(f3 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hr,decide_true] at ho
   cases hd:(f3 ws).testBit r <;> simp [hd] at ho ⊢
  rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
    have hw'_s1:w'.s1.testBit r=true:=by rw [k7 (j w' hw')];simp [hr,f,k]
    have heq:=F0 ws r i w hw w' hw' h hw'_s1;exact heq ▸ hu
  . exfalso
    obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [k7 (j w' hw')];simp [hr,f,k]
    have heq:=F0 ws r i w hw w' hw' h hw'_s1;rw [← heq,hws0.1] at f;cases f
 have p:∀ w ∈ ws,Nat.land once w.a0≠0->w.tt ∈ S:=by
  intro w hw s;have v:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra hno;push Not at hno
   apply s;apply Nat.eq_of_testBit_eq;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (hno r)
   rw [h7,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=v;rw [Nat.testBit_land,Bool.and_eq_true] at e;have hwa0:=e.2;rw [q6 (j w hw)] at hwa0;split_ifs at hwa0 with hr;rw [Bool.and_eq_true,Bool.not_eq_true'] at hwa0
  have h:w.s1.testBit r=true:=by rw [k7 (j w hw)];simp [hr,hwa0.1,hwa0.2]
  have i:(f3 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hr,decide_true] at ho
   cases hd:(f3 ws).testBit r <;> simp [hd] at ho ⊢
  rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
  . exfalso
    obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [k7 (j w' hw')];simp [hr,f,k]
    have heq:=F0 ws r i w hw w' hw' h hw'_s1;rw [← heq,hwa0.1] at f;cases f
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
    have hw'_s1:w'.s1.testBit r=true:=by rw [k7 (j w' hw')];simp [hr,f,k]
    have heq:=F0 ws r i w hw w' hw' h hw'_s1;exact heq ▸ hu
 constructor
 . rw [List.all_eq_true];intro w hw
   unfold A4;rw [Bool.or_eq_true]
   by_cases h1:Nat.land once w.s0=0
   . exact Or.inl (Nat.beq_eq.mpr h1)
   . right;apply Nat.beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp l (q w hw h1) (p w hw h2)
 . rw [Nat.beq_eq];apply Nat.eq_of_testBit_eq;intro r
   rw [Gn,Nat.testBit_two_pow_sub_one]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,List.any_eq_true]
     rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
       refine ⟨w,hw,?_⟩;have m:Nat.beq (Nat.land once w.a0) 0=true:=Nat.beq_eq.mpr (by
        by_contra s;exact Finset.disjoint_left.mp l hu (p w hw s))
       unfold u7;simp only [m,↓reduceIte]
       by_cases n:Nat.beq (Nat.land once w.s0) 0=true
       . simp only [n,↓reduceIte];rw [k7 (j w hw)];simp [hr,f,k]
       . simp only [n,Bool.false_eq_true,↓reduceIte];rw [k6 (j w hw)];simp [hr,f,k]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
       refine ⟨w,hw,?_⟩;have n:Nat.beq (Nat.land once w.s0) 0=true:=Nat.beq_eq.mpr (by
        by_contra s;exact Finset.disjoint_right.mp l hu (q w hw s))
       unfold u7;simp only [n,↓reduceIte]
       by_cases m:Nat.beq (Nat.land once w.a0) 0=true
       . simp only [m,↓reduceIte];rw [k7 (j w hw)];simp [hr,f,k]
       . simp only [m,Bool.false_eq_true,↓reduceIte];rw [q6 (j w hw)];simp [hr,f,k]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(u7 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,o⟩:=List.any_eq_true.mp ha
       unfold u7 at o;split_ifs at o
       . rw [k7 (j w hw)] at o;simp [hr] at o
       . rw [q6 (j w hw)] at o;simp [hr] at o
       . rw [k6 (j w hw)] at o;simp [hr] at o
lemma J4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List E} (j:(ws.map E.tt).Nodup)
  (i:∀ w ∈ ws,b9 M pairs lanes w)
  (h:g9 (d7 M) (e8 M) target nu zs (ws.map E.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k) :
  n7 (2^pairs.length - 1) ws=true:=by
 have hcard_le:=l9 h;rw [List.toFinset_card_of_nodup j,List.length_map,hc] at hcard_le
 by_cases htight:zs.length+1=k
 . have hcut0:=x5 hp j i h (Nat.le_refl _) (by omega)
   refine S2 ws i (ws.map E.tt).toFinset ∅ (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have hbit:=congrArg (fun x=>x.testBit r) hcut0;rw [j8,Nat.testBit_two_pow_sub_one] at hbit
   simp only [hr,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,e⟩:=hbit;change w.s0.testBit r=true at e;rw [k6 (i w hw)] at e;simp only [hr,↓reduceDIte,Bool.and_eq_true,Bool.not_eq_true'] at e
   exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have l:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,f,m⟩ :=
    J0 hp zs nu (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup j,List.length_map,hc,l])
   exact S2 ws i R S hR hS f m
lemma Go {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw:E} {r:List E} (v:((nw::r).map E.tt).Nodup)
  (t:∀ w ∈ nw::r,b9 M pairs lanes w)
  (h:g9 (d7 M) (e8 M) target nu zs ((nw::r).map E.tt).toFinset)
  (hle:zs.length ≤ k) (hc:(nw::r).length=k) :
  (Nat.beq (Nat.lor (a6 true r) nw.s0) (2^pairs.length - 1) ||
   Nat.beq (Nat.lor (a6 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have hcard_le:=l9 h;rw [List.toFinset_card_of_nodup v,List.length_map,hc] at hcard_le;have n:∃ R S:Finset ℕ,R ⊆ ((nw::r).map E.tt).toFinset/\S ⊆ ((nw::r).map E.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have hcut0:=x5 hp v t h (Nat.le_refl _) (by omega)
    refine ⟨((nw::r).map E.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have hbit:=congrArg (fun x=>x.testBit i) hcut0;rw [j8,Nat.testBit_two_pow_sub_one] at hbit
    simp only [hi,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,j⟩:=hbit;change w.s0.testBit i=true at j;rw [k6 (t w hw)] at j;simp only [hi,↓reduceDIte,Bool.and_eq_true,Bool.not_eq_true'] at j
    exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),j.1,j.2⟩
  . exact J0 hp zs nu _ h (by rw [List.toFinset_card_of_nodup v,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,s,q⟩:=n;have hwf_nw:=t nw (by simp)
 have e:∀ w ∈ r,b9 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have p:∀ i,pairs.length ≤ i->(a6 true r).testBit i=false:=fun i hi=>by
  rw [j8];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [k7 (e w hw)];simp [show ¬ i < pairs.length by omega]
 rw [Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq]
 by_cases o:nw.tt ∈ R
 . left;apply Nat.eq_of_testBit_eq;intro i
   rw [g3,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,Bool.or_eq_true]
     rcases q i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
       rcases List.mem_cons.mp hw with rfl | f
       . right;rw [k6 hwf_nw];simp [hi,m,l]
       . left;rw [j8,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [k7 (e w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
       rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu (Finset.disjoint_left.mp s o)
       . left;rw [j8,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [k7 (e w f)];simp [hi,m,l]
   . simp only [hi,decide_false,p i (Nat.le_of_not_lt hi),Bool.false_or]
     rw [k6 hwf_nw];simp [hi]
 . right;apply Nat.eq_of_testBit_eq;intro i
   rw [g3,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,Bool.or_eq_true]
     rcases q i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
       rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu o
       . left;rw [j8,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [k7 (e w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
       rcases List.mem_cons.mp hw with rfl | f
       . right;rw [q6 hwf_nw];simp [hi,m,l]
       . left;rw [j8,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [k7 (e w f)];simp [hi,m,l]
   . simp only [hi,decide_false,p i (Nat.le_of_not_lt hi),Bool.false_or]
     rw [q6 hwf_nw];simp [hi]
lemma T7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw kw:E} {r:List E} (v:((nw::kw::r).map E.tt).Nodup)
  (q:∀ w ∈ nw::kw::r,b9 M pairs lanes w)
  (h:g9 (d7 M) (e8 M) target nu zs ((nw::kw::r).map E.tt).toFinset)
  (hle:zs.length ≤ k) (hc:(nw::kw::r).length=k) :
  t1 (2^pairs.length - 1) (a6 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have hcard_le:=l9 h;rw [List.toFinset_card_of_nodup v,List.length_map,hc] at hcard_le;have o:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map E.tt).toFinset/\S ⊆ ((nw::kw::r).map E.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have hcut0:=x5 hp v q h (Nat.le_refl _) (by omega)
    refine ⟨((nw::kw::r).map E.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have hbit:=congrArg (fun x=>x.testBit i) hcut0;rw [j8,Nat.testBit_two_pow_sub_one] at hbit
    simp only [hi,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,j⟩:=hbit;change w.s0.testBit i=true at j;rw [k6 (q w hw)] at j;simp only [hi,↓reduceDIte,Bool.and_eq_true,Bool.not_eq_true'] at j
    exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),j.1,j.2⟩
  . exact J0 hp zs nu _ h (by rw [List.toFinset_card_of_nodup v,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,f,z⟩:=o;have hwf_nw:=q nw (by simp)
 have hwf_kw:=q kw (by simp)
 have l:∀ w ∈ r,b9 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have y:∀ i,pairs.length ≤ i->(a6 true r).testBit i=false:=fun i hi=>by
  rw [j8];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [k7 (l w hw)];simp [show ¬ i < pairs.length by omega]
 have e:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   Nat.lor (Nat.lor (a6 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 a2 aa ab ac;apply Nat.eq_of_testBit_eq;intro i;rw [g3,g3,Nat.testBit_lor,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,Bool.or_eq_true]
    rcases z i hi with ⟨u,hu,n,m⟩ | ⟨u,hu,n,m⟩
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (aa rfl)
        . left;right;simp only [↓reduceIte,Bool.false_eq_true];rw [k6 hwf_nw];simp [hi,n,m]
      . rcases List.mem_cons.mp hw' with rfl | p
        . cases b2;· exact absurd hu (ac rfl)
          . right;simp only [↓reduceIte,Bool.false_eq_true];rw [k6 hwf_kw];simp [hi,n,m]
        . left;left;rw [j8,List.any_eq_true];refine ⟨w,p,?_⟩
          change w.s1.testBit i=true;rw [k7 (l w p)];simp [hi,n,m]
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,Bool.false_eq_true];rw [q6 hwf_nw];simp [hi,n,m]
        . exact absurd hu (a2 rfl)
      . rcases List.mem_cons.mp hw' with rfl | p
        . cases b2;· right;simp only [↓reduceIte,Bool.false_eq_true];rw [q6 hwf_kw];simp [hi,n,m]
          . exact absurd hu (ab rfl)
        . left;left;rw [j8,List.any_eq_true];refine ⟨w,p,?_⟩
          change w.s1.testBit i=true;rw [k7 (l w p)];simp [hi,n,m]
  . simp only [hi,decide_false,y i (Nat.le_of_not_lt hi),Bool.false_or]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,Bool.false_eq_true]
    . rw [q6 hwf_nw,q6 hwf_kw];simp [hi]
    . rw [q6 hwf_nw,k6 hwf_kw];simp [hi]
    . rw [k6 hwf_nw,q6 hwf_kw];simp [hi]
    . rw [k6 hwf_nw,k6 hwf_kw];simp [hi]
 unfold t1;simp only [O,c0,Bool.or_eq_true,Nat.beq_eq]
 by_cases s:nw.tt ∈ R <;> by_cases t:kw.tt ∈ R
 . left;exact e true true (fun _=>Finset.disjoint_left.mp f s) (by simp) (fun _=>Finset.disjoint_left.mp f t) (by simp)
 . right;left;exact e true false (fun _=>Finset.disjoint_left.mp f s) (by simp) (by simp) (fun _=>t)
 . right;right;left;exact e false true (by simp) (fun _=>s) (fun _=>Finset.disjoint_left.mp f t) (by simp)
 . right;right;right;exact e false false (by simp) (fun _=>s) (by simp) (fun _=>t)
lemma J9 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (j:(ws.map E.tt).Nodup)
  (h:g9 (d7 M) (e8 M) target nb.toNat zs (ws.map E.tt).toFinset) (t:zs.length ≤ 1) :
  q3 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=E9 j h;simp [q3,c0,ha]
 | cons z zs =>
  have p:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at t;omega)
  subst p
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,v,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,rest,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z rest={target} at f
    have k:z ∉ rest:=fun hm=>i (hs ▸ Finset.mem_union_right _ hm);have m:rest=∅:=by
     have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem k,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=target:=Finset.singleton_injective (by simpa using f)
    subst l;have hs':(ws.map E.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup j,hs',Finset.card_pair v]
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
     . rcases hz.1 with he | he <;> simp [q3,c0,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [q3,c0,Bool.or_eq_true,Nat.beq_eq,h7];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [q3,c0,Bool.or_eq_true,Nat.beq_eq,g3];right;rw [h1,h2,Nat.or_comm,← he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z rest={target} at f;have k:z ∉ rest:=fun hm=>i (hs ▸ Finset.mem_union_right _ hm);have m:rest=∅:=by
      have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem k,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=target:=Finset.singleton_injective (by simpa using f)
     subst l;have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=E9 j hs';simp only [e8,Finset.mem_filter,Finset.mem_singleton] at hz;have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
     simp [q3,c0,hx,u]
lemma T0 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (bh:(ws.map E.tt).Nodup) (aq:∀ w ∈ ws,w.tt&&&M=w.tt) (bg:target≠0) (bf:target≠M)
  (h:g9 (d7 M) (e8 M) target nb.toNat zs (ws.map E.tt).toFinset) (hle:zs.length ≤ 2) :
  u8 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha;simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_xor] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length ≤ 1
 . have hr1:=J9 bh h h1
   cases ws with
   | nil=>simp [q3] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [u8,q3] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [q3,c0,Bool.or_eq_true,Nat.beq_eq] at hr1;simp only [u8,O,c0,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [q3] at hr1
 . have ao:zs.length=2:=by omega
   have hcard_ws:=l9 h;rw [List.toFinset_card_of_nodup bh,List.length_map,ao] at hcard_ws
   match zs,ao with
   | [z1,z2],_ =>
    have bn:∃ isU1 isU2 s1 g5,
      isU1.toNat+isU2.toNat ≤ nb.toNat /\
      n4 (d7 M) (e8 M) isU1 (ws.map E.tt).toFinset z1 s1 /\
      n4 (d7 M) (e8 M) isU2 s1 z2 g5/\g5={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨g5,⟨ap,ai⟩ | ⟨bp,ap,ai⟩⟩⟩ | ⟨bq,hs1,⟨g5,⟨ap,ai⟩ | ⟨bp,ap,ai⟩⟩⟩⟩
     . exact ⟨false,false,s1,g5,by simp,hs1,ap,ai⟩
     . exact ⟨false,true,s1,g5,by simp;omega,hs1,ap,ai⟩
     . exact ⟨true,false,s1,g5,by simp;omega,hs1,ap,ai⟩
     . exact ⟨true,true,s1,g5,by cases nb <;> simp at bq bp,hs1,ap,ai⟩
    obtain ⟨isU1,isU2,s1,g5,aa,⟨A1,rest1,s,ba,hs0,rfl⟩,⟨A2,rest2,o,b2,hs1,rfl⟩,ai⟩:=bn;have bl:z2 ∉ rest2:=fun hm=>b2 (hs1 ▸ Finset.mem_union_right _ hm);have bm:rest2=∅:=by
     have hc:=congrArg Finset.card ai;rw [Finset.card_insert_of_notMem bl,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst bm;have hz2g:z2=target:=Finset.singleton_injective (by simpa using ai)
    subst z2;have hs1':insert z1 rest1=A2:=by simpa using hs1
    have aj:z1 ∉ rest1:=fun hm=>ba (hs0 ▸ Finset.mem_union_right _ hm);have av:ws≠[]:=by
     intro he;subst he;simp only [List.map_nil,List.toFinset_nil] at hs0
     cases isU1
     . rcases s with ⟨a,_,_,rfl,_⟩
       exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
     . rcases s with ⟨a,rfl,_⟩
       exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
    match ws,hcard_ws,av with
    | [x],_,_ =>
     have ak:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     cases isU1 with
     | false =>
      exfalso;rcases s with ⟨a,b,ay,rfl,_⟩;have ha:a ∈ ({x.tt}:Finset ℕ):=ak ▸ Finset.mem_union_left _ (by simp)
      have hb:b ∈ ({x.tt}:Finset ℕ):=ak ▸ Finset.mem_union_left _ (by simp)
      simp only [Finset.mem_singleton] at ha hb;exact ay (ha.trans hb.symm)
     | true =>
      rcases s with ⟨a,rfl,ah⟩
      have bo:x.tt=a:=(Finset.mem_singleton.mp (ak ▸ Finset.mem_union_left _ (by simp))).symm
      have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp ah).1;have al:rest1 ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:Finset ℕ):=ak ▸ Finset.mem_union_right _ hu
       simpa [bo] using this
      cases isU2 with
      | false =>
       exfalso;rcases o with ⟨u,v,ab,rfl,m⟩;have an:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 al;have hu:u=z1\/u=a:=by simpa using an (by simp)
       have hv:v=z1\/v=a:=by simpa using an (by simp)
       have l:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
         first | exact absurd rfl ab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hza:=j a (bo ▸ aq x (by simp))
       simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m
       rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases m.1 with h | h
         . exact bg (h.trans (e ▸ hza.1))
         . exact bf (h.trans (e ▸ hza.2))
       . rcases m.1 with h | h
         . exact bg (h.trans (Nat.and_comm _ _ ▸ e ▸ hza.1))
         . exact bf (h.trans (Nat.or_comm _ _ ▸ e ▸ hza.2))
      | true =>
       cases nb <;> simp at aa
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp bh).1
     have b0:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [← b0] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     cases isU1 with
     | false =>
      rcases s with ⟨a,b,ay,rfl,ah⟩
      have ax:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (Finset.mem_union_left _ (by simp))
       have hb:=i b (Finset.mem_union_left _ (by simp))
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl ay | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
      have ae:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at ah
       rcases ax with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact ah.1
       . rcases ah.1 with h | h
         . left;rw [h,Nat.and_comm]
         . right;rw [h,Nat.or_comm]
      cases isU2 with
      | false =>
       rcases o with ⟨u,v,ab,rfl,m⟩
       have z:z1=u\/z1=v:=by
        have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
        simpa using this
       have a2:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases z with rfl | rfl
        . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left ab.symm
          exact ⟨v,i v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
        . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left ab
          exact ⟨u,i u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,ac⟩:=a2;simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m;have am:target=z1&&&w\/target=z1|||w:=by
        rcases ac with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m.1
        . rcases m.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [u8,O,c0,Bool.or_eq_true,Nat.beq_eq,h7,g3]
       rcases ae with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases am with h | h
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
       | false=>simp at aa
       | true =>
        rcases o with ⟨u,rfl,m⟩
        have b1:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1);have ad:z1=M^^^target:=by
         have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp m).1;rw [← b1] at h1
         have:=congrArg (M^^^·) h1;simpa [← Nat.xor_assoc] using this.symm
        simp only [u8,O,c0,Bool.or_eq_true,Nat.beq_eq,h7,g3,p0]
        rcases ae with he | he
        . right;right;right;right;left;exact he.symm.trans ad
        . right;right;right;right;right;left;exact he.symm.trans ad
     | true =>
      cases nb with
      | false=>simp at aa
      | true =>
       cases isU2 with
       | true=>simp at aa
       | false =>
        rcases s with ⟨a,rfl,ah⟩
        rcases o with ⟨u,v,ab,rfl,m⟩
        have bd:a=x.tt\/a=y.tt:=i a (Finset.mem_union_left _ (by simp))
        have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp ah).1;have z:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
         simpa using this
        have a2:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases z with rfl | rfl
         . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left ab.symm
           exact ⟨v,i v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left ab
           exact ⟨u,i u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,ac⟩:=a2;simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m;have am:target=z1&&&w\/target=z1|||w:=by
         rcases ac with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact m.1
         . rcases m.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [u8,O,c0,Bool.or_eq_true,Nat.beq_eq,h7,g3,p0]
        rcases bd with rfl | rfl <;> rcases hw with rfl | rfl
        . exfalso
          have hza:=j x.tt (aq x (by simp))
          rcases am with h | h
          . exact bg (h.trans (e ▸ hza.1))
          . exact bf (h.trans (e ▸ hza.2))
        . rcases am with h | h
          . right;right;right;right;right;right;left;exact (e ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (e ▸ h).symm
        . rcases am with h | h
          . right;right;right;right;right;right;right;right;left;rw [Nat.and_comm];exact (e ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw [Nat.or_comm];exact (e ▸ h).symm
        . exfalso
          have hza:=j y.tt (aq y (by simp))
          rcases am with h | h
          . exact bg (h.trans (e ▸ hza.1))
          . exact bf (h.trans (e ▸ hza.2))
    | [x,y,w],_,_ =>
     have ar:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp bh;have h2:=List.nodup_cons.mp h1.2;exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have az:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have ag:(A1 ∪ rest1).card=3:=by
      rw [← az,Finset.card_insert_of_notMem (by simp [ar.1,ar.2.1]),
        Finset.card_insert_of_notMem (by simp [ar.2.2]),Finset.card_singleton]
     cases isU1 with
     | true =>
      exfalso;rcases s with ⟨a,rfl,_⟩;have af:rest1.card ≤ 1:=by
       cases isU2
       . rcases o with ⟨u,v,ab,rfl,_⟩
         have bj:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair ab]
         rw [Finset.card_insert_of_notMem aj] at bj;omega
       . rcases o with ⟨u,rfl,_⟩
         have bk:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
         rw [Finset.card_insert_of_notMem aj] at bk;omega
      have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
     | false =>
      rcases s with ⟨a,b,ay,rfl,ah⟩
      cases isU2 with
      | true =>
       exfalso;rcases o with ⟨u,rfl,_⟩;have bk:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
       rw [Finset.card_insert_of_notMem aj] at bk;have hr0:rest1.card=0:=by omega
       have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1;have h2:=Finset.card_insert_le a {b};simp at h2;omega
      | false =>
       rcases o with ⟨u,v,ab,rfl,m⟩
       have af:rest1.card=1:=by
        have bj:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair ab]
        rw [Finset.card_insert_of_notMem aj] at bj;omega
       obtain ⟨c,bb⟩:=Finset.card_eq_one.mp af;subst bb;have l:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
         first | exact absurd rfl ab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have au:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
        rw [az];ext q;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto
       have be:a≠c:=by
        intro he;subst he
        have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw [this] at ag;have:=Finset.card_insert_le a {b};simp at this;omega
       have bc:b≠c:=by
        intro he;subst he
        have:({a,b}:Finset ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw [this] at ag;have:=Finset.card_insert_le a {b};simp at this;omega
       have aw:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=au ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=au ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=au ▸ by simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc'
        rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl ay
         | exact absurd rfl be
         | exact absurd rfl bc
         | exact Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
         | exact Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
         | exact Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
       simp only [d7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at ah m;have am:target=z1&&&c\/target=z1|||c:=by
        rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m.1
        . rcases m.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [u8,O,c0,Bool.or_eq_true,Nat.beq_eq,h7,g3];have bi:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply Nat.eq_of_testBit_eq;intro k;simp only [Nat.testBit_land,Nat.testBit_lor];
          cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
       rcases aw with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases ah.1 with rfl | rfl <;> rcases am with h | h
       all_goals
        try (rw [Nat.and_comm y.tt x.tt] at h)
        try (rw [Nat.or_comm y.tt x.tt] at h)
        try (rw [Nat.and_comm w.tt x.tt] at h)
        try (rw [Nat.or_comm w.tt x.tt] at h)
        try (rw [Nat.and_comm w.tt y.tt] at h)
        try (rw [Nat.or_comm w.tt y.tt] at h)
        try (rw [(bi x.tt y.tt w.tt).2.2.1] at h)
        try (rw [(bi x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw [(bi x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw [(bi x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp [← h]
    | _::_::_::_::_,hc,_=>simp only [List.length_cons] at hc;omega
def f7 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a4 w.c l).sum
lemma Fr {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (f:(ws.map E.tt).Nodup) (h:∀ w ∈ ws,b9 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  f7 ws l ≤ ((ws.map E.tt).toFinset.filter (fun t=>e7 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [f7]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp f;have hwf_w:=h w (by simp)
  have e:∀ x ∈ rest,b9 M pairs lanes x:=fun x hx=>h x (List.mem_cons_of_mem _ hx);have iht:=ih hnd'.2 e;have ⟨hc1,j⟩:=(m9 hwf_w).2 l hl;simp only [f7,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have i:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>e7 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:e7 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem i];unfold f7 at iht;omega
  . have k:a4 w.c l=0:=by
     by_contra hne;exact hf (j (by omega))
    simp only [hf,k,Nat.zero_add];exact iht
def n5 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a4 pz l ≤ 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu ≤ 1 /\
   k0 (d7 M_l) (e8 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,i3 M_l av (w.tt&&&M_l)) /\
   a4 pz l+lb_l+f7 ws l=32+u+k
lemma Ga {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k e nu2 pz:ℕ} {ws:List E}
  (h:n5 avM_fn lanes k nu2 pz ws) (hle:e ≤ nu2) :
  n5 avM_fn lanes k e pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,f⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,f⟩
lemma B8 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (q:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ i6 (d7 p.1) (e8 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List E}
  (a2:(ws.map E.tt).Nodup) (v:∀ w ∈ ws,b9 M pairs lanes w)
  (i:n5 avM_fn lanes k nu pz ws)
  (y:g9 (d7 M) (e8 M) target nu zs (ws.map E.tt).toFinset) (hle:zs.length ≤ k) :
  pz&&&f6 lanes.length=f6 lanes.length:=by
 rw [v4 lanes.length pz i.1];intro l hl;have r:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨e,n,j,hlb1,z⟩:=q _ r;obtain ⟨_,u,un,av,x,o,f,heq⟩:=i.2 l hl;have h:∀ t ∈ (ws.map E.tt).toFinset,i3 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact f w hw
 obtain ⟨m,hm_le,s⟩:=R4 e n j zs nu (ws.map E.tt).toFinset av y h;have hb_all:=T6 o s;have hge_lb:(lanes.getD l (0,0)).2 ≤ u+m:=by
  by_contra hlt
  exact z (F8 hb_all (by omega) x)
 have hfc:=Fr a2 v hl;omega
lemma Fn {j m i:ℕ} {d:Bool} {e sz ls pz:ℕ} {ws l:List E} {a b:E} :
  ∀ (l1 k:List E) (accCut:ℕ) (f:List E) (c:g7),
   (c ∈ i4 j m i d e sz ls pz ws a b (c9 d a) (c9 d b)
      (Nat.lor accCut (a6 d l1)) (f8 l (l1.reverse++k) f) f false \/
    c ∈ i4 j m i d e sz ls pz ws a b (c9 d a) (c9 d b)
      (Nat.lor accCut (a6 d l1)) (f8 l (l1.reverse++k) f) f true) ->
   c ∈ i5 j m i d e sz ls pz ws a (c9 d a) l (l1++(b::f)) k accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro k accCut f c hc;simp only [List.nil_append,i5,List.mem_append,List.reverse_nil,w7,g3,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro k accCut f c hc;simp only [List.cons_append,i5,List.mem_append];right;apply ih (y::k) (Nat.lor accCut (c9 d y)) f c;simpa [List.reverse_cons,List.append_assoc,l6,g3,Nat.or_assoc] using hc
lemma Fo {i k h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 j:List E) (accCut:ℕ) (l1 e:List E) (c:g7),
   (c ∈ i4 i k h d f sz ls pz ws a b (c9 d a) (c9 d b)
      (Nat.lor (Nat.lor accCut (a6 d l0)) (a6 d l1)) (f8 (l0.reverse++j) l1.reverse e) e false \/
    c ∈ i4 i k h d f sz ls pz ws a b (c9 d a) (c9 d b)
      (Nat.lor (Nat.lor accCut (a6 d l0)) (a6 d l1)) (f8 (l0.reverse++j) l1.reverse e) e true) ->
   c ∈ g8 i k h d f sz ls pz ws (l0++(a::(l1++(b::e)))) j accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro j accCut l1 e c hc;simp only [List.nil_append,g8,List.mem_append,List.reverse_nil,w7,g3,Nat.or_zero] at hc ⊢;left;exact Fn l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro j accCut l1 e c hc;simp only [List.cons_append,g8,List.mem_append];right;apply ih (y::j) (Nat.lor accCut (c9 d y)) l1 e c;simpa [List.reverse_cons,List.append_assoc,l6,g3,Nat.or_assoc] using hc
lemma Gt {j k h:ℕ} {e sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 i:List E) (accCut:ℕ) (f:List E) (c:g7),
   c ∈ z5 j k h e sz ls pz ws a (Nat.lor accCut (a6 false l0)) ((l0.reverse++i).reverse++f) f ->
   c ∈ q4 j k h e sz ls pz ws (l0++(a::f)) i accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro i accCut f c hc;simp only [List.nil_append,q4,List.mem_append,List.reverse_nil,w7,g3,Nat.or_zero] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro i accCut f c hc;simp only [List.cons_append,q4,List.mem_append];right;apply ih (y::i) (Nat.lor accCut y.s0) f c;simpa [List.reverse_cons,List.append_assoc,l6,c9,g3,Nat.or_assoc] using hc
lemma U3 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):f7 l1 l=f7 l2 l :=
 (hp.map _).sum_eq
lemma Ez {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List E} {a b nw:E} (j:Bool)
  (i:b9 M pairs lanes a) (m:b9 M pairs lanes b)
  (p:nw.tt=if j then a.tt|||b.tt else a.tt&&&b.tt)
  (ac:nw.c=(if j then a.a&&&b.a else a.a|||b.a)|||(if j then a.b|||b.b else a.b&&&b.b))
  (al:nw.tt ∈ d7 M a.tt b.tt)
  (s:ws.Perm (a::b::r))
  (ae:n5 avM_fn lanes (k+1) nu pz ws)
  (ai:∀ l < lanes.length,32 ≤ a4 pz l)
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
  n5 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a4 pz0 l ≤ 62 /\
   a4 pz0 l+a4 nw.c l=a4 pz l+a4 (a.c&&&b.c) l):=by
 have hac_bl:=m9 i;have hbc_bl:=m9 m;have ag:a.c&&&b.c < 64^lanes.length:=p8 hac_bl.1;have ak:nw.c < 64^lanes.length:=by
  rw [ac];cases j <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact p5 (p5 i.ha.1 m.ha.1) (p8 i.hb.1)
  . exact p5 (p8 i.ha.1) (p5 i.hb.1 m.hb.1)
 have t:∀ l < lanes.length,a4 nw.c l ≤ 1:=by
  intro l hl;rw [ac];have h1:=(i.ha.2 l hl).1;have h2:=(i.hb.2 l hl).1;have h3:=(m.ha.2 l hl).1;have h4:=(m.hb.2 l hl).1
  cases j <;> simp only [↓reduceIte,Bool.false_eq_true,q7,n2]
  . exact Gx h1 h2 h3 h4
  . exact Hc h1 h2 h3 h4
 have ad:∀ l < lanes.length,a4 (a.c&&&b.c) l ≤ 1:=by
  intro l hl;rw [q7];have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1;exact (G5 h1 h2).1
 have hadd:=J3 lanes.length pz (a.c&&&b.c) ae.1 ag (fun l hl=>by
  have:=(ae.2 l hl).1;have:=ad l hl;omega)
 have hsub0:=j7 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 ak (fun l hl=>by
  rw [hadd.2 l hl];have:=ai l hl;have:=t l hl;omega)
 have hcl:=Fk i m j;have e:∀ l < lanes.length,a4 ((pz+(a.c&&&b.c)) - nw.c) l ≤ 62 /\
   31 ≤ a4 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a4 ((pz+(a.c&&&b.c)) - nw.c) l+a4 nw.c l=a4 pz l+a4 (a.c&&&b.c) l:=by
  intro l hl;rw [hsub0.2 l hl,hadd.2 l hl];have h62:=(ae.2 l hl).1;have h32:=ai l hl;have hcz:=t l hl;have hle_cz:a4 (a.c&&&b.c) l ≤ a4 nw.c l:=by rw [ac];exact hcl l hl
  omega
 have h:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu ≤ 1 /\
    k0 (d7 M_l) (e8 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),i3 M_l av' (w.tt&&&M_l)) /\
    a4 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+f7 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,v,ab,f,ah⟩:=ae.2 l hl;have o:a ∈ ws:=s.mem_iff.mpr (by simp)
  have n:b ∈ ws:=s.mem_iff.mpr (by simp)
  have aa:∀ x ∈ r,x ∈ ws:=fun x hx=>s.mem_iff.mpr (by simp [hx])
  have hsum_ws:f7 ws l=a4 a.c l+a4 b.c l+f7 r l:=by
   rw [U3 s l];simp only [f7,List.map_cons,List.sum_cons];omega
  have hsum_nwr:f7 (nw::r) l=a4 nw.c l+f7 r l:=by
   simp only [f7,List.map_cons,List.sum_cons]
  have ⟨_,_,af⟩:=e l hl;have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases q:a4 a.c l=0/\a4 b.c l=0
  . rcases S5 av (f a o) (f b n) al with a2 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,v,S1 ab,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | an | am | ap
        . exact a2
        . rw [an];exact f a o
        . rw [am];exact f b n
        . exact f w (aa w ap)
      . have ar:a4 (a.c&&&b.c) l=0:=by rw [q7,q.1,q.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,v,S3 ab ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | an | am | ap
        . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        . rw [an];rcases f a o with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rw [am];rcases f b n with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rcases f w (aa w ap) with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . have ar:a4 (a.c&&&b.c) l=0:=by rw [q7,q.1,q.2];rfl
        omega
  . have aq:a4 a.c l=1\/a4 b.c l=1:=by omega
    have a2:i3 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases aq with hca | hcb
     . rcases (p9 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [p];cases j <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [o5,h0];left;simp
         . rw [p6,h0,Nat.zero_or];exact f b n
       . rw [p];cases j <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [o5,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact f b n
         . rw [p6,h1,Nat.or_comm,v6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (p9 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [p];cases j <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [o5,h0];left;simp
         . rw [p6,h0,Nat.or_zero];exact f a o
       . rw [p];cases j <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [o5,h1,Nat.and_assoc,Nat.and_self];exact f a o
         . rw [p6,h1,v6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,v,ab,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | an | am | ap
      . exact a2
      . rw [an];exact f a o
      . rw [am];exact f b n
      . exact f w (aa w ap)
    . have hrel:=(Gw hca1 hcb1).2 aq
      rw [q7] at af;omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases z <;> cases y
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=j7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hcb:=(hbc_bl.2 l hl).1;rw [hsb.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have ao:f7 (nw::b::r) l=a4 b.c l+f7 (nw::r) l:=by
    simp only [f7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ao];omega
 . have hsa:=j7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hca:=(hac_bl.2 l hl).1;rw [hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have ao:f7 (nw::a::r) l=a4 a.c l+f7 (nw::r) l:=by
    simp only [f7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ao];omega
 . have hsa:=j7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=j7 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1;rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have ao:f7 (nw::a::b::r) l=a4 a.c l+a4 b.c l+f7 (nw::r) l:=by
    simp only [f7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ao];omega
lemma Ff {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (t:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (ab:b9 M pairs lanes a)
  (y:nw.tt=M^^^a.tt) (ac:nw.c=a.c)
  (v:nw.tt ∈ e8 M a.tt)
  (s:ws.Perm (a::r))
  (j:n5 avM_fn lanes (k+1) 1 pz ws)
  (h:∀ l < lanes.length,32 ≤ a4 pz l)
  (m:Bool) :
  let pz0:=pz - a.c
  let pz':=if m then pz0 - a.c else pz0
  let cws:=if m then nw::a::r else nw::r
  n5 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a4 pz0 l ≤ 62/\a4 pz0 l=a4 pz l - a4 a.c l):=by
 have hac_bl:=m9 ab;have hsub0:=j7 lanes.length pz a.c j.1 hac_bl.1 (fun l hl=>by
  have:=h l hl;have:=(hac_bl.2 l hl).1;omega)
 have f:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 ≤ 1 /\
    k0 (d7 M_l) (e8 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),i3 M_l av' (w.tt&&&M_l)) /\
    a4 (pz - a.c) l+lb_l+f7 (nw::r) l=32+u'+k:=by
  intro l hl;have aa:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,ad,q,e,ae⟩:=j.2 l hl;have i:a ∈ ws:=s.mem_iff.mpr (by simp)
  have o:∀ x ∈ r,x ∈ ws:=fun x hx=>s.mem_iff.mpr (by simp [hx])
  have hsum_ws:f7 ws l=a4 a.c l+f7 r l:=by
   rw [U3 s l];simp only [f7,List.map_cons,List.sum_cons]
  have hsum_nwr:f7 (nw::r) l=a4 a.c l+f7 r l:=by
   simp only [f7,List.map_cons,List.sum_cons,ac]
  have hca1:=(hac_bl.2 l hl).1;have h32:=h l hl;rw [hsub0.2 l hl]
  by_cases hca0:a4 a.c l=0
  . rcases S6 (t _ aa) av (e a i) v with n | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,S1 q,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | z | a2
      . exact n
      . rw [z];exact e a i
      . exact e w (o w a2)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,S4 q ha' hz',?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | z | a2
      . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      . rw [z];rcases e a i with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . rcases e w (o w a2) with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
  . have hca1':a4 a.c l=1:=by omega
    have n:i3 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [y,C1 (t _ aa)]
     rcases (p9 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,q,?_,by omega⟩
    intro w hw;simp only [List.mem_cons] at hw
    rcases hw with rfl | z | a2
    . exact n
    . rw [z];exact e a i
    . exact e w (o w a2)
 refine ⟨?_,hsub0.1,fun l hl=>⟨by rw [hsub0.2 l hl];have:=(j.2 l hl).1;omega,hsub0.2 l hl⟩⟩
 cases m <;> simp only [↓reduceIte,Bool.false_eq_true]
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=f l hl;exact ⟨by rw [hsub0.2 l hl];have:=(j.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsa:=j7 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=h l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=f l hl;have h62:=(j.2 l hl).1;have h32:=h l hl;have hca:=(hac_bl.2 l hl).1;rw [hsa.2 l hl,hsub0.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:f7 (nw::a::r) l=a4 a.c l+f7 (nw::r) l:=by
    simp only [f7,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq';omega
lemma T8 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List E} {e f:ℕ}
  (i:∀ w ∈ ws,b9 M pairs lanes w)
  (hlo:∀ r,pairs.length ≤ r->e.testBit r=false)
  (hhi:∀ r,pairs.length ≤ r->f.testBit r=false)
  (h:Nat.lor (Y ws) (Nat.land e (Nat.xor e f))=2^pairs.length - 1) :
  Nat.lor (Y ws) (Nat.xor e f)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [g3,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   have hb:=congrArg (fun x=>x.testBit r) h;rw [g3,h7,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_two_pow_sub_one] at hb;simp only [hr,decide_true,Bool.or_eq_true,Bool.and_eq_true] at hb
   rcases hb with h1 | ⟨_,h2⟩
   . exact Or.inl h1
   . exact Or.inr h2
 . simp only [hr,decide_false]
   have h1:(Y ws).testBit r=false:=by
    rw [k8,j8];simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [k6 (i w hw)];simp [hr]
   have h2:(Nat.xor e f).testBit r=false:=by
    rw [p0,Nat.testBit_xor,hlo r (Nat.le_of_not_lt hr),hhi r (Nat.le_of_not_lt hr)];rfl
   rw [h1,h2];rfl
theorem J6 {M:ℕ} {pairs lanes:List (ℕ×ℕ)}
  (i f sz ls pz:ℕ) (e:Bool) (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (aa:∀ w ∈ ws,b9 M pairs lanes w)
  (ab:sz ≤ f) (ae:e=Nat.ble (Nat.succ sz) f) :
  ∀ p l,
   ws=l.reverse++p ->
   (q4 M (2^pairs.length - 1) i f sz ls pz ws p l (Y l)).any (fun s=>m s.ls s.pz s.ws)=true ->
    y0 M (2^pairs.length - 1) i (Y ws) ls pz e m ws p l=true:=by
 have t:Nat.ble sz f=true:=Nat.ble_eq.mpr ab;intro p;induction p with
 | nil=>intro _ _ h;cases h
 | cons a post ih =>
  intro l y h;simp only [q4,List.any_append,Bool.or_eq_true] at h;change b3 _ (y0 M (2^pairs.length - 1) i (Y ws) ls pz e m ws post (a::l))=true;rw [c0,Bool.or_eq_true]
  rcases h with h1 | h2
  . left
    unfold z5 at h1
    cases hp':x1 ls a.tt (Nat.xor M a.tt)
    . simp only [hp',Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h1
    cases hg':Nat.beq (Nat.land (Nat.sub pz a.c) i) i
    . simp only [hp',hg',Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h1
    cases hf':p7 M (Nat.xor M a.tt) ws
    . simp only [hp',hg',hf',Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h1
    simp only [hp',hg',hf',Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j2,List.any_cons,List.any_nil,Bool.or_false,t,Bool.true_and,← ae,k8,Bool.or_eq_true] at h1;simp only [O,c4,i8,c0,k8]
    have n:Nat.beq (Nat.lor (a6 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have u:a ∈ ws:=y ▸ by simp
     have hwf_a:=aa a u;have ac:∀ r,pairs.length ≤ r->(a6 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [Nat.testBit_lor,j8,k7 hwf_a];have h1:ws.any (fun w=>(c9 false w).testBit r)=false:=by
       simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [k6 (aa w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have k:∀ (x:ℕ),Nat.lor (Nat.lor (a6 false l) (a6 false post)) a.a0=x ->
       (x=2^pairs.length - 1\/Nat.lor x a.s0=2^pairs.length - 1) ->
       Nat.lor (a6 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx v;apply Nat.eq_of_testBit_eq;intro r;rw [g3,Nat.testBit_two_pow_sub_one]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have q:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw [Nat.testBit_lor,Nat.testBit_two_pow_sub_one];simp [hr]
         . rw [← g3,v,Nat.testBit_two_pow_sub_one];simp [hr]
        rw [← hx] at q;have o:a6 false ws|||a.s1=((a6 false l|||a6 false post)|||a.a0)|||a.s0:=by
         rw [y,v7,K7,l6,← Hb hwf_a];apply Nat.eq_of_testBit_eq;intro j;simp only [Nat.testBit_lor,c9,c4]
         cases (a6 false l).testBit j <;> cases (a6 false post).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
        rw [o];exact q
      . simp only [hr,decide_false];exact ac r (Nat.le_of_not_lt hr)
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
      obtain ⟨h1',hn⟩:=Bool.and_eq_true_iff.mp hk;obtain ⟨h2',ad⟩:=Bool.and_eq_true_iff.mp h1';obtain ⟨ha,z⟩:=Bool.and_eq_true_iff.mp h2';simp only [ha,z,ad,hn,↓reduceIte]
  . right
    have a2:Y (a::l)=Nat.lor (Y l) a.s0:=by
     change a.s0|||Y l=Y l|||a.s0;exact Nat.or_comm _ _
    rw [← a2] at h2;exact ih (a::l) (by simpa [List.reverse_cons,List.append_assoc] using y) h2
theorem Gz {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (f e sz ls pz:ℕ)
  (o:ℕ->ℕ->List E->Bool) (ws:List E)
  (aj:(ws.map E.tt).Nodup) (ae:∀ w ∈ ws,b9 M pairs lanes w) (ai:Nat.succ sz=e) :
  (g8 M (2^pairs.length - 1) f true e sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=true ->
   D3 M (2^pairs.length - 1) f (Nat.shiftRight f 5) (Y ws) ls pz o ws (d6 ws)=true:=by
 have aa:Nat.ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 ≤ e;omega)
 have a2:Nat.ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have z:Nat.ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have ad:Nat.beq sz e=false:=by cases h:Nat.beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have ac:Nat.beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr ai;have ab:Nat.beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:Nat.beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have t:∀ (p:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (i4 M (2^pairs.length - 1) f true e sz ls pz ws a b a.s1 b.s1 (Nat.lor (V k) (V l)) (f8 k l i) i p).any (fun s=>o s.ls s.pz s.ws)=true ->
   g4 ls a.tt b.tt (if p then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true /\
   w3 M (2^pairs.length - 1) f pz o ws p a b k l i=true:=by
  intro p a b k l i q h;have n:b9 M pairs lanes a:=ae a (q ▸ by simp)
  have m:b9 M pairs lanes b:=ae b (q ▸ by simp)
  cases p <;> (
   unfold i4 at h;simp only [Bool.false_eq_true,↓reduceIte,aa,a2,z,ad,ac,ab,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,j5] at h
   first
   | (
    cases j:g4 ls a.tt b.tt (Nat.land a.tt b.tt)
    . simp only [j,Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h
    cases hgd:Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) f) f
    . simp only [j,hgd,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    cases hf:i9 (Nat.land a.tt b.tt) ws
    . simp only [j,hgd,hf,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    simp only [j,hgd,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j2,j3,Bool.or_eq_true] at h)
   | (
    cases j:g4 ls a.tt b.tt (Nat.lor a.tt b.tt)
    . simp only [j,Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h
    cases hgd:Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))) f) f
    . simp only [j,hgd,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    cases hf:j0 M (Nat.lor a.tt b.tt) ws
    . simp only [j,hgd,hf,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    simp only [j,hgd,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j2,j3,Bool.or_eq_true] at h)
   refine ⟨j,?_⟩;simp only [w3,Bool.false_eq_true,↓reduceIte];rw [O];apply g1 hgd;rw [O,O,O,O,O,c0,c0,c0,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true]
   rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=Bool.and_eq_true_iff.mp h1
     simp only [← j5] at hb;apply g1 hb;apply g1 hf;rw [O,O]
     (first | unfold f9 | unfold g0);simp only [O,i8,h9];exact hn
   . right;left
     obtain ⟨h1',h2'⟩:=Bool.and_eq_true_iff.mp h2;obtain ⟨h1'',v⟩:=Bool.and_eq_true_iff.mp h1';obtain ⟨ah,hb⟩:=Bool.and_eq_true_iff.mp h1'';obtain ⟨u,hn⟩:=Bool.and_eq_true_iff.mp h2'
     simp only [← j5] at hb;apply g1 hb;rw [O];apply g1 ah;rw [O,O];simp only [← j5] at v;apply g1 v
     first
     | (have hd:=v3 (2^pairs.length - 1) (e9 f false a b) a k l (d6 i);simp only [e9,Bool.false_eq_true,↓reduceIte,h9] at hd;rw [← hd] at u)
     | (have hd:=v3 (2^pairs.length - 1) (e9 f true a b) a k l (d6 i);simp only [e9,Bool.false_eq_true,↓reduceIte,h9] at hd;rw [← hd] at u)
     apply g1 u;apply g1 hf;(first | unfold f9 | unfold g0);simp only [O,i8,h9];exact hn
   . right;right;left
     obtain ⟨h1',h2'⟩:=Bool.and_eq_true_iff.mp h3;obtain ⟨h1'',v⟩:=Bool.and_eq_true_iff.mp h1';obtain ⟨ag,hb⟩:=Bool.and_eq_true_iff.mp h1'';obtain ⟨u,hn⟩:=Bool.and_eq_true_iff.mp h2'
     simp only [← j5] at hb;apply g1 hb;rw [O];apply g1 ag;rw [O,O];simp only [← j5] at v;apply g1 v
     first
     | (have hd:=v3 (2^pairs.length - 1) (e9 f false a b) b k l (d6 i);simp only [e9,Bool.false_eq_true,↓reduceIte,h9] at hd;rw [← hd] at u)
     | (have hd:=v3 (2^pairs.length - 1) (e9 f true a b) b k l (d6 i);simp only [e9,Bool.false_eq_true,↓reduceIte,h9] at hd;rw [← hd] at u)
     apply g1 u;apply g1 hf;(first | unfold f9 | unfold g0);simp only [O,i8,h9];exact hn
   . right;right;right
     obtain ⟨y,h2'⟩:=Bool.and_eq_true_iff.mp h4;obtain ⟨x,hn⟩:=Bool.and_eq_true_iff.mp h2'
     first
     | (
      have hc:=(E7 (e9 f false a b) a b k l i).symm;simp only [e9,Bool.false_eq_true,↓reduceIte] at hc;rw [← q] at hc;rw [← hc] at x
      have af:Nat.beq (Nat.lor (Y ws) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (T8 ae
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [h7,Nat.testBit_land,n.hlo,m.hlo,n1,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [h7,Nat.testBit_land,n.hhi,m.hhi,n0,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp x))
      apply g1 af)
     | (
      have hc:=(E7 (e9 f true a b) a b k l i).symm;simp only [e9,Bool.false_eq_true,↓reduceIte] at hc;rw [← q] at hc;rw [← hc] at x
      have af:Nat.beq (Nat.lor (Y ws) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (T8 ae
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g3,Nat.testBit_lor,n.hlo,m.hlo,n1,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g3,Nat.testBit_lor,n.hhi,m.hhi,n0,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp x))
      apply g1 af)
     rw [O];apply g1 x;rw [O];apply g1 y;apply g1 hf;rw [O];(first | unfold f9 | unfold g0);simp only [O,i8,h9];exact hn)
 unfold D3;exact J5 M (2^pairs.length - 1) f e sz ls pz o ws aj _ _
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=t false a b k l i q h;exact ⟨hp,by simpa only [w3,O,Bool.false_eq_true,↓reduceIte] using hd⟩)
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=t true a b k l i q h;exact ⟨hp,by simpa only [w3,O,↓reduceIte] using hd⟩)
theorem Gy (m q f e ls pz:ℕ) (n:ℕ->ℕ->List E->Bool) (ws:List E)
  (ac:(ws.map E.tt).Nodup) :
  (g8 m q f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   D2 m q f (Nat.shiftRight f 5) ls pz n ws (d6 ws)=true:=by
 have v:Nat.ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 ≤ e;omega)
 have u:Nat.ble e e=true:=Nat.ble_eq.mpr (le_refl _);have t:Nat.ble (Nat.succ e) e=false:=by cases h:Nat.ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have y:Nat.beq e e=true:=Nat.beq_eq.mpr rfl;have x:Nat.beq (Nat.succ e) e=false:=by cases h:Nat.beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (i4 m q f true e e ls pz ws a b a.s1 b.s1 (Nat.lor (V k) (V l)) (f8 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   g4 ls a.tt b.tt (if o then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true /\
   v9 m q f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold i4 at h;simp only [Bool.false_eq_true,↓reduceIte,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,j5] at h
   first
   | (
    cases j:g4 ls a.tt b.tt (Nat.land a.tt b.tt)
    . simp only [j,Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h
    cases hgd:Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) f) f
    . simp only [j,hgd,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    cases hf:i9 (Nat.land a.tt b.tt) ws
    . simp only [j,hgd,hf,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    simp only [j,hgd,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_nil,j2,j3,Bool.or_eq_true,Bool.or_false] at h)
   | (
    cases j:g4 ls a.tt b.tt (Nat.lor a.tt b.tt)
    . simp only [j,Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h
    cases hgd:Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))) f) f
    . simp only [j,hgd,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    cases hf:j0 m (Nat.lor a.tt b.tt) ws
    . simp only [j,hgd,hf,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    simp only [j,hgd,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_nil,j2,j3,Bool.or_eq_true,Bool.or_false] at h)
   refine ⟨j,?_⟩;simp only [v9,Bool.false_eq_true,↓reduceIte];rw [O];apply g1 hgd;rw [O,O,O,O,O,c0,c0,Bool.or_eq_true,Bool.or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     obtain ⟨h1',h2'⟩:=Bool.and_eq_true_iff.mp h1;obtain ⟨hb,z⟩:=Bool.and_eq_true_iff.mp h1';obtain ⟨a2,hn⟩:=Bool.and_eq_true_iff.mp h2';rw [O];simp only [← j5] at hb;apply g1 hb;rw [O];simp only [← j5] at z;rw [← c0] at z;apply g1 z
     first
     | (have hd:=F1 q (e9 f false a b) k l (d6 i);simp only [e9,Bool.false_eq_true,↓reduceIte,h9] at hd;rw [← hd] at a2)
     | (have hd:=F1 q (e9 f true a b) k l (d6 i);simp only [e9,Bool.false_eq_true,↓reduceIte,h9] at hd;rw [← hd] at a2)
     apply g1 a2;apply g1 hf;(first | unfold f9 | unfold g0);simp only [O,i8,h9];exact hn
   . right;left
     obtain ⟨ab,h2'⟩:=Bool.and_eq_true_iff.mp h2;obtain ⟨r,hn⟩:=Bool.and_eq_true_iff.mp h2'
     first
     | (have hc:=(v5 (e9 f false a b) a k l i).symm;simp only [e9,Bool.false_eq_true,↓reduceIte] at hc;rw [← hc] at r)
     | (have hc:=(v5 (e9 f true a b) a k l i).symm;simp only [e9,Bool.false_eq_true,↓reduceIte] at hc;rw [← hc] at r)
     apply g1 r;rw [O];apply g1 ab;apply g1 hf;rw [O]
     (first | unfold f9 | unfold g0);simp only [O,i8,h9];exact hn
   . right;right
     obtain ⟨aa,h2'⟩:=Bool.and_eq_true_iff.mp h3;obtain ⟨r,hn⟩:=Bool.and_eq_true_iff.mp h2'
     first
     | (have hc:=(v5 (e9 f false a b) b k l i).symm;simp only [e9,Bool.false_eq_true,↓reduceIte] at hc;rw [← hc] at r)
     | (have hc:=(v5 (e9 f true a b) b k l i).symm;simp only [e9,Bool.false_eq_true,↓reduceIte] at hc;rw [← hc] at r)
     apply g1 r;rw [O];apply g1 aa;apply g1 hf;rw [O]
     (first | unfold f9 | unfold g0);simp only [O,i8,h9];exact hn)
 unfold D2;exact J5 m q f e e ls pz n ws ac _ _
  (fun a b k l i hws h=>by
   have ⟨hp,hd⟩:=p false a b k l i hws h;exact ⟨hp,by simpa only [v9,O,Bool.false_eq_true,↓reduceIte] using hd⟩)
  (fun a b k l i hws h=>by
   have ⟨hp,hd⟩:=p true a b k l i hws h;exact ⟨hp,by simpa only [v9,O,↓reduceIte] using hd⟩)
theorem Ha (k q f e sz ls pz:ℕ) (l:ℕ->ℕ->List E->Bool) (ws:List E)
  (aa:(ws.map E.tt).Nodup) (hsz:Nat.succ sz < e) :
  (g8 k q f true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   D4 k q f (Nat.shiftRight f 5) ls pz (Nat.beq (Nat.succ (Nat.succ sz)) e) l ws (d6 ws)=true:=by
 have v:Nat.ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 ≤ e;omega)
 have u:Nat.ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have t:Nat.ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have y:Nat.beq sz e=false:=by cases h:Nat.beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:Nat.beq (Nat.succ sz) e=false:=by cases h:Nat.beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (m:Bool) a b n o j,
   ws=n.reverse++a::(o.reverse++b::j) ->
   (i4 k q f true e sz ls pz ws a b a.s1 b.s1 (Nat.lor (V n) (V o)) (f8 n o j) j m).any (fun s=>l s.ls s.pz s.ws)=true ->
   g4 ls a.tt b.tt (if m then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true /\
   w4 k q f e sz pz l ws m a b n o j=true:=by
  intro m a b n o j _ h
  cases m <;> (
   unfold i4 at h;simp only [Bool.false_eq_true,↓reduceIte,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,j5] at h
   first
   | (
    cases i:g4 ls a.tt b.tt (Nat.land a.tt b.tt)
    . simp only [i,Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h
    cases hgd:Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc))) f) f
    . simp only [i,hgd,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    cases hf:i9 (Nat.land a.tt b.tt) ws
    . simp only [i,hgd,hf,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    simp only [i,hgd,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j2,j3,Bool.or_eq_true] at h)
   | (
    cases i:g4 ls a.tt b.tt (Nat.lor a.tt b.tt)
    . simp only [i,Bool.not_false,↓reduceIte,List.any_nil,Bool.false_eq_true] at h
    cases hgd:Nat.beq (Nat.land (Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))) f) f
    . simp only [i,hgd,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    cases hf:j0 k (Nat.lor a.tt b.tt) ws
    . simp only [i,hgd,hf,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.any_nil] at h
    simp only [i,hgd,hf,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append,j2,j3,Bool.or_eq_true] at h)
   refine ⟨i,?_⟩;simp only [w4,Bool.false_eq_true,↓reduceIte];rw [O];apply g1 hgd;rw [O,O,O,O,c0,c0,c0,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true]
   rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=Bool.and_eq_true_iff.mp h1
     simp only [← j5] at hb;apply g1 hb;apply g1 hf;rw [O,O]
     (first | unfold f9 | unfold g0);simp only [O,i8,h9];exact hn
   . right;left;obtain ⟨h1',hn⟩:=Bool.and_eq_true_iff.mp h2;obtain ⟨a2,hb⟩:=Bool.and_eq_true_iff.mp h1'
     simp only [← j5] at hb;apply g1 hb;rw [O];apply g1 a2;apply g1 hf;rw [O,O]
     (first | unfold f9 | unfold g0);simp only [O,i8,h9];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=Bool.and_eq_true_iff.mp h3;obtain ⟨z,hb⟩:=Bool.and_eq_true_iff.mp h1'
     simp only [← j5] at hb;apply g1 hb;rw [O];apply g1 z;apply g1 hf;rw [O,O]
     (first | unfold f9 | unfold g0);simp only [O,i8,h9];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=Bool.and_eq_true_iff.mp h4
     rw [O];apply g1 r;apply g1 hf;rw [O,O]
     (first | unfold f9 | unfold g0);simp only [O,i8,h9]
     cases hc:Nat.beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,Bool.false_eq_true,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨ab,hn⟩:=Bool.and_eq_true_iff.mp h2';exact g1 ab hn)
 unfold D4;exact J5 k q f e sz ls pz l ws aa _ _
  (fun a b n o j hws h=>by
   have ⟨hp,hd⟩:=p false a b n o j hws h;exact ⟨hp,by simpa only [w4,O,Bool.false_eq_true,↓reduceIte] using hd⟩)
  (fun a b n o j hws h=>by
   have ⟨hp,hd⟩:=p true a b n o j hws h;exact ⟨hp,by simpa only [w4,O,↓reduceIte] using hd⟩)
theorem Gv {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (i k:ℕ) (nb:Bool) (e:g7)
  (m:(e.ws.map E.tt).Nodup) (l:∀ w ∈ e.ws,b9 M pairs lanes w)
  (o:e.ws.length ≤ k+4) :
  (q1 target e.ws||(i0 M (2^pairs.length - 1) (f6 lanes.length) (k+2) (nb,e)).any
   (fun q=>i1 M target i (2^pairs.length - 1) (f6 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   i1 M target i (2^pairs.length - 1) (f6 lanes.length) (k+3) nb e.ls e.pz e.ws=true:=by
 have j:Nat.ble (f4 e.ws) (Nat.succ (Nat.succ (k+2)))=true:=by
  rw [r5];exact Nat.ble_eq.mpr o
 cases nb
 . unfold i1 i0
   simp only [Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,F3];unfold G4;simp only [O,c0,c4,G6,k8,j,↓reduceIte,Bool.or_eq_true];intro h
   rcases h with hg | f
   . exact Or.inl hg
   . right
     cases hc:Nat.beq (a6 false e.ws) (2^pairs.length - 1)
     . simp [hc] at f
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at f ⊢
       cases hsz:Nat.beq (f4 e.ws) (Nat.succ (Nat.succ (k+2)))
       . simp only [hsz,↓reduceIte,Bool.false_eq_true]
         have t:f4 e.ws ≤ Nat.succ (k+2):=by
          rw [r5] at hsz ⊢;have hne:e.ws.length≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at hsz;cases hsz
          omega
         rw [T9 M (2^pairs.length - 1) (f6 lanes.length) (Nat.succ (k+2)) (f4 e.ws) e.ls e.pz _ e.ws t];exact f
       . simp only [hsz,↓reduceIte]
         rw [Nat.beq_eq.mp hsz] at f;rw [F4 M (2^pairs.length - 1) (f6 lanes.length) (Nat.succ (k+2)) e.ls e.pz _ e.ws];exact f
 . unfold i1 i0
   simp only [↓reduceIte,Bool.not_true,Bool.false_or,F3];unfold G7;simp only [O,c0,c4,G6,V6,k8,j,↓reduceIte,Bool.or_eq_true];intro h
   rcases h with hg | f
   . exact Or.inl hg
   . right
     cases hszT:Nat.beq (f4 e.ws) (Nat.succ (Nat.succ (k+2)))
     . simp only [hszT,↓reduceIte,Bool.false_eq_true,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true] at f ⊢
       have n:f4 e.ws≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at hszT;cases hszT
       rw [r5] at n
       cases hsz0:Nat.beq (f4 e.ws) (Nat.succ (k+2))
       . simp only [hsz0,↓reduceIte,Bool.false_eq_true]
         have hne0:e.ws.length≠k+3:=fun he=>by rw [r5,Nat.beq_eq.mpr he] at hsz0;cases hsz0
         cases hsz1:Nat.beq (Nat.succ (f4 e.ws)) (Nat.succ (k+2))
         . simp only [hsz1,↓reduceIte,Bool.false_eq_true,Bool.or_eq_true]
           have hne1:Nat.succ e.ws.length≠k+3:=fun he=>by rw [r5,Nat.beq_eq.mpr he] at hsz1;cases hsz1
           have s:Nat.succ (f4 e.ws) < Nat.succ (k+2):=by rw [r5];omega
           rcases f with hb | hu
           . left;exact Ha M (2^pairs.length - 1) (f6 lanes.length) (Nat.succ (k+2)) (f4 e.ws) e.ls e.pz _ e.ws m s hb
           . right;rw [← k8];exact J6 (f6 lanes.length) (Nat.succ (k+2)) (f4 e.ws) e.ls e.pz true _ e.ws l (by rw [r5];omega) (Nat.ble_eq.mpr (by rw [r5];omega)).symm e.ws [] rfl hu
         . simp only [hsz1,↓reduceIte,Bool.or_eq_true]
           have p:Nat.succ (f4 e.ws)=Nat.succ (k+2):=Nat.beq_eq.mp hsz1
           rcases f with hb | hu
           . left;rw [← k8];exact Gz (f6 lanes.length) (Nat.succ (k+2)) (f4 e.ws) e.ls e.pz _ e.ws m l p hb
           . right;rw [← k8];exact J6 (f6 lanes.length) (Nat.succ (k+2)) (f4 e.ws) e.ls e.pz true _ e.ws l (by rw [r5];omega) (Nat.ble_eq.mpr (by rw [r5];omega)).symm e.ws [] rfl hu
       . simp only [hsz0,↓reduceIte,Bool.or_eq_true]
         have r:f4 e.ws=Nat.succ (k+2):=Nat.beq_eq.mp hsz0
         rcases f with hb | hu
         . left;rw [r] at hb;exact Gy M (2^pairs.length - 1) (f6 lanes.length) (Nat.succ (k+2)) e.ls e.pz _ e.ws m hb
         . right
           have u:false=Nat.ble (Nat.succ (f4 e.ws)) (Nat.succ (k+2)):=by
            cases hb2:Nat.ble (Nat.succ (f4 e.ws)) (Nat.succ (k+2))
            . rfl
            . have:=Nat.ble_eq.mp hb2;omega
           rw [← k8];exact J6 (f6 lanes.length) (Nat.succ (k+2)) (f4 e.ws) e.ls e.pz false _ e.ws l (by omega) u e.ws [] rfl hu
     . simp only [hszT,↓reduceIte] at f ⊢
       cases hc:Nat.beq (a6 false e.ws) (2^pairs.length - 1)
       . simp [hc] at f
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,Bool.false_eq_true] at f ⊢
         rw [Nat.beq_eq.mp hszT] at f;rw [F4 M (2^pairs.length - 1) (f6 lanes.length) (Nat.succ (k+2)) e.ls e.pz _ e.ws];exact f
lemma Ki {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (ay:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ i6 (d7 p.1) (e8 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (cj:(ws.map E.tt).Nodup) (ce:∀ w ∈ ws,b9 M pairs lanes w)
  (bm:n5 avM_fn lanes (k+3) nb.toNat pz ws)
  (bb:k9 (d7 M) (e8 M) target nb.toNat ls zs (ws.map E.tt).toFinset)
  (bk:zs.length ≤ k+3) (dm:ws.map E.tt≠[target]) :
  ∃ (c:g7) (nb':Bool),
   (if !nb||Nat.beq ws.length (k+4) then
     a6 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ g8 M (2^pairs.length - 1) (f6 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ g8 M (2^pairs.length - 1) (f6 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ q4 M (2^pairs.length - 1) (f6 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length ≤ k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b9 M pairs lanes w) /\
    n5 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    k9 (d7 M) (e8 M) target nb'.toNat c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=l8 bb
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=E9 cj bb;exact absurd (by simp [hx]) dm
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=f6 lanes.length
  have ba:∀ l < lanes.length,32 ≤ a4 pz l :=
   (v4 lanes.length pz bm.1).mp (B8 ay cj ce bm htr bk)
  have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at bk;omega
  have aj:∀ (cx:ℕ) (rest:Finset ℕ) (htl_tr:g9 (d7 M) (e8 M) target cx zs' (insert z rest))
    (bz c1:Bool) (de cpz:ℕ) (cws:List E),
    (cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
    (cws.map E.tt).toFinset=insert z rest ->
    (bz=true->cws.length=k+3)->(c1=true->cws.length=k+2) ->
    ⟨de,cpz,cws⟩ ∈ x0 m60 bz c1 de cpz cws:=by
   intro cx rest htl_tr bz c1 de cpz cws hnc n al hT hS;unfold x0;cases bz
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases c1
     . simp
     . have hd:=J4 hp hnc n (al ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=x5 hp hnc n (al ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases bb with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,cw,rfl,hz⟩,bd,b1,hs,rfl⟩,y⟩ |
            ⟨dj,⟨A,rest,⟨a_tt,rfl,hz⟩,bd,b1,hs,rfl⟩,y⟩⟩
  . have htl_tr:=l8 y
    have bp:z ∉ rest:=fun hm=>b1 (hs ▸ Finset.mem_union_right _ hm);have htr_card:=l9 htl_tr;rw [Finset.card_insert_of_notMem bp] at htr_card;have bf:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have cv:b_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,bu,rfl⟩:=List.mem_map.mp bf;obtain ⟨wb,bt,rfl⟩:=List.mem_map.mp cv;have cy:wa≠wb:=fun he=>cw (congrArg E.tt he);have go:∀ {d:Bool} {nu_out:ℕ} {a b:E} {l0 l1 post:List E},
      nu_out ≤ nb.toNat ->
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map E.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ d7 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      k9 (d7 M) (e8 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->a6 d cws=m60) ->
      ∃ c ∈ g8 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length ≤ k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b9 M pairs lanes w) /\
        n5 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        k9 (d7 M) (e8 M) target nu_out c.ls zs' (c.ws.map E.tt).toFinset:=by
     intro d nu_out a b l0 l1 post ct bj cm hz' cb ak cu;have htl_tr_out:=l8 ak
     let r:=l0++l1++post
     have q:ws.Perm (a::b::r):=by
      rw [bj];have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle;have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have am:((a::b::r).map E.tt).Nodup:=(q.map E.tt).nodup_iff.mp cj;have ax:a.tt ∉ r.map E.tt:=fun hm=>(List.nodup_cons.mp am).1 (List.mem_cons_of_mem _ hm);have bs:b.tt ∉ r.map E.tt:=(List.nodup_cons.mp (List.nodup_cons.mp am).2).1
     have aq:(r.map E.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp am).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp am).1 (by simp [he])
     have cq:ws.length=r.length+2:=by simpa using q.length_eq
     have aa:b9 M pairs lanes a:=ce a (q.mem_iff.mpr (by simp))
     have ap:b9 M pairs lanes b:=ce b (q.mem_iff.mpr (by simp))
     have ao:∀ w ∈ r,b9 M pairs lanes w:=fun w hw=>ce w (q.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz';have cf:p7 M z ws=true :=
      U1 hz_props.2.1 hz_props.2.2 (fun hm=>b1 (List.mem_toFinset.mpr hm))
     have cs:g4 ls a.tt b.tt z=true:=Op ls a.tt b.tt z cb;have d1:∃ isOr:Bool,z=if isOr then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz_props
      rcases hz_props.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨isOr,ah⟩:=d1
     let zlo:=if isOr then a.lo|||b.lo else a.lo&&&b.lo
     let zhi:=if isOr then a.hi|||b.hi else a.hi&&&b.hi
     let zs1:=zlo^^^zhi
     let zs0:=zlo&&&zs1
     let za:=if isOr then a.a&&&b.a else a.a|||b.a
     let zb:=if isOr then a.b|||b.b else a.b&&&b.b
     let zc:=za|||zb
     let za0:=zs1^^^zs0
     let znc:=l5 lanes.length^^^zc
     let nw:E:=⟨z,zlo,zhi,zs0,zs1,za0,za,zb,zc,znc⟩
     have ad:b9 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at ah zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst ah;exact Os aa ap
      . subst ah;exact Pz aa ap
     have ai:∀ v,v ∈ r.map E.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v;have br:(ws.map E.tt).toFinset=insert a.tt (insert b.tt (r.map E.tt).toFinset):=by
       ext x;simp [(q.map E.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map E.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
       rw [← br,← cm]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he;constructor
      . intro hv
        have h1:v≠a.tt:=fun h=>ax (h ▸ hv);have h2:v≠b.tt:=fun h=>bs (h ▸ hv)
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
     let ag:Bool:=decide (b.tt ∈ rest)
     let pz0:=(pz+(a.c&&&b.c)) - nw.c
     have hli:=Ez (nw:=nw) isOr aa ap ah rfl hz' q (Ga bm ct) ba e ag;have hstep_inv:=hli.1;have hpz0_lt:=hli.2.1;have bo:∃ cws cpz,
       cws=(match e,ag with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match e,ag with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,b9 M pairs lanes w) /\
       (cws.map E.tt).toFinset=insert z rest/\cws.length ≤ k+3:=by
      have an:z ∉ r.map E.tt:=fun hm=>bp (ai z |>.mp hm).1;have bg:z≠a.tt:=fun he=>b1 (cm ▸ by simp [he])
      have cg:z≠b.tt:=fun he=>b1 (cm ▸ by simp [he])
      cases hka:e <;> cases hkb:ag
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        have hb':b.tt ∉ rest:=by simpa [ag] using hkb
        have m:((nw::r).map E.tt).Nodup:=List.nodup_cons.mpr ⟨an,aq⟩;have ac:((nw::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ai,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have f:(nw::r).length ≤ k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup m,ac,Finset.card_insert_of_notMem bp];omega
        exact ⟨nw::r,pz0,rfl,rfl,m,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact ad;exact ao w hw,ac,f⟩
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        have hb':b.tt ∈ rest:=by simpa [ag] using hkb
        have m:((nw::b::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,cg,an],List.nodup_cons.mpr ⟨bs,aq⟩⟩
        have ac:((nw::b::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ai,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have f:(nw::b::r).length ≤ k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup m,ac,Finset.card_insert_of_notMem bp];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,m,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact ad;rcases List.mem_cons.mp hw with rfl | hw;exact ap;exact ao w hw,ac,f⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        have hb':b.tt ∉ rest:=by simpa [ag] using hkb
        have m:((nw::a::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,bg,an],List.nodup_cons.mpr ⟨ax,aq⟩⟩
        have ac:((nw::a::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ai,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have f:(nw::a::r).length ≤ k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup m,ac,Finset.card_insert_of_notMem bp];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,m,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact ad;rcases List.mem_cons.mp hw with rfl | hw;exact aa;exact ao w hw,ac,f⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        have hb':b.tt ∈ rest:=by simpa [ag] using hkb
        have m:((nw::a::b::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,bg,cg,an],List.nodup_cons.mpr ⟨by simp [hab',ax],List.nodup_cons.mpr ⟨bs,aq⟩⟩⟩
        have ac:((nw::a::b::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ai,nw]
         constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . by_cases h2:v=b.tt
             . exact Or.inr (Or.inr (Or.inl h2))
             . exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
        have f:(nw::a::b::r).length ≤ k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup m,ac,Finset.card_insert_of_notMem bp];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,m,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact ad;rcases List.mem_cons.mp hw with rfl | hw;exact aa;rcases List.mem_cons.mp hw with rfl | hw;exact ap;exact ao w hw,ac,f⟩
     obtain ⟨cws,cpz,ae,a2,hnc,n,al,f⟩:=bo;have hstep_inv':n5 avM_fn lanes (k+2) nu_out cpz cws:=by rw [ae,a2];exact hstep_inv
     have o:cpz&&&gd=gd:=B8 ay hnc n hstep_inv' (al ▸ htl_tr_out) hle';have b0:pz0&&&gd=gd:=by
      rw [v4 lanes.length pz0 hpz0_lt];intro l hl;have h32c:=(v4 lanes.length cpz hstep_inv'.1).mp o l hl;have hsub_le:a4 cpz l ≤ a4 pz0 l:=by
       rw [a2];have hac_bl:=m9 aa;have hbc_bl:=m9 ap;have dc:∀ j < lanes.length,31 ≤ a4 pz0 j:=by
        intro j hj;have hq:a4 pz0 j+a4 nw.c j=a4 pz j+a4 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=ba j hj
        have:=(m9 ad).2 j hj |>.1
        omega
       cases e <;> cases ag
       . exact le_refl _
       . rw [(j7 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=dc j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(j7 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=dc j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=j7 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=dc j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=j7 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=dc j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have co:a6 d cws=m60:=cu cws hnc n al;have af:Nat.lor (Nat.lor (Nat.lor 0 (a6 d l0)) (a6 d l1)) (a6 d post)=a6 d r:=by
      simp [r,v7,Nat.or_assoc]
     have cz:⟨z,cpz,cws⟩ ∈ i4 M m60 gd d (k+3) ws.length ls pz ws a b (c9 d a) (c9 d b)
       (Nat.lor (Nat.lor 0 (a6 d l0)) (a6 d l1)) r post isOr:=by
      unfold i4;have hpor':g4 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at ah ⊢ <;> simpa [h7,g3,← ah] using cs
      have hfr':(if isOr then j0 M z ws else i9 z ws)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
       . exact Fe cf
       . exact Fm cf
      have da:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(ay p hp).2.1 (by rw [h0,Nat.and_zero])
      have ca:(if isOr then Nat.sub pz (Nat.lor (Nat.land a.b b.nc) (Nat.land b.b a.nc))
        else Nat.sub pz (Nat.lor (Nat.land a.a b.nc) (Nat.land b.a a.nc)))=pz0:=by
       have h1:=Kf da aa ap bm.1 ba (fun l hl=>(bm.2 l hl).1) isOr;simpa [pz0,nw,zc,za,zb] using h1
      have bn:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr b0;simp only [hpor',ca,bn,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      have au:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a6 d l0)) (a6 d l1)) (a6 d post)) (if d then zs1 else zs0) =
        c9 d nw|||a6 d r:=by
       rw [af,g3,Nat.or_comm];cases d <;> rfl
      have be:(⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
        if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
        if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
        Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
        Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
        Nat.xor (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)) (Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))),
        if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
        if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
        Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b),
        Nat.xor (Nat.shiftRight gd 5) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))⟩:E)=nw:=by
       have dg:gd>>>5=l5 lanes.length:=Gb lanes.length
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at ah ⊢ <;> simp [nw,ah,zlo,zhi,zs1,zs0,za0,za,zb,zc,znc,dg,h7,g3,p0]
      have d2:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       cases isOr <;> simp [ah]
      have c2:Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
        (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))=nw.s0:=by
       cases isOr <;> rfl
      have c3:Nat.xor (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))
        (Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)))=nw.a0:=by
       cases isOr <;> rfl
      have bx:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a6 d l0)) (a6 d l1)) (a6 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        c9 d nw|||a6 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,h7,g3,p0] using au
      rw [be,d2,bx,af,c3,c2];simp only [hfr',Bool.not_true,Bool.false_eq_true,↓reduceIte,List.mem_append]
      cases hka:e <;> cases hkb:ag <;> simp only [hka,hkb] at ae a2
      . subst ae;subst a2
        left;left;left;have ab:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k+3;simp at f;omega)
        have u:Nat.beq (c9 d nw|||a6 d r) m60=true:=by simpa [Nat.beq_eq,l6] using co
        have df:(!(d&&Nat.beq ws.length (k+3))||(Nat.beq (Nat.lor (a6 d r) nw.s0) m60||Nat.beq (Nat.lor (a6 d r) nw.a0) m60))=true:=by
         cases hcd:d&&Nat.beq ws.length (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,ch⟩:=Bool.and_eq_true_iff.mp hcd;have hlen0':=Nat.beq_eq.mp ch;exact Go hp hnc n (al ▸ htl_tr_out) hle' (by simp;omega)
        simp only [ab,u,df,Bool.and_self,↓reduceIte];exact aj nu_out rest htl_tr_out false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc n al (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst ae;subst a2
        left;right;have ab:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have ar:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:Nat.beq (Nat.lor (c9 d nw|||a6 d r) (c9 d b)) m60=true:=by
         rw [Nat.beq_eq,g3,← co,l6,l6];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (c9 d nw).testBit i <;> cases (a6 d r).testBit i <;> cases (c9 d b).testBit i <;> rfl
        have ck:(!(d&&Nat.beq (Nat.succ ws.length) (k+3))||t1 m60 (a6 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases hcd:d&&Nat.beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,b2⟩:=Bool.and_eq_true_iff.mp hcd;have hlen1':=Nat.beq_eq.mp b2;exact T7 hp hnc n (al ▸ htl_tr_out) hle' (by simp;omega)
        simp only [ab,ar,u,ck,Bool.or_true,Bool.and_self,↓reduceIte];exact aj nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc n al
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst ae;subst a2
        left;left;right;have ab:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have ar:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:Nat.beq (Nat.lor (c9 d nw|||a6 d r) (c9 d a)) m60=true:=by
         rw [Nat.beq_eq,g3,← co,l6,l6];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (c9 d nw).testBit i <;> cases (a6 d r).testBit i <;> cases (c9 d a).testBit i <;> rfl
        have ck:(!(d&&Nat.beq (Nat.succ ws.length) (k+3))||t1 m60 (a6 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases hcd:d&&Nat.beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,b2⟩:=Bool.and_eq_true_iff.mp hcd;have hlen1':=Nat.beq_eq.mp b2;exact T7 hp hnc n (al ▸ htl_tr_out) hle' (by simp;omega)
        simp only [ab,ar,u,ck,Bool.or_true,Bool.and_self,↓reduceIte];exact aj nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc n al
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst ae;subst a2
        right;have ab:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have ar:Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr o;simp only [ab,ar,Bool.and_self,↓reduceIte]
        exact aj nu_out rest htl_tr_out (d&&Nat.beq (Nat.succ ws.length) (k+3)) (d&&Nat.beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc n al
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
     have bw:⟨z,cpz,cws⟩ ∈ g8 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have cl:⟨z,cpz,cws⟩ ∈ g8 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Fo l0 [] 0 l1 post ⟨z,cpz,cws⟩;have dh:f8 (l0.reverse++[]) l1.reverse post=r:=by simp [f8,r]
       rw [dh]
       cases isOr
       . exact Or.inl cz
       . exact Or.inr cz
      rwa [← bj] at cl
     exact ⟨⟨z,cpz,cws⟩,bw,zs',hle',hnc,n,hstep_inv',al ▸ ak⟩
    have az:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases bd with h0 | hm | dd
     . exact Or.inl h0
     . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
       rcases hm with h | h
       . exact Or.inr (Or.inl h)
       . exact Or.inr (Or.inr (Or.inl h))
     . exact Or.inr (Or.inr (Or.inr dd))
    by_cases aw:(!nb||Nat.beq ws.length (k+4))=true
    . have bi:a6 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp aw with cn | bc
       . cases nb with
         | false=>exact J8 hp ce htr
         | true=>simp at cn
       . exact x5 hp cj ce htr bk (Nat.beq_eq.mp bc)
      have t:k9 (d7 M) (e8 M) target 0 z zs' (insert z rest):=by
       rcases Bool.or_eq_true_iff.mp aw with cn | bc
       . cases nb with
         | false=>simpa using y
         | true=>simp at cn
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp bc
         have hwr:ws.length ≤ rest.card+2:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup cj,hs];have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest;have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have d3:(insert z rest).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem bp];omega
         exact Fh y d3
      have av:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->a6 false cws=m60:=fun cws _ n al =>
       J8 hp n (al ▸ l8 t)
      obtain ⟨l0,l1,post,bj | bj⟩:=V7 bu bt cy
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) bj hs hz az t av
        exact ⟨c,false,by simp [aw,bi,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) bj (by rw [hs,Finset.pair_comm]) (V4 M wa.tt wb.tt ▸ hz) (by tauto) t av
        exact ⟨c,false,by simp [aw,bi,hc,m60,gd],rest_ex⟩
    . have dk:nb=true:=by
       cases nb with
       | false=>simp at aw
       | true=>rfl
      subst dk;have bh:Nat.beq ws.length (k+4)=false:=by
       cases hb:Nat.beq ws.length (k+4)
       . rfl
       . exfalso;exact aw (by simp [hb])
      obtain ⟨l0,l1,post,bj | bj⟩:=V7 bu bt cy
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) bj hs hz az y (fun _ _ n al=>y7 hp n (al ▸ htl_tr))
        exact ⟨c,true,by simp [bh,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) bj (by rw [hs,Finset.pair_comm]) (V4 M wa.tt wb.tt ▸ hz) (by tauto) y (fun _ _ n al=>y7 hp n (al ▸ htl_tr))
        exact ⟨c,true,by simp [bh,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at dj
    | true =>
     have t:k9 (d7 M) (e8 M) target 0 z zs' (insert z rest):=by simpa using y
     have htl_tr0:=l8 t;have bp:z ∉ rest:=fun hm=>b1 (hs ▸ Finset.mem_union_right _ hm);have htr_card:=l9 htl_tr0;rw [Finset.card_insert_of_notMem bp] at htr_card
     have bf:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,ci,rfl⟩:=List.mem_map.mp bf;have hz_props:=Finset.mem_filter.mp hz;have bl:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1;have cp:ws.length ≤ k+3:=by
      rw [← List.length_map E.tt,← List.toFinset_card_of_nodup cj,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have cf:p7 M z ws=true :=
      U1 hz_props.2.1 hz_props.2.2 (fun hm=>b1 (List.mem_toFinset.mpr hm))
     have cr:x1 ls a.tt z=true:=Oa ls a.tt z (by
      rcases bd with h0 | hm | dd
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr dd))
     obtain ⟨l0,post,bj⟩:=List.append_of_mem ci
     let r:=l0++post
     have q:ws.Perm (a::r):=by rw [bj];exact List.perm_middle
     have bv:((a::r).map E.tt).Nodup:=(q.map E.tt).nodup_iff.mp cj;have ax:a.tt ∉ r.map E.tt:=(List.nodup_cons.mp bv).1;have aq:(r.map E.tt).Nodup:=(List.nodup_cons.mp bv).2;have cq:ws.length=r.length+1:=by simpa using q.length_eq
     have aa:b9 M pairs lanes a:=ce a ci;have ao:∀ w ∈ r,b9 M pairs lanes w:=fun w hw=>ce w (q.mem_iff.mpr (by simp [hw]))
     let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have ad:b9 M pairs lanes nw:=by
      subst bl;exact Ot (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(ay p h).1) aa
     have ai:∀ v,v ∈ r.map E.tt<->v ∈ rest/\v≠a.tt:=by
      intro v;have br:(ws.map E.tt).toFinset=insert a.tt (r.map E.tt).toFinset:=by
       ext x;simp [(q.map E.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map E.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← br,← hs]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he;constructor
      . intro hv;have db:v≠a.tt:=fun h=>ax (h ▸ hv)
        rcases he.mp (Or.inr hv) with h1 | hr
        . exact absurd h1 db
        . exact ⟨hr,db⟩
      . rintro ⟨hv,db⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        . exact absurd h1 db
        . exact hr
     let e:Bool:=decide (a.tt ∈ rest)
     have hli:=Ff (nw:=nw) (fun p h=>(ay p h).1) aa bl rfl hz q bm ba e;have hstep_inv:=hli.1;have hpz0_lt:=hli.2.1;have an:z ∉ r.map E.tt:=fun hm=>bp (ai z |>.mp hm).1;have bg:z≠a.tt:=fun he=>b1 (hs ▸ by simp [he])
     let cws:=if e then nw::a::r else nw::r
     let cpz:=if e then (pz - a.c) - a.c else pz - a.c
     have m:(cws.map E.tt).Nodup:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . exact List.nodup_cons.mpr ⟨an,aq⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,bg,an],List.nodup_cons.mpr ⟨ax,aq⟩⟩
     have n:∀ w ∈ cws,b9 M pairs lanes w:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact ad;exact ao w hw
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact ad;rcases List.mem_cons.mp hw with rfl | hw;exact aa;exact ao w hw
     have al:(cws.map E.tt).toFinset=insert z rest:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ai,nw]
        constructor
        . rintro (rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr hv
        . rintro (rfl | hv);exact Or.inl rfl;exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ai,nw]
        constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
        . rintro (rfl | hv);exact Or.inl rfl
          by_cases h1:v=a.tt
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr ⟨hv,h1⟩)
     have f:cws.length ≤ k+3:=by
      rw [← List.length_map E.tt,← List.toFinset_card_of_nodup m,al,Finset.card_insert_of_notMem bp];omega
     have o:cpz&&&gd=gd:=B8 ay m n hstep_inv (al ▸ htl_tr0) hle';have b0:(pz - a.c)&&&gd=gd:=by
      rw [v4 lanes.length (pz - a.c) hpz0_lt];intro l hl;have h32c:=(v4 lanes.length cpz hstep_inv.1).mp o l hl
      cases hka:e <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=m9 aa
        have hsa:=j7 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=ba j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have bq:a6 false cws=m60:=J8 hp n (al ▸ htl_tr0);have af:Nat.lor (Nat.lor 0 (a6 false l0)) (a6 false post)=a6 false r:=by
      simp [r,v7]
     have dl:⟨z,cpz,cws⟩ ∈ z5 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (a6 false l0)) r post:=by
      unfold z5;have hpor':x1 ls a.tt (Nat.xor M a.tt)=true:=by simpa [p0,← bl] using cr
      have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr b0;have hfr':p7 M (Nat.xor M a.tt) ws=true:=by simpa [p0,← bl] using cf
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append];have be:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:E)=nw:=by
       simp [nw,bl,p0]
      have au:Nat.lor (Nat.lor (Nat.lor 0 (a6 false l0)) (a6 false post)) a.a0 =
        c9 false nw|||a6 false r:=by
       rw [af,g3,Nat.or_comm];rfl
      rw [be,au,show Nat.xor M a.tt=z from bl.symm]
      cases hka:e <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at m n al f o bq ⊢
      . left
        have ab:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr cp;have u:Nat.beq (c9 false nw|||a6 false r) m60=true:=by simpa [Nat.beq_eq,l6] using bq
        simp [ab,u]
      . right
        have ab:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have ar:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:Nat.beq (Nat.lor (c9 false nw|||a6 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,g3,← bq,l6,l6];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor];change ((c9 false nw).testBit i||(a6 false r).testBit i||(c9 false a).testBit i) =
             ((c9 false nw).testBit i||((c9 false a).testBit i||(a6 false r).testBit i))
         cases (c9 false nw).testBit i <;> cases (a6 false r).testBit i <;> cases (c9 false a).testBit i <;> rfl
        simp only [ab,ar,u,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have cd:⟨z,cpz,cws⟩ ∈ q4 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have cl:⟨z,cpz,cws⟩ ∈ q4 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply Gt l0 [] 0 post ⟨z,cpz,cws⟩;simpa [r] using dl
      rwa [← bj] at cl
     have cc:Nat.beq ws.length (k+4)=false:=by
      cases hb:Nat.beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [cc,cd,m60,gd],zs',hle',m,n,hstep_inv,al ▸ t⟩
theorem T4 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ i6 (d7 p.1) (e8 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,b9 M pairs lanes w) ->
   n5 avM_fn lanes k nb.toNat pz ws ->
   k9 (d7 M) (e8 M) target nb.toNat ls zs (ws.map E.tt).toFinset ->
   zs.length ≤ k ->
   i1 M target (M^^^target) (2^pairs.length - 1) (f6 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws h _ _ e f;have a2:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst a2;obtain ⟨x,rfl,hx⟩:=E9 h e
  cases nb <;> simp [i1,q9,x2,V2,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws h _ _ e f
   cases nb
   . unfold i1 q9;simp only [x2,Bool.false_eq_true,↓reduceIte];exact J9 h (l8 e) f
   . unfold i1 q9;simp only [x2,↓reduceIte];exact J9 h (l8 e) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws h s _ e f
    cases nb
    . unfold i1 q9;simp only [x2,Bool.false_eq_true,↓reduceIte];exact T0 h (fun w hw=>(s w hw).sub) z y (l8 e) f
    . unfold i1 q9;simp only [x2,↓reduceIte];exact T0 h (fun w hw=>(s w hw).sub) z y (l8 e) f
   | succ k =>
    intro nb ls pz zs ws h s v e f;have m:ws.length ≤ k+4:=by
     have hc:=l9 (l8 e);rw [List.toFinset_card_of_nodup h,List.length_map] at hc;omega
    apply Gv (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     h s m
    rw [Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [V2,hg]
    . right
      obtain ⟨c,nb',l,zs',hle',hnc,q,j,i⟩:=Ki hp t h s v e f hg;unfold i0;simp only [r5]
      by_cases o:(!nb||Nat.beq ws.length (k+4))=true
      . simp only [o,↓reduceIte] at l ⊢
        obtain ⟨n,rfl,u⟩:=l;have r:Nat.beq (a6 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr n;simp only [r,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true];exact ⟨c,u,ih false c.ls c.pz zs' c.ws hnc q j i hle'⟩
      . simp only [o,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true,List.any_eq_true] at l ⊢
        rcases l with ⟨rfl,u⟩ | ⟨rfl,aa⟩
        . left;exact ⟨c,u,ih true c.ls c.pz zs' c.ws hnc q j i hle'⟩
        . right;exact ⟨c,aa,ih false c.ls c.pz zs' c.ws hnc q j i hle'⟩
def t9 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*t9 tt rest
def u0 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*u0 tt rest
lemma Fu (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  C7 (t9 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [t9],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold t9;have e:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m2];simp only [List.getD_cons_zero];have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*t9 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [Nat.beq_eq,h7] using he
    | succ l =>
     rw [m1];have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*t9 tt rest)/64 =
       t9 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Fv (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  C7 (u0 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [u0],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold u0;have e:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m2];simp only [List.getD_cons_zero];have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*u0 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [Nat.beq_eq,h7] using he
    | succ l =>
     rw [m1];have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*u0 tt rest)/64 =
       u0 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma C5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (j:∀ w ∈ ws,b9 M pairs lanes w) (f:ws.length ≤ 63) :
  e6 ws < 64^lanes.length /\
  ∀ l < lanes.length,a4 (e6 ws) l=f7 ws l/\f7 ws l ≤ ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [e6,f7,G3],by simp [f7]⟩⟩
 | cons w rest ih =>
  have hwf_w:=j w (by simp)
  have h:∀ x ∈ rest,b9 M pairs lanes x:=fun x hx=>j x (List.mem_cons_of_mem _ hx);have ⟨i,e⟩:=ih h (by simp only [List.length_cons] at f;omega)
  have hc_bl:=m9 hwf_w;have hadd:=J3 lanes.length w.c (e6 rest) hc_bl.1 i (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(e l hl).1;have:=(e l hl).2
   simp only [List.length_cons] at f;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩;change a4 (w.c+e6 rest) l=a4 w.c l+f7 rest l /\
   a4 w.c l+f7 rest l ≤ rest.length+1
  rw [hadd.2 l hl,(e l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(e l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def h8:ℕ:=36
def U:ℕ:=68719476735
def f5:ℕ:=6302292373
lemma Nq:U=2^h8 - 1:=by decide +kernel
lemma v8 (r:ℕ):U.testBit r=decide (r < h8):=by
 rw [Nq,Nat.testBit_two_pow_sub_one]
def V8:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Qt (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def u9:List (List Bool):=V8.map Qt
def a9:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def P5 (M:ℕ):Finset ℕ:=(a9.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d8 (M k:ℕ):Prop:=¬ i6 (d7 M) (e8 M) (f5&&&M) k 1 (P5 M)
def A3 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (o3 pairs w.tt)&&Nat.beq w.hi (o2 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a0 (Nat.xor w.s1 w.s0) &&
 Nat.beq w.a (t9 w.tt lanes)&&Nat.beq w.b (u0 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)&&Nat.beq w.nc (Nat.xor (l5 lanes.length) w.c)
def B0 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=o3 pairs w
 let hi:=o2 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a0:=Nat.xor s1 s0
 let a:=t9 w lanes
 let b:=u0 w lanes
 let c:=Nat.lor a b
 let nc:=Nat.xor (l5 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def q0:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then q0 xs acc else q0 xs (x::acc)
lemma G2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:A3 M pairs lanes w=true):b9 M pairs lanes w:=by
 unfold A3 at h;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,h7,g3,p0] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Fu w.tt lanes
 . rw [hb];exact Fv w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f1 (E:List (List Bool)) (i:ℕ):ℕ:=r6 (E.map fun w=>w.getD i false)
theorem He (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem q8 (E:List (List Bool)) (i r:ℕ) :
  (f1 E i).testBit r=(E.getD r []).getD i false:=by
 rw [f1,M0,He]
theorem M4 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_mem h
theorem M3 {E:List (List Bool)} {r:ℕ} (h:E.length ≤ r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Hg {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Hf {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem V0 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>step w g)).getD r []=if r < E.length then step (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem M6 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f1 (E.map (fun w=>step w g)) i=f1 E i:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [q8,q8,V0]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Hg (by rw [hl _ (M4 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [M3 (Nat.le_of_not_lt h)]
theorem Kk {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L ≤ i):f1 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [q8,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (M4 h)];exact hi)
 . rw [M3 (Nat.le_of_not_lt h)];rfl
theorem Og {E:List (List Bool)} (hN:E.length=h8) (i r:ℕ) (hr:h8 ≤ r) :
  (f1 E i).testBit r=false:=by
 rw [q8,M3 (by omega)];rfl
lemma V5 {x:ℕ} (hx:∀ r,h8 ≤ r->x.testBit r=false):x&&&U=x:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,v8]
 by_cases h:r < h8 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma V9 {x:ℕ} (hx:∀ r,h8 ≤ r->x.testBit r=false):x|||U=U:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,v8]
 by_cases h:r < h8 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def M7 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2
theorem u6 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=h8) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < h8->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (h8 ≤ r->z.testBit r=false)) :
  f1 (E.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [q8,V0]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Hf (w:=E.getD r []) (g:=g)
   rw [hl _ (M4 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def W1:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def r4 (gs:List Gate):ℕ :=
 (gs.filter fun g=>W1 g.op).length
lemma Ex (C:Circuit):r4 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold r4 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem Km {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=h8) (av:Finset ℕ) (e:∀ i,i3 U av (f1 E i))
  (g:Gate) (hg:M7 g) :
  ∃ z,(i3 U av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ d7 U a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ e8 U a)) /\
   f1 (E.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨o,n⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at o;simp only at n;have hi:=Og hN;have l:∀ r,h8 ≤ r->U.testBit r=false:=fun r hr=>by rw [v8];simp;omega
 have hmk':∀ r,r < h8->U.testBit r=true:=fun r hr=>by rw [v8];simp;omega
 match inputs,n with
 | [],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨U,Or.inl (Or.inr (Or.inl rfl)),u6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],l r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),u6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨U,Or.inl (Or.inr (Or.inl rfl)),u6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],l r⟩
 | [i],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨f1 E i,Or.inl (e i),u6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [q8,GateOp.eval],hi i r⟩
  . refine ⟨f1 E i,Or.inl (e i),u6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [q8,GateOp.eval],hi i r⟩
  . refine ⟨U^^^f1 E i,?_,u6 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | m
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:U^^^f1 E i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:U^^^f1 E i=U
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f1 E i,m,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,q8,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,l r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨f1 E i&&&f1 E j,?_,u6 hl hN _ _ ?_⟩
    . by_cases k:f1 E i&&&f1 E j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f1 E i&&&f1 E j=U
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with v | u | t
          . simp [v] at k
          . left;rw [u,Nat.and_comm,V5 (hi j)];exact e j
          . rcases e j with s | q | p
            . simp [s] at k
            . left;rw [q,V5 (hi i)];exact e i
            . by_cases he:f1 E i=f1 E j
              . left;rw [he,Nat.and_self];exact e j
              . exact Or.inr (Or.inl ⟨_,t,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [q8,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨f1 E i|||f1 E j,?_,u6 hl hN _ _ ?_⟩
    . by_cases k:f1 E i|||f1 E j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f1 E i|||f1 E j=U
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with v | u | t
          . left;rw [v,Nat.zero_or];exact e j
          . rw [u,Nat.or_comm,V9 (hi j)] at f;exact absurd rfl f
          . rcases e j with s | q | p
            . left;rw [s,Nat.or_zero];exact e i
            . rw [q,V9 (hi i)] at f;exact absurd rfl f
            . by_cases he:f1 E i=f1 E j
              . left;rw [he,Nat.or_self];exact e j
              . exact Or.inr (Or.inl ⟨_,t,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [q8,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨U^^^f1 E i,?_,u6 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | m
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:U^^^f1 E i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:U^^^f1 E i=U
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f1 E i,m,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,q8,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,l r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def C9 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>step w g)) E
theorem Nj (gs:List Gate) :
  ∀ E,C9 gs E=E.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro E;simp [C9]
 | cons g gs ih=>intro E;show C9 gs (E.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Nk (gs:List Gate) (hg:∀ g ∈ gs,M7 g)
  (p:f5≠0) (n:f5≠U) :
  ∀ (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),(∀ w ∈ E,w.length=L)->E.length=h8 ->
   (∀ i,i3 U av (f1 E i))->∀ o,f1 (C9 gs E) o=f5 ->
   i6 (d7 U) (e8 U) f5 gs.length (r4 gs) av:=by
 induction gs with
 | nil =>
  intro L E av _ _ e o ho
  rcases (ho ▸ e o) with h0 | h1 | l
  . exact absurd h0 p
  . exact absurd h1 n
  . exact l
 | cons g gs ih =>
  intro L E av hl hN e o ho;obtain ⟨z,hz,h⟩:=Km hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,m,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 m]
  have hN':(E.map (fun w=>step w g)).length=h8:=by simp [hN]
  have f:r4 gs ≤ r4 (g::gs):=by
   unfold r4;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons]
  rcases hz with q | ⟨a,ha,b,hb,r,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,i3 U av (f1 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact q
     . rw [M6 hl g hi];exact e i
    exact Or.inl (x6 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,i3 U (insert z av) (f1 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [M6 hl g hi]
       rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,r,z,hz,
     x6 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,i3 U (insert z av) (f1 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [M6 hl g hi]
       rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:r4 (g::gs)=r4 gs+1:=by
     unfold r4;rw [List.filter_cons,if_pos (by simp [W1,k])];simp
    have j:r4 (g::gs) - 1=r4 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Qa:u9.length=h8:=by decide +kernel
lemma W0:∀ w ∈ u9,w.length=12:=by decide +kernel
lemma B7:f5≠0/\f5≠U/\f5&&&U=f5:=by decide +kernel
lemma Ok:(List.range 12).all (fun i =>
 let x:=f1 u9 i
 Nat.beq x 0||Nat.beq x U||(a9.map (fun u=>Nat.land u U)).contains x)=true:=by decide +kernel
lemma Oj:r6 (V8.map (fun p=>(6302292373:ℕ).testBit (6*p.1.val+p.2.val)))=f5:=by decide +kernel
def F7 (i j w:Nat):Nat :=
 E5 (Nat.pow 2 i) fun pi=>E5 (Nat.pow 2 j) fun pj =>
  Bool.rec (motive:=fun _=>Nat) (Nat.xor w (Nat.lor pi pj)) w (Bool.beq (Nat.beq (Nat.land w pi) 0) (Nat.beq (Nat.land w pj) 0))
lemma aA (i j w:Nat):F7 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold F7;rw [x2,x2,H2,H2];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Gf (i j w k:Nat) :
  (F7 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [aA]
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
def j9:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>F7 i j (j9 xs w)
def K8:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (K8 xs)
theorem B6 (xs:List (Nat×Nat)) (w k:Nat) :
  (j9 xs w).testBit k=w.testBit (K8 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Gf i j _ k).trans (ih _)
theorem Gd (xs:List (Nat×Nat)):Function.Injective (j9 xs):=by
 intro x y eq;apply Nat.eq_of_testBit_eq;intro k;obtain ⟨j,rfl⟩:=(K8 xs).surjective k;simpa only [B6] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Gc (xs:List (Nat×Nat)) (a b:Nat) :
  j9 xs (a&&&b)=j9 xs a&&&j9 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [B6,Nat.testBit_land]
theorem Gl (xs:List (Nat×Nat)) (a b:Nat) :
  j9 xs (a|||b)=j9 xs a|||j9 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [B6,Nat.testBit_lor]
theorem Ge (xs:List (Nat×Nat)) (a b:Nat) :
  j9 xs (a^^^b)=j9 xs a^^^j9 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [B6,Nat.testBit_xor]
theorem Fw (xs:List (Nat×Nat)):j9 xs 0=0:=by
 apply Nat.eq_of_testBit_eq;intro j;simp [B6]
theorem Fi (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  i6 (d7 m) (e8 m) g k nu s ->
  i6 (d7 (j9 xs m)) (e8 (j9 xs m))
   (j9 xs g) k nu (s.image (j9 xs)):=by
 let f:=j9 xs
 have fi:Function.Injective f:=Gd xs;have z0:f 0=0:=Fw xs;have i {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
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
      . exact Finset.mem_insert.mpr (Or.inl (Gc xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Gl xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,i pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Ge xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def j1 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def N (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ i6 (d7 M) (e8 M) (f5&&&M) k 1 (j1 M A)
def w9:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::w9 xs (am/2) else w9 xs (am/2)
def B (am:ℕ):List ℕ:=w9 a9 am
theorem Fy {M k:ℕ} (h:d8 M k):N M a9 k:=h
theorem T1 {M k:ℕ} (h:N M a9 k):d8 M k:=h
theorem Nn {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):j1 M A ⊆ j1 M A':=by
 intro x hx;simp only [j1,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem R8 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':N M A' k):N M A k :=
 fun hb=>h' (y9 hb (Nn h))
theorem Fp {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':N M A' k):N M A k :=
 R8 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem F6 (L:List ℕ):∀ (am a:ℕ),a ∈ w9 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [w9] at ha
 | cons x xs ih =>
  intro am a ha;simp only [w9] at ha;split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Ey (am:ℕ) {M k:ℕ} (h:d8 M k):N M (B am) k :=
 R8 (fun a ha=>F6 a9 am a ha) h
def a7 (M:ℕ) (A:List ℕ) (K:ℕ) (e:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K->S ⊆ j1 M A->(∀ r ∈ e,r&&&M ∈ S) ->
  ¬ k9 (d7 M) (e8 M) (f5&&&M) 1 0 zs S
theorem I9 {M K:ℕ} {A:List ℕ} (h:a7 M A K []) :
  N M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Gk hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
theorem Gu (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:a7 M A' K req) (h2:a7 M A K (w::req)):a7 M A K req:=by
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
def D1 (M:ℕ) (e:List ℕ) (l:List E):Bool :=
 e.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def j6 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=q2 M target (List.range h8)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (q0 raw []).map (B0 pairs lanes)
def t7 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (e:List E)
  (A:List ℕ):Bool :=
 let pairs:=q2 M target (List.range h8)
 Nat.beq (Nat.land M U) M &&
 Nat.beq target (Nat.land f5 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f6 lanes.length) &&
 Nat.beq binit (j4 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land f5 p.1) 0&&!Nat.beq (Nat.land f5 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K)) &&
 decide (e.map E.tt).Nodup &&
 e.all (A3 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(e.map E.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def b5 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=q2 M target (List.range h8)
 Nat.beq (Nat.land M U) M &&
 Nat.beq target (Nat.land f5 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f6 lanes.length) &&
 Nat.beq binit (j4 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land f5 p.1) 0&&!Nat.beq (Nat.land f5 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K))
theorem Gq (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (e:List E)
  (A:List ℕ) :
  t7 M target ngoal m60 guard binit K lanes e A =
   (b5 M target ngoal m60 guard binit K lanes &&
   decide (e.map E.tt).Nodup &&
   e.all (A3 M (q2 M target (List.range h8)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(e.map E.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem U5:∀ (xs e:List ℕ) (y:ℕ),y ∈ q0 xs e<->y ∈ xs\/y ∈ e:=by
 intro xs
 induction xs with
 | nil=>intro e y;simp [q0]
 | cons x xs ih =>
  intro e y
  by_cases hc:e.contains x=true
  . have hx:x ∈ e:=List.contains_iff_mem.mp hc
    rw [q0,if_pos hc,ih,List.mem_cons];constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [q0,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Gr:∀ (xs e:List ℕ),e.Nodup->(q0 xs e).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro e h;rw [q0];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro e h
  by_cases hc:e.contains x=true
  . rw [q0,if_pos hc];exact ih e h
  . rw [q0,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Qs (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(B0 pairs lanes w).tt=w:=rfl
theorem Nh (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (B0 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Qs]
theorem V3 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (j6 M target lanes A).map E.tt =
   q0 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Nh _ _ _
theorem Kl {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  A3 M pairs lanes (B0 pairs lanes y)=true:=by
 unfold A3 B0;simp only [hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem V1 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ j6 M target lanes A) :
  ∃ x ∈ A,w=B0 (q2 M target (List.range h8)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [j6,List.mem_map] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(U5 _ [] y).mp hy;simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem K6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:b5 M target ngoal m60 guard binit K lanes=true) :
  t7 M target ngoal m60 guard binit K lanes (j6 M target lanes A) A=true:=by
 rw [Gq,h,Bool.true_and];simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [V3];exact Gr _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=V1 hw;exact Kl (by rw [h7,h7,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((j6 M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [V3]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr;apply (U5 _ _ _).mpr;left;simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=V1 hw;exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem F {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=No ha hl
theorem Fx {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:a7 M A K req'):a7 M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp e r hr))) hpor
theorem Et {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K) :
  a7 M A K req:=by
 intro zs S f hS _ e;exact h (y9 (F8 (R6 (l8 e)) f (le_refl 1)) hS)
theorem U4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (ah:t7 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (an:∀ l ∈ inpw.sublists.filter (fun l=>D1 M req l&&t0 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length ≤ K->¬ k9 (d7 M) (e8 M) target 1 0 zs (l.map E.tt).toFinset) :
  a7 M A K req:=by
 unfold t7 at ah;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h7,p0,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at ah
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨aa,i⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=ah
 have bf:target≠0:=fun he=>by simp [he] at ht0_b
 have be:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=q2 M target (List.range h8)
 have k:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=L2 M target (List.range h8)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ i6 (d7 p.1) (e8 p.1) (target&&&p.1) (p.2 - 1) 1 (j1 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨a2,ax⟩,htp1⟩,av⟩,_⟩:=hL_chk p hp;have t:target&&&p.1=f5&&&p.1:=by
   rw [i,Nat.and_assoc,Nat.and_comm M p.1,a2]
  refine ⟨a2,?_,?_,av,?_⟩
  . rw [t];intro he;simp [he] at ax
  . rw [t];intro he;simp [he] at htp1
  . rw [t];exact hL p hp
 have m:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S j am ay y;rw [← i] at y
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have ak:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist;have v:(l.map E.tt).Nodup:=by
  have ar:(l.map E.tt).Sublist (inpw.map E.tt):=List.Sublist.map E.tt List.filter_sublist;exact hnd_inpw.sublist ar
 have f:∀ w ∈ l,b9 M pairs lanes w:=fun w hw =>
  G2 (hwf_inpw w (List.mem_filter.mp hw).1)
 have ag:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,bc⟩,rfl⟩;exact bc
  . intro b1
    have hx_av:=am b1;simp only [j1,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,z,rfl⟩,ba,b2⟩
    rcases hcov_inpw u z with (h0 | h1) | o
    . exact absurd h0 ba
    . exact absurd h1 b2
    . obtain ⟨w,ap,af⟩:=List.mem_map.mp o
      exact ⟨w,⟨ap,af.symm ▸ b1⟩,af⟩
 have hpor':k9 (d7 M) (e8 M) target 1 0 zs (l.map E.tt).toFinset:=ag ▸ y;have htr':=l8 hpor';have ae:l.length ≤ K+1:=by
  have:=l9 htr'
  rw [List.toFinset_card_of_nodup v,List.length_map] at this;omega
 have hbi:=F2 K lanes (by omega)
  (fun p hp=>⟨(m p hp).1,by have:=(m p hp).2;omega⟩)
 have hsc:=C5 f (by omega)
 have hsub_bi:=j7 lanes.length (j4 K lanes) (e6 l) hbi.1 hsc.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=m _ o
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have al:n5 (fun M'=>j1 M' A) lanes K 1 (binit - e6 l) l:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=s _ o;have hlb:=m _ o;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,j1 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;have ac:w ∈ inpw:=(List.mem_filter.mp hw).1;obtain ⟨u,z,aq⟩:=List.mem_map.mp (hsub_inpw w ac);have bb:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← aq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [bb]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have au:(binit - e6 l)&&&guard=guard:=by
  rw [hguard];exact B8 (avM_fn:=fun M'=>j1 M' A) s v f al htr' j
 have bm:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=y7 k f htr';rw [hl,w7] at h1;have aj:0 < pairs.length:=by
     have az:∃ b < h8,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply bf;apply Nat.eq_of_testBit_eq;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < h8
      . by_cases ab:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' ab)
        . have aw:M.testBit b=false:=Bool.eq_false_iff.mpr ab
          rw [i,Nat.testBit_land,aw,Bool.and_false]
      . have ab:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) aa
         rw [Nat.testBit_land,v8] at this;simp [hb'] at this;exact this
        rw [i,Nat.testBit_land,ab,Bool.and_false]
     have b0:∃ b < h8,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply be;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < h8
      . by_cases ab:M.testBit b=true
        . have bd:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (hall b hb' ab)
           . rfl
          rw [bd,ab]
        . have aw:M.testBit b=false:=Bool.eq_false_iff.mpr ab
          rw [i,Nat.testBit_land,aw,Bool.and_false]
      . have ab:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) aa
         rw [Nat.testBit_land,v8] at this;simp [hb'] at this;exact this
        rw [i,Nat.testBit_land,ab,Bool.and_false]
     obtain ⟨p,av,bk,bj⟩:=az;obtain ⟨q,bi,bh,bg⟩:=b0;have o:(p,q) ∈ pairs:=by
      simp only [pairs,K1,C4,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨av,bk,bj⟩,q,⟨bi,bh,bg⟩,rfl⟩
     exact List.length_pos_of_mem o
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt aj) (by decide)
    omega
  . rfl
 have bl:t0 m60 guard binit K l=true:=by
  unfold t0;simp only [bm,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,h7];refine ⟨⟨⟨ae,au⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact y7 k f htr'
    . simp only [Bool.not_true];exact x5 k v f htr' j (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact J4 k v f htr' j h
    . rfl
 have ai:D1 M req l=true:=by
  simp only [D1,List.all_eq_true,h7,List.contains_iff_mem];intro r hr;have hrS:=ay r hr;rw [← ag] at hrS;exact List.mem_toFinset.mp hrS
 have ad:l ∈ inpw.sublists.filter (fun l=>D1 M req l&&t0 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨ak,by simp [ai,bl]⟩
 exact an l ad zs j hpor'
theorem Fj {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A:List ℕ}
  (af:t7 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (ad:t0 m60 guard binit K inpw=true ->
   !i1 M target ngoal m60 guard K true 0 (Nat.sub binit (e6 inpw)) inpw=true) :
  a7 M A K A:=by
 unfold t7 at af;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h7,p0,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at af
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨aa,k⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=af
 have ax:target≠0:=fun he=>by simp [he] at ht0_b
 have aw:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=q2 M target (List.range h8)
 have i:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=L2 M target (List.range h8)
 have j:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ i6 (d7 p.1) (e8 p.1) (target&&&p.1) (p.2 - 1) 1 (j1 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z,ap⟩,htp1⟩,an⟩,_⟩:=hL_chk p hp;have t:target&&&p.1=f5&&&p.1:=by
   rw [k,Nat.and_assoc,Nat.and_comm M p.1,z]
  refine ⟨z,?_,?_,an,?_⟩
  . rw [t];intro he;simp [he] at ap
  . rw [t];intro he;simp [he] at htp1
  . rw [t];exact hL p hp
 have o:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S m ah aq v;rw [← k] at v
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have al:l=inpw:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,s,y⟩:=List.mem_map.mp (hsub_inpw w hw);have hru:=aq u s;rw [y] at hru;exact decide_eq_true hru
 have f:∀ w ∈ inpw,b9 M pairs lanes w:=fun w hw=>G2 (hwf_inpw w hw);have ak:(inpw.map E.tt).toFinset=S:=by
  rw [← al]
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,b1⟩,rfl⟩;exact b1
  . intro av
    have hx_av:=ah av;simp only [j1,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,s,rfl⟩,az,ay⟩
    rcases hcov_inpw u s with (h0 | h1) | r
    . exact absurd h0 az
    . exact absurd h1 ay
    . obtain ⟨w,aj,ae⟩:=List.mem_map.mp r
      exact ⟨w,⟨aj,ae.symm ▸ av⟩,ae⟩
 have hpor':k9 (d7 M) (e8 M) target 1 0 zs (inpw.map E.tt).toFinset:=ak ▸ v;have htr':=l8 hpor';have ac:inpw.length ≤ K+1:=by
  have:=l9 htr'
  rw [List.toFinset_card_of_nodup hnd_inpw,List.length_map] at this;omega
 have hbi:=F2 K lanes (by omega)
  (fun p hp=>⟨(o p hp).1,by have:=(o p hp).2;omega⟩)
 have hsc:=C5 f (by omega)
 have hsub_bi:=j7 lanes.length (j4 K lanes) (e6 inpw) hbi.1 hsc.1 (fun idx e=>by
  have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=o _ r
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have a2:n5 (fun M'=>j1 M' A) lanes K 1 (binit - e6 inpw) inpw:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=j _ r;have hlb:=o _ r;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,j1 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;obtain ⟨u,s,y⟩:=List.mem_map.mp (hsub_inpw w hw);have b0:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← y,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [b0]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,s,rfl⟩),h0,h1⟩))
 have am:(binit - e6 inpw)&&&guard=guard:=by
  rw [hguard];exact B8 (avM_fn:=fun M'=>j1 M' A) j hnd_inpw f a2 htr' m
 have bg:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=y7 i f htr';rw [hl,w7] at h1;have ag:0 < pairs.length:=by
     have ar:∃ b < h8,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ax;apply Nat.eq_of_testBit_eq;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < h8
      . by_cases ab:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' ab)
        . have ao:M.testBit b=false:=Bool.eq_false_iff.mpr ab
          rw [k,Nat.testBit_land,ao,Bool.and_false]
      . have ab:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) aa
         rw [Nat.testBit_land,v8] at this;simp [hb'] at this;exact this
        rw [k,Nat.testBit_land,ab,Bool.and_false]
     have au:∃ b < h8,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply aw;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < h8
      . by_cases ab:M.testBit b=true
        . have b2:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (hall b hb' ab)
           . rfl
          rw [b2,ab]
        . have ao:M.testBit b=false:=Bool.eq_false_iff.mpr ab
          rw [k,Nat.testBit_land,ao,Bool.and_false]
      . have ab:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) aa
         rw [Nat.testBit_land,v8] at this;simp [hb'] at this;exact this
        rw [k,Nat.testBit_land,ab,Bool.and_false]
     obtain ⟨p,an,be,bd⟩:=ar;obtain ⟨q,bc,bb,ba⟩:=au;have r:(p,q) ∈ pairs:=by
      simp only [pairs,K1,C4,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨an,be,bd⟩,q,⟨bc,bb,ba⟩,rfl⟩
     exact List.length_pos_of_mem r
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt ag) (by decide)
    omega
  . rfl
 have bf:t0 m60 guard binit K inpw=true:=by
  unfold t0;simp only [bg,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,h7];refine ⟨⟨⟨ac,am⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq inpw.length (K+1)
    . simp only [Bool.not_false];exact y7 i f htr'
    . simp only [Bool.not_true];exact x5 i hnd_inpw f htr' m (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact J4 i hnd_inpw f htr' m h
    . rfl
 have h1:=T4 (avM_fn:=fun M'=>j1 M' A) ax aw i j K true 0
  (binit - e6 inpw) zs inpw hnd_inpw f a2 hpor' m
 rw [← hngoal,← hm60,← hguard] at h1;have h2:=ad bf;change !i1 M target ngoal m60 guard K true 0 (binit - e6 inpw) inpw=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem Fc {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (f:b5 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (e:([⟨0,Nat.sub binit (e6 (j6 M target lanes A)),j6 M target lanes A⟩]:List g7).all
   (fun s=>!i1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a7 M A K A :=
 Fj (K6 f) hL (fun _=>by simpa using e)
theorem Fl {K m:ℕ}
  (f:a9.all (fun x=>(Nat.land x U==x)&&(x != 0)&&(x != U))=true)
  (h:a7 U (B m) K (B m)) (zs:List ℕ) (hk:zs.length ≤ K) :
  ¬ k9 (d7 U) (e8 U) f5 1 0 zs (B m).toFinset:=by
 have e {x:ℕ} (hx:x ∈ B m):x&&&U=x/\x≠0/\x≠U:=by
  have hp:=List.all_eq_true.mp f x (F6 a9 m x hx);simpa [Bool.and_eq_true,h7,and_assoc] using hp
 have ht:f5&&&U=f5:=B7.2.2;rw [← ht];apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx;have hp:=e hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(e hx).1];exact List.mem_toFinset.mpr hx
theorem a8 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':N M A' k):N M A k:=Fp h h'
theorem d5 (am:ℕ) {M k:ℕ} (h:d8 M k):N M (B am) k:=Ey am h
theorem e0 {M k:ℕ} (h:d8 M k):N M a9 k:=h
theorem g2 {M k:ℕ} (h:N M a9 k):d8 M k:=h
theorem k4 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:a7 M A' K req) (h2:a7 M A K (w::req)):a7 M A K req:=Gu w hA h1 h2
theorem k3 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:a7 M A K req'):a7 M A K req:=Fx e h
theorem Be {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K):a7 M A K req:=Et req h
theorem t5 {M K:ℕ} {A:List ℕ} (h:a7 M A K []):N M A K:=I9 h
theorem v2 {a b:Bool} (h:(a&&b)=true):a=true:=(Bool.and_eq_true a b ▸ h).1
theorem y6 {a b:Bool} (h:(a&&b)=true):b=true:=(Bool.and_eq_true a b ▸ h).2
theorem J {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=v2 (v2 (v2 h))
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=y6 (v2 (v2 h))
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=y6 (v2 h)
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=y6 h
def G8 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>Nat.land a M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
lemma R3 {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ G8 M A<->x ∈ j1 M A:=by
 simp only [G8,j1,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,h7]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def a1 (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::a1 (n/4096)
def Z (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (j9 xs M) M' &&
 Nat.beq (j9 xs (Nat.land f5 M)) (Nat.land f5 M') &&
 (G8 M A).all (fun x=>(G8 M' A').contains (j9 xs x))
theorem a5 {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:Z xs M M' A A'=true)
  (h:N M' A' k):N M A k:=by
 unfold Z at e;simp only [Bool.and_eq_true,Nat.beq_eq,h7,List.all_eq_true,List.contains_iff_mem] at e;obtain ⟨⟨hM,hT⟩,h12⟩:=e;intro hb;have hb':=Fi xs M (f5&&&M) k 1 (j1 M A) hb;rw [hM,hT] at hb';apply h;apply y9 hb';intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact R3.mp (h12 x (R3.mpr hx))
lemma K4:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(w9 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [List.nodup_cons] at e;unfold w9;split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun f=>e.1 (F6 xs (m/2) x f),K4 xs (m/2) e.2⟩
  . exact K4 xs (m/2) e.2
def d9 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 Nat.beq (Nat.land M_sub U) M_sub &&
 !Nat.beq (Nat.land f5 M_sub) 0 &&
 !Nat.beq (Nat.land f5 M_sub) M_sub &&
 Nat.ble K ((A.filter (fun u=>e7 M_sub u)).length+K_sub)
theorem e3 {M_sub K_sub K m:ℕ}
  (r:a9.all (fun x=>(Nat.land x U==x)&&(x != 0)&&(x != U))=true)
  (aa:a9.Nodup)
  (e:d9 M_sub K_sub K (B m)=true)
  (hL:N M_sub (B m) K_sub) :
  a7 U (B m) K (B m):=by
 unfold d9 at e;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h7] at e;obtain ⟨⟨⟨n,q⟩,ht1_b⟩,hlen_ge⟩:=e;have a2:f5&&&M_sub≠0:=fun h=>by simp [h] at q
 have z:f5&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:f5&&&U=f5:=B7.2.2;have j {x:ℕ} (hx:x ∈ B m):x&&&U=x/\x≠0/\x≠U:=by
  have hp:=List.all_eq_true.mp r x (F6 a9 m x hx);simpa [Bool.and_eq_true,h7,and_assoc] using hp
 intro zs S hzs_le l y o;rw [ht] at o;have v:S=(B m).toFinset:=by
  ext x
  constructor
  . intro hx
    have hav:=l hx;simp only [j1,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hav
    rcases hav with ⟨⟨u,hu,rfl⟩,_,_⟩
    rw [(j hu).1];exact List.mem_toFinset.mpr hu
  . intro hx
    have hu:=List.mem_toFinset.mp hx;have hr:=y x hu
    rwa [(j hu).1] at hr
 subst v;have htr:=l8 o;have k:∀ t ∈ (B m).toFinset,i3 M_sub (j1 M_sub (B m)) (t&&&M_sub):=by
  intro t p;have hu:=List.mem_toFinset.mp p
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,ab⟩:=R4 n a2 z zs 1 (B m).toFinset (j1 M_sub (B m)) htr k;have s:(B m).Nodup:=K4 a9 m aa;have i:((B m).toFinset.filter (fun w=>e7 M_sub w=true)) =
   ((B m).filter (fun w=>e7 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>e7 M_sub w=true)).card =
   ((B m).filter (fun w=>e7 M_sub w)).length:=by
  rw [i,List.toFinset_card_of_nodup (s.filter _)]
 have f:mc ≤ K_sub:=by omega
 exact hL (F8 ab f (le_refl 1))
def z3 (f e K:ℕ) (h:List ℕ) (M:ℕ) :
  List E->List ℕ->ℕ->ℕ->ℕ->List E->List g7
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List g7) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List g7) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (n7 f l) (Nat.beq len K))
       (Nat.beq (a6 false l) f)
       (Nat.beq len (K+1))))
    (!acc.isEmpty&&Nat.beq cut1 f)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List g7) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List g7)
       (Bool.rec (motive:=fun _=>List g7) []
        (z3 f e K h M ws sufsTl len pz cut1 acc)
        (Nat.beq (Nat.lor cut1 suf) f))
       []
       (h.any (fun r=>Nat.beq (Nat.land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List g7) []
       (E5 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List g7) []
         (E5 (Nat.lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List g7) []
           (z3 f e K h M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (Nat.beq (Nat.lor cut1' suf) f))
         (Nat.beq (Nat.land pz' e) e))
       (Nat.ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def o8 (j f h K:ℕ) (i:List ℕ) (M:ℕ) (e:List E):List g7 :=
 z3 j f K i M e (A5 true e) 0 h 0 []
lemma Kj (l1 l2:List E):e6 (l1++l2)=e6 l1+e6 l2:=by
 induction l1 with
 | nil=>simp [e6]
 | cons w ws ih=>change w.c+e6 (ws++l2)=(w.c+e6 ws)+e6 l2;omega
lemma Nl {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,n1,n0];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma J1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List E} (e:∀ w ∈ ws,b9 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r) :
  (a6 d ws).testBit r=false:=by
 rw [j8];simp only [List.any_eq_false];intro w hw;have h1:=Nl (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(e w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma R7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (f:∀ w ∈ ws,b9 M pairs lanes w) (h:a6 false ws=2^pairs.length - 1) :
  a6 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,j8,List.any_eq_true] at hf;obtain ⟨w,hw,e⟩:=hf;rw [j8,List.any_eq_true];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,Nat.testBit_land,Bool.and_eq_true] at e
   exact e.2
 . have i:pairs.length ≤ r:=by omega
   rw [J1 f r i,Nat.testBit_two_pow_sub_one];simp [hr]
lemma R1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List E} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,b9 M pairs lanes w) (f:∀ w ∈ ws,b9 M pairs lanes w)
  (e:a6 true (l1++l2)=2^pairs.length - 1) :
  Nat.lor (a6 true l1) (a6 true ws)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;change ((a6 true l1)|||(a6 true ws)).testBit r=_;rw [Nat.testBit_lor]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,v7,Nat.testBit_lor,Bool.or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [j8,List.any_eq_true] at h2
     obtain ⟨w,hw,l⟩:=h2;have k:(a6 true ws).testBit r=true:=by
      rw [j8,List.any_eq_true];exact ⟨w,i.subset hw,l⟩
     rw [k,Bool.or_true]
 . have j:pairs.length ≤ r:=by omega
   rw [J1 h r j,J1 f r j,Nat.testBit_two_pow_sub_one];simp [hr]
lemma Ft {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K ≤ 15) (f:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K)
  {p q:List E} (h:∀ w ∈ p,b9 M pairs lanes w) (j:∀ w ∈ q,b9 M pairs lanes w)
  (l:(p++q).length ≤ K+1)
  (hg:(j4 K lanes - e6 (p++q))&&&f6 lanes.length=f6 lanes.length) :
  (j4 K lanes - e6 p)&&&f6 lanes.length=f6 lanes.length:=by
 have hbi:=F2 K lanes (by omega)
  (fun r hr=>⟨(f r hr).1,by have:=(f r hr).2;omega⟩)
 have i:∀ w ∈ p++q,b9 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact h w hp
  . exact j w hq
 have hsc_pq:=C5 i (by omega)
 have hsc_p:=C5 h (by simp at l;omega)
 have hsub_pq:=j7 lanes.length (j4 K lanes) (e6 (p++q)) hbi.1 hsc_pq.1 (fun idx e=>by
  have k:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ k
  rw [hbi.2 idx e,(hsc_pq.2 idx e).1];have:=(hsc_pq.2 idx e).2;omega)
 have hsub_p:=j7 lanes.length (j4 K lanes) (e6 p) hbi.1 hsc_p.1 (fun idx e=>by
  have k:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ k
  rw [hbi.2 idx e,(hsc_p.2 idx e).1];have:=(hsc_p.2 idx e).2;simp at l;omega)
 rw [v4 lanes.length _ hsub_pq.1] at hg;rw [v4 lanes.length _ hsub_p.1];intro idx e;have h1:=hg idx e;rw [hsub_pq.2 idx e,(hsc_pq.2 idx e).1] at h1;rw [hsub_p.2 idx e,(hsc_p.2 idx e).1];have hle_sl:f7 p idx ≤ f7 (p++q) idx:=by
  clear h1 hsub_pq hsub_p hsc_pq hsc_p hbi hg i h j l
  induction p with
  | nil=>simp [f7]
  | cons w ws ih=>simp only [List.cons_append,f7];exact Nat.add_le_add_left ih _
 omega
lemma R2 {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {ap:List ℕ}
  (ar:K ≤ 15) (ah:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K) :
  ∀ (ws acc l2:List E),
   l2.Sublist ws ->
   ((acc.reverse++ws).map E.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,b9 M pairs lanes w) ->
   D1 M ap (acc.reverse++l2)=true ->
   t0 (2^pairs.length - 1) (f6 lanes.length) (j4 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,j4 K lanes - e6 (acc.reverse++l2),acc.reverse++l2⟩:g7) ∈
    z3 (2^pairs.length - 1) (f6 lanes.length) K ap M ws (A5 true ws)
     acc.length (j4 K lanes - e6 acc.reverse) (a6 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 e _ n _ z
  cases e
  simp only [List.append_nil] at n z ⊢;unfold t0 at z;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,h7] at z;obtain ⟨⟨⟨⟨av,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=z;have v:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at av
   | cons _ _=>rfl
  have ao:a6 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact R7 n hnc
  unfold z3;have ag:(!acc.isEmpty&&Nat.beq (a6 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [v,ao]
  have af:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (n7 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
    (Nat.beq (a6 false acc.reverse) (2^pairs.length - 1))
    (Nat.beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [c4,Bool.false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [c4,↓reduceIte]
       have aq:acc.length=K:=Nat.beq_eq.mp h2;simp [aq] at hdj;exact hdj
   . simp only [c4,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [ag];change (⟨0,j4 K lanes - e6 acc.reverse,acc.reverse⟩:g7) ∈
   Bool.rec (motive:=fun _=>List g7) [] [⟨0,j4 K lanes - e6 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (n7 (2^pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
     (Nat.beq (a6 false acc.reverse) (2^pairs.length - 1))
     (Nat.beq acc.length (K+1)))
  rw [af];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 e a2 n aa z;have f:∀ x ∈ acc.reverse,b9 M pairs lanes x:=fun x hx=>n x (List.mem_append_left _ hx);have aj:b9 M pairs lanes w:=n w (List.mem_append_right _ (List.mem_cons_self))
  have i:∀ x ∈ ws,b9 M pairs lanes x:=fun x hx=>n x (List.mem_append_right _ (List.mem_cons_of_mem _ hx));have ak:∀ x ∈ acc.reverse++l2,b9 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact f x ha
   . exact n x (List.mem_append_right _ (e.subset hl))
  have hok_u:=z;unfold t0 at hok_u;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,h7] at hok_u;have h:a6 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact R7 ak hnc
  rw [Kh true (w::ws)];unfold z3;simp only [List.mem_append]
  cases e with
  | cons _ hsub' =>
   left;have q:ap.any (fun r=>Nat.beq (Nat.land r M) w.tt)=false:=by
    cases hr_any:ap.any (fun r=>Nat.beq (Nat.land r M) w.tt)
    . rfl
    . exfalso
      obtain ⟨r,al,am⟩:=List.any_eq_true.mp hr_any;have hreq_all:=List.all_eq_true.mp aa r al;rw [List.contains_iff_mem] at hreq_all;have ab:Nat.land r M=w.tt:=Nat.beq_eq.mp am;rw [ab] at hreq_all
      rw [List.map_append,List.nodup_append] at a2;obtain ⟨hnd1,ai,an⟩:=a2;rw [List.map_cons,List.nodup_cons] at ai;rw [List.map_append,List.mem_append] at hreq_all
      rcases hreq_all with u | y
      . exact an w.tt u w.tt (List.mem_cons_self) rfl
      . exact ai.1 ((List.Sublist.map E.tt hsub').subset y)
   have j:Nat.lor (a6 true acc.reverse) (a6 true ws)=2^pairs.length - 1 :=
    R1 hsub' f i h
   simp only [q,j,Nat.beq_refl,c4,Bool.false_eq_true,↓reduceIte];have hnd':((acc.reverse++ws).map E.tt).Nodup:=by
    have o:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact a2.sublist (o.map E.tt)
   have hwf':∀ x ∈ acc.reverse++ws,b9 M pairs lanes x:=fun x hx=>by
    rcases List.mem_append.mp hx with ha | au
    . exact f x ha
    . exact i x au
   exact ih acc l2 hsub' hnd' hwf' aa z
  | cons_cons _ hsub' =>
   rename_i l2';right;have m:Nat.ble (Nat.succ acc.length) (K+1)=true:=by
    apply Nat.ble_eq.mpr;have hl:=hok_u.1.1.1.2;simp only [List.length_append,List.length_reverse,List.length_cons] at hl;omega
   have l:(w::acc).reverse++l2'=acc.reverse++(w::l2'):=by simp
   have ad:e6 (w::acc).reverse=e6 acc.reverse+w.c:=by
    rw [List.reverse_cons,Kj];change e6 acc.reverse+(w.c+0)=_;omega
   have ae:Nat.sub (j4 K lanes - e6 acc.reverse) w.c =
     j4 K lanes - e6 (w::acc).reverse:=by
    rw [ad];exact Nat.sub_sub _ _ _
   have k:∀ x ∈ (w::acc).reverse,b9 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact f x ha
    . exact aj
   have hwf_l2':∀ x ∈ l2',b9 M pairs lanes x:=fun x hx=>i x (hsub'.subset hx);have s:(j4 K lanes - e6 (w::acc).reverse)&&&f6 lanes.length =
     f6 lanes.length:=by
    apply Ft ar ah k hwf_l2'
    . rw [l];exact hok_u.1.1.1.2
    . rw [l];exact hok_u.1.1.2
   have t:Nat.lor (a6 true acc.reverse) w.s1=a6 true (w::acc).reverse:=by
    rw [List.reverse_cons,v7];change (a6 true acc.reverse)|||w.s1=(a6 true acc.reverse)|||(w.s1|||0);simp
   have j:Nat.lor (a6 true (w::acc).reverse) (a6 true ws)=2^pairs.length - 1:=by
    apply R1 hsub' k i;rw [l];exact h
   simp only [m,c4,↓reduceIte,x2,ae,h7,s,Nat.beq_refl,t,j];have hnd':(((w::acc).reverse++ws).map E.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using a2
   have hwf':∀ x ∈ (w::acc).reverse++ws,b9 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using n
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [l];exact aa) (by rw [l];exact z)
   simpa [l] using hres
theorem Gm {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (t:t7 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (ac:(o8 m60 guard binit K req M inpw).all
   (fun s=>!i1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a7 M A K req:=by
 have hchk0:=t;unfold t7 at t;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h7,p0,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at t
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,af⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,k⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=t
 have al:target≠0:=fun he=>by simp [he] at ht0_b
 have ak:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=q2 M target (List.range h8)
 have aa:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=L2 M target (List.range h8)
 have i:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ i6 (d7 p.1) (e8 p.1) (target&&&p.1) (p.2 - 1) 1 (j1 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨o,ah⟩,htp1⟩,am⟩,_⟩:=k p hp;have j:target&&&p.1=f5&&&p.1:=by
   rw [af,Nat.and_assoc,Nat.and_comm M p.1,o]
  refine ⟨o,?_,?_,am,?_⟩
  . rw [j];intro he;simp [he] at ah
  . rw [j];intro he;simp [he] at htp1
  . rw [j];exact hL p hp
 have f:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=fun p hp=>⟨(k p hp).1.2,(k p hp).2⟩;have n:∀ w ∈ inpw,b9 M pairs lanes w:=fun w hw=>G2 (hwf_inpw w hw);apply U4 hchk0 hL;intro l hl zs z hpor';obtain ⟨m,v⟩:=List.mem_filter.mp hl
 have h:l.Sublist inpw:=List.mem_sublists.mp m;obtain ⟨a2,ag⟩:=Bool.and_eq_true _ _ ▸ v;have q:(⟨0,binit - e6 l,l⟩:g7) ∈ o8 m60 guard binit K req M inpw:=by
  unfold o8;rw [hm60,hguard,hbinit];have h1:=R2 hK15 f inpw [] l h
   (by simpa using hnd_inpw) (by simpa using n)
   (by simpa using a2) (by simpa [hm60,hguard,hbinit] using ag)
  simpa [e6,a6] using h1
 have x:∀ w ∈ l,b9 M pairs lanes w:=fun w hw=>n w (h.subset hw);have y:(l.map E.tt).Nodup:=hnd_inpw.sublist (h.map E.tt);have htr':=l8 hpor';have hcard_l:l.length ≤ K+1:=by
  have:=l9 htr'
  rw [List.toFinset_card_of_nodup y,List.length_map] at this;omega
 have hbi:=F2 K lanes (by omega)
  (fun p hp=>⟨(f p hp).1,by have:=(f p hp).2;omega⟩)
 have hsc:=C5 x (by omega)
 have hsub_bi:=j7 lanes.length (j4 K lanes) (e6 l) hbi.1 hsc.1 (fun idx e=>by
  have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ r
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have ab:n5 (fun M'=>j1 M' A) lanes K 1 (binit - e6 l) l:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=i _ r;have hlb:=f _ r;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,j1 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;obtain ⟨u,ad,ae⟩:=List.mem_map.mp (hsub_inpw w (h.subset hw));have ai:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← ae,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [ai]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,ad,rfl⟩),h0,h1⟩))
 have h1:=T4 (avM_fn:=fun M'=>j1 M' A) al ak aa i K true 0
  (binit - e6 l) zs l y x ab hpor' z
 rw [← hngoal,← hm60,← hguard] at h1;have h2:=List.all_eq_true.mp ac ⟨0,binit - e6 l,l⟩ q;change !i1 M target ngoal m60 guard K true 0 (binit - e6 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem i2 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (f:b5 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (e:(o8 m60 guard binit K req M (j6 M target lanes A)).all
   (fun s=>!i1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a7 M A K req :=
 Gm (K6 f) hL e
theorem e2 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (f:b5 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (e:(o8 m60 guard binit K [] M (j6 M target lanes A)).all
   (fun s=>!i1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  N M A K :=
 I9 (i2 f hL e)
theorem p4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (f:b5 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,d8 p.1 (p.2 - 1))
  (e:(o8 m60 guard binit K [] M (j6 M target lanes a9)).all
   (fun s=>!i1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  d8 M K :=
 T1 (e2 f (fun p hp=>Fy (hL p hp)) e)
theorem R5 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {e:List E}
  (hI:e=j6 M target lanes A)
  (h:b5 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (f:([⟨0,Nat.sub binit (e6 e),e⟩]:List g7).all
   (fun s=>!i1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a7 M A K A:=by
 subst hI;exact Fc h hL f
theorem S9 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {f:List E}
  (hI:f=j6 M target lanes A)
  (h:b5 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (e:(o8 m60 guard binit K [] M f).all
   (fun s=>!i1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  N M A K:=by
 subst hI;exact e2 h hL e
noncomputable abbrev D0 (cell target ngoal m60 guard k:ℕ) (s:g7):Bool :=
 !i1 cell target ngoal m60 guard k true s.ls s.pz s.ws
noncomputable abbrev C8 (cell target ngoal m60 guard k:ℕ) (q:Bool×g7):Bool :=
 !i1 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
noncomputable abbrev b7 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (o8 M60 GD BI K req M (j6 M T L A)).all (D0 M T NG M60 GD K)
theorem Hn {K m60 ngoal:ℕ} {n:List ℕ}
  (v:b5 U f5 ngoal m60 0 0 K []=true)
  (q:a9.all (fun x=>(Nat.land x U==x)&&(x != 0)&&(x != U))=true)
  (u:(o8 m60 0 0 K [] U (j6 U f5 [] a9)).all
   (fun s=>n.any (fun m=>s.ws.map E.tt==B m))=true)
  (t:∀ m ∈ n,a7 U (B m) K (B m)) :
  d8 U K:=by
 have hchkA:=K6 (A:=a9) v;have hchk0:=hchkA;unfold t7 at hchkA;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h7,p0,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=q2 U f5 (List.range h8)
 have j:∀ w ∈ j6 U f5 [] a9,b9 U pairs [] w :=
  fun w hw=>G2 (hwf_inpw w hw)
 apply T1;apply I9;apply U4 hchk0 b6;intro l hl zs hz hp;obtain ⟨f,k⟩:=List.mem_filter.mp hl;have p:l.Sublist (j6 U f5 [] a9):=List.mem_sublists.mp f;obtain ⟨o,r⟩:=Bool.and_eq_true _ _ ▸ k;have i:(⟨0,0 - e6 l,l⟩:g7) ∈
   o8 m60 0 0 K [] U (j6 U f5 [] a9):=by
  unfold o8;have h1:=R2 (lanes:=[]) hK15 (fun _ h=>by cases h)
   (j6 U f5 [] a9) [] l p
   (by simpa using hnd_inpw) (by simpa using j)
   (by simpa using o) (by simpa [hm60,f6,j4] using r)
  rw [hm60];simpa [e6,a6,f6,j4] using h1
 have h:=List.all_eq_true.mp u ⟨0,0 - e6 l,l⟩ i;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Fl q (t m hm) zs hz hp
abbrev aF (x:ℕ):=Z (a1 x)
abbrev aN:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev bL:=0x820820820820820820820820820820820820
abbrev bR:=0x7ffffffffffffffffffffffff
abbrev di:=8726282760
abbrev dn:=17452565520
abbrev dp:=0x7ffffffff
abbrev dq:=1090785345
abbrev dr:=34905131040
abbrev ds:=0x20820820820820820
abbrev dt:=33294125023
abbrev du:=62417184362
abbrev dv:=0xfffffffffffffff
abbrev dw:=6302292373
abbrev dx:=2181570690
abbrev dy:=0xffffffffffffffff
abbrev dz:=0x7fffffffffffffff
abbrev dH:=29451093723
abbrev dI:=766774125
abbrev dJ:=4363141380
abbrev dK:=0x20820820820
abbrev dL:=0x800c15065474884c958a5cb38c3cd6986d981e85f
abbrev dM:=15208122
abbrev dN:=0xfffffffff
abbrev dO:=23628087318
abbrev dP:=16110060480
abbrev dQ:=0x7807c18028438848c578c7cd80e84f8908d17987d981a85b89c8dd
abbrev dR:=0xfffff
abbrev dS:=0x20820820
abbrev dT:=13897077
abbrev dU:=8652897
abbrev dV:=27923056202
abbrev dW:=0x820820820
abbrev dX:=3933135
abbrev dY:=12845105
abbrev dZ:=5371068821
abbrev ea:=7079643
abbrev eb:=0x20820
abbrev ec:=0x2812022431c42c018571975840d44c5935d289f8de
abbrev ed:=65446871100
abbrev ee:=31146116957
abbrev ef:=28056225354
abbrev eg:=22554084693
abbrev eh:=20401095872
abbrev ei:=0x7ffffff003801e003803c00700e07803807803c01c03c01c0700f0078002188204100100040102000
abbrev ej:=0x7fffff80000000000000000000000000000000000000000000000000003ff00000000000000000000
abbrev ek:=0x7fffff800000000000000000000000000000000000000000000000000002100000000000000000000
abbrev el:=0x7ff9000400401fffc200100000000000207ffc080083ffe08040fff8103c000801020803800e00070
abbrev em:=0x7ff8000000001fffc000000000000000007ffc000003ffe00000fff8003e000c00000007801e000f0
abbrev en:=0x7ff8000000001fffc000000000000000007ffc000003ffe00000fff8003c000800000003800e00070
abbrev eo:=0x44942521290a442488a48252caff9529491448a14a28a2462a8a28914248444910070021208410222
abbrev ep:=0x44942521290a442488a48252ca001529491448a14a28a2462a8a2891424844491018e021208410222
abbrev er:=0x44942521290a442488a48252ca001529491448a14a28a2462a8a28914248444910000021208410222
abbrev es:=0x4004007ffffffffffffffff88000040040040020020020020080080040000bb6e8080000000000000
abbrev et:=0x400400000000000000000000800004004004002002002002008008004000044910080000000000000
abbrev eu:=0x400400000000000000000000800004004004002002002002008008004000000000080000000000000
abbrev ev:=0x3003800e0060018006003807fffffffc3003001c01c0180180600600380200248478e284001081080
abbrev ew:=0x3003800e0060018006003800000000003003001c01c01801806006003802002483871c84001081080
abbrev ex:=0x3003800e0060018006003800000000003003001c01c01801806006003802002480000084001081080
abbrev ey:=0x2102084843ffe9081441208410442043ffa281121101100907ff44222090804002041070010820700
abbrev ez:=0x21020848400009081441208410442040002281121101100900004422209080b002041188010823800
abbrev eA:=0x210208484000090814412084104420400022811211011009000044222090800002041000010820000
abbrev eB:=0x1208909284a422907ffc490921288884908904442454493ff92412408904200100810410900038111
abbrev eC:=0x1208909284a42290400049092128888490890444245449200124124089042002e08104109001c4111
abbrev eD:=0x1208909284a4229040004909212888849089044424544920012412408904200000810410900000111
abbrev eE:=1835463
abbrev eF:=0x820427ffe109041210a0427ff914212024012009ffe049054108104042104000380004241c000444
abbrev eG:=0x820420002109041210a04200091421202401200800204905410810404210b0004600042462000444
abbrev eH:=0x820420002109041210a0420009142120240120080020490541081040421000000000042400000444
abbrev eI:=0x20820820820820820820
abbrev eJ:=0x1c00c007003000e007000c01c0600600c00e0031ffffffff803003800c01010080042080e31c4808
abbrev eK:=0x1c00c007003000e007000c01c0600600c00e003000000000003003800c010100800420809ce38808
abbrev eL:=0x1c00c007003000e007000c01c0600600c00e003000000000003003800c0101008004208080000808
abbrev eM:=0x47ff80100100020013fff804027ffc040023ffe00000000001000fffc1e00010001c00704208007
abbrev eN:=0x4000001001000200100000040200000400200000000000000100080000100008000200084208008
abbrev eO:=0x4000001001000200100000040200000400200000000000000100080000000000000000004208000
abbrev eP:=11799405
abbrev eQ:=0x7ff80000000000003fff800007ffc000003ffe000000000000007ffc1f00018001e0078000000f
abbrev eR:=0x7ff80000000000003fff800007ffc000003ffe000000000000007ffc1e00010001c00700000007
abbrev eS:=0x100040040000002001000000000002000000800800000804000001002000401020804001000080
abbrev eT:=0x100040040000002001000000000002000000800800000804000001000000001020800000000000
abbrev eU:=749731884
abbrev eV:=631507205
abbrev eW:=135266920
abbrev eX:=2884299
abbrev eY:=0x7ffffffffffffffff80000000000000000000000000000000000000ffff8000000000000000
abbrev eZ:=0x7ffffffffffffffff80000000000000000000000000000000000000bb6e8000000000000000
abbrev fa:=0x7ffc00000000000007ff000000000000001ffc00000000000000000f0007e0000007e000000
abbrev fb:=0x7ffc00000000000007ff000000000000001ffc000000000000000004000380000001c000000
abbrev fc:=0x7003801e003803c00700e07803807803c01c03c01c0700f007803de88204100100040102000
abbrev fd:=0x7003801e003803c00700e07803807803c01c03c01c0700f0078000088204100100040102000
abbrev fe:=56922213749
abbrev ff:=33294124992
abbrev fg:=1394868369
abbrev fh:=0x3ffe0000000000000000003ff8000000000000007ff0000000000f0000001f8000003f00
abbrev fj:=0x3ffe0000000000000000003ff8000000000000007ff00000000004000000070000000700
abbrev fk:=553650273
abbrev fl:=12848241
abbrev fm:=10226151
abbrev fo:=0x820820
abbrev fp:=0x68050608c21239881e6c15470cd2533d985f38268e3c36cf70458a7107455cb751
abbrev fq:=4719762
abbrev fr:=0x3ffff
abbrev fs:=0x3ffc000000000000000000000000001ff800000000000003e00000000001fc000
abbrev ft:=0x3ffc000000000000000000000000001ff80000000000000100000000000038000
abbrev fu:=1005326075
abbrev fv:=30072111132
abbrev fw:=29451093696
abbrev fx:=27924104858
abbrev fy:=23628088726
abbrev fz:=22554084672
abbrev fA:=221512512
abbrev fB:=19333120002
abbrev fC:=0x2c014644c5d27588de28110740d59371989f1422c844e5d475a8e02432c5
abbrev fD:=0x7fffffffc0000000000000000000000000000000007fffe00000000000
abbrev fE:=0x7fffffffc000000000000000000000000000000000478e200000000000
abbrev fF:=988286650
abbrev fG:=460064475
abbrev fH:=238551054
abbrev fI:=3408717
abbrev fJ:=0xff800000000000000000000000000000000000001fe000000000000
abbrev fK:=0xff80000000000000000000000000000000000000070000000000000
abbrev fL:=61083749888
abbrev fM:=55848206388
abbrev fN:=31146116928
abbrev fO:=22554170709
abbrev fP:=6817434
abbrev fQ:=954204216
abbrev fR:=323749075
abbrev fS:=13110450
abbrev fT:=0x6c16026437046807453cd30e5474884c958a5065cb85f7a0
abbrev fU:=0x800815064874c854958a5cb38c38d4d251369869981e81f
abbrev fV:=9701733
abbrev fW:=5768598
abbrev fX:=5506389
abbrev fY:=51544851552
abbrev fZ:=28998108891
abbrev ga:=21480079380
abbrev gb:=20401095891
abbrev gc:=17185113152
abbrev gf:=13962051584
abbrev gg:=0x820820820820820
abbrev gh:=14114112
abbrev gi:=10487952
abbrev gj:=0xffffffffffffff
abbrev gk:=0x3fffffffffffff
abbrev gl:=0x8004338c34f2d72121d529619425369865b81e7e1
abbrev gm:=0x1ffffffff8000000000000000000000007fffc000
abbrev gn:=0x1ffffffff800000000000000000000000631c4000
abbrev gp:=9439524
abbrev gq:=4294967700
abbrev gr:=4294967316
abbrev gu:=0xfffffffffffffffffffffffffffffffffffffff
abbrev gv:=0x3ffffffffffff
abbrev gw:=47994372096
abbrev gx:=33294251999
abbrev gy:=26178748416
abbrev gz:=23622321558
abbrev gA:=11012778
abbrev gB:=0xa28a289e9a28a28a28a279e79e7924924965
abbrev gC:=0x820820820820
abbrev gD:=0x7807c18028438848c578c7cd80e84f8908d1
abbrev gE:=9177280
abbrev gF:=817889328
abbrev gG:=8128479
abbrev gH:=715653162
abbrev gI:=4720170
abbrev gJ:=119275975
abbrev gK:=0xfffffffffffffffffffffffffffffffffff
abbrev gL:=0x41041041000041000000000001000001000
abbrev gM:=0x41041000001041041040041000041040001
abbrev gN:=0x41001041041041041041000041041001040
abbrev gO:=0x41000040000001000041041000000040000
abbrev gP:=0x40040001041041041040041041001001041
abbrev gQ:=0x40000041040000000001040041000000041
abbrev gR:=0x1041001041041041040001000001000001
abbrev gS:=0x1040040041000001001041040000041000
abbrev gT:=5377362197
abbrev gU:=0x41001040000041000000000000000000
abbrev gV:=0x1001001040040041000041040000040
abbrev gW:=866388113
abbrev gX:=805309488
abbrev gY:=766774080
abbrev gZ:=766771245
abbrev hB:=425984000
abbrev hC:=323749056
abbrev hE:=255591375
abbrev hG:=255590415
abbrev hH:=65431142460
abbrev hJ:=62174531136
abbrev hO:=61218229881
abbrev hQ:=61083746304
abbrev hU:=60269002792
abbrev hV:=57811406197
abbrev hW:=56720621620
abbrev hX:=55848209716
abbrev hY:=55848209664
abbrev hZ:=52613352561
abbrev ia:=32220120990
abbrev ib:=30541873152
abbrev ic:=28360312474
abbrev ie:=27923056192
abbrev ig:=26850100825
abbrev ii:=25775048264
abbrev ij:=24702092736
abbrev ik:=23997186070
abbrev il:=20719862995
abbrev im:=19333121026
abbrev io:=19332072594
abbrev ip:=18253612113
abbrev iq:=10907811840
abbrev ir:=9699365
abbrev it:=7866270
abbrev iu:=4981952
abbrev iv:=4195424
abbrev iw:=2359685
abbrev ix:=1573450
abbrev iy:=0x228a2
abbrev iz:=7518028224
abbrev iA:=7516193216
abbrev iB:=5371068800
abbrev iC:=5371068693
abbrev iD:=5368971541
abbrev iE:=5177868308
abbrev iF:=15445632
abbrev iG:=14683704
abbrev iH:=13634868
abbrev iI:=12586032
abbrev iJ:=12323823
abbrev iK:=11274987
abbrev iL:=1073483775
abbrev iM:=0xffffffff
abbrev iN:=0x238e38e1
abbrev iO:=0x7ffffffffffffffffffffff
abbrev iP:=954207800
abbrev iQ:=849348752
abbrev iR:=834931825
abbrev iS:=732695275
abbrev iT:=613419300
abbrev iU:=443025050
abbrev iV:=187432960
abbrev iW:=138937962
abbrev iX:=138937898
abbrev iY:=7340060
abbrev iZ:=3670926
abbrev ja:=2883595
abbrev jb:=1311045
abbrev jc:=0x289249259659e79259e7
abbrev jd:=0x1041040001001000040
abbrev je:=0x1041001000040040041
abbrev jf:=0x1040040000001001040
abbrev jg:=0x1001001041000001000
abbrev jh:=0x1000000041040000000
abbrev ji:=0x1000000000040000000
abbrev jj:=B 4094
abbrev jk:=B 4031
abbrev jl:=B 4079
abbrev jm:=B 3967
abbrev jn:=B 4063
abbrev jo:=B 2047
abbrev jp:=B 4030
abbrev jq:=B 2046
abbrev jr:=B 3839
abbrev js:=B 3070
abbrev jt:=B 3966
abbrev ju:=B 3039
abbrev jv:=B 4091
abbrev jw:=B 3583
abbrev jx:=B 2015
abbrev jy:=B 3582
abbrev jz:=B 2031
abbrev jA:=B 4093
abbrev jB:=B 3055
abbrev jC:=B 4087
abbrev jD:=B 4015
abbrev jE:=B 3999
abbrev jF:=B 3951
abbrev jG:=B 3807
abbrev jH:=B 3071
abbrev jI:=B 3935
abbrev jJ:=B 3835
abbrev jK:=B 3567
abbrev jL:=B 3551
abbrev jM:=[dx,dJ,di,dn]
abbrev jN:=[di,dr]
abbrev jO:=[dx,di,dn]
abbrev jP:=[dq,di,dr]
abbrev jQ:=[dq,di,dn]
lemma e1:a9.all (fun x=>(Nat.land x U==x)&&(x != 0)&&(x != U))=true:=by decide +kernel
lemma e4:a9.Nodup:=by decide +kernel
abbrev En:List (ℕ×ℕ):=[]
abbrev Eo:List (ℕ×ℕ):=[]
abbrev Ep:=[(1430,5)]
abbrev Eq:List (ℕ×ℕ):=[]
abbrev Cw:=[(gp,5)]
abbrev Cx:List (ℕ×ℕ):=[]
abbrev Cy:=[(fq,5)]
abbrev Cz:=[(1430,5)]
abbrev Da:List (ℕ×ℕ):=[]
abbrev Db:=[(hQ,6),(60144225792,5),(61069069824,5)]
abbrev Dc:=[(hQ,6),(52626197568,6),(44711283264,6),(35995781184,6),(61203287616,6),(53435436096,6),(44034165312,6),(fL,8)]
abbrev Dd:=[(jb,5)]
abbrev De:List (ℕ×ℕ):=[]
abbrev Df:List (ℕ×ℕ):=[]
abbrev Dg:=[(12483,4)]
abbrev Dh:=[(hC,6),(318768339,5)]
abbrev Di:=[(gX,5),(fQ,7),(851971250,8),(988286592,8),(715653120,5)]
abbrev Dj:=[(3185,4),(dY,5)]
abbrev Dk:=[(eE,7),(dU,5),(9701696,5),(gE,5),(jb,5),(2405,5),(455,5),(9177315,7)]
abbrev Dl:=[(fq,5)]
abbrev Dm:=[(3640,5),(iG,7),(fS,7),(gA,6)]
abbrev Dn:=[(fq,5)]
abbrev Do:=[(fP,8)]
abbrev Dp:=[(fP,8)]
abbrev Dq:=[(iG,7),(fS,7),(fq,5),(6293016,5)]
abbrev Dr:List (ℕ×ℕ):=[]
abbrev Ds:=[(dY,5),(iI,5),(dU,5)]
abbrev Dt:=[(fl,8)]
abbrev Du:=[(fk,5),(gA,6),(gH,6)]
abbrev Dv:=[(dM,9),(gX,5),(fk,5),(dY,5),(dU,5),(3640,5),(gA,6),(gH,6),(2665,5),(iR,9),(iS,9)]
abbrev Dw:=[(fu,12)]
abbrev Dx:=[(dU,5),(jb,5),(2405,5)]
abbrev Dy:=[(fX,6),(3185,4),(ir,5),(3380,5),(2405,5),(iH,7),(fl,7),(dY,5),(gp,5),(fV,8)]
abbrev Dz:=[(fX,6),(3185,4),(ir,5),(3380,5),(2405,5),(iH,7),(fl,7),(dY,5),(gp,5),(dU,5)]
abbrev Ea:List (ℕ×ℕ):=[]
abbrev Eb:List (ℕ×ℕ):=[]
abbrev W4:=[(6817408,5),(1690,5)]
abbrev W5:=[(fz,6)]
abbrev W6:=[(fv,6),(fx,7),(ij,8),(fN,8),(gb,6)]
abbrev W7:=[(fG,10)]
abbrev W8:=[(dM,9)]
abbrev W9:=[(fG,10)]
abbrev X0:List (ℕ×ℕ):=[]
abbrev X1:=[(ga,4)]
abbrev X2:=[(fq,5),(1430,5),(dO,5)]
abbrev X3:=[(715,5),(eX,6),(iu,5)]
abbrev X4:=[(iU,8)]
abbrev X5:=[(fR,8),(hB,5),(gy,5),(27269531200,8),(ic,9),(il,8),(408946176,5)]
abbrev X6:=[(fl,7),(dU,5),(6553625,5),(dY,5),(2665,5)]
abbrev X7:=[(14945913,9)]
abbrev X8:=[(fw,10)]
abbrev X9:=[(iq,5),(hB,5),(iV,5),(gy,5),(hC,6),(20719862976,6)]
abbrev Y0:=[(il,8),(iU,8),(fR,8),(gy,5),(hC,6),(iV,5),(hB,5),(iq,5),(fw,9)]
abbrev Y1:=[(fX,6),(ga,4),(ip,4)]
abbrev Y2:=[(fX,6)]
abbrev Y3:=[(9177315,7),(dU,5),(715,5),(ja,4),(2665,5)]
abbrev Y4:=[(dT,9),(eg,8),(dY,5),(3380,5),(fM,6),(hZ,6),(fX,6),(ga,4),(ip,4),(52626197617,9),(hX,9)]
abbrev Y5:=[(fe,11)]
abbrev Y6:=[(eX,7),(715,5),(6817408,5),(iu,5),(1690,5),(4981971,7)]
abbrev Y7:=[(fx,7),(eh,5),(11811160768,5),(gb,7),(11814044352,7),(ea,9)]
abbrev Y8:=[(eX,7),(715,5),(iZ,6),(455,5)]
abbrev Y9:=[(iG,7),(gX,5),(iI,5),(gF,5),(3640,5)]
abbrev Z0:=[(dX,9),(1690,5),(fP,8),(715,5),(455,5),(6030807,9)]
abbrev Z1:=[(fI,7),(455,5),(715,5),(eE,7)]
abbrev Z2:=[(eP,9),(749731840,5),(613416996,5),(221511680,5),(85197120,5),(eU,7),(fA,7)]
abbrev Z3:=[(fV,8)]
abbrev Z4:=[(fm,9),(dX,9),(ir,5),(715,5),(455,5),(eP,9),(iK,9)]
abbrev Z5:=[(ia,10)]
abbrev Z6:=[(fZ,10)]
abbrev Z7:=[(dP,9)]
abbrev Z8:=[(dP,9)]
abbrev Z9:List (ℕ×ℕ):=[]
abbrev Aa:=[(fI,6),(eE,6),(iZ,6),(eX,6)]
abbrev Ab:List (ℕ×ℕ):=[]
abbrev Ac:=[(iz,6),(ij,8),(fz,6),(fN,8),(gf,5),(iA,5),(dP,8)]
abbrev Ad:=[(dP,8)]
abbrev Ae:List (ℕ×ℕ):=[]
abbrev Af:=[(fW,5)]
abbrev Az:=[(fv,6),(fz,6),(fN,8),(gf,5),(fI,6),(ig,6),(iY,4)]
abbrev Ba:=[(fv,6),(gf,5),(fz,5),(ig,6)]
abbrev Ag:=[(gf,5),(iA,5),(dP,8),(ff,9),(24702092759,9),(ee,9),(15036056448,6)]
abbrev Ah:=[(dt,11)]
abbrev Ai:=[(eg,8)]
abbrev Aj:=[(iF,9)]
abbrev Ak:=[(fH,6)]
abbrev Al:=[(dO,4)]
abbrev Am:=[(iY,4),(11534380,4),(14680120,4),(fM,6),(eU,7),(fQ,6),(fv,6),(ib,6),(gw,6),(hW,7),(hH,5)]
abbrev An:=[(iY,4),(11534380,4),(14680120,4),(fM,6),(eU,6),(fQ,6),(fv,6),(ib,6),(gw,6),(hW,7),(hH,5)]
abbrev Ao:=[(eE,6)]
abbrev Ap:=[(hG,7),(fH,6),(dX,8),(238551040,4),(187433664,6),(fA,6),(gJ,7)]
abbrev Aq:=[(eU,6),(fk,5),(gp,5),(dU,5),(gY,7)]
abbrev Ar:=[(eE,6),(gE,5),(455,5)]
abbrev As:=[(eU,6),(fA,6),(eP,8)]
abbrev At:=[(fA,6),(fI,6),(fk,5),(dU,5),(gZ,7)]
abbrev Au:List (ℕ×ℕ):=[]
abbrev Av:=[(fA,6),(eU,6),(fI,6),(gZ,7),(gY,7),(fV,6),(eP,9)]
abbrev Aw:=[(fA,6),(eU,6),(fI,6),(gZ,7),(gY,7),(fV,6)]
abbrev Ax:=[(fO,8),(dX,8),(15445690,9),(ed,9),(gh,9),(dI,9),(eX,6),(iZ,6),(fM,6),(fv,6),(fH,6),(ir,5),(3380,5),(2405,5),(dY,5),(dU,5),(gp,5),(1430,5),(12483,4),(443023386,6),(fk,5),(51539610672,5),(gF,5),(6553625,5)]
abbrev Ay:=[(fM,6),(gw,6),(dX,8),(ed,9),(iz,6),(hZ,6),(13581504,8),(13372659,8),(15732540,8),(16361718720,9),(1022611200,9),(49085156160,9),(688036416,5)]
lemma b4:((((((((((aF 0x64770a74b6c9688606 gH gA jq jq)&&(aF 0x65c4d60627c43501ca0a001e1630e1 hQ gH jx jq))&&(aF 0x10010328628940c40f59259571871b89e8a1 1430 455 jj jj))&&(aF 0x8c12c44435c27407cd1d08d17cf4ce64c78718a74b64948860685985c8dd7db55a7d88937d68d77957d485281f862 52626197568 fW jo jj))&&((((aF 0x8c12c44437425c07cd1d08d17cf64e4cc78718a5cb4c960848689949c5dd79b49a5988538568d77d57947d281f862 44711283264 fW jo jj)&&(aF 0xc01033cc40f2d72522951962141d32dd29819b25c21a1d92e319e2612a22201df246289 dU gF jj jj))&&(aF fU gp dU jj jj))&&(aF 0x7c18848c58437828007cd8908d184f80e78c64770a74b6c96086864d959c5dd55b49a5184947a0 35995781184 iT jn jj)))&&((((aF 0x8c12c44437425c07cd1d08d17cf64e4cc78718a5cb4c960848681961c81b51889349679585f 61203287616 io jo jj)&&(aF 0x8c12c44437425c07cd1d08d17cf64e4cc78718a5cb4c96084868594dc8dd7db7da5588135568d78557d47d289f7a1 53435436096 gz jo jj))&&(aF 0x8c12c44435c27407cd1d08d17cf4ce64c78718a74b64948860689961c79b59a81349681585f 44034165312 gz jo jj))&&(aF 0x1408c15c24432c474574678748830974a60b8cc7cd4ce7cf79065161289359479575671771881975a89b81e85f8e2 60144225792 dO jx jt)))&&((((aF 0x1408c17424432c45c55c67876083095ca48b8cc7cd64e7cf7904d14d28536d47d58d67d775881981b75c81d85e89f 61069069824 dO jx jt)&&(jx.all (fun a=>jo.contains a)))&&(jx.all (fun a=>jn.contains a)))&&(d9 hJ 9 13 jx)))&&(((((((aF 0x1412c44455c37428c044d1d04cf64e7cc2c75897088865d959c4dd55b55a8585158128df821 gX 1430 jo jj)&&(aF 0x48018148230360478550620748838968a80b4cc48d50e48f6507d15525136d68576d86996da89d85e81f860 jb 455 jk jj))&&(jp.all (fun a=>jk.contains a)))&&(aF 0x7406017026c36446856867476486c960a70b70c68d60e6cf7506515d25d35945d665871975a75c8de8df8a08e2 fQ fI jz jp))&&((((aF 0x6816426c370460074538d20751381f hC fX jl jj)&&(aF 0x1814826033047854c864934a7cb48c4cd50e68f5108116126535546d569685771b89d8608a1 12483 1235 a9 a9))&&(aF 0x1816023034847856483494ca7cb48c4cd70e40f5908916126536947156968176da85d8608a1 318768339 29127 a9 a9))&&(aF ec 851971250 fR jl jl)))&&((((aF 0x4c14c23431c46407c55d97da45b2dc7588dd50d4ce4cf2107cc8115475084c94ca80684b59355485289785f8a08de 988286592 fR jo jl)&&(aF 0x6406c17426036847054c65475c848950a58b6cc60d70e64f7506915525535945d67de85f8e08e2 715653120 455 jl jj))&&(jz.all (fun a=>jo.contains a)))&&(jz.all (fun a=>jl.contains a))))&&((((d9 fF 9 13 jz)&&(aF 0x1411421432c72c82c944d44e44f5d35d45d575975a75b8df8e08e1 3185 1235 a9 a9))&&(aF 0x1411431442c72c92ca44d44f4505d35d55d675975b75c8df8e18e2 2405 455 jj jj))&&(aF 0x210030e40c61a7185495cb4c748858650a5945927a089e dY 2405 jj jj))))&&(((((((aF 0x3016027834841853063476487c94ca34b78c3cd6ce84f5507d16126d369481569665781971a89b89d8a08e1 eE fl jk jj)&&(aF 0x3031856014827842516cd54e8501dd4da7dc5c88ca816 dU 2405 jk jj))&&(aF 0x3014826037841853063474c86497ca34b60c3cd54e6cf85065155369581669779885981a71b89c7dd85f8e2 455 dU jk jj))&&(aF 0x48048c4c14cd5c22c814e45475a8e04432c95cf15575b8e11442ca4505d675c8e25c55d1 gE 455 jk jk))&&((((aF 0x20738d08169981f51320a39008469c822516 9701696 gE jk jk)&&(aF 0x3014826037841854475c87498ca4ce64f7d069581685c 2405 dU jk jj))&&(aF 0x4804c15c22c844e15475a8e01432c944f5d575b8e15c42ca45015675c8e2 9177315 eE jk jk))&&(aF 0x2c014644c5d27588de28110740d59371989f20210328940f59571b8a1284 dT fm jo jk)))&&((((d9 dT 8 13 (B 2039))&&((B 2039).all (fun a=>jo.contains a)))&&(aF 0x3001814826033047853464c864934a7cb38c4cd50e68f4908116926535546d561685769871b89d81e8608a1 715 fq jk jj))&&(aF fC 3640 715 jo jk)))&&((((aF 0xc13cd54758a5cb4c95084866d985f iG fS jj jj)&&(jq.all (fun a=>jo.contains a)))&&(jq.all (fun a=>jj.contains a)))&&(jt.all (fun a=>jj.contains a)))))&&(((((((aF 0xc14865475084c958a5cb3cd6d985f fP fP jy jt)&&(aF 0xc10c24865474c850958a5cb3cd3ce5135546d96da85f860 6293016 fq jj jj))&&(jj.all (fun a=>a==dx||jt.contains a)))&&([dx,di,dr].all (dx::jN).contains))&&((((jj.all (fun a=>a==di||jy.contains a))&&(jN.all (di::[dr]).contains))&&(jj.all (fun a=>a==dr||jq.contains a)))&&([dr].all (dr::[]).contains)))&&((((aF 0x4435c17422c08c454d6ce24c85055b5dd4d94da1d87dc48748878a51381681f fk 2405 jo jj)&&(aF 0x2c014644c5d27588de1412c744d5d37598df2c214844e5d475a8e02431442ca4505d675c8e22c5 2665 715 jo jk))&&(d9 iL 12 13 (B 2042)))&&((B 2042).all (fun a=>jq.contains a))))&&((((aF 0x8439051669c82220a ir dY jj jj)&&(aF 0x14144d2c77595d38df 3380 1430 jj jj))&&(aF fU iH fl jj jj))&&(jp.all (fun a=>jj.contains a)))))=true:=by decide +kernel
lemma b8:((((((((((jj.all (fun a=>a==dq||jp.contains a))&&([dq].all (dq::[]).contains))&&(aF 0x3003413823c3404445 gh dT jv jj))&&(d9 gh 8 13 (B 2043)))&&(((((B 2043).all (fun a=>jv.contains a))&&(d9 dT 8 13 (B 2045)))&&((B 2045).all (fun a=>jo.contains a)))&&(d9 dT 8 13 jq)))&&((((d9 dT 8 13 jo)&&(aF 0x800c15065474884c958a5cb48c4cd50e54f5905d16926d361465571675781e85f fH eX a9 a9))&&(aF 0x8438c58818027c078440d40c85b8dd79981a8987dc8498cb7c780878688a59359289f89e fv fH a9 a9))&&(aF 0x4c634c0406581de7d25473cd0c16d925f85324b3d10c56dd86355758a5a25483ce0c26da260854849561 6817408 eh jm jk)))&&((((aF 0x1c004634c4d26587de28110740d59371989f28210840e59471a8a02432c5 1690 715 jm jk)&&(aF 0x2811c42c524320218040d71959389f fx fx jH jm))&&(aF 0x58388528110240070454f85124d58e54c6d051b81d21971a5985c98cb8c788884680a4957978537e3 fz gH ju jq))&&(aF dL ij fN ju ju)))&&(((((((aF 0x7807c18028838448c528940f7927d38148558968d77987d981a89b85c8dd gb eX a9 a9)&&(ju.all (fun a=>jH.contains a)))&&(d9 dt 10 13 ju))&&(aF ec fG fF jD jz))&&((((aF 0x3c00c18422435446c540654788828958a70b38c84d80e88f5106918525937d465781889979a7db85c81d8e0 fG fF jw jj)&&(jK.all (fun a=>jw.contains a)))&&(aF 0x6c560074370468264175160c6cf71068e64d5576dd86324b hB dY jl jj))&&(aF 0x6c37456416826007046cf75164d68e60c7108498cb7c780878688a gy 6293016 jl jj)))&&((((aF 0x10058128288340470540648740878930a60b58c4cd48e7cf4d065159251381569789881979a85b7dc85d7de8a08e1 ga ja js jp)&&(js.all (fun a=>jj.contains a)))&&(aF fT 27269531200 fy jB js))&&(aF 0x49e4df5e35a2520561 iu eh jk jk)))&&((((aF 0x6406c660c71269875e4c154770d5935195df7023c868e41446058358940f11571b16158a7102e25c55cb751 iU ea jl jk)&&(aF 0x7927d38148558968d7 il fR jl jl))&&(aF 0x6006c16426837047454865474c850958a5cb60c68d6ce64f71075151355485f860 408946176 fq jl jj))&&(jB.all (fun a=>jl.contains a)))))&&(((((((aF 0xc53d15576dd86324b 6553625 dY jj jj)&&(aF 0x1412c744d5d37598df1422c844e5d475a8e01442ca4505d675c8e2 2665 715 jk jk))&&(aF 0x6403427c31c44c56c67c73c884984a54b68c80f8105116126536947956d66177588db79c8a1 fw hO jF jp))&&(aF 0x6c560074364470268175160c6cf69064e70d5574d64d46dd8637e27e024b1ca1c8 iV dY jl jj))&&((((aF 0x6c168270364460074571971b3cd40f5475085894ca4865cb8538148957d67928d7 iq fq jl jj)&&(aF 0x6816426c370460074538d2078137d48558967928d7 20719862976 fX jl jj))&&(jl.all (fun a=>a==dx||jF.contains a)))&&([dq,dx,di,dn].all (dx::jQ).contains)))&&((((jl.all (fun a=>a==dn||jB.contains a))&&(jQ.all (dn::[dq,di]).contains))&&(jl.all (fun a=>a==di||jK.contains a)))&&([dq,di].all (di::[dq]).contains)))&&((((jl.all (fun a=>a==dq||jD.contains a))&&(d9 dH 10 13 jB))&&(aF 0x4804c15c25835445052c828944e40f75a71b8e08a1 it dM jC jj))&&(d9 it 8 13 (B 3063)))))&&((((((((B 3063).all (fun a=>jC.contains a))&&(aF 0x2962901d31cd61a1947a000248e30831218c2d72d125524f ip ga js js))&&(jj.all (fun a=>a==dn||js.contains a)))&&([dn].all (dn::[]).contains))&&((((aF 0x8c38458818027c078444f40d40c85b8dd79981a8987dc8c984b7c780878688a5d559359289f89e fM fH a9 a9)&&(aF 0x7808c17c28838048452c72c82892ca44d44e40f4507928538d48157d689779889985a7db8dc81d81f8a08e18e2 hZ eX a9 a9))&&(aF 0x1005814028837042852865c74488c974a70c48d70e78f6107516125137148156967576987197db89e81f8a0 hX iK js jp))&&(aF 0x2961d361a1947a000230e4882d7255 52626197617 hX js js)))&&((((d9 hV 11 13 (B 3066))&&((B 3066).all (fun a=>js.contains a)))&&(d9 gh 8 13 (B 3067)))&&((B 3067).all (fun a=>jv.contains a))))&&((((aF 0x1852c02431c42022813113504974d661d65c7a37e2 ea dM jA jj)&&(d9 ea 8 13 (B 3069)))&&((B 3069).all (fun a=>jA.contains a)))&&(d9 dT 8 13 js))))=true:=by decide +kernel
lemma d0:((((((((((aF 0x3406427c31c44c530634760878930a48b38c64d68e80f6105118127d36d485579685771a89b79d89e8a08e1 eX fS jm jj)&&(aF 0x1c004634c4d26587de2022432842c5 715 715 jm jk))&&(aF 0x4c634c0406581de7d27c74df5cb5e358a5a2508520549561 iu eh jm jk))&&(aF 0x4804c150258328940f11571b8a15c5 4981971 eX jm jm))&&((((aF fC dM ea jH jm)&&(d9 dM 8 13 jH))&&(aF 0x7c634c0406581de4d28cb88a808849 eh eh jm jk))&&(aF 0x407c13424c31c46457c67873084897ca60b34c80d50f8106914d28538566d779889981a85b7dc7dd89e8df 11811160768 fq jm jj)))&&((((aF 0x7c16423431c44c07c581939b21c51881d84d25054c85178750854918a4864cb8934967978df gb fS jm jj)&&(aF 0x407c13426431c44c57c67873086097ca48b34c80d68f8105116528536946d56166d779889981a71b7dc79d85e8df 11814044352 fS jm jj))&&(aF dL ia fZ jw jm))&&(d9 ia 9 13 jL)))&&((((jL.all (fun a=>jw.contains a))&&(d9 fG 9 13 jK))&&(d9 it 8 13 (B 3575)))&&((B 3575).all (fun a=>jC.contains a))))&&(((((((aF 0x25b2dd1d921a19829c iZ fH a9 a9)&&(jt.all (fun a=>jm.contains a)))&&(aF 0x453404c31c46427c17d17cc5cf2d074e8cd8d77d27d519661479365d65865b21c8197a37e12621cb1c61c9 6030807 iP jt jq))&&(aF gl gG gG jy jt))&&((((d9 gG 10 13 (B 3578))&&((B 3578).all (fun a=>jy.contains a)))&&(aF 0x3414044453c3382300 iF dM jv jj))&&(d9 iF 8 13 (B 3579))))&&(((((B 3579).all (fun a=>jv.contains a))&&(d9 ea 8 13 (B 3581)))&&((B 3581).all (fun a=>jA.contains a)))&&(d9 fP 7 13 jy)))&&((((d9 fG 9 13 jw)&&(aF 0x8008417827c38848c55065474884c958a5cb78c7cd80e84f8908d181885979a7db89c8dd dP dX jG jp))&&(d9 dP 8 13 jG))&&(aF dL eP fm jr jk))))&&(((((((aF 0x50620c38009881e69254724d3c10d985f6d35cb5d15c55dd68a51020439c8220966c854e2423da8600d4 749731840 gE jr jk)&&(aF 0x50568038308480220149160c60f69078e18d7527555168d42d36d879c85a25982229f24620a 613416996 dY jr jj))&&(aF fp 221511680 455 jr jk))&&(aF 0x20050168268338480548760860930a78b48c4cd64e50f4d07d16125536d46956d68576d971a89d85f8a08a1 85197120 455 jr jj))&&((((aF 0x3810845052036828003904d11cf64e7cc4c750a5cb5c97488c669c59d51b898557852822863 eU iH jr jj)&&(aF fp fA eE jr jk))&&(d9 dI 9 13 (B 3823)))&&((B 3823).all (fun a=>jr.contains a))))&&((((d9 it 8 13 (B 3831))&&((B 3831).all (fun a=>jC.contains a)))&&(aF 0x3803c13023434044455065474884c958a5cb6986d981e85f 12516288 iJ jJ jp))&&(d9 12516288 10 13 (B 3834))))&&(((((B 3834).all (fun a=>jJ.contains a))&&(d9 gh 8 13 jJ))&&(jJ.all (fun a=>jv.contains a)))&&(d9 eP 8 13 (B 3837)))))&&((((((((B 3837).all (fun a=>jr.contains a))&&(d9 eP 8 13 (B 3838)))&&((B 3838).all (fun a=>jr.contains a)))&&(d9 eP 8 13 jr))&&((((d9 fZ 9 13 jI)&&(jI.all (fun a=>jm.contains a)))&&(d9 fw 9 13 jF))&&(d9 ea 8 13 (B 3959))))&&(((((B 3959).all (fun a=>jm.contains a))&&(d9 gG 10 13 (B 3962)))&&((B 3962).all (fun a=>jt.contains a)))&&(d9 iF 8 13 (B 3963))))&&(((((B 3963).all (fun a=>jv.contains a))&&(d9 ea 8 13 (B 3965)))&&((B 3965).all (fun a=>jA.contains a)))&&(d9 fP 7 13 jt))))=true:=by decide +kernel
lemma d4:((((((((((d9 ea 8 13 jm)&&(aF dQ dP dX jE jp))&&(d9 dP 8 13 jE))&&(d9 fG 9 13 jD))&&((((d9 fm 8 13 (B 4023))&&((B 4023).all (fun a=>jk.contains a)))&&(d9 iJ 10 13 (B 4026)))&&((B 4026).all (fun a=>jp.contains a))))&&((((d9 gh 8 13 (B 4027))&&((B 4027).all (fun a=>jv.contains a)))&&(d9 ea 8 13 (B 4029)))&&((B 4029).all (fun a=>jA.contains a))))&&((((d9 dX 8 13 jp)&&(d9 fm 8 13 jk))&&(aF 0x8457808c38048827c18d178c84f89080e7cd55751685d7988db81c89a7d924b20a gf dY jn jj))&&(aF 0x7807c18028438848c578c7cd80e84f8908d17927d38148558968d77987d981a85b89c8dd iA 455 jn jj)))&&(((((((aF dL fI eE a9 a9)&&(aF dQ dP dX a9 a9))&&(aF dQ iz eE a9 a9))&&(ju.all (fun a=>jn.contains a)))&&((((jn.all (fun a=>a==dn||ju.contains a))&&(aF 0x805012023838046856865c72c84498ca74b74c48d68e74f7906118125938d47958967178d889971a81b7dc89d7de8e08a1 hY fW a9 a9))&&(aF 0x3111a300578b49761d2a222030f7a100318949561b30d19f001787493619 fz hY a9 a9))&&(aF 0x6c174264370468060561a7583cd44e44c5475c84c958a50648b8538d47d589681279785f fL fy a9 a9)))&&((((aF 0x3054403c340438234161174c6cf71068e64d49761d1a32de2612a22201df ig fL a9 a9)&&(aF 0x800c15065474884c958a5cb48c4cd50e54f5905d15125536986d981e85f iY 1235 a9 a9))&&(aF gl 24702092759 ee jn jn))&&(aF 0x80050608c21239869e8415470cd2533d96df68280e6c384f88458a89089c8c55cb8d18dd 15036056448 eX a9 a9)))&&((((jn.all (fun a=>a==dq||jE.contains a))&&([dq,dx,dJ,di,dn].all (dq::jM).contains))&&(jn.all (fun a=>a==dJ||jG.contains a)))&&(jM.all (dJ::jO).contains))))&&(((((((jn.all (fun a=>a==dx||jI.contains a))&&(jO.all (dx::[di,dn]).contains))&&(jn.all (fun a=>a==di||jL.contains a)))&&([di,dn].all (di::[dn]).contains))&&((((d9 gx 11 13 jn)&&(d9 dH 10 13 jl))&&(d9 it 8 13 jC))&&(aF 0x3003413823c3404445 fO fO jv jj)))&&((((aF 0x5405014824c35c45854c648754850958a5cb50c54d4ce48f5d05916d86996da75c85e81f8608e2 11534380 1235 a9 a9)&&(aF 0x5405814824c35c45054c65c754858950a48b58c50d4ce5cf4905515d25d35945956d87196da71b75c85e89f8608a18e2 14680120 1235 a9 a9))&&(aF 0x6c17426437046806053d945a35b41c39831d24d2ce1cf29020c1915475c84c958a50648b5534945d285f8e08de eU eE a9 a9))&&(aF 0x10210040e40c71a7182882865945928a089e fQ eU a9 a9)))&&((((aF 0x8818028437c47808c57197cd80e84f89078c8d18878088497ca7868cb593 ib fH a9 a9)&&(aF 0x8c57808438048827c18d178c84f89080e7cd51669c82220a gw fQ a9 a9))&&(aF 0x70088110258328440560678770848960a30b64c7cd88e4cf7907d17528d37945d56567d769881979b89d85f hW hG a9 a9))&&(aF 0x28088170240358578760830948b78c7cd64e7cf8904d17928536d47d58967d781981b81d8df hH ik a9 a9))))&&(((((((a9.all (fun a=>a==dJ||jr.contains a))&&([dJ].all (dJ::[]).contains))&&(aF 0x6406c16027036847454c654748858950a5cb6cc70d64e68f6107515525935945957186996da71b7de85f8608a1 238551040 1235 a9 a9))&&(aF 0x6c160268370464074569961b3cd30e30f54748850958a4c65cb51349585f7a07a1 187433664 eE a9 a9))&&((((aF fT fA eE a9 a9)&&(aF gD 16361718720 hE a9 a9))&&(aF 0x2812022431c42c01857197581cd20e24f29018c2d12872c65935d289f8de 1022611200 hE a9 a9))&&(aF 0x4437412c25c08c46cd24e54c8501da4d87dc50680a796 gp 2405 jo jj)))&&((((aF 0x4437415c22c08c46cd54e24c8504da1d87dc48878a816 dU 2405 jo jj)&&(aF 0x48018160248330478550620768860938a80b4cc68d64e50f6907d15526136d46d685785881975a79b7dc8dd81f8e2 gY gJ a9 a9))&&(aF 0x1c03426437c44c530860978a48b68f8105117558d685c gE dU jm jj))&&(aF 0x1c03414c26437c434530748860978a30b60c3cd54e6cf85065155369581669779885981a71b89c7dd85f8e2 455 dU jm jj)))&&((((aF dL eP fm jw jm)&&(aF 0x30318548160278425154d6ce85055b1dd4d94da4987dc5c75c88ca51381681f fk 2405 jk jj))&&(aF 0x5c01417422c34448c550674768868938a80b4cc8cd64e74f8d07d15528136d469575685769885981c79d8e2 gZ gJ a9 a9))&&([dq,dJ,di,dr].all (dJ::jP).contains))))=true:=by decide +kernel
lemma i7:(((((((a9.all (fun a=>a==dq||jk.contains a))&&(jP.all (dq::jN).contains))&&(a9.all (fun a=>a==di||jw.contains a)))&&(a9.all (fun a=>a==dr||jo.contains a)))&&((((aF gD 49085156160 dI a9 a9)&&(aF 0x4804c15c25835045452c82892ca44e40f4505545d675a71b75c8e08a18e2 13372659 dX a9 a9))&&(aF 0x4043413823004453c3 13581504 13372659 a9 a9))&&(aF ec 15732540 dX a9 a9)))&&((((aF 0x10058628c71241889e0c154724d6d33d985f10270858e41429a8a06c954f40a7107165cb5d1757 443023386 eX a9 a9)&&(aF 0x14604c0920d811e1412c72cd21325929f0c274824e6946da7201434492cf4552db4211445ca7502d645c2e28cb5d1 fk 455 jj jk))&&(aF 0x14144d2c77598d38967d7855814792 51539610672 fq jj jj))&&((B 4090).all (fun a=>jv.contains a))))&&(((((B 4090).all (fun a=>jj.contains a))&&(d9 gh 8 13 jv))&&(d9 ea 8 13 jA))&&((d9 dT 8 13 jj)&&(aF 0x8d174b7578503e20c46ca25655c78e32000260819449a5496d530d79f00148761319978c 688036416 hY a9 a9))))=true:=by decide +kernel
lemma m3:(((((((b5 gA 10487936 524842 dR 0 0 5 En)&&(b5 455 389 66 255 0 0 4 Eo))&&(b5 fW 404 5768194 dR 32 32 5 Ep))&&(b5 gF 813694992 4194336 255 0 0 4 Eq))&&((((b5 iT 612370692 1048608 4095 32 32 5 Cw)&&(b5 fq 144 4719618 255 0 0 4 Cx))&&(b5 io 144 19332072450 4095 32 32 5 Cy))&&(b5 gz gq 19327353858 dR 32 32 5 Cz)))&&((((b5 dO gr fB fr 0 0 4 Da)&&(b5 fL 815794176 60267955712 dp eb 0x228a1 7 Db))&&(b5 hJ 1906575360 60267955776 dy gC 0x8638e38e38e3 9 Dc))&&(b5 fI 2359557 1049160 dR 32 33 6 Dd)))&&((((b5 fX 262421 5243968 dR 0 0 5 De)&&(b5 1235 145 1090 511 0 0 3 Df))&&(b5 29127 20869 8258 fr 32 32 4 Dg))&&(b5 fR 319029393 4719682 dp 2080 2209 7 Dh)))=true:=by decide +kernel
lemma m4:(((((((b5 fF iQ iX dy dS 0x248618a4 9 Di)&&(b5 fl 8652817 iv dR 2080 2146 6 Dj))&&(b5 fm 8653189 1572962 dp gC 0x8638e38e38e1 8 Dk))&&(b5 fS 8390800 4719650 dR 32 33 6 Dl))&&((((b5 dM gi gI dp fo 0x8a1863 8 Dm)&&(b5 fP 2097296 4720138 fr 32 34 7 Dn))&&(b5 dM gi gI dp 32 32 8 Do))&&(b5 dM gi gI dp 32 32 8 Dp)))&&((((b5 dM gi gI dp fo 0x8e3861 8 Dq)&&(b5 iI 8390672 4195360 511 0 0 4 Dr))&&(b5 fl 8652817 iv dR eb iy 7 Ds))&&(b5 iR 830736401 iv iM 32 32 8 Dt)))&&((((b5 iS 597952641 134742634 dz eb 0x228a3 8 Du)&&(b5 fu gW iW bR ds 0x228a69659a69a69a2 11 Dv))&&(b5 iL 933497237 139986538 gK 32 32 12 Dw))&&(b5 fV 8653061 1048672 fr eb iy 7 Dx)))=true:=by decide +kernel
lemma m5:(((((((b5 dT 8653077 5244000 dp gg 0x8238e18638e3922 8 Dy)&&(b5 dT 8653077 5244000 dp gg 0x8e38e18638e3922 8 Dz))&&(b5 eX 2359425 524874 dR 0 0 5 Ea))&&(b5 eh 1073741952 19327353920 255 0 0 4 Eb))&&((((b5 fx 2097296 27922007562 0x7ffffff 2080 2145 6 W4)&&(b5 fN 5371068672 25775048256 dp 32 33 7 W5))&&(b5 dt dZ dV bR dS 0x248a28e4 10 W6))&&(b5 dH fg ef bR 32 32 10 W7)))&&((((b5 fF iQ iX dy 32 32 9 W8)&&(b5 dH fg ef bR 32 32 10 W9))&&(b5 ja 2359297 524298 511 0 0 3 X0))&&(b5 dO gr fB fr 32 32 4 X1)))&&((((b5 fy gq im dp eb iy 7 X2)&&(b5 ea 2359441 4720202 dp eb 0x22862 7 X3))&&(b5 ic 304087184 28056225290 gv 32 32 8 X4))&&(b5 dH fg ef bR dK 0x258a18a5962 10 X5)))=true:=by decide +kernel
lemma m6:(((((((b5 14945913 10749969 4195944 dN dS iN 8 X6)&&(b5 hO 1084491793 60133738088 dz 32 32 9 X7))&&(b5 dH fg ef bR 32 32 10 X8))&&(b5 fw 1394868352 28056225344 dz dW 0x8a28e38e3 8 X9))&&((((b5 dH fg ef bR 0x20820820820820 0x219659649628a2 10 Y0)&&(b5 eg iD gc dp eb 0x238e1 7 Y1))&&(b5 eg iD gc dp 32 33 7 Y2))&&(b5 iK 10750081 524906 dN dS 0x239238e1 8 Y3)))&&((((b5 fe gT fY dz ds 0x218669a49249658a1 10 Y4)&&(b5 hV 6266554645 fY iO 32 32 11 Y5))&&(b5 ea 2359441 4720202 dp dW 0x8638e38e1 8 Y6))&&(b5 fZ 1076101265 27922007626 dv dW 0x8228a4922 9 Y7)))&&((((b5 dX iw ix dN fo 0x8e28e1 8 Y8)&&(b5 iP 815794192 138413608 dN dS iN 8 Y9))&&(b5 gG 2359701 5768778 gj dW 0x865962961 10 Z0))&&(b5 dX iw ix dN fo 0x8638e1 8 Z1)))=true:=by decide +kernel
lemma m7:(((((((b5 dI eV eW dv dK 0x228a4924920 9 Z2)&&(b5 eP 10750213 1049192 dp 32 32 8 Z3))&&(b5 iJ 10750341 1573482 gj dK 0x21865965861 10 Z4))&&(b5 dt dZ dV bR 32 32 10 Z5))&&((((b5 dt dZ dV bR 32 32 10 Z6)&&(b5 dt dZ dV bR 32 33 10 Z7))&&(b5 dt dZ dV bR 32 33 10 Z8))&&(b5 eE 262533 1572930 dR 0 0 5 Z9)))&&((((b5 dX iw ix dN fo 0x861861 7 Aa)&&(b5 dO gr fB fr 0 0 3 Ab))&&(b5 ff iB ie gk dK 0x208e3822822 8 Ac))&&(b5 ff iB ie gk 32 32 8 Ad)))&&((((b5 fW 404 5768194 dR 0 0 4 Ae)&&(b5 fy gq im dp 32 32 5 Af))&&(b5 ee iC ii dy dK 0x248a28e08a2 8 Az))&&(b5 ee iC ii dy fo 0x8a38e2 8 Ba)))=true:=by decide +kernel
lemma m8:(((((((b5 dt dZ dV bR dK 0x24861862965 10 Ag)&&(b5 gx 5371154837 27923097162 gu 32 32 11 Ah))&&(b5 fO 5369057557 gc gv 32 31 7 Ai))&&(b5 15445690 10553488 4892202 dv 32 31 8 Aj))&&((((b5 hG 119799813 135790602 dp 32 32 6 Ak)&&(b5 ik 4664066068 fB dN 32 32 4 Al))&&(b5 ed iE hU dy ds 0x238628a28a18a4924 8 Am))&&(b5 ed iE hU dy ds 0x238628a28a28a4924 8 An)))&&((((b5 gJ 117703045 1572930 iM 32 32 6 Ao)&&(b5 hE 119800197 135791178 dz dK 0x218a29208a1 8 Ap))&&(b5 dI eV eW dv dS 0x218e38e2 8 Aq))&&(b5 fm 8653189 1572962 dp eb 0x228a1 7 Ar)))&&((((b5 dI eV eW dv eb 0x208a2 8 As)&&(b5 dI eV eW dv dS 0x218e38a2 8 At))&&(b5 fV 8653061 1048672 fr 0 0 5 Au))&&(b5 dI eV eW dv dK 0x1f8a18628a2 8 Av)))=true:=by decide +kernel
lemma P6:((b5 dI eV eW dv dW 0x8a18628a2 8 Aw)&&((b5 U dw du aN bL gB 13 Ax)&&(b5 U dw du aN eI jc 13 Ay)))=true:=by decide +kernel
lemma I8:b7 gA 10487936 524842 dR 0 0 5 [] En jq=true:=by decide +kernel
lemma s1:N gA jq 5:=e2 (J (J m3)) b6 I8
lemma g5:N gH jq 5:=a5 (J (J (J b4))) s1
lemma Er:N hQ jx 5:=a5 (H (J (J b4))) g5
lemma dC:b7 455 389 66 255 0 0 4 [] Eo jj=true:=by decide +kernel
lemma t6:N 455 jj 4:=e2 (H (J m3)) b6 dC
lemma B5:N 1430 jj 4:=a5 (I (J (J b4))) t6
lemma dD:b7 fW 404 5768194 dR 32 32 5 [] Ep jj=true:=by decide +kernel
lemma Es:N fW jj 5:=e2 (I (J m3)) (F B5 b6) dD
lemma dF:N 52626197568 jo 5:=a5 (G (J (J b4))) Es
lemma dG:N 44711283264 jo 5:=a5 (J (H (J b4))) Es
lemma dE:b7 gF 813694992 4194336 255 0 0 4 [] Eq jj=true:=by decide +kernel
lemma R0:N gF jj 4:=e2 (G (J m3)) b6 dE
lemma q5:N dU jj 4:=a5 (H (H (J b4))) R0
lemma I1:N gp jj 4:=a5 (I (H (J b4))) q5
lemma aC:b7 iT 612370692 1048608 4095 32 32 5 [] Cw jj=true:=by decide +kernel
lemma bK:N iT jj 5:=e2 (J (H m3)) (F I1 b6) aC
lemma bM:N 35995781184 jn 5:=a5 (G (H (J b4))) bK
lemma aD:b7 fq 144 4719618 255 0 0 4 [] Cx jj=true:=by decide +kernel
lemma r7:N fq jj 4:=e2 (H (H m3)) b6 aD
lemma aE:b7 io 144 19332072450 4095 32 32 5 [] Cy jj=true:=by decide +kernel
lemma bN:N io jj 5:=e2 (I (H m3)) (F r7 b6) aE
lemma bO:N 61203287616 jo 5:=a5 (J (I (J b4))) bN
lemma aG:b7 gz gq 19327353858 dR 32 32 5 [] Cz jj=true:=by decide +kernel
lemma Ec:N gz jj 5:=e2 (G (H m3)) (F B5 b6) aG
lemma bP:N 53435436096 jo 5:=a5 (H (I (J b4))) Ec
lemma bQ:N 44034165312 jo 5:=a5 (I (I (J b4))) Ec
lemma aH:b7 dO gr fB fr 0 0 4 [] Da jt=true:=by decide +kernel
lemma Ed:N dO jt 4:=e2 (J (I m3)) b6 aH
lemma bS:N 60144225792 jx 4:=a5 (G (I (J b4))) Ed
abbrev jX:=G (J b4)
lemma bT:N 61069069824 jx 4:=a5 (J jX) Ed
lemma aI:b7 fL 815794176 60267955712 dp eb 0x228a1 7 [] Db jx=true:=by decide +kernel
lemma bU:N fL jx 7:=e2 (H (I m3)) (F Er (F bS (F bT b6))) aI
set_option maxHeartbeats 0 in
lemma aJ:b7 hJ 1906575360 60267955776 dy gC 0x8638e38e38e3 9 [] Dc jx=true:=by decide +kernel
lemma bV:N hJ jx 9:=e2 (I (I m3)) (F Er (F (a8 (H jX) dF) (F (a8 (H jX) dG) (F (a8 (I jX) bM) (F (a8 (H jX) bO) (F (a8 (H jX) bP) (F (a8 (H jX) bQ) (F bU b6)))))))) aJ
lemma bW:a7 U jx 13 jx:=e3 e1 e4 (G jX) bV
lemma Q0:N gX jo 4:=a5 (J (J (H b4))) B5
lemma Q1:N jb jk 4:=a5 (H (J (H b4))) t6
lemma aK:b7 fI 2359557 1049160 dR 32 33 6 [] Dd jp=true:=by decide +kernel
abbrev jT:=I (J (H b4))
lemma Ee:N fI jp 6:=e2 (G (I m3)) (F (a8 jT Q1) b6) aK
lemma bX:N fQ jz 6:=a5 (G (J (H b4))) Ee
lemma aL:b7 fX 262421 5243968 dR 0 0 5 [] De jj=true:=by decide +kernel
lemma y4:N fX jj 5:=e2 (J (G m3)) b6 aL
lemma Q2:N hC jl 5:=a5 (J (H (H b4))) y4
lemma aM:b7 1235 145 1090 511 0 0 3 [] Df a9=true:=by decide +kernel
lemma B1:d8 1235 3:=p4 (H (G m3)) b6 aM
lemma Ef:d8 12483 3:=g2 (a5 (H (H (H b4))) (e0 B1))
lemma aO:b7 29127 20869 8258 fr 32 32 4 [] Dg a9=true:=by decide +kernel
lemma bY:d8 29127 4:=p4 (I (G m3)) (F Ef b6) aO
lemma bZ:d8 318768339 4:=g2 (a5 (I (H (H b4))) (e0 bY))
lemma aP:b7 fR 319029393 4719682 dp 2080 2209 7 [] Dh jl=true:=by decide +kernel
lemma E0:N fR jl 7:=e2 (G (G m3)) (F Q2 (F (d5 4079 bZ) b6)) aP
lemma cA:N 851971250 jl 7:=a5 (G (H (H b4))) E0
abbrev ka:=I (H b4)
lemma cB:N 988286592 jo 7:=a5 (J ka) E0
lemma cC:N 715653120 jl 4:=a5 (H ka) t6
lemma aQ:b7 fF iQ iX dy dS 0x248618a4 9 [] Di jz=true:=by decide +kernel
lemma Eg:N fF jz 9:=e2 (J (J m4)) (F (a8 (I ka) Q0) (F bX (F (a8 (G ka) cA) (F (a8 (I ka) cB) (F (a8 (G ka) cC) b6))))) aQ
lemma cD:a7 U jz 13 jz:=e3 e1 e4 (J (G (H b4))) Eg
lemma Q3:d8 3185 3:=g2 (a5 (H (G (H b4))) (e0 B1))
lemma t4:N 2405 jj 4:=a5 (I (G (H b4))) t6
lemma p3:N dY jj 4:=a5 (G (G (H b4))) t4
lemma aR:b7 fl 8652817 iv dR 2080 2146 6 [] Dj jj=true:=by decide +kernel
lemma E1:N fl jj 6:=e2 (H (J m4)) (F (d5 4094 Q3) (F p3 b6)) aR
lemma I2:N eE jk 6:=a5 (J (J (I b4))) E1
lemma Eh:N dU jk 4:=a5 (H (J (I b4))) t4
lemma I3:N 455 jk 4:=a5 (I (J (I b4))) q5
lemma Q4:N gE jk 4:=a5 (G (J (I b4))) I3
lemma cE:N 9701696 jk 4:=a5 (J (H (I b4))) Q4
lemma cF:N 2405 jk 4:=a5 (H (H (I b4))) q5
lemma Ei:N 9177315 jk 6:=a5 (I (H (I b4))) I2
lemma aS:b7 fm 8653189 1572962 dp gC 0x8638e38e38e1 8 [] Dk jk=true:=by decide +kernel
lemma E2:N fm jk 8:=e2 (I (J m4)) (F I2 (F Eh (F cE (F Q4 (F Q1 (F cF (F I3 (F Ei b6)))))))) aS
lemma Q5:N dT jo 8:=a5 (G (H (I b4))) E2
lemma cG:a7 U (B 2039) 13 (B 2039):=e3 e1 e4 (J (I (I b4))) (a8 (H (I (I b4))) Q5)
lemma v0:N 715 jk 4:=a5 (I (I (I b4))) r7
lemma Q6:N 3640 jo 4:=a5 (G (I (I b4))) v0
lemma aT:b7 fS 8390800 4719650 dR 32 33 6 [] Dl jj=true:=by decide +kernel
lemma B2:N fS jj 6:=e2 (G (J m4)) (F r7 b6) aT
abbrev jS:=G (I b4)
lemma Q7:N iG jj 6:=a5 (J jS) B2
lemma aU:b7 dM gi gI dp fo 0x8a1863 8 [] Dm jq=true:=by decide +kernel
lemma cH:a7 dM jq 8 []:=i2 (J (H m4)) (F (a8 (H jS) Q6) (F (a8 (I jS) Q7) (F (a8 (I jS) B2) (F s1 b6)))) aU
lemma aV:b7 fP 2097296 4720138 fr 32 34 7 [] Dn jt=true:=by decide +kernel
lemma I4:N fP jt 7:=e2 (H (H m4)) (F (a8 (G jS) r7) b6) aV
lemma Ej:N fP jy 7:=a5 (J (J (G b4))) I4
lemma aW:b7 dM gi gI dp 32 32 8 [dr] Do jy=true:=by decide +kernel
lemma cI:a7 dM jy 8 [dr]:=i2 (I (H m4)) (F Ej b6) aW
lemma aX:b7 dM gi gI dp 32 32 8 jN Dp jt=true:=by decide +kernel
lemma cJ:a7 dM jt 8 jN:=i2 (G (H m4)) (F I4 b6) aX
lemma Ek:N 6293016 jj 4:=a5 (H (J (G b4))) r7
lemma aY:b7 dM gi gI dp fo 0x8e3861 8 [dx,di,dr] Dq jj=true:=by decide +kernel
lemma cK:a7 dM jj 8 [dx,di,dr]:=i2 (J (I m4)) (F Q7 (F B2 (F r7 (F Ek b6)))) aY
lemma cL:a7 dM jj 8 jN:=k4 dx (I (J (G b4))) cJ (k3 (G (J (G b4))) cK)
abbrev kb:=H (G b4)
lemma cM:a7 dM jj 8 [dr]:=k4 di (J kb) cI (k3 (H kb) cL)
lemma cN:a7 dM jj 8 []:=k4 dr (I kb) cH (k3 (G kb) cM)
lemma E3:N dM jj 8:=t5 cN
lemma Q8:N fk jo 4:=a5 (J (I (G b4))) t4
lemma cO:N 2665 jo 4:=a5 (H (I (G b4))) v0
lemma aZ:b7 iI 8390672 4195360 511 0 0 4 [] Dr jj=true:=by decide +kernel
lemma El:N iI jj 4:=e2 (H (I m4)) b6 aZ
lemma bA:b7 fl 8652817 iv dR eb iy 7 [] Ds jq=true:=by decide +kernel
lemma cP:N fl jq 7:=e2 (I (I m4)) (F (a8 (I jS) p3) (F (a8 (I jS) El) (F (a8 (I jS) q5) b6))) bA
lemma bB:b7 iR 830736401 iv iM 32 32 8 [] Dt jq=true:=by decide +kernel
lemma cQ:N iR jq 8:=e2 (G (I m4)) (F cP b6) bB
lemma bC:b7 iS 597952641 134742634 dz eb 0x228a3 8 [] Du jq=true:=by decide +kernel
lemma cR:N iS jq 8:=e2 (J (G m4)) (F (a8 (H jS) Q8) (F s1 (F g5 b6))) bC
def Cv:List E:=[⟨3776,0x1ff00000003fe00,0x1c61c30e63000318420479c88,0x1ff000000006200,0x1c61c30e631ff318420446288,0x1c61c30e63000318420440088,0x40000040000,0,0x40000040000,0x1041001041001041⟩,⟨0xec0000,0x1fffe0000001ffc0000,0x60820c00000c4460919982100,0x1fffe00000006640000,0x60820c1fffec4460906642100,0x60820c00000c4460900002100,0x1000040001040,0,0x1000040001040,0x1040041001040001⟩,⟨0x3b000000,0x7fffffe000000007fe0000000,0x1004108885242000000,0x7fffffe000000002da0000000,0x7ffffff004108882da2000000,0x1004108880002000000,0x1001041040001,0,0x1001041040001,0x1040040000001040⟩,⟨0x1040041,0xfe007e000f80601c000f,0x420400220000100020048408,0xfe007e000f8040180007,0x4204fe227e001f8040188407,0x420400220000100000008400,0x41040000041,0,0x41040000041,0x1041000001041000⟩,⟨0x2080082,0x3f0000000f000380003e00,0x2184042088250420188882211,0x3f0000000f000200001c00,0x2187f4208825f420208881c11,0x2184042088250420008880011,0x41000041041040,0,0x41000041041040,0x1000041000000001⟩,⟨0x8200208,0x78000000003e00000,0xa48915505529a8d242610822,0x78000000001800000,0xa4891557d529a8d241810822,0xa48915505529a8d240010822,0x40000001041040,0,0x40000001041040,0x1001041040000001⟩,⟨0x10400410,0xfc000000000f01c000001f0,0x50030a0842084050c11121180,0xfc000000000f01000000070,0x50ff0a0842084f51011121070,0x50030a0842084050011121000,0x1001041001001000,0,0x1001041001001000,0x40000040040041⟩]
set_option maxHeartbeats 0 in
lemma Ri:Cv=j6 fu gW Dv jq:=by rfl
noncomputable abbrev aB:=D0 fu gW iW bR ds
abbrev P9:=o8 bR ds 0x228a69659a69a69a2 11 [] fu Cv
abbrev H9:=P9.flatMap (fun s=>i0 fu bR ds 10 (true,s))
noncomputable abbrev H1:=C8 fu gW iW bR ds 10
set_option maxHeartbeats 0 in
lemma Qy:(H9.take 7).all (H1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qz:((H9.drop 7).take 2).all (H1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ra:(H9.drop 9).all (H1)=true:=by decide +kernel
lemma Tx:H9.all (H1)=true:=k5 Qy (a3 Qz Ra)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bD:P9.all (aB 11)=true:=E8 fu gW iW bR ds 8 P9 (by decide +kernel) Tx
lemma cS:N fu jq 11:=S9 Ri (H (G m4)) (F (a8 (I jS) E3) (F (a8 (H jS) Q0) (F (a8 (H jS) Q8) (F (a8 (I jS) p3) (F (a8 (I jS) q5) (F (a8 (H jS) Q6) (F s1 (F g5 (F (a8 (H jS) cO) (F cQ (F cR b6))))))))))) bD
lemma bE:b7 iL 933497237 139986538 gK 32 32 12 [] Dw jq=true:=by decide +kernel
lemma cT:N iL jq 12:=e2 (I (G m4)) (F cS b6) bE
lemma cU:a7 U (B 2042) 13 (B 2042):=e3 e1 e4 (I (I (G b4))) (a8 (G (I (G b4))) cT)
lemma I5:N ir jj 4:=a5 (J (G (G b4))) p3
lemma I6:N 3380 jj 4:=a5 (H (G (G b4))) B5
lemma Q9:N iH jj 6:=a5 (I (G (G b4))) E1
lemma bF:b7 fV 8653061 1048672 fr eb iy 7 [] Dx jp=true:=by decide +kernel
abbrev jR:=G (G (G b4))
lemma Em:N fV jp 7:=e2 (G (G m4)) (F (a8 jR q5) (F (a8 jT Q1) (F (a8 jR t4) b6))) bF
lemma bG:b7 dT 8653077 5244000 dp gg 0x8238e18638e3922 8 [] Dy jp=true:=by decide +kernel
lemma cV:a7 dT jp 8 []:=i2 (J (J m5)) (F (a8 jR y4) (F (d5 4030 Q3) (F (a8 jR I5) (F (a8 jR I6) (F (a8 jR t4) (F (a8 jR Q9) (F (a8 jR E1) (F (a8 jR p3) (F (a8 jR I1) (F Em b6)))))))))) bG
lemma bH:b7 dT 8653077 5244000 dp gg 0x8e38e18638e3922 8 [dq] Dz jj=true:=by decide +kernel
lemma cW:a7 dT jj 8 [dq]:=i2 (H (J m5)) (F y4 (F (d5 4094 Q3) (F I5 (F I6 (F t4 (F Q9 (F E1 (F p3 (F I1 (F q5 b6)))))))))) bH
abbrev ke:=J (J b8)
lemma cX:a7 dT jj 8 []:=k4 dq (J ke) cV (k3 (H ke) cW)
lemma E4:N dT jj 8:=t5 cX
lemma B3:N gh jv 8:=a5 (I ke) E4
lemma cY:a7 U (B 2043) 13 (B 2043):=e3 e1 e4 (G ke) (a8 (J (H (J b8))) B3)
lemma cZ:a7 U (B 2045) 13 (B 2045):=e3 e1 e4 (H (H (J b8))) (a8 (I (H (J b8))) Q5)
lemma dA:a7 U jq 13 jq:=e3 e1 e4 (G (H (J b8))) (a8 (I jS) E4)
lemma dB:a7 U jo 13 jo:=e3 e1 e4 (J (I (J b8))) Q5
lemma bI:b7 eX 2359425 524874 dR 0 0 5 [] Ea a9=true:=by decide +kernel
lemma x4:d8 eX 5:=p4 (I (J m5)) b6 bI
lemma y5:d8 fH 5:=g2 (a5 (H (I (J b8))) (e0 x4))
lemma B4:d8 fv 5:=g2 (a5 (I (I (J b8))) (e0 y5))
lemma bJ:b7 eh 1073741952 19327353920 255 0 0 4 [] Eb jk=true:=by decide +kernel
lemma I7:N eh jk 4:=e2 (G (J m5)) b6 bJ
lemma Bf:N 6817408 jm 4:=a5 (G (I (J b8))) I7
lemma N8:N 1690 jm 4:=a5 (J (G (J b8))) v0
lemma Rl:b7 fx 2097296 27922007562 0x7ffffff 2080 2145 6 [] W4 jm=true:=by decide +kernel
lemma Bg:N fx jm 6:=e2 (J (H m5)) (F Bf (F N8 b6)) Rl
lemma Ty:N fx jH 6:=a5 (H (G (J b8))) Bg
lemma N9:N fz ju 5:=a5 (I (G (J b8))) g5
lemma Rm:b7 fN 5371068672 25775048256 dp 32 33 7 [] W5 ju=true:=by decide +kernel
lemma H3:N fN ju 7:=e2 (H (H m5)) (F N9 b6) Rm
lemma Bh:N ij ju 7:=a5 (G (G (J b8))) H3
lemma Tz:d8 gb 5:=g2 (a5 (J (J (H b8))) (e0 x4))
set_option maxHeartbeats 0 in
lemma Rn:b7 dt dZ dV bR dS 0x248a28e4 10 [] W6 ju=true:=by decide +kernel
lemma Bi:N dt ju 10:=e2 (I (H m5)) (F (d5 3039 B4) (F (a8 (H (J (H b8))) Ty) (F Bh (F H3 (F (d5 3039 Tz) b6))))) Rn
lemma Ua:a7 U ju 13 ju:=e3 e1 e4 (I (J (H b8))) Bi
lemma Bj:N fG jD 9:=a5 (G (J (H b8))) Eg
lemma Ro:b7 dH fg ef bR 32 32 10 [] W7 jD=true:=by decide +kernel
lemma Ub:a7 dH jD 10 []:=i2 (G (H m5)) (F Bj b6) Ro
lemma Rp:b7 fF iQ iX dy 32 32 9 [] W8 jj=true:=by decide +kernel
lemma Uc:N fF jj 9:=e2 (J (I m5)) (F E3 b6) Rp
abbrev kf:=H (H b8)
lemma O0:N fG jw 9:=a5 (J kf) Uc
lemma Rq:b7 dH fg ef bR 32 32 10 [dq] W9 jK=true:=by decide +kernel
lemma Ud:a7 dH jK 10 [dq]:=i2 (H (I m5)) (F (a8 (H kf) O0) b6) Rq
lemma O1:N hB jl 4:=a5 (I kf) p3
lemma O2:N gy jl 4:=a5 (G kf) Ek
lemma Rr:b7 ja 2359297 524298 511 0 0 3 [] X0 jp=true:=by decide +kernel
lemma Bk:N ja jp 3:=e2 (I (I m5)) b6 Rr
lemma H4:N ga js 3:=a5 (J (I (H b8))) Bk
lemma Rs:b7 dO gr fB fr 32 32 4 [] X1 js=true:=by decide +kernel
lemma Ue:N dO js 4:=e2 (G (I m5)) (F H4 b6) Rs
lemma Rt:b7 fy gq im dp eb iy 7 [] X2 js=true:=by decide +kernel
abbrev jU:=H (I (H b8))
lemma Uf:N fy js 7:=e2 (J (G m5)) (F (a8 jU r7) (F (a8 jU B5) (F Ue b6))) Rt
lemma Ug:N 27269531200 jB 7:=a5 (I (I (H b8))) Uf
lemma Uh:N iu jk 4:=a5 (G (I (H b8))) I7
lemma Ru:b7 ea 2359441 4720202 dp eb 0x22862 7 [] X3 jk=true:=by decide +kernel
lemma Ui:N ea jk 7:=e2 (H (G m5)) (F v0 (F (d5 4031 x4) (F Uh b6))) Ru
abbrev jW:=G (H b8)
lemma Bl:N iU jl 7:=a5 (J jW) Ui
lemma Rv:b7 ic 304087184 28056225290 gv 32 32 8 [] X4 jl=true:=by decide +kernel
lemma Uj:N ic jl 8:=e2 (I (G m5)) (F Bl b6) Rv
lemma Bm:N il jl 7:=a5 (H jW) E0
lemma Zw:N 408946176 jl 4:=a5 (I jW) r7
lemma Rw:b7 dH fg ef bR dK 0x258a18a5962 10 [dq,di] X5 jB=true:=by decide +kernel
lemma Uk:a7 dH jB 10 [dq,di]:=i2 (G (G m5)) (F (a8 (G jW) E0) (F (a8 (G jW) O1) (F (a8 (G jW) O2) (F Ug (F (a8 (G jW) Uj) (F (a8 (G jW) Bm) (F (a8 (G jW) Zw) b6))))))) Rw
lemma Bn:N 6553625 jj 4:=a5 (J (J (I b8))) p3
lemma Bo:N 2665 jk 4:=a5 (H (J (I b8))) v0
lemma Rx:b7 14945913 10749969 4195944 dN dS iN 8 [] X6 jp=true:=by decide +kernel
lemma Ul:N 14945913 jp 8:=e2 (J (J m6)) (F (a8 jR E1) (F (a8 jR q5) (F (a8 jR Bn) (F (a8 jR p3) (F (a8 jT Bo) b6))))) Rx
lemma Ry:b7 hO 1084491793 60133738088 dz 32 32 9 [] X7 jp=true:=by decide +kernel
lemma Um:N hO jp 9:=e2 (H (J m6)) (F Ul b6) Ry
lemma Bp:N fw jF 9:=a5 (I (J (I b8))) Um
lemma Rz:b7 dH fg ef bR 32 32 10 jQ X8 jF=true:=by decide +kernel
lemma Un:a7 dH jF 10 jQ:=i2 (I (J m6)) (F Bp b6) Rz
lemma Bq:N iV jl 4:=a5 (G (J (I b8))) p3
lemma Br:N iq jl 4:=a5 (J (H (I b8))) r7
lemma Uo:N 20719862976 jl 5:=a5 (H (H (I b8))) y4
lemma Sa:b7 fw 1394868352 28056225344 dz dW 0x8a28e38e3 8 [] X9 jl=true:=by decide +kernel
lemma Up:N fw jl 8:=e2 (G (J m6)) (F Br (F O1 (F Bq (F O2 (F Q2 (F Uo b6)))))) Sa
set_option maxHeartbeats 0 in
lemma Sb:b7 dH fg ef bR 0x20820820820820 0x219659649628a2 10 [dq,dx,di,dn] Y0 jl=true:=by decide +kernel
lemma Uq:a7 dH jl 10 [dq,dx,di,dn]:=i2 (J (H m6)) (F Bm (F Bl (F E0 (F O2 (F Q2 (F Bq (F O1 (F Br (F Up b6))))))))) Sb
lemma Ur:a7 dH jl 10 jQ:=k4 dx (I (H (I b8))) Un (k3 (G (H (I b8))) Uq)
lemma Us:a7 dH jl 10 [dq,di]:=k4 dn (J (I (I b8))) Uk (k3 (H (I (I b8))) Ur)
lemma Ut:a7 dH jl 10 [dq]:=k4 di (I (I (I b8))) Ud (k3 (G (I (I b8))) Us)
lemma Uu:a7 dH jl 10 []:=k4 dq (J (G (I b8))) Ub (k3 (H ke) Ut)
lemma Bs:N dH jl 10:=t5 Uu
lemma Uv:a7 U jB 13 jB:=e3 e1 e4 (H (G (I b8))) (a8 (G jW) Bs)
lemma H5:N it jC 8:=a5 (I (G (I b8))) E3
abbrev jY:=J (G b8)
lemma Uw:a7 U (B 3063) 13 (B 3063):=e3 e1 e4 (G (G (I b8))) (a8 (J jY) H5)
lemma Bt:N ip js 3:=a5 (H jY) H4
lemma Sc:b7 eg iD gc dp eb 0x238e1 7 [] Y1 js=true:=by decide +kernel
lemma Ux:a7 eg js 7 []:=i2 (H (H m6)) (F (a8 jU y4) (F H4 (F Bt b6))) Sc
lemma Sd:b7 eg iD gc dp 32 33 7 [dn] Y2 jj=true:=by decide +kernel
lemma Uy:a7 eg jj 7 [dn]:=i2 (I (H m6)) (F y4 b6) Sd
lemma Uz:a7 eg jj 7 []:=k4 dn (I jY) Ux (k3 (G jY) Uy)
lemma Bu:N eg jj 7:=t5 Uz
lemma D5:d8 fM 5:=g2 (a5 (J (H (G b8))) (e0 y5))
lemma Bv:d8 hZ 5:=g2 (a5 (H (H (G b8))) (e0 x4))
lemma Se:b7 iK 10750081 524906 dN dS 0x239238e1 8 [] Y3 jp=true:=by decide +kernel
lemma Bw:N iK jp 8:=e2 (G (H m6)) (F (a8 jT Ei) (F (a8 jR q5) (F (a8 jT v0) (F Bk (F (a8 jT Bo) b6))))) Se
lemma Bx:N hX js 8:=a5 (I (H (G b8))) Bw
lemma Va:N 52626197617 js 8:=a5 (G (H (G b8))) Bx
def W3:List E:=[⟨3392,0xfe0000007f00,0x313200461040b322,0xfe0000004c00,0x3132fe461040cc22,0x3132004610408022,0x40001001000,0,0x40001001000,0x1041001040040041⟩,⟨0xd40000,0x7f0000003f8000,0x46006488621b0448,0x7f000000248000,0x467f648862248448,0x4600648862000448,0x1000040040000,0,0x1000040040000,0x1040041001001041⟩,⟨0xd40000000,0x7f8000000fc00000,0x4c99318da04080,0x7f80000002400000,0x7fcc993182604080,0x4c993180204080,0x1000041001,0,0x1000041001,0x1041040041000040⟩,⟨0x40040041,0x78f0001f1c38003,0x1010004200409102,0x78f0001f1830001,0x179f0043f1831101,0x1010004200001100,0x1000040001040000,0,0x1000040001040000,0x41001040001041⟩,⟨0x100100104,0x78001e3e0e00070c,0x200208022090408,0x78001e3e0c000304,0x7a003ebe2c090304,0x200208020090000,0x41000040001000,0,0x41000040001000,0x1000041001040041⟩,⟨0x800800820,0x70e000003c7800,0x889132109244815,0x70e00000183000,0x8f9f32109183015,0x889132109000015,0x1041000000040,0,0x1041000000040,0x1040000041041001⟩]
set_option maxHeartbeats 0 in
lemma Qv:W3=j6 fe gT Y4 js:=by rfl
noncomputable abbrev Rf:=D0 fe gT fY dz ds
abbrev N5:=o8 dz ds 0x218669a49249658a1 10 [] fe W3
abbrev N2:=N5.flatMap (fun s=>i0 fe dz ds 9 (true,s))
noncomputable abbrev M9:=C8 fe gT fY dz ds 9
set_option maxHeartbeats 0 in
lemma Qb:(N2.take 11).all (M9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qc:(N2.drop 11).all (M9)=true:=by decide +kernel
lemma Rc:N2.all (M9)=true:=k5 Qb Qc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sf:N5.all (Rf 10)=true:=E8 fe gT fY dz ds 7 N5 (by decide +kernel) Rc
lemma Vb:N fe js 10:=S9 Qv (J (I m6)) (F (a8 jU E4) (F (a8 jU Bu) (F (a8 jU p3) (F (a8 jU I6) (F (d5 3070 D5) (F (d5 3070 Bv) (F (a8 jU y4) (F H4 (F Bt (F Va (F Bx b6))))))))))) Sf
lemma Sg:b7 hV 6266554645 fY iO 32 32 11 [] Y5 js=true:=by decide +kernel
lemma Vc:N hV js 11:=e2 (H (I m6)) (F Vb b6) Sg
lemma Vd:a7 U (B 3066) 13 (B 3066):=e3 e1 e4 (J (I (G b8))) (a8 (H (I (G b8))) Vc)
lemma Ve:a7 U (B 3067) 13 (B 3067):=e3 e1 e4 (I (I (G b8))) (a8 (G (I (G b8))) B3)
lemma D6:N ea jA 8:=a5 (J (G (G b8))) E3
lemma Vf:a7 U (B 3069) 13 (B 3069):=e3 e1 e4 (H (G (G b8))) (a8 (I (G (G b8))) D6)
lemma Vg:a7 U js 13 js:=e3 e1 e4 (G (G (G b8))) (a8 jU E4)
lemma O3:N eX jm 6:=a5 (J (J (J d0))) B2
lemma O4:N 715 jm 4:=a5 (H (J (J d0))) v0
lemma Vh:N iu jm 4:=a5 (I (J (J d0))) I7
lemma Vi:N 4981971 jm 6:=a5 (G (J (J d0))) O3
lemma Sh:b7 ea 2359441 4720202 dp dW 0x8638e38e1 8 [] Y6 jm=true:=by decide +kernel
lemma H6:N ea jm 8:=e2 (I (I m6)) (F O3 (F O4 (F Bf (F Vh (F N8 (F Vi b6)))))) Sh
lemma Vj:N dM jH 8:=a5 (J (H (J d0))) H6
lemma Vk:a7 U jH 13 jH:=e3 e1 e4 (H (H (J d0))) Vj
lemma Vl:N eh jm 4:=a5 (I (H (J d0))) I7
lemma Vm:N 11811160768 jm 4:=a5 (G (H (J d0))) r7
lemma Vn:N gb jm 6:=a5 (J (I (J d0))) B2
lemma Vo:N 11814044352 jm 6:=a5 (H (I (J d0))) B2
lemma Si:b7 fZ 1076101265 27922007626 dv dW 0x8228a4922 9 [] Y7 jm=true:=by decide +kernel
lemma O5:N fZ jm 9:=e2 (G (I m6)) (F Bg (F Vl (F Vm (F Vn (F Vo (F H6 b6)))))) Si
lemma By:N ia jw 9:=a5 (I (I (J d0))) O5
abbrev kg:=G (J d0)
lemma Vp:a7 U jL 13 jL:=e3 e1 e4 (G (I (J d0))) (a8 (J kg) By)
lemma Vq:a7 U jK 13 jK:=e3 e1 e4 (H kg) (a8 (H kf) O0)
lemma Vr:a7 U (B 3575) 13 (B 3575):=e3 e1 e4 (I kg) (a8 (G kg) H5)
abbrev jZ:=J (H d0)
lemma O6:d8 iZ 5:=g2 (a5 (J jZ) (e0 y5))
lemma Sj:b7 dX iw ix dN fo 0x8e28e1 8 [] Y8 jt=true:=by decide +kernel
lemma Vs:N dX jt 8:=e2 (J (G m6)) (F (a8 (H jZ) O3) (F (a8 (H jZ) O4) (F (d5 3966 O6) (F (a8 (G jS) t6) b6)))) Sj
lemma Sk:b7 iP 815794192 138413608 dN dS iN 8 [] Y9 jq=true:=by decide +kernel
lemma Vt:N iP jq 8:=e2 (H (G m6)) (F (a8 (I jS) Q7) (F (a8 (H jS) Q0) (F (a8 (I jS) El) (F (a8 (I jS) R0) (F (a8 (H jS) Q6) b6))))) Sk
lemma Vu:N 6030807 jt 8:=a5 (I jZ) Vt
lemma Sl:b7 gG 2359701 5768778 gj dW 0x865962961 10 [] Z0 jt=true:=by decide +kernel
lemma Bz:N gG jt 10:=e2 (I (G m6)) (F Vs (F (a8 (H jZ) N8) (F I4 (F (a8 (H jZ) O4) (F (a8 (G jS) t6) (F Vu b6)))))) Sl
lemma Vv:N gG jy 10:=a5 (G jZ) Bz
lemma Vw:a7 U (B 3578) 13 (B 3578):=e3 e1 e4 (J (H (H d0))) (a8 (H (H (H d0))) Vv)
lemma O7:N iF jv 8:=a5 (I (H (H d0))) E3
lemma Vx:a7 U (B 3579) 13 (B 3579):=e3 e1 e4 (G (H (H d0))) (a8 (J (I (H d0))) O7)
lemma Vy:a7 U (B 3581) 13 (B 3581):=e3 e1 e4 (H (I (H d0))) (a8 (I (I (H d0))) D6)
lemma Vz:a7 U jy 13 jy:=e3 e1 e4 (G (I (H d0))) Ej
lemma Wa:a7 U jw 13 jw:=e3 e1 e4 (J (G (H d0))) O0
lemma Sm:b7 dX iw ix dN fo 0x8638e1 8 [] Z1 jp=true:=by decide +kernel
lemma H7:N dX jp 8:=e2 (G (G m6)) (F Ee (F (a8 jR t6) (F (a8 jT v0) (F (a8 jT I2) b6)))) Sm
lemma Ca:N dP jG 8:=a5 (H (G (H d0))) H7
lemma Wb:a7 U jG 13 jG:=e3 e1 e4 (I (G (H d0))) Ca
lemma D7:N eP jr 8:=a5 (G (G (H d0))) E2
lemma Wc:N 749731840 jr 4:=a5 (J (J (I d0))) Q4
lemma Wd:N 613416996 jr 4:=a5 (H (J (I d0))) p3
lemma We:N 221511680 jr 4:=a5 (I (J (I d0))) I3
lemma Wf:N 85197120 jr 4:=a5 (G (J (I d0))) t6
lemma Cb:N eU jr 6:=a5 (J (H (I d0))) Q9
lemma Wg:N fA jr 6:=a5 (H (H (I d0))) I2
lemma Sn:b7 dI eV eW dv dK 0x228a4924920 9 [] Z2 jr=true:=by decide +kernel
lemma Wh:N dI jr 9:=e2 (J (J m7)) (F D7 (F Wc (F Wd (F We (F Wf (F Cb (F Wg b6))))))) Sn
lemma Wi:a7 U (B 3823) 13 (B 3823):=e3 e1 e4 (I (H (I d0))) (a8 (G (H (I d0))) Wh)
lemma Wj:a7 U (B 3831) 13 (B 3831):=e3 e1 e4 (J (I (I d0))) (a8 (H (I (I d0))) H5)
lemma So:b7 eP 10750213 1049192 dp 32 32 8 [] Z3 jp=true:=by decide +kernel
lemma Wk:N eP jp 8:=e2 (H (J m7)) (F Em b6) So
lemma Sp:b7 iJ 10750341 1573482 gj dK 0x21865965861 10 [] Z4 jp=true:=by decide +kernel
lemma Cc:N iJ jp 10:=e2 (I (J m7)) (F (a8 jT E2) (F H7 (F (a8 jR I5) (F (a8 jT v0) (F (a8 jR t6) (F Wk (F Bw b6))))))) Sp
lemma Wl:N 12516288 jJ 10:=a5 (I (I (I d0))) Cc
lemma Wm:a7 U (B 3834) 13 (B 3834):=e3 e1 e4 (G (I (I d0))) (a8 (J (G (I d0))) Wl)
lemma Wn:a7 U jJ 13 jJ:=e3 e1 e4 (H (G (I d0))) (a8 (I (G (I d0))) B3)
lemma Wo:a7 U (B 3837) 13 (B 3837):=e3 e1 e4 (G (G (I d0))) (a8 (J (J (G d0))) D7)
lemma Wp:a7 U (B 3838) 13 (B 3838):=e3 e1 e4 (H (J (G d0))) (a8 (I (J (G d0))) D7)
lemma Wq:a7 U jr 13 jr:=e3 e1 e4 (G (J (G d0))) D7
abbrev kh:=H (G d0)
lemma Wr:a7 U jI 13 jI:=e3 e1 e4 (J kh) (a8 (H kh) O5)
lemma Ws:a7 U jF 13 jF:=e3 e1 e4 (I kh) Bp
lemma Wt:a7 U (B 3959) 13 (B 3959):=e3 e1 e4 (G kh) (a8 (J (I (G d0))) H6)
lemma Wu:a7 U (B 3962) 13 (B 3962):=e3 e1 e4 (H (I (G d0))) (a8 (I (I (G d0))) Bz)
lemma Wv:a7 U (B 3963) 13 (B 3963):=e3 e1 e4 (G (I (G d0))) (a8 (J (G (G d0))) O7)
lemma Ww:a7 U (B 3965) 13 (B 3965):=e3 e1 e4 (H (G (G d0))) (a8 (I (G (G d0))) D6)
lemma Wx:a7 U jt 13 jt:=e3 e1 e4 (G (G (G d0))) I4
lemma Wy:a7 U jm 13 jm:=e3 e1 e4 (J (J (J d4))) H6
lemma Cd:N dP jE 8:=a5 (H (J (J d4))) H7
lemma Wz:a7 U jE 13 jE:=e3 e1 e4 (I (J (J d4))) Cd
lemma Xa:a7 U jD 13 jD:=e3 e1 e4 (G (J (J d4))) Bj
lemma Xb:a7 U (B 4023) 13 (B 4023):=e3 e1 e4 (J (H (J d4))) (a8 (H (H (J d4))) E2)
lemma Xc:a7 U (B 4026) 13 (B 4026):=e3 e1 e4 (I (H (J d4))) (a8 (G (H (J d4))) Cc)
lemma Xd:a7 U (B 4027) 13 (B 4027):=e3 e1 e4 (J (I (J d4))) (a8 (H (I (J d4))) B3)
lemma Xe:a7 U (B 4029) 13 (B 4029):=e3 e1 e4 (I (I (J d4))) (a8 (G (I (J d4))) D6)
lemma Xf:a7 U jp 13 jp:=e3 e1 e4 (J (G (J d4))) H7
lemma Xg:a7 U jk 13 jk:=e3 e1 e4 (H (G (J d4))) E2
lemma Xh:a7 dt ju 10 []:=Be [] Bi
lemma Sq:b7 dt dZ dV bR 32 32 10 [] Z5 jw=true:=by decide +kernel
lemma Xi:N dt jw 10:=e2 (G (J m7)) (F By b6) Sq
lemma Xj:a7 dt jL 10 [dn]:=Be [dn] (a8 (J kg) Xi)
lemma Sr:b7 dt dZ dV bR 32 32 10 [di,dn] Z6 jI=true:=by decide +kernel
lemma Xk:a7 dt jI 10 [di,dn]:=i2 (J (H m7)) (F (a8 (H kh) O5) b6) Sr
lemma Ss:b7 dt dZ dV bR 32 33 10 jO Z7 jG=true:=by decide +kernel
lemma Xl:a7 dt jG 10 jO:=i2 (H (H m7)) (F Ca b6) Ss
lemma Su:b7 dt dZ dV bR 32 33 10 jM Z8 jE=true:=by decide +kernel
lemma Xm:a7 dt jE 10 jM:=i2 (I (H m7)) (F Cd b6) Su
lemma H8:N gf jn 4:=a5 (I (G (J d4))) p3
lemma Ce:N iA jn 4:=a5 (G (G (J d4))) t6
lemma Sv:b7 eE 262533 1572930 dR 0 0 5 [] Z9 a9=true:=by decide +kernel
lemma x3:d8 eE 5:=p4 (G (H m7)) b6 Sv
abbrev kc:=J (H d4)
lemma D8:d8 fI 5:=g2 (a5 (J kc) (e0 x3))
lemma Sw:b7 dX iw ix dN fo 0x861861 7 [] Aa a9=true:=by decide +kernel
lemma A8:d8 dX 7:=p4 (J (I m7)) (F D8 (F x3 (F O6 (F x4 b6)))) Sw
lemma O8:d8 dP 7:=g2 (a5 (H kc) (e0 A8))
lemma Cf:d8 iz 5:=g2 (a5 (I kc) (e0 x3))
lemma Sx:b7 dO gr fB fr 0 0 3 [] Ab a9=true:=by decide +kernel
lemma Xn:d8 dO 3:=p4 (H (I m7)) b6 Sx
lemma Sy:b7 ff iB ie gk dK 0x208e3822822 8 [] Ac ju=true:=by decide +kernel
lemma Xo:a7 ff ju 8 []:=i2 (I (I m7)) (F (d5 3039 Cf) (F Bh (F N9 (F H3 (F (a8 (G kc) H8) (F (a8 (G kc) Ce) (F (d5 3039 O8) b6))))))) Sy
lemma Sz:b7 ff iB ie gk 32 32 8 [dn] Ad jn=true:=by decide +kernel
lemma Xp:a7 ff jn 8 [dn]:=i2 (G (I m7)) (F (d5 4063 O8) b6) Sz
abbrev kd:=H (H d4)
lemma Xq:a7 ff jn 8 []:=k4 dn (J kd) Xo (k3 (G jY) Xp)
lemma Xr:N ff jn 8:=t5 Xq
lemma Ta:b7 fW 404 5768194 dR 0 0 4 [] Ae a9=true:=by decide +kernel
lemma Cg:d8 fW 4:=p4 (J (G m7)) b6 Ta
lemma Ch:d8 hY 4:=g2 (a5 (H kd) (e0 Cg))
lemma Xs:d8 fz 4:=g2 (a5 (I kd) (e0 Ch))
lemma Tb:b7 fy gq im dp 32 32 5 [] Af a9=true:=by decide +kernel
lemma Xt:d8 fy 5:=p4 (H (G m7)) (F Cg b6) Tb
lemma Xu:d8 fL 5:=g2 (a5 (G kd) (e0 Xt))
lemma Ci:d8 ig 5:=g2 (a5 (J (I (H d4))) (e0 Xu))
lemma O9:d8 iY 3:=g2 (a5 (H (I (H d4))) (e0 B1))
lemma Tv:b7 ee iC ii dy dK 0x248a28e08a2 8 [] Az ju=true:=by decide +kernel
lemma Zx:a7 ee ju 8 []:=i2 (I (G m7)) (F (d5 3039 B4) (F N9 (F H3 (F (a8 (G kc) H8) (F (d5 3039 D8) (F (d5 3039 Ci) (F (d5 3039 O9) b6))))))) Tv
lemma Tw:b7 ee iC ii dy fo 0x8a38e2 8 [dn] Ba jn=true:=by decide +kernel
lemma Zy:a7 ee jn 8 [dn]:=i2 (G (G m7)) (F (d5 4063 B4) (F H8 (F (d5 4063 Xs) (F (d5 4063 Ci) b6)))) Tw
lemma Zz:a7 ee jn 8 []:=k4 dn (J kd) Zx (k3 (G jY) Zy)
lemma Cj:N ee jn 8:=t5 Zz
lemma Xv:N 24702092759 jn 8:=a5 (I (I (H d4))) Cj
lemma Zv:d8 15036056448 5:=g2 (a5 (G (I (H d4))) (e0 x4))
set_option maxHeartbeats 0 in
lemma Tc:b7 dt dZ dV bR dK 0x24861862965 10 [dq,dx,dJ,di,dn] Ag jn=true:=by decide +kernel
lemma Xw:a7 dt jn 10 [dq,dx,dJ,di,dn]:=i2 (J (J m8)) (F H8 (F Ce (F (d5 4063 O8) (F Xr (F Xv (F Cj (F (d5 4063 Zv) b6))))))) Tc
lemma Xx:a7 dt jn 10 jM:=k4 dq (J (G (H d4))) Xm (k3 (H (G (H d4))) Xw)
lemma Xy:a7 dt jn 10 jO:=k4 dJ (I (G (H d4))) Xl (k3 (G (G (H d4))) Xx)
lemma Xz:a7 dt jn 10 [di,dn]:=k4 dx (J (J (I d4))) Xk (k3 (H (J (I d4))) Xy)
lemma Ya:a7 dt jn 10 [dn]:=k4 di (I (J (I d4))) Xj (k3 (G (J (I d4))) Xz)
lemma Yb:a7 dt jn 10 []:=k4 dn (J kd) Xh (k3 (G jY) Ya)
lemma Yc:N dt jn 10:=t5 Yb
lemma Td:b7 gx 5371154837 27923097162 gu 32 32 11 [] Ah jn=true:=by decide +kernel
lemma Yd:a7 gx jn 11 []:=i2 (H (J m8)) (F Yc b6) Td
lemma Ye:N gx jn 11:=t5 Yd
lemma Yf:a7 U jn 13 jn:=e3 e1 e4 (J (H (I d4))) Ye
lemma Yg:a7 U jl 13 jl:=e3 e1 e4 (H (H (I d4))) Bs
lemma Yh:a7 U jC 13 jC:=e3 e1 e4 (I (H (I d4))) H5
lemma Te:b7 fO 5369057557 gc gv 32 31 7 [] Ai jj=true:=by decide +kernel
lemma Yi:N fO jj 7:=e2 (I (J m8)) (F Bu b6) Te
lemma Yj:N fO jv 7:=a5 (G (H (I d4))) Yi
lemma Tf:b7 15445690 10553488 4892202 dv 32 31 8 [] Aj jv=true:=by decide +kernel
lemma Yk:N 15445690 jv 8:=e2 (G (J m8)) (F O7 b6) Tf
lemma Ck:d8 11534380 3:=g2 (a5 (J (I (I d4))) (e0 B1))
lemma Cl:d8 14680120 3:=g2 (a5 (H (I (I d4))) (e0 B1))
lemma A9:d8 eU 5:=g2 (a5 (I (I (I d4))) (e0 x3))
lemma P0:d8 fQ 5:=g2 (a5 (G (I (I d4))) (e0 A9))
lemma Cm:d8 ib 5:=g2 (a5 (J (G (I d4))) (e0 y5))
lemma P1:d8 gw 5:=g2 (a5 (H (G (I d4))) (e0 P0))
lemma Tg:b7 hG 119799813 135790602 dp 32 32 6 [] Ak a9=true:=by decide +kernel
lemma Cn:d8 hG 6:=p4 (J (H m8)) (F y5 b6) Tg
lemma Co:d8 hW 6:=g2 (a5 (I (G (I d4))) (e0 Cn))
lemma Th:b7 ik 4664066068 fB dN 32 32 4 [] Al a9=true:=by decide +kernel
lemma Yl:d8 ik 4:=p4 (H (H m8)) (F Xn b6) Th
lemma Cp:d8 hH 4:=g2 (a5 (G (G (I d4))) (e0 Yl))
lemma Ti:b7 ed iE hU dy ds 0x238628a28a18a4924 8 [] Am jr=true:=by decide +kernel
lemma Ym:a7 ed jr 8 []:=i2 (I (H m8)) (F (d5 3839 O9) (F (d5 3839 Ck) (F (d5 3839 Cl) (F (d5 3839 D5) (F Cb (F (d5 3839 P0) (F (d5 3839 B4) (F (d5 3839 Cm) (F (d5 3839 P1) (F (d5 3839 Co) (F (d5 3839 Cp) b6))))))))))) Ti
set_option maxHeartbeats 0 in
lemma Tj:b7 ed iE hU dy ds 0x238628a28a28a4924 8 [dJ] An a9=true:=by decide +kernel
lemma Yn:a7 ed a9 8 [dJ]:=i2 (G (H m8)) (F (e0 O9) (F (e0 Ck) (F (e0 Cl) (F (e0 D5) (F (e0 A9) (F (e0 P0) (F (e0 B4) (F (e0 Cm) (F (e0 P1) (F (e0 Co) (F (e0 Cp) b6))))))))))) Tj
abbrev kk:=J (G d4)
lemma Yo:a7 ed a9 8 []:=k4 dJ (J kk) Ym (k3 (H kk) Yn)
lemma Cq:d8 ed 8:=g2 (t5 Yo)
lemma Yp:d8 238551040 3:=g2 (a5 (I kk) (e0 B1))
lemma Yq:d8 187433664 5:=g2 (a5 (G kk) (e0 x3))
lemma D9:d8 fA 5:=g2 (a5 (J (H (G d4))) (e0 x3))
lemma Tk:b7 gJ 117703045 1572930 iM 32 32 6 [] Ao a9=true:=by decide +kernel
lemma P2:d8 gJ 6:=p4 (J (I m8)) (F x3 b6) Tk
lemma Tl:b7 hE 119800197 135791178 dz dK 0x218a29208a1 8 [] Ap a9=true:=by decide +kernel
lemma Cr:d8 hE 8:=p4 (H (I m8)) (F Cn (F y5 (F A8 (F Yp (F Yq (F D9 (F P2 b6))))))) Tl
lemma Yr:d8 16361718720 8:=g2 (a5 (H (H (G d4))) (e0 Cr))
lemma Ys:d8 1022611200 8:=g2 (a5 (I (H (G d4))) (e0 Cr))
lemma Yt:N gp jo 4:=a5 (G (H (G d4))) t4
lemma Yu:N dU jo 4:=a5 (J (I (G d4))) t4
lemma P4:d8 gY 6:=g2 (a5 (H (I (G d4))) (e0 P2))
lemma Tm:b7 dI eV eW dv dS 0x218e38e2 8 [] Aq jo=true:=by decide +kernel
lemma Yv:a7 dI jo 8 []:=i2 (I (I m8)) (F (d5 2047 A9) (F Q8 (F Yt (F Yu (F (d5 2047 P4) b6))))) Tm
lemma Yw:N gE jm 4:=a5 (I (I (G d4))) q5
lemma Yx:N 455 jm 4:=a5 (G (I (G d4))) q5
lemma Tn:b7 fm 8653189 1572962 dp eb 0x228a1 7 [] Ar jm=true:=by decide +kernel
lemma Yy:N fm jm 7:=e2 (G (I m8)) (F (d5 3967 x3) (F Yw (F Yx b6))) Tn
lemma Yz:N eP jw 7:=a5 (J (G (G d4))) Yy
lemma To:b7 dI eV eW dv eb 0x208a2 8 [dr] As jw=true:=by decide +kernel
lemma Za:a7 dI jw 8 [dr]:=i2 (J (G m8)) (F (d5 3583 A9) (F (d5 3583 D9) (F Yz b6))) To
lemma Zb:N fk jk 4:=a5 (H (G (G d4))) t4
lemma P3:d8 gZ 6:=g2 (a5 (I (G (G d4))) (e0 P2))
lemma Tp:b7 dI eV eW dv dS 0x218e38a2 8 jN At jk=true:=by decide +kernel
lemma Zc:a7 dI jk 8 jN:=i2 (H (G m8)) (F (d5 4031 D9) (F (d5 4031 D8) (F Zb (F Eh (F (d5 4031 P3) b6))))) Tp
lemma Tq:b7 fV 8653061 1048672 fr 0 0 5 [] Au a9=true:=by decide +kernel
lemma Cs:d8 fV 5:=p4 (I (G m8)) b6 Tq
lemma Tr:b7 dI eV eW dv dK 0x1f8a18628a2 8 jP Av jr=true:=by decide +kernel
lemma Zd:a7 dI jr 8 jP:=i2 (G (G m8)) (F (d5 3839 D9) (F (d5 3839 A9) (F (d5 3839 D8) (F (d5 3839 P3) (F (d5 3839 P4) (F (d5 3839 Cs) (F D7 b6))))))) Tr
lemma Ts:b7 dI eV eW dv dW 0x8a18628a2 8 [dq,dJ,di,dr] Aw a9=true:=by decide +kernel
lemma Ze:a7 dI a9 8 [dq,dJ,di,dr]:=i2 (v2 P6) (F (e0 D9) (F (e0 A9) (F (e0 D8) (F (e0 P3) (F (e0 P4) (F (e0 Cs) b6)))))) Ts
lemma Zf:a7 dI a9 8 jP:=k4 dJ (J kk) Zd (k3 (G (G (G d4))) Ze)
lemma Zg:a7 dI a9 8 jN:=k4 dq (J (J i7)) Zc (k3 (H (J i7)) Zf)
lemma Zh:a7 dI a9 8 [dr]:=k4 di (I (J i7)) Za (k3 (H kb) Zg)
lemma Zi:a7 dI a9 8 []:=k4 dr (G (J i7)) Yv (k3 (G kb) Zh)
lemma Ct:d8 dI 8:=g2 (t5 Zi)
lemma Zj:d8 49085156160 8:=g2 (a5 (J (H i7)) (e0 Ct))
lemma Cu:d8 13372659 7:=g2 (a5 (H (H i7)) (e0 A8))
lemma Zk:d8 13581504 7:=g2 (a5 (I (H i7)) (e0 Cu))
lemma Zl:d8 15732540 7:=g2 (a5 (G (H i7)) (e0 A8))
lemma Zr:d8 443023386 5:=g2 (a5 (J (I i7)) (e0 x4))
lemma Zs:N fk jj 4:=a5 (H (I i7)) I3
lemma Zt:N 51539610672 jj 4:=a5 (I (I i7)) r7
def N0:List E:=[⟨4032,gm,eK,gn,eJ,eL,gO,0,gO,0x41001041040041000000041041001041⟩,⟨0xfc0000,fD,ew,fE,ev,ex,gU,0,gU,0x41000040001041000041041041041041041⟩,⟨0x3f000000,eY,et,eZ,es,eu,gP,0,gP,0x1001040000000000001000000040040000⟩,⟨0xfc0000000,ej,fc,ek,ei,fd,gN,0,gN,0x40000000000000000041000000040001⟩,⟨0x41041041,eQ,eN,eR,eM,eO,gS,0,gS,0x40001001000041040040000001041000041⟩,⟨0x82082082,fs,eC,ft,eB,eD,gM,0,gM,0x41040000000001000041000001040⟩,⟨0x104104104,em,eS,en,el,eT,gL,0,gL,0x41000041041041040041040041⟩,⟨0x208208208,fJ,ep,fK,eo,er,gR,0,gR,0x40000040000000000001040041040041040⟩,⟨0x410410410,fh,ez,fj,ey,eA,gV,0,gV,0x41040040040001001000041000001041001⟩,⟨dW,fa,eG,fb,eF,eH,gQ,0,gQ,0x1041000001041041040001000041041000⟩]
set_option maxHeartbeats 0 in
lemma Qw:N0=j6 U dw Ax (B 4090):=by rfl
noncomputable abbrev Rg:=D0 U dw du aN bL
abbrev N6:List g7:=[⟨0,Nat.sub gB (e6 N0),N0⟩]
abbrev c7:=N6.flatMap (fun s=>i0 U aN bL 12 (true,s))
noncomputable abbrev g6:=C8 U dw du aN bL 12
noncomputable abbrev X:=C8 U dw du aN bL 11
abbrev u4:=(c7.take 1).flatMap (i0 U aN bL 11)
set_option maxHeartbeats 0 in
lemma Kn:(u4.take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ko:((u4.drop 1).take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kp:((u4.drop 3).take 3).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kq:((u4.drop 6).take 9).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kr:((u4.drop 15).take 6).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ks:((u4.drop 21).take 8).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kt:((u4.drop 29).take 9).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ku:(u4.drop 38).all (X)=true:=by decide +kernel
lemma Nr:u4.all (X)=true:=k5 Kn (a3 Ko (a3 Kp (a3 Kq (a3 Kr (a3 Ks (a3 Kt Ku))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qd:(c7.take 1).all (g6)=true:=l4 U dw du aN bL 9 (c7.take 1) (by decide +kernel) Nr
abbrev u5:=((c7.drop 1).take 1).flatMap (i0 U aN bL 11)
set_option maxHeartbeats 0 in
lemma La:(u5.take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lb:((u5.drop 1).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lc:((u5.drop 2).take 3).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ld:((u5.drop 5).take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Le:((u5.drop 7).take 15).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lf:((u5.drop 22).take 7).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lg:((u5.drop 29).take 10).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lh:(u5.drop 39).all (X)=true:=by decide +kernel
lemma Ns:u5.all (X)=true:=k5 La (a3 Lb (a3 Lc (a3 Ld (a3 Le (a3 Lf (a3 Lg Lh))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qe:((c7.drop 1).take 1).all (g6)=true:=l4 U dw du aN bL 9 ((c7.drop 1).take 1) (by decide +kernel) Ns
abbrev r9:=((c7.drop 2).take 1).flatMap (i0 U aN bL 11)
set_option maxHeartbeats 0 in
lemma Ll:(r9.take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lm:((r9.drop 1).take 5).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ln:((r9.drop 6).take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lo:((r9.drop 8).take 15).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lp:((r9.drop 23).take 3).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lq:((r9.drop 26).take 3).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lr:((r9.drop 29).take 5).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ls:((r9.drop 34).take 9).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lt:(r9.drop 43).all (X)=true:=by decide +kernel
lemma Nt:r9.all (X)=true:=k5 Ll (a3 Lm (a3 Ln (a3 Lo (a3 Lp (a3 Lq (a3 Lr (a3 Ls Lt)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qf:((c7.drop 2).take 1).all (g6)=true:=l4 U dw du aN bL 9 ((c7.drop 2).take 1) (by decide +kernel) Nt
abbrev n8:=((c7.drop 3).take 1).flatMap (i0 U aN bL 11)
set_option maxHeartbeats 0 in
lemma Lu:(n8.take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lv:((n8.drop 1).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lw:((n8.drop 2).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lx:((n8.drop 3).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ly:((n8.drop 4).take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lz:((n8.drop 6).take 6).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ma:((n8.drop 12).take 12).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mb:((n8.drop 24).take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mc:((n8.drop 26).take 3).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Md:((n8.drop 29).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kb:((n8.drop 30).take 4).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kc:((n8.drop 34).take 5).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kd:((n8.drop 39).take 7).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ke:(n8.drop 46).all (X)=true:=by decide +kernel
lemma Nu:n8.all (X)=true:=k5 Lu (a3 Lv (a3 Lw (a3 Lx (a3 Ly (a3 Lz (a3 Ma (a3 Mb (a3 Mc (a3 Md (a3 Kb (a3 Kc (a3 Kd Ke))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qg:((c7.drop 3).take 1).all (g6)=true:=l4 U dw du aN bL 9 ((c7.drop 3).take 1) (by decide +kernel) Nu
set_option maxHeartbeats 0 in
lemma Qh:((c7.drop 4).take 1).all (g6)=true:=by decide +kernel
abbrev w8:=((c7.drop 5).take 1).flatMap (i0 U aN bL 11)
set_option maxHeartbeats 0 in
lemma Me:(w8.take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mf:((w8.drop 2).take 7).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mg:((w8.drop 9).take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mh:((w8.drop 11).take 4).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mi:((w8.drop 15).take 7).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mj:((w8.drop 22).take 11).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mk:(w8.drop 33).all (X)=true:=by decide +kernel
lemma Nv:w8.all (X)=true:=k5 Me (a3 Mf (a3 Mg (a3 Mh (a3 Mi (a3 Mj Mk)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qi:((c7.drop 5).take 1).all (g6)=true:=l4 U dw du aN bL 9 ((c7.drop 5).take 1) (by decide +kernel) Nv
abbrev z8:=((c7.drop 6).take 1).flatMap (i0 U aN bL 11)
set_option maxHeartbeats 0 in
lemma Ml:(z8.take 8).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mm:((z8.drop 8).take 4).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mn:((z8.drop 12).take 11).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mo:((z8.drop 23).take 6).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mp:(z8.drop 29).all (X)=true:=by decide +kernel
lemma Nw:z8.all (X)=true:=k5 Ml (a3 Mm (a3 Mn (a3 Mo Mp)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qj:((c7.drop 6).take 1).all (g6)=true:=l4 U dw du aN bL 9 ((c7.drop 6).take 1) (by decide +kernel) Nw
abbrev y1:=((c7.drop 7).take 1).flatMap (i0 U aN bL 11)
set_option maxHeartbeats 0 in
lemma Mq:(y1.take 7).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mr:((y1.drop 7).take 3).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ms:((y1.drop 10).take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mt:((y1.drop 12).take 7).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mu:((y1.drop 19).take 7).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mv:(y1.drop 26).all (X)=true:=by decide +kernel
lemma Nx:y1.all (X)=true:=k5 Mq (a3 Mr (a3 Ms (a3 Mt (a3 Mu Mv))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qk:((c7.drop 7).take 1).all (g6)=true:=l4 U dw du aN bL 9 ((c7.drop 7).take 1) (by decide +kernel) Nx
abbrev C6:=((c7.drop 8).take 1).flatMap (i0 U aN bL 11)
set_option maxHeartbeats 0 in
lemma Mw:(C6.take 11).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mx:((C6.drop 11).take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma My:((C6.drop 13).take 19).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mz:(C6.drop 32).all (X)=true:=by decide +kernel
lemma Ny:C6.all (X)=true:=k5 Mw (a3 Mx (a3 My Mz))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ql:((c7.drop 8).take 1).all (g6)=true:=l4 U dw du aN bL 9 ((c7.drop 8).take 1) (by decide +kernel) Ny
abbrev y2:=((c7.drop 9).take 1).flatMap (i0 U aN bL 11)
set_option maxHeartbeats 0 in
lemma Na:(y2.take 6).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nb:((y2.drop 6).take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nc:((y2.drop 8).take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nd:((y2.drop 10).take 6).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nf:((y2.drop 16).take 7).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ng:(y2.drop 23).all (X)=true:=by decide +kernel
lemma Nz:y2.all (X)=true:=k5 Na (a3 Nb (a3 Nc (a3 Nd (a3 Nf Ng))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qm:((c7.drop 9).take 1).all (g6)=true:=l4 U dw du aN bL 9 ((c7.drop 9).take 1) (by decide +kernel) Nz
set_option maxHeartbeats 0 in
lemma Ov:((c7.drop 10).take 1).all (g6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ow:((c7.drop 11).take 1).all (g6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ox:((c7.drop 12).take 1).all (g6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oy:((c7.drop 13).take 2).all (g6)=true:=by decide +kernel
abbrev w6:=((c7.drop 15).take 1).flatMap (i0 U aN bL 11)
set_option maxHeartbeats 0 in
lemma Ho:(w6.take 4).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Hp:((w6.drop 4).take 5).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Hq:((w6.drop 9).take 13).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Hr:((w6.drop 22).take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Hs:((w6.drop 24).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ht:((w6.drop 25).take 9).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Hu:(w6.drop 34).all (X)=true:=by decide +kernel
lemma Kv:w6.all (X)=true:=k5 Ho (a3 Hp (a3 Hq (a3 Hr (a3 Hs (a3 Ht Hu)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oz:((c7.drop 15).take 1).all (g6)=true:=l4 U dw du aN bL 9 ((c7.drop 15).take 1) (by decide +kernel) Kv
set_option maxHeartbeats 0 in
lemma Pa:((c7.drop 16).take 1).all (g6)=true:=by decide +kernel
abbrev r0:=((c7.drop 17).take 1).flatMap (i0 U aN bL 11)
set_option maxHeartbeats 0 in
lemma Hv:(r0.take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Hw:((r0.drop 2).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Hx:((r0.drop 3).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Hy:((r0.drop 4).take 5).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Hz:((r0.drop 9).take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ia:((r0.drop 11).take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ib:((r0.drop 13).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ic:((r0.drop 14).take 10).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Id:((r0.drop 24).take 6).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ie:(r0.drop 30).all (X)=true:=by decide +kernel
lemma Kw:r0.all (X)=true:=k5 Hv (a3 Hw (a3 Hx (a3 Hy (a3 Hz (a3 Ia (a3 Ib (a3 Ic (a3 Id Ie))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pb:((c7.drop 17).take 1).all (g6)=true:=l4 U dw du aN bL 9 ((c7.drop 17).take 1) (by decide +kernel) Kw
abbrev r3:=((c7.drop 18).take 1).flatMap (i0 U aN bL 11)
set_option maxHeartbeats 0 in
lemma If:(r3.take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ig:((r3.drop 2).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ih:((r3.drop 3).take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ii:((r3.drop 5).take 7).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ij:((r3.drop 12).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ik:((r3.drop 13).take 3).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Il:((r3.drop 16).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Im:((r3.drop 17).take 17).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma In:((r3.drop 34).take 8).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Io:(r3.drop 42).all (X)=true:=by decide +kernel
lemma Kx:r3.all (X)=true:=k5 If (a3 Ig (a3 Ih (a3 Ii (a3 Ij (a3 Ik (a3 Il (a3 Im (a3 In Io))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pc:((c7.drop 18).take 1).all (g6)=true:=l4 U dw du aN bL 9 ((c7.drop 18).take 1) (by decide +kernel) Kx
abbrev r8:=((c7.drop 19).take 1).flatMap (i0 U aN bL 11)
set_option maxHeartbeats 0 in
lemma Ip:(r8.take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Iq:((r8.drop 2).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ir:((r8.drop 3).take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Is:((r8.drop 5).take 4).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma It:((r8.drop 9).take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Iu:((r8.drop 11).take 7).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Iv:((r8.drop 18).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Iw:((r8.drop 19).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ix:(r8.drop 20).all (X)=true:=by decide +kernel
lemma Ky:r8.all (X)=true:=k5 Ip (a3 Iq (a3 Ir (a3 Is (a3 It (a3 Iu (a3 Iv (a3 Iw Ix)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pd:((c7.drop 19).take 1).all (g6)=true:=l4 U dw du aN bL 9 ((c7.drop 19).take 1) (by decide +kernel) Ky
abbrev t8:=((c7.drop 20).take 1).flatMap (i0 U aN bL 11)
set_option maxHeartbeats 0 in
lemma Iy:(t8.take 3).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Iz:((t8.drop 3).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ja:((t8.drop 4).take 7).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jb:((t8.drop 11).take 3).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jc:((t8.drop 14).take 15).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jd:((t8.drop 29).take 3).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Je:((t8.drop 32).take 8).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jf:(t8.drop 40).all (X)=true:=by decide +kernel
lemma Kz:t8.all (X)=true:=k5 Iy (a3 Iz (a3 Ja (a3 Jb (a3 Jc (a3 Jd (a3 Je Jf))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pe:((c7.drop 20).take 1).all (g6)=true:=l4 U dw du aN bL 9 ((c7.drop 20).take 1) (by decide +kernel) Kz
abbrev z4:=((c7.drop 21).take 1).flatMap (i0 U aN bL 11)
set_option maxHeartbeats 0 in
lemma Jg:(z4.take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jh:((z4.drop 1).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ji:((z4.drop 2).take 9).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jj:((z4.drop 11).take 13).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jk:(z4.drop 24).all (X)=true:=by decide +kernel
lemma Li:z4.all (X)=true:=k5 Jg (a3 Jh (a3 Ji (a3 Jj Jk)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pf:((c7.drop 21).take 1).all (g6)=true:=l4 U dw du aN bL 9 ((c7.drop 21).take 1) (by decide +kernel) Li
set_option maxHeartbeats 0 in
lemma Pg:((c7.drop 22).take 1).all (g6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ph:((c7.drop 23).take 1).all (g6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pi:((c7.drop 24).take 1).all (g6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pj:((c7.drop 25).take 1).all (g6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pk:((c7.drop 26).take 1).all (g6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pl:((c7.drop 27).take 2).all (g6)=true:=by decide +kernel
abbrev n3:=((c7.drop 29).take 1).flatMap (i0 U aN bL 11)
set_option maxHeartbeats 0 in
lemma Jl:(n3.take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jm:((n3.drop 2).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jn:((n3.drop 3).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jo:((n3.drop 4).take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jp:((n3.drop 6).take 3).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jq:((n3.drop 9).take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jr:((n3.drop 11).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Js:((n3.drop 12).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jt:((n3.drop 13).take 1).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ju:((n3.drop 14).take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Hh:((n3.drop 16).take 3).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Hi:((n3.drop 19).take 5).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Hj:((n3.drop 24).take 8).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Hk:(n3.drop 32).all (X)=true:=by decide +kernel
lemma Lj:n3.all (X)=true:=k5 Jl (a3 Jm (a3 Jn (a3 Jo (a3 Jp (a3 Jq (a3 Jr (a3 Js (a3 Jt (a3 Ju (a3 Hh (a3 Hi (a3 Hj Hk))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pm:((c7.drop 29).take 1).all (g6)=true:=l4 U dw du aN bL 9 ((c7.drop 29).take 1) (by decide +kernel) Lj
abbrev x8:=((c7.drop 30).take 1).flatMap (i0 U aN bL 11)
set_option maxHeartbeats 0 in
lemma Jv:(x8.take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jw:((x8.drop 2).take 4).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jx:((x8.drop 6).take 2).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jy:((x8.drop 8).take 3).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jz:((x8.drop 11).take 8).all (X)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ka:(x8.drop 19).all (X)=true:=by decide +kernel
lemma Lk:x8.all (X)=true:=k5 Jv (a3 Jw (a3 Jx (a3 Jy (a3 Jz Ka))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pn:((c7.drop 30).take 1).all (g6)=true:=l4 U dw du aN bL 9 ((c7.drop 30).take 1) (by decide +kernel) Lk
set_option maxHeartbeats 0 in
lemma Po:((c7.drop 31).take 1).all (g6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pp:((c7.drop 32).take 1).all (g6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pq:((c7.drop 33).take 1).all (g6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pr:((c7.drop 34).take 6).all (g6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ps:((c7.drop 40).take 1).all (g6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pt:((c7.drop 41).take 2).all (g6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pu:((c7.drop 43).take 1).all (g6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pv:((c7.drop 44).take 1).all (g6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pw:(c7.drop 45).all (g6)=true:=by decide +kernel
lemma Rd:c7.all (g6)=true:=k5 Qd (a3 Qe (a3 Qf (a3 Qg (a3 Qh (a3 Qi (a3 Qj (a3 Qk (a3 Ql (a3 Qm (a3 Ov (a3 Ow (a3 Ox (a3 Oy (a3 Oz (a3 Pa (a3 Pb (a3 Pc (a3 Pd (a3 Pe (a3 Pf (a3 Pg (a3 Ph (a3 Pi (a3 Pj (a3 Pk (a3 Pl (a3 Pm (a3 Pn (a3 Po (a3 Pp (a3 Pq (a3 Pr (a3 Ps (a3 Pt (a3 Pu (a3 Pv Pw))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tt:N6.all (Rg 13)=true:=E8 U dw du aN bL 10 N6 (by decide +kernel) Rd
abbrev jV:=J (G i7)
lemma Zm:a7 U (B 4090) 13 (B 4090):=R5 Qw (v2 (y6 P6)) (F (a8 (G (I i7)) Yj) (F (d5 4090 A8) (F (a8 (G (I i7)) Yk) (F (d5 4090 Cq) (F (a8 (G (I i7)) B3) (F (d5 4090 Ct) (F (d5 4090 x4) (F (d5 4090 O6) (F (d5 4090 D5) (F (d5 4090 B4) (F (d5 4090 y5) (F (a8 jV I5) (F (a8 jV I6) (F (a8 jV t4) (F (a8 jV p3) (F (a8 jV q5) (F (a8 jV I1) (F (a8 jV B5) (F (d5 4090 Ef) (F (d5 4090 Zr) (F (a8 jV Zs) (F (a8 jV Zt) (F (a8 jV R0) (F (a8 jV Bn) b6)))))))))))))))))))))))) Tt
lemma Zn:a7 U jv 13 jv:=e3 e1 e4 (H (G i7)) B3
lemma Zo:a7 U jA 13 jA:=e3 e1 e4 (I (G i7)) D6
lemma Zp:a7 U jj 13 jj:=e3 e1 e4 (v2 (G (G i7))) E4
lemma Zu:d8 688036416 4:=g2 (a5 (y6 (G (G i7))) (e0 Ch))
def N1:List E:=[⟨63,0x7ffffffffc0000000000000000003fff,0x3803800c00e001c00c00380301801c03801c00e00c00e0180000000000010020202000002004777,0x7ffffffffc0000000000000000003888,0x3803800c00e001c00c00380301801c03801c00e00c00e01fffffffffc0010020202000002007888,0x3803800c00e001c00c00380301801c03801c00e00c00e0180000000000010020202000002004000,jd,0,jd,0x1040040041001⟩,⟨4032,gm,eK,gn,eJ,eL,0x40041,0,0x40041,0x1041041041041001000⟩,⟨0x3f000,0x3ffffffffe00000000000000000000000000001fff80000000,0xe007001801c007001800700601803800000000000300700601c01c00700020040408073f20040000,0x3ffffffffe000000000000000000000000000018c080000000,0xe007001801c00700180070060180383ffffffffe0300700601c01c0070002004040818c0a0040000,0xe007001801c007001800700601803800000000000300700601c01c00700020040408000020040000,0x40041040041041041,0,0x40041040041041041,0x1001000001000000000⟩,⟨0xfc0000,fD,ew,fE,ev,ex,ji,0,ji,0x41041041001041041⟩,⟨0x3f000000,eY,et,eZ,es,eu,0x1041041001001,0,0x1041041001001,0x1041040000000040040⟩,⟨0xfc0000000,ej,fc,ek,ei,fd,jg,0,jg,0x40040000041040041⟩,⟨0x41041041,eQ,eN,eR,eM,eO,0x1001000000040041,0,0x1001000000040041,0x1040040041041001000⟩,⟨0x82082082,fs,eC,ft,eB,eD,je,0,je,0x40041001001000⟩,⟨0x104104104,em,eS,en,el,eT,jh,0,jh,0x41041000001041041⟩,⟨0x208208208,fJ,ep,fK,eo,er,0x41041000001,0,0x41041000001,0x1041041000000041040⟩,⟨0x410410410,fh,ez,fj,ey,eA,jf,0,jf,0x1001041040040001⟩,⟨dW,fa,eG,fb,eF,eH,0x40000001001000,0,0x40000001001000,0x1041001041040040041⟩]
set_option maxHeartbeats 0 in
lemma Qx:N1=j6 U dw Ay (B 4095):=by rfl
noncomputable abbrev Rh:=D0 U dw du aN eI
abbrev N7:List g7:=[⟨0,Nat.sub jc (e6 N1),N1⟩]
abbrev A7:=N7.flatMap (fun s=>i0 U aN eI 12 (true,s))
noncomputable abbrev A6:=C8 U dw du aN eI 12
set_option maxHeartbeats 0 in
lemma Qn:(A7.take 1).all (A6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qo:((A7.drop 1).take 7).all (A6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qp:((A7.drop 8).take 11).all (A6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qq:((A7.drop 19).take 8).all (A6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qr:(A7.drop 27).all (A6)=true:=by decide +kernel
lemma Re:A7.all (A6)=true:=k5 Qn (a3 Qo (a3 Qp (a3 Qq Qr)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tu:N7.all (Rh 13)=true:=E8 U dw du aN eI 10 N7 (by decide +kernel) Re
lemma Zq:a7 U (B 4095) 13 (B 4095):=R5 Qx (y6 (y6 P6)) (F (d5 4095 D5) (F (d5 4095 P1) (F (d5 4095 A8) (F (d5 4095 Cq) (F (d5 4095 Cf) (F (d5 4095 Bv) (F (d5 4095 Zk) (F (d5 4095 Cu) (F (d5 4095 Zl) (F (d5 4095 Yr) (F (d5 4095 Ys) (F (d5 4095 Zj) (F (d5 4095 Zu) b6))))))))))))) Tu
abbrev Oe:List ℕ:=[2015,2031,2039,2042,2043,2045,2046,2047,3039,3055,3063,3066,3067,3069,3070,3071,3551,3567,3575,3578,3579,3581,3582,3583,3807,3823,3831,3834,3835,3837,3838,3839,3935,3951,3959,3962,3963,3965,3966,3967,3999,4015,4023,4026,4027,4029,4030,4031,4063,4079,4087,4090,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oi:b5 U f5 du aN 0 0 13 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hl:(o8 aN 0 0 13 [] U (j6 U f5 [] a9)).all (fun s=>Oe.any (fun m=>s.ws.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kg:d8 U 13:=Hn Oi e1 Hl (F bW (F cD (F cG (F cU (F cY (F cZ (F dA (F dB (F Ua (F Uv (F Uw (F Vd (F Ve (F Vf (F Vg (F Vk (F Vp (F Vq (F Vr (F Vw (F Vx (F Vy (F Vz (F Wa (F Wb (F Wi (F Wj (F Wm (F Wn (F Wo (F Wp (F Wq (F Wr (F Ws (F Wt (F Wu (F Wv (F Ww (F Wx (F Wy (F Wz (F Xa (F Xb (F Xc (F Xd (F Xe (F Xf (F Xg (F Yf (F Yg (F Yh (F Zm (F Zn (F Zo (F Zp (F Zq b6))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,M7 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(6302292373:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,i3 U (P5 U) (f1 u9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Ok i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f1 u9 i=0
      . exact Or.inl hx0
      . by_cases hx1:f1 u9 i=U
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Kk W0 (Nat.le_of_not_lt h))
 have hfin:f1 (C9 C.gates u9) C.output=f5:=by
  rw [← Oj,f1,Nj,List.map_map]
  congr 1;unfold u9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=F8 (nu2:=1) (Nk C.gates hF B7.1 B7.2.1 12 u9 (P5 U) W0 Qa hinv C.output hfin) hs (by rw [Ex];exact hN)
 rw [← B7.2.2] at hb
 exact Kg hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Rb (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (6302292373:ℕ).testBit (6*u.val+v.val)) C):14 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124801__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def M8:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[6,10]⟩,⟨.or,[1,5]⟩,⟨.and,[12,13]⟩,⟨.or,[3,12]⟩,⟨.or,[4,8]⟩,⟨.or,[3,9]⟩,⟨.or,[1,10]⟩,⟨.or,[16,18]⟩,⟨.or,[7,19]⟩,⟨.or,[14,17]⟩,⟨.or,[15,19]⟩,⟨.and,[20,21]⟩,⟨.not,[23]⟩,⟨.and,[22,24]⟩],25⟩
theorem Qu:PEqualNP.MetaComplexity.FanInTwo M8:=by
 intro g hg
 simp only [M8,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124801__k14_aux
open PEqualNP.Outside.V_meta_124801__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124801__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6302292373 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6302292373 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨M8, Qu, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Rb C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
