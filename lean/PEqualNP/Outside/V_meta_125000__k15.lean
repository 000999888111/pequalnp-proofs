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
namespace PEqualNP.Outside.V_meta_125000__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def g2:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>g2 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,g2 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,g2 k (nu - 1) (insert z av))
def i3:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>i3 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,i3 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,i3 u (un - 1) (insert z av0) av)
def Jd (e:Bool) (A:Finset α) (z:α):Prop :=
 match e with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def m9 (e:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Jd bop uop e A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def f2:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (m9 bop uop false s z s'/\f2 nu zs s') \/
   (0 < nu/\m9 bop uop true s z s'/\f2 (nu - 1) zs s')
variable {bop uop goal}
theorem A0 {k e nu2:ℕ} {av:Finset α} (h:g2 bop uop goal k e av) (f:e ≤ nu2) :
  g2 bop uop goal k nu2 av:=by
 induction k generalizing e nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip f)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,i,z,hz,ih tail f⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem S7 {k n e nu2:ℕ} {av:Finset α} (h:g2 bop uop goal k e av)
  (i:k ≤ n) (f:e ≤ nu2):g2 bop uop goal n nu2 av:=by
 have h1:g2 bop uop goal k nu2 av:=A0 h f
 induction i with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem E6 {k nu:ℕ} {f av2:Finset α} (h:g2 bop uop goal k nu f) (e:f ⊆ av2) :
  g2 bop uop goal k nu av2:=by
 induction k generalizing nu f av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,j,z,hz,tail⟩ | ⟨i,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,e ha,b,e hb,j,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
  . exact Or.inr (Or.inr ⟨i,a,e ha,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
theorem Bf {u un:ℕ} {e j av2:Finset α}
  (h:i3 bop uop u un e j) (f:av2 ⊆ j):i3 bop uop u un e av2:=by
 induction u generalizing un e with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,k,z,hz,tail⟩ | ⟨i,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,k,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨i,a,ha,z,hz,ih tail⟩)
theorem Ic {u un m mn:ℕ} {av0 av:Finset α}
  (hr:i3 bop uop u un av0 av) (hb:g2 bop uop goal m mn av) :
  g2 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using A0 (E6 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem Hp {u un:ℕ} {e av:Finset α} (h:i3 bop uop u un e av) :
 i3 bop uop (u+1) un e av:=Or.inl h
theorem Hr {u un:ℕ} {e av:Finset α} (h:i3 bop uop u un e av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (j:a≠b) (hz:z ∈ bop a b) :
  i3 bop uop (u+1) un e (insert z av):=by
 induction u generalizing un e with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,j,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,i,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,i,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨f,x,hx,w,hw,ih tail⟩)
theorem Hs {u un:ℕ} {e av:Finset α} (h:i3 bop uop u un e av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  i3 bop uop (u+1) (un+1) e (insert z av):=by
 induction u generalizing un e with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have i:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [i] using ih tail⟩)
theorem Hn {u un:ℕ} {j s s':Finset α} {z:α} {h:Bool}
  (hr:i3 bop uop u un j s) (hs:m9 bop uop h s z s') :
  i3 bop uop (u+1) (un+h.toNat) j s':=by
 rcases hs with ⟨A,rest,i,_,e,rfl⟩
 have f:rest ⊆ s:=e ▸ Finset.subset_union_right
 cases h with
 | false =>
  rcases i with ⟨a,b,k,rfl,hz⟩
  have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  simpa using Bf (Hr hr ha hb k hz) (Finset.insert_subset_insert z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  simpa using Bf (Hs hr ha hz) (Finset.insert_subset_insert z f)
theorem Ho {e nu2:ℕ} {zs:List α} {s:Finset α}
  (h:f2 bop uop goal e zs s) (j:e ≤ nu2) :
  f2 bop uop goal nu2 zs s:=by
 induction zs generalizing e nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨i,f⟩ | ⟨hpos,i,f⟩⟩
  . exact ⟨s',Or.inl ⟨i,ih f j⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,i,ih f (by omega)⟩⟩
theorem Hz {k nu:ℕ} {av:Finset α} (h:g2 bop uop goal k nu av) :
  ∃ zs:List α,zs.length ≤ k/\∃ s ⊆ av,f2 bop uop goal nu zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,Ho l (by omega)⟩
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
theorem Hj {nu:ℕ} {zs:List α} {s:Finset α} (h:f2 bop uop goal nu zs s) :
  g2 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,j,_,e,rfl⟩,i⟩ | ⟨k,⟨A,rest,j,_,e,rfl⟩,i⟩⟩
  . have hb:=ih i
    have f:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right)
    rcases j with ⟨a,b,l,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,e ▸ Finset.mem_union_left _ (by simp),
     b,e ▸ Finset.mem_union_left _ (by simp),l,z,hz,E6 hb f⟩)
  . have hb:=ih i
    have f:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right)
    rcases j with ⟨a,rfl,hz⟩
    exact Or.inr (Or.inr ⟨k,a,e ▸ Finset.mem_union_left _ (by simp),z,hz,E6 hb f⟩)
theorem n5 {nu:ℕ} {zs:List α} {s:Finset α} (h:f2 bop uop goal nu zs s) :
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
theorem dQ (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:f2 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
theorem dR (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:f2 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
theorem Bh (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:f2 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,e,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=n5 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) rest;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];simp only [List.length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih j hcard'
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases k a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . have i:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=n5 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) rest;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def L1 (e:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,Jd bop uop e A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i5:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (L1 bop uop false ls s z s'/\i5 nu z zs s') \/
   (0 < nu/\L1 bop uop true ls s z s'/\i5 (nu - 1) z zs s')
variable {bop uop goal}
theorem k4 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:i5 bop uop goal nu ls zs s) :
  f2 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,f,_,hz,hs,hs'⟩,e⟩ | ⟨i,⟨A,rest,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',Or.inr ⟨i,⟨A,rest,f,hz,hs,hs'⟩,ih e⟩⟩
theorem dW {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:i5 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  i5 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,k,l,e,hs,rfl⟩,j⟩ | ⟨_,⟨A,rest,k,_,e,hs,rfl⟩,j⟩⟩
  . have i:z ∉ rest:=fun hm=>e (hs ▸ Finset.mem_union_right _ hm)
    have ht:=n5 (k4 j);rw [Finset.card_insert_of_notMem i] at ht
    rcases k with ⟨a,b,m,rfl,hz⟩
    have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];rw [hs] at hc;simp only [List.length_cons] at hc;omega
    exact ⟨insert z rest,Or.inl ⟨⟨{a,b},rest,⟨a,b,m,rfl,hz⟩,l,e,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ rest:=fun hm=>e (hs ▸ Finset.mem_union_right _ hm)
    have ht:=n5 (k4 j);rw [Finset.card_insert_of_notMem i] at ht
    rcases k with ⟨a,rfl,_⟩
    have hu:=Finset.card_union_le ({a}:Finset ℕ) rest;rw [hs] at hc;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
lemma eW {q p:Bool} {s0 s1 e7:Finset ℕ} {z1 z2:ℕ}
  (h1:m9 bop uop q s0 z1 s1) (h2:m9 bop uop p s1 z2 e7)
  (a0:¬ L1 bop uop p z1 s1 z2 e7) :
  (∃ s' ⊆ s0,m9 bop uop q s' z1 e7) \/
  (z2 < z1/\∃ sm,m9 bop uop p s0 z2 sm/\m9 bop uop q sm z1 e7):=by
 rcases h1 with ⟨A1,r1,y,k,hs0,hs1⟩
 rcases h2 with ⟨A2,r2,v,j,hs1',z⟩
 have ab:z1≠z2:=fun he=>j (hs1 ▸ he ▸ Finset.mem_insert_self _ _);have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  a0 ⟨A2,r2,v,hc,j,hs1',z⟩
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
def F5:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\F5 xs ys)
 | _,_=>False
lemma dV (e:List ℕ) {xs ys:List ℕ} (h:F5 xs ys) :
  F5 (e++xs) (e++ys):=by
 induction e with
 | nil=>exact h
 | cons a e ih=>exact Or.inr ⟨rfl,ih⟩
lemma fG:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ F5 ys xs:=by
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
  have o:∃ tl:List ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec e;obtain ⟨tl0,i,l,h⟩:=ih (fun tl=>P (a0::tl)) o;refine ⟨a0::tl0,by simp [i],l,fun ys k m j=>?_⟩
  cases ys with
  | nil=>simp at k
  | cons b yt =>
   rcases j with n | ⟨rfl,hlex'⟩
   . exact Nat.find_min e n ⟨yt,Nat.succ.inj k,m⟩
   . exact h yt (Nat.succ.inj k) m hlex'
def n9 (f:ℕ->ℕ->Finset ℕ) (e:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (m9 f e false s0 z sm/\n9 f e un zs sm s) \/
   (0 < un/\m9 f e true s0 z sm/\n9 f e (un - 1) zs sm s)
lemma eG {u1 u2:ℕ} {p q:List ℕ} {s0 s1 e7:Finset ℕ}
  (h1:n9 bop uop u1 p s0 s1) (h2:n9 bop uop u2 q s1 e7) :
  n9 bop uop (u1+u2) (p++q) s0 e7:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma eX {un:ℕ} {e:Bool} {p:List ℕ} {s0 s1 e7:Finset ℕ} {z:ℕ}
  (h1:n9 bop uop un p s0 s1) (h2:m9 bop uop e s1 z e7) :
  n9 bop uop (un+e.toNat) (p++[z]) s0 e7:=by
 apply eG h1
 cases e with
 | false=>exact ⟨e7,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨e7,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma dK {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:n9 bop uop u1 p s0 s1) (h2:f2 bop uop goal u2 q s1) :
  f2 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma dS {un:ℕ} {p:List ℕ} {f s0 s:Finset ℕ}
  (l:s0 ⊆ f) (h:n9 bop uop un p s0 s) :
  i3 bop uop p.length un f s:=by
 have go:∀ (p:List ℕ) (u e un1:ℕ) (s1 e7:Finset ℕ),
   i3 bop uop u e f s1->n9 bop uop un1 p s1 e7 ->
   i3 bop uop (u+p.length) (e+un1) f e7:=by
  intro p;induction p with
  | nil =>
   intro u e un1 s1 e7 hr i
   rcases i with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u e un1 s1 e7 hr i
   rcases i with ⟨sm,⟨k,j⟩ | ⟨hpos,k,j⟩⟩
   . have hr':=Hn hr k
     have res:=ih (u+1) e un1 sm e7 (by simpa using hr') j
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Hn hr k
     have res:=ih (u+1) (e+1) (un1 - 1) sm e7 (by simpa using hr') j
     have m:(e+1)+(un1 - 1)=e+un1:=by omega
     rw [m] at res;simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s l h
lemma dM:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (h s:Finset ℕ),
  n9 bop uop un (L++[z1]) h s ->
  ∃ (i:Bool) (e:ℕ) (f:Finset ℕ),
   e+i.toNat=un/\n9 bop uop e L h f/\m9 bop uop i f z1 s:=by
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
lemma eE {k t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (aa:∀ zs,zs.length < t->∀ s ⊆ av0,¬ f2 bop uop goal k zs s)
  (a0:∀ ys,ys.length=t->(∃ s' ⊆ av0,f2 bop uop goal k ys s')->¬ F5 ys full_zs) :
  ∀ (o:List ℕ) (p:List ℕ) (h f:ℕ) (s:Finset ℕ),
   h+f ≤ k ->
   p++o=full_zs ->
   full_zs.length=t ->
   n9 bop uop h p s0 s ->
   f2 bop uop goal f o s ->
   i5 bop uop goal f (p.getLastD 0) o s:=by
 intro o;induction o with
 | nil=>intro p h f s _ _ _ _ am;exact am
 | cons z2 o ih =>
  intro p h f s hsum j x n am;have r:∀ (m:Bool) (i:ℕ) (s_next:Finset ℕ),
    m.toNat+i ≤ f ->
    m9 bop uop m s z2 s_next ->
    f2 bop uop goal i o s_next ->
    L1 bop uop m (p.getLastD 0) s z2 s_next /\
    i5 bop uop goal i z2 o s_next:=by
   intro m i s_next hnu2 q e;have aj:L1 bop uop m (p.getLastD 0) s z2 s_next:=by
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
      dM prev_rev.reverse h z1 s0 s (hp ▸ n)
     rcases eW ap q hnot with ⟨s',hs'sub,l⟩ | ⟨aw,sm,ad,ac⟩
     . have ai:i3 bop uop prev_rev.reverse.length u_prev av0 s' :=
        Bf (dS hs0 u) hs'sub
       have v:f2 bop uop goal (isU1.toNat+i) (z1::o) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨l,by simpa using e⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,l,by simpa using e⟩⟩
       have al:g2 bop uop goal (1+o.length) (isU1.toNat+i) s':=by
        simpa [Nat.add_comm] using Hj v
       have ag:g2 bop uop goal (prev_rev.reverse.length+(1+o.length)) k av0 :=
        A0 (Ic ai al) (by omega)
       obtain ⟨zs',hzs'_le,s_w,aq,ah⟩:=Hz ag;have ak:zs'.length < t:=by
        rw [← j,hp] at x;simp only [List.length_append,List.length_cons,List.length_nil] at x;omega
       exact aa zs' ak s_w aq ah
     . let ys:=prev_rev.reverse++(z2::z1::o)
       have z:f2 bop uop goal (m.toNat+(isU1.toNat+i)) (z2::z1::o) s_prev:=by
        have h1:f2 bop uop goal (isU1.toNat+i) (z1::o) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨ac,by simpa using e⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,ac,by simpa using e⟩⟩
        cases m with
        | false=>exact ⟨sm,Or.inl ⟨ad,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,ad,by simpa using h1⟩⟩
       have af:f2 bop uop goal k ys s0 :=
        Ho (dK u z) (by omega)
       have ab:ys.length=t:=by
        rw [← j,hp] at x;simp only [ys,List.length_append,List.length_cons,List.length_nil] at x ⊢;omega
       have au:F5 ys full_zs:=by
        have ao:full_zs=prev_rev.reverse++(z1::z2::o):=by rw [← j,hp];simp
        rw [ao];exact dV prev_rev.reverse (Or.inl aw)
       exact a0 ys ab ⟨s0,hs0,af⟩ au
   have hreach':n9 bop uop (h+m.toNat) (p++[z2]) s0 s_next:=eX n q;have heq':(p++[z2])++o=full_zs:=by simpa [List.append_assoc] using j
   have hlast':(p++[z2]).getLastD 0=z2:=by simp
   have htl_por:=ih (p++[z2]) (h+m.toNat) i s_next (by omega) heq' x hreach' e
   rw [hlast'] at htl_por;exact ⟨aj,htl_por⟩
  rcases am with ⟨s_next,⟨q,e⟩ | ⟨ar,q,e⟩⟩
  . obtain ⟨an,ae⟩:=r false f s_next (by simp) q e
    exact ⟨s_next,Or.inl ⟨an,ae⟩⟩
  . obtain ⟨an,ae⟩:=r true (f - 1) s_next (by simp;omega) q e
    exact ⟨s_next,Or.inr ⟨ar,an,ae⟩⟩
theorem eZ {k nu:ℕ} {j:Finset ℕ} (h:g2 bop uop goal k nu j) :
  ∃ zs:List ℕ,zs.length ≤ k/\∃ s ⊆ j,i5 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,p,s0,hs0,l⟩:=Hz h;have n:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ j,f2 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,l⟩
 let t:=Nat.find n
 have m:t ≤ k:=le_trans (Nat.find_min' n ⟨zs0,rfl,s0,hs0,l⟩) p;have i:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ j,f2 bop uop goal nu zs s:=Nat.find_spec n;have f:∀ zs,zs.length < t->∀ s ⊆ j,¬ f2 bop uop goal nu zs s:=by
  intro zs q s hs o;exact Nat.find_min n q ⟨zs,rfl,s,hs,o⟩
 obtain ⟨zs,e,⟨s,hs,o⟩,hlex_min⟩ :=
  fG t (fun xs=>∃ s ⊆ j,f2 bop uop goal nu xs s) i
 refine ⟨zs,e ▸ m,s,hs,?_⟩;have hpor:=eE hs f hlex_min zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ o
 simpa using hpor
end Por
section Lists
theorem hI {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem hX {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem u4 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 hI L f c h1 h2
theorem j0 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 hX L f s c h1 h2
theorem a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem hO {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem S1 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma It {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma e9 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma e4 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma q5 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem e5 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def c4 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma T0 (x l:ℕ):c4 x l=(x/64^l) % 64:=by
 unfold c4;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma n7 (x:ℕ):c4 x 0=x % 64:=by rw [T0];simp
lemma n6 (x l:ℕ):c4 x (l+1)=c4 (x/64) l:=by
 rw [T0,T0,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma x7 (x y l:ℕ):c4 (x&&&y) l=c4 x l&&&c4 y l:=by
 unfold c4;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma L4 (x y l:ℕ):c4 (x|||y) l=c4 x l|||c4 y l:=by
 unfold c4;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Hm:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c4 x l+c4 y l < 64) ->
  x+y < 64^L/\∀ l < L,c4 (x+y) l=c4 x l+c4 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:x % 64+y % 64 < 64:=by simpa [n7] using e 0 (Nat.zero_lt_succ L)
  have f:∀ l < L,c4 (x/64) l+c4 (y/64) l < 64:=fun l hl=>by
   simpa [n6] using e (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [n7,n7,n7,i]
    | succ l=>rw [n6,n6,n6,j];exact h l (Nat.lt_of_succ_lt_succ hl)
lemma j7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c4 y l ≤ c4 x l) ->
  x - y < 64^L/\∀ l < L,c4 (x - y) l=c4 x l - c4 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have p:x=0:=by simp at hx;omega
  have o:y=0:=by simp at hy;omega
  subst p o;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy n;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:y % 64 ≤ x % 64:=by simpa [n7] using n 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,c4 (y/64) l ≤ c4 (x/64) l:=fun l hl=>by
   simpa [n6] using n (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have hge_div:y/64 ≤ x/64:=by
   by_contra m
   have q:x/64 < y/64:=Nat.lt_of_not_le m
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c4 b l ≤ c4 a l)->b ≤ a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64 ≤ a % 64:=by simpa [n7] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [n6] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [n7,n7,n7,i]
  | succ l=>rw [n6,n6,n6,j];exact f l (Nat.lt_of_succ_lt_succ hl)
def g4:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g4 L
def g9 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*g9 K rest
lemma x5:∀ (L x:ℕ),x < 64^L ->
  (x&&&g4 L=g4 L<->∀ l < L,32 ≤ c4 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [g4]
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
  rw [f];unfold g4;have hm:(32+64*g4 L) % 64=32:=by omega
  have hd:(32+64*g4 L)/64=g4 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32 ≤ v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [n7];exact h0
    | succ l=>rw [n6];exact k l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [n7] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [n6] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma S2 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K ≤ 30) (h:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 19+K) :
  g9 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,c4 (g9 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [g9],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=h p (by simp)
  obtain ⟨hlt,e⟩:=ih (fun q hq=>h q (List.mem_cons_of_mem _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold g9;refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [n7];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [n6];have f:((32+K - p.2)+64*g9 K rest)/64=g9 K rest:=by omega
     rw [f];simpa [List.getD_cons_succ] using e l (Nat.lt_of_succ_lt_succ hl)
lemma K3 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Cc {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u|||v) ≤ 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Bu {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u&&&v) ≤ 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma fM {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma eP {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma eY {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma fN {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u|||x)|||(v&&&y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma fP {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u&&&x)|||(v|||y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma A3 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def d3 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d8 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def g0 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Ir (M a b:ℕ):d3 M a b=d3 M b a:=by
 simp [d3,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma n8 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma o8 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma L2 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma x8 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Ht {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:g0 M' av (a&&&M')) (hb:g0 M' av (b&&&M'))
  (hz:z ∈ d3 M a b) :
  g0 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ d3 M' a' b'):=by
 simp only [d3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [n8] at h0 h1 ⊢
       rcases ha with k | j | f
       . simp [k] at h0
       . left;rw [j,Nat.and_comm,n8];simpa [Nat.and_self] using hb
       . rcases hb with i | h | e
         . simp [i] at h0
         . left;rw [h,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [o8] at h0 h1 ⊢
       rcases ha with k | j | f
       . left;rw [k,Nat.zero_or];exact hb
       . rw [j,Nat.or_comm,x8 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with i | h | e
         . left;rw [i,Nat.or_zero];exact Or.inr (Or.inr f)
         . rw [h,x8 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Hu {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:g0 M' av (a&&&M')) (hz:z ∈ d8 M a) :
  g0 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d8 M' a'):=by
 simp only [d8,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [L2 e]
 rcases ha with i | h | f
 . left;right;left;simp [i]
 . left;left;simp [h]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',f,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def d7 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma p9 (M' w:ℕ):d7 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold d7;simp
theorem Hi {M M' target:ℕ} (v:M'&&&M=M')
  (ae:target&&&M'≠0) (ad:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   f2 (d3 M) (d8 M) target nu zs s ->
   (∀ w ∈ s,g0 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>d7 M' w=true)).card ≤ zs.length /\
    g2 (d3 M') (d8 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av y i;change s={target} at y;subst y;have ag:d7 M' target=false:=by
   cases h:d7 M' target
   . rfl
   . rcases (p9 M' target).mp h with h0 | h1
     . exact absurd h0 ae
     . exact absurd h1 ad
  have ah:({target}:Finset ℕ).filter (fun w=>d7 M' w=true)=∅:=by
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
  . have a0:z ∉ rest:=fun hm=>t (hs ▸ Finset.mem_union_right _ hm)
    have f:∀ w ∈ rest,g0 M' av (w&&&M'):=fun w hw =>
     i w (hs ▸ Finset.mem_union_right _ hw)
    have o:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have u:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=i a o;have hb_inv:=i b u;have e:(s.filter (fun w=>d7 M' w=true)).card ≤
      (rest.filter (fun w=>d7 M' w=true)).card +
      (if d7 M' a=true then 1 else 0)+(if d7 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union];have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>d7 M' w=true))
      (rest.filter (fun w=>d7 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>d7 M' w=true)).card ≤
       (if d7 M' a=true then 1 else 0)+(if d7 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton];split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>d7 M' w=true)).card =
      (rest.filter (fun w=>d7 M' w=true)).card+(if d7 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert];split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>a0 (Finset.mem_filter.mp hm).1)]
     . simp
    have p:d7 M' a=true->d7 M' b=true->d7 M' z=true:=by
     intro k n;rw [p9] at k n ⊢;simp only [d3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [n8]
       rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [o8]
       rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases q:d7 M' a=true\/d7 M' b=true\/d7 M' z=true
    . have j:g0 M' av (z&&&M'):=by
       rcases q with k | n | hfz
       . rcases (p9 M' a).mp k with h0 | h1
         . simp only [d3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [n8,h0];left;simp
           . rw [o8,h0,Nat.zero_or];exact hb_inv
         . simp only [d3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [n8,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [o8,h1,Nat.or_comm,x8 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (p9 M' b).mp n with h0 | h1
         . simp only [d3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [n8,h0];left;simp
           . rw [o8,h0,Nat.or_zero];exact ha_inv
         . simp only [d3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [n8,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [o8,h1,x8 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (p9 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,g0 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z rest) av r hinv';refine ⟨m',?_,hb'⟩;simp only [List.length_cons]
      cases k:d7 M' a <;> cases n:d7 M' b
      . simp only [k,n,Bool.false_eq_true,↓reduceIte] at e hcard_s';omega
      . simp only [k,n,Bool.false_eq_true,↓reduceIte] at e hcard_s';omega
      . simp only [k,n,Bool.false_eq_true,↓reduceIte] at e hcard_s';omega
      . have hfz:=p k n
        simp only [k,n,hfz,↓reduceIte] at e hcard_s';omega
    . push Not at q
      obtain ⟨k,n,hfz⟩:=q;have hfa':d7 M' a=false:=Bool.eq_false_iff.mpr k;have hfb':d7 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':d7 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at e hcard_s'
      rcases Ht av ha_inv hb_inv hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,g0 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) av r hinv';exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,g0 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) (insert (z&&&M') av) r hinv';exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have a0:z ∉ rest:=fun hm=>t (hs ▸ Finset.mem_union_right _ hm)
    have f:∀ w ∈ rest,g0 M' av (w&&&M'):=fun w hw =>
     i w (hs ▸ Finset.mem_union_right _ hw)
    have o:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=i a o;have ab:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1);have l:d7 M' z=d7 M' a:=by
     rw [ab,Bool.eq_iff_iff,p9,p9,L2 v];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have e:(s.filter (fun w=>d7 M' w=true)).card ≤
      (rest.filter (fun w=>d7 M' w=true)).card+(if d7 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton];have hu:=Finset.card_union_le (if d7 M' a=true then {a} else ∅)
      (rest.filter (fun w=>d7 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>d7 M' w=true)).card =
      (rest.filter (fun w=>d7 M' w=true)).card+(if d7 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,l];split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>a0 (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases k:d7 M' a=true
    . have j:g0 M' av (z&&&M'):=by
       rcases (p9 M' z).mp (l ▸ k) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,g0 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av r hinv';exact ⟨m',by simp only [List.length_cons];omega,A0 hb' (by omega)⟩
    . rcases Hu v av ha_inv hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,g0 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av r hinv';exact ⟨m',by simp only [List.length_cons];omega,A0 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z rest,g0 M' (insert (z&&&M') av) (w&&&M'):=by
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
def t5:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*t5 l
theorem Bq (l:List Bool) (i:ℕ):(t5 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [t5]
 | cons b l ih =>
  cases i with
  | zero=>simp only [t5,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [t5];cases b
   . simp
   . simp;omega
lemma U2 (w p:ℕ):Nat.beq (Nat.land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [Bool.not_false,beq_iff_eq];apply Nat.eq_of_testBit_eq;intro k
   rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [Bool.not_true,beq_eq_false_iff_ne];intro h0
   have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def n3 (e:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (Nat.beq (Nat.land w (Nat.pow 2 pq.1)) 0)) e
def n2 (e:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (Nat.beq (Nat.land w (Nat.pow 2 pq.2)) 0)) e
lemma yR (e:List (ℕ×ℕ)) (w:ℕ):n3 e w=t5 (e.map fun pq=>w.testBit pq.1):=by
 induction e with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (n3 tl w))) (Nat.mul 2 (n3 tl w)) (Nat.beq (Nat.land w (Nat.pow 2 pq.1)) 0)=_;rw [U2,ih,List.map_cons,t5];cases w.testBit pq.1 <;> simp
lemma yQ (e:List (ℕ×ℕ)) (w:ℕ):n2 e w=t5 (e.map fun pq=>w.testBit pq.2):=by
 induction e with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (n2 tl w))) (Nat.mul 2 (n2 tl w)) (Nat.beq (Nat.land w (Nat.pow 2 pq.2)) 0)=_;rw [U2,ih,List.map_cons,t5];cases w.testBit pq.2 <;> simp
lemma Id {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma o7 (e:List (ℕ×ℕ)) (w r:ℕ) :
  (n3 e w).testBit r=if h:r < e.length then w.testBit e[r].1 else false:=by
 rw [yR,Bq,Id]
lemma o6 (e:List (ℕ×ℕ)) (w r:ℕ) :
  (n2 e w).testBit r=if h:r < e.length then w.testBit e[r].2 else false:=by
 rw [yQ,Bq,Id]
lemma iJ (e:List (ℕ×ℕ)) (a b:ℕ):n3 e (a&&&b)=n3 e a&&&n3 e b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,o7,o7,o7];split_ifs <;> simp
lemma jQ (e:List (ℕ×ℕ)) (a b:ℕ):n3 e (a|||b)=n3 e a|||n3 e b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,o7,o7,o7];split_ifs <;> simp
lemma iD (e:List (ℕ×ℕ)) (a b:ℕ):n2 e (a&&&b)=n2 e a&&&n2 e b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,o6,o6,o6];split_ifs <;> simp
lemma iW (e:List (ℕ×ℕ)) (a b:ℕ):n2 e (a|||b)=n2 e a|||n2 e b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,o6,o6,o6];split_ifs <;> simp
lemma iK {M:ℕ} {e:List (ℕ×ℕ)} (hM:∀ pq ∈ e,M.testBit pq.1=true) (a:ℕ) :
  n3 e (M^^^a)=(2^e.length - 1)^^^n3 e a:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,o7,o7]
 by_cases hr:r < e.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma iE {M:ℕ} {e:List (ℕ×ℕ)} (hM:∀ pq ∈ e,M.testBit pq.2=true) (a:ℕ) :
  n2 e (M^^^a)=(2^e.length - 1)^^^n2 e a:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,o6,o6]
 by_cases hr:r < e.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def L5 (M target:ℕ) (e:List ℕ):List (ℕ×ℕ) :=
 (e.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (e.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def Bv (pq:ℕ×ℕ):Bool :=
 Nat.beq (pq.1/6) (pq.2/6)||Nat.beq (pq.1 % 6) (pq.2 % 6)
def q3 (M target:ℕ) (e:List ℕ):List (ℕ×ℕ) :=
 let pos:=e.filter fun b=>M.testBit b&&target.testBit b
 let neg:=e.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Bv (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Bv (p,q)).map fun q=>(p,q))
lemma Bk (M target:ℕ) (e:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ q3 M target e<->pq ∈ L5 M target e:=by
 simp only [q3,L5,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Bv (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Bo (M target:ℕ) (e:List ℕ) :
  ∀ pq ∈ q3 M target e,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq f;rw [Bk] at f;simp only [L5,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at f
 rcases f with ⟨p,⟨_,k,i⟩,q,⟨_,j,h⟩,rfl⟩
 exact ⟨k,i,j,h⟩
end Encoding
structure V where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 deriving DecidableEq
structure d6 where
 ls:ℕ
 pz:ℕ
 ws:List V
 deriving DecidableEq
section FastEval
def b4 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def x4 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem g7 (n:ℕ) (f:ℕ->Bool):b4 n f=f n:=by cases n <;> rfl
theorem T6 {α:Type} (n:ℕ) (f:ℕ->α):x4 n f=f n:=by cases n <;> rfl
def e3 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem i9 (x y:Bool):e3 x y=(x||y):=by cases x <;> rfl
def g1 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  true
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Nat.beq ls 0)
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  (Nat.ble s ls)
def p3 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  true
  (Bool.rec (motive:=fun _=>Bool)
   (Nat.beq ls 0)
   true (Nat.beq a ls))
  (Nat.ble s ls)
theorem A6 (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):g1 ls a b s=true:=by
 unfold g1;simp only [e5]
 rcases h with rfl | h | h | f
 . cases Nat.ble s 0 <;> cases Nat.beq a 0 <;> cases Nat.beq b 0 <;> simp
 . subst h;cases Nat.ble s ls <;> simp
 . subst h;cases Nat.ble s ls <;> cases Nat.beq a ls <;> simp
 . have e:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_gt f)
   simp [e]
theorem hV (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):p3 ls a s=true:=by
 unfold p3;simp only [e5]
 rcases h with rfl | h | f
 . cases Nat.ble s 0 <;> cases Nat.beq a 0 <;> simp
 . subst h;cases Nat.ble s ls <;> simp
 . have e:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_gt f)
   simp [e]
lemma i1 {x y:ℕ} (h:x≠y):Nat.beq x y=false:=by
 cases hx:Nat.beq x y
 . rfl
 . exact absurd (Nat.beq_eq.mp hx) h
lemma v7 {x y:ℕ} (h:y < x):Nat.ble x y=false:=by
 cases hx:Nat.ble x y
 . rfl
 . exact absurd (Nat.le_of_ble_eq_true hx) (Nat.not_le_of_gt h)
lemma Bp {x y:ℕ} (h:Nat.ble x y=false):y < x:=by
 cases Nat.lt_or_ge y x with
 | inl hlt=>exact hlt
 | inr hle=>exfalso;have:=Nat.ble_eq_true_of_le hle;simp [this] at h
lemma y0 {ls a b s:ℕ} (h:ls=0\/a=ls):g1 ls a b s=true:=by
 rcases h with rfl | h
 . exact A6 0 a b s (Or.inl rfl)
 . exact A6 ls a b s (Or.inr (Or.inl h.symm))
lemma fV {ls a b:ℕ} (f:ls≠0) (ha:a≠ls) (e:a ≤ ls) (hb:b≠ls) :
  g1 ls a b (Nat.land a b)=false:=by
 unfold g1;simp only [e5];have h:Nat.ble (Nat.land a b) ls=true:=Nat.ble_eq_true_of_le (Nat.le_trans (e9 a b ▸ Nat.and_le_left) e);rw [h,i1 ha,i1 hb,i1 f];rfl
lemma Im {ls a b:ℕ} (e:ls≠0) (ha:a≠ls) (hb:b≠ls) :
  g1 ls a b (Nat.lor a b)=!(Nat.ble (Nat.lor a b) ls):=by
 unfold g1;simp only [e5];rw [i1 ha,i1 hb,i1 e];cases Nat.ble (Nat.lor a b) ls <;> rfl
lemma gP {ls a b:ℕ} (e:ls < a):g1 ls a b (Nat.lor a b)=true :=
 A6 ls a b (Nat.lor a b) (Or.inr (Or.inr (Or.inr (Nat.lt_of_lt_of_le e (e4 a b ▸ Nat.left_le_or)))))
lemma fC {ls a b:ℕ} (f:ls≠0) (ha:a≠ls) (hb:b≠ls) (e:b ≤ ls) :
  g1 ls a b (Nat.land a b)=false:=by
 unfold g1;simp only [e5];have h:Nat.ble (Nat.land a b) ls=true:=Nat.ble_eq_true_of_le (Nat.le_trans (e9 a b ▸ Nat.and_le_right) e);rw [h,i1 ha,i1 hb,i1 f];rfl
lemma Ib {ls a b:ℕ} (e:ls≠0) (ha:a≠ls) (hb:b≠ls) :
  g1 ls a b (Nat.land a b)=!(Nat.ble (Nat.land a b) ls):=by
 unfold g1;simp only [e5];rw [i1 ha,i1 hb,i1 e];cases Nat.ble (Nat.land a b) ls <;> rfl
lemma v0 (a b:Bool):(if a=true then true else b)=(a||b):=by cases a <;> rfl
lemma A5 (a b c:Bool):(if a=true then true else if b=true then true else c)=(a||b||c):=by
 cases a <;> cases b <;> rfl
lemma T2 {ls:ℕ} {a b:V} {f0 f1 k0 k1 r:Bool}
  (f:ls≠0) (ha:a.tt≠ls) (h:a.tt ≤ ls)
  (h0:g1 ls a.tt b.tt (Nat.land a.tt b.tt)=true->f0=k0)
  (h1:g1 ls a.tt b.tt (Nat.lor a.tt b.tt)=true->f1=k1)
  (j:g1 ls a.tt b.tt (Nat.land a.tt b.tt)=false->k0=false)
  (i:g1 ls a.tt b.tt (Nat.lor a.tt b.tt)=false->k1=false) :
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) r true (Bool.rec (motive:=fun _=>Bool) f1 false (Nat.ble (Nat.lor a.tt b.tt) ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) r true f1) true f0)
   (Nat.beq b.tt ls)=(k0||k1||r):=by
 simp only [e5]
 by_cases e:b.tt=ls
 . rw [Nat.beq_eq.mpr e,h0 (A6 _ _ _ _ (Or.inr (Or.inr (Or.inl e.symm)))),
     h1 (A6 _ _ _ _ (Or.inr (Or.inr (Or.inl e.symm))))]
   simp only [↓reduceIte];exact A5 k0 k1 r
 . rw [i1 e,j (fV f ha h e)]
   simp only [Bool.false_eq_true,↓reduceIte,Bool.false_or]
   cases hble:Nat.ble (Nat.lor a.tt b.tt) ls
   . rw [h1 (by rw [Im f ha e,hble];rfl)];simp only [Bool.false_eq_true,↓reduceIte];exact v0 k1 r
   . rw [i (by rw [Im f ha e,hble];rfl)];simp
lemma T1 {ls:ℕ} {a b:V} {f0 f1 k0 k1 r:Bool}
  (i:ls≠0) (j:ls < a.tt)
  (h0:g1 ls a.tt b.tt (Nat.land a.tt b.tt)=true->f0=k0)
  (h1:g1 ls a.tt b.tt (Nat.lor a.tt b.tt)=true->f1=k1)
  (k:g1 ls a.tt b.tt (Nat.land a.tt b.tt)=false->k0=false) :
  Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) r true f1) true
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) f0 false (Nat.ble (Nat.land a.tt b.tt) ls))
    (Bool.rec (motive:=fun _=>Bool) false f0 (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=(k0||k1||r):=by
 have e:a.tt≠ls:=by omega
 simp only [e5];rw [h1 (gP j)];have hc:(if Nat.ble b.tt ls=true then if Nat.beq b.tt ls=true then f0 else false
   else if Nat.ble (Nat.land a.tt b.tt) ls=true then false else f0)=k0:=by
  cases hbleb:Nat.ble b.tt ls
  . have f:b.tt≠ls:=by have:=Bp hbleb;omega
    simp only [Bool.false_eq_true,↓reduceIte]
    cases hbleab:Nat.ble (Nat.land a.tt b.tt) ls
    . simp only [Bool.false_eq_true,↓reduceIte];exact h0 (by rw [Ib i e f,hbleab];rfl)
    . simp only [↓reduceIte];exact (k (by rw [Ib i e f,hbleab];rfl)).symm
  . simp only [↓reduceIte]
    by_cases h:b.tt=ls
    . rw [Nat.beq_eq.mpr h];simp only [↓reduceIte];exact h0 (A6 _ _ _ _ (Or.inr (Or.inr (Or.inl h.symm))))
    . rw [i1 h];simp only [Bool.false_eq_true,↓reduceIte];exact (k (fC i e h (Nat.le_of_ble_eq_true hbleb))).symm
 rw [hc];exact A5 k0 k1 r
lemma S4 {ls:ℕ} {a:V} {gG gL gF k r:Bool}
  (hG:ls < a.tt->gG=k) (hF:a.tt=ls->gF=k) (hL:a.tt≠ls->a.tt ≤ ls->gL=k) :
  Bool.rec (motive:=fun _=>Bool) r true
   (Bool.rec (motive:=fun _=>Bool) gG
    (Bool.rec (motive:=fun _=>Bool) gL gF (Nat.beq a.tt ls))
    (Nat.ble a.tt ls))=(k||r):=by
 simp only [e5];have hi:(if Nat.ble a.tt ls=true then if Nat.beq a.tt ls=true then gF else gL else gG)=k:=by
  cases hble:Nat.ble a.tt ls
  . simp only [Bool.false_eq_true,↓reduceIte];exact hG (Bp hble)
  . simp only [↓reduceIte]
    by_cases he:a.tt=ls
    . rw [Nat.beq_eq.mpr he];simp only [↓reduceIte];exact hF he
    . rw [i1 he];simp only [Bool.false_eq_true,↓reduceIte];exact hL he (Nat.le_of_ble_eq_true hble)
 rw [hi];exact v0 k r
def d2 (d:Bool) (w:V):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b9 (d:Bool) (ws:List V):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (d2 d w) ih) ws
theorem y1 (d:Bool):b9 d []=0:=rfl
theorem i4 (d:Bool) (w:V) (ws:List V):b9 d (w::ws)=(d2 d w)|||b9 d ws:=rfl
theorem A4 (d:Bool) (l1 l2:List V):b9 d (l1++l2)=b9 d l1|||b9 d l2:=by
 induction l1 with
 | nil=>simp [y1]
 | cons x xs ih=>simp [i4,ih,Nat.or_assoc]
theorem u8 (d:Bool) (ws:List V) (r:ℕ) :
  (b9 d ws).testBit r=ws.any (fun w=>(d2 d w).testBit r):=by
 induction ws with
 | nil=>simp [y1]
 | cons w ws ih=>simp [i4,ih]
theorem If (d:Bool) (l:List V):b9 d l.reverse=b9 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih =>
  rw [List.reverse_cons,A4,ih,i4,i4,y1,Nat.or_zero,Nat.or_comm]
def e2 (ws:List V):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def A9 (ws:List V):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
theorem r4 (ws:List V):e2 ws=b9 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (e2 ws)=w.s0|||b9 false ws;rw [ih,e4]
theorem T4 (ws:List V):A9 ws=b9 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (A9 ws)=w.s1|||b9 true ws;rw [ih,e4]
def E7 (e:ℕ) (ws:List V):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun r0 sA=>Nat.beq (Nat.lor r0 sA) e)
  (fun w tl ih =>
   x4 (Nat.land w.hi w.s1) (fun wA =>
   x4 (A9 tl) (fun suf =>
   fun r0 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (b4 (Nat.lor r0 w.s0) (fun r1 =>
      b4 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (e3
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) e))
          (Bool.rec (motive:=fun _=>Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) e)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) e))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) e))
        (Nat.beq r1 r0))))
     true (Nat.beq (Nat.lor r0 sA) e))))
  ws
def r6 (e:ℕ) (ws:List V):Bool :=
 Bool.rec (motive:=fun _=>Bool) (E7 e ws 0 0) true (Nat.beq (e2 ws) e)
def Cp (z:ℕ) (ws:List V):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem jR (z:ℕ) (ws:List V):Cp z ws=(ws.map V.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (Cp z xs) true (Nat.beq z x.tt)=_;rw [e5,ih,List.map_cons,List.contains_cons];have hq:Nat.beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def g6 (e z:ℕ) (ws:List V):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Cp z ws))
   false (Nat.beq z e))
  false (Nat.beq z 0)
theorem Ie {e z:ℕ} {ws:List V} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map V.tt) :
  g6 e z ws=true:=by
 unfold g6;simp only [e5,jR];have b0:Nat.beq z 0=false:=by
  cases h:Nat.beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:Nat.beq z e=false:=by
  cases h:Nat.beq z e
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map V.tt).contains z=false:=by
  cases h:(ws.map V.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,Bool.false_eq_true,↓reduceIte]
def i6 (xs e:List V) (k:List V->Bool):Bool :=
 List.rec (motive:=fun _=>List V->Bool) (fun e=>k e)
  (fun x _ ih e=>ih (x::e)) xs e
theorem A8 (xs:List V):∀ e k,i6 xs e k=k (xs.reverse++e):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro e k;change i6 xs (x::e) k=_;rw [ih];simp
def p0 (e:ℕ) (ws:List V):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt e) (fun _ _ _=>false) t) ws
theorem In (e:ℕ) (ws:List V):p0 e ws=(ws.map V.tt==[e]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [p0];rfl
  | cons _ _=>simp [p0]
def q4 (nb:Bool) (e f:ℕ) (ws:List V):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e3 (Nat.beq a.tt e) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt f) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (e3 (Nat.beq (Nat.land a.tt b.tt) e) (Nat.beq (Nat.lor a.tt b.tt) e))
    (fun _ _ _=>false) t2)
   t)
  ws
def v5 (nb:Bool) (h e f:ℕ) (ws:List V):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (e3 (Nat.beq a.tt e) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq a.tt f) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (b4 (Nat.land a.tt b.tt) fun ab =>
     b4 (Nat.lor a.tt b.tt) fun aob =>
      e3 (Nat.beq a.tt e)
      (e3 (Nat.beq b.tt e)
      (e3 (Nat.beq ab e)
      (e3 (Nat.beq aob e)
       (Bool.rec (motive:=fun _=>Bool) false
        (e3 (Nat.beq ab f)
        (e3 (Nat.beq aob f)
         (b4 (Nat.xor h a.tt) fun na =>
         b4 (Nat.xor h b.tt) fun nbw =>
          e3 (Nat.beq (Nat.land na b.tt) e)
          (e3 (Nat.beq (Nat.lor na b.tt) e)
          (e3 (Nat.beq (Nat.land a.tt nbw) e)
             (Nat.beq (Nat.lor a.tt nbw) e))))))
        nb)))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (b4 (Nat.land a.tt b.tt) fun ab =>
      b4 (Nat.lor a.tt b.tt) fun aob =>
       e3 (Nat.beq a.tt e)
       (e3 (Nat.beq b.tt e)
       (e3 (Nat.beq c.tt e)
       (e3 (Nat.beq (Nat.land ab c.tt) e)
       (e3 (Nat.beq (Nat.lor aob c.tt) e)
       (e3 (Nat.beq (Nat.lor ab c.tt) e)
       (e3 (Nat.beq (Nat.land aob c.tt) e)
       (e3 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) e)
       (e3 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) e)
       (e3 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) e)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) e)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def B1 (ws:List V):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem jP (ws:List V):B1 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change B1 _+1=_+1;rw [ih]
def F7 (d:Bool):List V->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=F7 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,e7::_=>Nat.lor (d2 d w2) e7::rest
  | _,[]=>[0]
def Wy (n:ℕ) (i:ℕ->ℕ->List V->Bool)
  (a b:V) (h:ℕ) (k l e:List V) (f:Bool) (tt x y zc j:ℕ):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) f) fun zlo =>
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) f) fun zhi =>
 b4 (Nat.xor zlo zhi) fun zs1 =>
 b4 (Nat.land zlo zs1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (i6 l e fun m=>i6 k m fun r =>
     i tt j (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
   (Nat.beq (Nat.lor (Nat.lor h (e2 e)) zs0) n)
def j4 (k n e pz:ℕ) (j:ℕ->ℕ->List V->Bool) (ws:List V)
  (a b:V) (h:ℕ) (l m i:List V) (f:Bool) (tt:ℕ):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) f) fun x =>
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) f) fun y =>
 b4 (Nat.lor x y) fun zc =>
 b4 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Wy n j a b h l m i f tt x y zc pz0)
    (g6 k tt ws))
   (Nat.beq (Nat.land pz0 e) e)
def y7 (j l f pz:ℕ) (i:ℕ->ℕ->List V->Bool) (ws:List V)
  (a:V) (k:List V) (m h:List V) (e:ℕ):Bool :=
 List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
  (fun b post ih h e =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::h) (Nat.lor e b.s0)) true
     (b4 (Nat.lor a.tt b.tt) fun tt=>j4 j l f pz i ws a b e k h post true tt))
    true
    (b4 (Nat.land a.tt b.tt) fun tt=>j4 j l f pz i ws a b e k h post false tt))
  m h e
def G6 (j l f ls pz:ℕ) (i:ℕ->ℕ->List V->Bool) (ws:List V)
  (a:V) (k:List V) (m h:List V) (e:ℕ):Bool :=
 List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
  (fun b post ih h e =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::h) (Nat.lor e b.s0)) true
     (b4 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (j4 j l f pz i ws a b e k h post true tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::h) (Nat.lor e b.s0)) true
      (b4 (Nat.lor a.tt b.tt) fun tt=>j4 j l f pz i ws a b e k h post true tt))
     true
     (b4 (Nat.land a.tt b.tt) fun tt=>j4 j l f pz i ws a b e k h post false tt))
    (Nat.beq b.tt ls))
  m h e
def M9 (i l f ls pz:ℕ) (h:ℕ->ℕ->List V->Bool) (ws:List V)
  (a:V) (k:List V) (m j:List V) (e:ℕ):Bool :=
 List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
  (fun b post ih j e =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::j) (Nat.lor e b.s0)) true
     (b4 (Nat.lor a.tt b.tt) fun tt=>j4 i l f pz h ws a b e k j post true tt))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (b4 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (j4 i l f pz h ws a b e k j post false tt) false (Nat.ble tt ls))
     (Bool.rec (motive:=fun _=>Bool) false
      (b4 (Nat.land a.tt b.tt) fun tt=>j4 i l f pz h ws a b e k j post false tt)
      (Nat.beq b.tt ls))
     (Nat.ble b.tt ls)))
  m j e
def Al (j k f ls pz:ℕ) (i:ℕ->ℕ->List V->Bool) (ws:List V)
  (l h:List V) (e:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih h e =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::h) (Nat.lor e a.s0)) true
     (Bool.rec (motive:=fun _=>Bool)
      (M9 j k f ls pz i ws a h rest [] e)
      (Bool.rec (motive:=fun _=>Bool)
       (G6 j k f ls pz i ws a h rest [] e)
       (y7 j k f pz i ws a h rest [] e)
       (Nat.beq a.tt ls))
      (Nat.ble a.tt ls)))
   l h e)
  (List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih h e =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::h) (Nat.lor e a.s0)) true
     (y7 j k f pz i ws a h rest [] e))
   l h e)
  (Nat.beq ls 0)
def Ww (i e:ℕ) (h:ℕ->ℕ->List V->Bool)
  (a b:V) (n:ℕ) (j k f:List V) (l:Bool) (tt x y zc o:ℕ):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) l) fun zlo =>
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) l) fun zhi =>
 b4 (Nat.xor zlo zhi) fun zs1 =>
 b4 (Nat.lor (Nat.lor n (A9 f)) zs1) fun baseZ =>
  e3
   (Bool.rec (motive:=fun _=>Bool) false
    (b4 (Nat.land zlo zs1) fun zs0 =>
     i6 k f fun m=>i6 j m fun r =>
      Bool.rec (motive:=fun _=>Bool) false (h tt o (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
       (r6 i (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r)))
    (Nat.beq baseZ i))
  (e3
   (b4 (Nat.sub o a.c) fun pza =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (b4 (Nat.land zlo zs1) fun zs0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (i6 k f fun m=>i6 j m fun r=>h tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
        (Nat.beq (Nat.lor (Nat.lor (Nat.lor (e2 j) (e2 k)) (e2 f)) (Nat.lor zs0 a.s0)) i))
      (Nat.beq (Nat.lor baseZ a.s1) i))
     (Nat.beq (Nat.land pza e) e))
   (b4 (Nat.sub o b.c) fun pzb =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (b4 (Nat.land zlo zs1) fun zs0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (i6 k f fun m=>i6 j m fun r=>h tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
        (Nat.beq (Nat.lor (Nat.lor (Nat.lor (e2 j) (e2 k)) (e2 f)) (Nat.lor zs0 b.s0)) i))
      (Nat.beq (Nat.lor baseZ b.s1) i))
     (Nat.beq (Nat.land pzb e) e)))
def j2 (k n e pz:ℕ) (j:ℕ->ℕ->List V->Bool) (ws:List V)
  (a b:V) (h:ℕ) (l m i:List V) (f:Bool) (tt:ℕ):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) f) fun x =>
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) f) fun y =>
 b4 (Nat.lor x y) fun zc =>
 b4 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Ww n e j a b h l m i f tt x y zc pz0)
    (g6 k tt ws))
   (Nat.beq (Nat.land pz0 e) e)
def y5 (j l f pz:ℕ) (i:ℕ->ℕ->List V->Bool) (ws:List V)
  (a:V) (k:List V) (m h:List V) (e:ℕ):Bool :=
 List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
  (fun b post ih h e =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::h) (Nat.lor e b.s1)) true
     (b4 (Nat.lor a.tt b.tt) fun tt=>j2 j l f pz i ws a b e k h post true tt))
    true
    (b4 (Nat.land a.tt b.tt) fun tt=>j2 j l f pz i ws a b e k h post false tt))
  m h e
def G4 (j l f ls pz:ℕ) (i:ℕ->ℕ->List V->Bool) (ws:List V)
  (a:V) (k:List V) (m h:List V) (e:ℕ):Bool :=
 List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
  (fun b post ih h e =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::h) (Nat.lor e b.s1)) true
     (b4 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (j2 j l f pz i ws a b e k h post true tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::h) (Nat.lor e b.s1)) true
      (b4 (Nat.lor a.tt b.tt) fun tt=>j2 j l f pz i ws a b e k h post true tt))
     true
     (b4 (Nat.land a.tt b.tt) fun tt=>j2 j l f pz i ws a b e k h post false tt))
    (Nat.beq b.tt ls))
  m h e
def M7 (i l f ls pz:ℕ) (h:ℕ->ℕ->List V->Bool) (ws:List V)
  (a:V) (k:List V) (m j:List V) (e:ℕ):Bool :=
 List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
  (fun b post ih j e =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::j) (Nat.lor e b.s1)) true
     (b4 (Nat.lor a.tt b.tt) fun tt=>j2 i l f pz h ws a b e k j post true tt))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (b4 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (j2 i l f pz h ws a b e k j post false tt) false (Nat.ble tt ls))
     (Bool.rec (motive:=fun _=>Bool) false
      (b4 (Nat.land a.tt b.tt) fun tt=>j2 i l f pz h ws a b e k j post false tt)
      (Nat.beq b.tt ls))
     (Nat.ble b.tt ls)))
  m j e
def Gq (j k f ls pz:ℕ) (i:ℕ->ℕ->List V->Bool) (ws:List V)
  (l h:List V) (e:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih h e =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::h) (Nat.lor e a.s1)) true
     (Bool.rec (motive:=fun _=>Bool)
      (M7 j k f ls pz i ws a h rest [] e)
      (Bool.rec (motive:=fun _=>Bool)
       (G4 j k f ls pz i ws a h rest [] e)
       (y5 j k f pz i ws a h rest [] e)
       (Nat.beq a.tt ls))
      (Nat.ble a.tt ls)))
   l h e)
  (List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih h e =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::h) (Nat.lor e a.s1)) true
     (y5 j k f pz i ws a h rest [] e))
   l h e)
  (Nat.beq ls 0)
def Wv (i e:ℕ) (h:ℕ->ℕ->List V->Bool)
  (a b:V) (l:ℕ) (o p f:List V) (j:Bool) (tt x y zc n:ℕ):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) j) fun zlo =>
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) j) fun zhi =>
 b4 (Nat.xor zlo zhi) fun zs1 =>
 b4 (Nat.lor (Nat.lor l (A9 f)) zs1) fun baseZ =>
  let mk:=fun (k:V->List V->Bool) =>
   b4 (Nat.land zlo zs1) fun zs0 =>
    i6 p f fun m=>i6 o m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ r
  e3
   (Bool.rec (motive:=fun _=>Bool) false
    (mk fun nw r=>h tt n (nw::r))
    (Nat.beq baseZ i))
  (e3
   (b4 (Nat.sub n a.c) fun pza =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>Bool.rec (motive:=fun _=>Bool) false (h tt pza (nw::a::r)) (r6 i (nw::a::r)))
      (Nat.beq (Nat.lor baseZ a.s1) i))
     (Nat.beq (Nat.land pza e) e))
  (e3
   (b4 (Nat.sub n b.c) fun pzb =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>Bool.rec (motive:=fun _=>Bool) false (h tt pzb (nw::b::r)) (r6 i (nw::b::r)))
      (Nat.beq (Nat.lor baseZ b.s1) i))
     (Nat.beq (Nat.land pzb e) e))
   (b4 (Nat.sub (Nat.sub n a.c) b.c) fun pzab =>
    Bool.rec (motive:=fun _=>Bool) false
     (b4 (Nat.land zlo zs1) fun zs0 =>
      Bool.rec (motive:=fun _=>Bool) false
       (i6 p f fun m=>i6 o m fun r=>h tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
       (Nat.beq (Nat.lor (Nat.lor (Nat.lor (e2 o) (e2 p)) (e2 f)) (Nat.lor zs0 (Nat.lor a.s0 b.s0))) i))
     (Nat.beq (Nat.land pzab e) e))))
def j1 (k n e pz:ℕ) (j:ℕ->ℕ->List V->Bool) (ws:List V)
  (a b:V) (h:ℕ) (l m i:List V) (f:Bool) (tt:ℕ):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) f) fun x =>
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) f) fun y =>
 b4 (Nat.lor x y) fun zc =>
 b4 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Wv n e j a b h l m i f tt x y zc pz0)
    (g6 k tt ws))
   (Nat.beq (Nat.land pz0 e) e)
def y4 (j l f pz:ℕ) (i:ℕ->ℕ->List V->Bool) (ws:List V)
  (a:V) (k:List V) (m h:List V) (e:ℕ):Bool :=
 List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
  (fun b post ih h e =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::h) (Nat.lor e b.s1)) true
     (b4 (Nat.lor a.tt b.tt) fun tt=>j1 j l f pz i ws a b e k h post true tt))
    true
    (b4 (Nat.land a.tt b.tt) fun tt=>j1 j l f pz i ws a b e k h post false tt))
  m h e
def G3 (j l f ls pz:ℕ) (i:ℕ->ℕ->List V->Bool) (ws:List V)
  (a:V) (k:List V) (m h:List V) (e:ℕ):Bool :=
 List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
  (fun b post ih h e =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::h) (Nat.lor e b.s1)) true
     (b4 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (j1 j l f pz i ws a b e k h post true tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::h) (Nat.lor e b.s1)) true
      (b4 (Nat.lor a.tt b.tt) fun tt=>j1 j l f pz i ws a b e k h post true tt))
     true
     (b4 (Nat.land a.tt b.tt) fun tt=>j1 j l f pz i ws a b e k h post false tt))
    (Nat.beq b.tt ls))
  m h e
def M6 (i l f ls pz:ℕ) (h:ℕ->ℕ->List V->Bool) (ws:List V)
  (a:V) (k:List V) (m j:List V) (e:ℕ):Bool :=
 List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
  (fun b post ih j e =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::j) (Nat.lor e b.s1)) true
     (b4 (Nat.lor a.tt b.tt) fun tt=>j1 i l f pz h ws a b e k j post true tt))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (b4 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (j1 i l f pz h ws a b e k j post false tt) false (Nat.ble tt ls))
     (Bool.rec (motive:=fun _=>Bool) false
      (b4 (Nat.land a.tt b.tt) fun tt=>j1 i l f pz h ws a b e k j post false tt)
      (Nat.beq b.tt ls))
     (Nat.ble b.tt ls)))
  m j e
def Gp (j k f ls pz:ℕ) (i:ℕ->ℕ->List V->Bool) (ws:List V)
  (l h:List V) (e:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih h e =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::h) (Nat.lor e a.s1)) true
     (Bool.rec (motive:=fun _=>Bool)
      (M6 j k f ls pz i ws a h rest [] e)
      (Bool.rec (motive:=fun _=>Bool)
       (G3 j k f ls pz i ws a h rest [] e)
       (y4 j k f pz i ws a h rest [] e)
       (Nat.beq a.tt ls))
      (Nat.ble a.tt ls)))
   l h e)
  (List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih h e =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::h) (Nat.lor e a.s1)) true
     (y4 j k f pz i ws a h rest [] e))
   l h e)
  (Nat.beq ls 0)
def Wx (o e h sz:ℕ) (f:ℕ->ℕ->List V->Bool)
  (a b:V) (l:ℕ) (p q i:List V) (j:Bool) (tt x y zc n:ℕ):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) j) fun zlo =>
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) j) fun zhi =>
 b4 (Nat.xor zlo zhi) fun zs1 =>
 b4 (Nat.lor (Nat.lor l (A9 i)) zs1) fun baseZ =>
  let mk:=fun (k:V->List V->Bool) =>
   b4 (Nat.land zlo zs1) fun zs0 =>
    i6 q i fun m=>i6 p m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ r
  e3
   (Bool.rec (motive:=fun _=>Bool) false
    (mk fun nw r=>f tt n (nw::r))
    (Nat.beq baseZ o))
  (e3
   (b4 (Nat.sub n a.c) fun pza =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>f tt pza (nw::a::r))
      (Nat.beq (Nat.lor baseZ a.s1) o))
     (Nat.beq (Nat.land pza e) e))
  (e3
   (b4 (Nat.sub n b.c) fun pzb =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>f tt pzb (nw::b::r))
      (Nat.beq (Nat.lor baseZ b.s1) o))
     (Nat.beq (Nat.land pzb e) e))
   (b4 (Nat.sub (Nat.sub n a.c) b.c) fun pzab =>
    Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>Bool.rec (motive:=fun _=>Bool) (f tt pzab (nw::a::b::r))
      (Bool.rec (motive:=fun _=>Bool) false (f tt pzab (nw::a::b::r)) (r6 o (nw::a::b::r)))
      (Nat.beq (Nat.succ (Nat.succ sz)) h))
     (Nat.beq (Nat.land pzab e) e))))
def j3 (l o e f sz pz:ℕ) (k:ℕ->ℕ->List V->Bool) (ws:List V)
  (a b:V) (i:ℕ) (m n j:List V) (h:Bool) (tt:ℕ):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) h) fun x =>
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) h) fun y =>
 b4 (Nat.lor x y) fun zc =>
 b4 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Wx o e f sz k a b i m n j h tt x y zc pz0)
    (g6 l tt ws))
   (Nat.beq (Nat.land pz0 e) e)
def y6 (k m h f sz pz:ℕ) (j:ℕ->ℕ->List V->Bool) (ws:List V)
  (a:V) (l:List V) (n i:List V) (e:ℕ):Bool :=
 List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
  (fun b post ih i e =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::i) (Nat.lor e b.s1)) true
     (b4 (Nat.lor a.tt b.tt) fun tt=>j3 k m h f sz pz j ws a b e l i post true tt))
    true
    (b4 (Nat.land a.tt b.tt) fun tt=>j3 k m h f sz pz j ws a b e l i post false tt))
  n i e
def G5 (k m h f sz ls pz:ℕ) (j:ℕ->ℕ->List V->Bool) (ws:List V)
  (a:V) (l:List V) (n i:List V) (e:ℕ):Bool :=
 List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
  (fun b post ih i e =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::i) (Nat.lor e b.s1)) true
     (b4 (Nat.lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (j3 k m h f sz pz j ws a b e l i post true tt) false (Nat.ble tt ls)))
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::i) (Nat.lor e b.s1)) true
      (b4 (Nat.lor a.tt b.tt) fun tt=>j3 k m h f sz pz j ws a b e l i post true tt))
     true
     (b4 (Nat.land a.tt b.tt) fun tt=>j3 k m h f sz pz j ws a b e l i post false tt))
    (Nat.beq b.tt ls))
  n i e
def M8 (j m h f sz ls pz:ℕ) (i:ℕ->ℕ->List V->Bool) (ws:List V)
  (a:V) (l:List V) (n k:List V) (e:ℕ):Bool :=
 List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
  (fun b post ih k e =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::k) (Nat.lor e b.s1)) true
     (b4 (Nat.lor a.tt b.tt) fun tt=>j3 j m h f sz pz i ws a b e l k post true tt))
    true
    (Bool.rec (motive:=fun _=>Bool)
     (b4 (Nat.land a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (j3 j m h f sz pz i ws a b e l k post false tt) false (Nat.ble tt ls))
     (Bool.rec (motive:=fun _=>Bool) false
      (b4 (Nat.land a.tt b.tt) fun tt=>j3 j m h f sz pz i ws a b e l k post false tt)
      (Nat.beq b.tt ls))
     (Nat.ble b.tt ls)))
  n k e
def Gr (k l h f sz ls pz:ℕ) (j:ℕ->ℕ->List V->Bool) (ws:List V)
  (m i:List V) (e:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih i e =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::i) (Nat.lor e a.s1)) true
     (Bool.rec (motive:=fun _=>Bool)
      (M8 k l h f sz ls pz j ws a i rest [] e)
      (Bool.rec (motive:=fun _=>Bool)
       (G5 k l h f sz ls pz j ws a i rest [] e)
       (y6 k l h f sz pz j ws a i rest [] e)
       (Nat.beq a.tt ls))
      (Nat.ble a.tt ls)))
   m i e)
  (List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
   (fun a rest ih i e =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::i) (Nat.lor e a.s1)) true
     (y6 k l h f sz pz j ws a i rest [] e))
   m i e)
  (Nat.beq ls 0)
def Ip (o f e sz:ℕ) (h:ℕ->ℕ->List V->Bool)
  (a b:V) (l:ℕ) (p q i:List V) (j:Bool) (tt x y zc n:ℕ):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) j) fun zlo =>
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) j) fun zhi =>
 b4 (Nat.xor zlo zhi) fun zs1 =>
 b4 (Nat.land zlo zs1) fun zs0 =>
 b4 (Nat.lor (Nat.lor l (e2 i)) zs0) fun baseZ =>
  let mk:=fun (k:V->List V->Bool) =>
   i6 q i fun m=>i6 p m fun r=>k ⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ r
  e3
   (Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (mk fun nw r=>h tt n (nw::r))
     (Nat.beq baseZ o))
    (Nat.ble (Nat.sub sz 1) e))
  (e3
   (Bool.rec (motive:=fun _=>Bool) false
    (b4 (Nat.sub n a.c) fun pza =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>h tt pza (nw::a::r))
       (Nat.beq (Nat.lor baseZ a.s0) o))
      (Nat.beq (Nat.land pza f) f))
    (Nat.ble sz e))
  (e3
   (Bool.rec (motive:=fun _=>Bool) false
    (b4 (Nat.sub n b.c) fun pzb =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (mk fun nw r=>h tt pzb (nw::b::r))
       (Nat.beq (Nat.lor baseZ b.s0) o))
      (Nat.beq (Nat.land pzb f) f))
    (Nat.ble sz e))
   (Bool.rec (motive:=fun _=>Bool) false
    (b4 (Nat.sub (Nat.sub n a.c) b.c) fun pzab =>
     Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>h tt pzab (nw::a::b::r))
      (Nat.beq (Nat.land pzab f) f))
    (Nat.ble (Nat.succ sz) e))))
def Iq (l o e f sz pz:ℕ) (k:ℕ->ℕ->List V->Bool) (ws:List V)
  (a b:V) (i:ℕ) (m n j:List V) (h:Bool) (tt:ℕ):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) h) fun x =>
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) h) fun y =>
 b4 (Nat.lor x y) fun zc =>
 b4 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Ip o e f sz k a b i m n j h tt x y zc pz0)
    (g6 l tt ws))
   (Nat.beq (Nat.land pz0 e) e)
def E9 (l o i e sz ls pz:ℕ) (k:ℕ->ℕ->List V->Bool) (ws:List V)
  (a b:V) (h:ℕ) (m n j:List V) (f:Bool):Bool :=
 b4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) f) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Iq l o i e sz pz k ws a b h m n j f tt)
   (g1 ls a.tt b.tt tt)
def S8 (k m h f sz ls pz:ℕ) (j:ℕ->ℕ->List V->Bool) (ws:List V)
  (a:V) (l:List V) (n i:List V) (e:ℕ):Bool :=
 List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
  (fun b post ih i e =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::i) (Nat.lor e b.s0)) true
     (E9 k m h f sz ls pz j ws a b e l i post true))
    true
    (E9 k m h f sz ls pz j ws a b e l i post false))
  n i e
def Br (k m h f sz ls pz:ℕ) (j:ℕ->ℕ->List V->Bool) (ws:List V)
  (l i:List V) (e:ℕ):Bool :=
 List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih i e =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::i) (Nat.lor e a.s0)) true
    (S8 k m h f sz ls pz j ws a i rest [] e))
  l i e
def h9 (f h e:List V):List V:=f.reverse++(h.reverse++e)
lemma Il (f h e:List V) :
  b9 false (h9 f h e)=Nat.lor (Nat.lor (e2 f) (e2 h)) (e2 e):=by
 unfold h9;rw [A4,A4,If,If,← r4,← r4,← r4,e4,e4,Nat.or_assoc]
lemma Hv (nw a:V) (f h e:List V) :
  b9 false (nw::a::h9 f h e) =
   Nat.lor (Nat.lor (Nat.lor (e2 f) (e2 h)) (e2 e)) (Nat.lor nw.s0 a.s0):=by
 rw [i4,i4,Il];change (nw.s0|||(a.s0|||((e2 f|||e2 h)|||e2 e))) =
  (((e2 f|||e2 h)|||e2 e)|||(nw.s0|||a.s0))
 rw [← Nat.or_assoc,Nat.or_comm]
lemma Hq (nw a b:V) (f h e:List V) :
  b9 false (nw::a::b::h9 f h e) =
   Nat.lor (Nat.lor (Nat.lor (e2 f) (e2 h)) (e2 e)) (Nat.lor nw.s0 (Nat.lor a.s0 b.s0)):=by
 rw [i4,i4,i4,Il];change (nw.s0|||(a.s0|||(b.s0|||((e2 f|||e2 h)|||e2 e)))) =
  (((e2 f|||e2 h)|||e2 e)|||(nw.s0|||(a.s0|||b.s0)))
 rw [← Nat.or_assoc,← Nat.or_assoc,Nat.or_comm];simp only [Nat.or_assoc]
def r7 (h:ℕ) (e f:Bool) (ls pz:ℕ) (c:List V):List d6 :=
 if e then (if Nat.beq (b9 false c) h then [⟨ls,pz,c⟩] else [])
 else if f then (if r6 h c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def i0 (l i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List V)
  (a b:V) (sa sb j:ℕ) (r k:List V) (h:Bool):List d6 :=
 let tt:=if h then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !g1 ls a.tt b.tt tt then [] else
 let x:=if h then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if h then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 f) f then [] else
 if !g6 l tt ws then [] else
 let zlo:=if h then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if h then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let nw:V:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor j (b9 d k)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) e&&Nat.beq baseZ i then r7 i false (d&&Nat.beq sz e) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz e&&Nat.beq (Nat.land pza f) f&&Nat.beq (Nat.lor baseZ sa) i
  then r7 i (d&&Nat.beq sz e) (d&&Nat.beq (Nat.succ sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz e&&Nat.beq (Nat.land pzb f) f&&Nat.beq (Nat.lor baseZ sb) i
  then r7 i (d&&Nat.beq sz e) (d&&Nat.beq (Nat.succ sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) e&&Nat.beq (Nat.land pzab f) f
  then r7 i (d&&Nat.beq (Nat.succ sz) e) (d&&Nat.beq (Nat.succ (Nat.succ sz)) e) tt pzab (nw::a::b::r) else [])
def f7 (h i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List V) (a:V) (sa:ℕ) (j:List V) :
  List V->List V->ℕ->List d6
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=d2 d b
  let r:=h9 j mid post
  i0 h i f d e sz ls pz ws a b sa sb pmCut r post false ++
  i0 h i f d e sz ls pz ws a b sa sb pmCut r post true ++
  f7 h i f d e sz ls pz ws a sa j post (b::mid) (Nat.lor pmCut sb)
def g5 (h i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List V):List V->List V->ℕ->List d6
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=d2 d a
  f7 h i f d e sz ls pz ws a sa pre rest [] preCut ++
  g5 h i f d e sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma t6 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma p8 (l m j:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List V)
  (a b:V) (sa sb i:ℕ) (r k:List V) (h:Bool)
  (n:g1 ls a.tt b.tt (if h then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=false)
  (f:d6->Bool) :
  (i0 l m j d e sz ls pz ws a b sa sb i r k h).any f=false:=by
 unfold i0;simp only [n,Bool.not_false,↓reduceIte,List.any_nil]
lemma fA (k l i:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List V)
  (a b:V) (sa sb h:ℕ) (r j:List V) (f:Bool) (hgt:e+1 < sz) :
  i0 k l i d e sz ls pz ws a b sa sb h r j f=[]:=by
 unfold i0;have h0:Nat.ble (Nat.sub sz 1) e=false:=v7 (show e < sz - 1 by omega)
 have h1:Nat.ble sz e=false:=v7 (by omega)
 have h2:Nat.ble (Nat.succ sz) e=false:=v7 (show e < sz+1 by omega)
 cases f <;> simp only [h0,h1,h2,Bool.false_and,Bool.false_eq_true,↓reduceIte,List.append_nil] <;>
 . split
   . rfl
   . split
     . rfl
     . split <;> rfl
lemma eI (j m h:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List V)
  (a:V) (sa:ℕ) (l:List V) (n:e+1 < sz) :
  ∀ i k f,f7 j m h d e sz ls pz ws a sa l i k f=[]:=by
 intro i;induction i with
 | nil=>intro _ _;rfl
 | cons b post ih=>intro k f;simp [f7,fA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n,ih]
lemma eJ (j l h:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List V)
  (m:e+1 < sz) :
  ∀ i k f,g5 j l h d e sz ls pz ws i k f=[]:=by
 intro i;induction i with
 | nil=>intro _ _;rfl
 | cons a rest ih=>intro k f;simp [g5,eI _ _ _ _ _ _ _ _ _ _ _ _ m,ih]
theorem F4 (k p f e ls pz:ℕ) (l:ℕ->ℕ->List V->Bool)
  (ws:List V) (a b:V) (h:ℕ) (q r i:List V) (j:Bool)
  (hp:g1 ls a.tt b.tt (if j then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true) :
  j4 k p f pz l ws a b h q r i j (if j then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) =
   (i0 k p f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 h (h9 q r i) i j).any
    (fun s=>l s.ls s.pz s.ws):=by
 unfold j4 Wy i0 h9;simp only [g7,e5,A8,r4,r7,Bool.false_and,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte];have o:Nat.ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq_true_of_le (show e+1 - 1 ≤ e by omega)
 have n:Nat.ble (Nat.succ e) e=false:=v7 (show e < e+1 by omega)
 have m:Nat.ble (Nat.succ (Nat.succ e)) e=false:=v7 (show e < e+2 by omega)
 cases j <;> simp only [↓reduceIte,Bool.false_eq_true,o,n,m,Bool.true_and,Bool.false_and,List.append_nil]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) f) f
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g6 k (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases Nat.beq (Nat.lor (Nat.lor h (b9 false i)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) p <;> simp
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) f) f
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g6 k (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases Nat.beq (Nat.lor (Nat.lor h (b9 false i)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) p <;> simp
theorem Ja (j m h f ls pz:ℕ) (i:ℕ->ℕ->List V->Bool)
  (ws:List V) (a:V) (l:List V) (hf:ls=0\/a.tt=ls) :
  ∀ n k e,y7 j m h pz i ws a l n k e =
   (f7 j m h false f (Nat.succ f) ls pz ws a a.s0 l n k e).any (fun s=>i s.ls s.pz s.ws):=by
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro k e;have h0:=F4 j m h f ls pz i ws a b e l k post false (y0 hf);have h1:=F4 j m h f ls pz i ws a b e l k post true (y0 hf);simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (y7 j m h pz i ws a l post (b::k) (Nat.lor e b.s0)) true
   (b4 (Nat.lor a.tt b.tt) fun tt=>j4 j m h pz i ws a b e l k post true tt)) true
   (b4 (Nat.land a.tt b.tt) fun tt=>j4 j m h pz i ws a b e l k post false tt)=_
  simp only [f7,d2,List.any_append,e5,g7,ih,h0,h1];exact A5 _ _ _
theorem iV (j m f h ls pz:ℕ) (i:ℕ->ℕ->List V->Bool)
  (ws:List V) (a:V) (l:List V) (p:ls≠0) (ha:a.tt≠ls) (o:a.tt ≤ ls) :
  ∀ n k e,G6 j m f ls pz i ws a l n k e =
   (f7 j m f false h (Nat.succ h) ls pz ws a a.s0 l n k e).any (fun s=>i s.ls s.pz s.ws):=by
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro k e;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (G6 j m f ls pz i ws a l post (b::k) (Nat.lor e b.s0)) true
   (b4 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (j4 j m f pz i ws a b e l k post true tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (G6 j m f ls pz i ws a l post (b::k) (Nat.lor e b.s0)) true
    (b4 (Nat.lor a.tt b.tt) fun tt=>j4 j m f pz i ws a b e l k post true tt)) true
    (b4 (Nat.land a.tt b.tt) fun tt=>j4 j m f pz i ws a b e l k post false tt)) (Nat.beq b.tt ls)=_
  simp only [f7,d2,List.any_append,g7,ih];exact T2 p ha o
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using F4 j m f h ls pz i ws a b e l k post false hp)
   (fun hp=>by simpa only [↓reduceIte] using F4 j m f h ls pz i ws a b e l k post true hp)
   (fun hp=>p8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
   (fun hp=>p8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true hp _)
theorem iR (j m f h ls pz:ℕ) (i:ℕ->ℕ->List V->Bool)
  (ws:List V) (a:V) (l:List V) (p:ls≠0) (o:ls < a.tt) :
  ∀ n k e,M9 j m f ls pz i ws a l n k e =
   (f7 j m f false h (Nat.succ h) ls pz ws a a.s0 l n k e).any (fun s=>i s.ls s.pz s.ws):=by
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro k e;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (M9 j m f ls pz i ws a l post (b::k) (Nat.lor e b.s0)) true
   (b4 (Nat.lor a.tt b.tt) fun tt=>j4 j m f pz i ws a b e l k post true tt)) true
   (Bool.rec (motive:=fun _=>Bool) (b4 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (j4 j m f pz i ws a b e l k post false tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) false (b4 (Nat.land a.tt b.tt) fun tt=>j4 j m f pz i ws a b e l k post false tt) (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=_
  simp only [f7,d2,List.any_append,g7,ih];exact T1 p o
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using F4 j m f h ls pz i ws a b e l k post false hp)
   (fun hp=>by simpa only [↓reduceIte] using F4 j m f h ls pz i ws a b e l k post true hp)
   (fun hp=>p8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
theorem Je (k m f i ls pz:ℕ) (j:ℕ->ℕ->List V->Bool) (ws:List V) :
  ∀ o l e,Al k m f ls pz j ws o l e =
   (g5 k m f false i (Nat.succ i) ls pz ws o l e).any (fun s=>j s.ls s.pz s.ws):=by
 intro o;unfold Al
 by_cases n:ls=0
 . rw [Nat.beq_eq.mpr n];dsimp only
   induction o with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro l e
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false) (fun a rest ih l e=>Bool.rec (motive:=fun _=>Bool) (ih (a::l) (Nat.lor e a.s0)) true (y7 k m f pz j ws a l rest [] e)) rest (a::l) (Nat.lor e a.s0)) true (y7 k m f pz j ws a l rest [] e)=_
    rw [ih,e5,Ja k m f i ls pz j ws a l (Or.inl n)];simp only [g5,d2,List.any_append];exact v0 _ _
 . rw [i1 n];dsimp only
   induction o with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro l e;change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false) (fun a rest ih l e=>Bool.rec (motive:=fun _=>Bool) (ih (a::l) (Nat.lor e a.s0)) true
     (Bool.rec (motive:=fun _=>Bool) (M9 k m f ls pz j ws a l rest [] e) (Bool.rec (motive:=fun _=>Bool) (G6 k m f ls pz j ws a l rest [] e) (y7 k m f pz j ws a l rest [] e) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))) rest (a::l) (Nat.lor e a.s0)) true
     (Bool.rec (motive:=fun _=>Bool) (M9 k m f ls pz j ws a l rest [] e) (Bool.rec (motive:=fun _=>Bool) (G6 k m f ls pz j ws a l rest [] e) (y7 k m f pz j ws a l rest [] e) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))=_
    simp only [g5,d2,List.any_append,ih];exact S4
     (fun h=>iR k m f i ls pz j ws a l n h rest [] e)
     (fun h=>Ja k m f i ls pz j ws a l (Or.inr h) rest [] e)
     (fun h1 h2=>iV k m f i ls pz j ws a l n h1 h2 rest [] e)
theorem F2 (j t f e ls pz:ℕ) (n:ℕ->ℕ->List V->Bool)
  (ws:List V) (a b:V) (k:ℕ) (l m h:List V) (i:Bool)
  (hp:g1 ls a.tt b.tt (if i then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true) :
  j2 j t f pz n ws a b k l m h i (if i then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) =
   (i0 j t f true e e ls pz ws a b a.s1 b.s1 k (h9 l m h) h i).any
    (fun s=>n s.ls s.pz s.ws):=by
 unfold j2 Ww i0;have q:Nat.ble (Nat.sub e 1) e=true:=Nat.ble_eq_true_of_le (show e - 1 ≤ e by omega)
 have p:Nat.ble e e=true:=Nat.ble_eq_true_of_le (Nat.le_refl _);have o:Nat.ble (Nat.succ e) e=false:=v7 (show e < e+1 by omega)
 have r:Nat.beq e e=true:=Nat.beq_eq.mpr rfl;have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
 simp only [g7,e5,A8,i9,T4,r7,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte,
  q,p,o,r,Bool.true_and,Bool.false_and,List.append_nil]
 cases i <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) f) f
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g6 j (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        t6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       have hr:l.reverse++(m.reverse++h)=h9 l m h:=rfl;simp only [hr,Hv]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) f) f
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g6 j (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        t6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       have hr:l.reverse++(m.reverse++h)=h9 l m h:=rfl;simp only [hr,Hv]
theorem Iy (j m h f ls pz:ℕ) (i:ℕ->ℕ->List V->Bool)
  (ws:List V) (a:V) (l:List V) (hf:ls=0\/a.tt=ls) :
  ∀ n k e,y5 j m h pz i ws a l n k e =
   (f7 j m h true f f ls pz ws a a.s1 l n k e).any (fun s=>i s.ls s.pz s.ws):=by
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro k e;have h0:=F2 j m h f ls pz i ws a b e l k post false (y0 hf);have h1:=F2 j m h f ls pz i ws a b e l k post true (y0 hf);simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (y5 j m h pz i ws a l post (b::k) (Nat.lor e b.s1)) true
   (b4 (Nat.lor a.tt b.tt) fun tt=>j2 j m h pz i ws a b e l k post true tt)) true
   (b4 (Nat.land a.tt b.tt) fun tt=>j2 j m h pz i ws a b e l k post false tt)=_
  simp only [f7,d2,List.any_append,e5,g7,ih,h0,h1];exact A5 _ _ _
theorem iT (j m f h ls pz:ℕ) (i:ℕ->ℕ->List V->Bool)
  (ws:List V) (a:V) (l:List V) (p:ls≠0) (ha:a.tt≠ls) (o:a.tt ≤ ls) :
  ∀ n k e,G4 j m f ls pz i ws a l n k e =
   (f7 j m f true h h ls pz ws a a.s1 l n k e).any (fun s=>i s.ls s.pz s.ws):=by
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro k e;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (G4 j m f ls pz i ws a l post (b::k) (Nat.lor e b.s1)) true
   (b4 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (j2 j m f pz i ws a b e l k post true tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (G4 j m f ls pz i ws a l post (b::k) (Nat.lor e b.s1)) true
    (b4 (Nat.lor a.tt b.tt) fun tt=>j2 j m f pz i ws a b e l k post true tt)) true
    (b4 (Nat.land a.tt b.tt) fun tt=>j2 j m f pz i ws a b e l k post false tt)) (Nat.beq b.tt ls)=_
  simp only [f7,d2,List.any_append,g7,ih];exact T2 p ha o
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using F2 j m f h ls pz i ws a b e l k post false hp)
   (fun hp=>by simpa only [↓reduceIte] using F2 j m f h ls pz i ws a b e l k post true hp)
   (fun hp=>p8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
   (fun hp=>p8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true hp _)
theorem iP (j m f h ls pz:ℕ) (i:ℕ->ℕ->List V->Bool)
  (ws:List V) (a:V) (l:List V) (p:ls≠0) (o:ls < a.tt) :
  ∀ n k e,M7 j m f ls pz i ws a l n k e =
   (f7 j m f true h h ls pz ws a a.s1 l n k e).any (fun s=>i s.ls s.pz s.ws):=by
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro k e;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (M7 j m f ls pz i ws a l post (b::k) (Nat.lor e b.s1)) true
   (b4 (Nat.lor a.tt b.tt) fun tt=>j2 j m f pz i ws a b e l k post true tt)) true
   (Bool.rec (motive:=fun _=>Bool) (b4 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (j2 j m f pz i ws a b e l k post false tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) false (b4 (Nat.land a.tt b.tt) fun tt=>j2 j m f pz i ws a b e l k post false tt) (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=_
  simp only [f7,d2,List.any_append,g7,ih];exact T1 p o
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using F2 j m f h ls pz i ws a b e l k post false hp)
   (fun hp=>by simpa only [↓reduceIte] using F2 j m f h ls pz i ws a b e l k post true hp)
   (fun hp=>p8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
theorem jU (k m f i ls pz:ℕ) (j:ℕ->ℕ->List V->Bool) (ws:List V) :
  ∀ o l e,Gq k m f ls pz j ws o l e =
   (g5 k m f true i i ls pz ws o l e).any (fun s=>j s.ls s.pz s.ws):=by
 intro o;unfold Gq
 by_cases n:ls=0
 . rw [Nat.beq_eq.mpr n];dsimp only
   induction o with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro l e
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false) (fun a rest ih l e=>Bool.rec (motive:=fun _=>Bool) (ih (a::l) (Nat.lor e a.s1)) true (y5 k m f pz j ws a l rest [] e)) rest (a::l) (Nat.lor e a.s1)) true (y5 k m f pz j ws a l rest [] e)=_
    rw [ih,e5,Iy k m f i ls pz j ws a l (Or.inl n)];simp only [g5,d2,List.any_append];exact v0 _ _
 . rw [i1 n];dsimp only
   induction o with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro l e;change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false) (fun a rest ih l e=>Bool.rec (motive:=fun _=>Bool) (ih (a::l) (Nat.lor e a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (M7 k m f ls pz j ws a l rest [] e) (Bool.rec (motive:=fun _=>Bool) (G4 k m f ls pz j ws a l rest [] e) (y5 k m f pz j ws a l rest [] e) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))) rest (a::l) (Nat.lor e a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (M7 k m f ls pz j ws a l rest [] e) (Bool.rec (motive:=fun _=>Bool) (G4 k m f ls pz j ws a l rest [] e) (y5 k m f pz j ws a l rest [] e) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))=_
    simp only [g5,d2,List.any_append,ih];exact S4
     (fun h=>iP k m f i ls pz j ws a l n h rest [] e)
     (fun h=>Iy k m f i ls pz j ws a l (Or.inr h) rest [] e)
     (fun h1 h2=>iT k m f i ls pz j ws a l n h1 h2 rest [] e)
theorem F1 (j u f e ls pz:ℕ) (n:ℕ->ℕ->List V->Bool)
  (ws:List V) (a b:V) (k:ℕ) (l m h:List V) (i:Bool)
  (sz:ℕ) (v:Nat.succ sz=e)
  (hp:g1 ls a.tt b.tt (if i then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true) :
  j1 j u f pz n ws a b k l m h i (if i then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) =
   (i0 j u f true e sz ls pz ws a b a.s1 b.s1 k (h9 l m h) h i).any
    (fun s=>n s.ls s.pz s.ws):=by
 unfold j1 Wv i0;have q:Nat.ble (Nat.sub sz 1) e=true:=Nat.ble_eq_true_of_le (show sz - 1 ≤ e by omega)
 have p:Nat.ble sz e=true:=Nat.ble_eq_true_of_le (by omega)
 have o:Nat.ble (Nat.succ sz) e=true:=Nat.ble_eq_true_of_le (show sz+1 ≤ e by omega)
 have t:Nat.beq sz e=false:=i1 (by omega)
 have r:Nat.beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr v;have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
 simp only [g7,e5,A8,i9,T4,r7,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte,
  q,p,o,t,r,Bool.true_and]
 cases i <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) f) f
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g6 j (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        t6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       have hr:l.reverse++(m.reverse++h)=h9 l m h:=rfl;simp only [hr,Hq]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) f) f
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g6 j (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        t6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       have hr:l.reverse++(m.reverse++h)=h9 l m h:=rfl;simp only [hr,Hq]
theorem Ix (j m h f ls pz:ℕ) (i:ℕ->ℕ->List V->Bool)
  (ws:List V) (a:V) (l:List V) (sz:ℕ) (o:Nat.succ sz=f) (hf:ls=0\/a.tt=ls) :
  ∀ n k e,y4 j m h pz i ws a l n k e =
   (f7 j m h true f sz ls pz ws a a.s1 l n k e).any (fun s=>i s.ls s.pz s.ws):=by
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro k e;have h0:=F1 j m h f ls pz i ws a b e l k post false sz o (y0 hf);have h1:=F1 j m h f ls pz i ws a b e l k post true sz o (y0 hf);simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (y4 j m h pz i ws a l post (b::k) (Nat.lor e b.s1)) true
   (b4 (Nat.lor a.tt b.tt) fun tt=>j1 j m h pz i ws a b e l k post true tt)) true
   (b4 (Nat.land a.tt b.tt) fun tt=>j1 j m h pz i ws a b e l k post false tt)=_
  simp only [f7,d2,List.any_append,e5,g7,ih,h0,h1];exact A5 _ _ _
theorem iS (j m f h ls pz:ℕ) (i:ℕ->ℕ->List V->Bool)
  (ws:List V) (a:V) (l:List V) (sz:ℕ) (p:Nat.succ sz=h) (q:ls≠0) (ha:a.tt≠ls) (o:a.tt ≤ ls) :
  ∀ n k e,G3 j m f ls pz i ws a l n k e =
   (f7 j m f true h sz ls pz ws a a.s1 l n k e).any (fun s=>i s.ls s.pz s.ws):=by
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro k e;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (G3 j m f ls pz i ws a l post (b::k) (Nat.lor e b.s1)) true
   (b4 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (j1 j m f pz i ws a b e l k post true tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (G3 j m f ls pz i ws a l post (b::k) (Nat.lor e b.s1)) true
    (b4 (Nat.lor a.tt b.tt) fun tt=>j1 j m f pz i ws a b e l k post true tt)) true
    (b4 (Nat.land a.tt b.tt) fun tt=>j1 j m f pz i ws a b e l k post false tt)) (Nat.beq b.tt ls)=_
  simp only [f7,d2,List.any_append,g7,ih];exact T2 q ha o
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using F1 j m f h ls pz i ws a b e l k post false sz p hp)
   (fun hp=>by simpa only [↓reduceIte] using F1 j m f h ls pz i ws a b e l k post true sz p hp)
   (fun hp=>p8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
   (fun hp=>p8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true hp _)
theorem iO (j m f h ls pz:ℕ) (i:ℕ->ℕ->List V->Bool)
  (ws:List V) (a:V) (l:List V) (sz:ℕ) (p:Nat.succ sz=h) (q:ls≠0) (o:ls < a.tt) :
  ∀ n k e,M6 j m f ls pz i ws a l n k e =
   (f7 j m f true h sz ls pz ws a a.s1 l n k e).any (fun s=>i s.ls s.pz s.ws):=by
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro k e;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (M6 j m f ls pz i ws a l post (b::k) (Nat.lor e b.s1)) true
   (b4 (Nat.lor a.tt b.tt) fun tt=>j1 j m f pz i ws a b e l k post true tt)) true
   (Bool.rec (motive:=fun _=>Bool) (b4 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (j1 j m f pz i ws a b e l k post false tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) false (b4 (Nat.land a.tt b.tt) fun tt=>j1 j m f pz i ws a b e l k post false tt) (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=_
  simp only [f7,d2,List.any_append,g7,ih];exact T1 q o
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using F1 j m f h ls pz i ws a b e l k post false sz p hp)
   (fun hp=>by simpa only [↓reduceIte] using F1 j m f h ls pz i ws a b e l k post true sz p hp)
   (fun hp=>p8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
theorem jT (k m f i ls pz:ℕ) (j:ℕ->ℕ->List V->Bool) (ws:List V) (sz:ℕ) (p:Nat.succ sz=i) :
  ∀ o l e,Gp k m f ls pz j ws o l e =
   (g5 k m f true i sz ls pz ws o l e).any (fun s=>j s.ls s.pz s.ws):=by
 intro o;unfold Gp
 by_cases n:ls=0
 . rw [Nat.beq_eq.mpr n];dsimp only
   induction o with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro l e
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false) (fun a rest ih l e=>Bool.rec (motive:=fun _=>Bool) (ih (a::l) (Nat.lor e a.s1)) true (y4 k m f pz j ws a l rest [] e)) rest (a::l) (Nat.lor e a.s1)) true (y4 k m f pz j ws a l rest [] e)=_
    rw [ih,e5,Ix k m f i ls pz j ws a l sz p (Or.inl n)];simp only [g5,d2,List.any_append];exact v0 _ _
 . rw [i1 n];dsimp only
   induction o with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro l e;change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false) (fun a rest ih l e=>Bool.rec (motive:=fun _=>Bool) (ih (a::l) (Nat.lor e a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (M6 k m f ls pz j ws a l rest [] e) (Bool.rec (motive:=fun _=>Bool) (G3 k m f ls pz j ws a l rest [] e) (y4 k m f pz j ws a l rest [] e) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))) rest (a::l) (Nat.lor e a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (M6 k m f ls pz j ws a l rest [] e) (Bool.rec (motive:=fun _=>Bool) (G3 k m f ls pz j ws a l rest [] e) (y4 k m f pz j ws a l rest [] e) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))=_
    simp only [g5,d2,List.any_append,ih];exact S4
     (fun h=>iO k m f i ls pz j ws a l sz p n h rest [] e)
     (fun h=>Ix k m f i ls pz j ws a l sz p (Or.inr h) rest [] e)
     (fun h1 h2=>iS k m f i ls pz j ws a l sz p n h1 h2 rest [] e)
theorem F3 (i u f e sz ls pz:ℕ) (l:ℕ->ℕ->List V->Bool)
  (ws:List V) (a b:V) (j:ℕ) (r t k:List V) (h:Bool)
  (hlt:sz+2 ≤ e)
  (hp:g1 ls a.tt b.tt (if h then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true) :
  j3 i u f e sz pz l ws a b j r t k h (if h then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) =
   (i0 i u f true e sz ls pz ws a b a.s1 b.s1 j (h9 r t k) k h).any
    (fun s=>l s.ls s.pz s.ws):=by
 unfold j3 Wx i0 h9;have o:Nat.ble (Nat.sub sz 1) e=true:=Nat.ble_eq_true_of_le (show sz - 1 ≤ e by omega)
 have n:Nat.ble sz e=true:=Nat.ble_eq_true_of_le (by omega)
 have m:Nat.ble (Nat.succ sz) e=true:=Nat.ble_eq_true_of_le (show sz+1 ≤ e by omega)
 have q:Nat.beq sz e=false:=i1 (by omega)
 have p:Nat.beq (Nat.succ sz) e=false:=i1 (show sz+1≠e by omega)
 have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
 simp only [g7,e5,A8,i9,T4,r7,hp,Bool.not_true,Bool.false_eq_true,↓reduceIte,
  o,n,m,q,p,Bool.true_and,Bool.false_and]
 cases h <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) f) f
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g6 i (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        t6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       cases Nat.beq (Nat.succ (Nat.succ sz)) e <;> simp [t6]
 . cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) f) f
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g6 i (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        t6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
       cases Nat.beq (Nat.succ (Nat.succ sz)) e <;> simp [t6]
theorem Iz (j m h e sz ls pz:ℕ) (i:ℕ->ℕ->List V->Bool)
  (ws:List V) (a:V) (l:List V) (o:sz+2 ≤ e) (hf:ls=0\/a.tt=ls) :
  ∀ n k f,y6 j m h e sz pz i ws a l n k f =
   (f7 j m h true e sz ls pz ws a a.s1 l n k f).any (fun s=>i s.ls s.pz s.ws):=by
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro k f;have h0:=F3 j m h e sz ls pz i ws a b f l k post false o (y0 hf);have h1:=F3 j m h e sz ls pz i ws a b f l k post true o (y0 hf);simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
  change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (y6 j m h e sz pz i ws a l post (b::k) (Nat.lor f b.s1)) true
   (b4 (Nat.lor a.tt b.tt) fun tt=>j3 j m h e sz pz i ws a b f l k post true tt)) true
   (b4 (Nat.land a.tt b.tt) fun tt=>j3 j m h e sz pz i ws a b f l k post false tt)=_
  simp only [f7,d2,List.any_append,e5,g7,ih,h0,h1];exact A5 _ _ _
theorem iU (j m h e sz ls pz:ℕ) (i:ℕ->ℕ->List V->Bool)
  (ws:List V) (a:V) (l:List V) (p:sz+2 ≤ e) (q:ls≠0) (ha:a.tt≠ls) (o:a.tt ≤ ls) :
  ∀ n k f,G5 j m h e sz ls pz i ws a l n k f =
   (f7 j m h true e sz ls pz ws a a.s1 l n k f).any (fun s=>i s.ls s.pz s.ws):=by
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro k f;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (G5 j m h e sz ls pz i ws a l post (b::k) (Nat.lor f b.s1)) true
   (b4 (Nat.lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (j3 j m h e sz pz i ws a b f l k post true tt) false (Nat.ble tt ls)))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (G5 j m h e sz ls pz i ws a l post (b::k) (Nat.lor f b.s1)) true
    (b4 (Nat.lor a.tt b.tt) fun tt=>j3 j m h e sz pz i ws a b f l k post true tt)) true
    (b4 (Nat.land a.tt b.tt) fun tt=>j3 j m h e sz pz i ws a b f l k post false tt)) (Nat.beq b.tt ls)=_
  simp only [f7,d2,List.any_append,g7,ih];exact T2 q ha o
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using F3 j m h e sz ls pz i ws a b f l k post false p hp)
   (fun hp=>by simpa only [↓reduceIte] using F3 j m h e sz ls pz i ws a b f l k post true p hp)
   (fun hp=>p8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
   (fun hp=>p8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true hp _)
theorem iQ (j m h e sz ls pz:ℕ) (i:ℕ->ℕ->List V->Bool)
  (ws:List V) (a:V) (l:List V) (p:sz+2 ≤ e) (q:ls≠0) (o:ls < a.tt) :
  ∀ n k f,M8 j m h e sz ls pz i ws a l n k f =
   (f7 j m h true e sz ls pz ws a a.s1 l n k f).any (fun s=>i s.ls s.pz s.ws):=by
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro k f;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (M8 j m h e sz ls pz i ws a l post (b::k) (Nat.lor f b.s1)) true
   (b4 (Nat.lor a.tt b.tt) fun tt=>j3 j m h e sz pz i ws a b f l k post true tt)) true
   (Bool.rec (motive:=fun _=>Bool) (b4 (Nat.land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (j3 j m h e sz pz i ws a b f l k post false tt) false (Nat.ble tt ls))
    (Bool.rec (motive:=fun _=>Bool) false (b4 (Nat.land a.tt b.tt) fun tt=>j3 j m h e sz pz i ws a b f l k post false tt) (Nat.beq b.tt ls))
    (Nat.ble b.tt ls))=_
  simp only [f7,d2,List.any_append,g7,ih];exact T1 q o
   (fun hp=>by simpa only [Bool.false_eq_true,↓reduceIte] using F3 j m h e sz ls pz i ws a b f l k post false p hp)
   (fun hp=>by simpa only [↓reduceIte] using F3 j m h e sz ls pz i ws a b f l k post true p hp)
   (fun hp=>p8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false hp _)
theorem jV (k m i f sz ls pz:ℕ) (j:ℕ->ℕ->List V->Bool) (ws:List V) (p:sz+2 ≤ f) :
  ∀ o l e,Gr k m i f sz ls pz j ws o l e =
   (g5 k m i true f sz ls pz ws o l e).any (fun s=>j s.ls s.pz s.ws):=by
 intro o;unfold Gr
 by_cases n:ls=0
 . rw [Nat.beq_eq.mpr n];dsimp only
   induction o with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro l e
    change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false) (fun a rest ih l e=>Bool.rec (motive:=fun _=>Bool) (ih (a::l) (Nat.lor e a.s1)) true (y6 k m i f sz pz j ws a l rest [] e)) rest (a::l) (Nat.lor e a.s1)) true (y6 k m i f sz pz j ws a l rest [] e)=_
    rw [ih,e5,Iz k m i f sz ls pz j ws a l p (Or.inl n)];simp only [g5,d2,List.any_append];exact v0 _ _
 . rw [i1 n];dsimp only
   induction o with
   | nil=>intro _ _;rfl
   | cons a rest ih =>
    intro l e;change Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false) (fun a rest ih l e=>Bool.rec (motive:=fun _=>Bool) (ih (a::l) (Nat.lor e a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (M8 k m i f sz ls pz j ws a l rest [] e) (Bool.rec (motive:=fun _=>Bool) (G5 k m i f sz ls pz j ws a l rest [] e) (y6 k m i f sz pz j ws a l rest [] e) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))) rest (a::l) (Nat.lor e a.s1)) true
     (Bool.rec (motive:=fun _=>Bool) (M8 k m i f sz ls pz j ws a l rest [] e) (Bool.rec (motive:=fun _=>Bool) (G5 k m i f sz ls pz j ws a l rest [] e) (y6 k m i f sz pz j ws a l rest [] e) (Nat.beq a.tt ls)) (Nat.ble a.tt ls))=_
    simp only [g5,d2,List.any_append,ih];exact S4
     (fun h=>iQ k m i f sz ls pz j ws a l p n h rest [] e)
     (fun h=>Iz k m i f sz ls pz j ws a l p (Or.inr h) rest [] e)
     (fun h1 h2=>iU k m i f sz ls pz j ws a l p n h1 h2 rest [] e)
theorem fX (h o e f sz ls pz:ℕ) (l:ℕ->ℕ->List V->Bool)
  (ws:List V) (a b:V) (i:ℕ) (m n j:List V) (k:Bool) :
  E9 h o e f sz ls pz l ws a b i m n j k =
   (i0 h o e false f sz ls pz ws a b a.s0 b.s0 i (h9 m n j) j k).any
    (fun s=>l s.ls s.pz s.ws):=by
 unfold E9 Iq Ip i0 h9;simp only [g7,e5,A8,i9,r7,r4,Bool.false_and];have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases k <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases g1 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) e) e
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g6 h (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          t6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
 . cases g1 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) e) e
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g6 h (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          t6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem fK (j m h e sz ls pz:ℕ) (i:ℕ->ℕ->List V->Bool)
  (ws:List V) (a:V) (l:List V) :
  ∀ n k f,
   S8 j m h e sz ls pz i ws a l n k f =
    (f7 j m h false e sz ls pz ws a a.s0 l n k f).any (fun s=>i s.ls s.pz s.ws):=by
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro k f;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (S8 j m h e sz ls pz i ws a l post (b::k) (Nat.lor f b.s0)) true
   (E9 j m h e sz ls pz i ws a b f l k post true)) true
   (E9 j m h e sz ls pz i ws a b f l k post false)=_
  simp only [f7,d2,List.any_append,e5,ih,fX];exact A5 _ _ _
theorem fL (j m h e sz ls pz:ℕ) (i:ℕ->ℕ->List V->Bool)
  (ws:List V) :
  ∀ l k f,
   Br j m h e sz ls pz i ws l k f =
    (g5 j m h false e sz ls pz ws l k f).any (fun s=>i s.ls s.pz s.ws):=by
 intro l;induction l with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro k f;change Bool.rec (motive:=fun _=>Bool) (Br j m h e sz ls pz i ws rest (a::k) (Nat.lor f a.s0)) true
   (S8 j m h e sz ls pz i ws a k rest [] f)=_
  simp only [g5,d2,List.any_append,e5,ih,fK];exact v0 _ _
theorem gO (d:Bool):∀ ws:List V,
  F7 d ws=match ws with | []=>[] | _::tl=>b9 d tl::F7 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold F7
   simp only [ih];rfl
def dG (i:ℕ) (h:ℕ->ℕ->List V->Bool)
  (a:V) (e:ℕ) (k f:List V) (tt j:ℕ):Bool :=
 b4 (Nat.land a.hi a.s1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (b4 (Nat.xor i a.lo) fun zlo =>
    b4 (Nat.xor i a.hi) fun zhi =>
     i6 k f fun r=>h tt j (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
   (Nat.beq (Nat.lor (Nat.lor e (e2 f)) zs0) i)
def Bb (j l f pz:ℕ) (h:ℕ->ℕ->List V->Bool) (ws:List V)
  (a:V) (e:ℕ) (k i:List V) (tt:ℕ):Bool :=
 b4 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (dG l h a e k i tt pz0)
    (g6 j tt ws))
   (Nat.beq (Nat.land pz0 f) f)
def He (f l i ls pz:ℕ) (h:ℕ->ℕ->List V->Bool) (ws:List V)
  (k j:List V) (e:ℕ):Bool :=
 List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
  (fun a post ih j e =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::j) (Nat.lor e a.s0)) true
    (b4 (Nat.xor f a.tt) fun tt =>
     Bool.rec (motive:=fun _=>Bool) false
      (Bb f l i pz h ws a e j post tt)
      (p3 ls a.tt tt)))
  k j e
def dF (j h:ℕ) (f:ℕ->ℕ->List V->Bool)
  (a:V) (e:ℕ) (m i:List V) (tt l:ℕ):Bool :=
 b4 (Nat.land a.hi a.s1) fun zs0 =>
 b4 (Nat.lor (Nat.lor e (e2 i)) zs0) fun baseZ0 =>
  let mk:=fun (k:V->List V->Bool) =>
   b4 (Nat.xor j a.lo) fun zlo =>
   b4 (Nat.xor j a.hi) fun zhi =>
    i6 m i fun r=>k ⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩ r
  e3
   (Bool.rec (motive:=fun _=>Bool) false
    (mk fun nw r=>f tt l (nw::r))
    (Nat.beq baseZ0 j))
   (b4 (Nat.sub l a.c) fun pza =>
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (mk fun nw r=>f tt pza (nw::a::r))
      (Nat.beq (Nat.lor baseZ0 a.s0) j))
     (Nat.beq (Nat.land pza h) h))
def Ba (j l e pz:ℕ) (h:ℕ->ℕ->List V->Bool) (ws:List V)
  (a:V) (f:ℕ) (k i:List V) (tt:ℕ):Bool :=
 b4 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (dF l e h a f k i tt pz0)
    (g6 j tt ws))
   (Nat.beq (Nat.land pz0 e) e)
def Az (f l i ls pz:ℕ) (h:ℕ->ℕ->List V->Bool) (ws:List V)
  (k j:List V) (e:ℕ):Bool :=
 List.rec (motive:=fun _=>List V->ℕ->Bool) (fun _ _=>false)
  (fun a post ih j e =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::j) (Nat.lor e a.s0)) true
    (b4 (Nat.xor f a.tt) fun tt =>
     Bool.rec (motive:=fun _=>Bool) false
      (Ba f l i pz h ws a e j post tt)
      (p3 ls a.tt tt)))
  k j e
def t7 (i j e:ℕ) (f sz ls pz:ℕ) (ws:List V) (a:V) (h:ℕ) (r k:List V):List d6 :=
 let tt:=Nat.xor i a.tt
 if !p3 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 e) e then [] else
 if !g6 i tt ws then [] else
 let zlo:=Nat.xor j a.lo
 let zhi:=Nat.xor j a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:V:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor h (b9 false k)) zs0
 (if Nat.ble sz f&&Nat.beq baseZ0 j then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) f&&Nat.beq (Nat.land pza e) e&&Nat.beq (Nat.lor baseZ0 a.s0) j
  then [⟨tt,pza,nw::a::r⟩] else [])
def o1 (h i f:ℕ) (e sz ls pz:ℕ) (ws:List V):List V->List V->ℕ->List d6
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  t7 h i f e sz ls pz ws a preCut0 (pre.reverse++post) post ++
  o1 h i f e sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
lemma eQ (j k h:ℕ) (e sz ls pz:ℕ) (ws:List V)
  (a:V) (f:ℕ) (r i:List V) (hgt:e < sz) :
  t7 j k h e sz ls pz ws a f r i=[]:=by
 unfold t7;have h1:Nat.ble sz e=false:=v7 (by omega)
 have h2:Nat.ble (Nat.succ sz) e=false:=v7 (show e < sz+1 by omega)
 simp only [h1,h2,Bool.false_and,Bool.false_eq_true,↓reduceIte,List.append_nil];split
 . rfl
 . split
   . rfl
   . split <;> rfl
lemma fO (j l h:ℕ) (f sz ls pz:ℕ) (ws:List V) (m:f < sz) :
  ∀ i k e,o1 j l h f sz ls pz ws i k e=[]:=by
 intro i;induction i with
 | nil=>intro _ _;rfl
 | cons a post ih=>intro k e;simp [o1,eQ _ _ _ _ _ _ _ _ _ _ _ _ m,ih]
theorem kH (i l h e ls pz:ℕ) (j:ℕ->ℕ->List V->Bool) (ws:List V) :
  ∀ o k f,He i l h ls pz j ws o k f =
   (o1 i l h e e ls pz ws o k f).any (fun s=>j s.ls s.pz s.ws):=by
 have n:Nat.ble e e=true:=Nat.ble_eq_true_of_le (Nat.le_refl _);have m:Nat.ble (Nat.succ e) e=false:=v7 (show e < e+1 by omega)
 intro o;induction o with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro k f;change Bool.rec (motive:=fun _=>Bool) (He i l h ls pz j ws post (a::k) (Nat.lor f a.s0)) true
   (b4 (Nat.xor i a.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (Bb i l h pz j ws a f k post tt) (p3 ls a.tt tt))=_
  rw [e5,ih];have p:(b4 (Nat.xor i a.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (Bb i l h pz j ws a f k post tt) (p3 ls a.tt tt)) =
   (t7 i l h e e ls pz ws a f (k.reverse++post) post).any (fun s=>j s.ls s.pz s.ws):=by
   unfold Bb dG t7;simp only [g7,e5,A8,r4,n,m,Bool.true_and,Bool.false_and]
   cases p3 ls a.tt (Nat.xor i a.tt)
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
     cases Nat.beq (Nat.land (Nat.sub pz a.c) h) h
     . simp
     . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
       cases g6 i (Nat.xor i a.tt) ws
       . simp
       . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
         cases Nat.beq (Nat.lor (Nat.lor f (b9 false post)) (Nat.land a.hi a.s1)) l <;> simp
  rw [p];simp only [o1,List.any_append];exact v0 _ _
theorem Jf (i k h f sz ls pz:ℕ) (j:ℕ->ℕ->List V->Bool) (ws:List V) (hlt:sz < f) :
  ∀ o l e,Az i k h ls pz j ws o l e =
   (o1 i k h f sz ls pz ws o l e).any (fun s=>j s.ls s.pz s.ws):=by
 have n:Nat.ble sz f=true:=Nat.ble_eq_true_of_le (by omega)
 have m:Nat.ble (Nat.succ sz) f=true:=Nat.ble_eq_true_of_le (show sz+1 ≤ f by omega)
 intro o;induction o with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro l e;change Bool.rec (motive:=fun _=>Bool) (Az i k h ls pz j ws post (a::l) (Nat.lor e a.s0)) true
   (b4 (Nat.xor i a.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (Ba i k h pz j ws a e l post tt) (p3 ls a.tt tt))=_
  rw [e5,ih];have p:(b4 (Nat.xor i a.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (Ba i k h pz j ws a e l post tt) (p3 ls a.tt tt)) =
   (t7 i k h f sz ls pz ws a e (l.reverse++post) post).any (fun s=>j s.ls s.pz s.ws):=by
   unfold Ba dF t7;simp only [g7,e5,A8,i9,r4,n,m,Bool.true_and]
   cases p3 ls a.tt (Nat.xor i a.tt)
   . simp
   . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
     cases Nat.beq (Nat.land (Nat.sub pz a.c) h) h
     . simp
     . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
       cases g6 i (Nat.xor i a.tt) ws
       . simp
       . simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,List.any_append]
         congr 1
         . cases Nat.beq (Nat.lor (Nat.lor e (b9 false post)) (Nat.land a.hi a.s1)) k <;> simp
         . cases Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) h) h <;>
           cases Nat.beq (Nat.lor (Nat.lor (Nat.lor e (b9 false post)) (Nat.land a.hi a.s1)) a.s0) k <;> simp
  rw [p];simp only [o1,List.any_append];exact v0 _ _
def Bt (i h j f:ℕ) (nk:ℕ)
  (e:ℕ->ℕ->List V->Bool) (ls pz:ℕ) (ws:List V):Bool :=
 b4 (B1 ws) fun sz =>
  b4 (Nat.succ nk) fun maxNext =>
   e3 (p0 h ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (Br i j f maxNext sz ls pz e ws ws [] 0)
      (Al i j f ls pz e ws ws [] 0)
      (Nat.beq sz (Nat.succ maxNext)))
     (Nat.beq (e2 ws) j))
def Cb (f k j e:ℕ) (nk:ℕ)
  (h i:ℕ->ℕ->List V->Bool) (ls pz:ℕ) (ws:List V):Bool :=
 b4 (B1 ws) fun sz =>
  b4 (Nat.succ nk) fun maxNext =>
   e3 (p0 k ws)
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) false
        (e3 (Gr f j e maxNext sz ls pz i ws ws [] 0)
           (Az f j e ls pz h ws ws [] 0))
        (Nat.ble sz maxNext))
       (e3 (Gp f j e ls pz i ws ws [] 0)
          (Az f j e ls pz h ws ws [] 0))
       (Nat.beq (Nat.succ sz) maxNext))
      (e3 (Gq f j e ls pz i ws ws [] 0)
         (He f j e ls pz h ws ws [] 0))
      (Nat.beq sz maxNext))
     (Bool.rec (motive:=fun _=>Bool) false
      (Al f j e ls pz h ws ws [] 0)
      (Nat.beq (e2 ws) j))
     (Nat.beq sz (Nat.succ maxNext)))
def o9 (h e f j i:ℕ) :
  ℕ->(ℕ->ℕ->List V->Bool)×(ℕ->ℕ->List V->Bool) :=
 Nat.rec (motive:=fun _=>(ℕ->ℕ->List V->Bool)×(ℕ->ℕ->List V->Bool))
  (fun _ _ ws=>p0 e ws,fun _ _ ws=>p0 e ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List V->Bool)×(ℕ->ℕ->List V->Bool))
    (fun _ _ ws=>q4 false e f ws,fun _ _ ws=>q4 true e f ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List V->Bool)×(ℕ->ℕ->List V->Bool))
      (fun _ _ ws=>v5 false h e f ws,fun _ _ ws=>v5 true h e f ws)
      (fun k2 _ =>
       Prod.rec (motive:=fun _=>(ℕ->ℕ->List V->Bool)×(ℕ->ℕ->List V->Bool))
        (fun ih0 ih1 =>
         (Bt h e j i (Nat.succ (Nat.succ k2)) ih0,
          Cb h e j i (Nat.succ (Nat.succ k2)) ih0 ih1))
        ih)
      k1)
    k)
def g3 (i e f j h:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List V):Bool :=
 if nb then (o9 i e f j h k).2 ls pz ws
 else (o9 i e f j h k).1 ls pz ws
theorem Hw (i e h j f k:ℕ) :
  o9 i e h j f (k+3) =
   (Bt i e j f (k+2)
    (o9 i e h j f (k+2)).1,
    Cb i e j f (k+2)
    (o9 i e h j f (k+2)).1
    (o9 i e h j f (k+2)).2):=rfl
def i7 (f h e nk:ℕ) (p:Bool×d6):List (Bool×d6) :=
 let sz:=B1 p.2.ws
 let maxNext:=Nat.succ nk
 if !p.1||Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (b9 false p.2.ws) h then
   (g5 f h e false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (g5 f h e true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (o1 f h e maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
theorem Iu (f h j i e k2:ℕ) (p:Bool×d6) :
  g3 f h j i e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws =
   (p0 h p.2.ws||(i7 f i e (Nat.succ (Nat.succ k2)) p).any
    (fun q=>g3 f h j i e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)):=by
 cases hnb:p.1
 . unfold g3 i7
   simp only [hnb,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,Hw];unfold Bt;simp only [g7,i9,e5,r4,fL]
   congr 1
   cases hc:Nat.beq (b9 false p.2.ws) i
   . simp
   . simp only [↓reduceIte,List.any_map,Function.comp_def]
     cases hsz:Nat.beq (B1 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . simp
     . simp only [↓reduceIte];rw [Nat.beq_eq.mp hsz]
       exact Je f i e (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz
        (o9 f h j i e (Nat.succ (Nat.succ k2))).1 p.2.ws p.2.ws [] 0
 . unfold g3 i7
   simp only [hnb,↓reduceIte,Bool.not_true,Bool.false_or,Hw];unfold Cb;simp only [g7,i9,e5,r4]
   congr 1
   generalize B1 p.2.ws=sz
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
           have k:maxNext+1 < sz:=by have:=Bp hble;omega
           rw [eJ _ _ _ _ _ _ _ _ _ k,fO _ _ _ _ _ _ _ _ (by omega)];rfl
         . simp only [↓reduceIte]
           have hle:sz ≤ maxNext:=Nat.le_of_ble_eq_true hble;rw [jV f i e maxNext sz p.2.ls p.2.pz _ p.2.ws (by omega),
             Jf f i e maxNext sz p.2.ls p.2.pz _ p.2.ws (by omega)]
       . simp only [↓reduceIte]
         have h1:Nat.succ sz=maxNext:=Nat.beq_eq.mp hsz1;rw [jT f i e maxNext p.2.ls p.2.pz _ p.2.ws sz h1,
           Jf f i e maxNext sz p.2.ls p.2.pz _ p.2.ws (by omega)]
     . simp only [↓reduceIte]
       rw [Nat.beq_eq.mp hszEq];rw [jU f i e maxNext p.2.ls p.2.pz _ p.2.ws,
         kH f i e maxNext p.2.ls p.2.pz _ p.2.ws]
   . simp only [↓reduceIte]
     cases hc:Nat.beq (b9 false p.2.ws) i
     . simp
     . simp only [↓reduceIte,List.any_map,Function.comp_def]
       rw [Nat.beq_eq.mp hszT];exact Je f i e maxNext p.2.ls p.2.pz
        (o9 f h j i e (Nat.succ (Nat.succ k2))).1 p.2.ws p.2.ws [] 0
theorem hB (i e h j f k2:ℕ) (p:Bool×d6) :
  g3 i e h j f (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (p0 e p.2.ws||(i7 i j f (Nat.succ (Nat.succ k2)) p).any
    (fun q=>g3 i e h j f (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 rw [Iu];exact id
theorem fJ (i e h l f k:ℕ) (nb:Bool) (j:d6) :
  (p0 e j.ws||(i7 i l f (k+2) (nb,j)).any
   (fun q=>g3 i e h l f (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   g3 i e h l f (k+3) nb j.ls j.pz j.ws=true:=by
 have:=Iu i e h l f k (nb,j)
 dsimp only at this;rw [this];exact id
theorem E4 (j e i m f k2:ℕ) (ps:List (Bool×d6))
  (l:ps.all (fun p=>!p0 e p.2.ws)=true)
  (k:(ps.flatMap (i7 j m f (Nat.succ (Nat.succ k2)))).all
   (fun q=>!g3 j e i m f (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!g3 j e i m f (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at l k ⊢;intro p hp;have hg:p0 e p.2.ws=false:=by simpa using l p hp
 rw [Bool.not_eq_true']
 cases h:g3 j e i m f (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso
   have n:=hB j e i m f k2 p h;rw [hg,Bool.false_or,List.any_eq_true] at n;obtain ⟨q,hq,o⟩:=n;have hm:q ∈ ps.flatMap (i7 j m f (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩
   have:=k q hm
   simp [o] at this
theorem K4 (i e h l f k2:ℕ) (rs:List d6)
  (k:rs.all (fun s=>!p0 e s.ws)=true)
  (j:(rs.flatMap (fun s=>i7 i l f (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!g3 i e h l f (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!g3 i e h l f (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=E4 i e h l f k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using k)
  (by simpa [List.flatMap_map,Function.comp] using j)
 simpa [List.all_map,Function.comp] using h1
def d5 (ws:List V):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def t8 (h e f k:ℕ) (l:List V):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub f (d5 l)) e) e &&
 Nat.beq (b9 (!Nat.beq l.length (k+1)) l) h &&
 (if Nat.beq l.length k then r6 h l else true)
end FastEval
section Soundness
def L9 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,c4 x l ≤ 1/\(c4 x l=1->P l)
structure d1 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:V):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=n3 pairs w.tt
 hhi:w.hi=n2 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:L9 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:L9 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma u7 {M:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:V}
  (hw:d1 M e lanes w) :
  L9 w.c lanes.length (fun l=>d7 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ A3 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,L4];have ⟨j,i⟩:=hw.ha.2 l hl;have ⟨h,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Cc j h;refine ⟨h1,fun he=>(p9 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (i ha)
 . exact Or.inr (f hb)
lemma x6 {M:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:V}
  (hw:d1 M e lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < e.length then (w.tt.testBit e[r].1&&!w.tt.testBit e[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,o7,o6];split_ifs with hr
 . cases w.tt.testBit e[r].1 <;> cases w.tt.testBit e[r].2 <;> rfl
 . rfl
lemma S3 {M:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:V}
  (hw:d1 M e lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < e.length then (!w.tt.testBit e[r].1&&w.tt.testBit e[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,o7,o6];split_ifs with hr
 . cases w.tt.testBit e[r].1 <;> cases w.tt.testBit e[r].2 <;> rfl
 . rfl
lemma K7 {M:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:V}
  (hw:d1 M e lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < e.length then (w.tt.testBit e[r].1 != w.tt.testBit e[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,o7,o6];split_ifs with hr
 . cases w.tt.testBit e[r].1 <;> cases w.tt.testBit e[r].2 <;> rfl
 . rfl
lemma iM {M:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:V}
  (ha:d1 M e lanes a) (hb:d1 M e lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  d1 M e lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [n8,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,iJ]
 . rw [ha.hhi,hb.hhi,iD]
 . refine ⟨A3 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [L4];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Cc u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [n8]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨K3 ha.hb.1,fun l hl=>?_⟩
   rw [x7];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Bu u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [n8,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma jS {M:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:V}
  (ha:d1 M e lanes a) (hb:d1 M e lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  d1 M e lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [o8,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,jQ]
 . rw [ha.hhi,hb.hhi,iW]
 . refine ⟨K3 ha.ha.1,fun l hl=>?_⟩
   rw [x7];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Bu u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [o8,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨A3 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [L4];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Cc u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [o8]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,x8 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,x8 (by rw [Nat.and_assoc,Nat.and_self])]
lemma iN {M:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:V}
  (j:∀ pq ∈ e,M.testBit pq.1=true/\M.testBit pq.2=true)
  (f:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:d1 M e lanes a) :
  let m60:=2^e.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  d1 M e lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub;simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢;revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,iK (fun pq h=>(j pq h).1)]
 . rw [ha.hhi,iE (fun pq h=>(j pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_xor]
   cases (2^e.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,o7,o6]
   by_cases hr:r < e.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit e[r].1 <;> cases a.tt.testBit e[r].2 <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩;have i:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [L2 (f _ i),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩;have i:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [L2 (f _ i),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma dZ {M:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:V}
  (ha:d1 M e lanes a) (hb:d1 M e lanes b) (f:Bool) :
  ∀ l < lanes.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c4 (a.c&&&b.c) l ≤ c4 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases f <;> simp only [↓reduceIte,Bool.false_eq_true,x7,L4]
 . exact eP h1 h2 h3 h4
 . exact eY h1 h2 h3 h4
lemma hZ (M p q a b z:ℕ) (hz:z ∈ d3 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [d3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma iL (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d8 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d8,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma F0 (M p q a b z:ℕ) (hz:z ∈ d3 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [d3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma hQ (M p q a b z:ℕ) (hz:z ∈ d3 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [d3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma E5 {M target:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List V} (i:∀ w ∈ ws,d1 M e lanes w)
  (h:f2 (d3 M) (d8 M) target nu zs (ws.map V.tt).toFinset) :
  b9 true ws=2^e.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [u8,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < e.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have j:target.testBit e[r].1≠target.testBit e[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=dQ (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    j (hZ M e[r].1 e[r].2) (iL M e[r].1 e[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [K7 (i w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d2 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at f;rw [K7 (i w hw)] at f;simp [hr] at f
lemma Bi {M target:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List V} (i:∀ w ∈ ws,d1 M e lanes w)
  (h:f2 (d3 M) (d8 M) target 0 zs (ws.map V.tt).toFinset) :
  b9 false ws=2^e.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [u8,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < e.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have j:target.testBit e[r].1=true/\target.testBit e[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩;obtain ⟨t,ht,hd⟩:=dR (fun w=>w.testBit e[r].1=true/\w.testBit e[r].2=false)
    j (F0 M e[r].1 e[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [x6 (i w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d2 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at f;rw [x6 (i w hw)] at f;simp [hr] at f
lemma K6 {M target:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List V} (l:(ws.map V.tt).Nodup)
  (j:∀ w ∈ ws,d1 M e lanes w)
  (h:f2 (d3 M) (d8 M) target nu zs (ws.map V.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k+1) :
  b9 false ws=2^e.length - 1:=by
 have hcard_le:=n5 h;rw [List.toFinset_card_of_nodup l,List.length_map,hc] at hcard_le;have i:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r;rw [u8,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < e.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have m:target.testBit e[r].1=true/\target.testBit e[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩;obtain ⟨t,ht,hd⟩:=Bh (fun w=>w.testBit e[r].1=true/\w.testBit e[r].2=false)
    m (F0 M e[r].1 e[r].2) h (by rw [List.toFinset_card_of_nodup l,List.length_map,hc,i])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [x6 (j w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d2 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at f;rw [x6 (j w hw)] at f;simp [hr] at f
theorem dL {M target:ℕ} {e:List (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),f2 (d3 M) (d8 M) target nu zs s->s.card=zs.length ->
  ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < e.length),
    (∃ w ∈ R,w.testBit e[r].1=true/\w.testBit e[r].2=false) \/
    (∃ w ∈ S,w.testBit e[r].1=false/\w.testBit e[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro nu s aj hc
  rcases aj with ⟨s',⟨⟨A,rest,⟨a,b,al,rfl,hz⟩,o,hs,rfl⟩,t⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,hz⟩,o,hs,rfl⟩,t⟩⟩
  . have q:z ∉ rest:=fun hm=>o (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=n5 t;rw [Finset.card_insert_of_notMem q] at htcard;have hs':s=insert a (insert b rest):=by rw [hs];ext x;simp
    by_cases l:a ∈ rest\/b ∈ rest
    . have hrc:rest.card ≥ zs.length:=by
       rw [hs'] at hc;simp only [List.length_cons] at hc
       rcases l with ha' | hb'
       . rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc
         have:=Finset.card_insert_le b rest;omega
       . rw [Finset.insert_eq_of_mem hb'] at hc
         have:=Finset.card_insert_le a rest;omega
      have k:(insert z rest).card=zs.length+1:=by
       rw [Finset.card_insert_of_notMem q];omega
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have hpr:=hp _ (List.getElem_mem hr);obtain ⟨w,hw,hd⟩:=Bh (fun w=>w.testBit e[r].1=true/\w.testBit e[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (F0 M e[r].1 e[r].2) t k
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases F0 M e[r].1 e[r].2 a b w hz hd with h1 | h2
        . exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
        . exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
      . exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at l;obtain ⟨j,n⟩:=l
      have ak:s.card=rest.card+2:=by
       rw [hs',Finset.card_insert_of_notMem (by simp [al,j]),Finset.card_insert_of_notMem n]
      have k:(insert z rest).card=zs.length:=by
       rw [Finset.card_insert_of_notMem q];simp only [List.length_cons] at hc;omega
      obtain ⟨R',S',hR',hS',m,p⟩:=ih nu (insert z rest) t k;have a0:R'.erase z ⊆ rest:=fun u hu =>
       (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      have y:S'.erase z ⊆ rest:=fun u hu =>
       (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      by_cases ad:z ∈ R'
      . have ac:z ∉ S':=Finset.disjoint_left.mp m ad
        have f:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>ac (he ▸ hu));refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b a0),
         f.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
        . rw [Finset.disjoint_left];intro u hu ae
          rcases Finset.mem_insert.mp hu with rfl | ah
          . exact j (f ae)
          . rcases Finset.mem_insert.mp ah with rfl | ag
            . exact n (f ae)
            . exact Finset.disjoint_left.mp m (Finset.mem_erase.mp ag).2 ae
        . rcases p r hr with ⟨w,hw,ab⟩ | ⟨w,hw,aa⟩
          . by_cases v:w=z
            . subst v
              rcases F0 M e[r].1 e[r].2 a b w hz ab with h1 | h2
              . exact Or.inl ⟨a,by simp,h1⟩
              . exact Or.inl ⟨b,by simp,h2⟩
            . exact Or.inl ⟨w,by simp [v,hw],ab⟩
          . exact Or.inr ⟨w,hw,aa⟩
      . by_cases ac:z ∈ S'
        . have i:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>ad (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           i.trans (fun u hu=>hs' ▸ by simp [hu]),
           hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b y),?_,fun r hr=>?_⟩
          . rw [Finset.disjoint_right];intro u hu af
            rcases Finset.mem_insert.mp hu with rfl | ah
            . exact j (i af)
            . rcases Finset.mem_insert.mp ah with rfl | ag
              . exact n (i af)
              . exact Finset.disjoint_right.mp m (Finset.mem_erase.mp ag).2 af
          . rcases p r hr with ⟨w,hw,ab⟩ | ⟨w,hw,aa⟩
            . exact Or.inl ⟨w,hw,ab⟩
            . by_cases v:w=z
              . subst v
                rcases hQ M e[r].1 e[r].2 a b w hz aa with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [v,hw],aa⟩
        . have i:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>ad (he ▸ hu))
          have f:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>ac (he ▸ hu));exact ⟨R',S',i.trans (fun u hu=>hs' ▸ by simp [hu]),f.trans (fun u hu=>hs' ▸ by simp [hu]),m,p⟩
  . have q:z ∉ rest:=fun hm=>o (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=n5 t;rw [Finset.card_insert_of_notMem q] at htcard;have hs':s=insert a rest:=by rw [hs];ext x;simp
    have j:a ∉ rest:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [List.length_cons] at hc;omega
    have ak:s.card=rest.card+1:=by rw [hs',Finset.card_insert_of_notMem j]
    have k:(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem q];simp only [List.length_cons] at hc;omega
    have ai:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1;refine ⟨rest,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have hpr:=hp _ (List.getElem_mem hr);obtain ⟨w,hw,hd⟩:=Bh (fun w=>w.testBit e[r].1=true/\w.testBit e[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (F0 M e[r].1 e[r].2) t k
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [ai,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit e[r].1 <;> cases ha2:a.testBit e[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma T3 {M:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (f:List V) (i:∀ w ∈ f,d1 M e lanes w)
  (R S:Finset ℕ) (r0 sA:ℕ)
  (hR:R ⊆ (f.map V.tt).toFinset) (hS:S ⊆ (f.map V.tt).toFinset)
  (l:∀ r (hr:r < e.length),r0.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
   (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true))
  (hhi:∀ r,e.length ≤ r->r0.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor r0 sA) (b9 true f)) (2^e.length - 1)=true:=by
 rw [Nat.beq_eq,e4,e4];apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,Nat.testBit_lor,u8,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < e.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases l r hr with h1 | h2 | ⟨u,hu,k,j⟩ | ⟨u,hu,k,j⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [K7 (i w hw)];simp [hr,k,j]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [K7 (i w hw)];simp [hr,k,j]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr);have h3:f.any (fun w=>(d2 true w).testBit r)=false:=by
    cases hq:f.any (fun w=>(d2 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,h⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at h;rw [K7 (i w hw)] at h;simp [hr] at h
   simp [h1,h2,h3]
lemma dT {M:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List V),(ws.map V.tt).Nodup->(∀ w ∈ ws,d1 M e lanes w) ->
  ∀ (R S:Finset ℕ) (r0 sA:ℕ),
   R ⊆ (ws.map V.tt).toFinset->S ⊆ (ws.map V.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < e.length),r0.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
    (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true)) ->
   (∀ r,e.length ≤ r->r0.testBit r=false/\sA.testBit r=false) ->
   E7 (2^e.length - 1) ws r0 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S r0 sA hR hS _ i hhi;have ag:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have af:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst ag af;change Nat.beq (Nat.lor r0 sA) (2^e.length - 1)=true;rw [Nat.beq_eq,e4];apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
  by_cases hr:r < e.length
  . simp only [hr,decide_true,Bool.or_eq_true]
    rcases i r hr with h1 | h2 | ⟨_,hw,_⟩ | ⟨_,hw,_⟩
    . exact Or.inl h1
    . exact Or.inr h2
    . simp at hw
    . simp at hw
  . simp only [hr,decide_false]
    have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr);simp [h1,h2]
 | cons w rest ih =>
  intro y ae R S r0 sA hR hS o i hhi;have hnd':w.tt ∉ rest.map V.tt/\(rest.map V.tt).Nodup:=List.nodup_cons.mp y;have hwf_w:=ae w (by simp)
  have h:∀ x ∈ rest,d1 M e lanes x:=fun x hx=>ae x (List.mem_cons_of_mem _ hx);change (x4 (Nat.land w.hi w.s1) (fun wA=>x4 (A9 rest) (fun suf =>
   fun r0 sA=>Bool.rec (b4 (Nat.lor r0 w.s0) (fun r1=>b4 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (e3
     (Bool.rec false (E7 (2^e.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^e.length - 1)))
     (Bool.rec false (E7 (2^e.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^e.length - 1))))
     (Bool.rec false (E7 (2^e.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^e.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (E7 (2^e.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^e.length - 1)))
     (Nat.beq r1 r0))))
    true (Nat.beq (Nat.lor r0 sA) (2^e.length - 1))))) r0 sA=true
  simp only [T6,g7,e5,T4]
  by_cases v:Nat.beq (Nat.lor r0 sA) (2^e.length - 1)=true
  . simp only [v,↓reduceIte]
  . simp only [v,Bool.false_eq_true,↓reduceIte]
    have f:∀ (A:Finset ℕ),A ⊆ ((w::rest).map V.tt).toFinset->A.erase w.tt ⊆ (rest.map V.tt).toFinset:=by
     intro A hA u hu;have hu':=Finset.mem_erase.mp hu;have hm:=List.mem_toFinset.mp (hA hu'.2);exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have m:∀ r,e.length ≤ r->(Nat.lor r0 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr;have ad:¬ r < e.length:=by omega
     rw [e4,Nat.testBit_lor,x6 hwf_w];simp [h1,h2,ad]
    have l:∀ r,e.length ≤ r->r0.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr;have ad:¬ r < e.length:=by omega
     rw [e4,Nat.testBit_lor,e9,S3 hwf_w];simp [h1,h2,ad]
    have q:w.tt ∉ S->∀ r (hr:r < e.length),(Nat.lor r0 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
      (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true):=by
     intro z r hr
     rcases i r hr with h1 | h2 | ⟨u,hu,k,j⟩ | ⟨u,hu,k,j⟩
     . left;rw [e4,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases n:u=w.tt
       . subst n;left;rw [e4,Nat.testBit_lor,x6 hwf_w];simp [hr,k,j]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨n,hu⟩,k,j⟩
     . right;right;right;exact ⟨u,hu,k,j⟩
    have p:w.tt ∉ R->∀ r (hr:r < e.length),r0.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit e[r].1=false/\u.testBit e[r].2=true):=by
     intro ab r hr
     rcases i r hr with h1 | h2 | ⟨u,hu,k,j⟩ | ⟨u,hu,k,j⟩
     . left;exact h1
     . right;left;rw [e4,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,k,j⟩
     . by_cases n:u=w.tt
       . subst n;right;left;rw [e4,Nat.testBit_lor,e9,S3 hwf_w];simp [hr,k,j]
       . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨n,hu⟩,k,j⟩
    by_cases ac:Nat.beq (Nat.lor r0 w.s0) r0=true
    . simp only [ac,↓reduceIte]
      have aa:Nat.lor r0 w.s0=r0:=Nat.beq_eq.mp ac;have hcov':∀ r (hr:r < e.length),r0.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
        (∃ u ∈ R.erase w.tt,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
        (∃ u ∈ S.erase w.tt,u.testBit e[r].1=false/\u.testBit e[r].2=true):=by
       intro r hr
       rcases i r hr with h1 | h2 | ⟨u,hu,k,j⟩ | ⟨u,hu,k,j⟩
       . left;exact h1
       . right;left;rw [e4,Nat.testBit_lor,h2];rfl
       . by_cases n:u=w.tt
         . subst n;left;rw [← aa,e4,Nat.testBit_lor,x6 hwf_w];simp [hr,k,j]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨n,hu⟩,k,j⟩
       . by_cases n:u=w.tt
         . subst n;right;left;rw [e4,Nat.testBit_lor,e9,S3 hwf_w];simp [hr,k,j]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨n,hu⟩,k,j⟩
      have hsuf:=T3 rest h (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
       (f R hR) (f S hS) hcov' l
      simp only [hsuf,↓reduceIte];exact ih hnd'.2 h (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
       (f R hR) (f S hS) (o.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' l
    . simp only [ac,Bool.false_eq_true,↓reduceIte]
      by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA=true
      . simp only [hs1,↓reduceIte]
        have a0:Nat.lor sA (Nat.land w.hi w.s1)=sA:=Nat.beq_eq.mp hs1;have hcov':∀ r (hr:r < e.length),(Nat.lor r0 w.s0).testBit r=true\/sA.testBit r=true \/
          (∃ u ∈ R.erase w.tt,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
          (∃ u ∈ S.erase w.tt,u.testBit e[r].1=false/\u.testBit e[r].2=true):=by
         intro r hr
         rcases i r hr with h1 | h2 | ⟨u,hu,k,j⟩ | ⟨u,hu,k,j⟩
         . left;rw [e4,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases n:u=w.tt
           . subst n;left;rw [e4,Nat.testBit_lor,x6 hwf_w];simp [hr,k,j]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨n,hu⟩,k,j⟩
         . by_cases n:u=w.tt
           . subst n;right;left;rw [← a0,e4,Nat.testBit_lor,e9,S3 hwf_w];simp [hr,k,j]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨n,hu⟩,k,j⟩
        have hsuf:=T3 rest h (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (f R hR) (f S hS) hcov' m
        simp only [hsuf,↓reduceIte];exact ih hnd'.2 h (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (f R hR) (f S hS) (o.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' m
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,i9,Bool.or_eq_true]
        by_cases z:w.tt ∈ S
        . right
          have ab:w.tt ∉ R:=Finset.disjoint_right.mp o z;have t:R ⊆ (rest.map V.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>ab (he ▸ hu)))
          have hsuf:=T3 rest h R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) t (f S hS) (p ab) l;simp only [hsuf,↓reduceIte];exact ih hnd'.2 h R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
           t (f S hS) (o.mono_right (Finset.erase_subset _ _)) (p ab) l
        . left
          have s:S ⊆ (rest.map V.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>z (he ▸ hu)))
          have hsuf:=T3 rest h (R.erase w.tt) S (Nat.lor r0 w.s0) sA (f R hR) s (q z) m;simp only [hsuf,↓reduceIte];exact ih hnd'.2 h (R.erase w.tt) S (Nat.lor r0 w.s0) sA
           (f R hR) s (o.mono_left (Finset.erase_subset _ _)) (q z) m
lemma Bg {M target:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List V} (i:(ws.map V.tt).Nodup)
  (m:∀ w ∈ ws,d1 M e lanes w)
  (h:f2 (d3 M) (d8 M) target nu zs (ws.map V.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k) :
  r6 (2^e.length - 1) ws=true:=by
 unfold r6;rw [e5,r4]
 by_cases h0:Nat.beq (b9 false ws) (2^e.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=n5 h;rw [List.toFinset_card_of_nodup i,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=K6 hp i m h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have j:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,f,l⟩ :=
      dL hp zs nu (ws.map V.tt).toFinset h (by rw [List.toFinset_card_of_nodup i,List.length_map,hc,j])
     exact dT ws i m R S 0 0 hR hS f
      (fun r hr=>Or.inr (Or.inr (l r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma Bj {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List V}
  (j:(ws.map V.tt).Nodup)
  (h:f2 (d3 M) (d8 M) target nb.toNat zs (ws.map V.tt).toFinset) (t:zs.length ≤ 1) :
  q4 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=S1 j h;simp [q4,i9,ha]
 | cons z zs =>
  have p:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at t;omega)
  subst p
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,v,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,rest,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z rest={target} at f
    have k:z ∉ rest:=fun hm=>i (hs ▸ Finset.mem_union_right _ hm);have m:rest=∅:=by
     have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem k,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=target:=Finset.singleton_injective (by simpa using f)
    subst l;have hs':(ws.map V.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw [← List.length_map V.tt,← List.toFinset_card_of_nodup j,hs',Finset.card_pair v]
    match ws,o,hs' with
    | [x,y],_,hs' =>
     have e:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have q:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=e ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=e ▸ by simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy;have r:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp j).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [d3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [q4,i9,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [q4,i9,Bool.or_eq_true,Nat.beq_eq,e9];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [q4,i9,Bool.or_eq_true,Nat.beq_eq,e4];right;rw [h1,h2,Nat.or_comm,← he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z rest={target} at f;have k:z ∉ rest:=fun hm=>i (hs ▸ Finset.mem_union_right _ hm);have m:rest=∅:=by
      have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem k,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=target:=Finset.singleton_injective (by simpa using f)
     subst l;have hs':(ws.map V.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=S1 j hs';simp only [d8,Finset.mem_filter,Finset.mem_singleton] at hz;have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
     simp [q4,i9,hx,u]
lemma Hx {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List V}
  (bi:(ws.map V.tt).Nodup) (aq:∀ w ∈ ws,w.tt&&&M=w.tt) (bh:target≠0) (bg:target≠M)
  (h:f2 (d3 M) (d8 M) target nb.toNat zs (ws.map V.tt).toFinset) (hle:zs.length ≤ 2) :
  v5 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha;simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_xor] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length ≤ 1
 . have hr1:=Bj bi h h1
   cases ws with
   | nil=>simp [q4] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [v5,q4] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [q4,i9,Bool.or_eq_true,Nat.beq_eq] at hr1;simp only [v5,g7,i9,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [q4] at hr1
 . have ao:zs.length=2:=by omega
   have hcard_ws:=n5 h;rw [List.toFinset_card_of_nodup bi,List.length_map,ao] at hcard_ws
   match zs,ao with
   | [z1,z2],_ =>
    have bo:∃ isU1 isU2 s1 e7,
      isU1.toNat+isU2.toNat ≤ nb.toNat /\
      m9 (d3 M) (d8 M) isU1 (ws.map V.tt).toFinset z1 s1 /\
      m9 (d3 M) (d8 M) isU2 s1 z2 e7/\e7={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨e7,⟨ap,ai⟩ | ⟨bq,ap,ai⟩⟩⟩ | ⟨br,hs1,⟨e7,⟨ap,ai⟩ | ⟨bq,ap,ai⟩⟩⟩⟩
     . exact ⟨false,false,s1,e7,by simp,hs1,ap,ai⟩
     . exact ⟨false,true,s1,e7,by simp;omega,hs1,ap,ai⟩
     . exact ⟨true,false,s1,e7,by simp;omega,hs1,ap,ai⟩
     . exact ⟨true,true,s1,e7,by cases nb <;> simp at br bq,hs1,ap,ai⟩
    obtain ⟨isU1,isU2,s1,e7,aa,⟨A1,rest1,s,bb,hs0,rfl⟩,⟨A2,rest2,o,ba,hs1,rfl⟩,ai⟩:=bo;have bm:z2 ∉ rest2:=fun hm=>ba (hs1 ▸ Finset.mem_union_right _ hm);have bn:rest2=∅:=by
     have hc:=congrArg Finset.card ai;rw [Finset.card_insert_of_notMem bm,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst bn;have hz2g:z2=target:=Finset.singleton_injective (by simpa using ai)
    subst z2;have hs1':insert z1 rest1=A2:=by simpa using hs1
    have aj:z1 ∉ rest1:=fun hm=>bb (hs0 ▸ Finset.mem_union_right _ hm);have av:ws≠[]:=by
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
      have bp:x.tt=a:=(Finset.mem_singleton.mp (ak ▸ Finset.mem_union_left _ (by simp))).symm
      have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp ah).1;have al:rest1 ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:Finset ℕ):=ak ▸ Finset.mem_union_right _ hu
       simpa [bp] using this
      cases isU2 with
      | false =>
       exfalso;rcases o with ⟨u,v,ab,rfl,m⟩;have an:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 al;have hu:u=z1\/u=a:=by simpa using an (by simp)
       have hv:v=z1\/v=a:=by simpa using an (by simp)
       have l:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
         first | exact absurd rfl ab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hza:=j a (bp ▸ aq x (by simp))
       simp only [d3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m
       rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases m.1 with h | h
         . exact bh (h.trans (e ▸ hza.1))
         . exact bg (h.trans (e ▸ hza.2))
       . rcases m.1 with h | h
         . exact bh (h.trans (Nat.and_comm _ _ ▸ e ▸ hza.1))
         . exact bg (h.trans (Nat.or_comm _ _ ▸ e ▸ hza.2))
      | true =>
       cases nb <;> simp at aa
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp bi).1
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
       simp only [d3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at ah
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
       have a0:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases z with rfl | rfl
        . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left ab.symm
          exact ⟨v,i v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
        . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left ab
          exact ⟨u,i u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,ac⟩:=a0;simp only [d3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m;have am:target=z1&&&w\/target=z1|||w:=by
        rcases ac with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m.1
        . rcases m.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [v5,g7,i9,Bool.or_eq_true,Nat.beq_eq,e9,e4]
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
        simp only [v5,g7,i9,Bool.or_eq_true,Nat.beq_eq,e9,e4,q5]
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
        have be:a=x.tt\/a=y.tt:=i a (Finset.mem_union_left _ (by simp))
        have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp ah).1;have z:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
         simpa using this
        have a0:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases z with rfl | rfl
         . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left ab.symm
           exact ⟨v,i v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left ab
           exact ⟨u,i u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,ac⟩:=a0;simp only [d3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m;have am:target=z1&&&w\/target=z1|||w:=by
         rcases ac with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact m.1
         . rcases m.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [v5,g7,i9,Bool.or_eq_true,Nat.beq_eq,e9,e4,q5]
        rcases be with rfl | rfl <;> rcases hw with rfl | rfl
        . exfalso
          have hza:=j x.tt (aq x (by simp))
          rcases am with h | h
          . exact bh (h.trans (e ▸ hza.1))
          . exact bg (h.trans (e ▸ hza.2))
        . rcases am with h | h
          . right;right;right;right;right;right;left;exact (e ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (e ▸ h).symm
        . rcases am with h | h
          . right;right;right;right;right;right;right;right;left;rw [Nat.and_comm];exact (e ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw [Nat.or_comm];exact (e ▸ h).symm
        . exfalso
          have hza:=j y.tt (aq y (by simp))
          rcases am with h | h
          . exact bh (h.trans (e ▸ hza.1))
          . exact bg (h.trans (e ▸ hza.2))
    | [x,y,w],_,_ =>
     have ar:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp bi;have h2:=List.nodup_cons.mp h1.2;exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have az:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have ag:(A1 ∪ rest1).card=3:=by
      rw [← az,Finset.card_insert_of_notMem (by simp [ar.1,ar.2.1]),
        Finset.card_insert_of_notMem (by simp [ar.2.2]),Finset.card_singleton]
     cases isU1 with
     | true =>
      exfalso;rcases s with ⟨a,rfl,_⟩;have af:rest1.card ≤ 1:=by
       cases isU2
       . rcases o with ⟨u,v,ab,rfl,_⟩
         have bk:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair ab]
         rw [Finset.card_insert_of_notMem aj] at bk;omega
       . rcases o with ⟨u,rfl,_⟩
         have bl:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
         rw [Finset.card_insert_of_notMem aj] at bl;omega
      have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
     | false =>
      rcases s with ⟨a,b,ay,rfl,ah⟩
      cases isU2 with
      | true =>
       exfalso;rcases o with ⟨u,rfl,_⟩;have bl:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
       rw [Finset.card_insert_of_notMem aj] at bl;have hr0:rest1.card=0:=by omega
       have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1;have h2:=Finset.card_insert_le a {b};simp at h2;omega
      | false =>
       rcases o with ⟨u,v,ab,rfl,m⟩
       have af:rest1.card=1:=by
        have bk:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair ab]
        rw [Finset.card_insert_of_notMem aj] at bk;omega
       obtain ⟨c,bc⟩:=Finset.card_eq_one.mp af;subst bc;have l:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
         first | exact absurd rfl ab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have au:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
        rw [az];ext q;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto
       have bf:a≠c:=by
        intro he;subst he
        have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw [this] at ag;have:=Finset.card_insert_le a {b};simp at this;omega
       have bd:b≠c:=by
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
         | exact absurd rfl bf
         | exact absurd rfl bd
         | exact Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
         | exact Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
         | exact Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
       simp only [d3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at ah m;have am:target=z1&&&c\/target=z1|||c:=by
        rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m.1
        . rcases m.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [v5,g7,i9,Bool.or_eq_true,Nat.beq_eq,e9,e4];have bj:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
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
        try (rw [(bj x.tt y.tt w.tt).2.2.1] at h)
        try (rw [(bj x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw [(bj x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw [(bj x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp [← h]
    | _::_::_::_::_,hc,_=>simp only [List.length_cons] at hc;omega
def e1 (ws:List V) (l:ℕ):ℕ:=(ws.map fun w=>c4 w.c l).sum
lemma eF {M:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List V} (h:(ws.map V.tt).Nodup) (i:∀ w ∈ ws,d1 M e lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  e1 ws l ≤ ((ws.map V.tt).toFinset.filter (fun t=>d7 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [e1]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp h;have hwf_w:=i w (by simp)
  have f:∀ x ∈ rest,d1 M e lanes x:=fun x hx=>i x (List.mem_cons_of_mem _ hx);have iht:=ih hnd'.2 f;have ⟨hc1,k⟩:=(u7 hwf_w).2 l hl;simp only [e1,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (rest.map V.tt).toFinset.filter (fun t=>d7 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:d7 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem j];unfold e1 at iht;omega
  . have m:c4 w.c l=0:=by
     by_contra hne;exact hf (k (by omega))
    simp only [hf,m,Nat.zero_add];exact iht
def n0 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List V):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  c4 pz l ≤ 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu ≤ 1 /\
   i3 (d3 M_l) (d8 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,g0 M_l av (w.tt&&&M_l)) /\
   c4 pz l+lb_l+e1 ws l=32+u+k
lemma eR {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k e nu2 pz:ℕ} {ws:List V}
  (h:n0 avM_fn lanes k nu2 pz ws) (hle:e ≤ nu2) :
  n0 avM_fn lanes k e pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,f⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,f⟩
lemma K9 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {j:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (r:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ g2 (d3 p.1) (d8 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List V}
  (aa:(ws.map V.tt).Nodup) (x:∀ w ∈ ws,d1 M j lanes w)
  (i:n0 avM_fn lanes k nu pz ws)
  (z:f2 (d3 M) (d8 M) target nu zs (ws.map V.tt).toFinset) (hle:zs.length ≤ k) :
  pz&&&g4 lanes.length=g4 lanes.length:=by
 rw [x5 lanes.length pz i.1];intro l hl;have s:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨e,o,n,hlb1,a0⟩:=r _ s;obtain ⟨_,u,un,av,y,q,f,heq⟩:=i.2 l hl;have h:∀ t ∈ (ws.map V.tt).toFinset,g0 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact f w hw
 obtain ⟨m,hm_le,v⟩:=Hi e o n zs nu (ws.map V.tt).toFinset av z h;have hb_all:=Ic q v;have hge_lb:(lanes.getD l (0,0)).2 ≤ u+m:=by
  by_contra hlt
  exact a0 (S7 hb_all (by omega) y)
 have hfc:=eF aa x hl;omega
lemma eB {j m i:ℕ} {d:Bool} {e sz ls pz:ℕ} {ws l:List V} {a b:V} :
  ∀ (l1 k:List V) (accCut:ℕ) (f:List V) (c:d6),
   (c ∈ i0 j m i d e sz ls pz ws a b (d2 d a) (d2 d b)
      (Nat.lor accCut (b9 d l1)) (h9 l (l1.reverse++k) f) f false \/
    c ∈ i0 j m i d e sz ls pz ws a b (d2 d a) (d2 d b)
      (Nat.lor accCut (b9 d l1)) (h9 l (l1.reverse++k) f) f true) ->
   c ∈ f7 j m i d e sz ls pz ws a (d2 d a) l (l1++(b::f)) k accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro k accCut f c hc;simp only [List.nil_append,f7,List.mem_append,List.reverse_nil,y1,e4,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro k accCut f c hc;simp only [List.cons_append,f7,List.mem_append];right;apply ih (y::k) (Nat.lor accCut (d2 d y)) f c;simpa [List.reverse_cons,List.append_assoc,i4,e4,Nat.or_assoc] using hc
lemma eC {i k h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List V} {a b:V} :
  ∀ (l0 j:List V) (accCut:ℕ) (l1 e:List V) (c:d6),
   (c ∈ i0 i k h d f sz ls pz ws a b (d2 d a) (d2 d b)
      (Nat.lor (Nat.lor accCut (b9 d l0)) (b9 d l1)) (h9 (l0.reverse++j) l1.reverse e) e false \/
    c ∈ i0 i k h d f sz ls pz ws a b (d2 d a) (d2 d b)
      (Nat.lor (Nat.lor accCut (b9 d l0)) (b9 d l1)) (h9 (l0.reverse++j) l1.reverse e) e true) ->
   c ∈ g5 i k h d f sz ls pz ws (l0++(a::(l1++(b::e)))) j accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro j accCut l1 e c hc;simp only [List.nil_append,g5,List.mem_append,List.reverse_nil,y1,e4,Nat.or_zero] at hc ⊢;left;exact eB l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro j accCut l1 e c hc;simp only [List.cons_append,g5,List.mem_append];right;apply ih (y::j) (Nat.lor accCut (d2 d y)) l1 e c;simpa [List.reverse_cons,List.append_assoc,i4,e4,Nat.or_assoc] using hc
lemma fH {j k h:ℕ} {e sz ls pz:ℕ} {ws:List V} {a:V} :
  ∀ (l0 i:List V) (accCut:ℕ) (f:List V) (c:d6),
   c ∈ t7 j k h e sz ls pz ws a (Nat.lor accCut (b9 false l0)) ((l0.reverse++i).reverse++f) f ->
   c ∈ o1 j k h e sz ls pz ws (l0++(a::f)) i accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro i accCut f c hc;simp only [List.nil_append,o1,List.mem_append,List.reverse_nil,y1,e4,Nat.or_zero] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro i accCut f c hc;simp only [List.cons_append,o1,List.mem_append];right;apply ih (y::i) (Nat.lor accCut y.s0) f c;simpa [List.reverse_cons,List.append_assoc,i4,d2,e4,Nat.or_assoc] using hc
lemma Ig {l1 l2:List V} (hp:l1.Perm l2) (l:ℕ):e1 l1 l=e1 l2 l :=
 (hp.map _).sum_eq
lemma dP {M:ℕ} {avM_fn:ℕ->Finset ℕ} {ai:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List V} {a b nw:V} (j:Bool)
  (i:d1 M ai lanes a) (m:d1 M ai lanes b)
  (p:nw.tt=if j then a.tt|||b.tt else a.tt&&&b.tt)
  (ac:nw.c=(if j then a.a&&&b.a else a.a|||b.a)|||(if j then a.b|||b.b else a.b&&&b.b))
  (am:nw.tt ∈ d3 M a.tt b.tt)
  (s:ws.Perm (a::b::r))
  (ae:n0 avM_fn lanes (k+1) nu pz ws)
  (aj:∀ l < lanes.length,32 ≤ c4 pz l)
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
  n0 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,c4 pz0 l ≤ 62 /\
   c4 pz0 l+c4 nw.c l=c4 pz l+c4 (a.c&&&b.c) l):=by
 have hac_bl:=u7 i;have hbc_bl:=u7 m;have ag:a.c&&&b.c < 64^lanes.length:=K3 hac_bl.1;have al:nw.c < 64^lanes.length:=by
  rw [ac];cases j <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact A3 (A3 i.ha.1 m.ha.1) (K3 i.hb.1)
  . exact A3 (K3 i.ha.1) (A3 i.hb.1 m.hb.1)
 have t:∀ l < lanes.length,c4 nw.c l ≤ 1:=by
  intro l hl;rw [ac];have h1:=(i.ha.2 l hl).1;have h2:=(i.hb.2 l hl).1;have h3:=(m.ha.2 l hl).1;have h4:=(m.hb.2 l hl).1
  cases j <;> simp only [↓reduceIte,Bool.false_eq_true,x7,L4]
  . exact fN h1 h2 h3 h4
  . exact fP h1 h2 h3 h4
 have ad:∀ l < lanes.length,c4 (a.c&&&b.c) l ≤ 1:=by
  intro l hl;rw [x7];have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1;exact (Bu h1 h2).1
 have hadd:=Hm lanes.length pz (a.c&&&b.c) ae.1 ag (fun l hl=>by
  have:=(ae.2 l hl).1;have:=ad l hl;omega)
 have hsub0:=j7 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 al (fun l hl=>by
  rw [hadd.2 l hl];have:=aj l hl;have:=t l hl;omega)
 have hcl:=dZ i m j;have e:∀ l < lanes.length,c4 ((pz+(a.c&&&b.c)) - nw.c) l ≤ 62 /\
   31 ≤ c4 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c4 ((pz+(a.c&&&b.c)) - nw.c) l+c4 nw.c l=c4 pz l+c4 (a.c&&&b.c) l:=by
  intro l hl;rw [hsub0.2 l hl,hadd.2 l hl];have h62:=(ae.2 l hl).1;have h32:=aj l hl;have hcz:=t l hl;have hle_cz:c4 (a.c&&&b.c) l ≤ c4 nw.c l:=by rw [ac];exact hcl l hl
  omega
 have h:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu ≤ 1 /\
    i3 (d3 M_l) (d8 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),g0 M_l av' (w.tt&&&M_l)) /\
    c4 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+e1 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,v,ab,f,ah⟩:=ae.2 l hl;have o:a ∈ ws:=s.mem_iff.mpr (by simp)
  have n:b ∈ ws:=s.mem_iff.mpr (by simp)
  have aa:∀ x ∈ r,x ∈ ws:=fun x hx=>s.mem_iff.mpr (by simp [hx])
  have hsum_ws:e1 ws l=c4 a.c l+c4 b.c l+e1 r l:=by
   rw [Ig s l];simp only [e1,List.map_cons,List.sum_cons];omega
  have hsum_nwr:e1 (nw::r) l=c4 nw.c l+e1 r l:=by
   simp only [e1,List.map_cons,List.sum_cons]
  have ⟨_,_,af⟩:=e l hl;have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases q:c4 a.c l=0/\c4 b.c l=0
  . rcases Ht av (f a o) (f b n) am with a0 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,v,Hp ab,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | ao | an | aq
        . exact a0
        . rw [ao];exact f a o
        . rw [an];exact f b n
        . exact f w (aa w aq)
      . have au:c4 (a.c&&&b.c) l=0:=by rw [x7,q.1,q.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,v,Hr ab ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | ao | an | aq
        . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        . rw [ao];rcases f a o with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rw [an];rcases f b n with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rcases f w (aa w aq) with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . have au:c4 (a.c&&&b.c) l=0:=by rw [x7,q.1,q.2];rfl
        omega
  . have ar:c4 a.c l=1\/c4 b.c l=1:=by omega
    have a0:g0 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases ar with hca | hcb
     . rcases (p9 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [p];cases j <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [n8,h0];left;simp
         . rw [o8,h0,Nat.zero_or];exact f b n
       . rw [p];cases j <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [n8,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact f b n
         . rw [o8,h1,Nat.or_comm,x8 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (p9 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [p];cases j <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [n8,h0];left;simp
         . rw [o8,h0,Nat.or_zero];exact f a o
       . rw [p];cases j <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [n8,h1,Nat.and_assoc,Nat.and_self];exact f a o
         . rw [o8,h1,x8 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,v,ab,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | ao | an | aq
      . exact a0
      . rw [ao];exact f a o
      . rw [an];exact f b n
      . exact f w (aa w aq)
    . have hrel:=(fM hca1 hcb1).2 ar
      rw [x7] at af;omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases z <;> cases y
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=j7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hcb:=(hbc_bl.2 l hl).1;rw [hsb.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have ap:e1 (nw::b::r) l=c4 b.c l+e1 (nw::r) l:=by
    simp only [e1,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ap];omega
 . have hsa:=j7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hca:=(hac_bl.2 l hl).1;rw [hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have ap:e1 (nw::a::r) l=c4 a.c l+e1 (nw::r) l:=by
    simp only [e1,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ap];omega
 . have hsa:=j7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=j7 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1;rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have ap:e1 (nw::a::b::r) l=c4 a.c l+c4 b.c l+e1 (nw::r) l:=by
    simp only [e1,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ap];omega
lemma dU {M:ℕ} {avM_fn:ℕ->Finset ℕ} {ab:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (t:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List V} {a nw:V}
  (ac:d1 M ab lanes a)
  (y:nw.tt=M^^^a.tt) (ad:nw.c=a.c)
  (v:nw.tt ∈ d8 M a.tt)
  (s:ws.Perm (a::r))
  (j:n0 avM_fn lanes (k+1) 1 pz ws)
  (h:∀ l < lanes.length,32 ≤ c4 pz l)
  (m:Bool) :
  let pz0:=pz - a.c
  let pz':=if m then pz0 - a.c else pz0
  let cws:=if m then nw::a::r else nw::r
  n0 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,c4 pz0 l ≤ 62/\c4 pz0 l=c4 pz l - c4 a.c l):=by
 have hac_bl:=u7 ac;have hsub0:=j7 lanes.length pz a.c j.1 hac_bl.1 (fun l hl=>by
  have:=h l hl;have:=(hac_bl.2 l hl).1;omega)
 have f:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 ≤ 1 /\
    i3 (d3 M_l) (d8 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),g0 M_l av' (w.tt&&&M_l)) /\
    c4 (pz - a.c) l+lb_l+e1 (nw::r) l=32+u'+k:=by
  intro l hl;have aa:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,ae,q,e,af⟩:=j.2 l hl;have i:a ∈ ws:=s.mem_iff.mpr (by simp)
  have o:∀ x ∈ r,x ∈ ws:=fun x hx=>s.mem_iff.mpr (by simp [hx])
  have hsum_ws:e1 ws l=c4 a.c l+e1 r l:=by
   rw [Ig s l];simp only [e1,List.map_cons,List.sum_cons]
  have hsum_nwr:e1 (nw::r) l=c4 a.c l+e1 r l:=by
   simp only [e1,List.map_cons,List.sum_cons,ad]
  have hca1:=(hac_bl.2 l hl).1;have h32:=h l hl;rw [hsub0.2 l hl]
  by_cases hca0:c4 a.c l=0
  . rcases Hu (t _ aa) av (e a i) v with n | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Hp q,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | z | a0
      . exact n
      . rw [z];exact e a i
      . exact e w (o w a0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Hs q ha' hz',?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | z | a0
      . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      . rw [z];rcases e a i with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . rcases e w (o w a0) with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
  . have hca1':c4 a.c l=1:=by omega
    have n:g0 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [y,L2 (t _ aa)]
     rcases (p9 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,q,?_,by omega⟩
    intro w hw;simp only [List.mem_cons] at hw
    rcases hw with rfl | z | a0
    . exact n
    . rw [z];exact e a i
    . exact e w (o w a0)
 refine ⟨?_,hsub0.1,fun l hl=>⟨by rw [hsub0.2 l hl];have:=(j.2 l hl).1;omega,hsub0.2 l hl⟩⟩
 cases m <;> simp only [↓reduceIte,Bool.false_eq_true]
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=f l hl;exact ⟨by rw [hsub0.2 l hl];have:=(j.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsa:=j7 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=h l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=f l hl;have h62:=(j.2 l hl).1;have h32:=h l hl;have hca:=(hac_bl.2 l hl).1;rw [hsa.2 l hl,hsub0.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:e1 (nw::a::r) l=c4 a.c l+e1 (nw::r) l:=by
    simp only [e1,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq';omega
lemma gQ {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (ba:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ g2 (d3 p.1) (d8 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List V}
  (ck:(ws.map V.tt).Nodup) (ch:∀ w ∈ ws,d1 M e lanes w)
  (ca:n0 avM_fn lanes (k+3) nb.toNat pz ws)
  (bb:i5 (d3 M) (d8 M) target nb.toNat ls zs (ws.map V.tt).toFinset)
  (bz:zs.length ≤ k+3) (dn:ws.map V.tt≠[target]) :
  ∃ (c:d6) (nb':Bool),
   (if !nb||Nat.beq ws.length (k+4) then
     b9 false ws=2^e.length - 1/\nb'=false /\
     c ∈ g5 M (2^e.length - 1) (g4 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ g5 M (2^e.length - 1) (g4 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ o1 M (2^e.length - 1) (g4 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length ≤ k+2 /\
    (c.ws.map V.tt).Nodup/\(∀ w ∈ c.ws,d1 M e lanes w) /\
    n0 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    i5 (d3 M) (d8 M) target nb'.toNat c.ls zs' (c.ws.map V.tt).toFinset:=by
 have htr:=k4 bb
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=S1 ck bb;exact absurd (by simp [hx]) dn
 | cons z zs' =>
  let m60:=2^e.length - 1
  let gd:=g4 lanes.length
  have bh:∀ l < lanes.length,32 ≤ c4 pz l :=
   (x5 lanes.length pz ca.1).mp (K9 ba ck ch ca htr bz)
  have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at bz;omega
  have aj:∀ (cy:ℕ) (rest:Finset ℕ) (htl_tr:f2 (d3 M) (d8 M) target cy zs' (insert z rest))
    (cb cc:Bool) (dh cpz:ℕ) (cws:List V),
    (cws.map V.tt).Nodup->(∀ w ∈ cws,d1 M e lanes w) ->
    (cws.map V.tt).toFinset=insert z rest ->
    (cb=true->cws.length=k+3)->(cc=true->cws.length=k+2) ->
    ⟨dh,cpz,cws⟩ ∈ r7 m60 cb cc dh cpz cws:=by
   intro cy rest htl_tr cb cc dh cpz cws bx q av hT hS;unfold r7;cases cb
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases cc
     . simp
     . have hd:=Bg hp bx q (av ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=K6 hp bx q (av ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases bb with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,cx,rfl,hz⟩,bd,b1,hs,rfl⟩,a0⟩ |
            ⟨dk,⟨A,rest,⟨a_tt,rfl,hz⟩,bd,b1,hs,rfl⟩,a0⟩⟩
  . have htl_tr:=k4 a0
    have bo:z ∉ rest:=fun hm=>b1 (hs ▸ Finset.mem_union_right _ hm);have htr_card:=n5 htl_tr;rw [Finset.card_insert_of_notMem bo] at htr_card;have bf:a_tt ∈ ws.map V.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have cw:b_tt ∈ ws.map V.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,bt,rfl⟩:=List.mem_map.mp bf;obtain ⟨wb,bs,rfl⟩:=List.mem_map.mp cw;have cz:wa≠wb:=fun he=>cx (congrArg V.tt he);have go:∀ {d:Bool} {nu_out:ℕ} {a b:V} {l0 l1 post:List V},
      nu_out ≤ nb.toNat ->
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map V.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ d3 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      i5 (d3 M) (d8 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List V,(cws.map V.tt).Nodup->(∀ w ∈ cws,d1 M e lanes w) ->
       (cws.map V.tt).toFinset=insert z rest->b9 d cws=m60) ->
      ∃ c ∈ g5 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length ≤ k+2 /\
        (c.ws.map V.tt).Nodup/\(∀ w ∈ c.ws,d1 M e lanes w) /\
        n0 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        i5 (d3 M) (d8 M) target nu_out c.ls zs' (c.ws.map V.tt).toFinset:=by
     intro d nu_out a b l0 l1 post cu bk cn hz' ce al cv;have htl_tr_out:=k4 al
     let r:=l0++l1++post
     have t:ws.Perm (a::b::r):=by
      rw [bk];have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle;have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have am:((a::b::r).map V.tt).Nodup:=(t.map V.tt).nodup_iff.mp ck;have ay:a.tt ∉ r.map V.tt:=fun hm=>(List.nodup_cons.mp am).1 (List.mem_cons_of_mem _ hm);have br:b.tt ∉ r.map V.tt:=(List.nodup_cons.mp (List.nodup_cons.mp am).2).1
     have ap:(r.map V.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp am).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp am).1 (by simp [he])
     have cr:ws.length=r.length+2:=by simpa using t.length_eq
     have ab:d1 M e lanes a:=ch a (t.mem_iff.mpr (by simp))
     have aw:d1 M e lanes b:=ch b (t.mem_iff.mpr (by simp))
     have ao:∀ w ∈ r,d1 M e lanes w:=fun w hw=>ch w (t.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz';have cl:g6 M z ws=true :=
      Ie hz_props.2.1 hz_props.2.2 (fun hm=>b1 (List.mem_toFinset.mpr hm))
     have ct:g1 ls a.tt b.tt z=true:=A6 ls a.tt b.tt z ce;have db:∃ isOr:Bool,z=if isOr then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz_props
      rcases hz_props.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨isOr,ah⟩:=db
     let zlo:=if isOr then a.lo|||b.lo else a.lo&&&b.lo
     let zhi:=if isOr then a.hi|||b.hi else a.hi&&&b.hi
     let zs1:=zlo^^^zhi
     let zs0:=zlo&&&zs1
     let za:=if isOr then a.a&&&b.a else a.a|||b.a
     let zb:=if isOr then a.b|||b.b else a.b&&&b.b
     let zc:=za|||zb
     let nw:V:=⟨z,zlo,zhi,zs0,zs1,za,zb,zc⟩
     have ae:d1 M e lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at ah zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst ah;exact iM ab aw
      . subst ah;exact jS ab aw
     have ai:∀ v,v ∈ r.map V.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v;have bq:(ws.map V.tt).toFinset=insert a.tt (insert b.tt (r.map V.tt).toFinset):=by
       ext x;simp [(t.map V.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map V.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
       rw [← bq,← cn]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he;constructor
      . intro hv
        have h1:v≠a.tt:=fun h=>ay (h ▸ hv);have h2:v≠b.tt:=fun h=>br (h ▸ hv)
        rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (Or.inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let f:Bool:=decide (a.tt ∈ rest)
     let ag:Bool:=decide (b.tt ∈ rest)
     let pz0:=(pz+(a.c&&&b.c)) - nw.c
     have hli:=dP (nw:=nw) isOr ab aw ah rfl hz' t (eR ca cu) bh f ag;have hstep_inv:=hli.1;have hpz0_lt:=hli.2.1;have bn:∃ cws cpz,
       cws=(match f,ag with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match f,ag with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map V.tt).Nodup/\(∀ w ∈ cws,d1 M e lanes w) /\
       (cws.map V.tt).toFinset=insert z rest/\cws.length ≤ k+3:=by
      have an:z ∉ r.map V.tt:=fun hm=>bo (ai z |>.mp hm).1;have bg:z≠a.tt:=fun he=>b1 (cn ▸ by simp [he])
      have ci:z≠b.tt:=fun he=>b1 (cn ▸ by simp [he])
      cases hka:f <;> cases hkb:ag
      . have ha':a.tt ∉ rest:=by simpa [f] using hka
        have hb':b.tt ∉ rest:=by simpa [ag] using hkb
        have n:((nw::r).map V.tt).Nodup:=List.nodup_cons.mpr ⟨an,ap⟩;have ad:((nw::r).map V.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ai,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have m:(nw::r).length ≤ k+3:=by
         rw [← List.length_map V.tt,← List.toFinset_card_of_nodup n,ad,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::r,pz0,rfl,rfl,n,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact ae;exact ao w hw,ad,m⟩
      . have ha':a.tt ∉ rest:=by simpa [f] using hka
        have hb':b.tt ∈ rest:=by simpa [ag] using hkb
        have n:((nw::b::r).map V.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,ci,an],List.nodup_cons.mpr ⟨br,ap⟩⟩
        have ad:((nw::b::r).map V.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ai,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have m:(nw::b::r).length ≤ k+3:=by
         rw [← List.length_map V.tt,← List.toFinset_card_of_nodup n,ad,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,n,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact ae;rcases List.mem_cons.mp hw with rfl | hw;exact aw;exact ao w hw,ad,m⟩
      . have ha':a.tt ∈ rest:=by simpa [f] using hka
        have hb':b.tt ∉ rest:=by simpa [ag] using hkb
        have n:((nw::a::r).map V.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,bg,an],List.nodup_cons.mpr ⟨ay,ap⟩⟩
        have ad:((nw::a::r).map V.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ai,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have m:(nw::a::r).length ≤ k+3:=by
         rw [← List.length_map V.tt,← List.toFinset_card_of_nodup n,ad,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,n,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact ae;rcases List.mem_cons.mp hw with rfl | hw;exact ab;exact ao w hw,ad,m⟩
      . have ha':a.tt ∈ rest:=by simpa [f] using hka
        have hb':b.tt ∈ rest:=by simpa [ag] using hkb
        have n:((nw::a::b::r).map V.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,bg,ci,an],List.nodup_cons.mpr ⟨by simp [hab',ay],List.nodup_cons.mpr ⟨br,ap⟩⟩⟩
        have ad:((nw::a::b::r).map V.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ai,nw]
         constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . by_cases h2:v=b.tt
             . exact Or.inr (Or.inr (Or.inl h2))
             . exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
        have m:(nw::a::b::r).length ≤ k+3:=by
         rw [← List.length_map V.tt,← List.toFinset_card_of_nodup n,ad,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,n,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact ae;rcases List.mem_cons.mp hw with rfl | hw;exact ab;rcases List.mem_cons.mp hw with rfl | hw;exact aw;exact ao w hw,ad,m⟩
     obtain ⟨cws,cpz,af,aa,bx,q,av,m⟩:=bn;have hstep_inv':n0 avM_fn lanes (k+2) nu_out cpz cws:=by rw [af,aa];exact hstep_inv
     have o:cpz&&&gd=gd:=K9 ba bx q hstep_inv' (av ▸ htl_tr_out) hle';have b0:pz0&&&gd=gd:=by
      rw [x5 lanes.length pz0 hpz0_lt];intro l hl;have h32c:=(x5 lanes.length cpz hstep_inv'.1).mp o l hl;have hsub_le:c4 cpz l ≤ c4 pz0 l:=by
       rw [aa];have hac_bl:=u7 ab;have hbc_bl:=u7 aw;have df:∀ j < lanes.length,31 ≤ c4 pz0 j:=by
        intro j hj;have hq:c4 pz0 j+c4 nw.c j=c4 pz j+c4 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=bh j hj
        have:=(u7 ae).2 j hj |>.1
        omega
       cases f <;> cases ag
       . exact le_refl _
       . rw [(j7 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=df j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(j7 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=df j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=j7 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=df j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=j7 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=df j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have cp:b9 d cws=m60:=cv cws bx q av;have ak:Nat.lor (Nat.lor (Nat.lor 0 (b9 d l0)) (b9 d l1)) (b9 d post)=b9 d r:=by
      simp [r,A4,Nat.or_assoc]
     have da:⟨z,cpz,cws⟩ ∈ i0 M m60 gd d (k+3) ws.length ls pz ws a b (d2 d a) (d2 d b)
       (Nat.lor (Nat.lor 0 (b9 d l0)) (b9 d l1)) r post isOr:=by
      unfold i0;have hpor':g1 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at ah ⊢ <;> simpa [e9,e4,← ah] using ct
      have hfr':g6 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at ah ⊢ <;> simpa [e9,e4,← ah] using cl
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr'];have bm:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr b0;have ar:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b9 d l0)) (b9 d l1)) (b9 d post)) (if d then zs1 else zs0) =
        d2 d nw|||b9 d r:=by
       rw [ak,e4,Nat.or_comm];cases d <;> rfl
      have be:(⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
        if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
        if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
        Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
        Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
        if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
        if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
        Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩:V)=nw:=by
       cases isOr <;> simp [nw,ah,zlo,zhi,zs1,zs0,za,zb,zc,e9,e4,q5]
      have dc:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       cases isOr <;> simp [ah]
      have cd:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))=pz0:=by
       cases isOr <;> rfl
      simp only [cd,bm,Bool.not_true,Bool.false_eq_true,↓reduceIte];have bw:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b9 d l0)) (b9 d l1)) (b9 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        d2 d nw|||b9 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,e9,e4,q5] using ar
      rw [be,dc,bw];simp only [List.mem_append]
      cases hka:f <;> cases hkb:ag <;> simp only [hka,hkb] at af aa
      . subst af;subst aa
        left;left;left;have ac:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k+3;simp at m;omega)
        have y:Nat.beq (d2 d nw|||b9 d r) m60=true:=by simpa [Nat.beq_eq,i4] using cp
        simp only [ac,y,Bool.and_self,↓reduceIte];exact aj nu_out rest htl_tr_out false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) bx q av (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst af;subst aa
        left;right;have ac:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at m;omega)
        have aq:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr o;have y:Nat.beq (Nat.lor (d2 d nw|||b9 d r) (d2 d b)) m60=true:=by
         rw [Nat.beq_eq,e4,← cp,i4,i4];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d2 d nw).testBit i <;> cases (b9 d r).testBit i <;> cases (d2 d b).testBit i <;> rfl
        simp only [ac,aq,y,Bool.and_self,↓reduceIte];exact aj nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) bx q av
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst af;subst aa
        left;left;right;have ac:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at m;omega)
        have aq:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr o;have y:Nat.beq (Nat.lor (d2 d nw|||b9 d r) (d2 d a)) m60=true:=by
         rw [Nat.beq_eq,e4,← cp,i4,i4];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (d2 d nw).testBit i <;> cases (b9 d r).testBit i <;> cases (d2 d a).testBit i <;> rfl
        simp only [ac,aq,y,Bool.and_self,↓reduceIte];exact aj nu_out rest htl_tr_out (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) bx q av
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst af;subst aa
        right;have ac:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at m;omega)
        have aq:Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr o;simp only [ac,aq,Bool.and_self,↓reduceIte]
        exact aj nu_out rest htl_tr_out (d&&Nat.beq (Nat.succ ws.length) (k+3)) (d&&Nat.beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) bx q av
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
     have bv:⟨z,cpz,cws⟩ ∈ g5 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have cm:⟨z,cpz,cws⟩ ∈ g5 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply eC l0 [] 0 l1 post ⟨z,cpz,cws⟩;have di:h9 (l0.reverse++[]) l1.reverse post=r:=by simp [h9,r]
       rw [di]
       cases isOr
       . exact Or.inl da
       . exact Or.inr da
      rwa [← bk] at cm
     exact ⟨⟨z,cpz,cws⟩,bv,zs',hle',bx,q,hstep_inv',av ▸ al⟩
    have az:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases bd with h0 | hm | dg
     . exact Or.inl h0
     . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
       rcases hm with h | h
       . exact Or.inr (Or.inl h)
       . exact Or.inr (Or.inr (Or.inl h))
     . exact Or.inr (Or.inr (Or.inr dg))
    by_cases ax:(!nb||Nat.beq ws.length (k+4))=true
    . have bj:b9 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp ax with co | bc
       . cases nb with
         | false=>exact Bi hp ch htr
         | true=>simp at co
       . exact K6 hp ck ch htr bz (Nat.beq_eq.mp bc)
      have u:i5 (d3 M) (d8 M) target 0 z zs' (insert z rest):=by
       rcases Bool.or_eq_true_iff.mp ax with co | bc
       . cases nb with
         | false=>simpa using a0
         | true=>simp at co
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp bc
         have hwr:ws.length ≤ rest.card+2:=by
          rw [← List.length_map V.tt,← List.toFinset_card_of_nodup ck,hs];have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest;have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have dd:(insert z rest).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem bo];omega
         exact dW a0 dd
      have au:∀ (cws:List V),(cws.map V.tt).Nodup->(∀ w ∈ cws,d1 M e lanes w) ->
        (cws.map V.tt).toFinset=insert z rest->b9 false cws=m60:=fun cws _ q av =>
       Bi hp q (av ▸ k4 u)
      obtain ⟨l0,l1,post,bk | bk⟩:=It bt bs cz
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) bk hs hz az u au
        exact ⟨c,false,by simp [ax,bj,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) bk (by rw [hs,Finset.pair_comm]) (Ir M wa.tt wb.tt ▸ hz) (by tauto) u au
        exact ⟨c,false,by simp [ax,bj,hc,m60,gd],rest_ex⟩
    . have dl:nb=true:=by
       cases nb with
       | false=>simp at ax
       | true=>rfl
      subst dl;have bi:Nat.beq ws.length (k+4)=false:=by
       cases hb:Nat.beq ws.length (k+4)
       . rfl
       . exfalso;exact ax (by simp [hb])
      obtain ⟨l0,l1,post,bk | bk⟩:=It bt bs cz
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) bk hs hz az a0 (fun _ _ q av=>E5 hp q (av ▸ htl_tr))
        exact ⟨c,true,by simp [bi,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) bk (by rw [hs,Finset.pair_comm]) (Ir M wa.tt wb.tt ▸ hz) (by tauto) a0 (fun _ _ q av=>E5 hp q (av ▸ htl_tr))
        exact ⟨c,true,by simp [bi,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at dk
    | true =>
     have u:i5 (d3 M) (d8 M) target 0 z zs' (insert z rest):=by simpa using a0
     have htl_tr0:=k4 u;have bo:z ∉ rest:=fun hm=>b1 (hs ▸ Finset.mem_union_right _ hm);have htr_card:=n5 htl_tr0;rw [Finset.card_insert_of_notMem bo] at htr_card
     have bf:a_tt ∈ ws.map V.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,cj,rfl⟩:=List.mem_map.mp bf;have hz_props:=Finset.mem_filter.mp hz;have bl:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1;have cq:ws.length ≤ k+3:=by
      rw [← List.length_map V.tt,← List.toFinset_card_of_nodup ck,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have cl:g6 M z ws=true :=
      Ie hz_props.2.1 hz_props.2.2 (fun hm=>b1 (List.mem_toFinset.mpr hm))
     have cs:p3 ls a.tt z=true:=hV ls a.tt z (by
      rcases bd with h0 | hm | dg
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr dg))
     obtain ⟨l0,post,bk⟩:=List.append_of_mem cj
     let r:=l0++post
     have t:ws.Perm (a::r):=by rw [bk];exact List.perm_middle
     have bu:((a::r).map V.tt).Nodup:=(t.map V.tt).nodup_iff.mp ck;have ay:a.tt ∉ r.map V.tt:=(List.nodup_cons.mp bu).1;have ap:(r.map V.tt).Nodup:=(List.nodup_cons.mp bu).2;have cr:ws.length=r.length+1:=by simpa using t.length_eq
     have ab:d1 M e lanes a:=ch a cj;have ao:∀ w ∈ r,d1 M e lanes w:=fun w hw=>ch w (t.mem_iff.mpr (by simp [hw]))
     let nw:V:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
     have ae:d1 M e lanes nw:=by
      subst bl;exact iN (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(ba p h).1) ab
     have ai:∀ v,v ∈ r.map V.tt<->v ∈ rest/\v≠a.tt:=by
      intro v;have bq:(ws.map V.tt).toFinset=insert a.tt (r.map V.tt).toFinset:=by
       ext x;simp [(t.map V.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map V.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← bq,← hs]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he;constructor
      . intro hv;have de:v≠a.tt:=fun h=>ay (h ▸ hv)
        rcases he.mp (Or.inr hv) with h1 | hr
        . exact absurd h1 de
        . exact ⟨hr,de⟩
      . rintro ⟨hv,de⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        . exact absurd h1 de
        . exact hr
     let f:Bool:=decide (a.tt ∈ rest)
     have hli:=dU (nw:=nw) (fun p h=>(ba p h).1) ab bl rfl hz t ca bh f;have hstep_inv:=hli.1;have hpz0_lt:=hli.2.1;have an:z ∉ r.map V.tt:=fun hm=>bo (ai z |>.mp hm).1;have bg:z≠a.tt:=fun he=>b1 (hs ▸ by simp [he])
     let cws:=if f then nw::a::r else nw::r
     let cpz:=if f then (pz - a.c) - a.c else pz - a.c
     have n:(cws.map V.tt).Nodup:=by
      cases hka:f <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . exact List.nodup_cons.mpr ⟨an,ap⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,bg,an],List.nodup_cons.mpr ⟨ay,ap⟩⟩
     have q:∀ w ∈ cws,d1 M e lanes w:=by
      cases hka:f <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact ae;exact ao w hw
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact ae;rcases List.mem_cons.mp hw with rfl | hw;exact ab;exact ao w hw
     have av:(cws.map V.tt).toFinset=insert z rest:=by
      cases hka:f <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
      . have ha':a.tt ∉ rest:=by simpa [f] using hka
        ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ai,nw]
        constructor
        . rintro (rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr hv
        . rintro (rfl | hv);exact Or.inl rfl;exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ rest:=by simpa [f] using hka
        ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ai,nw]
        constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
        . rintro (rfl | hv);exact Or.inl rfl
          by_cases h1:v=a.tt
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr ⟨hv,h1⟩)
     have m:cws.length ≤ k+3:=by
      rw [← List.length_map V.tt,← List.toFinset_card_of_nodup n,av,Finset.card_insert_of_notMem bo];omega
     have o:cpz&&&gd=gd:=K9 ba n q hstep_inv (av ▸ htl_tr0) hle';have b0:(pz - a.c)&&&gd=gd:=by
      rw [x5 lanes.length (pz - a.c) hpz0_lt];intro l hl;have h32c:=(x5 lanes.length cpz hstep_inv.1).mp o l hl
      cases hka:f <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=u7 ab
        have hsa:=j7 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=bh j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have bp:b9 false cws=m60:=Bi hp q (av ▸ htl_tr0);have ak:Nat.lor (Nat.lor 0 (b9 false l0)) (b9 false post)=b9 false r:=by
      simp [r,A4]
     have dm:⟨z,cpz,cws⟩ ∈ t7 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (b9 false l0)) r post:=by
      unfold t7;have hpor':p3 ls a.tt (Nat.xor M a.tt)=true:=by simpa [q5,← bl] using cs
      have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr b0;have hfr':g6 M (Nat.xor M a.tt) ws=true:=by simpa [q5,← bl] using cl
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append];have be:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,
        a.b,a.a,a.c⟩:V)=nw:=by
       simp [nw,bl,e9,q5]
      have ar:Nat.lor (Nat.lor (Nat.lor 0 (b9 false l0)) (b9 false post)) (Nat.land a.hi a.s1) =
        d2 false nw|||b9 false r:=by
       rw [ak,e4,Nat.or_comm];rfl
      rw [be,ar,show Nat.xor M a.tt=z from bl.symm]
      cases hka:f <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at n q av m o bp ⊢
      . left
        have ac:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr cq;have y:Nat.beq (d2 false nw|||b9 false r) m60=true:=by simpa [Nat.beq_eq,i4] using bp
        simp [ac,y]
      . right
        have ac:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at m;omega)
        have aq:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr o;have y:Nat.beq (Nat.lor (d2 false nw|||b9 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,e4,← bp,i4,i4];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor];change ((d2 false nw).testBit i||(b9 false r).testBit i||(d2 false a).testBit i) =
             ((d2 false nw).testBit i||((d2 false a).testBit i||(b9 false r).testBit i))
         cases (d2 false nw).testBit i <;> cases (b9 false r).testBit i <;> cases (d2 false a).testBit i <;> rfl
        simp only [ac,aq,y,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have cg:⟨z,cpz,cws⟩ ∈ o1 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have cm:⟨z,cpz,cws⟩ ∈ o1 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply fH l0 [] 0 post ⟨z,cpz,cws⟩;simpa [r] using dm
      rwa [← bk] at cm
     have cf:Nat.beq ws.length (k+4)=false:=by
      cases hb:Nat.beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [cf,cg,m60,gd],zs',hle',n,q,hstep_inv,av ▸ u⟩
theorem Ia {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {f:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (a0:target≠0) (z:target≠M)
  (hp:∀ pq ∈ f,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ g2 (d3 p.1) (d8 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List V),
   (ws.map V.tt).Nodup->(∀ w ∈ ws,d1 M f lanes w) ->
   n0 avM_fn lanes k nb.toNat pz ws ->
   i5 (d3 M) (d8 M) target nb.toNat ls zs (ws.map V.tt).toFinset ->
   zs.length ≤ k ->
   g3 M target (M^^^target) (2^f.length - 1) (g4 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws l _ _ e h;have aa:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst aa;obtain ⟨x,rfl,hx⟩:=S1 l e
  cases nb <;> simp [g3,o9,In,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws l _ _ e h
   cases nb
   . unfold g3 o9;simp only [Bool.false_eq_true,↓reduceIte];exact Bj l (k4 e) h
   . unfold g3 o9;simp only [↓reduceIte];exact Bj l (k4 e) h
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws l t _ e h
    cases nb
    . unfold g3 o9;simp only [Bool.false_eq_true,↓reduceIte];exact Hx l (fun w hw=>(t w hw).sub) a0 z (k4 e) h
    . unfold g3 o9;simp only [↓reduceIte];exact Hx l (fun w hw=>(t w hw).sub) a0 z (k4 e) h
   | succ k =>
    intro nb ls pz zs ws l t y e h;apply fJ M target (M^^^target) (2^f.length - 1) (g4 lanes.length) k nb ⟨ls,pz,ws⟩;rw [Bool.or_eq_true]
    by_cases hg:ws.map V.tt=[target]
    . left;simp [In,hg]
    . right
      obtain ⟨c,nb',m,zs',hle',u,q,j,i⟩:=gQ hp s l t y e h hg;unfold i7;simp only [jP]
      by_cases o:(!nb||Nat.beq ws.length (k+4))=true
      . simp only [o,↓reduceIte] at m ⊢
        obtain ⟨n,rfl,v⟩:=m;have r:Nat.beq (b9 false ws) (2^f.length - 1)=true:=Nat.beq_eq.mpr n;simp only [r,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true];exact ⟨c,v,ih false c.ls c.pz zs' c.ws u q j i hle'⟩
      . simp only [o,Bool.false_eq_true,↓reduceIte,List.any_append,List.any_map,Function.comp_def,Bool.or_eq_true,List.any_eq_true] at m ⊢
        rcases m with ⟨rfl,v⟩ | ⟨rfl,ab⟩
        . left;exact ⟨c,v,ih true c.ls c.pz zs' c.ws u q j i hle'⟩
        . right;exact ⟨c,ab,ih false c.ls c.pz zs' c.ws u q j i hle'⟩
def v2 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*v2 tt rest
def v3 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*v3 tt rest
lemma eK (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  L9 (v2 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [v2],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold v2;have e:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n7];simp only [List.getD_cons_zero];have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*v2 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [Nat.beq_eq,e9] using he
    | succ l =>
     rw [n6];have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*v2 tt rest)/64 =
       v2 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma eL (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  L9 (v3 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [v3],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold v3;have e:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n7];simp only [List.getD_cons_zero];have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*v3 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [Nat.beq_eq,e9] using he
    | succ l =>
     rw [n6];have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*v3 tt rest)/64 =
       v3 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma L6 {M:ℕ} {f:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List V} (k:∀ w ∈ ws,d1 M f lanes w) (h:ws.length ≤ 63) :
  d5 ws < 64^lanes.length /\
  ∀ l < lanes.length,c4 (d5 ws) l=e1 ws l/\e1 ws l ≤ ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [d5,e1,T0],by simp [e1]⟩⟩
 | cons w rest ih =>
  have hwf_w:=k w (by simp)
  have i:∀ x ∈ rest,d1 M f lanes x:=fun x hx=>k x (List.mem_cons_of_mem _ hx);have ⟨j,e⟩:=ih i (by simp only [List.length_cons] at h;omega)
  have hc_bl:=u7 hwf_w;have hadd:=Hm lanes.length w.c (d5 rest) hc_bl.1 j (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(e l hl).1;have:=(e l hl).2
   simp only [List.length_cons] at h;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩;change c4 (w.c+d5 rest) l=c4 w.c l+e1 rest l /\
   c4 w.c l+e1 rest l ≤ rest.length+1
  rw [hadd.2 l hl,(e l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(e l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def e8:ℕ:=36
def a9:ℕ:=68719476735
def e0:ℕ:=12718920155
lemma hU:a9=2^e8 - 1:=by decide +kernel
lemma x9 (r:ℕ):a9.testBit r=decide (r < e8):=by
 rw [hU,Nat.testBit_two_pow_sub_one]
def Iv:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def kG (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def v6:List (List Bool):=Iv.map kG
def X:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Go (M:ℕ):Finset ℕ:=(X.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def a6 (M k:ℕ):Prop:=¬ g2 (d3 M) (d8 M) (e0&&&M) k 1 (Go M)
def F6 (M:ℕ) (e:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:V):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (n3 e w.tt)&&Nat.beq w.hi (n2 e w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (v2 w.tt lanes)&&Nat.beq w.b (v3 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def J5 (e:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):V :=
 let lo:=n3 e w
 let hi:=n2 e w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=v2 w lanes
 let b:=v3 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def q0:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then q0 xs acc else q0 xs (x::acc)
lemma S9 {M:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:V}
  (h:F6 M e lanes w=true):d1 M e lanes w:=by
 unfold F6 at h;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e9,e4,q5] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact eK w.tt lanes
 . rw [hb];exact eL w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def d9 (V:List (List Bool)) (i:ℕ):ℕ:=t5 (V.map fun w=>w.getD i false)
theorem fQ (V:List (List Bool)) (i r:ℕ) :
  (V.map fun w=>w.getD i false).getD r false=(V.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases V[r]? <;> simp
theorem r3 (V:List (List Bool)) (i r:ℕ) :
  (d9 V i).testBit r=(V.getD r []).getD i false:=by
 rw [d9,Bq,fQ]
theorem Ca {V:List (List Bool)} {r:ℕ} (h:r < V.length):V.getD r [] ∈ V:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_mem h
theorem Bz {V:List (List Bool)} {r:ℕ} (h:V.length ≤ r):V.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem fS {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem fR {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Ij (V:List (List Bool)) (g:Gate) (r:ℕ) :
  (V.map (fun w=>step w g)).getD r []=if r < V.length then step (V.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < V.length
 . simp [h]
 . simp [h]
theorem Cd {V:List (List Bool)} {L:ℕ} (hl:∀ w ∈ V,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):d9 (V.map (fun w=>step w g)) i=d9 V i:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [r3,r3,Ij]
 by_cases h:r < V.length
 . simp only [h,↓reduceIte];rw [fS (by rw [hl _ (Ca h)];exact hi)]
 . simp only [h,↓reduceIte];rw [Bz (Nat.le_of_not_lt h)]
theorem gS {V:List (List Bool)} {L:ℕ} (hl:∀ w ∈ V,w.length=L) {i:ℕ}
  (hi:L ≤ i):d9 V i=0:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [r3,Nat.zero_testBit]
 by_cases h:r < V.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (Ca h)];exact hi)
 . rw [Bz (Nat.le_of_not_lt h)];rfl
theorem hY {V:List (List Bool)} (hN:V.length=e8) (i r:ℕ) (hr:e8 ≤ r) :
  (d9 V i).testBit r=false:=by
 rw [r3,Bz (by omega)];rfl
lemma Is {x:ℕ} (hx:∀ r,e8 ≤ r->x.testBit r=false):x&&&a9=x:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,x9]
 by_cases h:r < e8 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Iw {x:ℕ} (hx:∀ r,e8 ≤ r->x.testBit r=false):x|||a9=a9:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,x9]
 by_cases h:r < e8 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def Ce (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2
theorem v4 {V:List (List Bool)} {L:ℕ} (hl:∀ w ∈ V,w.length=L)
  (hN:V.length=e8) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < e8->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(V.getD r []).getD i false)) /\
   (e8 ≤ r->z.testBit r=false)) :
  d9 (V.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [r3,Ij]
 by_cases h:r < V.length
 . simp only [h,↓reduceIte]
   have:=fR (w:=V.getD r []) (g:=g)
   rw [hl _ (Ca h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Jc:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def r5 (gs:List Gate):ℕ :=
 (gs.filter fun g=>Jc g.op).length
lemma dN (C:Circuit):r5 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold r5 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem gU {V:List (List Bool)} {L:ℕ} (hl:∀ w ∈ V,w.length=L)
  (hN:V.length=e8) (av:Finset ℕ) (e:∀ i,g0 a9 av (d9 V i))
  (g:Gate) (hg:Ce g) :
  ∃ z,(g0 a9 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ d3 a9 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ d8 a9 a)) /\
   d9 (V.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨o,n⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at o;simp only at n;have hi:=hY hN;have l:∀ r,e8 ≤ r->a9.testBit r=false:=fun r hr=>by rw [x9];simp;omega
 have hmk':∀ r,r < e8->a9.testBit r=true:=fun r hr=>by rw [x9];simp;omega
 match inputs,n with
 | [],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨a9,Or.inl (Or.inr (Or.inl rfl)),v4 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],l r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),v4 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨a9,Or.inl (Or.inr (Or.inl rfl)),v4 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],l r⟩
 | [i],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨d9 V i,Or.inl (e i),v4 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [r3,GateOp.eval],hi i r⟩
  . refine ⟨d9 V i,Or.inl (e i),v4 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [r3,GateOp.eval],hi i r⟩
  . refine ⟨a9^^^d9 V i,?_,v4 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | m
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a9^^^d9 V i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a9^^^d9 V i=a9
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,d9 V i,m,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,r3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,l r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨d9 V i&&&d9 V j,?_,v4 hl hN _ _ ?_⟩
    . by_cases k:d9 V i&&&d9 V j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:d9 V i&&&d9 V j=a9
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with v | u | t
          . simp [v] at k
          . left;rw [u,Nat.and_comm,Is (hi j)];exact e j
          . rcases e j with s | q | p
            . simp [s] at k
            . left;rw [q,Is (hi i)];exact e i
            . by_cases he:d9 V i=d9 V j
              . left;rw [he,Nat.and_self];exact e j
              . exact Or.inr (Or.inl ⟨_,t,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [r3,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨d9 V i|||d9 V j,?_,v4 hl hN _ _ ?_⟩
    . by_cases k:d9 V i|||d9 V j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:d9 V i|||d9 V j=a9
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with v | u | t
          . left;rw [v,Nat.zero_or];exact e j
          . rw [u,Nat.or_comm,Iw (hi j)] at f;exact absurd rfl f
          . rcases e j with s | q | p
            . left;rw [s,Nat.or_zero];exact e i
            . rw [q,Iw (hi i)] at f;exact absurd rfl f
            . by_cases he:d9 V i=d9 V j
              . left;rw [he,Nat.or_self];exact e j
              . exact Or.inr (Or.inl ⟨_,t,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [r3,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨a9^^^d9 V i,?_,v4 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | m
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a9^^^d9 V i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a9^^^d9 V i=a9
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,d9 V i,m,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,r3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,l r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def M0 (gs:List Gate) (V:List (List Bool)):List (List Bool) :=
 gs.foldl (fun V g=>V.map (fun w=>step w g)) V
theorem hC (gs:List Gate) :
  ∀ V,M0 gs V=V.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro V;simp [M0]
 | cons g gs ih=>intro V;show M0 gs (V.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem hE (gs:List Gate) (hg:∀ g ∈ gs,Ce g)
  (p:e0≠0) (n:e0≠a9) :
  ∀ (L:ℕ) (V:List (List Bool)) (av:Finset ℕ),(∀ w ∈ V,w.length=L)->V.length=e8 ->
   (∀ i,g0 a9 av (d9 V i))->∀ o,d9 (M0 gs V) o=e0 ->
   g2 (d3 a9) (d8 a9) e0 gs.length (r5 gs) av:=by
 induction gs with
 | nil =>
  intro L V av _ _ e o ho
  rcases (ho ▸ e o) with h0 | h1 | l
  . exact absurd h0 p
  . exact absurd h1 n
  . exact l
 | cons g gs ih =>
  intro L V av hl hN e o ho;obtain ⟨z,hz,h⟩:=gU hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ V.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,m,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 m]
  have hN':(V.map (fun w=>step w g)).length=e8:=by simp [hN]
  have f:r5 gs ≤ r5 (g::gs):=by
   unfold r5;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons]
  rcases hz with q | ⟨a,ha,b,hb,r,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,g0 a9 av (d9 (V.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact q
     . rw [Cd hl g hi];exact e i
    exact Or.inl (A0 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,g0 a9 (insert z av) (d9 (V.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [Cd hl g hi]
       rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,r,z,hz,
     A0 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,g0 a9 (insert z av) (d9 (V.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [Cd hl g hi]
       rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:r5 (g::gs)=r5 gs+1:=by
     unfold r5;rw [List.filter_cons,if_pos (by simp [Jc,k])];simp
    have j:r5 (g::gs) - 1=r5 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma jW:v6.length=e8:=by decide +kernel
lemma Jb:∀ w ∈ v6,w.length=12:=by decide +kernel
lemma K8:e0≠0/\e0≠a9/\e0&&&a9=e0:=by decide +kernel
lemma iC:(List.range 12).all (fun i =>
 let x:=d9 v6 i
 Nat.beq x 0||Nat.beq x a9||(X.map (fun u=>Nat.land u a9)).contains x)=true:=by decide +kernel
lemma iB:t5 (Iv.map (fun p=>(12718920155:ℕ).testBit (6*p.1.val+p.2.val)))=e0:=by decide +kernel
def S6 (i j w:Nat):Nat :=
 x4 (Nat.pow 2 i) fun pi=>x4 (Nat.pow 2 j) fun pj =>
  Bool.rec (motive:=fun _=>Nat) (Nat.xor w (Nat.lor pi pj)) w (Bool.beq (Nat.beq (Nat.land w pi) 0) (Nat.beq (Nat.land w pj) 0))
lemma qax (i j w:Nat):S6 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold S6;rw [T6,T6,U2,U2];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem eV (i j w k:Nat) :
  (S6 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [qax]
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
def i2:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>S6 i j (i2 xs w)
def Bn:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Bn xs)
theorem K5 (xs:List (Nat×Nat)) (w k:Nat) :
  (i2 xs w).testBit k=w.testBit (Bn xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (eV i j _ k).trans (ih _)
theorem eT (xs:List (Nat×Nat)):Function.Injective (i2 xs):=by
 intro x y eq;apply Nat.eq_of_testBit_eq;intro k;obtain ⟨j,rfl⟩:=(Bn xs).surjective k;simpa only [K5] using congrArg (fun z:Nat=>z.testBit j) eq
theorem eS (xs:List (Nat×Nat)) (a b:Nat) :
  i2 xs (a&&&b)=i2 xs a&&&i2 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [K5,Nat.testBit_land]
theorem fB (xs:List (Nat×Nat)) (a b:Nat) :
  i2 xs (a|||b)=i2 xs a|||i2 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [K5,Nat.testBit_lor]
theorem eU (xs:List (Nat×Nat)) (a b:Nat) :
  i2 xs (a^^^b)=i2 xs a^^^i2 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [K5,Nat.testBit_xor]
theorem eM (xs:List (Nat×Nat)):i2 xs 0=0:=by
 apply Nat.eq_of_testBit_eq;intro j;simp [K5]
theorem dX (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  g2 (d3 m) (d8 m) g k nu s ->
  g2 (d3 (i2 xs m)) (d8 (i2 xs m))
   (i2 xs g) k nu (s.image (i2 xs)):=by
 let f:=i2 xs
 have fi:Function.Injective f:=eT xs;have z0:f 0=0:=eM xs;have i {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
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
      . exact Finset.mem_insert.mpr (Or.inl (eS xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (fB xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,i pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (eU xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def g8 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def Y (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ g2 (d3 M) (d8 M) (e0&&&M) k 1 (g8 M A)
def y2:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::y2 xs (am/2) else y2 xs (am/2)
def B (am:ℕ):List ℕ:=y2 X am
theorem eO {M k:ℕ} (h:a6 M k):Y M X k:=h
theorem Hy {M k:ℕ} (h:Y M X k):a6 M k:=h
theorem hJ {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):g8 M A ⊆ g8 M A':=by
 intro x hx;simp only [g8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem Hl {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':Y M A' k):Y M A k :=
 fun hb=>h' (E6 hb (hJ h))
theorem eD {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':Y M A' k):Y M A k :=
 Hl (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem S5 (L:List ℕ):∀ (am a:ℕ),a ∈ y2 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [y2] at ha
 | cons x xs ih =>
  intro am a ha;simp only [y2] at ha;split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem dO (am:ℕ) {M k:ℕ} (h:a6 M k):Y M (B am) k :=
 Hl (fun a ha=>S5 X am a ha) h
def Z (M:ℕ) (A:List ℕ) (K:ℕ) (e:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K->S ⊆ g8 M A->(∀ r ∈ e,r&&&M ∈ S) ->
  ¬ i5 (d3 M) (d8 M) (e0&&&M) 1 0 zs S
theorem Bd {M K:ℕ} {A:List ℕ} (h:Z M A K []) :
  Y M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=eZ hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
theorem fI (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=by
 intro zs S i hS e f
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S i hS ?_ f
   intro r hr
   rcases List.mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact e r hr'
 . refine h1 zs S i ?_ e f
   intro x hx;have hxA:=hS hx;simp only [g8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | h
   . exact absurd hx hw
   . exact h
def M4 (M:ℕ) (e:List ℕ) (l:List V):Bool :=
 e.all (fun r=>(l.map V.tt).contains (Nat.land r M))
def f3 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List V :=
 let pairs:=q3 M target (List.range e8)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (q0 raw []).map (J5 pairs lanes)
def u9 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (e:List V)
  (A:List ℕ):Bool :=
 let pairs:=q3 M target (List.range e8)
 Nat.beq (Nat.land M a9) M &&
 Nat.beq target (Nat.land e0 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g4 lanes.length) &&
 Nat.beq binit (g9 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e0 p.1) 0&&!Nat.beq (Nat.land e0 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K)) &&
 decide (e.map V.tt).Nodup &&
 e.all (F6 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(e.map V.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def a3 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=q3 M target (List.range e8)
 Nat.beq (Nat.land M a9) M &&
 Nat.beq target (Nat.land e0 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g4 lanes.length) &&
 Nat.beq binit (g9 K lanes) &&
 Nat.ble K 15 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e0 p.1) 0&&!Nat.beq (Nat.land e0 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (16+K))
theorem fE (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (e:List V)
  (A:List ℕ) :
  u9 M target ngoal m60 guard binit K lanes e A =
   (a3 M target ngoal m60 guard binit K lanes &&
   decide (e.map V.tt).Nodup &&
   e.all (F6 M (q3 M target (List.range e8)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(e.map V.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem Ii:∀ (xs e:List ℕ) (y:ℕ),y ∈ q0 xs e<->y ∈ xs\/y ∈ e:=by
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
theorem fF:∀ (xs e:List ℕ),e.Nodup->(q0 xs e).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro e h;rw [q0];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro e h
  by_cases hc:e.contains x=true
  . rw [q0,if_pos hc];exact ih e h
  . rw [q0,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem kC (e lanes:List (ℕ×ℕ)) (w:ℕ):(J5 e lanes w).tt=w:=rfl
theorem gZ (e lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (J5 e lanes)).map V.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,kC]
theorem Io (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (f3 M target lanes A).map V.tt =
   q0 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 gZ _ _ _
theorem gT {M:ℕ} {e lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  F6 M e lanes (J5 e lanes y)=true:=by
 unfold F6 J5;simp only [hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem Ik {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:V}
  (hw:w ∈ f3 M target lanes A) :
  ∃ x ∈ A,w=J5 (q3 M target (List.range e8)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [f3,List.mem_map] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Ii _ [] y).mp hy;simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem Bm {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a3 M target ngoal m60 guard binit K lanes=true) :
  u9 M target ngoal m60 guard binit K lanes (f3 M target lanes A) A=true:=by
 rw [fE,h,Bool.true_and];simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Io];exact fF _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=Ik hw;exact gT (by rw [e9,e9,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((f3 M target lanes A).map V.tt).contains (Nat.land x M))=true
   rw [Io]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr;apply (Ii _ _ _).mpr;left;simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=Ik hw;exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=hO ha hl
theorem eN {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:Z M A K req'):Z M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp e r hr))) hpor
theorem dJ {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:Y M A K) :
  Z M A K req:=by
 intro zs S f hS _ e;exact h (E6 (S7 (Hj (k4 e)) f (le_refl 1)) hS)
theorem Ih {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List V}
  {A req:List ℕ}
  (ah:u9 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,Y p.1 A (p.2 - 1))
  (an:∀ l ∈ inpw.sublists.filter (fun l=>M4 M req l&&t8 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length ≤ K->¬ i5 (d3 M) (d8 M) target 1 0 zs (l.map V.tt).toFinset) :
  Z M A K req:=by
 unfold u9 at ah;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e9,q5,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at ah
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨aa,i⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=ah
 have bg:target≠0:=fun he=>by simp [he] at ht0_b
 have bf:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=q3 M target (List.range e8)
 have k:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Bo M target (List.range e8)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ g2 (d3 p.1) (d8 p.1) (target&&&p.1) (p.2 - 1) 1 (g8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨a0,ax⟩,htp1⟩,av⟩,_⟩:=hL_chk p hp;have t:target&&&p.1=e0&&&p.1:=by
   rw [i,Nat.and_assoc,Nat.and_comm M p.1,a0]
  refine ⟨a0,?_,?_,av,?_⟩
  . rw [t];intro he;simp [he] at ax
  . rw [t];intro he;simp [he] at htp1
  . rw [t];exact hL p hp
 have m:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S j am ay y;rw [← i] at y
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have ak:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist;have v:(l.map V.tt).Nodup:=by
  have ar:(l.map V.tt).Sublist (inpw.map V.tt):=List.Sublist.map V.tt List.filter_sublist;exact hnd_inpw.sublist ar
 have f:∀ w ∈ l,d1 M pairs lanes w:=fun w hw =>
  S9 (hwf_inpw w (List.mem_filter.mp hw).1)
 have ag:(l.map V.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,bd⟩,rfl⟩;exact bd
  . intro b1
    have hx_av:=am b1;simp only [g8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,z,rfl⟩,bb,ba⟩
    rcases hcov_inpw u z with (h0 | h1) | o
    . exact absurd h0 bb
    . exact absurd h1 ba
    . obtain ⟨w,ap,af⟩:=List.mem_map.mp o
      exact ⟨w,⟨ap,af.symm ▸ b1⟩,af⟩
 have hpor':i5 (d3 M) (d8 M) target 1 0 zs (l.map V.tt).toFinset:=ag ▸ y;have htr':=k4 hpor';have ae:l.length ≤ K+1:=by
  have:=n5 htr'
  rw [List.toFinset_card_of_nodup v,List.length_map] at this;omega
 have hbi:=S2 K lanes (by omega)
  (fun p hp=>⟨(m p hp).1,by have:=(m p hp).2;omega⟩)
 have hsc:=L6 f (by omega)
 have hsub_bi:=j7 lanes.length (g9 K lanes) (d5 l) hbi.1 hsc.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=m _ o
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have al:n0 (fun M'=>g8 M' A) lanes K 1 (binit - d5 l) l:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=s _ o;have hlb:=m _ o;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,g8 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;have ac:w ∈ inpw:=(List.mem_filter.mp hw).1;obtain ⟨u,z,aq⟩:=List.mem_map.mp (hsub_inpw w ac);have bc:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← aq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [bc]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have au:(binit - d5 l)&&&guard=guard:=by
  rw [hguard];exact K9 (avM_fn:=fun M'=>g8 M' A) s v f al htr' j
 have bn:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=E5 k f htr';rw [hl,y1] at h1;have aj:0 < pairs.length:=by
     have az:∃ b < e8,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply bg;apply Nat.eq_of_testBit_eq;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < e8
      . by_cases ab:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' ab)
        . have aw:M.testBit b=false:=Bool.eq_false_iff.mpr ab
          rw [i,Nat.testBit_land,aw,Bool.and_false]
      . have ab:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) aa
         rw [Nat.testBit_land,x9] at this;simp [hb'] at this;exact this
        rw [i,Nat.testBit_land,ab,Bool.and_false]
     have b0:∃ b < e8,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply bf;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < e8
      . by_cases ab:M.testBit b=true
        . have be:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (hall b hb' ab)
           . rfl
          rw [be,ab]
        . have aw:M.testBit b=false:=Bool.eq_false_iff.mpr ab
          rw [i,Nat.testBit_land,aw,Bool.and_false]
      . have ab:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) aa
         rw [Nat.testBit_land,x9] at this;simp [hb'] at this;exact this
        rw [i,Nat.testBit_land,ab,Bool.and_false]
     obtain ⟨p,av,bl,bk⟩:=az;obtain ⟨q,bj,bi,bh⟩:=b0;have o:(p,q) ∈ pairs:=by
      simp only [pairs,Bk,L5,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨av,bl,bk⟩,q,⟨bj,bi,bh⟩,rfl⟩
     exact List.length_pos_of_mem o
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt aj) (by decide)
    omega
  . rfl
 have bm:t8 m60 guard binit K l=true:=by
  unfold t8;simp only [bn,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e9];refine ⟨⟨⟨ae,au⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact E5 k f htr'
    . simp only [Bool.not_true];exact K6 k v f htr' j (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact Bg k v f htr' j h
    . rfl
 have ai:M4 M req l=true:=by
  simp only [M4,List.all_eq_true,e9,List.contains_iff_mem];intro r hr;have hrS:=ay r hr;rw [← ag] at hrS;exact List.mem_toFinset.mp hrS
 have ad:l ∈ inpw.sublists.filter (fun l=>M4 M req l&&t8 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨ak,by simp [ai,bm]⟩
 exact an l ad zs j hpor'
theorem dY {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List V}
  {A:List ℕ}
  (af:u9 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,Y p.1 A (p.2 - 1))
  (ad:t8 m60 guard binit K inpw=true ->
   !g3 M target ngoal m60 guard K true 0 (Nat.sub binit (d5 inpw)) inpw=true) :
  Z M A K A:=by
 unfold u9 at af;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e9,q5,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at af
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨aa,k⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=af
 have ax:target≠0:=fun he=>by simp [he] at ht0_b
 have aw:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=q3 M target (List.range e8)
 have i:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Bo M target (List.range e8)
 have j:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ g2 (d3 p.1) (d8 p.1) (target&&&p.1) (p.2 - 1) 1 (g8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z,ap⟩,htp1⟩,an⟩,_⟩:=hL_chk p hp;have t:target&&&p.1=e0&&&p.1:=by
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
 have f:∀ w ∈ inpw,d1 M pairs lanes w:=fun w hw=>S9 (hwf_inpw w hw);have ak:(inpw.map V.tt).toFinset=S:=by
  rw [← al]
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,b1⟩,rfl⟩;exact b1
  . intro av
    have hx_av:=ah av;simp only [g8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,s,rfl⟩,az,ay⟩
    rcases hcov_inpw u s with (h0 | h1) | r
    . exact absurd h0 az
    . exact absurd h1 ay
    . obtain ⟨w,aj,ae⟩:=List.mem_map.mp r
      exact ⟨w,⟨aj,ae.symm ▸ av⟩,ae⟩
 have hpor':i5 (d3 M) (d8 M) target 1 0 zs (inpw.map V.tt).toFinset:=ak ▸ v;have htr':=k4 hpor';have ac:inpw.length ≤ K+1:=by
  have:=n5 htr'
  rw [List.toFinset_card_of_nodup hnd_inpw,List.length_map] at this;omega
 have hbi:=S2 K lanes (by omega)
  (fun p hp=>⟨(o p hp).1,by have:=(o p hp).2;omega⟩)
 have hsc:=L6 f (by omega)
 have hsub_bi:=j7 lanes.length (g9 K lanes) (d5 inpw) hbi.1 hsc.1 (fun idx e=>by
  have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=o _ r
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have a0:n0 (fun M'=>g8 M' A) lanes K 1 (binit - d5 inpw) inpw:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=j _ r;have hlb:=o _ r;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,g8 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;obtain ⟨u,s,y⟩:=List.mem_map.mp (hsub_inpw w hw);have b0:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← y,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [b0]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,s,rfl⟩),h0,h1⟩))
 have am:(binit - d5 inpw)&&&guard=guard:=by
  rw [hguard];exact K9 (avM_fn:=fun M'=>g8 M' A) j hnd_inpw f a0 htr' m
 have bh:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=E5 i f htr';rw [hl,y1] at h1;have ag:0 < pairs.length:=by
     have ar:∃ b < e8,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ax;apply Nat.eq_of_testBit_eq;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < e8
      . by_cases ab:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' ab)
        . have ao:M.testBit b=false:=Bool.eq_false_iff.mpr ab
          rw [k,Nat.testBit_land,ao,Bool.and_false]
      . have ab:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) aa
         rw [Nat.testBit_land,x9] at this;simp [hb'] at this;exact this
        rw [k,Nat.testBit_land,ab,Bool.and_false]
     have au:∃ b < e8,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply aw;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < e8
      . by_cases ab:M.testBit b=true
        . have ba:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (hall b hb' ab)
           . rfl
          rw [ba,ab]
        . have ao:M.testBit b=false:=Bool.eq_false_iff.mpr ab
          rw [k,Nat.testBit_land,ao,Bool.and_false]
      . have ab:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) aa
         rw [Nat.testBit_land,x9] at this;simp [hb'] at this;exact this
        rw [k,Nat.testBit_land,ab,Bool.and_false]
     obtain ⟨p,an,bf,be⟩:=ar;obtain ⟨q,bd,bc,bb⟩:=au;have r:(p,q) ∈ pairs:=by
      simp only [pairs,Bk,L5,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨an,bf,be⟩,q,⟨bd,bc,bb⟩,rfl⟩
     exact List.length_pos_of_mem r
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt ag) (by decide)
    omega
  . rfl
 have bg:t8 m60 guard binit K inpw=true:=by
  unfold t8;simp only [bh,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e9];refine ⟨⟨⟨ac,am⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq inpw.length (K+1)
    . simp only [Bool.not_false];exact E5 i f htr'
    . simp only [Bool.not_true];exact K6 i hnd_inpw f htr' m (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact Bg i hnd_inpw f htr' m h
    . rfl
 have h1:=Ia (avM_fn:=fun M'=>g8 M' A) ax aw i j K true 0
  (binit - d5 inpw) zs inpw hnd_inpw f a0 hpor' m
 rw [← hngoal,← hm60,← hguard] at h1;have h2:=ad bg;change !g3 M target ngoal m60 guard K true 0 (binit - d5 inpw) inpw=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem j6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (f:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,Y p.1 A (p.2 - 1))
  (e:([⟨0,Nat.sub binit (d5 (f3 M target lanes A)),f3 M target lanes A⟩]:List d6).all
   (fun s=>!g3 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K A :=
 dY (Bm f) hL (fun _=>by simpa using e)
theorem eA {K m:ℕ}
  (f:X.all (fun x=>(Nat.land x a9==x)&&(x != 0)&&(x != a9))=true)
  (h:Z a9 (B m) K (B m)) (zs:List ℕ) (hk:zs.length ≤ K) :
  ¬ i5 (d3 a9) (d8 a9) e0 1 0 zs (B m).toFinset:=by
 have e {x:ℕ} (hx:x ∈ B m):x&&&a9=x/\x≠0/\x≠a9:=by
  have hp:=List.all_eq_true.mp f x (S5 X m x hx);simpa [Bool.and_eq_true,e9,and_assoc] using hp
 have ht:e0&&&a9=e0:=K8.2.2;rw [← ht];apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx;have hp:=e hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(e hx).1];exact List.mem_toFinset.mpr hx
theorem a2 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':Y M A' k):Y M A k:=eD h h'
theorem J (am:ℕ) {M k:ℕ} (h:a6 M k):Y M (B am) k:=dO am h
theorem a1 {M k:ℕ} (h:a6 M k):Y M X k:=h
theorem a7 {M k:ℕ} (h:Y M X k):a6 M k:=h
theorem b3 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=fI w hA h1 h2
theorem b2 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:Z M A K req'):Z M A K req:=eN e h
theorem t9 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:Y M A K):Z M A K req:=dJ req h
theorem e6 {M K:ℕ} {A:List ℕ} (h:Z M A K []):Y M A K:=Bd h
theorem h5 {a b:Bool} (h:(a&&b)=true):a=true:=(Bool.and_eq_true a b ▸ h).1
theorem h6 {a b:Bool} (h:(a&&b)=true):b=true:=(Bool.and_eq_true a b ▸ h).2
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=h5 (h5 (h5 h))
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=h6 (h5 (h5 h))
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=h6 (h5 h)
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=h6 h
def T5 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>Nat.land a M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
lemma Hh {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ T5 M A<->x ∈ g8 M A:=by
 simp only [T5,g8,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e9]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def O (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::O (n/4096)
def N (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (i2 xs M) M' &&
 Nat.beq (i2 xs (Nat.land e0 M)) (Nat.land e0 M') &&
 (T5 M A).all (fun x=>(T5 M' A').contains (i2 xs x))
theorem U {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:N xs M M' A A'=true)
  (h:Y M' A' k):Y M A k:=by
 unfold N at e;simp only [Bool.and_eq_true,Nat.beq_eq,e9,List.all_eq_true,List.contains_iff_mem] at e;obtain ⟨⟨hM,hT⟩,h12⟩:=e;intro hb;have hb':=dX xs M (e0&&&M) k 1 (g8 M A) hb;rw [hM,hT] at hb';apply h;apply E6 hb';intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Hh.mp (h12 x (Hh.mpr hx))
lemma Bl:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(y2 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [List.nodup_cons] at e;unfold y2;split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun f=>e.1 (S5 xs (m/2) x f),Bl xs (m/2) e.2⟩
  . exact Bl xs (m/2) e.2
def f5 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 Nat.beq (Nat.land M_sub a9) M_sub &&
 !Nat.beq (Nat.land e0 M_sub) 0 &&
 !Nat.beq (Nat.land e0 M_sub) M_sub &&
 Nat.ble K ((A.filter (fun u=>d7 M_sub u)).length+K_sub)
theorem f8 {M_sub K_sub K m:ℕ}
  (r:X.all (fun x=>(Nat.land x a9==x)&&(x != 0)&&(x != a9))=true)
  (aa:X.Nodup)
  (e:f5 M_sub K_sub K (B m)=true)
  (hL:Y M_sub (B m) K_sub) :
  Z a9 (B m) K (B m):=by
 unfold f5 at e;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e9] at e;obtain ⟨⟨⟨n,q⟩,ht1_b⟩,hlen_ge⟩:=e;have a0:e0&&&M_sub≠0:=fun h=>by simp [h] at q
 have z:e0&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:e0&&&a9=e0:=K8.2.2;have j {x:ℕ} (hx:x ∈ B m):x&&&a9=x/\x≠0/\x≠a9:=by
  have hp:=List.all_eq_true.mp r x (S5 X m x hx);simpa [Bool.and_eq_true,e9,and_assoc] using hp
 intro zs S hzs_le l y o;rw [ht] at o;have v:S=(B m).toFinset:=by
  ext x
  constructor
  . intro hx
    have hav:=l hx;simp only [g8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hav
    rcases hav with ⟨⟨u,hu,rfl⟩,_,_⟩
    rw [(j hu).1];exact List.mem_toFinset.mpr hu
  . intro hx
    have hu:=List.mem_toFinset.mp hx;have hr:=y x hu
    rwa [(j hu).1] at hr
 subst v;have htr:=k4 o;have k:∀ t ∈ (B m).toFinset,g0 M_sub (g8 M_sub (B m)) (t&&&M_sub):=by
  intro t p;have hu:=List.mem_toFinset.mp p
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,ab⟩:=Hi n a0 z zs 1 (B m).toFinset (g8 M_sub (B m)) htr k;have s:(B m).Nodup:=Bl X m aa;have i:((B m).toFinset.filter (fun w=>d7 M_sub w=true)) =
   ((B m).filter (fun w=>d7 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>d7 M_sub w=true)).card =
   ((B m).filter (fun w=>d7 M_sub w)).length:=by
  rw [i,List.toFinset_card_of_nodup (s.filter _)]
 have f:mc ≤ K_sub:=by omega
 exact hL (S7 ab f (le_refl 1))
def E8 (f e K:ℕ) (h:List ℕ) (M:ℕ) :
  List V->List ℕ->ℕ->ℕ->ℕ->List V->List d6
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List d6) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List d6) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (r6 f l) (Nat.beq len K))
       (Nat.beq (e2 l) f)
       (Nat.beq len (K+1))))
    (!acc.isEmpty&&Nat.beq cut1 f)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List d6) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List d6)
       (Bool.rec (motive:=fun _=>List d6) []
        (E8 f e K h M ws sufsTl len pz cut1 acc)
        (Nat.beq (Nat.lor cut1 suf) f))
       []
       (h.any (fun r=>Nat.beq (Nat.land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List d6) []
       (x4 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List d6) []
         (x4 (Nat.lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List d6) []
           (E8 f e K h M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (Nat.beq (Nat.lor cut1' suf) f))
         (Nat.beq (Nat.land pz' e) e))
       (Nat.ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def q2 (j f h K:ℕ) (i:List ℕ) (M:ℕ) (e:List V):List d6 :=
 E8 j f K i M e (F7 true e) 0 h 0 []
lemma gR (l1 l2:List V):d5 (l1++l2)=d5 l1+d5 l2:=by
 induction l1 with
 | nil=>simp [d5]
 | cons w ws ih=>change w.c+d5 (ws++l2)=(w.c+d5 ws)+d5 l2;omega
lemma hH {M:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:V}
  (hw:d1 M e lanes w) (r:ℕ) (hr:e.length ≤ r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,o7,o6];have hn:¬ r < e.length:=by omega
 simp [hn]
lemma Be {M:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List V} (f:∀ w ∈ ws,d1 M e lanes w) (r:ℕ) (hr:e.length ≤ r) :
  (b9 d ws).testBit r=false:=by
 rw [u8];simp only [List.any_eq_false];intro w hw;have h1:=hH (f w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(f w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma Hk {M:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List V} (i:∀ w ∈ ws,d1 M e lanes w) (h:b9 false ws=2^e.length - 1) :
  b9 true ws=2^e.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < e.length
 . have hm:(2^e.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,u8,List.any_eq_true] at hf;obtain ⟨w,hw,f⟩:=hf;rw [u8,List.any_eq_true];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at f;rw [(i w hw).hs0,Nat.testBit_land,Bool.and_eq_true] at f
   exact f.2
 . have j:e.length ≤ r:=by omega
   rw [Be i r j,Nat.testBit_two_pow_sub_one];simp [hr]
lemma Hf {M:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List V} (j:l2.Sublist ws)
  (i:∀ w ∈ l1,d1 M e lanes w) (h:∀ w ∈ ws,d1 M e lanes w)
  (f:b9 true (l1++l2)=2^e.length - 1) :
  Nat.lor (b9 true l1) (b9 true ws)=2^e.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;change ((b9 true l1)|||(b9 true ws)).testBit r=_;rw [Nat.testBit_lor]
 by_cases hr:r < e.length
 . have hm:(2^e.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) f;rw [hm,A4,Nat.testBit_lor,Bool.or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [u8,List.any_eq_true] at h2
     obtain ⟨w,hw,m⟩:=h2;have l:(b9 true ws).testBit r=true:=by
      rw [u8,List.any_eq_true];exact ⟨w,j.subset hw,m⟩
     rw [l,Bool.or_true]
 . have k:e.length ≤ r:=by omega
   rw [Be i r k,Be h r k,Nat.testBit_two_pow_sub_one];simp [hr]
lemma eH {M K:ℕ} {h:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K ≤ 15) (f:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K)
  {p q:List V} (i:∀ w ∈ p,d1 M h lanes w) (k:∀ w ∈ q,d1 M h lanes w)
  (m:(p++q).length ≤ K+1)
  (hg:(g9 K lanes - d5 (p++q))&&&g4 lanes.length=g4 lanes.length) :
  (g9 K lanes - d5 p)&&&g4 lanes.length=g4 lanes.length:=by
 have hbi:=S2 K lanes (by omega)
  (fun r hr=>⟨(f r hr).1,by have:=(f r hr).2;omega⟩)
 have j:∀ w ∈ p++q,d1 M h lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact i w hp
  . exact k w hq
 have hsc_pq:=L6 j (by omega)
 have hsc_p:=L6 i (by simp at m;omega)
 have hsub_pq:=j7 lanes.length (g9 K lanes) (d5 (p++q)) hbi.1 hsc_pq.1 (fun idx e=>by
  have l:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ l
  rw [hbi.2 idx e,(hsc_pq.2 idx e).1];have:=(hsc_pq.2 idx e).2;omega)
 have hsub_p:=j7 lanes.length (g9 K lanes) (d5 p) hbi.1 hsc_p.1 (fun idx e=>by
  have l:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ l
  rw [hbi.2 idx e,(hsc_p.2 idx e).1];have:=(hsc_p.2 idx e).2;simp at m;omega)
 rw [x5 lanes.length _ hsub_pq.1] at hg;rw [x5 lanes.length _ hsub_p.1];intro idx e;have h1:=hg idx e;rw [hsub_pq.2 idx e,(hsc_pq.2 idx e).1] at h1;rw [hsub_p.2 idx e,(hsc_p.2 idx e).1];have hle_sl:e1 p idx ≤ e1 (p++q) idx:=by
  clear h1 hsub_pq hsub_p hsc_pq hsc_p hbi hg j i k m
  induction p with
  | nil=>simp [e1]
  | cons w ws ih=>simp only [List.cons_append,e1];exact Nat.add_le_add_left ih _
 omega
lemma Hg {M K:ℕ} {e:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {aq:List ℕ}
  (au:K ≤ 15) (ai:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K) :
  ∀ (ws acc l2:List V),
   l2.Sublist ws ->
   ((acc.reverse++ws).map V.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,d1 M e lanes w) ->
   M4 M aq (acc.reverse++l2)=true ->
   t8 (2^e.length - 1) (g4 lanes.length) (g9 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,g9 K lanes - d5 (acc.reverse++l2),acc.reverse++l2⟩:d6) ∈
    E8 (2^e.length - 1) (g4 lanes.length) K aq M ws (F7 true ws)
     acc.length (g9 K lanes - d5 acc.reverse) (b9 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 f _ o _ a0
  cases f
  simp only [List.append_nil] at o a0 ⊢;unfold t8 at a0;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,e9] at a0;obtain ⟨⟨⟨⟨aw,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=a0;have y:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at aw
   | cons _ _=>rfl
  have ap:b9 true acc.reverse=2^e.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Hk o hnc
  unfold E8;have ah:(!acc.isEmpty&&Nat.beq (b9 true acc.reverse) (2^e.length - 1))=true:=by
   simp [y,ap]
  have ag:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (r6 (2^e.length - 1) acc.reverse) (Nat.beq acc.length K))
    (Nat.beq (e2 acc.reverse) (2^e.length - 1))
    (Nat.beq acc.length (K+1))=true:=by
   rw [r4]
   cases h1:acc.length.beq (K+1)
   . simp only [e5,Bool.false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [e5,↓reduceIte]
       have ar:acc.length=K:=Nat.beq_eq.mp h2;simp [ar] at hdj;exact hdj
   . simp only [e5,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [ah];change (⟨0,g9 K lanes - d5 acc.reverse,acc.reverse⟩:d6) ∈
   Bool.rec (motive:=fun _=>List d6) [] [⟨0,g9 K lanes - d5 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (r6 (2^e.length - 1) acc.reverse) (Nat.beq acc.length K))
     (Nat.beq (e2 acc.reverse) (2^e.length - 1))
     (Nat.beq acc.length (K+1)))
  rw [ag];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 f aa o ab a0;have h:∀ x ∈ acc.reverse,d1 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have ak:d1 M e lanes w:=o w (List.mem_append_right _ (List.mem_cons_self))
  have j:∀ x ∈ ws,d1 M e lanes x:=fun x hx=>o x (List.mem_append_right _ (List.mem_cons_of_mem _ hx));have al:∀ x ∈ acc.reverse++l2,d1 M e lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (f.subset hl))
  have hok_u:=a0;unfold t8 at hok_u;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,e9] at hok_u;have i:b9 true (acc.reverse++l2)=2^e.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Hk al hnc
  rw [gO true (w::ws)];unfold E8;simp only [List.mem_append]
  cases f with
  | cons _ hsub' =>
   left;have s:aq.any (fun r=>Nat.beq (Nat.land r M) w.tt)=false:=by
    cases hr_any:aq.any (fun r=>Nat.beq (Nat.land r M) w.tt)
    . rfl
    . exfalso
      obtain ⟨r,am,an⟩:=List.any_eq_true.mp hr_any;have hreq_all:=List.all_eq_true.mp ab r am;rw [List.contains_iff_mem] at hreq_all;have ac:Nat.land r M=w.tt:=Nat.beq_eq.mp an;rw [ac] at hreq_all
      rw [List.map_append,List.nodup_append] at aa;obtain ⟨hnd1,aj,ao⟩:=aa;rw [List.map_cons,List.nodup_cons] at aj;rw [List.map_append,List.mem_append] at hreq_all
      rcases hreq_all with v | z
      . exact ao w.tt v w.tt (List.mem_cons_self) rfl
      . exact aj.1 ((List.Sublist.map V.tt hsub').subset z)
   have k:Nat.lor (b9 true acc.reverse) (b9 true ws)=2^e.length - 1 :=
    Hf hsub' h j i
   simp only [s,k,Nat.beq_refl,e5,Bool.false_eq_true,↓reduceIte];have hnd':((acc.reverse++ws).map V.tt).Nodup:=by
    have q:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact aa.sublist (q.map V.tt)
   have hwf':∀ x ∈ acc.reverse++ws,d1 M e lanes x:=fun x hx=>by
    rcases List.mem_append.mp hx with ha | av
    . exact h x ha
    . exact j x av
   exact ih acc l2 hsub' hnd' hwf' ab a0
  | cons_cons _ hsub' =>
   rename_i l2';right;have n:Nat.ble (Nat.succ acc.length) (K+1)=true:=by
    apply Nat.ble_eq.mpr;have hl:=hok_u.1.1.1.2;simp only [List.length_append,List.length_reverse,List.length_cons] at hl;omega
   have m:(w::acc).reverse++l2'=acc.reverse++(w::l2'):=by simp
   have ae:d5 (w::acc).reverse=d5 acc.reverse+w.c:=by
    rw [List.reverse_cons,gR];change d5 acc.reverse+(w.c+0)=_;omega
   have af:Nat.sub (g9 K lanes - d5 acc.reverse) w.c =
     g9 K lanes - d5 (w::acc).reverse:=by
    rw [ae];exact Nat.sub_sub _ _ _
   have l:∀ x ∈ (w::acc).reverse,d1 M e lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact h x ha
    . exact ak
   have hwf_l2':∀ x ∈ l2',d1 M e lanes x:=fun x hx=>j x (hsub'.subset hx);have t:(g9 K lanes - d5 (w::acc).reverse)&&&g4 lanes.length =
     g4 lanes.length:=by
    apply eH au ai l hwf_l2'
    . rw [m];exact hok_u.1.1.1.2
    . rw [m];exact hok_u.1.1.2
   have u:Nat.lor (b9 true acc.reverse) w.s1=b9 true (w::acc).reverse:=by
    rw [List.reverse_cons,A4];change (b9 true acc.reverse)|||w.s1=(b9 true acc.reverse)|||(w.s1|||0);simp
   have k:Nat.lor (b9 true (w::acc).reverse) (b9 true ws)=2^e.length - 1:=by
    apply Hf hsub' l j;rw [m];exact i
   simp only [n,e5,↓reduceIte,T6,af,e9,t,Nat.beq_refl,u,k];have hnd':(((w::acc).reverse++ws).map V.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using aa
   have hwf':∀ x ∈ (w::acc).reverse++ws,d1 M e lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using o
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [m];exact ab) (by rw [m];exact a0)
   simpa [m] using hres
theorem fD {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List V}
  {A req:List ℕ}
  (t:u9 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,Y p.1 A (p.2 - 1))
  (ac:(q2 m60 guard binit K req M inpw).all
   (fun s=>!g3 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K req:=by
 have hchk0:=t;unfold u9 at t;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e9,q5,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at t
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,af⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,k⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=t
 have al:target≠0:=fun he=>by simp [he] at ht0_b
 have ak:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=q3 M target (List.range e8)
 have aa:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Bo M target (List.range e8)
 have i:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ g2 (d3 p.1) (d8 p.1) (target&&&p.1) (p.2 - 1) 1 (g8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨o,ah⟩,htp1⟩,am⟩,_⟩:=k p hp;have j:target&&&p.1=e0&&&p.1:=by
   rw [af,Nat.and_assoc,Nat.and_comm M p.1,o]
  refine ⟨o,?_,?_,am,?_⟩
  . rw [j];intro he;simp [he] at ah
  . rw [j];intro he;simp [he] at htp1
  . rw [j];exact hL p hp
 have f:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=fun p hp=>⟨(k p hp).1.2,(k p hp).2⟩;have n:∀ w ∈ inpw,d1 M pairs lanes w:=fun w hw=>S9 (hwf_inpw w hw);apply Ih hchk0 hL;intro l hl zs z hpor';obtain ⟨m,v⟩:=List.mem_filter.mp hl
 have h:l.Sublist inpw:=List.mem_sublists.mp m;obtain ⟨a0,ag⟩:=Bool.and_eq_true _ _ ▸ v;have q:(⟨0,binit - d5 l,l⟩:d6) ∈ q2 m60 guard binit K req M inpw:=by
  unfold q2;rw [hm60,hguard,hbinit];have h1:=Hg hK15 f inpw [] l h
   (by simpa using hnd_inpw) (by simpa using n)
   (by simpa using a0) (by simpa [hm60,hguard,hbinit] using ag)
  simpa [d5,b9] using h1
 have x:∀ w ∈ l,d1 M pairs lanes w:=fun w hw=>n w (h.subset hw);have y:(l.map V.tt).Nodup:=hnd_inpw.sublist (h.map V.tt);have htr':=k4 hpor';have hcard_l:l.length ≤ K+1:=by
  have:=n5 htr'
  rw [List.toFinset_card_of_nodup y,List.length_map] at this;omega
 have hbi:=S2 K lanes (by omega)
  (fun p hp=>⟨(f p hp).1,by have:=(f p hp).2;omega⟩)
 have hsc:=L6 x (by omega)
 have hsub_bi:=j7 lanes.length (g9 K lanes) (d5 l) hbi.1 hsc.1 (fun idx e=>by
  have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ r
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have ab:n0 (fun M'=>g8 M' A) lanes K 1 (binit - d5 l) l:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=i _ r;have hlb:=f _ r;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,g8 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;obtain ⟨u,ad,ae⟩:=List.mem_map.mp (hsub_inpw w (h.subset hw));have ai:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← ae,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [ai]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,ad,rfl⟩),h0,h1⟩))
 have h1:=Ia (avM_fn:=fun M'=>g8 M' A) al ak aa i K true 0
  (binit - d5 l) zs l y x ab hpor' z
 rw [← hngoal,← hm60,← hguard] at h1;have h2:=List.all_eq_true.mp ac ⟨0,binit - d5 l,l⟩ q;change !g3 M target ngoal m60 guard K true 0 (binit - d5 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem a8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (f:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,Y p.1 A (p.2 - 1))
  (e:(q2 m60 guard binit K req M (f3 M target lanes A)).all
   (fun s=>!g3 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K req :=
 fD (Bm f) hL e
theorem c9 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (f:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,Y p.1 A (p.2 - 1))
  (e:(q2 m60 guard binit K [] M (f3 M target lanes A)).all
   (fun s=>!g3 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K :=
 Bd (a8 f hL e)
theorem h7 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (f:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,a6 p.1 (p.2 - 1))
  (e:(q2 m60 guard binit K [] M (f3 M target lanes X)).all
   (fun s=>!g3 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a6 M K :=
 Hy (c9 f (fun p hp=>eO (hL p hp)) e)
abbrev i8 (cell target ngoal m60 guard k:ℕ) (s:d6):Bool :=
 !g3 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev A7 (cell target ngoal m60 guard k:ℕ) (q:Bool×d6):Bool :=
 !g3 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a5 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (q2 M60 GD BI K req M (f3 M T L A)).all (i8 M T NG M60 GD K)
theorem fY {K m60 ngoal:ℕ} {n:List ℕ}
  (v:a3 a9 e0 ngoal m60 0 0 K []=true)
  (q:X.all (fun x=>(Nat.land x a9==x)&&(x != 0)&&(x != a9))=true)
  (u:(q2 m60 0 0 K [] a9 (f3 a9 e0 [] X)).all
   (fun s=>n.any (fun m=>s.ws.map V.tt==B m))=true)
  (t:∀ m ∈ n,Z a9 (B m) K (B m)) :
  a6 a9 K:=by
 have hchkA:=Bm (A:=X) v;have hchk0:=hchkA;unfold u9 at hchkA;simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e9,q5,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=q3 a9 e0 (List.range e8)
 have j:∀ w ∈ f3 a9 e0 [] X,d1 a9 pairs [] w :=
  fun w hw=>S9 (hwf_inpw w hw)
 apply Hy;apply Bd;apply Ih hchk0 a4;intro l hl zs hz hp;obtain ⟨f,k⟩:=List.mem_filter.mp hl;have p:l.Sublist (f3 a9 e0 [] X):=List.mem_sublists.mp f;obtain ⟨o,r⟩:=Bool.and_eq_true _ _ ▸ k;have i:(⟨0,0 - d5 l,l⟩:d6) ∈
   q2 m60 0 0 K [] a9 (f3 a9 e0 [] X):=by
  unfold q2;have h1:=Hg (lanes:=[]) hK15 (fun _ h=>by cases h)
   (f3 a9 e0 [] X) [] l p
   (by simpa using hnd_inpw) (by simpa using j)
   (by simpa using o) (by simpa [hm60,g4,g9] using r)
  rw [hm60];simpa [d5,b9,g4,g9] using h1
 have h:=List.all_eq_true.mp u ⟨0,0 - d5 l,l⟩ i;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact eA q (t m hm) zs hz hp
abbrev aF (x:ℕ):=N (O x)
abbrev aN:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev bL:=1090785345
abbrev bR:=17452565520
abbrev dj:=8726282760
abbrev dp:=34905131040
abbrev dq:=4363141380
abbrev dr:=2181570690
abbrev ds:=0xffffffffffffffffffffffff
abbrev dt:=1056964608
abbrev du:=0x3fffffffffffffffffffffffffffffffffffff
abbrev dv:=67645734912
abbrev dw:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev dx:=0x7fffffffffffffff
abbrev dy:=0x820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev dz:=0xfffffffffffffffffffffffffffffffffffffff
abbrev ea:=0x7ffffffffffffffffffffffff
abbrev eb:=16515072
abbrev ec:=258048
abbrev ed:=788724719
abbrev ee:=0xfffffffffffffffffffffffff
abbrev ef:=0xffffffffffffffffffffffffffffffff
abbrev eg:=0xffffffffffffffff
abbrev eh:=12718920155
abbrev ei:=0x7ffffffffffffffffffffff
abbrev ej:=0xffffffffffffffffffffffffffffffffffff
abbrev ek:=66537656189
abbrev el:=0x820820820820820
abbrev em:=32220241950
abbrev en:=64340868859
abbrev eo:=31146233885
abbrev ep:=66537902141
abbrev er:=56000556580
abbrev es:=0x820820820820820820820
abbrev et:=0x20820820820820820820820
abbrev eu:=0xfffffffffffffff
abbrev ev:=33294251999
abbrev ew:=25088062935
abbrev ex:=0x20820820820820
abbrev ey:=32723558430
abbrev ez:=385971671
abbrev fa:=0x20820820820820820
abbrev fb:=0x820820820820
abbrev fc:=766774125
abbrev fd:=766958445
abbrev fe:=766955565
abbrev ff:=637686219
abbrev fg:=151038500
abbrev fh:=0x820820820
abbrev fj:=0x20820820820820820820
abbrev fk:=0x20820820820820820820820820820820820820820
abbrev fl:=0xfffffffffffffffffffff
abbrev fm:=0x820820820820820820
abbrev fo:=0x1d064e04c4d17cf2d67541528d521c09881b106889783
abbrev fp:=33806219231
abbrev fq:=0x820820
abbrev fr:=587345955
abbrev fs:=687868521
abbrev ft:=664697319
abbrev fu:=56000515620
abbrev fv:=32715694110
abbrev fw:=10537140569
abbrev fx:=0x7ffffffff
abbrev fy:=855850227
abbrev fz:=22906404885
abbrev ga:=721599211
abbrev gb:=62159588985
abbrev gc:=30072225820
abbrev gf:=30072225792
abbrev gg:=25088061463
abbrev gh:=0x20820820
abbrev gi:=0x7fffffffffffff
abbrev gj:=0x20820820820820820820820820820820820
abbrev gk:=0x20820820820
abbrev gl:=62292467770
abbrev gm:=56000544804
abbrev gn:=51690647072
abbrev gp:=12650221787
abbrev gq:=10537357337
abbrev gr:=749731884
abbrev gu:=654473703
abbrev gv:=64356331579
abbrev gw:=869216307
abbrev gx:=53448278065
abbrev gy:=31146235741
abbrev gz:=31146116957
abbrev ia:=21496079364
abbrev ib:=21481432580
abbrev ic:=11812819419
abbrev ie:=0xfffffffff
abbrev ig:=630456357
abbrev ii:=33294251968
abbrev ij:=0x820820820820820820820820820820820820820820820
abbrev ik:=0x7c18848027808c5843
abbrev il:=630607909
abbrev im:=30534533148
abbrev io:=21615386628
abbrev ip:=11108171802
abbrev iq:=922975735
abbrev ir:=754977645
abbrev it:=587348160
abbrev iu:=3591983571
abbrev iv:=234938382
abbrev iw:=0x820820820820820820820820
abbrev ix:=27262977600
abbrev iy:=822086769
abbrev iz:=596520960
abbrev ja:=318846144
abbrev jb:=117469184
abbrev jc:=65446871100
abbrev jd:=30072111132
abbrev je:=27917395584
abbrev jf:=704815146
abbrev jg:=698781737
abbrev jh:=688033833
abbrev ji:=31146235712
abbrev jj:=63250341946
abbrev jk:=61083746360
abbrev jl:=32220241920
abbrev jm:=30541873180
abbrev jn:=27269632000
abbrev jo:=23628177430
abbrev jp:=22900901205
abbrev jq:=21481422852
abbrev jr:=21481168900
abbrev js:=10739073050
abbrev jt:=0x20820
abbrev ju:=251720655
abbrev jv:=251719695
abbrev jw:=161745444
abbrev jx:=11451115
abbrev jy:=721599168
abbrev jz:=64440483900
abbrev ka:=620759397
abbrev kb:=620759360
abbrev kc:=44722196480
abbrev kd:=32212379550
abbrev ke:=31632774976
abbrev kf:=30534534940
abbrev kg:=30064772892
abbrev kh:=117469191
abbrev kk:=9664811033
abbrev kl:=0x4505d675c2ca7c18c4802780885843
abbrev km:=664694823
abbrev kn:=605028681
abbrev ko:=49085337600
abbrev kp:=32212379520
abbrev kq:=28353495040
abbrev kr:=25769902104
abbrev ks:=22554083349
abbrev kt:=0x208e49659659659618628a3
abbrev ku:=605180233
abbrev kv:=62277267130
abbrev kw:=55616679987
abbrev kx:=31632656192
abbrev ky:=30064885788
abbrev kz:=27924209664
abbrev la:=27263078400
abbrev lc:=26172456984
abbrev ld:=174762
abbrev lf:=11983725
abbrev lg:=11714604
abbrev lh:=0xffffffffffff
abbrev li:=755161965
abbrev lj:=161778212
abbrev lk:=0xffffffff
abbrev ll:=0x209249218618628a28a2
abbrev lm:=62159818809
abbrev ln:=61069066296
abbrev lp:=49073359680
abbrev lq:=44711283264
abbrev lr:=30064887580
abbrev lu:=28998219456
abbrev lv:=26843648000
abbrev lw:=21625873924
abbrev lx:=21496078340
abbrev ly:=12180345307
abbrev lz:=771943342
abbrev ma:=654313959
abbrev mb:=570564642
abbrev md:=323826880
abbrev me:=323825664
abbrev mf:=306782208
abbrev mg:=0xfffff
abbrev mh:=639259075
abbrev mi:=62174761017
abbrev mj:=53435433009
abbrev ml:=49085156160
abbrev mm:=46892494848
abbrev mo:=44711448576
abbrev mq:=40812306432
abbrev mr:=28353601536
abbrev ms:=22906404864
abbrev mt:=22900901184
abbrev mu:=20719939584
abbrev mv:=18538893312
abbrev mw:=0x71a2822042c51802431c159440e8a0
abbrev mx:=0x16301e0e105f1220a0
abbrev my:=3591983123
abbrev mz:=937393655
abbrev nc:=855641331
abbrev nd:=732868651
abbrev nf:=681574440
abbrev ng:=579477504
abbrev nh:=357827925
abbrev ni:=12247086
abbrev nj:=0x38169920751381f08d4043c56dd24b5578630d1300
abbrev nl:=61069069880
abbrev nm:=60144451640
abbrev nn:=57811402805
abbrev np:=51705585696
abbrev nq:=31632656221
abbrev nr:=31625170973
abbrev ns:=31625054045
abbrev nt:=21609095172
abbrev nv:=21481432576
abbrev nx:=21481424388
abbrev ny:=12650745883
abbrev nz:=11812819392
abbrev oa:=11106598938
abbrev ob:=9318435
abbrev oc:=3408717
abbrev od:=25438244
abbrev oe:=0xa28a288e89e79e79a59659659649248e2a28a259659659659659669a69a69a69a69a28a28a38e3
abbrev og:=0x20820820820820820820820820
abbrev oh:=0x14d05010e0cc09100f0931560540121170d575975c75a6d810708a1480c604b0098df8e28e085e
abbrev oi:=906187219
abbrev oj:=889195893
abbrev ol:=839061715
abbrev oo:=766771245
abbrev oq:=721596459
abbrev os:=687865897
abbrev ot:=605179913
abbrev ou:=587204800
abbrev ov:=285213777
abbrev ow:=218104653
abbrev ox:=161775652
abbrev oy:=100687878
abbrev oz:=145600
abbrev o0:=7722845
abbrev o3:=9664811353
abbrev pa:=62174531193
abbrev pb:=60129771576
abbrev pc:=32723558400
abbrev pd:=31632773149
abbrev pe:=31625054016
abbrev pf:=30534534912
abbrev pg:=24702186944
abbrev ph:=13962104832
abbrev pk:=11182122
abbrev pl:=1039650877
abbrev pm:=0x71d28b8a3105597411
abbrev pn:=834931825
abbrev po:=783999022
abbrev pp:=755159085
abbrev pt:=738200364
abbrev pu:=5857280
abbrev pv:=553785408
abbrev pw:=391999511
abbrev px:=391999488
abbrev py:=352322880
abbrev ra:=0x3fffffffffffff
abbrev rb:=195567
abbrev rc:=16788516
abbrev rd:=16788512
abbrev re:=11799405
abbrev rf:=10383399
abbrev rg:=0x61b65a3033c03423814044454954d43c930638834740a44b3213de36039f422463
abbrev rh:=1331205
abbrev ri:=162279
abbrev rj:=839585811
abbrev rk:=721423083
abbrev rl:=65514246013
abbrev rm:=65431146300
abbrev rn:=63250108090
abbrev ro:=620910949
abbrev rp:=596520995
abbrev rq:=59070443575
abbrev rr:=570560715
abbrev rt:=50164067200
abbrev ru:=494260253
abbrev rv:=477102108
abbrev rx:=44023582720
abbrev ry:=38177484800
abbrev rz:=369185235
abbrev sc:=31625172800
abbrev sd:=28998219483
abbrev se:=25082032151
abbrev sf:=24702185495
abbrev sg:=22906490901
abbrev sh:=218157069
abbrev si:=218103821
abbrev sj:=151038496
abbrev sk:=15032386432
abbrev sl:=0x8649249249218628a28a3
abbrev sn:=0x8239249659659618628a3
abbrev so:=6124992
abbrev sp:=50343939
abbrev sq:=191406
abbrev sr:=13312050
abbrev ss:=0x3db00118731949360d79f41c39a45d
abbrev su:=0x3104961d919c21a2982dd25b0047a2
abbrev sv:=0x2d745d21439a19348731960d79f00149618a61c3107a20041923182553db
abbrev sw:=0x22151580908f39b68319e00c01868e09a2a211011c1df04d0592e315115d
abbrev sx:=0x18741c39a45d3193583db49300179f
abbrev sy:=91542
abbrev s2:=822083633
abbrev s3:=801042479
abbrev s4:=783810606
abbrev s5:=698781696
abbrev s7:=664535079
abbrev s8:=587345920
abbrev s9:=587202595
abbrev ta:=460173312
abbrev tb:=302064768
abbrev tc:=117440519
abbrev td:=5059776
abbrev te:=3670030
abbrev tf:=3461133
abbrev tg:=1863687
abbrev th:=63366475835
abbrev ti:=53687296050
abbrev tj:=47994372096
abbrev tk:=44711280640
abbrev tm:=38168309760
abbrev tn:=31146233856
abbrev tp:=31146116928
abbrev tq:=30064887552
abbrev tr:=29630496
abbrev ts:=29451202560
abbrev tu:=29444126400
abbrev tv:=28353603200
abbrev tw:=28353601562
abbrev tx:=27262977625
abbrev ty:=25088061440
abbrev tz:=22900899861
abbrev ua:=16786436
abbrev ub:=16110121920
abbrev uc:=13958696960
abbrev ud:=10791456
abbrev ue:=0x8027c18438c5884780
abbrev uf:=0x59771d8a341128b105
abbrev ug:=143395
abbrev uh:=5324820
abbrev ui:=738197548
abbrev uj:=637689894
abbrev uk:=630458725
abbrev ul:=570566784
abbrev um:=553783329
abbrev uo:=443129856
abbrev uq:=392000983
abbrev ur:=318844928
abbrev ut:=83906565
abbrev uu:=178923
abbrev uv:=10918505
abbrev uw:=10117120
abbrev ux:=0x55b3d500118749931360d79f59c41631831251a3945dd457
abbrev uy:=61203521145
abbrev uz:=60129771520
abbrev va:=5506389
abbrev vb:=49073544000
abbrev vc:=45108338688
abbrev vd:=44034333248
abbrev ve:=44034330624
abbrev vf:=41886314496
abbrev vg:=40358903808
abbrev vh:=32715696030
abbrev vi:=32715571230
abbrev vj:=31632773120
abbrev vk:=30541873152
abbrev vl:=29444124672
abbrev vm:=28991141568
abbrev vn:=27263080000
abbrev vo:=26843649600
abbrev vp:=25082033600
abbrev vq:=24702185472
abbrev vr:=23991509014
abbrev vs:=1863680
abbrev vt:=15267266560
abbrev vu:=15036112896
abbrev vv:=15036055552
abbrev vw:=14176748352
abbrev vx:=13962052416
abbrev vy:=0xa28a28a69a699e79e68e59659659659669e28e38e3924
abbrev vz:=0x965965861861861
abbrev wc:=0x965965821861862
abbrev wd:=0x9851d21c81b3990de5632623df10658b407485301453
abbrev we:=852172850
abbrev wf:=83886405
abbrev wg:=647651366
abbrev wh:=511303710
abbrev wi:=352321557
abbrev wj:=318768320
abbrev wk:=184595147
abbrev wl:=14377014
abbrev wm:=10117158
abbrev wn:=0xffffffffffffff
abbrev wo:=0x8158548967d38d77922093833c240434144530069b
abbrev wp:=0x78c8503e224a5566dc0c480d39f2075136990818d1
abbrev wq:=0x71b65a1030425954d42891c842131e36039f3e2463
abbrev wr:=0x5d64d28e27de45c41d35831939a3db2ca1c6144040
abbrev wt:=0x2552142961932d71d20016cf68e71060d75164c79f
abbrev wu:=0x29a69a689e79e79e8a27a278e58e69658a6965927
abbrev wv:=5370040320
abbrev ww:=3994575
abbrev wx:=0x179f39a45d3193583db41c2142d71931d2255296
abbrev wy:=798912
abbrev wz:=659659
abbrev xc:=64424759100
abbrev xd:=57811619893
abbrev xe:=57797512565
abbrev xf:=52626194481
abbrev xg:=49392315264
abbrev xh:=46892497600
abbrev xi:=42540628416
abbrev xj:=40349206848
abbrev xk:=32715573150
abbrev xl:=30534533120
abbrev xm:=30072111104
abbrev xn:=30064885760
abbrev xo:=29444124699
abbrev xp:=27263078425
abbrev xq:=22900899840
abbrev xr:=22554169365
abbrev xt:=21480079380
abbrev xu:=20724920320
abbrev xv:=20406153216
abbrev xw:=20401172480
abbrev xx:=10385895
abbrev xy:=0x5d68e275c2ca450144
abbrev xz:=0x59528910340f71b8a1
abbrev ya:=0x4864c750854958a5cb
abbrev yb:=0x3db41c35939a45d318
abbrev yc:=0x2552142961d32d7192
abbrev yd:=971477049
abbrev ye:=834928689
abbrev yf:=7987230
abbrev yg:=732868608
abbrev yh:=6657600
abbrev yi:=639258627
abbrev yj:=486541149
abbrev yk:=469762076
abbrev yl:=426088000
abbrev ym:=3993615
abbrev yn:=340787220
abbrev yo:=285283392
abbrev yp:=157589504
abbrev yq:=119304192
abbrev yr:=0x3ffff
abbrev yu:=0x279e79e79e38e59659659669a78a28a38e4
abbrev yv:=0x269a69e79e79e79e79e39249658a28a28a2
abbrev yw:=0x228a2
abbrev yx:=0x8539169d82351720b
abbrev yy:=0x24924921860
abbrev yz:=7518056448
abbrev zd:=224694
abbrev ze:=208050
abbrev zf:=0x238e49249249259659659628a28a28a2
abbrev zg:=0x20820820820820820820820820820820
abbrev zh:=2929344
abbrev zi:=28679
abbrev zj:=25436196
abbrev zk:=0x65a04e08d0cf15111000c1c84d47e0
abbrev zl:=0x64160531101d7a349718b7046c3682
abbrev zm:=0x4505d62ca8027808c48438857c175c
abbrev zn:=0x44114d7598df5d32c73004043c3382
abbrev zo:=0x40c89e7065922981006476886c974b
abbrev zp:=0x40c2142921962552d71d310089e718
abbrev zq:=0x28b8027c18438858c478041159771d
abbrev zr:=0x10328989b59540f7217d979881a8dd
abbrev zt:=0x9669c39050482220a1570530d5012
abbrev zu:=0x8d11004e00c1510cf51369920781f
abbrev zv:=0x8a10814b0470060c969c390516822
abbrev zw:=0x249259659659658628a28a28a28e3
abbrev zx:=0x20820820820820820820820820820
abbrev zy:=939524152
abbrev zz:=903089525
abbrev L0:=869010675
abbrev L3:=869007411
abbrev St:=839068850
abbrev aa0:=805309488
abbrev aa1:=800852975
abbrev aa2:=798723
abbrev aa3:=788532207
abbrev aa4:=771940398
abbrev aa5:=698616425
abbrev aa6:=671252520
abbrev aa7:=664694784
abbrev aa8:=596523200
abbrev aa9:=511180830
abbrev ab0:=453097152
abbrev ab1:=374956054
abbrev ab2:=323825683
abbrev ab3:=238551054
abbrev ab4:=74898
abbrev ab5:=64356093691
abbrev ab6:=63250104378
abbrev ab7:=61203517497
abbrev ab8:=60129775160
abbrev ab9:=55616471091
abbrev ac0:=54774411315
abbrev ac1:=51705548320
abbrev ac2:=49085340480
abbrev ac3:=48330365760
abbrev ac4:=48330181440
abbrev ac5:=46182349504
abbrev ac6:=45097331328
abbrev ac7:=43620764160
abbrev ac8:=42540625920
abbrev ac9:=41876093376
abbrev ad0:=40359055360
abbrev ad1:=33806219200
abbrev ad2:=32715696000
abbrev ad3:=31625172829
abbrev ad4:=31138633536
abbrev ad5:=31138631709
abbrev ad6:=27917395610
abbrev ad7:=26850203200
abbrev ad8:=25082033623
abbrev ad9:=23622411670
abbrev ae0:=23622410262
abbrev ae1:=22906406229
abbrev ae2:=22554084693
abbrev ae3:=22554084672
abbrev ae4:=22554083328
abbrev ae5:=21632419328
abbrev ae6:=21632417796
abbrev ae7:=21632386564
abbrev ae8:=20719861760
abbrev ae9:=19629416448
abbrev af0:=17186465280
abbrev af1:=16110120960
abbrev af2:=16110060480
abbrev af3:=13958644544
abbrev af4:=11811754203
abbrev af5:=10468982873
abbrev af6:=10000355648
abbrev af7:=10000355353
abbrev af8:=10000269657
abbrev af9:=0x8e48a29659649659248a28e38e3
abbrev ag0:=0x820820820820820820820820820
abbrev ag1:=0x259659659658628a28a28a28e3
abbrev ag2:=0x259659659658628a28a28a18e3
abbrev ag3:=5857302
abbrev ag4:=9664725337
abbrev ag5:=79040
abbrev ag6:=53261
abbrev ag7:=51130368
abbrev ag8:=50344128
abbrev ag9:=183084
abbrev ah0:=167977
abbrev ah1:=16506942
abbrev ah2:=13581555
abbrev ah3:=0x9679e79e79678a3924924925
abbrev ah4:=0x9659229219669a69a18a28a3
abbrev ah5:=0x8a49259a68628a28a28a28e3
abbrev ah6:=0x8a29659659659248a28e38e3
abbrev ah7:=0x259669249669a69a18a28a3
abbrev ah8:=0x258239249659659618628a3
abbrev ah9:=0x238e49249249218628a28a3
abbrev ai0:=0x228e49659659659618628a3
abbrev ai1:=0x228a28a59659658a48a38e3
abbrev ai2:=0x218e49659659659618628a3
abbrev ai3:=0x218a28a59659658a48a38e3
abbrev ai4:=956305017
abbrev ai5:=907760083
abbrev ai6:=873680921
abbrev ai7:=855846963
abbrev ai8:=715825194
abbrev ai9:=704643114
abbrev aj0:=687868480
abbrev aj1:=671091240
abbrev aj2:=639258635
abbrev aj3:=639254538
abbrev aj4:=605179905
abbrev aj5:=605028673
abbrev aj6:=571084800
abbrev aj7:=562298913
abbrev aj8:=553650273
abbrev aj9:=528347136
abbrev ak0:=503441310
abbrev ak1:=426086400
abbrev ak2:=392000960
abbrev ak3:=370757632
abbrev ak4:=302583808
abbrev ak5:=302059712
abbrev ak6:=165969956
abbrev ak7:=161783844
abbrev ak8:=144744484
abbrev ak9:=0x9e49249249218628a28a3
abbrev al0:=0x9648649259659668a28e3
abbrev al1:=0x8e49249249218628a28a3
abbrev al2:=0x8a39249659659618628a3
abbrev al3:=0x8a28a59659658a48a38e3
abbrev al4:=0x8639249659659618628a3
abbrev al5:=0x8238e38618618a28a28a2
abbrev al6:=0x7ffffff
abbrev al7:=9318400
abbrev al8:=7454748
abbrev al9:=7190208
abbrev am0:=5767190
abbrev am1:=5592405
abbrev am2:=4792338
abbrev am3:=3933135
abbrev am4:=3407885
abbrev am5:=228855
abbrev am6:=187245
abbrev am7:=114716
abbrev am8:=0x259609669a69a18a28a3
abbrev am9:=0x258619249249228618a3
abbrev an0:=0x228619249249228618a3
abbrev an1:=0x219249218618628a28a2
abbrev an2:=0x218e38618618a28a28a2
abbrev an3:=0x1fffffffffffffffffff
abbrev an4:=[(fs,7),(ir,8),(ma,8),(lz,9),(ju,9),(tc,5),(ut,5),(sp,5),(kb,5),(ou,5),(s8,5),(jb,5),(iv,6),(jy,7),(gu,10)]
abbrev an5:=[(ld,7),(sq,8),(ri,8),(li,9),(ju,9),(ag6,5),(ug,5),(zi,5),(oz,5),(jb,5),(jh,6),(iv,6),(jy,7),(gu,10)]
abbrev an6:=[(gr,6),(lg,6),(sh,6),(tf,6),(ig,6),(oo,7),(pp,7),(jg,7),(il,7),(ui,4),(si,4),(s5,4),(il,8)]
abbrev an7:=[(ir,8),(rb,9),(ga,9),(lz,9),(ju,9),(gu,10),(845,5),(910,5),(kb,5),(oz,5)]
abbrev an8:=[(ir,9),(rb,9),(ga,9),(lz,9),(ju,9),(gu,9),(845,5),(910,5),(kb,5),(oz,5)]
abbrev an9:=B 4091
abbrev ao0:=B 4079
abbrev ao1:=B 4087
abbrev ao2:=B 3071
abbrev ao3:=B 4031
abbrev ao4:=B 3583
abbrev ao5:=B 3967
abbrev ao6:=B 2047
abbrev ao7:=B 4093
abbrev ao8:=B 4094
abbrev ao9:=B 4063
abbrev ap0:=B 2031
abbrev ap1:=B 3063
abbrev ap2:=B 3839
abbrev ap3:=B 3951
abbrev ap4:=B 3575
abbrev ap5:=B 3039
abbrev ap6:=B 3579
abbrev ap7:=B 3067
abbrev ap8:=B 4015
abbrev ap9:=B 2045
abbrev aq0:=B 4029
abbrev aq1:=B 4027
abbrev aq2:=B 3831
abbrev aq3:=B 3567
abbrev aq4:=B 3070
abbrev aq5:=B 3055
abbrev aq6:=B 2039
abbrev aq7:=B 3551
abbrev aq8:=B 4023
abbrev aq9:=B 3581
abbrev ar0:=B 3069
abbrev ar1:=B 2046
abbrev ar2:=B 3965
abbrev ar3:=B 3837
abbrev ar4:=B 3835
abbrev ar5:=B 3823
abbrev ar6:=B 3807
abbrev ar7:=B 3582
abbrev ar8:=B 2015
abbrev ar9:=B 3959
abbrev as0:=B 3935
abbrev as1:=B 3999
abbrev as2:=B 3966
abbrev as3:=B 3963
abbrev as4:=[bL,dq,dj,dp]
abbrev as5:=[bL,dj,dp]
abbrev as6:=[63,4032,ec,eb,dv,bL,dr,dj,bR]
abbrev as7:=[63,4032,eb,dt,dv,bL,dr,dq,bR]
abbrev as8:=[63,4032,ec,dt,bL,dr,dq,dp]
abbrev as9:=[63,4032,eb,dv,bL,dr,dj,bR]
abbrev at0:=[63,4032,dt,dv,bL,dr,dq,bR]
abbrev at1:=[63,ec,dv,bL,dq,dj,bR,dp]
abbrev at2:=[63,eb,dt,dv,dr,dq,dj,bR]
abbrev at3:=[63,dt,dv,bL,dr,dj,bR,dp]
abbrev at4:=[63,4032,dt]
abbrev at5:=[dr,dq,dj,bR]
abbrev at6:=[dr,dq,bR]
abbrev at7:=[bL,dq,dj,bR]
abbrev at8:=[bL,dj,bR,dp]
abbrev at9:=[63,4032,ec,dt,dr,dq,dp]
abbrev au0:=[63,4032,dv,bL,dr,dq,bR]
abbrev au1:=[63,4032,dv,bL,dr,dj,bR]
abbrev au2:=[63,4032,dv,bL,dj,bR,dp]
abbrev au3:=[63,ec,bL,dq,dj,bR,dp]
abbrev au4:=[63,eb,dt,dr,dq,dj,bR]
abbrev au5:=[63,dv,bL,dr,dj,bR,dp]
abbrev au6:=[63,4032,ec,dt,dq,dp]
abbrev au7:=[63,4032,dt,bL,dr,dq]
abbrev au8:=[ec,bL,dq,dj,bR,dp]
abbrev au9:=[dv,bL,dr,dj,bR,dp]
abbrev av3:=[63,dv,bL,dr,dq,bR]
abbrev av4:=[63,dv,bL,dr,dj,bR]
abbrev av5:=[63,dv,bL,dj,bR,dp]
abbrev av6:=[63,dt,dr,dq,dj,bR]
abbrev av7:=[dj,dp]
abbrev av8:=[bL,dq,bR]
abbrev av9:=[63,4032,ec,dt,dp]
abbrev aw0:=[63,4032,eb,dt,dj]
abbrev aw1:=[63,4032,dt,bL,dr]
abbrev aw2:=[63,4032,bL,dr,dq]
abbrev aw3:=[4032,dt]
abbrev aw4:=[dv,bL,dr,dq,bR]
abbrev aw5:=[dv,bL,dr,dj,bR]
abbrev aw6:=[dv,bL,dj,bR,dp]
abbrev aw7:=[bL,dr,dj,bR,dp]
abbrev aw8:=[bL,dq,dj,bR,dp]
abbrev aw9:=[63,dr,dq,dj,bR]
abbrev ax0:=[63,bL,dr,dq,dp]
abbrev ax1:=[bL,dr,bR,dp]
abbrev ax2:=[bL,bR]
abbrev ax3:=[63,4032,ec,dv]
abbrev ax4:=[63,4032,ec,dt]
abbrev ax5:=[63,4032,eb,dj]
abbrev ax6:=[63,4032,dt,dr]
abbrev ax7:=[63,4032,bL,dr]
abbrev ax8:=[4032,ec,dt,bR]
abbrev ax9:=[ec,dt]
abbrev ay0:=[dq,dp]
abbrev ay1:=[ec,eb,dt,dv]
abbrev ay2:=[bL,dr,dq,bR]
abbrev ay3:=[bL,dr,dj,bR]
abbrev ay4:=[63,dr,dq,dp]
abbrev ay5:=[63,4032]
abbrev ay6:=[dq,bR]
abbrev ay7:=[bL,dj]
abbrev ay8:=[63,4032,bL]
abbrev ay9:=[4032,ec,dv]
abbrev az0:=[4032,eb,dj]
abbrev az1:=[4032,dt,bR]
abbrev az2:=[dr,bR]
abbrev az3:=[ec,eb,dt]
abbrev az4:=[ec,dt,bL]
abbrev az5:=[ec,bL,dp]
abbrev az6:=[dr,bR,dp]
abbrev az7:=[dq,dj,dp]
abbrev az8:=[dq,dj,bR]
abbrev az9:=[bL,dr,dq]
abbrev ba0:=[bL,dq,dp]
abbrev ba1:=[bL,dq,dj]
abbrev ba2:=[bL,dj,bR]
abbrev ba3:=[bL,bR,dp]
abbrev ba4:=[63,ec,dv]
abbrev ba5:=[63,eb,dt]
abbrev ba6:=[63,dq,dp]
abbrev ba7:=[bL,dp]
abbrev ba8:=[4032,dv]
abbrev ba9:=a5 ek fw fu dw 32
abbrev bb0:=a5 em js jr dx 32
abbrev bb1:=a5 ed ff fg ds et
abbrev bb2:=a5 ew iu ia ef 32
abbrev bb3:=a5 eo kk jq dx 32
abbrev bb4:=a5 ed ff fg ds 32
abbrev bb5:=a5 ed ff fg ds el
abbrev bb6:=a5 gg my lx ei 32
abbrev bb7:=a5 ey ip io ds 2080
abbrev bb8:=a5 ey ip io ds 32
abbrev bb9:=a5 fy ol rd gi 32
abbrev bc0:=a5 fe ot ox eg fj
abbrev bc1:=a5 fd ku lj ee 32
abbrev bc2:=a5 gv ny np dw es
abbrev bc3:=a5 gy o3 nx ea 32
abbrev bc4:=a5 ed ff fg ds es
abbrev bc5:=a5 ev ic ib du 32
abbrev bc6:=a5 ew iu ia ef 2080
abbrev bc7:=a5 ev ic ib du 2080
abbrev bc8:=a5 fp ly lw ej fq
abbrev bc9:=a5 ez rz ua lh 32
abbrev bd0:=a5 fc kn jw dx 32
abbrev bd1:=a5 ep gq gm dz 32
abbrev bd2:=a5 ft mh od ei 32
abbrev bd3:=a5 en gp gn du fh
abbrev bd4:=a5 en gp gn du 32
abbrev bd5:=a5 iq oi rc fl fa
abbrev bd6:=a5 ii nz nv ea 32
abbrev bl0:=(em,10)
abbrev bl1:=(fr,6)
abbrev bl2:=(jh,6)
abbrev bl3:=(jy,7)
abbrev bl4:=(fz,8)
abbrev bl5:=(ld,6)
abbrev bl6:=(jm,8)
abbrev bl7:=(jg,7)
abbrev bl8:=(jf,6)
abbrev bl9:=(iv,6)
abbrev bm0:=(it,6)
abbrev bm1:=(rh,5)
abbrev bm2:=(oz,5)
abbrev bm3:=(lg,6)
abbrev bm4:=(kh,6)
abbrev bm5:=(ig,6)
abbrev bm6:=(gr,6)
abbrev bm7:=(mi,10)
abbrev bm8:=(eo,10)
abbrev bm9:=(sy,6)
abbrev bn0:=(ob,6)
abbrev bn1:=(ld,7)
abbrev bn2:=(jk,7)
abbrev bn3:=(jb,5)
abbrev bn4:=(ir,8)
abbrev bn5:=(gz,9)
abbrev bn6:=(gx,7)
abbrev bn7:=(gr,7)
abbrev bn8:=(fs,7)
abbrev bn9:=(fs,6)
abbrev bo0:=(fe,9)
abbrev bo1:=(ez,10)
abbrev bo2:=(va,6)
abbrev bo3:=(rk,7)
abbrev bo4:=(oq,9)
abbrev bo5:=(nm,7)
abbrev bo6:=(mo,6)
abbrev bo7:=(kb,5)
abbrev bo8:=(jz,9)
abbrev bo9:=(ju,9)
abbrev bp0:=(ja,6)
abbrev bp1:=(iz,6)
abbrev bp2:=(ix,7)
abbrev bp3:=(gw,9)
abbrev bp4:=(gc,8)
abbrev bp5:=(ns,10)
abbrev bp6:=(kd,10)
abbrev bp7:=(tg,6)
abbrev bp8:=(sq,8)
abbrev bp9:=(ri,7)
abbrev bq0:=(oo,7)
abbrev bq1:=(nd,9)
abbrev bq2:=(lv,5)
abbrev bq3:=(lm,9)
abbrev bq4:=(ks,7)
abbrev bq5:=(il,7)
abbrev bq6:=(gl,9)
abbrev bq7:=(ga,9)
abbrev bq8:=(ze,6)
abbrev bq9:=(wy,5)
abbrev br0:=(ww,9)
abbrev br1:=(uu,8)
abbrev br2:=(um,5)
abbrev br3:=(th,10)
abbrev br4:=(td,6)
abbrev br5:=(sh,6)
abbrev br6:=(sf,9)
abbrev br7:=(sc,10)
abbrev br8:=(s7,7)
abbrev br9:=(pg,9)
abbrev bs0:=(mm,9)
abbrev bs1:=(mf,5)
abbrev bs2:=(li,9)
abbrev bs3:=(lf,9)
abbrev bs4:=(kx,9)
abbrev bs5:=(kc,7)
abbrev bs6:=(jo,9)
abbrev bs7:=(jn,7)
abbrev bs8:=(iy,6)
abbrev bs9:=(ig,7)
abbrev bt0:=(gu,10)
abbrev bt1:=(gf,7)
abbrev bt2:=(fc,9)
abbrev bt3:=(en,12)
abbrev bt4:=(ag6,5)
lemma f6:X.all (fun x=>(Nat.land x a9==x)&&(x != 0)&&(x != a9))=true:=by decide +kernel
lemma f9:X.Nodup:=by decide +kernel
abbrev dH:List (ℕ×ℕ):=[]
abbrev dI:List (ℕ×ℕ):=[]
abbrev bQ:=[(s8,5),(s9,5),br2]
abbrev bS:List (ℕ×ℕ):=[]
abbrev bT:List (ℕ×ℕ):=[]
abbrev bU:=[(mb,5),(ul,5),(aa0,4)]
abbrev bV:List (ℕ×ℕ):=[]
abbrev bW:=[(al7,4)]
abbrev bX:=[(fr,8),(mb,5),br2,(aj8,5),(it,8),(St,8),(ou,5),(iy,7),(s9,5),(pv,5)]
abbrev bY:=[(uz,5),(kr,5),(229432,5)]
abbrev bZ:List (ℕ×ℕ):=[]
abbrev cA:=[(xq,5),(ae4,5)]
abbrev cB:List (ℕ×ℕ):=[]
abbrev cC:=[(jh,8),bn7,(lg,7),bs9,(os,5),(ah0,5),(aa6,5),br2,(nf,5)]
abbrev cD:=[(ac7,5),(tk,5),(aj0,5)]
abbrev cE:=[(gf,8)]
abbrev cF:=[(mb,5),(nf,5),(ng,5),(jf,7),(ai9,5)]
abbrev cG:=[(tn,9)]
abbrev Oj:=[bn1,(ah0,5),bm2]
abbrev Ok:List (ℕ×ℕ):=[]
abbrev Ol:List (ℕ×ℕ):=[]
abbrev Om:=[bm3,(pk,6),(3727374,6),(wm,6)]
abbrev On:=[(lg,7),(jf,7),(iv,7),(s4,8),(ni,8),(aa6,5),(mb,5),(oy,5)]
abbrev Oo:=[bt1,(xm,5),(vv,5),(kz,6)]
abbrev Op:=[(gc,9)]
abbrev Oq:=[(ph,7),bt1,(uc,5),(25776193536,5),(jd,6)]
abbrev Os:=[(mu,8),(ja,8),(je,8),br7]
abbrev Ot:=[bq9,bs1,(me,6)]
abbrev Ou:=[(la,8),(kf,9),(lr,9),(pf,7),(jp,8),(mv,5)]
abbrev Ov:=[(ad3,12)]
abbrev Ow:=[(la,7),(mr,7),(mv,5),bq2,(xw,5),(ae8,5),(kq,5),(ae9,5)]
abbrev Ox:=[(me,7),bn3,(vs,5),(pu,5)]
abbrev Oy:=[(md,9),(so,8),(px,8),(91520,5),bn3,(vs,5),(pu,5)]
abbrev Oz:=[(s8,5),(ng,5)]
abbrev Pa:=[(py,5),(vw,7),(419432000,5),(mt,7)]
abbrev Pb:=[(kf,9)]
abbrev Pc:=[(sy,8),(xo,10),(xk,10),(31138633565,10)]
abbrev Pd:=[(sy,8)]
abbrev Pe:=[(kh,8)]
abbrev Pf:=[(sy,8)]
abbrev Pg:=[(sp,5),(oy,5),(zi,5),(ag5,5),(ur,5),(ag8,5),(ab4,5),(tb,5),(90134,5),bn3,(91520,5),(24966,5)]
abbrev Ph:=[(kp,9),(lr,9),(kf,9),br7,bo1,(je,7),bp2,(ab4,5),(ov,5)]
abbrev Pi:=[(gc,9)]
abbrev Pj:=[(ky,8)]
abbrev Pk:List (ℕ×ℕ):=[]
abbrev Pl:List (ℕ×ℕ):=[]
abbrev Pm:List (ℕ×ℕ):=[]
abbrev Pn:=[(9850917,6),(620908581,5)]
abbrev Po:=[bq2,(tf,7),(ph,7),(ad5,8),(xr,8)]
abbrev Pp:=[bp4,(xr,8),(ad5,8),(am7,5),bq2,(uc,5),(gf,6)]
abbrev Pq:=[(iy,7),(wi,5),(s2,5),(wf,5),(ov,5),bo7,(py,5),(ka,7)]
abbrev Pr:=[bs6]
abbrev Ps:=[(pc,10),bl0]
abbrev Pt:=[(gc,9)]
abbrev Pu:=[(jd,8)]
abbrev Pv:=[(jl,9)]
abbrev Pw:=[(jl,8),(al8,6),(te,5),(am0,5),(jd,7),(gf,6)]
abbrev Px:=[bl0,(pc,10)]
abbrev Py:=[(ky,8)]
abbrev Pz:=[(im,8)]
abbrev Qa:=[(im,7),(iv,7),(tw,8)]
abbrev Se:=[bl8,bl9,(ui,4),(180268,4),(uj,5)]
abbrev Qb:=[(kq,5),(im,7),(xl,5),(yk,5),(lc,5),(vt,5),(xn,5),(ky,7),(15267323918,7)]
abbrev Qc:=[(fv,10),(yf,9)]
abbrev Qd:=[(vu,8)]
abbrev Qe:=[(gf,8)]
abbrev Qf:=[bt1,(ky,6),(kr,5),(vv,5),(vu,7),(jo,8)]
abbrev Qg:=[(fv,10),bl0]
abbrev Qh:=[(yf,9)]
abbrev Qi:=[(iy,7),(ou,5)]
abbrev Qj:=[bm5]
abbrev Qk:=[(rv,6),(ab3,5)]
abbrev Ql:=[(ni,8),bm6,bl9,bl8,(s4,7),(wg,7),(uj,5),(aa4,7)]
abbrev Qm:=[(am2,5),bs1,(rp,8)]
abbrev Qn:=[bp1,(ur,5),(s2,5),(s9,5),(we,7)]
abbrev Qo:=[(sr,6),bn0,(s2,5),(s9,5),(ab2,7)]
abbrev Qp:List (ℕ×ℕ):=[]
abbrev Qq:=[(sr,6),bp1,bn0,bl1,(me,6),(we,7),(ab2,7),(ob,7),(sr,7)]
abbrev Qw:List (ℕ×ℕ):=[]
abbrev Qr:=[(sr,6),bp1,bn0,bl1,(me,6),(we,7),(ab2,7),(ye,5)]
abbrev Qs:=[(im,7),(vi,8),(pc,9),(wh,9),(vt,5),(kq,5),(yk,5),(vr,7),(vk,6)]
abbrev Qt:=[bl0]
abbrev Qu:=[bl0]
abbrev Qv:=[bs6]
abbrev Qx:=[(im,6),(ky,6),(15267323904,6),(mr,6),(ae0,6),bl9,(vi,7),(tw,7),(vr,7),(503439390,7),(30534647836,7),(32715694080,7)]
abbrev Qy:=[bp4,bl6,(ae0,6),bl9,(uo,5),(kz,6),(jl,8),(fv,9),(wh,9)]
abbrev Qz:=[(ja,8),(mu,8),(ix,8),(vh,11)]
abbrev Ra:=[(wi,5),(tc,5),(ur,5),bn3]
abbrev Rb:=[(ad2,10),bp6,br7,bp5,(xo,10),bo1,(je,7),bp2,(kf,8),(lr,8),(se,9),(lc,5),(kr,5),(ae8,5),(xw,5),(ae9,5),(mv,5),(wj,5),(83220,5),(ag5,5),(pf,6),(tq,6),(469763868,6)]
abbrev Rc:=[(mj,8),(mt,8),(ka,8)]
abbrev Rd:=[(oy,5),bs1]
abbrev Re:=[(kh,8),(ja,8),(ur,5),(ag8,5),(wj,5),(tc,5),(369190294,8),(385877463,8),(oy,5),(tb,5)]
abbrev Rf:=[(fs,8)]
abbrev Rg:=[(ka,7)]
abbrev Rh:=[bo7,bm6,(uk,8),(ow,7),(pt,6),(si,4)]
abbrev Ri:=[(ow,6),bn8,bn7,(pt,7)]
abbrev Rj:=[(ka,8)]
abbrev Rk:=[bn8,(aj1,5),(nf,5),(aj7,5),(wf,5),bo7,(ka,7)]
abbrev Rl:=[(pb,7),(vc,7),(kz,7),(ti,7),(pk,7),(sr,7)]
abbrev Rm:=[(fr,8)]
abbrev Rn:=[(318846163,9)]
abbrev Ro:=[(it,8)]
abbrev Rp:=[(fr,8)]
abbrev Rq:=[(iy,8)]
abbrev Rr:=[(iy,7),(ou,5),(s2,5),(wj,5),(yo,5)]
abbrev Rs:=[(me,7)]
abbrev Rt:=[(ow,7),bs9,bn7,(re,8),bn4,(nf,5)]
abbrev Ru:=[(jz,10),(jc,10)]
abbrev Rv:=[bm6,bm5,(os,4),(si,4),(am4,4)]
abbrev Rw:List (ℕ×ℕ):=[]
abbrev Rx:=[(zh,5),(yh,4),br4]
abbrev Ry:=[bn4,bm6,bm5,(oc,6),bq0,(re,7),(am4,4),bn7]
abbrev Rz:=[bn4,bm6,bm5,(oc,6),bq0,(re,7),(am4,4)]
abbrev Sa:=[(jg,8)]
abbrev Sb:=[bp8,(am6,7),(62415,7),bp9,br1]
abbrev Sc:=[bp8,(am6,7),(62415,7),bp9]
abbrev Sd:=[(aa3,9),bt2,bo3,(s4,7),(am3,7),br8]
abbrev Sf:=[(kc,8),(jc,9),bo8,(yd,9),(xd,10),(tk,5),(rx,5),(os,5),br2,bm3,(ko,11),bo6,bl2]
abbrev My:=[(kc,8),(jc,9),bo8,(yd,9),(xd,10),(tk,5),(rx,5),(os,5),br2,bm3,(mj,7),(ln,7),(s2,5),bo6,bl2]
abbrev Sq:=an6
abbrev Sr:=[bm6,bm3,br5,(tf,6),bm5,bq0,(pp,7),bl7,bq5,(ui,4),(si,4),(s5,4),(jg,8)]
abbrev Ss:=an6
abbrev Su:=[bm6,bm3,br5,(tf,6),bm5,bq0,(pp,7),bl7,bq5,(ui,4),(si,4),(s5,4),bn7]
abbrev Sv:=[bm6,bm3,br5,(tf,6),bm5,bq0,(pp,7),bl7,bq5,(ui,4),(si,4),(s5,4)]
abbrev Mz:=[(kc,8),(jc,9),bo8,(yd,9),(xd,10),(tk,5),(rx,5),(os,5),br2,bm3,(lm,10),bn2,bo0,bo5,bo6,bl2]
abbrev Sg:=[(nn,10),(ad0,8),(53435633713,8),(il,8),(sg,9),(wv,5),bm1,(ab7,7)]
abbrev Sh:=[(nr,10),bm8]
abbrev Si:=[(am7,5),bt4,(am1,7),(tf,7)]
abbrev Sj:=[(am7,5),bt4,(am1,7)]
abbrev Sk:=[bl4,bl6,bp4,(lc,5),(uh,5),(mv,5),bq2,(jn,8),(xp,8),(ru,9),bm8]
abbrev Sl:=[bl4,bl6,bp4,(lc,5),(uh,5),(mv,5),bq2,(jn,8),(xp,8),(ru,9),(gf,6)]
abbrev Sm:=[(pd,11)]
abbrev Sn:=[bm8]
abbrev So:=[(ob,7),(sr,7),(9320640,7),(td,7),(212211,8),(4793472,5)]
abbrev Sp:=[(ru,10)]
abbrev Sw:=[bq3,bs5,bn2,bo5,bs7,bn6,bl7,(xf,4),(ak1,4)]
abbrev Sx:=[bl6,bl4,bm8,(nr,9),(vj,9),bo8,bq3,bo0,(ko,9),bm7,(la,6),br5,bl2,bo6,(im,6),(ks,6),(tz,6)]
abbrev Mw:=[bl6,bl4,(eo,9),(nr,9),(vj,9),bo8,bq3,bo0,(ko,9),bm7,(la,6),br5,bl2,bo6,(im,6),(ks,6),(tz,6),(mj,7),(ln,7)]
abbrev Mx:=[bl6,bl4,(eo,9),(nr,9),(vj,9),bo8,bq3,bo0,(ko,9),bm7,(la,6),br5,bl2,bo6,(im,6),(ks,6),(tz,6)]
abbrev Sy:=[(jp,9),(ml,10),(gb,10),(kw,10),(fc,10),(vh,11),(ep,12)]
abbrev Sz:=[(fs,8)]
abbrev Ta:=[(lq,8),(ai4,9),(mj,7),(ln,7),(os,5),(ac7,5)]
abbrev Tb:=[(jd,7),bq4,bo2,(tp,7),(26850100800,4)]
abbrev Tc:=[(vq,8),(xu,8),bs1,(pu,5),(ms,6),(xv,6)]
abbrev Td:=[(tg,8)]
abbrev Te:=[bs9,(aa2,5),(xx,9),bp1,bq9,bm1,bt0,(aa8,8),(rp,8)]
abbrev Tf:=[bs9,(aa2,5),(xx,9),bp1,bq9,bm1,bt0]
abbrev Tg:=[(rp,9)]
abbrev Th:=[(km,10)]
abbrev Ti:=[(rp,8),(aa8,8),(xx,9),bm1,(vs,5),bn0,(wm,6),br8,bq5]
abbrev Tj:=[(rm,10),(jc,10)]
abbrev Tk:=[(nh,8),bm5,(pn,7),(13897077,7)]
abbrev Tl:=[(jd,7),bq4,(ac4,7),(re,7)]
abbrev Tm:=[(ml,9),(jc,9),bt2,(zz,9),(rl,10),(pa,10),bq4,bm5]
abbrev Tn:=[(lp,9)]
abbrev To:=[(fc,10)]
abbrev Tp:=[(fs,8)]
abbrev Tq:=[(ml,10)]
abbrev Tr:=[(lq,7),bn8,(oj,8),(rm,9),(nn,9),bm6,(re,7)]
abbrev Ts:=[(jp,9),(nn,10)]
abbrev Tt:=[bp5,bp2,bl4,bl6,bs4,bn5,(yn,5),bo2,(fz,9)]
abbrev Tu:=[bp5,bp2,bl4,bl6,bs4,bn5,(yn,5),bo2]
abbrev Tv:=[(nq,11)]
abbrev Tw:=[(kx,10)]
abbrev Tx:=[(nh,9)]
abbrev Ty:=[bp5]
abbrev Tz:=[(kf,8),bl6,bl4,(lp,8),(gb,9),bt2,bq0,bn6,(oc,6),bo2,(jd,7),bs8,(ix,6),(kg,6),bn5,bs4,bq4,(nh,8)]
abbrev Ua:=[(kf,8),bl6,bl4,(lp,8),(gb,9),bt2,bq0,bn6,(oc,6),bo2,(jd,6),bs8,(ix,6),(kg,6),bn5,bs4]
abbrev Ub:=[(ve,5),(10918464,4),(44034165312,4)]
abbrev Uc:=[(pk,6),bn0,(uv,7),(10750569,4),bq9,(11451072,7)]
abbrev Ud:=[(gl,10),(km,10),(xi,11),(ek,12),bo8,bs3,(ac3,9),(pa,10),bn2,bo5,bn8,(vd,7)]
abbrev Ue:=[(613416996,4),bo7,(562300992,5),(aj7,5),(aj8,5),(ka,7)]
abbrev Uf:=[(11980845,9)]
abbrev Ug:=[(lf,10)]
abbrev Uh:=[(yo,5)]
abbrev Ui:=[br7,bp2,(jn,8),bs4,(ms,6),(gf,6),(yl,7),(tp,7),(ad7,7),(ji,9)]
abbrev Uj:=[br7,bp2,(jn,8),bs4,(ms,6),(gf,6),(yl,7),(tp,7)]
abbrev Uk:=[bn9]
abbrev Ul:=[br1,bq9,(170601,6),bn0]
abbrev Um:=[(170601,6)]
abbrev Un:=[bm1,bl7,bs9,(aa5,7),(698784320,7),bs3,(li,10),(uv,7)]
abbrev Uo:=[(fe,10)]
abbrev Up:=[bt2,bs3,bo0,bm1,bm3,(tf,6),bm5,(uv,7),bl7,(s5,4)]
abbrev Uq:=[bo0,(al8,6),(rv,6),(ye,5),(ru,9)]
abbrev Ur:=[bo0,(al8,6),(rv,6),(ye,5)]
abbrev Us:=[(ry,8),bq6,(ts,9),bq1,bp3,br3,bm7,bs5,bn2,bo5,bs7,bn6,bl7,(gx,8)]
abbrev Ut:List (ℕ×ℕ):=[]
abbrev Uu:=[(uo,6)]
abbrev Uv:=[(ry,8),bq6,(ts,9),bq1,bp3,br3,bm7,bs5,bn2,bo5,bs7,bn6,bl7,(jn,8),(gx,8)]
abbrev Uw:=[(ry,8),bq6,(ts,9),bq1,bp3,br3,bm7,bs5,bn2,bo5,bs7,bn6,bl7,(gl,10)]
abbrev Ux:=[(ry,8),bq6,(ts,9),bq1,bp3,br3,bm7,bs5,bn2,bo5,bs7,bn6,bl7,(ac0,10)]
abbrev Uy:=[(ry,8),bq6,(ts,9),bq1,bp3,br3,bm7,bs5,bn2,bo5,bs7,bn6,bl7,(xf,4)]
abbrev Uz:=[(jc,10),bl0,(fe,10),(ke,11),(gv,12)]
abbrev Va:=[bt1,(ph,6),(vx,6),(yh,4),(ad7,7),(xm,5)]
abbrev Vb:=[(lu,10)]
abbrev Vc:=[(ft,11),(nh,8),(md,8),bp3,(am0,5),(uh,5),(am2,5),bs1,(pn,7),(so,7),(pn,8),(pw,9)]
abbrev Vd:=[(ft,11),(nh,8),(md,8),bp3,(am0,5),(uh,5),(am2,5),bs1,(pn,7),(so,7)]
abbrev Ve:=[bp2,(jk,8),(pn,8),(gx,8)]
abbrev Vf:=[(pa,11)]
abbrev Vg:=[(fz,9),(gz,10),bl0,(ke,11),(sd,11),(mz,12),(ab5,12),(md,8),(wh,9)]
abbrev Vh:=[bt1,bq2,(uc,5),(xn,5)]
abbrev Vi:=[(ae2,9)]
abbrev Vj:=[(gc,9)]
abbrev Vk:=[(jd,8)]
abbrev Vl:=[(ji,10)]
abbrev Vm:=[(jd,7),bq4,bm1,(uh,5),(ji,9)]
abbrev Vn:=[(nn,10),(gy,11),(ke,11),(fd,11),(gv,12),bq4,(gx,8),(aa5,7),(ae2,9)]
abbrev Vo:=[(vf,9),bs6,(rf,9),(wl,9),(ac0,10),(mq,7),(ti,7),(24702091287,8),(53687296000,5),(ug,5),(uw,5)]
abbrev Vp:=[bl1,bn0,(wm,6),bm4,bp7,bp1,br8,bq5,(wg,7),(aa7,7),(uj,5),(yq,5),bm1,(rp,8)]
abbrev Vq:=[bl1,bn0,(wm,6),bm4,bp7,bp1,br8,bq5,(wg,7),(aa7,7),(uj,5),(yq,5),bs9]
abbrev Vr:=[bl1,bn0,(wm,6),bm4,bp7,bp1,br8,bq5,(wg,7),(aa7,7),(uj,5),(yq,5)]
abbrev Wc:=[(mr,6),(je,6)]
abbrev Vs:=[bl0,(ke,11),(gy,11),(ep,12),(ek,12),(gv,12),bq4,(nh,8),(md,8),(km,9),(wh,9),br0,bq6,(jx,9),(lu,9),(fd,11),(xi,11),bn2,bn6,(am1,7),(13962104845,7),(11448363,7),(20406153235,7)]
abbrev Vt:=[(il,8),(rf,9),(it,8),bm1,bq9,(fr,8)]
abbrev Vu:=[bp0]
abbrev Vv:=[(ye,5)]
abbrev Vw:=[bn9,bl2,bl5,bl8,bl1,bm0,bo3,bl3,(wk,6),br1,(pv,5)]
abbrev Vx:=[bn9,bl2,bl5,bl8,bl1,bm0,bo3,bl3,(wk,6),br1]
abbrev Vy:=[bn8,bl2,bl5,bl8,bl1,bm0,bo3,bl3,(wk,6),(s9,5),(sp,5)]
abbrev Vz:=[bn9,bl2,bl5,bl8,bl1,bm0,bo3,bl3,(wk,6),bo4]
abbrev Wa:=[bn9,bl2,bl5,bl8,bl1,bm0,bo3,bl3,(wk,6)]
abbrev Wb:=[(la,6),(ix,6)]
abbrev Wd:=[bs0,(nl,8),(ab8,8),bq7,(tu,9),(uz,5),bo6,bn9,bl5,bl8,(vn,7),(tv,7)]
abbrev We:=[(nl,8),(ab8,8),bq7,(tu,9),(uz,5),bo6,bn9,bl5,bl8,(vn,7),(tv,7),(jj,10),(44711451200,7),(ac6,6)]
abbrev Wf:=[(nc,7),(pn,7),(L3,6)]
abbrev Wg:=[bs0,bo4,bn8,bn1,(pv,5),(ul,5),(uy,8),(rn,8),(gb,10),bm2]
abbrev Wh:=[bs0,bo4,bn8,bn1,(pv,5),(ul,5),(uy,8),(rn,8)]
abbrev Wi:=[(kw,10),(iy,7),(vm,8),br1,(pv,5),(vo,6)]
abbrev Wj:=[(xo,10),bp2,(je,7),(fy,9),(uy,8),(rn,8)]
abbrev Wk:=[(kw,10),(fy,10)]
abbrev Wl:=[bs0]
abbrev Wm:=[bo4]
abbrev Wn:=[(gb,10)]
abbrev Wo:=[bq3,(xh,9),(tu,9),bn1,(ti,7),(jj,10)]
abbrev Wp:=[(gb,9),bq3,(xh,9),(kv,9),(jj,9),(tu,9),bq7,(mu,6),bn9,bl5,bl1,bq8,bp0,(tx,7),(vn,7),(ad6,7),(tv,7),(nc,7),(ab0,7),(uy,8),(rn,8)]
abbrev Wq:=[(vf,9),(zd,9),(gl,10),bm8,bt3,(mq,7),(pu,5)]
abbrev Wr:=[(fz,9)]
abbrev Ws:=[(rb,10),(gb,10),(rt,10),(kv,10),(rl,11),(mz,12),(oj,8),(zd,8),(rm,9),(gu,9),(50163878784,7),(771754926,7)]
abbrev Wt:=[bo4,(jv,9)]
abbrev Wu:=[(rb,10)]
abbrev Jp:=an8
abbrev Jq:=an7
abbrev Jr:=an7
abbrev Js:=an8
abbrev Jt:=[bn4,(rb,9),bq7,(lz,9),bo9,(gu,9),(845,5),(910,5),bo7,bm2]
abbrev Ju:=an4
abbrev Jv:=an4
abbrev Jw:=[bn8,bn4,(ma,8),(lz,9),bo9,(tc,5),(ut,5),(sp,5),bo7,(ou,5),(s8,5),bn3,bl9,bl3,(jv,9)]
abbrev Jx:=[bn8,bn4,(ma,8),(lz,9),bo9,(tc,5),(ut,5),(sp,5),bo7,(ou,5),(s8,5),bn3,bl9,bl3,(jv,8)]
abbrev Jy:=an4
abbrev Jz:=[bn1,bp8,(ri,8),bs2,bo9,bt4,(ug,5),(zi,5),bm2,bn3,bl2,bl9,bl3,bt0,(ag8,5)]
abbrev Ka:=an5
abbrev Kb:=[bn1,bp8,(ri,8),bs2,bo9,bt4,(ug,5),(zi,5),bm2,bn3,bl2,bl9,bl3,(jv,9)]
abbrev Kc:=[bn1,bp8,(ri,8),bs2,bo9,bt4,(ug,5),(zi,5),bm2,bn3,bl2,bl9,bl3,(jv,8)]
abbrev Kd:=an5
abbrev Ke:=[bo4]
abbrev Kf:=[(jv,9)]
abbrev Kg:=[bt0]
abbrev Kh:=[bt0]
abbrev Ki:=[bl3,bp8,bq7,bo9,bn4,bm0,bm4,bl9,(158118,6),(ka,6),(lz,9),bs2,(jv,8)]
abbrev Kj:=[bl3,bp8,bq7,bo9,bn4,bm0,bm4,bl9,(158118,6),(ka,6),(lz,9),bs2,(184595136,5)]
abbrev Kk:=[(ir,9)]
abbrev Kl:=[(ir,9)]
abbrev Km:=[(fc,10)]
abbrev Kn:=[bm2,bl5,(zh,5),br1,(uv,7)]
abbrev Ko:=[bm2,bn1,(zh,5)]
abbrev Kp:=[bm2,bl5,(zh,5),(11451072,7)]
abbrev Kq:=[bs2,bs3,bt2,bo7,(845,5),(pt,6),bn9]
abbrev Kr:=[bp5,bp6,(ed,11),(ac2,11),bt3,(pt,7),bs3,(kp,9),(fd,11),(sq,9)]
abbrev Ks:=[bo1,bp5,(66572251070,11),(ed,11),(ad1,11),(ac2,11),bt3,(kg,7),(xg,8),(ak0,9),(gb,9),(kv,9),bs3,br9,(ji,9),(lu,9),(ac5,9),(fd,11),(rn,8),(am6,7),bo3,(tx,7),(ul,5),(ab4,5),(1365,5),(1430,5),(pf,6),(pt,6),bl5,(ac6,6)]
abbrev Kt:=[bo4,(yj,9),(ym,9),(yf,9),(nh,9),(fc,10),(o0,10),(ru,10),bn7,(rv,7),(zy,5)]
abbrev Ku:=[(wl,9),(pk,7),(229432,5),(am7,5),bm3,(3727374,6)]
abbrev Kv:=[(zd,9),(ri,8),(212211,8),(ug,5),(zi,5),bm2,(ag5,5)]
abbrev Kw:=[(257982,10),(am5,10)]
abbrev Kx:=[(22906492245,11)]
abbrev Ky:=[(mu,8)]
abbrev Kz:=[(ag3,8)]
abbrev La:=[(fz,9)]
abbrev Lb:=[(fz,9)]
abbrev Lc:=[(ag3,8)]
abbrev Ld:=[bl4,(se,9),(vq,8),(pw,9)]
abbrev Le:=[bo1,(gg,11)]
abbrev Lf:=[(ae1,10),(357913941,10)]
abbrev Lg:=[bs6,bo1]
abbrev Lh:=[(jp,8),(jo,8),(24702186967,11),(ms,6)]
abbrev Li:=[(nh,9)]
abbrev Lj:=[bo1]
abbrev Lk:=[(uq,11)]
abbrev Ll:=[(ka,7)]
abbrev Lm:=[(ro,8),(nc,8)]
abbrev Ln:=[bo1]
abbrev Lo:=[bm4,bl1,bm0,bp0,bs8,bq8,bm9,(ro,7),(ma,7),bp9,(fy,9)]
abbrev Lp:=[bm4,bl1,bm0,bp0,bs8,bq8,bm9,(ro,7),(ma,7),bp9,(am5,10)]
abbrev Lq:=[bm4,bl1,bm0,bp0,bs8,bq8,bm9,(ro,7),(ma,7),bp9,(zd,8)]
abbrev Lr:=[bm4,bl1,bm0,bp0,bs8,bq8,bm9,(ro,7),(ma,7),bp9]
abbrev Ls:=[(jp,9)]
abbrev Lt:=[(25088062912,11)]
abbrev Lu:=[bs6]
abbrev Lv:=[bp0,bl4,br9,br6,(ad8,10),bm9,(7633661952,6),bp7,(sg,9),(uq,10)]
abbrev Lw:=[bs0,(vb,10),(rt,10),bm8,(kx,10),bl0,(vh,11),(ew,12),(tj,7),(vk,7),(vg,7)]
abbrev Lx:=[(af1,9),(yj,9),(jv,9),(ae1,10),(jc,10),bm8,(oc,7),(lp,8)]
abbrev Ly:=[(kp,9)]
abbrev Lz:=[(ta,8),(px,8)]
abbrev Ma:=[bt1,(je,7),(vq,8),(33294124992,9)]
abbrev Mb:=[(je,8)]
abbrev Mc:=[(jl,9)]
abbrev Md:=[(kz,7),(kp,8),(vq,8),bq2,(xw,5),br4,(tp,7),(ae3,5)]
abbrev Me:=[(lq,7),(jj,10),(jc,9),bo8,(oj,8),(ek,12),bs0,bo4,(zd,8),(937390135,11),(xc,9),(12516335,11),(ac4,7),(47982840576,6),bn1,bm6,bm3,(vc,7),(am6,7),(ac9,7),(nl,7),(ab9,7),(xj,6),(rx,5),(45801799680,5),(ai9,5),(ah0,5)]
abbrev Mf:=[bn7,(jv,8),(ni,8),bo0,bl8,(yg,7),(ym,8),bq1,(fe,10)]
abbrev Mg:=[bn7,(jv,8),(ni,8),bo0,bl8,(yg,7),(ym,8),bq1]
abbrev Mh:=[(rm,10),bp6,bl0,(51266908160,11),(ed,11),bt3,(tj,7),(tq,7),(ag9,7),bn7,(lp,8)]
abbrev Mi:=[bp6,bl0]
abbrev Mj:=[(vm,8),(lu,9),(aa2,5),(vo,6)]
abbrev Mk:=[(31138514781,8),(ad4,8),bn5,(eo,9),(ji,9),(ub,9),br9,(o0,9),(6125015,9),(sd,10),bm1,(aa2,5),(22548579669,6),(am3,7),(62415,7),br0]
abbrev Ml:=[bp6,bl0]
abbrev Mm:=[(ad9,9),bs6]
abbrev Mn:=[bl0]
abbrev Mo:=[(yf,9)]
abbrev Mp:=[bp6]
abbrev Mq:=[bl0]
abbrev Mr:=[(kp,8),bp4,(lr,8),bn5,(so,7),br6,br4,bm9,bo2,bp7,(58254,6),(ub,9),br0,br9,bm8]
abbrev Ms:=[(kp,8),bp4,(lr,8),bn5,(so,7),br6,br4,bm9,bo2,bp7,(58254,6),(ub,9),br0,br9,(af1,9)]
abbrev Mt:=[(kp,8),bp4,(lr,8),bn5,(so,7),br6,br4,bm9,bo2,bp7,(58254,6),(ub,9),br0,br9]
abbrev Mu:=[(jp,9),(vb,10),(nn,10),(kw,10),(vp,10),(li,10),(ft,11),(ev,12),(mj,7),(51254397888,9),bo3,(13897077,7),bp9,(tx,7),(16357786560,7),br6]
abbrev Mv:=[(ad1,11),(ey,11),(ed,11),(ew,12),(ev,12),bt3,(ep,12),(jl,8),(ni,8),(xg,8),bp4,(pe,8),bl4,bl6,(kf,8),bn4,(lp,8),(tu,9),br6,bp3,(wh,9),bq6,(kv,9),bq7,(ac8,9),bq3,(gb,9),bp0,br4,(me,6),(ek,12),(vh,11),(pl,10),(ad8,10),(aa1,10),(xx,9),bn5,br0,(xc,9),(jj,9),(vj,9),(L0,8),(yg,7),br8,(tx,7),(391905303,7),(kz,6),(51254590400,11),bm9,(tm,6),bm4,bq8]
lemma b6:((((((((((aF 0x60d65068e70c7516cf7136166946527576d518718a00100479f7a2 jb pu ao0 an9)&&(aF 0x75a75b44e44f1421432c82c95d45d58e08e1 s8 jb ao0 ao0))&&(aF 0x52148958f4db5c339e59230640c35844038888e7da8c240a1dc2c434774144b wv af3 ao1 ao4))&&(aF 0x6946536127577166d50a005f01e1631220e120e1cd18c2d129024f08804700614b10a0c9 wf wv ao0 ao1))&&((((aF 0x71971b71d20e28d1cf2512d018c2022c12831c52441802472c928b59359559789f8a18a3 py jb ao0 ao0)&&(aF 0x4da55849b51c59d5d95d44d60480c600908a10b14714204434e3cc3503517e085e7e27e3 te py ao1 ao0))&&(aF 0x6156536d27546977161831c12402c220528430f44e7a18e0 ou te ao0 ao1))&&(aF 0x4700614b10a0c908805f01e1631220e10a0 s9 ou ao0 ao0)))&&((((aF 0x5951142964137178922890c83c76cb84610338168580040f6517cc71b8d88a1 uh te ao2 ao1)&&(aF 0x71070a68e6886cf6c960c60675174b64d647 yn uh ao2 ao2))&&(aF 0x5d675c1504448e22ca4d465a04e3427e01c80cf00c ng yn ao6 ao2))&&(aF sv pv ng ao6 ao6)))&&((((aF 0x14b16300601e0c90e104705f10a1220880a0 um pv ao6 ao6)&&(ap0.all (fun a=>ao0.contains a)))&&(ap0.all (fun a=>ao6.contains a)))&&(aF 0x35665c4d00447e21ca3944d765d3510457e31cb3533d5312 oy yn ao5 ao2)))&&(((((((aF 0x14275a2c85d48e044e14475c2ca5d68e2450 mb oy ao5 ao5)&&(aF zn mb mb ao6 ao5))&&(aF yb xn xl ao4 ao4))&&(aF 0x7a149518960f31b00368e71064d751 xq xn ao3 ao4))&&((((aF 0x7126406866cc75e11604465c08a0d016205350754d5df09424e2e00d75456dd24b3d13e384f aj8 xq ao0 ao3)&&(aF 0x3883063c940a44b347 ut wf ao0 ao0))&&(aF 0x5a1db4dd7dc35810e7cd28f59189088c20350580480054b84a8468d68d27a2 90134 ut ao5 ao0))&&(aF 0x14275a2c85d48e044e 204850 90134 ao5 ao5)))&&((((aF 0x431018a49661c7a2 ug 204850 ao5 ao5)&&(aF 0x2022842c51802431c1 it fr ap0 ap0))&&(aF 0x2d72141d3296192255 ul ng ao6 ao6))&&(aF 0x41140f40e59759559471d71b71a28b2892881051031028a38a18a0 me iz an9 an9)))&&((((aF oh jf me ao8 an9)&&(aF 0x8508408069d69c69882382281e39139038c51751651220b20a206 iv jf ao8 ao8))&&(aF 0x10110089f89e71971850e5d158d4cc54f490493592287286 rv iv ao8 ao8))&&(aF 0x5d259714010525b1d92d821a29d19c28628b44c4118de8a3 oc rv ao8 ao8))))&&(((((((aF 0x1550140d61130570922c91882ca2c77436026c470164568070f60e65074d6d168c8e17a08e28df ka oc ao0 ao8)&&(aF mw iy ka ao0 ao0))&&(aF 0x44e5d475a7c788a8c878680b849142 se fy ar5 ap0))&&(f5 se 10 14 ar5))&&((((f5 fy 10 14 ap0)&&(aF 0x24c85e5466d23d80c029058a71654d85f6c73d32590c12ce8e05c875445a1426cf6c96d55d174b uz xq ao4 ao3))&&(aF 0x8413cd0d96df55324788541111d72359728b6c03cc8580de55224670489c80281a kr mb ao4 ao5))&&(aF 0x45044c5d65d275c7582ca2c61441408e28de uw pu an9 an9)))&&((((aF 0x38f40e40d1570120951140d305615d01811b05a0990dc14b0060490c810708a8218a089f 229432 uw an9 an9)&&(ap6.all (fun a=>ao4.contains a)))&&(ap6.all (fun a=>an9.contains a)))&&(aF 0x64d1df6cc3d825e8460c05527512e368e2207102a2 iy pb ap8 ap6)))&&((((aF 0x39051669c04708a10800614b0c9822 ka iy ap8 ap8)&&(aF 0x1a15809b11c0dd0594945d25d530844638940a3cb3471420c044e3cc7a08de8e1 jh ka ar1 ap8))&&(aF 0x6957546d67136576122092c82ca2c708314214414138f44e45044d81b8da85c8997dd7987e18a08e28df nf xt ao0 ao1))&&(aF 0x2db1585da8d945c1834827813042551922548533d62d720980738a82136238f aj0 nf ao6 ao0))))&&(((((((aF 0x19748b79d61132300549418831a78e6200021d37d97cd25654a85c6d03e20c41923db84f ae4 aj0 ao3 ao6)&&(aF 0x7c084688c8d28180c710d1530996c870e75428f2d51442ca5905d675c8e25d1 vg ms ao9 ao3))&&(aF 0x16301e0e105f0a0122 ig vg ao8 ao9))&&(aF 0xc085e6d83cc552246 gr ig ao8 ao8))&&((((aF 0x64d85e0c02466cc5523d871075168e gf ms ao4 ao3)&&(aF 0x2551922142961d32d7 tq gf ao4 ao4))&&(aF 0x8139f20780d69951310342128988f71b59531e463 je tq ao2 ao4))&&(aF 0x4c758a5cb486549508 kz je ao2 ao2)))&&((((aF 0x2962dc2101c426218a1945da18e4c25604882d72d16456e360b1d31cd0df00725524f78918c kg kz ao7 ao2)&&(aF 0xc804708910b14a0063c23413834054443003e035f3a142346231e5545976da71d ag9 kg ao8 ao7))&&(aF ya lg ag9 ao8 ao8))&&(aF oh aa6 ag7 ao8 an9)))&&((((aF 0x8c58c47434415c02c285d85c3d955825a8a341f59e2a05915d054f30d48c18e4931d428b187 tk aa6 ao6 ao8)&&(aF mx os tk ao6 ao6))&&(aF 0x3db35841a31939c45d5434c05824815045c53c930638834740a44b3e135e42031f3a2463 mf wf an9 ao0))&&(aF 0x8cd4505ce74c2d114f8531565546d22570d579975c6da19d01b7c78ca8487867cb0498817c41427808c57c381f863 rx mf ao6 an9))))=true:=by decide +kernel
lemma c8:((((((((((aF mx ah0 rx ao6 ao6)&&(aF 0x15b01809a05911c0dd5d52c98e144f nf nf ao8 ao0))&&(ar1.all (fun a=>ao8.contains a)))&&(ar1.all (fun a=>ao6.contains a)))&&((((aF 0x8d01004e10c0d114f51349655781979c7da89885d8db7c788a8087868cb84981f7a2863 gl fe ap6 ar1)&&(aF 0x145d41c3db31935839a79f2d72962551931d2214 gb gl aq3 ap6))&&(f5 gb 10 14 aq3))&&(aF 0x7c18c5780884843802 tm fr ap0 ap0)))&&((((aF wr mu tm ap7 ap0)&&(aF 0x39a3583db45c41d3194d25d61c62ca0401447de8e2 ja it ap7 ap0))&&(aF 0x2551922141d32962d7 aj1 nf ao0 ao0))&&(aF 0x8027c18438c58847808147d38558d7896792 ac7 aj1 ao0 ao0)))&&((((aF wr je lq ap7 ap0)&&(aF 0x5f01e1631220e10a0 fs lq ap0 ap0))&&(aF 0x3417d91d33c50d185d6e325754b38008c81869e2125060c43d06dc86255624a3c385b255 gf fs aq7 ap0))&&(aF 0x8c44437415c02c27dc35b4d81da42159e2a054c24e194 jf jf ao6 ao8)))&&(((((((aF 0x74114d4598df5d32c76c50d13dd86355724b0c03cc6d885e5522466c40d03dc86255624a3c36cf68268e ai9 ug ao6 ao5)&&(aF 0x80538168050320445f75e5e12e231949b19c50e5d13cd48c54f2502142d7253192595296287 tn ai8 as1 ap0))&&(aF 0x6c570474364168060286381e3d138c2572962d51d3212194 fs gr ao0 ao8))&&(aF 0x39a4193db45d31c35830d3101010045085875495cb48a4c649349689f7a2 pk fs an9 ao0))&&((((aF 0x2141922962552d71d3 ld pk an9 an9)&&(aF 0x38c34f1570920550140d311615d0180db09a05911c14b0860490080c710a81e7e1 ah0 uw an9 an9))&&(aF 0x3cc38f2d72522151941d32962dd21819b25a1d929c0c008385e821 oz uw an9 an9))&&(aF 0x8d11000e04c0d114f0131160540921570d521929c19a1d825d2db04710a0880060cb1490010020c581f7a0863 s4 uu ao8 an9)))&&((((aF 0x4c748658a5495cb508 kz je X X)&&(aF 0xe105f5d64501628c42ca75c5d244c8de1402c67581630a0 pk kz X X))&&(aF 0x160d31979f1934877512d77102966cf25568e214 fs pk X X))&&(aF 0x3d138c5575120dd09815b01a05911c24b20686381e pt fs X X)))&&((((aF 0x6d80c050858a5cb5464894c73cc85e ig pt X X)&&(aF 0x3cc5526d82460c085e gr ig X X))&&(aF 0x41c39a45d3593db318 lg gr X X))&&(aF 0x7947d38128978d685561a71d30e41118828b002105 xv mq X X))))&&(((((((aF 0x78c19e8502623ca5566dc0c480d21f38751369908124e3e08485546da0c284f2618d12e3 vx xv X X)&&(aF 0x1630a00e101e12205f7576946d5612716653 ow vx X X))&&(aF 0x51a49855b59c5dd4d9 oc ow X X))&&(aF 0x3d53944164533173522c718b14100530d31175961d8df7a3 58254 oc X X))&&((((aF ya 3727374 58254 X X)&&(aF 0x19e2a21df2202612e3 td xv X X))&&(aF 0x60a68874b6477066c93104960047a2 me td X X))&&(aF 0x44c1d32962142d219725505911c09a15801d0db8de ze me X X)))&&((((aF 0x4c700431048a19661c7a25cb549508 ob ze X X)&&(aF 0x10040c71889e592286 sr ob X X))&&(aF zt wm sr X X))&&(aF 0x45044e44c5d65d45d275c75a7582ca2c82c61441421408e28e08de ng mf an9 an9)))&&((((aF 0x1d12cc18f24e28d2102971d22d519421325665d65865b65a71920b2861c90450400430421017e37de7e17e089f tb ng ao7 an9)&&(aF 0x8a10814b0470060c969c3901160941570530120d5084822 oy tb ao8 ao7))&&(aF 0x1428e075a44e5d42c8 mb oy ao8 ao8))&&(aF 0x5951142964138977124090481ca3477cb64610304438180568034f8516cc71b65c79d8a17e2 eo po ap2 ao8))))&&(((((((ar6.all (fun a=>ap2.contains a))&&(aF 0x3cc85e2465526d80c03cd85f2475536d90c1 xm ae4 ao4 ao3))&&(aF 0x6cd8503ce54c2510cf7138968548922971157dc6da7d81dd05b04780a0c88460cb0897c17847828808458838e27a0 kq mf ao4 an9))&&(aF 0x2556c908421668a51c3908221d36476946882d774b192606 vv kq ao4 ao4))&&((((ap4.all (fun a=>ao4.contains a))&&(aF 0x65a0427ce1c83604d478c71b10388f2894215958d1 jl jl ap1 ap4))&&(aF 0x7172921134148956e325e0df3e02d815945a00730808d gc jl ap1 ap1))&&(aF 0xce00c11008f15104d8547928968158d77d32486da gc gc ap5 ap1)))&&((((aF 0x3c938840a34744b3068438028847c18c578085b81a89c7d98dd798 ph oc ao9 ao8)&&(aF 0x4c75085cb48658a549 jd kg ao1 ao7))&&(aF wo gf jd ao9 ao1))&&(aF 0x2551d31922142d729625b1d919821a2dd29c 910 te ao7 ao1)))&&((((aF ue sk 910 ao7 ao7)&&(aF 0x8097877c68cb84888a3a131f35e4633e042238f30d51549369b619083001 uc sk ao9 ao7))&&(aF wo 25776193536 xt ao9 ao1))&&(aF zm gf lg X X))))=true:=by decide +kernel
lemma c1:((((((((((aF 0x2556cf19260c21468e2967101d364d2d7751 pf gf X X)&&(aF 0xda6c23ce8482605540597c701878611c88a15d8cb kg pf X X))&&(aF 0x5cb50854948658a4c7 jd kg X X))&&(ao9.all (fun a=>a==bR||ap5.contains a)))&&((((at7.all (bR::ba1).contains)&&(ao9.all (fun a=>a==dq||ar6.contains a)))&&(ba1.all (dq::ay7).contains))&&(ao9.all (fun a=>a==bL||as1.contains a))))&&((((ay7.all (bL::[dj]).contains)&&(ao9.all (fun a=>a==dj||aq7.contains a)))&&([dj].all (dj::[]).contains))&&(aF 0x8028055016803832048e05df75e4612e275a49931b19c5ce5114cd48c4cf1d05532562c8247 rt eo ao6 ao9)))&&((((aF 0x41171d8a328b105597 ad2 rt ao2 ao6)&&(aF ss sc ad2 ao2 ao2))&&(ap7.all (fun a=>ao2.contains a)))&&(aF 0x75c8028c48857808437c180888a8cb7868497c78148d68977928557d3450 la jh ap5 ar1)))&&(((((((aF 0x68e6cc71060f75164d55268860670a6c974b6470c085e6d8 fz gc ap1 ap1)&&(aF 0x6414c77d36c20da5488542603ce70458a8967455cb8d70c06d884625255e3cc6c3 kf fz ap5 ap1))&&(aF 0xce00c11008f15104d8547928968158d77d380878688a8498cb7c78606da lr gc ap5 ap1))&&(aF 0x8097c77868cb84888a38f51509b05901815d0da11c pf kg ao9 ao7))&&((((aF 0x4d15cc54f50e48d5904974d21dd2d825b21a19929c18b1c60450407e37de wy ng ao1 an9)&&(aF 0x58a5085cb4c7486549 mf tb ao1 ao7))&&(aF 0x30e7d38967948128d785505911c01a09815d0db7c788a8087868cb8497a0 jo md ao9 ao1))&&(aF wx jp jo ao9 ao9)))&&((((aF 0x6cf60c68e71064d751 lc kr ao4 ao4)&&(aF 0x28959540372189b10f18a49630462279c01030061e34165f4457633826a0 mv lc ao2 ao4))&&(ap5.all (fun a=>ao9.contains a)))&&(ap5.all (fun a=>ao2.contains a))))&&((((aF 0x1a0980db15c11d0590940120d51161570531882ca00214430e4507a08e2 sy it aq4 ap0)&&(aF 0x19a49b01c79d3192540d68573d308a80b38788540180e78c84f8908d18cd7e3 mt ka ao3 ao0))&&(aF 0xc685e6d82405523cc08a82269c20451639024785f6d90c15533cd0cb8636dd2455573d1 im mt ao4 ao3))&&(aF 0x1422c875a5d444e8e0 ln im ao4 ao4))))&&(((((((aF 0x28959570342189b10f1ca4d66443627dc05060031e3182c75d374145f8d914d6823a039a mr ln ao2 ao4)&&(aF 0x41c39a45d49331960d00179f1873db la mr ao2 ao2))&&(aF 0x28b71d8a310559741128771989f10159340d lv rx ao2 ao6))&&(aF 0x7e104334f4d51c965b7e30453514d71cb65d xw lv ao2 ao2))&&((((aF 0x10328989b59540f7217d900418a79c49631062279881a8dd ae8 kq ao2 ao4)&&(aF zr kq kq ao2 ao4))&&(aF 0x89758b71d4112a310529488871a40e5a01027d37c7792786855849 ae9 ng ao2 ao6))&&(aF 0x51669c3908040a220a8c57c1843780 jv vl ap2 ao2)))&&((((aF 0x41a34230e3083e045471970160d4076df75329840018c25e2d259b7432cf4495615d511c7621565e3 md jv an9 ap2)&&(aF 0x3106536166947127576d518a0047a2 jb pu an9 an9))&&(aF 0x31049661c18a0047a2 vs pu an9 an9))&&(aF su so px an9 an9)))&&((((aF zp 91520 vs an9 an9)&&(aF 0x88d71010e70c59128f8536d60d42925572557d97dc05a89885d1db78788a0087c688b7c98018048000c58038df862 xo ak2 ao2 an9))&&(aF 0x71a5941080060c908a14b04740e8a0 wi py ao0 ao0))&&(aF 0x19a01c49d31b79928258540388150b3898074558d384d ov wi ao3 ao0))))&&(((((((aF 0x1d22002982cc25e6566847506e25015cd55f14e0e03e3 py ov ao7 ao3)&&(aF 0x8121950769339f80d51a50829c58a42200519d48b6173237910c02585466d23de84c3e1 vw iz aq0 ap0))&&(aF 0x1a161578948f31b00321e69280650c3980802a071488858e41a1027167101df65364d2e3757751 419432000 xm ao3 ao4))&&(aq0.all (fun a=>ao7.contains a)))&&((((aq0.all (fun a=>ao3.contains a))&&(aF 0x81b09851921c39d7834811843057d51d635788940b3e3 kf pe aq4 aq0))&&(aF 0x45d4571c63587de0406524cc3db3d54d935341c41639a394 31138633565 xk aq4 aq4))&&(aq4.all (fun a=>ao2.contains a))))&&((((aF 0x4c758a5cb486549508 kp jl ar0 ap1)&&(aF 0x2141922962552d71d3 lr gc ar0 ap1))&&(aF 0x4c750858a5cb0c06d854625285e3cc kf fz ar0 ap1))&&(aF 0x38108d69981f51320708539169d82351720b3823c3300404 kh fr ap3 ap0)))&&((((aF 0x5940c910808a04714b00640e71a8a0 ja kh ap3 ap3)&&(aF 0x6c36c964164768408a21c51639082220068609851238c81e74574b sy ja ar2 ap3))&&(aF 0x71689c8908847548da5ce4421602c86577dd4d13450631cb61379948d30101f1876d585b84f84331231800c780 yz fr as0 ap0))&&(aF 0x8087c78498cb78a8865024c15435c54845805204df5615e35a249e31061c sy yz as2 as0))))=true:=by decide +kernel
lemma c3:((((((((((aF zl sp mb ao5 ao5)&&(aF 0x47a218a31061c496 zi 90134 ao5 ao5))&&(aF 0x1c118431000a49661c7a200531118b49761d7a3180243202 ag5 204850 ao5 ao5))&&(aF 0x64160531101d7a349718b70040c11889e5922867046c3682 ur ug ao5 ao5))&&((((aF 0x3497c64cb64804a3214a36200225516ce0d075415609c ag8 sk ao5 ao7)&&(aF 0x4d534f1e10437c965b2a219e2e3220 ab4 kr ao5 ao4))&&(aF 0x1c128271a1085948a040e2c5180243 tb oy ao5 ao5))&&(aF 0x4c14d94df5c55dd5e350038c09869e81220680439051c0a269620a68338f81b521095209 uw ug ao5 ao5)))&&((((aF 0x7d94df00531179d4a361718b81a52000330f49b62179518989c5a2 jb uw ao5 ao5)&&(aF 0x1c11d928211a7085948a040e70429c2c52dd18019824325b 91520 90134 ao5 ao5))&&(aF 0x1d921a29c2dd19825b 24966 oy ao5 ao5))&&(ao5.all (fun a=>a==63||as2.contains a))))&&((((at4.all (63::aw3).contains)&&(ao5.all (fun a=>a==dt||ap3.contains a)))&&(aw3.all (dt::[4032]).contains))&&(ao5.all (fun a=>a==4032||ar2.contains a))))&&((((((([4032].all (4032::[]).contains)&&(aF 0x18128d2192df25378589181d85710c0980d239c3d651b ez ez ao7 ao5))&&(aF 0x70840b58710688939d51909881b5cd14c8cf0527d5783 ix kg ao2 ao7))&&(aF 0x8858c47c38417808028dd89c85b7d979881a8a37e141134f5974d528b1c9 kr mb ao9 ao8))&&((((aF 0x2a219e1e125f2202e304334f65b4d5 ab4 kr ao7 ao9)&&(aF 0x70689e29810059240c68864774b6c9 ov ov ao2 ao3))&&(ar0.all (fun a=>ao2.contains a)))&&(ar0.all (fun a=>ao7.contains a))))&&((((aF 0x2021c118024375c2c445014a8e25d6 ja fr aq5 ap0)&&(aF xy mu tm aq5 ap0))&&(aF xy ix lq aq5 ap0))&&(aF 0x546533521d77d66550da6d93d825d85c0a00df39e2230a206100e3cd19101010804700628b08a0c91420c1 gc pe ap7 aq0)))&&((((ar4.all (fun a=>ap2.contains a))&&(aF yx ky pb ap6 ap6))&&(aF 0x3c930734644b40838a79f8a049359461971a001102 lv sk an9 ao7))&&(aF 0x110cc14f04e08d1104975524d40dd15801b09a05911c14b0060c904808710a0050c07a385e7e0 tf iz aq1 ap0))))&&(((((((aF 0x5524d45570c00420c52461c824b41c3d835a39931d45b42245e3a035f3e332134e ph iz aq1 ap0)&&(aF 0x88d10e70c59128f8532960d46d255725579901a6dd19b7c788a04878684b7c98010c58038df xp px ao2 an9))&&(aF 0x7c98d578381b88f34a45630439c0461520982d321951d ad5 xp an9 ao2))&&(aF 0x39030e0530960141121570d569c61a20a1880040028227a0 9850917 13844532 an9 an9))&&((((aF rg yq ab3 X X)&&(aF 0x4d064e04c1d17cf6535166940922178151d921c75a1582dd8db2ca1068890841427838228e0 uj yq X X))&&(aF 0x39a31935b45d3dc41840d30f00100300418718918a49349549679f7a17a2 620908581 uj X X))&&(aF 0x45030e7d38d679481289785505915c01a09811d0db04710a08800614b0c97c18848027808c58438e27a0 xr il an9 an9)))&&((((aq1.all (fun a=>an9.contains a))&&(aF yc sq ni X X))&&(aF sx ir sq X X))&&(aF 0x8c57808438027c1884 lp ir X X)))&&((((aF wd jm lp X X)&&(aF yb gc jm X X))&&(aF 0x3d53943564134573123c938840a34744b30604435065c7e2 am7 te an9 ao1))&&(aF 0x3c930734644b38840a79f493619001 uc sk an9 ao7))))&&(((((((an9.all (fun a=>a==bL||aq1.contains a))&&(at7.all (bL::az8).contains))&&(an9.all (fun a=>a==dj||ap6.contains a)))&&(az8.all (dj::ay6).contains))&&((((an9.all (fun a=>a==dq||ar4.contains a))&&(ay6.all (dq::[bR]).contains))&&(an9.all (fun a=>a==bR||ap7.contains a)))&&([bR].all (bR::[]).contains)))&&((((aF 0x48d19000e79160f5532560d46128576d56d91dc05a7dd24710888b0c180585f li eo ao3 an9)&&(aF 0x527c03584c664c1de7d61c465c04a3504e21538c14595c774d2df09480239a8080d58433db849 pc li ao5 ao3))&&(aF 0x75a1422c85d444e8e0 s2 wi ao0 ao0))&&(aF mw ov wf ao0 ao0)))&&((((aF 0x75c5d62ca1444508e2 kb py ao0 ao0)&&(aF 0x1d46527d705635519a79d01c31b2e016246124e0d008a jp oj ao3 ao0))&&(aF 0x3db41c1c64d20407de35864c45d39a ad9 jp ao5 ao3))&&(aF 0x4c750858a5cb486549 jo ad9 ao5 ao5))))=true:=by decide +kernel
lemma c7:((((((((((ar9.all (fun a=>ao5.contains a))&&(aF 0x4d97c71425da8c87542e044e00449c78a6161a23100c05588466d225e3cc55b849 jd fs aq2 ap0))&&(aF ue xg sq X X))&&(aF 0x28b8a341159771d105 kp xg X X))&&((((aF ya jl kp X X)&&(aF 0x1630a00e111e02205f74b6886c970660a64759240c rv vx X X))&&(aF 0x3db35931839a45d41c3c934730638844b40a al8 rv X X))&&(aF xz am0 te ao1 ao1)))&&((((ao1.all (fun a=>a==dj||ap4.contains a))&&(at5.all (dj::at6).contains))&&(ao1.all (fun a=>a==dq||aq2.contains a)))&&(at6.all (dq::az2).contains)))&&((((ao1.all (fun a=>a==bR||ap1.contains a))&&(az2.all (bR::[dr]).contains))&&(ao1.all (fun a=>a==dr||ar9.contains a)))&&([dr].all (dr::[]).contains)))&&(((((((aF 0x8d51068c21180f11371229789501919d79b1478c97c3 em em ao2 ao1)&&(aF 0x5493db58a41c4c61d20407de35864c5cb45d50839a pc sc ao2 ao2))&&(aF 0x64d08569139d82351720b6cf60c710 im pb aq3 ap6))&&(aF 0x60330901b19578f4a170140711929388d59f88a41668038609821280c51e74244815a2d48ce5e0 tw St ar7 ap0))&&((((ar7.all (fun a=>ao4.contains a))&&(ar7.all (fun a=>ao8.contains a)))&&(aF 0xc185f2476cd3d955371068e60c751 yk 90134 ao4 ao5))&&(aF 0x8451620a69c390822 vt kq ao4 ao4)))&&((((aF yb ky im ao4 ao4)&&(aF 0x1421446066477486c968a70b44e4506126537146d57566978e08e2 jf 58254 X X))&&(aF 0x69d08551739120b823 iv jf X X))&&(aF 0x6d50d46d62533d785260900884a18730b7867431423c43014458c068f44e7508cd80c71b85989879f os 3146508 X X)))&&((((aF 0x6c570474364168060286381e3d138c55751224b206 ui os X X)&&(aF 0x38c38f34e1570920150540d311615d05809b0da01911c14b0c604900808710a81e8217e0 180268 al7 X X))&&(aF 0x60d65068e70c7516cf49349671961c18718a00100479f7a2 pp aa4 X X))&&(aF 0x2003816835048051c63473886494ca7cb34c60f4907914d271589765885d7de 14176748365 pp X X))))&&(((((((aF 0x3db35839a31941c45d0404d23c930638834740a44b7de34c 15267323918 14176748365 X X)&&(ao4.all (fun a=>a==63||ar7.contains a)))&&([63,ec,dt].all (63::ax9).contains))&&(ao4.all (fun a=>a==dt||aq3.contains a)))&&((((ax9.all (dt::[ec]).contains)&&(ao4.all (fun a=>a==ec||ap6.contains a)))&&([ec].all (ec::[]).contains))&&(aF 0x70141f28788d1195937434612c98cf15b5d51428e02c844e75a5d474045e2c68cc1585d2 jj fv ao6 ao4)))&&((((aF yx fv jj ap2 ao6)&&(aF zu nh md ao8 an9))&&(aF 0x5e34a056151e5a24df1887456026c368070464130e jp nh ao0 ao8))&&(aF 0x89741271311429545e75f1602e135805a1db40a44b3063470083093cc0ce0c0 rf jp ao5 ao0)))&&((((aF 0x38108d69981f5132073c50d16dd86355724b40010c71889e592286 yf rf ap2 ao5)&&(aF 0x2152541d62932d71920890c804a10714b00608304480f84e7d088d8d178c69b65c vu ky ar6 ap6))&&(as0.all (fun a=>ao5.contains a)))&&(aF sv xj mq X X))))&&(((((((aF pm mt xj X X)&&(aF 0x608a82269c20451639004714b0c9 tz mt X X))&&(aF 0xc085e39a45d3593d831b41c552246 ky tz X X))&&(aF 0x7c78488cb78688a8097d38148d77928968558600c23ce6da vv sk ao9 ao7))&&((((aF 0x8028c57c178084388451a5dd4d949855b59c vu iv ao9 ao8)&&(ao9.all (fun a=>a==dr||as0.contains a)))&&(at6.all (dr::ay6).contains))&&(aF 0x8954142961132977128c94482ca1477467c334214464080f45068c79b75c8e2 kd em ao4 ao9)))&&((((aF 0x4c74865cb54950858a em kd ao4 ao4)&&(aF 0x58a5085cb4874c654941c39a45d3193583db59050e5d14cd48c54f00179f wl oj an9 ao0))&&(aF 0x8d05010e00c0d114f1130960540121570d569969c6dd20720a24b0c581f822863 yf wl ao8 an9))&&(aF 0x70365574960f6a105614a0100a25c748d51f8c878e191 im im ao0 ao4)))&&((((aF 0x88a8c880b7c784678975a6d889080e8d17cd78c84f8968d48177d38527951420c0 vi nc ao0 ao0)&&(aF fo s7 il X X))&&(aF 0x6d85522460c03cc85e s4 s7 X X))&&(aF rg px aa9 X X))))=true:=by decide +kernel
lemma b8:((((((((((aF su so px X X)&&(aF 0x2ca1c818745c35a41d3193983db30e30d1560541170130920d50020018e27e079f ma so X X))&&(aF mw nc ma X X))&&(aF 0x8cb7868497c788a808 ab9 nc X X))&&((((aF 0x85e6d85520c03cc246 ab6 ab9 X X)&&(aF 0x3456447c34c01c241d89b59829a3e355e2605cc2ce194 tw ab6 X X))&&(aF 0x70141f28788d1195936833a120980f09b51560031e745463 vr tw X X))&&(aF 0x7d314275a2c88d45e044e896792855 we vr X X)))&&((((aF zt wg we X X)&&(aF 0x5d675c4508c41622ca8027c1843780 pc po X X))&&(aF 0x4c75085cb48658a549 am2 ab4 ao1 ao7))&&(aF 0x7867c780884988a8cb xu md ao1 ao1)))&&((((aF xy ry xu ao1 ao1)&&(aF 0x2201df19e2e32a2261 aa8 ry ao1 ao1))&&(aF 0x14b0060c908804710a rp aa8 ao1 ao1))&&(aF zl iz ob X X)))&&(((((((aF 0x1894953037a161b00f404341445382 mv lc ao3 ao4)&&(aF 0x70c65e6866d274036238a3d64448078538c12542c25c3 ur mv ao0 ao3))&&(aF 0x10304915b01508f1212812d919320d29f7042ca75c6166901626005d850c5de68245a4608dd zy lc ao8 ao4))&&(aF 0x300161b6197a179f30f30d495493189187 s2 zy ao8 ao8))&&((((aF 0x4400365c61b7e27a135030f4d64951ca189 s9 zy ao8 ao8)&&(aF 0x11c09a49701d3116057a318b05949561b30f0037a1189018 ab2 we X X))&&(aF 0x2ca5d61448e275c450 it ja X X))&&(aF 0x14b0060c908804710a fr it X X)))&&((((aF 0x31149701d1580db09a05911c14b0060c908804710a0057a3 ob iz an9 an9)&&(aF 0x44c5d205911c09a15801d0db04710a08800614b0c91408de sr me an9 an9))&&(aF 0x2149578319b30960f11e59288029840670c1632dd44b12205f1d93470a021a388 ye ve X X))&&(X.all (fun a=>a==ec||an9.contains a))))&&(((([63,ec,eb,dt].all (ec::ba5).contains)&&(X.all (fun a=>a==63||ao8.contains a)))&&(ba5.all (63::[eb,dt]).contains))&&(X.all (fun a=>a==dt||ao0.contains a)))))&&((((((([eb,dt].all (dt::[eb]).contains)&&(X.all (fun a=>a==eb||ao1.contains a)))&&([eb].all (eb::[]).contains))&&(aF fo xx gw X X))&&((((aF 0x41140f59759571d71b28b2898857808c38027c18448638a1 pg xx X X)&&(aF 0x78c6128503e224a6d655c0c480d39f2076935190818d1757 16357848000 pg X X))&&(aF 0x5dd51a4984d959c55b ub 16357848000 X X))&&(aF 0x5f0a001e0e1163122 ww ub X X)))&&((((aF 0x6d5694716653757612 ju ww X X)&&(aF 0x1d92dd21a25b10040c29889e592706 ak0 ju X X))&&(aF 0x5494c758a4865085cb wh ak0 X X))&&(aF 0x6c964760674b68870a6cf64d60c75168e7106d5653612757694716 vt sk ao0 ao7)))&&((((aF 0x64360969574f72100709314d11f78a8168d02122cc5ce kq lc ao0 ao4)&&(aF 0x6d80c02465523cc85e yk wi ao0 ao0))&&(aF 0x8487c78098cb88a7866c26416837457046005604df5215e35a249e54e4cd50f5d159048c6946536d5757716612 vk kg X X))&&(aF 0x6946136527577166d539a31935845d41c3db79f20e18d1cc2d129024f001 jo jp an9 ao0))))&&(((((((aF 0x7e11c904334f65b4d5 ae0 ky X X)&&(aF 0x4e14835db50958f65e5d260075868670c36359770545d38b4117e24d664435c80a7d005f3590870a068239a uo ve X X))&&(aF 0xc085e6d83cc552246 im tz X X))&&(aF 0x71a88240e1082a05947c17c771828040c88611e5928438498c58cb mr iv X X))&&((((aF 0x8482220a39069c516 15267323904 mr X X)&&(aF 0x8508069d69882381e39138c51751220b206 vi ab6 X X))&&(aF 0x1191470130df08d41a4483143e074a6166e219726355e 503439390 vr X X))&&(aF 0x8508408169d69c69982382281f39139038d51751651320b20a207 si os X X)))&&((((aF 0x55b49851a4d959c5dd am4 si X X)&&(aF 0x120c009804610c15e0d654451c4ca0d05e205324121924d2df0946c26ce7605573c56dd24b0d10e33d5843 30534647836 pp X X))&&(aF 0x7c07818028438c48857867c780884988a8cb64c60d68e6cf7507117d27938148558d6897 32715694080 pp X X))&&([63,ec,eb,dt,dv,dr,dq,dj,bR].all (ec::at2).contains)))&&((((X.all (fun a=>a==dv||ao9.contains a))&&(at2.all (dv::au4).contains))&&(au4.all (eb::av6).contains))&&(av6.all (dt::aw9).contains))))=true:=by decide +kernel
lemma b5:((((((((((aw9.all (63::at5).contains)&&(X.all (fun a=>a==dj||ao4.contains a)))&&(X.all (fun a=>a==dq||ap2.contains a)))&&(X.all (fun a=>a==bR||ao2.contains a)))&&((((X.all (fun a=>a==dr||ao5.contains a))&&(aF 0x1d32962141922d7255 vh ey X X))&&(aF 0x1d32d7214255192296 kd em ao2 ao2))&&(aF 0x179f18760d3194936cf71068e751 ns kd ao2 ao2)))&&((((aF 0x10171940759389f28d38844b3063c9 ez ez ao2 ao5)&&(aF 0x2552961d32142d7192 kf jm X X))&&(aF 0x2962142551922d71d3 lr gc X X))&&(aF zk tc jb ao0 ao0)))&&((((aF 0x21150c80f08d69019779501361629d89b1198c91477c3 pw pw ao2 ao0)&&(aF 0x6c38556417d370489668020609881238c51e7458d7 se pw ao2 ao2))&&(aF zr lc lc ao2 ao4))&&(aF 0x42159528988f71b10331e3a035f463 kr kr ao2 ao4)))&&(((((((aF 0x59540f72188310929b65f64164749631062278400a19c01e18060676374574b6a0682688 wj kq ao2 ao4)&&(aF 0x2962142551922d71d3 83220 uh ao2 ao2))&&(aF 0x40758888b10670939381709269545f15e76130160364f ag5 ab4 ao2 ao7))&&(aF 0x2551922142961d32d7 tq gf X X))&&((((aF 0x21a29825b19c2dd1d959210040c89e 469763868 ow X X)&&(ao2.all (fun a=>a==dt||aq5.contains a)))&&([63,4032,ec,dt,dv].all (dt::ax3).contains))&&(ao2.all (fun a=>a==4032||ar0.contains a))))&&((((ax3.all (4032::ba4).contains)&&(ao2.all (fun a=>a==63||aq4.contains a)))&&(ba4.all (63::[ec,dv]).contains))&&(ao2.all (fun a=>a==dv||ap5.contains a))))&&(((([ec,dv].all (dv::[ec]).contains)&&(ao2.all (fun a=>a==ec||ap7.contains a)))&&(f5 fp 12 14 aq5))&&(aq5.all (fun a=>ao2.contains a)))))&&(((((((aF 0x7c788a8087868cb849 mj iy ap8 ap8)&&(aF 0x39044e5165d469c75a7c780a8c878688b8497c18c4882780805843 mt iy ap8 ap8))&&(f5 xe 10 14 ap8))&&(aF pm wj ou ao0 ao0))&&((((aF 0x7d534f4e16430491db1c164789670470a7926006068d774574b814682688 mf kr ao5 ao4)&&(ap3.all (fun a=>ao5.contains a)))&&(aF yc 369190294 ab1 ap3 ap3))&&(aF 0x18e01048f79160d2141920962158176932480ca84b6c70c288570186075f6da 385877463 ab1 ap3 ap3)))&&((((ap3.all (fun a=>ao0.contains a))&&(f5 ez 10 14 ap3))&&(aF 0x21168c38f50e08d8102576d25150d385619d69b01979c2091478ca0837c4821 ow iz ap2 an9))&&(ar5.all (fun a=>ao0.contains a))))&&((((ar5.all (fun a=>ap2.contains a))&&(aF 0x5630de3df6e026251d09839921c1524532d63011841d0 gr vg ao4 ao9))&&(aF 0x25524f1d31cd2d72d121420e19218c296290 pt gr ao4 ao4))&&(aq3.all (fun a=>ao0.contains a)))))&&(((((((aq3.all (fun a=>ao4.contains a))&&(aF 0x61b0034951897a130f aj7 nf ao0 ao0))&&(ao0.all (fun a=>a==bL||ap8.contains a)))&&(as4.all (bL::az7).contains))&&((((ao0.all (fun a=>a==dj||aq3.contains a))&&(az7.all (dj::ay0).contains))&&(ao0.all (fun a=>a==dq||ar5.contains a)))&&(ay0.all (dq::[dp]).contains)))&&((((ao0.all (fun a=>a==dp||ap0.contains a))&&([dp].all (dp::[]).contains))&&(aF ik ml fc ao0 ao0))&&(aF 0x3093554034613db38f00a05616241c0901d22de31820c5df35950d45d81139a pb ln an9 ao4)))&&((((aF ik vc pk an9 an9)&&(aF zm kz pk an9 an9))&&(aF 0x44c7d38968148d279785505911c09a15801d0db7c788a8087868cb8498de ti me an9 an9))&&(aF 0x60d71064e68c7516cf1932961d42122d725569961a20718800100279f7a0 gb gl ao0 an9))))=true:=by decide +kernel
lemma c5:((((((((((aF 0x41929871d11c89b59a4472c610b14a8c95c83df8de8a30e25603011004823935d259744c411 318846163 ai7 aq5 ap0)&&(aF zn fr fr ap3 ap0))&&(aF 0x60a68874b7076466c931c39a45d4193583db4964930040017a279f yo tb ao0 ao7))&&(ax1.all (bL::az6).contains))&&((((ao0.all (fun a=>a==dr||ap3.contains a))&&(az6.all (dr::[bR,dp]).contains))&&([bR,dp].all (dp::[bR]).contains))&&(ao0.all (fun a=>a==bR||aq5.contains a))))&&((((aF 0x7c77868cb88a849808 kw fy ao0 ao0)&&(aF 0x6d56947166537576126cf68e71064d75160c ow oc ao8 ao8))&&(aF 0x14d4502ce74c8d15cf0d35d62546d285701975c19a79d04714a0480067cb0c91018c414278088584389f8e0 jg ta ao6 an9))&&(aF 0x7c188541171d12359728b780843802 jn jg ao2 ao6)))&&((((aF 0x3417d930401018a49679c6223c50d124b55785d6e338281a gx jn ao3 ao2)&&(aF 0x4c73cc6d885e5460c02525cb50858a nl gx ao4 ao3))&&(aF 0x14911500302109b04f2ca2d618416221c1d08c61527808187cc74721380109f69968d5cb51d21139a re nl ao8 ao4))&&(aF ue ml fc ao9 ao8)))&&(((((((aF 0x7544531522d68d539909821c81b3df0de26204c1d0106 jc ml ao4 ao9)&&(aF 0x3db35945d39a31841c jz jc ao4 ao4))&&(aF 0x7c18c5780884843802 kc jg ao6 ao6))&&(aF 0x6c96474963107a200460a19c74b688 zh uo X X))&&((((aF wp tp al9 X X)&&(aF 0x1628c44505d62ca75c0a00e101e05f re tp X X))&&(aF ik ml fc X X))&&(aF uf kx ml X X)))&&((((aF 0x2621841d02d621c3e030234e4541c835a7837cf8d57db04c1520584d14dd64d xc kx X X)&&(aF 0x5084c75495cb58a486 jz xc X X))&&(aF 0x64d75160c7106cf68e jc jz X X))&&(aF 0x160d31979f1934877512d768e2146cf255710296 am6 s4 X X)))&&((((aF 0x54b85d6e32450d73d150681869e20009238c0c95434c77d94c108a69c82250421639081a af2 nc X X)&&(aF 0x5f0a001e0e1163122 am3 af2 X X))&&(aF 0x3d539441631345735218700161979f 62415 am3 X X))&&(aF 0x1c82c93423814433c54043007e08e14d45d565a75b ri 62415 X X))))&&(((((((aF 0x7da05b1dd4dc35878e00f1914908824c11032855844808087c788980b50a7868545958978e0 vm il ao3 an9)&&(aF 0x8432ca5d68c416275c4507807c1802 uu vm ao3 ao3))&&(X.all (fun a=>a==bL||ao3.contains a)))&&([bL].all (bL::[]).contains))&&((((aF 0x401c664c60d68e6cf7107516126536946d57167576587de aa3 rb X X)&&(aF 0x6411d36c53d10dd86325754b60230e01a7a0194488704296 rk s4 X X))&&(aF fo xd aa1 X X))&&(aF ik ko fe ar8 ar1)))&&((((aF ss la mr X X)&&(aF 0x2ca5d61448e275c4502c75d31418df75944d mo la X X))&&(aF mx jh mo X X))&&(ar8.all (fun a=>ao6.contains a))))&&((((aF 0x88a8088cb7c778684989080e8d17cd78c84f8968148d77d3792855 mj iy ao0 ao0)&&(aF 0x76161570364968f5de5804c650c8857cb81104a09020d ln ln ao0 ao4))&&(aF 0x160d31979f4931877517106cf68e lm jj ao6 ao6))&&(aF 0x1401447466476886c960a70b44c4505d25d671875c8de8e2 yg al9 X X))))&&(((((((aF 0x74c5cf2ce14d8d06d22540d385619a01979c08780a7c4 jg yg X X)&&(aF 0x8028c57c1780843884 kc jg X X))&&(aF 0x2141d32922571962d581a7d989885d79c8db08e04d10c0d101014f nl kc X X))&&(aF 0x4c74865cb58a549508 jk nl X X))&&((((aF 0x3883063c940a44b347 sh ow X X)&&(aF 0x3c938840a34744b306 tf oc X X))&&(aF zo ak1 yh X X))&&(aF 0x45044e5d65d475c75a2ca2c81441428e28e0 s5 ak1 X X)))&&((((aF 0x60d19000e79148f6531d60546127d765571929c11a19889d1db8872ca1487868cb7c910114480580389f863 ad0 uu ao3 an9)&&(aF mx il ad0 ao3 ao3))&&([ec,bL,dj,dp].all (dj::az5).contains))&&(az5.all (ec::ba7).contains)))&&((((X.all (fun a=>a==dp||ao6.contains a))&&(ba7.all (dp::[bL]).contains))&&(aF 0x41c39a45d3593db318 nm jk X X))&&(ao6.all (fun a=>a==dt||ap0.contains a)))))=true:=by decide +kernel
lemma b7:(((((((((([dt,dv,dj].all (dt::[dv,dj]).contains)&&(ao6.all (fun a=>a==dv||ar8.contains a)))&&([dv,dj].all (dv::[dj]).contains))&&(aF 0x64d75168e00360f31b7a1495189710 nn jz ao3 ao4))&&((((aF zv ma nc ao0 ao0)&&(aF 0x49b01a31919c79d5c37801424412c48c55d43d32568572c840788b8e039f44e 53435633713 ma ao3 ao0))&&(aF 0x50358949b4cf5e120419c1d02e238131945f01a16079d sg aa3 X X))&&(aF 0x61239082220a69651c08438d81f2075136990816946d5757 wv mv ao3 ao3)))&&((((aF 0x6123066560444dc34a1d07e269438875744b6d53c9 aa2 ov ao3 ao3)&&(aF 0x30038120708d51369981f3c3404445 rh aa2 ao3 ao3))&&(aF 0x79348d31f00161918731478e4a000261a1888d55cf46114375b2c94578d1896890 ac9 af2 X X))&&(aF 0x4700614b0c940e71a8a0108282594 54761041971 ac9 X X)))&&((((aF 0xc13cd6d985f553247 ab7 54761041971 X X)&&(aF 0x60d31979f18700149369139d82320b0855176cf710 nr jj ap2 ao6))&&(aF 0x7a149500361b18930f fz jm X X))&&(aF 0x3d53133523944574160013db35931839a45d41c3c930734638844b40a79f ag6 te an9 ao1)))&&(((((((aF 0x48a30860b0077895dc45a1598db51008d80f1138957c3 am1 so X X)&&(aF 0x10870b88740658915a8d94585db00e78d48f0d4853801 o0 o0 ao3 an9))&&(aF zo ru o0 ao2 ao3))&&(ap7.all (fun a=>an9.contains a)))&&((((aF 0x31149719d2d825b21a1d929c0057a3 9320640 iz an9 an9)&&(aF su td me an9 an9))&&(aF sx 212211 nc an9 ao0))&&(aF 0x39030e5164941d921c19a2982dd25b18a1880840028227a0 4793472 ag7 an9 an9)))&&((((aF 0x8d01004e10c0d114f51349655721919c1da29825d2db81f7a2863 ru ah2 ao8 an9)&&(aF 0x1d32962141922d7255 lz po X X))&&(aF 0x3813cd4073d331945f20425025619c2e280585185779d6806cc6d250354f50e eo lz X X))&&(aF ss nr fv X X)))&&((((aF ik ko fe X X)&&(aF uf vj ko X X))&&(aF 0x44e8e02c85d475a142 lm nr X X))&&(aF uf jn kc X X))))&&(((((((aF 0x49561b30f0037a1189 gx jk X X)&&(aF 0x8e00c11014f0d104d5d580878688a8c984b7c775b xf yh X X))&&(aF 0x7a100330f49518961b ks jd X X))&&([63,ec,dt,dv,bL,dq,dj,bR,dp].all (dt::at1).contains))&&((((at1.all (dv::au3).contains)&&(au3.all (63::au8).contains))&&(au8.all (ec::aw8).contains))&&(aw8.all (bR::as4).contains)))&&((((as4.all (dq::as5).contains)&&(as5.all (bL::av7).contains))&&(av7.all (dp::[dj]).contains))&&(aF 0x8d578381b8897cf15209810604c51d58b4d121c1d081f51308169920768d39a gz gb aq2 ap0)))&&((((f5 gz 10 14 aq2)&&(aF 0x4c75085cb54658a48985e0c03cc6d8 ks kg ao1 ao7))&&(aF xz va oc X X))&&(aF 0x1df2e319e0c43d06dc26255684a220 10750569 xf X X))))&&(((((((aF 0x75c8437808027c18c48855d62ca450 26850100800 10750569 X X)&&(ap1.all (fun a=>ao1.contains a)))&&(aF 0x1cd4d004e1cc7d164f2535560d46528576d52996dc11a25889d18700878b0010c480579f862 fe gz ap4 ap1))&&(aF 0x2c95d54437618db14f18a49630462279c01020751338169f81908d gl fe aq6 ap4))&&((((aF 0x71789241329411562331f1a002129c69d19839921a09b20b44714939104f085 vq xu ao2 ao1)&&(aF 0x58d4d050e48c5d154f71928710189f pu pu ao1 an9))&&(aF kl ms ig X X))&&(ap1.all (fun a=>ao2.contains a))))&&((((aF kl km ty aq6 ap1)&&(aF 0x2551d42962132d71926c964870a68774b6063c334240438144530065a7e0 tg kh aq2 ap3))&&(aF 0x54984358a8844867804c77c15cb8c5508802 tj pt ao4 ao4))&&(aF 0x2149578361b18930f16312205f0a0 ig tj ao3 ao4)))&&((((aF 0x1801c12022432842c5 wy aa2 ao3 ao3)&&(aF zv gu fy ao0 ao0))&&(aF 0x19a49b79c01d3192548560d73d380a08b3878c44417d0 gu gu ao3 ao0))&&(aq8.all (fun a=>ao3.contains a)))))=true:=by decide +kernel
lemma c2:((((((((((aq8.all (fun a=>ao1.contains a))&&(ao3.all (fun a=>a==eb||aq8.contains a)))&&(aF 0x39a3d941b45d31c35840d30f0c11030045085475895cb48a4c659349585f8a17a2 rf oj an9 ao0))&&(aF 0x4d104c1cf64e7d01522d57548d62dd0d825b25a1d985c08620980a083784821 rp rf ao5 an9))&&((((aF 0x51a49855b59c5dd4d93883063c940a44b347 rh wf ao1 ao0)&&(aF 0x50e4cc59054f5d148d1c60407de658 vs vs ao1 an9))&&(ao1.all (fun a=>a==dp||aq6.contains a)))&&([bL,dr,dq,dp].all (dp::az9).contains)))&&((((az9.all (dr::[bL,dq]).contains)&&(ao1.all (fun a=>a==bL||aq8.contains a)))&&([bL,dq].all (bL::[dq]).contains))&&([dq].all (dq::[]).contains)))&&((((aF ik xi ft ao1 ao1)&&(aF 0x5cb5466d885e0c02523cc4c758a508 rm nn ao4 ao3))&&(aF zu nh md ao1 ao1))&&(aF 0x6d84c75465cb58a4895084df49e5e35a25615200c05523cc pn nl X X)))&&(((((((aF xz 13897077 re X X)&&(aF 0x8437808027c18848c5 ac4 re X X))&&(aF fo pa rl ao6 ao1))&&(aq6.all (fun a=>ao1.contains a)))&&((((aq6.all (fun a=>ao6.contains a))&&(aF 0x1d064e7cc4d104f2d67548d215521c81809b8861097c18848027808c578385e lp fz ap9 ap1))&&(ar8.all (fun a=>ao9.contains a)))&&(aF 0x8e21444505d62ca75c8e014244e5d42c875a lq ix ao6 ao2)))&&((((aF mx fs lq ao6 ao6)&&(aF 0x2e05e175e16245f50968608a3876d20d63d3700401319 oj jp ao6 ao9))&&(aF 0x2552961d32142d7192 rm jc X X))&&(aF 0x49561b30f0037a1189 nn jc X X)))&&(((([63,4032,eb,dt,dv,dj].all (dv::aw0).contains)&&(aw0.all (dt::ax5).contains))&&(ao6.all (fun a=>a==63||ar1.contains a)))&&(ax5.all (63::az0).contains))))&&(((((((ao6.all (fun a=>a==4032||ap9.contains a))&&(az0.all (4032::[eb,dj]).contains))&&(ao6.all (fun a=>a==eb||aq6.contains a)))&&([eb,dj].all (eb::[dj]).contains))&&((((aF 0x8d01004e10c0d114f2131961d42922572d581979c7da89885d8db kv fe X X)&&(aF 0x7de1c604071064c6cf60d68e7514d2 gb kv X X))&&(aF wd gz gb X X))&&(ao2.all (fun a=>a==eb||ap1.contains a))))&&((((aF kl kx fc ao9 ao8)&&(aF yc kd em ao7 ao1))&&(aF sx ns kd ao7 ao7))&&(aF 0x1630a001e05f1220e1 ka xj X X)))&&((((aF mw iy ka X X)&&(aF ux ix je X X))&&([63,4032,eb,dv,bL,dj,bR,dp].all (eb::au2).contains))&&(X.all (fun a=>a==4032||ao7.contains a)))))&&(((((((au2.all (4032::av5).contains)&&(av5.all (63::aw6).contains))&&(aw6.all (dv::at8).contains))&&(at8.all (bR::as5).contains))&&((((aF 0x1442ca4505d675c8e2 10918464 yh X X)&&(aF 0x7cd1d984c2583de6c60c05523d16dd86324b0c555784f25b80e21a89029c 44034165312 s5 X X))&&(aF 0x1630a001e05f1220e1 uv vd ao1 ao1))&&(aF 0x5d54d44d62c91c81ca4433423844013c530040e35075b65a65c8e17e07e2 11451072 re X X)))&&((((aF nj lf jx ao1 ao1)&&(aF ue ac3 lf ao1 ao1))&&(aF 0xc90d508a21650482269c39050609220081e69838c20751308181f69938d14b157088094 613416996 aa0 ap0 ap0))&&(aF 0x61b1832402021c12842c54957a130f 562300992 nf ao0 ao0)))&&((((aF 0x6c164d69971f75360754575151d5a348b3c268e42030884370f41b8a159578988040c71811e5928867102a2 11980845 uk aq2 ap0)&&(aF 0x59240029870610c89e3411d938221a4452dd3c325b yo ov ao2 ao3))&&(aF 0x8a359710571d28b411 ad7 vd ao1 ao1))&&(aF uf ji ac3 ao1 ao1))))=true:=by decide +kernel
lemma d0:((((((((((aF kl fd ke ao6 ao2)&&(aF 0x1d921a00419c60a4967a231000561d18b4977a331119825b 698784320 yl ao3 ao2))&&(aF 0x19148f78e60d0102578546d30d62dd19825b8da2d915c20b7868498088c708a0858828817e0 vo 9850917 ao3 an9))&&(aF 0x8432ca5d68c416275c4507802c75d31418df75944d8c5802 170601 vo ao3 ao3))&&((((aF nj lf jx ao3 ao3)&&(as4.all (dj::ba0).contains))&&(ba0.all (bL::ay0).contains))&&(ay0.all (dp::[dq]).contains)))&&((((aF kl ke fd ao1 ao1)&&(aF 0x5084c75495cb58a486 gl kv X X))&&(aF 0x28d71010e70c59188f2536d60d48925578551d91dc05a29825d7db18700888b7898817841427c08458c3860 nd zz ao4 ao1))&&(aF 0x49b4c35cf5095a101914d08711f31d38b42319a2a071e nd nd ao1 ao4)))&&((((aF zq ts nd ao1 ao1)&&(aF 0x5d54d44962c91c818a4433423043813c54008db7da79c81985d898 th pl X X))&&(aF 0x6417196877536df60d6c289a8088d486078e7046ca1560e201060501d78b4573e33110c06d884679225e84c3c9855 pn ta ap1 aq3))&&(aF 0x7c788a8087868cb849 gx pn ap1 ap1)))&&(((((((aF 0x4d104c64f1ce7d01527552d48d60d825a85c8cb1068492887c788a1027848a0 ac0 ah2 ao5 an9)&&(ar9.all (fun a=>ao1.contains a)))&&(ax1.all (dr::ba3).contains))&&(ba3.all (dp::ax2).contains))&&((((ax2.all (bR::[bL]).contains)&&(ap4.all (fun a=>ao1.contains a)))&&(aF 0x3c930638840a34744b ph vx X X))&&(aF 0x10328971b59588f42108120769951380d39f78c8d1 lu ji ap1 ap4)))&&((((aF 0x5074c85cb48658a54981f3813424453004043c3699 uh ab4 ao1 ao7)&&(aF 0x85e2460c03cc6d8552 jk gx ap1 ap1))&&(aF 0x8228447908168ca7dc0a00c200e85414805a54348f5c94db15e5c018c8d22c61d85e35c52d135d05f4c11cd ae2 tn aq8 ap6))&&(at7.all (dj::av8).contains)))&&((((av8.all (dq::ax2).contains)&&(aF 0x7c17d98c58dd78079888489c84385b80281a vf rf ao5 ao5))&&(aF 0x10040c71889e592286 wl rf ao5 ao5))&&(aF 0x6564dc7d00443621ca4d465a34e0427e01c86d755d8510c53e324b6537cd61278c mq mr ao5 ao2))))&&(((((((aF 0x434d51c935b64f7e141c1425d42c845a74e8e0318 ti im ao5 ao4)&&(aF 0x4ce04c7d01cf6515a011e2a17235480c66cb482605697 24702091287 xr ao5 an9))&&(aF 0x4d534f7e10431c965b 53687296000 uz ao5 ao4))&&(f5 rq 11 14 ar9))&&((((aF yx kh fr X X)&&(aF 0x51a5dd4d949855b59c tg kh X X))&&(aF 0x4505d675c2ca1448e2 aa7 px X X))&&([63,eb].all (63::[eb]).contains)))&&((((aF wq lu ji ao1 ao1)&&(aF 0x7807864d67c465c04a3501e25d38c175914744d2df5d414275a2c844e8e08c58cb843849 31625170944 pp X X))&&(aF 0x39e4063523d844039082280a7d685c8c438d21f8078132592c144e0a08c82d40da14244f2e18c915515b5c35e315d 13962104845 31625170944 X X))&&(aF 0x18329b2152cf1e100118711909314d01f3042ca41c3964501626002c645869274c75e68239a5ce5e07458d1 241338 tv X X)))&&((((aF 0x801025064c758854948a5cb38c40e59259469871a81e8a0 11448363 241338 X X)&&(aF 0x30878748918b60a0063427c14c37856447c03a039f5213236a235e40e68d58f61171064c5945934976d66d261a71d 20406153235 62415 X X))&&(aF 0x68e70c6506cf75160d5924d668864660a6c974b70710004489e7e2 ez ez aq0 ap3))&&(aF 0x28d1d018e20c2d124f59349411905c01a09815d0db89f7a0 ez ez ar4 aq0))))&&(((((((f5 ez 10 14 ar4)&&(aF 0x31935845d41c3db39a18779f0013533124574163d539430d kv gb (B 2043) ap0))&&(f5 kv 10 14 (B 2043)))&&(f5 gl 10 14 ap6))&&((((f5 fp 12 14 ap7)&&(aF 0x39a3583db41c31d4594d24d73884463c940a34b3070400457de7e3 it it aq1 ap0))&&(aF 0x74114d4598df5d32c760501131d7a349718b7047106c36cf68268e fr fr aq1 ap0))&&(aq1.all (fun a=>ao3.contains a))))&&((((f5 ft 11 14 aq1)&&(f5 rq 11 14 as3))&&(as3.all (fun a=>ao5.contains a)))&&(aF 0x39030e7d38167948928d785569c61a20a1887c17848828008c5843 vf wl an9 an9)))&&((((aF zp zd rf an9 an9)&&(aF 0x64d4c76cc3d885e5460c02527515cb68e50871058a ab8 gx ao4 ao3))&&(aF 0x1d32d7192296255214 ld pk X X))&&(aF 0x14475c2ca5d68e2450 jy ab0 X X))))=true:=by decide +kernel
lemma c6:((((((((((aF 0x7c23456404c31c43a369e52122231d49b19c5cf2d0256 wk L3 X X)&&(aF 0x60b19d7a30054973116c964770a688 pv pv ao3 ao6))&&(aF zk sp ut ao0 ao0))&&(aF 0xd100c14f04e08d1106d761275565469371624b1c88637e0 jv rf ao8 an9))&&((((aF 0x1428e075a44e5d42c8 oq jv ao8 ao8)&&([63,ec,dt,bL].all (63::az4).contains))&&(az4.all (dt::[ec,bL]).contains))&&([ec,bL].all (ec::[bL]).contains)))&&((((aF ik xh ga X X)&&(aF pm tu xh X X))&&(aF 0x7c18cd79989f8538078c531d4233d738b78071e6d26868840d608a843509802 mm rp ao9 ao5))&&(aq7.all (fun a=>ao9.contains a))))&&((((aq7.all (fun a=>ao4.contains a))&&(aF 0x59270089828610c41e4d66447dc1ca0503623413597cd5546c285a2480ce3e05578453dd24b6d10e33c33db84f jj nr ao4 ap2))&&(aF 0x7814821833046058475483ca6cb60c8cd5ce6cf4507517927d37d48558d66577988197da85b81c7dd89f8e0 44711451200 241338 X X))&&(aF 0x44838734940b3ca3068c28017c388584478042045f3a13e336231e34e3cd40f4115d45d35d559775a75975b71d ac6 kg X X)))&&(((((((ao4.all (fun a=>a==dv||aq7.contains a))&&([dv].all (dv::[]).contains))&&(aF 0x2ca5d61448e275c450 mm vl ao6 ao2))&&(aF mx oq mm ao6 ao6))&&((((aF 0x4c16537d95c44502ca7568dc1627458d74806127985436d585b50269481a ld je ao6 ao2)&&(aF 0x3cc1d32962142522d71956d87c788a8088468cb7890c085e rn L0 X X))&&(aF 0x7de1c64d204045d39a3db35841c319 uy rn X X))&&(aF wx gb gl ap9 aq6)))&&((((aF 0x2ca18818745c31a41d3993583db34e30d5d64944931440020018e27a079f oz py ao7 ao7)&&(ap9.all (fun a=>ao6.contains a)))&&(ap9.all (fun a=>ao7.contains a)))&&([4032,dj].all (4032::[dj]).contains)))&&((((aF 0x45e5e175f2e01623584db1da05c3d22540d640028218e kw kw ao5 ao0)&&(aF 0x6cf49360d79f00118731971075168e kw kw ao3 ao5))&&(aF 0x4897950031a161b30f58a8967867924c77d35cb8d7508814 iy ln ao3 ao4))&&(aF 0x1df2612a21422e08c844e75a5d419e fy se ao2 ao2))))&&(((((((aF 0x5a4dc1dd3587db1425c42c54408c31c15c858a58b4068894c759439281544e45078f8e08e2 fy gu ao5 ao0)&&(aF 0x5d42c814244e75a8e0 jj fv X X))&&(aF 0x8858c48437c178080271d41159728b mu fr X X))&&(aF 0x3423c53814004433046606e369f71e7616221d42572132922d5196 ad6 il X X))&&((((aF ux tx ad6 X X)&&(aF 0x70175f6876cd61340346138931516208a0161428e08c844e75a7941402de8c644c7588d25e3 jj fv an9 ao4))&&([63,ec,dt,dv,bL,dr,dj,bR,dp].all (ec::at3).contains))&&(at3.all (dt::au5).contains)))&&((((au5.all (63::au9).contains)&&(au9.all (dv::aw7).contains))&&(aw7.all (dr::at8).contains))&&(aF 0x79184c8cf7ce80d8906176d275565469371619d2582db1da21929c84b8c67898087c788a8458c07837c2801884 vw iz ao9 an9)))&&((((aF 0x46336039e31f3e24210420400c41c81c624a45d31a35839941c3db3d04d44d2556 23622411648 vw an9 ao9)&&(aF 0x45044f8e28e14c75084865ca58954b4c15024805445c358575c75b mq 23622411648 an9 an9))&&(aF 0x4d44966c964860a68774b7063c33423043814454007e07a2 ez ez ar3 ap3))&&(f5 ez 10 14 ar3))))&&(((((((aF 0x48d19030e00c61178f5d32d66141527578d561921c01a09801d81b2c718810610b8890011427c38df7a08de rb sg ap9 ap1)&&(aF 0x1d32d7192296255214 kv gl ap9 aq6))&&(aF fo rl pa ap9 ap1))&&(aF fo mz mz ao6 ao1))&&((((aF 0x70858b40710688951d39909881b4d104c7cf1528d5783 zd md ao6 ao1)&&(aF 0x2d621c1d01842a224a75464e6022206c84d14852e354b3011df3c778326119e gu pw ao7 ao2))&&(aF 0x2211951c325b2c928f69e6126402d874670c5232d74c55918226967c421c50a81009f6531d908d3a021421a 50163878784 tx X X))&&(aF 0x40a70840b58710688939c39d51909881b35050e5914cd04c7cf4d71528d57c48028858c10c08438e27e385e 771754926 il X X)))&&((((aF 0x2552142961931d72d22c718b00100530d31161961d79f7a3 845 te ao7 ao1)&&(aF 0x2ca75c4505d61448e2 kb py ao7 ao7))&&(aF 0x6e28443d055624a0dc62078230e49418801a7618c344f5d52c915b01e60065f641 ir pe ar3 aq0))&&(ar3.all (fun a=>ao7.contains a))))&&((((aF 0x1da3584db7dc05d2543d28560d738680a08b4408c4790 gu gu ao5 ao0)&&(ar2.all (fun a=>ao5.contains a)))&&(ar2.all (fun a=>ao7.contains a)))&&(aF 0x7c18438c41622ca45075c5d68021408de2c644c7585d28c5 ni jl ap4 ap4))))=true:=by decide +kernel
lemma c0:((((((((((aF wt ir ni aq9 ap4)&&(aq9.all (fun a=>ao7.contains a)))&&(ao7.all (fun a=>a==dj||aq9.contains a)))&&([63,bL,dr,dq,dj,dp].all (dj::ax0).contains))&&((((ao7.all (fun a=>a==bL||aq0.contains a))&&(ax0.all (bL::ay4).contains))&&(ao7.all (fun a=>a==dr||ar2.contains a)))&&(ay4.all (dr::ba6).contains)))&&((((ao7.all (fun a=>a==dq||ar3.contains a))&&(ba6.all (dq::[63,dp]).contains))&&(ao7.all (fun a=>a==dp||ap9.contains a)))&&([63,dp].all (dp::[63]).contains)))&&((((ap8.all (fun a=>ao0.contains a))&&(aF 0x6454c47c31c03425dc8db2d845a56225e3e051020c2d74962551d319221418a ym jo ao4 ao9))&&(aF 0x6126536946d5716757 jv ym ao4 ao4))&&([63,4032,bL,dr,dq,dj].all (dj::aw2).contains)))&&(((((((aw2.all (dq::ax7).contains)&&(ax7.all (dr::ay8).contains))&&(ay8.all (bL::ay5).contains))&&(aF 0x30e45044f0140921561150d70531882ca2c90c41437a08e28e161a75c75b ri so an9 an9))&&((((aF wt li po X X)&&(aF 0x44131941f3d338701d1230d708b71e6d268685680a509 ug mb an9 ao5))&&(aF 0x30e0140921160d515705308800610a0c914b0470027a061a zi vs an9 an9))&&(as3.all (fun a=>an9.contains a))))&&((((ar4.all (fun a=>an9.contains a))&&(aF 0x38131945f4133c708539101d0a31170cb68069e7126c62043d06dc0e229624a80338f69b0a1815089502220 gu kw an9 ao5))&&([63,4032,dt,bL,dr,dq,dj].all (dj::au7).contains))&&(au7.all (dq::aw1).contains)))&&((((aw1.all (bL::ax6).contains)&&(an9.all (fun a=>a==dr||as3.contains a)))&&(ax6.all (dr::at4).contains))&&(aF 0x1d32d7214255192296 158118 wm X X))))&&(((((((aF 0x8020650c81239869e08120780d69351939f68e69481a10328958f89541b7218907165d18d78dd ae3 zh X X)&&(aF 0x61260078c6d65440dc24a8503e20d36c15592473cd85f5540c26da24884e3e06d75450dd24b3d18630d56c384f 184595136 ae3 X X))&&([63,4032,ec,dt,bL,dr,dq,dj,dp].all (dj::as8).contains))&&(as8.all (bL::at9).contains))&&((((at9.all (dr::au6).contains)&&(au6.all (dq::av9).contains))&&(av9.all (dp::ax4).contains))&&(ax4.all (ec::at4).contains)))&&((((at4.all (dt::ay5).contains)&&(ay5.all (4032::[63]).contains))&&([63].all (63::[]).contains))&&(aF nj lf jx ao7 ao7)))&&((((aF ik ac2 fd ao7 ao7)&&(aF 0x880470c910b14a0068027c18438858c47805204df5615a35e249e41171d kp ni aq9 ap4))&&(aF 0x8087c78498cb88a7865204df5615e35a249e sq ni aq9 ap4))&&(aq9.all (fun a=>ao4.contains a)))))&&(((((((f5 fp 12 14 ar0)&&(f5 ez 10 14 aq0))&&(aF 0x39a3193db45d41c35800118749379f ez ez ar2 aq0))&&(f5 ez 10 14 ar2))&&((((aF 0x7c388981b8d578f64170769975360d81f70421c2d619068020609815268c81e39a45474545d 66572251070 nq ao7 ao2)&&(aF 0x41159771d28b8857808438027c18c4 ad1 ed X X))&&(aF zq ji lf ao7 ao7))&&(aF ik ac5 jx ao7 ao7)))&&((((aF pm lu ac5 ao7 ao7)&&(aF 0x1d118c24f20e2cd2902d71922552141d329665d1cb0457e3 ul ng ao7 an9))&&(aF 0x2952142561931d72d22c718b10300100540f30d31171b61961d8a179f7a3 1365 te ao7 ao1))&&(aF 0x2952142561d32d719210340f71b8a1 1430 te ao7 ao1)))&&((((aF 0x30e3d17d38967948128578d505911c01a0980dd15b18824b 494143325 xe (B 3838) ap8)&&(f5 494143325 10 14 (B 3838)))&&(f5 fe 10 14 ar1))&&(aF 0x6e372076169e62265f54b5885c950648a4c74945923c540244338030434161a71830e40c ko gb aq7 ap0))))=true:=by decide +kernel
lemma d4:((((((((((aF 0x1630a005f12201e0e1 fe ko ar7 aq7)&&(f5 fe 10 14 ar7))&&(f5 fp 12 14 aq4))&&(aF 0x6c33db70441c1c64d26407de35804c20751368181f39908d74545d ez ez (B 4030) ar4))&&((((f5 ez 10 14 (B 4030))&&(f5 rq 11 14 as2))&&(as2.all (fun a=>ao5.contains a)))&&(aF 0x1a09815b11c0dd0594945d51882c930e44f7a08e1 yj oj ao8 ao0)))&&((((aF 0x51a5dd4d949855b59c ym jv ao8 ao8)&&(aF 0x1d92982dd19c25b21a89e10059240c o0 ru ao8 ao8))&&(aF 0x30d61000e18c79148f6137161142928977152996dc0da25885d1870487cb0010c480579f862 gz fe ar6 ar1))&&(f5 gz 10 14 ar6)))&&((((f5 ko 10 14 ar8)&&(f5 ko 10 14 aq7))&&(f5 fp 12 14 ap5))&&(aF 0x1d04ce64c7d104f7d32d65d47528d715519c75a79d01b2c888b1097c18848c27808058c3863 vp fy as1 ap0)))&&(((((((f5 vp 10 14 as1)&&(f5 rq 11 14 as0))&&(aF 0x1d32962141922d72557c18848027808c5843 rt po ao9 ao8))&&(aF 0x31935845d41c3db39a18779f001493 vb rt ao9 ao9))&&((((aF 0x1d32962141922d72551d929c21a1982dd25b 257982 ah1 an9 an9)&&(aF 0x30e1d32961942122d72551d929c21a1982dd25b1880027a0 ag5 pu an9 an9))&&(aF 0x60d19000e79148f6531d60546127d76557592dc15a7988dd7db2c710888b889141805803863 22906492245 262143 ao3 an9))&&(aF 0x1c828718a7c28818438c578480036041f3e146332239e4ce58d54f5d149050c65a71961c ag3 yz ap7 as0)))&&((((aF 0x6480477c94cb04a3466020017834853443006e079f5637a23de68e60d6cf51165068c7146136d559769665275a61c fz ni ap5 ap4)&&(aF 0x28718a8028818438c57847c079f7a250e58d54f5d14904cc49349671961c ag3 yz aq4 as0))&&([63,ec,eb,dt,dv].all (63::ay1).contains))&&(ay1.all (dv::az3).contains)))&&((((az3.all (eb::ax9).contains)&&(ax9.all (ec::[dt]).contains))&&([dt].all (dt::[]).contains))&&(aF 0x8d21068e68c51180f1132967142122978950591dc05a09811d7db1472ca1081468c900114478379f8e27a0 ae1 ah1 ap2 an9))))&&(((((((aF 0x20e20c69080f51108d2548126d68558570d318860a78980b0076026807048836c57017628e16df65c 357913941 am5 ap2 an9)&&(aF 0x8557948d67d38978121882ca8438028847c18c578030e45085b79a8dc7d989d818 24702186967 ft ao9 ao1))&&(aF ik ac8 km X X))&&(aF 0x5974118a310571d28b ty ac8 X X))&&((((aF 0x30e49405911c01a09815d0db1887a0 sy ja X X)&&(aF 0x3db25531900119360d48779f45d2d739a21441c296 ro wg X X))&&([4032,ec,dt,bR,dp].all (dp::ax8).contains))&&(ax8.all (ec::az1).contains)))&&((((az1.all (bR::aw3).contains)&&(aw3.all (4032::[dt]).contains))&&(aF 0x2621841d02d621c6e060264e7547837cf8d504c1524d1 uq iq X X))&&(aF 0x30e7d38967948128d785505911c01a09815d0db188 ad8 uq X X)))&&((((aF 0x39082220a51669c084 7633661952 mu X X)&&(aF 0x28b5978a310541171d 25088062912 xi ao1 ao1))&&(aF 0x38c51e2068120986805a211c4df0595610db5e315d sf ty X X))&&([63,4032,ec,eb,dt,dv,bL,dr,dq,bR].all (ec::as7).contains))))&&(((((((as7.all (eb::at0).contains)&&(at0.all (dt::au0).contains))&&(au0.all (4032::av3).contains))&&(av3.all (63::aw4).contains))&&((((aw4.all (dv::ay2).contains)&&(ay2.all (dr::av8).contains))&&(aF 0x85e6d85520c03cc246 tj vg ao9 ao9))&&(aF 0x8157d37928548d78966836416006c274570420938f vk jd ao9 ao1)))&&((((aF 0x69651c39008482220a7576536d5612 af1 vl ap2 ao2)&&(aF 0x20e71910128d40789f59318c24f2d1 yj jv ap2 ap2))&&(aF 0x1d064e04c4d17cf2d67541528d521c09881b1068897c18848020c08c584385e jc fc ap2 ao0))&&(aF 0x38c51e2068120986803d056224a8560dc6c43cd85f2475536d90c15610db5e315d oc mt ap2 ao3)))&&((((aF fo 937390135 ft ao6 ao1)&&(aF 0x80d7907ce84c8d188f51349655221919c1da2582dd29b7c784a8088868cb7897c17848028408c588381f86285e 33294124992 aj9 ao9 an9))&&([4032,ec,eb,dv].all (eb::ay9).contains))&&(ay9.all (ec::ba8).contains))))=true:=by decide +kernel
lemma f4:((((((((ba8.all (dv::[4032]).contains)&&(aF 0x45005f0a001e1620e11232ca5d675c 12516335 ii ao6 ao2))&&((aF 0x75c1444502ca8e25d6 47982840576 pf X X)&&(aF 0x4615d52c98cf75b14331e3604d41c87ce65a0428e25d62ca45075c144463 vc gf ao6 ao4)))&&((aF 0x7918cc84f7ce80d8906177526d565469371619d2d825b1da21929c8cb7868498087c788a7858c08437c2801884 5452595520 ng ao9 an9)&&(aF 0x1630a005e01f1220e11c645d39a35831941c3db4d2 24966 5452595520 ao8 ao9)))&&((aF 0x1407418c22c34445c57466477c864934a4cb4cc6cd84e64f6505515d26137947556168d869981a7db85c79d85f8a0 45801799680 24966 ao6 ao8)&&(ao4.all (fun a=>a==eb||ap4.contains a))))&&(((((aF ik 51266908160 s3 ao4 ao4)&&(aF 0x5406c13c28442455c67474488ca50c68d8106137967dc ag9 ag9 ao4 ao8))&&((f5 fp 12 14 ao2)&&(aF 0x8438847807c18c5802 vb li ao3 ao3)))&&((aF 0x19a01c79d49b31928288558340180b5093878148968d77928d54537d17cf863 vp gu ao3 ao0)&&(aF wp ad4 vm ao3 ao3)))&&((aF sw 31138514781 ad4 ao3 ao3)&&((aF 0x75c5d62ca8027808438c48857c1450 ji lf ao3 ao3)&&(aF 0x6c964700460a19c4963107a268874b 6125015 pw ao3 ao2)))))&&(((((aF wq lu ji ao3 ao3)&&(aF sw 22548579669 vo ao3 ao3))&&(([63,4032,ec,eb,dv,bL,dr,dq,dj,bR].all (dq::as6).contains)&&(as6.all (ec::as9).contains)))&&((as9.all (eb::au1).contains)&&(au1.all (4032::av4).contains)))&&((av4.all (63::aw5).contains)&&((aw5.all (dv::ay3).contains)&&(ay3.all (dr::ba2).contains)))))&&(((((ba2.all (bR::ay7).contains)&&(aF 0x1894950037a161b30f mj ln ao3 ao4))&&((aF 0x8028848c57808437c18148968d77928557d380e8908d178c84f7cd 51254397888 aa3 X X)&&(aF 0x6a151520309b38980f65e4d21c00583467cc0a351738521d80b6910624d63441dc7ca65021f51380139968708d6a020221a388 16357786560 ab7 X X)))&&((f5 rq 11 14 ao5)&&(aF pm pe lp X X)))&&((aF 0x49500361b18930f7a1 391905303 aa9 X X)&&((aF 0x8438028847c18c5780 51254590400 ed X X)&&(aF 0x8cb7868498087c788a8c57808438027c1884 tm it X X)))))=true:=by decide +kernel
lemma l9:(((((((a3 pu 1654784 4202496 255 0 0 4 dH)&&(a3 af3 9663676736 4294967808 255 0 0 4 dI))&&(a3 fr 570560515 16785440 yr jt yw 7 bQ))&&(a3 xl 8925478912 21609054208 511 0 0 4 bS))&&((((a3 aa0 805306384 3104 511 0 0 3 bT)&&(a3 St 839057554 11296 lk jt 0x238a2 7 bU))&&(a3 al7 659456 8658944 511 0 0 3 bV))&&(a3 iz aj6 25436160 mg 32 34 6 bW)))&&((((a3 fy ol rd gi el 0x9658e58a2965962 10 bX)&&(a3 pb 8590131224 51539640352 mg jt yw 7 bY))&&(a3 xt 1048592 21479030788 255 0 0 4 bZ))&&(a3 ms 1410334720 21496070144 mg 2080 2145 6 cA)))&&((((a3 ag7 34082816 17047552 511 0 0 4 cB)&&(a3 fe ot ox eg ex 0x259659658e38e2 10 cC))&&(a3 lq 10200547392 34510735872 mg jt yw 7 cD))&&(a3 eo kk jq dx 32 33 9 cE)))=true:=by decide +kernel
lemma m0:(((((((a3 ai8 571080714 144744480 ie gh 0x238638e3 8 cF)&&(a3 eo kk jq dx 32 32 9 cG))&&(a3 uu 135371 43552 fx jt 0x228a0 7 Oj))&&(a3 je 10737483904 17179911680 mg 0 0 5 Ok))&&((((a3 mq 2149203968 38663102464 mg 0 0 5 Ol)&&(a3 ni 1720330 10526756 ie fq 0x861861 7 Om))&&(a3 po aj3 ak8 dx fb 0x9249218628a2 9 On))&&(a3 jl 10739073024 21481168896 ie fq 0x8a38e1 8 Oo)))&&((((a3 eo kk jq dx 32 32 9 Op)&&(a3 eo kk jq dx gh 0x239248a2 9 Oq))&&(a3 fp ly lw ej fq 0x8a4924 12 Os))&&(a3 md 302584000 21242880 fx jt 0x218a2 7 Ot)))&&((((a3 ad3 9999307097 21625865732 ds fh 0x9a39228a3 11 Ou)&&(a3 fp ly lw ej 32 32 12 Ov))&&(a3 vl 12113219584 17330905088 fx fb 0x8e38e38e3861 8 Ow))&&(a3 px ak3 21241856 lk fq 0x8a28a0 7 Ox)))=true:=by decide +kernel
lemma m1:(((((((a3 ak2 370758080 21242880 gi gk yy 9 Oy)&&(a3 iz aj6 25436160 mg 2080 2145 6 Oz))&&(a3 pe 9999221056 21625832960 ie fq 0x863863 8 Pa))&&(a3 xk 11106517402 21609055748 eu 32 32 9 Pb))&&((((a3 fp ly lw ej fq 0x8a28a4 12 Pc)&&(a3 ez rz ua lh 32 33 9 Pd))&&(a3 ez rz ua lh 32 33 9 Pe))&&(a3 ez rz ua lh 32 33 9 Pf)))&&((((a3 ez rz ua lh fm 0x924924924924924924 9 Pg)&&(a3 fp ly lw ej ex 0x279e59628a38e3 12 Ph))&&(a3 eo kk jq dx 32 32 9 Pi))&&(a3 eo kk jq dx 32 33 9 Pj)))&&((((a3 13844532 1261584 12582948 mg 0 0 5 Pk)&&(a3 3146508 1048840 2097668 511 0 0 3 Pl))&&(a3 ab3 102236170 136314884 yr 0 0 4 Pm))&&(a3 il aj4 25428004 fx 2080 2209 7 Pn)))=true:=by decide +kernel
lemma m2:(((((((a3 eo kk jq dx gh 0x218628a4 9 Po)&&(a3 eo kk jq dx gk 0x23924921861 9 Pp))&&(a3 oj 872415569 16780324 fx fb 0x8638e38e38e1 8 Pq))&&(a3 em js jr dx 32 32 9 Pr))&&((((a3 ey ip io ds 2080 2080 10 Ps)&&(a3 em js jr dx 32 32 9 Pt))&&(a3 em js jr dx 32 33 9 Pu))&&(a3 em js jr dx 32 32 9 Pv)))&&((((a3 em js jr dx fh 0x8e29248e1 9 Pw)&&(a3 ey ip io ds 2080 2080 10 Px))&&(a3 fv oa nt eu 32 33 9 Py))&&(a3 fv oa nt eu 32 33 9 Pz)))&&((((a3 fv oa nt eu jt 0x218a2 9 Qa)&&(a3 aa4 637681674 134258724 fx gh 0x218a2820 6 Se))&&(a3 fv oa nt eu ex 0x228a49249248a4 9 Qb))&&(a3 ey ip io ds 2080 2144 10 Qc)))=true:=by decide +kernel
lemma m3:(((((((a3 em js jr dx 32 33 9 Qd)&&(a3 em js jr dx 32 33 9 Qe))&&(a3 em js jr dx fh 0x8629248e2 9 Qf))&&(a3 ey ip io ds 2080 2080 10 Qg))&&((((a3 ey ip io ds 32 33 10 Qh)&&(a3 nc 838861011 16780320 lk 2080 2208 7 Qi))&&(a3 il aj4 25428004 fx 32 32 6 Qj))&&(a3 aa9 370671642 140509188 lk 2080 2144 6 Qk)))&&((((a3 po aj3 ak8 dx fb 0x8638618a28a0 8 Ql)&&(a3 gw rj tr eu jt 0x208e3 8 Qm))&&(a3 gw rj tr eu gh 0x218e38e2 8 Qn))&&(a3 gw rj tr eu gh 0x218e38a2 8 Qo)))&&((((a3 ja ak5 16786432 yr 0 0 5 Qp)&&(a3 gw rj tr eu ex 0x218618628a28a2 8 Qq))&&(a3 ve 9663811584 34370519040 mg 0 0 4 Qw))&&(a3 gw rj tr eu fb 0x8e18628a28a2 8 Qr)))=true:=by decide +kernel
lemma m4:(((((((a3 ey ip io ds ex 0x248e59658618a3 10 Qs)&&(a3 ey ip io ds 32 32 10 Qt))&&(a3 ey ip io ds 32 32 10 Qu))&&(a3 ey ip io ds 32 33 10 Qv))&&((((a3 fv oa nt eu fm 0x8618618618a28a28a2 8 Qx)&&(a3 ey ip io ds ex 0x218629259248a2 10 Qy))&&(a3 fp ly lw ej fq 0x864924 12 Qz))&&(a3 pw 370757651 21241860 gi fq 0x8e38e3 8 Ra)))&&((((a3 fp ly lw ej gj yv 12 Rb)&&(a3 xe 1946157393 55851355172 eg jt yw 10 Rc))&&(a3 ab1 370753554 4202500 al6 2080 2210 7 Rd))&&(a3 ez rz ua lh el 0x9658a29659658a2 10 Re)))&&((((a3 fc kn jw dx 32 33 9 Rf)&&(a3 uk aj5 25430052 ie 32 32 7 Rg))&&(a3 fc kn jw dx fh 0x9638a18e4 9 Rh))&&(a3 fc kn jw dx fq 0x8a28a3 9 Ri)))=true:=by decide +kernel
lemma m5:(((((((a3 fc kn jw dx 32 33 9 Rj)&&(a3 fc kn jw dx gk 0x22924924922 9 Rk))&&(a3 gl 10738139162 51554328608 eg fh 0x8a28a28a2 9 Rl))&&(a3 ai7 839061523 16785440 al6 32 32 8 Rm))&&((((a3 fy ol rd gi 32 32 9 Rn)&&(a3 fy ol rd gi 32 33 9 Ro))&&(a3 fy ol rd gi 32 33 9 Rp))&&(a3 fy ol rd gi 32 33 9 Rq)))&&((((a3 fy ol rd gi gh 0x24924922 9 Rr)&&(a3 ta ak4 yp fx 32 32 7 Rs))&&(a3 fc kn jw dx fh 0x9218628a2 9 Rt))&&(a3 ep gq gm dz 2080 2145 11 Ru)))&&((((a3 oo 605028361 161742884 fx gh 0x228a2820 6 Rv)&&(a3 yh 69696 6587904 yr 0 0 3 Rw))&&(a3 al9 594112 6596096 fx jt 0x208a1 6 Rx))&&(a3 fc kn jw dx fb 0x8648618a28a0 8 Ry)))=true:=by decide +kernel
lemma m6:(((((((a3 fc kn jw dx gk 0x248618a28a0 8 Rz)&&(a3 yd 805507097 165969952 eg 32 32 8 Sa))&&(a3 rb 152011 43556 ra gh 0x20861860 8 Sb))&&(a3 rb 152011 43556 ra fq 0x861860 8 Sc))&&((((a3 aa1 639107531 jw ea fh 0x8a28a2820 9 Sd)&&(a3 ep gq gm dz fj am8 11 Sf))&&(a3 ep gq gm dz et ah7 11 My))&&(a3 fe ot ox eg fj ll 8 Sq)))&&((((a3 fe ot ox eg fj ll 8 Sr)&&(a3 fe ot ox eg fj ll 8 Ss))&&(a3 fe ot ox eg fj an1 8 Su))&&(a3 fe ot ox eg fm 0x9249218618628a28a2 8 Sv)))&&((((a3 ep gq gm dz iw ah4 11 Mz)&&(a3 ep gq gm dz fb 0x9269a28e38e1 11 Sg))&&(a3 ep gq gm dz 2080 2145 11 Sh))&&(a3 o0 1134937 6587908 dx fq 0x8618e3 8 Si)))=true:=by decide +kernel
lemma m7:(((((((a3 o0 1134937 6587908 dx jt 0x218e3 8 Sj)&&(a3 pd af7 ae6 ea fa 0x208628a59659628a2 10 Sk))&&(a3 pd af7 ae6 ea fa 0x248628a59659628a2 10 Sl))&&(a3 ep gq gm dz 32 32 11 Sm))&&((((a3 ep gq gm dz 32 33 11 Sn)&&(a3 ah2 725203 12856352 dx fh 0x9218a28a2 9 So))&&(a3 ep gq gm dz 32 33 11 Sp))&&(a3 mi 10469183513 51705577504 ee ex 0x259628a28a28a0 9 Sw)))&&((((a3 ep gq gm dz og ag2 11 Sx)&&(a3 ep gq gm dz zx zw 11 Mw))&&(a3 ep gq gm dz og ag1 11 Mx))&&(a3 a9 eh er aN gk 0x228e4924925 14 Sy)))&&((((a3 ai4 805306457 150998560 ie 32 32 8 Sz)&&(a3 gb af5 51690606112 eg fh 0x9658e3862 10 Ta))&&(a3 gz ag4 21481391620 eg gh 0x258a38a2 9 Tb))&&(a3 ty 3591983104 21496078336 eu fh 0x8e3924861 9 Tc)))=true:=by decide +kernel
lemma m8:(((((((a3 ft mh od ei 32 34 10 Td)&&(a3 ft mh od ei ex 0x228a0965921963 10 Te))&&(a3 ft mh od ei gk 0x20965921963 10 Tf))&&(a3 ft mh od ei 32 33 10 Tg))&&((((a3 ft mh od ei 32 32 10 Th)&&(a3 ft mh od ei ex 0x238e49259618a2 10 Ti))&&(a3 ek fw fu dw 2080 2145 11 Tj))&&(a3 zz 873464145 29625380 eg fq 0x8618a0 8 Tk)))&&((((a3 rl ag4 55849520676 ds fq 0x8a28a2 9 Tl)&&(a3 ek fw fu dw fb 0x9648618a28a2 11 Tm))&&(a3 ek fw fu dw 32 34 11 Tn))&&(a3 ek fw fu dw 32 33 11 To)))&&((((a3 ek fw fu dw 32 35 11 Tp)&&(a3 ek fw fu dw 32 33 11 Tq))&&(a3 ek fw fu dw gk 0x249628a3924 11 Tr))&&(a3 ek fw fu dw 2080 2146 11 Ts)))=true:=by decide +kernel
lemma k5:(((((((a3 nq af8 ae7 ee ex 0x219258618a28e0 10 Tt)&&(a3 nq af8 ae7 ee fb 0x9258618a28e0 10 Tu))&&(a3 ek fw fu dw 32 32 11 Tv))&&(a3 ek fw fu dw 32 33 11 Tw))&&((((a3 ek fw fu dw 32 34 11 Tx)&&(a3 ek fw fu dw 32 33 11 Ty))&&(a3 ek fw fu dw ag0 af9 11 Tz))&&(a3 ek fw fu dw iw ah6 11 Ua)))&&((((a3 vd 9663811648 34370521600 fx jt 0x228a1 6 Ub)&&(a3 jx wz ud eg fh 0x8639218a2 8 Uc))&&(a3 a9 eh er aN fm 0x9e79e79259658a3924 14 Ud))&&(a3 uk aj5 25430052 ie fh 0x8638e38e4 8 Ue)))&&((((a3 lf 1200457 10783268 eg 32 32 9 Uf)&&(a3 fd ku lj ee 32 32 10 Ug))&&(a3 yl 268505152 157582848 lk 32 33 6 Uh))&&(a3 ke af6 ae5 ee el 0x8638e39248628e0 10 Ui)))=true:=by decide +kernel
lemma k6:(((((((a3 ke af6 ae5 ee fb 0x8e39248628e0 10 Uj)&&(a3 aa5 536870985 161745440 lk 32 32 6 Uk))&&(a3 jx wz ud eg fq 0x8a28e0 8 Ul))&&(a3 uv 135241 10783264 fx 32 32 6 Um))&&((((a3 fd ku lj ee fb 0x8e08638e38e5 10 Un)&&(a3 fd ku lj ee 32 32 10 Uo))&&(a3 fd ku lj ee el 0x9a38e4924961861 10 Up))&&(a3 pl ai6 ak6 ea gh 0x209238e0 9 Uq)))&&((((a3 pl ai6 ak6 ea fq 0x9238e0 9 Ur)&&(a3 gv ny np dw es al1 11 Us))&&(a3 uo 302579712 140550144 mg 0 0 5 Ut))&&(a3 ta ak4 yp fx 32 33 7 Uu)))&&((((a3 gv ny np dw et ah9 11 Uv)&&(a3 gv ny np dw es sl 11 Uw))&&(a3 gv ny np dw es sl 11 Ux))&&(a3 gv ny np dw es ak9 11 Uy)))=true:=by decide +kernel
lemma k7:(((((((a3 a9 eh er aN gh 0x228e4924 14 Uz)&&(a3 ji 9664811328 21481424384 eg fh 0x9229638e2 9 Va))&&(a3 sd af4 af0 ds 32 32 10 Vb))&&(a3 mz ai5 29633572 ej fm 0x8a39249a69a68a38e0 11 Vc))&&((((a3 mz ai5 29633572 ej el 0x9249a69a68a38e0 11 Vd)&&(a3 pa af5 ac1 ds fq 0x8a28a3 10 Ve))&&(a3 ab5 12650545371 ac1 dz 32 32 11 Vf))&&(a3 a9 eh er aN ex 0x259a28a38e4925 14 Vg)))&&((((a3 tn 9664811008 21481422848 ie fq 0x8e38e1 8 Vh)&&(a3 gy o3 nx ea 32 33 10 Vi))&&(a3 gy o3 nx ea 32 33 10 Vj))&&(a3 gy o3 nx ea 32 34 10 Vk)))&&((((a3 gy o3 nx ea 32 32 10 Vl)&&(a3 gy o3 nx ea gh 0x219658e3 10 Vm))&&(a3 a9 eh er aN ex 0x259e69e28e38e4 14 Vn))&&(a3 rq 3223015443 55847428132 ea fa 0x269a68e49218a28a2 11 Vo)))=true:=by decide +kernel
lemma k8:(((((((a3 km yi zj eu es al5 8 Vp)&&(a3 km yi zj eu fj an2 8 Vq))&&(a3 km yi zj eu fm 0x8e38618618a28a28a2 8 Vr))&&(a3 tv 11039473792 17314129408 ie 2080 2080 6 Wc))&&((((a3 a9 eh er aN gj yu 14 Vs)&&(a3 ft mh od ei fh 0x8e69a38a3 11 Vt))&&(a3 ab0 ak5 151037440 ie 32 32 6 Vu))&&(a3 L3 839385107 29622304 fx 32 32 5 Vv)))&&((((a3 ga rr sj dx fa 0x238228618a28a28a2 8 Vw)&&(a3 ga rr sj dx el 0x8228618a28a28a2 8 Vx))&&(a3 ga rr sj dx fa 0x238e28618a28a28a1 8 Vy))&&(a3 ga rr sj dx el 0x7e28618a28a28a2 8 Vz)))&&((((a3 ga rr sj dx ex 0x228618a28a28a2 8 Wa)&&(a3 vn 9932181568 17330898432 ie 2080 2080 6 Wb))&&(a3 en gp gn du fm 0x9249659659a28a38e2 11 Wd))&&(a3 en gp gn du es al0 11 We)))=true:=by decide +kernel
lemma k9:(((((((a3 L0 839385299 29625376 dx jt 0x21820 7 Wf)&&(a3 en gp gn du el 0x9a18e39a69248a2 11 Wg))&&(a3 en gp gn du fb 0x8e39a69248a2 11 Wh))&&(a3 en gp gn du fh 0x9668e3921 11 Wi))&&((((a3 en gp gn du fh 0x8e38a4921 11 Wj)&&(a3 en gp gn du 2080 2145 11 Wk))&&(a3 en gp gn du 32 34 11 Wl))&&(a3 en gp gn du 32 34 11 Wm)))&&((((a3 en gp gn du 32 33 11 Wn)&&(a3 en gp gn du fh 0x8649228a2 11 Wo))&&(a3 en gp gn du zg zf 11 Wp))&&(a3 a9 eh er aN gk 0x299e2924965 14 Wq)))&&((((a3 sg 1410420753 21496070148 ra 32 32 9 Wr)&&(a3 a9 eh er aN fm 0x9e79659a68a3924924 14 Ws))&&(a3 ed ff fg ds 2080 2145 10 Wt))&&(a3 ed ff fg ds 32 32 10 Wu)))=true:=by decide +kernel
lemma l3:(((((((a3 ed ff fg ds el vz 10 Jp)&&(a3 ed ff fg ds el wc 10 Jq))&&(a3 ed ff fg ds el wc 10 Jr))&&(a3 ed ff fg ds el vz 10 Js))&&((((a3 ed ff fg ds el 0x965965861861862 10 Jt)&&(a3 ed ff fg ds et kt 10 Ju))&&(a3 ed ff fg ds et kt 10 Jv))&&(a3 ed ff fg ds et ai2 10 Jw)))&&((((a3 ed ff fg ds et ai0 10 Jx)&&(a3 ed ff fg ds et kt 10 Jy))&&(a3 ed ff fg ds et ah8 10 Jz))&&(a3 ed ff fg ds es sn 10 Ka)))&&((((a3 ed ff fg ds es al4 10 Kb)&&(a3 ed ff fg ds es al2 10 Kc))&&(a3 ed ff fg ds es sn 10 Kd))&&(a3 ed ff fg ds 32 33 10 Ke)))=true:=by decide +kernel
lemma l4:(((((((a3 ed ff fg ds 32 33 10 Kf)&&(a3 ed ff fg ds 32 32 10 Kg))&&(a3 ed ff fg ds 32 32 10 Kh))&&(a3 ed ff fg ds fj an0 10 Ki))&&((((a3 ed ff fg ds fj am9 10 Kj)&&(a3 fd ku lj ee 32 33 10 Kk))&&(a3 fc kn jw dx 32 32 9 Kl))&&(a3 fd ku lj ee 32 32 10 Km)))&&((((a3 jx wz ud eg gh 0x218238a3 8 Kn)&&(a3 jx wz ud eg jt 0x23863 8 Ko))&&(a3 jx wz ud eg fq 0x8638a3 8 Kp))&&(a3 fd ku lj ee gk 0x24925961861 10 Kq)))&&((((a3 a9 eh er aN el 0x9639659e28e3924 14 Kr)&&(a3 a9 eh er aN ij vy 14 Ks))&&(a3 a9 eh er aN fa 0x299e7924925965965 14 Kt))&&(a3 ah1 1785882 14721060 wn fh 0x8e39248a0 9 Ku)))=true:=by decide +kernel
lemma l5:(((((((a3 am5 217555 11300 0x3ffffffffffff gk yy 9 Kv)&&(a3 262143 217563 44580 an3 2080 2080 10 Kw))&&(a3 ew iu ia ef 32 32 11 Kx))&&(a3 gg my lx ei 32 34 10 Ky))&&((((a3 gg my lx ei 32 34 10 Kz)&&(a3 gg my lx ei 32 33 10 La))&&(a3 gg my lx ei 32 33 10 Lb))&&(a3 gg my lx ei 32 34 10 Lc)))&&((((a3 gg my lx ei fq 0x862862 10 Ld)&&(a3 ew iu ia ef 2080 2081 11 Le))&&(a3 ew iu ia ef 2080 2145 11 Lf))&&(a3 ew iu ia ef 2080 2146 11 Lg)))&&((((a3 ew iu ia ef fq 0x9608e3 11 Lh)&&(a3 ew iu ia ef 32 34 11 Li))&&(a3 uq 370758099 21242884 fl 32 32 10 Lj))&&(a3 ew iu ia ef 32 32 11 Lk)))=true:=by decide +kernel
lemma l6:(((((((a3 ro 604131649 16779300 lk 32 32 7 Ll)&&(a3 iq oi rc fl 2080 2145 9 Lm))&&(a3 iq oi rc fl 32 31 9 Ln))&&(a3 iq oi rc fl fa 0x208a28a38e38e38e3 9 Lo))&&((((a3 iq oi rc fl fa 0x1f8a28a38e38e38e3 9 Lp)&&(a3 iq oi rc fl fa 0x218a28a38e38e38e3 9 Lq))&&(a3 iq oi rc fl el 0x8a28a38e38e38e3 9 Lr))&&(a3 ew iu ia ef 32 34 11 Ls)))&&((((a3 ew iu ia ef 32 32 11 Lt)&&(a3 ew iu ia ef 32 34 11 Lu))&&(a3 ew iu ia ef el 0x8629659618a28e5 11 Lv))&&(a3 a9 eh er aN fa 0x279e78a3924924925 14 Lw)))&&((((a3 a9 eh er aN fb 0x9a7924925965 14 Lx)&&(a3 ii nz nv ea 32 33 10 Ly))&&(a3 aj9 ak3 yp wn 2080 2080 8 Lz))&&(a3 ii nz nv ea fq 0x8628e3 10 Ma)))=true:=by decide +kernel
lemma l7:(((((((a3 ii nz nv ea 32 34 10 Mb)&&(a3 ii nz nv ea 32 33 10 Mc))&&(a3 ii nz nv ea fb 0x9639259628a3 10 Md))&&(a3 a9 eh er aN fk wu 14 Me))&&((((a3 s3 aj2 ak7 ea ex 0x208628e48628a3 10 Mf)&&(a3 s3 aj2 ak7 ea fb 0x8628e48628a3 10 Mg))&&(a3 a9 eh er aN fa 0x269e79e78a38e4924 14 Mh))&&(a3 ev ic ib du 2080 2145 11 Mi)))&&((((a3 sd af4 af0 ds fq 0x8e4821 9 Mj)&&(a3 ev ic ib du iw ah5 11 Mk))&&(a3 ev ic ib du 2080 2145 11 Ml))&&(a3 ev ic ib du 2080 2210 11 Mm)))&&((((a3 ev ic ib du 32 33 11 Mn)&&(a3 ev ic ib du 32 34 11 Mo))&&(a3 ev ic ib du 32 33 11 Mp))&&(a3 ev ic ib du 32 33 11 Mq)))=true:=by decide +kernel
lemma N0:((((a3 ev ic ib du et ai3 11 Mr)&&(a3 ev ic ib du et ai1 11 Ms))&&(a3 ev ic ib du es al3 11 Mt))&&((a3 a9 eh er aN iw ah3 14 Mu)&&(a3 a9 eh er aN dy oe 14 Mv)))=true:=by decide +kernel
lemma qb1:a5 pu 1654784 4202496 255 0 0 4 [] dH an9=true:=by decide +kernel
lemma s0:Y pu an9 4:=c9 (F (F l9)) a4 qb1
lemma s1:Y jb ao0 4:=U (F (F (F b6))) s0
lemma e7:Y s8 ao0 4:=U (I (F (F b6))) s1
lemma qb2:a5 af3 9663676736 4294967808 255 0 0 4 [] dI ao4=true:=by decide +kernel
lemma qb3:Y af3 ao4 4:=c9 (I (F l9)) a4 qb2
lemma qb4:Y wv ao1 4:=U (H (F (F b6))) qb3
lemma K2:Y wf ao0 4:=U (G (F (F b6))) qb4
lemma Bc:Y py ao0 4:=U (F (I (F b6))) s1
lemma u5:Y te ao1 4:=U (I (I (F b6))) Bc
lemma u6:Y ou ao0 4:=U (H (I (F b6))) u5
lemma Am:Y s9 ao0 4:=U (G (I (F b6))) u6
lemma An:Y uh ao2 4:=U (F (H (F b6))) u5
lemma Ao:Y yn ao2 4:=U (I (H (F b6))) An
lemma Q9:Y ng ao6 4:=U (H (H (F b6))) Ao
lemma R0:Y pv ao6 4:=U (G (H (F b6))) Q9
abbrev bd7:=G (F b6)
lemma J7:Y um ao6 4:=U (F bd7) R0
lemma qay:a5 fr 570560515 16785440 yr jt yw 7 [] bQ ap0=true:=by decide +kernel
lemma x2:Y fr ap0 7:=c9 (H (F l9)) (E (a2 (I bd7) e7) (E (a2 (I bd7) Am) (E (a2 (H bd7) J7) a4))) qay
lemma J6:Y oy ao5 4:=U (G bd7) Ao
lemma Ap:Y mb ao5 4:=U (F (F (I b6))) J6
lemma Gs:Y mb ao6 4:=U (I (F (I b6))) Ap
lemma qaz:a5 xl 8925478912 21609054208 511 0 0 4 [] bS ao4=true:=by decide +kernel
lemma cH:Y xl ao4 4:=c9 (G (F l9)) a4 qaz
lemma Gt:Y xn ao4 4:=U (H (F (I b6))) cH
lemma Gu:Y xq ao3 4:=U (G (F (I b6))) Gt
lemma cI:Y aj8 ao0 4:=U (F (I (I b6))) Gu
lemma E0:Y ut ao0 4:=U (I (I (I b6))) K2
lemma R1:Y 90134 ao5 4:=U (H (I (I b6))) E0
lemma cJ:Y 204850 ao5 4:=U (G (I (I b6))) R1
lemma Aq:Y ug ao5 4:=U (F (H (I b6))) cJ
lemma R2:Y it ap0 7:=U (I (H (I b6))) x2
lemma Gv:Y ul ao6 4:=U (H (H (I b6))) Q9
lemma qaA:a5 aa0 805306384 3104 511 0 0 3 [] bT ap0=true:=by decide +kernel
lemma cK:Y aa0 ap0 3:=c9 (F (I l9)) a4 qaA
lemma qaB:a5 St 839057554 11296 lk jt 0x238a2 7 [] bU ap0=true:=by decide +kernel
lemma cL:Y St ap0 7:=c9 (I (I l9)) (E (a2 (H bd7) Gs) (E (a2 (H bd7) Gv) (E cK a4))) qaB
lemma qaC:a5 al7 659456 8658944 511 0 0 3 [] bV X=true:=by decide +kernel
lemma cM:a6 al7 3:=h7 (H (I l9)) a4 qaC
lemma qaD:a5 iz aj6 25436160 mg 32 34 6 [] bW an9=true:=by decide +kernel
lemma R3:Y iz an9 6:=c9 (G (I l9)) (E (J 4091 cM) a4) qaD
lemma J8:Y me an9 6:=U (G (H (I b6))) R3
lemma Gw:Y jf ao8 6:=U (F (G (I b6))) J8
lemma Ar:Y iv ao8 6:=U (I (G (I b6))) Gw
lemma cN:Y rv ao8 6:=U (H (G (I b6))) Ar
lemma Gx:Y oc ao8 6:=U (G (G (I b6))) cN
lemma E1:Y ka ao0 6:=U (F (F (H b6))) Gx
lemma R4:Y iy ao0 6:=U (I (F (H b6))) E1
set_option maxHeartbeats 0 in
lemma qaE:a5 fy ol rd gi el 0x9658e58a2965962 10 [] bX ap0=true:=by decide +kernel
lemma Gy:Y fy ap0 10:=c9 (F (H l9)) (E x2 (E (a2 (H bd7) Gs) (E (a2 (H bd7) J7) (E (a2 (I bd7) cI) (E R2 (E cL (E (a2 (I bd7) u6) (E (a2 (I bd7) R4) (E (a2 (I bd7) Am) (E (a2 (H bd7) R0) a4)))))))))) qaE
lemma qaO:Y se ar5 10:=U (H (F (H b6))) Gy
lemma qaP:Z a9 ar5 14 ar5:=f8 f6 f9 (G (F (H b6))) qaO
lemma qaQ:Z a9 ap0 14 ap0:=f8 f6 f9 (F (I (H b6))) Gy
lemma As:Y uz ao4 4:=U (I (I (H b6))) Gu
lemma R5:Y kr ao4 4:=U (H (I (H b6))) Ap
lemma Hd:Y uw an9 4:=U (G (I (H b6))) s0
abbrev be7:=H (H b6)
lemma Nk:Y 229432 an9 4:=U (F be7) Hd
lemma qaF:a5 pb 8590131224 51539640352 mg jt yw 7 [] bY ap6=true:=by decide +kernel
lemma Gz:Y pb ap6 7:=c9 (I (H l9)) (E (a2 (I be7) As) (E (a2 (I be7) R5) (E (a2 (H be7) Nk) a4))) qaF
lemma At:Y iy ap8 7:=U (G be7) Gz
lemma Ha:Y ka ap8 7:=U (F (G (H b6))) At
lemma cO:Y jh ar1 7:=U (I (G (H b6))) Ha
lemma qaG:a5 xt 1048592 21479030788 255 0 0 4 [] bZ ao1=true:=by decide +kernel
lemma cP:Y xt ao1 4:=c9 (H (H l9)) a4 qaG
lemma E2:Y nf ao0 4:=U (H (G (H b6))) cP
lemma cQ:Y aj0 ao6 4:=U (G (G (H b6))) E2
lemma cR:Y ae4 ao3 4:=U (F (F (G b6))) cQ
lemma qaH:a5 ms 1410334720 21496070144 mg 2080 2145 6 [] cA ao3=true:=by decide +kernel
lemma cS:Y ms ao3 6:=c9 (G (H l9)) (E Gu (E cR a4)) qaH
lemma Au:Y vg ao9 6:=U (I (F (G b6))) cS
lemma Av:Y ig ao8 6:=U (H (F (G b6))) Au
lemma Aw:Y gr ao8 6:=U (G (F (G b6))) Av
lemma R6:Y gf ao4 6:=U (F (I (G b6))) cS
lemma cT:Y tq ao4 6:=U (I (I (G b6))) R6
lemma J9:Y je ao2 6:=U (H (I (G b6))) cT
lemma cU:Y kz ao2 6:=U (G (I (G b6))) J9
lemma K0:Y kg ao7 6:=U (F (H (G b6))) cU
lemma cV:Y ag9 ao8 6:=U (I (H (G b6))) K0
lemma cW:Y lg ao8 6:=U (H (H (G b6))) cV
lemma qaI:a5 ag7 34082816 17047552 511 0 0 4 [] cB an9=true:=by decide +kernel
lemma cX:Y ag7 an9 4:=c9 (F (G l9)) a4 qaI
lemma Hb:Y aa6 ao8 4:=U (G (H (G b6))) cX
lemma R7:Y tk ao6 4:=U (F (G (G b6))) Hb
lemma R8:Y os ao6 4:=U (I (G (G b6))) R7
lemma Hc:Y mf an9 4:=U (H (G (G b6))) K2
lemma K1:Y rx ao6 4:=U (G (G (G b6))) Hc
abbrev bf9:=F (F c8)
lemma cY:Y ah0 ao6 4:=U (F bf9) K1
lemma Yy:Y nf ao8 4:=U (I bf9) E2
set_option maxHeartbeats 0 in
lemma qaJ:a5 fe ot ox eg ex 0x259659658e38e2 10 [] cC ar1=true:=by decide +kernel
lemma Ax:Y fe ar1 10:=c9 (I (G l9)) (E cO (E (a2 (H bf9) Aw) (E (a2 (H bf9) cW) (E (a2 (H bf9) Av) (E (a2 (G bf9) R8) (E (a2 (G bf9) cY) (E (a2 (H bf9) Hb) (E (a2 (G bf9) J7) (E (a2 (H bf9) Yy) a4))))))))) qaJ
lemma cZ:Y gl ap6 10:=U (F (I (F c8))) Ax
lemma qaR:Y gb aq3 10:=U (I (I (F c8))) cZ
lemma qaS:Z a9 aq3 14 aq3:=f8 f6 f9 (H (I (F c8))) qaR
lemma dA:Y tm ap0 7:=U (G (I (F c8))) x2
lemma qaT:Y mu ap7 7:=U (F (H (F c8))) dA
lemma qaU:Y ja ap7 7:=U (I (H (F c8))) R2
lemma dB:Y aj1 ao0 4:=U (H (H (F c8))) E2
lemma dC:Y ac7 ao0 4:=U (G (H (F c8))) dB
lemma qaK:a5 lq 10200547392 34510735872 mg jt yw 7 [] cD ap0=true:=by decide +kernel
lemma Ay:Y lq ap0 7:=c9 (H (G l9)) (E (a2 (I bd7) dC) (E (a2 (H bd7) R7) (E (a2 (H bd7) cQ) a4))) qaK
lemma dD:Y je ap7 7:=U (F (G (F c8))) Ay
lemma R9:Y fs ap0 7:=U (I (G (F c8))) Ay
lemma dE:Y gf aq7 7:=U (H (G (F c8))) R9
lemma qaL:bb3 33 9 [] cE aq7=true:=by decide +kernel
lemma qaV:Z eo aq7 9 []:=a8 (G (G l9)) (E dE a4) qaL
lemma qaW:Y jf ao6 6:=U (G (G (F c8))) Gw
lemma Nw:Y ai9 ao6 4:=U (F (F (I c8))) Aq
lemma qaM:a5 ai8 571080714 144744480 ie gh 0x238638e3 8 [] cF ap0=true:=by decide +kernel
lemma qaX:Y ai8 ap0 8:=c9 (F (F m0)) (E (a2 (H bd7) Gs) (E (a2 (I bd7) E2) (E (a2 (H bd7) Q9) (E (a2 (H bd7) qaW) (E (a2 (H bd7) Nw) a4))))) qaM
lemma qaY:Y tn as1 8:=U (I (F (I c8))) qaX
lemma qaN:bb3 32 9 [dj] cG as1=true:=by decide +kernel
lemma qaZ:Z eo as1 9 [dj]:=a8 (I (F m0)) (E qaY a4) qaN
lemma x3:Y fs ao0 6:=U (H (F (I c8))) Aw
lemma S0:Y pk an9 6:=U (G (F (I c8))) x3
lemma E3:Y ld an9 6:=U (F (I (I c8))) S0
lemma qb0:Y ah0 an9 4:=U (I (I (I c8))) Hd
lemma B2:Y oz an9 4:=U (H (I (I c8))) Hd
lemma yS:a5 uu 135371 43552 fx jt 0x228a0 7 [] Oj an9=true:=by decide +kernel
lemma Cs:Y uu an9 7:=c9 (H (F m0)) (E E3 (E qb0 (E B2 a4))) yS
lemma q3F:Y s4 ao8 7:=U (G (I (I c8))) Cs
lemma yT:a5 je 10737483904 17179911680 mg 0 0 5 [] Ok X=true:=by decide +kernel
lemma Ct:a6 je 5:=h7 (G (F m0)) a4 yT
lemma U3:a6 kz 5:=a7 (U (F (H (I c8))) (a1 Ct))
lemma U4:a6 pk 5:=a7 (U (I (H (I c8))) (a1 U3))
lemma u0:a6 fs 5:=a7 (U (H (H (I c8))) (a1 U4))
lemma U5:a6 pt 5:=a7 (U (G (H (I c8))) (a1 u0))
lemma o2:a6 ig 5:=a7 (U (F (G (I c8))) (a1 U5))
lemma p4:a6 gr 5:=a7 (U (I (G (I c8))) (a1 o2))
lemma p5:a6 lg 5:=a7 (U (H (G (I c8))) (a1 p4))
lemma yU:a5 mq 2149203968 38663102464 mg 0 0 5 [] Ol X=true:=by decide +kernel
lemma Wz:a6 mq 5:=h7 (F (I m0)) a4 yU
lemma Cu:a6 xv 5:=a7 (U (G (G (I c8))) (a1 Wz))
lemma U6:a6 vx 5:=a7 (U (F (F (H c8))) (a1 Cu))
lemma U7:a6 ow 5:=a7 (U (I (F (H c8))) (a1 U6))
lemma B3:a6 oc 5:=a7 (U (H (F (H c8))) (a1 U7))
lemma N1:a6 58254 5:=a7 (U (G (F (H c8))) (a1 B3))
lemma Xa:a6 3727374 5:=a7 (U (F (I (H c8))) (a1 N1))
lemma B4:a6 td 5:=a7 (U (I (I (H c8))) (a1 Cu))
lemma N2:a6 me 5:=a7 (U (H (I (H c8))) (a1 B4))
lemma B5:a6 ze 5:=a7 (U (G (I (H c8))) (a1 N2))
lemma r8:a6 ob 5:=a7 (U (F (H (H c8))) (a1 B5))
lemma U8:a6 sr 5:=a7 (U (I (H (H c8))) (a1 r8))
lemma G7:a6 wm 5:=a7 (U (H (H (H c8))) (a1 U8))
lemma yV:a5 ni 1720330 10526756 ie fq 0x861861 7 [] Om X=true:=by decide +kernel
lemma G8:a6 ni 7:=h7 (I (I m0)) (E p5 (E U4 (E Xa (E G7 a4)))) yV
lemma U9:Y ng an9 4:=U (G (H (H c8))) Hc
lemma Cv:Y tb ao7 4:=U (F (G (H c8))) U9
lemma Xb:Y oy ao8 4:=U (I (G (H c8))) Cv
lemma Xc:Y mb ao8 4:=U (H (G (H c8))) Xb
lemma yW:a5 po aj3 ak8 dx fb 0x9249218628a2 9 [] On ao8=true:=by decide +kernel
lemma Xd:Y po ao8 9:=c9 (H (I m0)) (E cW (E Gw (E Ar (E q3F (E (J 4094 G8) (E Hb (E Xc (E Xb a4)))))))) yW
lemma V0:Y eo ap2 9:=U (G (G (H c8))) Xd
lemma q3G:Z eo ar6 9 ay7:=t9 ay7 (a2 (F (F (G c8))) V0)
lemma Cw:Y xm ao4 4:=U (I (F (G c8))) cR
lemma G9:Y kq ao4 4:=U (H (F (G c8))) Hc
lemma q3H:Y vv ao4 4:=U (G (F (G c8))) G9
lemma yX:a5 jl 10739073024 21481168896 ie fq 0x8a38e1 8 [] Oo ap4=true:=by decide +kernel
abbrev be8:=F (I (G c8))
lemma Cx:Y jl ap4 8:=c9 (G (I m0)) (E (a2 be8 R6) (E (a2 be8 Cw) (E (a2 be8 q3H) (E (J 3575 U3) a4)))) yX
lemma Cy:Y jl ap1 8:=U (I (I (G c8))) Cx
lemma H0:Y gc ap1 8:=U (H (I (G c8))) Cy
lemma q3I:Y gc ap5 8:=U (G (I (G c8))) H0
lemma yY:bb3 32 9 ba1 Op ap5=true:=by decide +kernel
lemma q3J:Z eo ap5 9 ba1:=a8 (F (H m0)) (E q3I a4) yY
lemma q3K:Y ph ao9 6:=U (F (H (G c8))) Gx
lemma B6:Y jd ao1 6:=U (I (H (G c8))) K0
lemma Cz:Y gf ao9 6:=U (H (H (G c8))) B6
lemma H1:Y 910 ao7 4:=U (G (H (G c8))) u5
lemma H2:Y sk ao7 4:=U (F (G (G c8))) H1
lemma q3L:Y uc ao9 4:=U (I (G (G c8))) H2
lemma q3M:Y 25776193536 ao9 4:=U (H (G (G c8))) cP
lemma B7:a6 gf 5:=a7 (U (G (G (G c8))) (a1 p5))
abbrev bj6:=F (F c1)
lemma V1:a6 pf 5:=a7 (U (F bj6) (a1 B7))
lemma N3:a6 kg 5:=a7 (U (I bj6) (a1 V1))
lemma Da:a6 jd 5:=a7 (U (H bj6) (a1 N3))
lemma yZ:a5 eo kk jq dx gh 0x239248a2 9 at7 Oq ao9=true:=by decide +kernel
lemma q3N:Z eo ao9 9 at7:=a8 (I (H m0)) (E q3K (E Cz (E q3L (E q3M (E (J 4063 Da) a4))))) yZ
abbrev bj7:=I (F c1)
lemma q3O:Z eo ao9 9 ba1:=b3 bR (G bj6) q3J (b2 (F bj7) q3N)
lemma q3P:Z eo ao9 9 ay7:=b3 dq (I bj7) q3G (b2 (H bj7) q3O)
abbrev bf7:=H (F c1)
lemma q3Q:Z eo ao9 9 [dj]:=b3 bL (G bj7) qaZ (b2 (F bf7) q3P)
lemma q3R:Z eo ao9 9 []:=b3 dj (I bf7) qaV (b2 (H bf7) q3Q)
lemma Db:Y eo ao9 9:=e6 q3R
lemma Xe:Y rt ao6 9:=U (G bf7) Db
lemma Xf:Y ad2 ao2 9:=U (F (G (F c1))) Xe
lemma H3:Y sc ao2 9:=U (I (G (F c1))) Xf
lemma zA:bc8 0x8a4924 12 [] Os ap7=true:=by decide +kernel
abbrev bf4:=H (G (F c1))
lemma q3S:Z fp ap7 12 []:=a8 (H (H m0)) (E qaT (E qaU (E dD (E (a2 bf4 H3) a4)))) zA
lemma q3T:Y la ap5 7:=U (G (G (F c1))) cO
lemma B8:Y fz ap1 8:=U (F (F (I c1))) H0
lemma q3U:Y kf ap5 8:=U (I (F (I c1))) B8
lemma q3V:Y lr ap5 8:=U (H (F (I c1))) H0
lemma q3W:Y pf ao9 6:=U (G (F (I c1))) K0
lemma Xg:Y wy ao1 4:=U (F (I (I c1))) U9
lemma N4:Y mf ao1 4:=U (I (I (I c1))) Cv
lemma zB:a5 md 302584000 21242880 fx jt 0x218a2 7 [] Ot ao1=true:=by decide +kernel
lemma y8:Y md ao1 7:=c9 (G (H m0)) (E Xg (E N4 (E (J 4087 N2) a4))) zB
lemma V2:Y jo ao9 7:=U (H (I (I c1))) y8
lemma Dc:Y jp ao9 7:=U (G (I (I c1))) V2
abbrev bg0:=H (I c1)
lemma H4:Y lc ao4 4:=U (F bg0) R5
lemma N5:Y mv ao2 4:=U (I bg0) H4
lemma zC:a5 ad3 9999307097 21625865732 ds fh 0x9a39228a3 11 [] Ou ap5=true:=by decide +kernel
lemma q3X:Y ad3 ap5 11:=c9 (F (G m0)) (E q3T (E q3U (E q3V (E (a2 (H bg0) q3W) (E (a2 (H bg0) Dc) (E (a2 (G bg0) N5) a4)))))) zC
lemma zD:a5 fp ly lw ej 32 32 12 [ec] Ov ap5=true:=by decide +kernel
lemma q3Y:Z fp ap5 12 [ec]:=a8 (I (G m0)) (E q3X a4) zD
lemma q3Z:Y sy aq4 7:=U (F (G (I c1))) R2
lemma Dd:Y mt ao3 6:=U (I (G (I c1))) E1
lemma H5:Y im ao4 6:=U (H (G (I c1))) Dd
lemma N6:Y ln ao4 6:=U (G (G (I c1))) H5
lemma De:Y mr ao2 6:=U (F (F (H c1))) N6
lemma q40:Y la ao2 6:=U (I (F (H c1))) De
lemma N7:Y lv ao2 4:=U (H (F (H c1))) K1
lemma Df:Y xw ao2 4:=U (G (F (H c1))) N7
lemma Xh:Y ae8 ao2 4:=U (F (I (H c1))) G9
lemma q41:Y kq ao2 4:=U (I (I (H c1))) G9
lemma Xi:Y ae9 ao2 4:=U (H (I (H c1))) Q9
lemma zE:a5 vl 12113219584 17330905088 fx fb 0x8e38e38e3861 8 [] Ow ao2=true:=by decide +kernel
lemma Dg:Y vl ao2 8:=c9 (H (G m0)) (E q40 (E De (E N5 (E N7 (E Df (E Xh (E q41 (E Xi a4)))))))) zE
lemma H6:Y jv ap2 8:=U (G (I (H c1))) Dg
lemma Xj:Y md an9 8:=U (F (H (H c1))) H6
lemma B9:Y jb an9 4:=U (I (H (H c1))) s0
lemma N8:Y vs an9 4:=U (H (H (H c1))) s0
lemma zF:a5 px ak3 21241856 lk fq 0x8a28a0 7 [] Ox an9=true:=by decide +kernel
lemma V3:Y px an9 7:=c9 (G (G m0)) (E J8 (E B9 (E N8 (E s0 a4)))) zF
lemma Xk:Y so an9 7:=U (G (H (H c1))) V3
lemma q42:Y 91520 an9 4:=U (F (G (H c1))) N8
lemma zG:a5 ak2 370758080 21242880 gi gk yy 9 [] Oy an9=true:=by decide +kernel
lemma q43:Y ak2 an9 9:=c9 (F (F m1)) (E Xj (E Xk (E V3 (E q42 (E B9 (E N8 (E s0 a4))))))) zG
lemma Dh:Y xo ao2 9:=U (I (G (H c1))) q43
lemma N9:Y wi ao0 4:=U (H (G (H c1))) Bc
lemma V4:Y ov ao3 4:=U (G (G (H c1))) N9
abbrev bg8:=F (G c1)
lemma Di:Y py ao7 4:=U (F bg8) V4
lemma zH:a5 iz aj6 25436160 mg 2080 2145 6 [] Oz ap0=true:=by decide +kernel
lemma Dj:Y iz ap0 6:=c9 (I (F m1)) (E (a2 (I bd7) e7) (E (a2 (H bd7) Q9) a4)) zH
lemma q44:Y vw aq0 6:=U (I bg8) Dj
lemma q45:Y 419432000 ao3 4:=U (H bg8) Cw
lemma zI:a5 pe 9999221056 21625832960 ie fq 0x863863 8 [] Pa aq0=true:=by decide +kernel
abbrev bg4:=I (G c1)
lemma Dk:Y pe aq0 8:=c9 (H (F m1)) (E (a2 (G bg8) Di) (E q44 (E (a2 (F bg4) q45) (E (a2 (F bg4) Dd) a4)))) zI
lemma q46:Y kf aq4 8:=U (I bg4) Dk
lemma zJ:a5 xk 11106517402 21609055748 eu 32 32 9 [] Pb aq4=true:=by decide +kernel
lemma Xl:Y xk aq4 9:=c9 (G (F m1)) (E q46 a4) zJ
lemma q47:Y 31138633565 aq4 9:=U (H bg4) Xl
lemma zK:bc8 0x8a28a4 12 [ec,dv] Pc aq4=true:=by decide +kernel
lemma q48:Z fp aq4 12 [ec,dv]:=a8 (F (I m1)) (E q3Z (E (a2 (G bg4) Dh) (E Xl (E q47 a4)))) zK
lemma Xm:Y kp ar0 8:=U (F (H (G c1))) Cy
lemma q49:Y lr ar0 8:=U (I (H (G c1))) H0
lemma q4a:Y kf ar0 8:=U (H (H (G c1))) B8
lemma V5:Y kh ap3 7:=U (G (H (G c1))) x2
lemma Xn:Y ja ap3 7:=U (F (G (G c1))) V5
lemma q4b:Y sy ar2 7:=U (I (G (G c1))) Xn
lemma zL:bc9 33 9 [] Pd ar2=true:=by decide +kernel
lemma q4c:Z ez ar2 9 []:=a8 (I (I m1)) (E q4b a4) zL
lemma zM:bc9 33 9 [4032] Pe ap3=true:=by decide +kernel
lemma q4d:Z ez ap3 9 [4032]:=a8 (H (I m1)) (E V5 a4) zM
lemma Dl:Y yz as0 7:=U (H (G (G c1))) x2
lemma q4e:Y sy as2 7:=U (G (G (G c1))) Dl
lemma zN:bc9 33 9 aw3 Pf as2=true:=by decide +kernel
lemma q4f:Z ez as2 9 aw3:=a8 (G (I m1)) (E q4e a4) zN
lemma q4g:Y sp ao5 4:=U (F (F (F c3))) Ap
lemma q4h:Y zi ao5 4:=U (I (F (F c3))) R1
lemma q4i:Y ag5 ao5 4:=U (H (F (F c3))) cJ
lemma Xo:Y ur ao5 4:=U (G (F (F c3))) Aq
lemma Dm:Y ag8 ao5 4:=U (F (I (F c3))) H2
lemma q4j:Y ab4 ao5 4:=U (I (I (F c3))) R5
lemma Xp:Y tb ao5 4:=U (H (I (F c3))) J6
lemma Xq:Y uw ao5 4:=U (G (I (F c3))) Aq
lemma q4k:Y jb ao5 4:=U (F (H (F c3))) Xq
lemma q4l:Y 91520 ao5 4:=U (I (H (F c3))) R1
lemma q4m:Y 24966 ao5 4:=U (H (H (F c3))) J6
set_option maxHeartbeats 0 in
lemma zO:a5 ez rz ua lh fm 0x924924924924924924 9 at4 Pg ao5=true:=by decide +kernel
lemma q4n:Z ez ao5 9 at4:=a8 (F (H m1)) (E q4g (E J6 (E q4h (E q4i (E Xo (E Dm (E q4j (E Xp (E R1 (E q4k (E q4l (E q4m a4)))))))))))) zO
lemma q4o:Z ez ao5 9 aw3:=b3 63 (G (H (F c3))) q4f (b2 (F (G (F c3))) q4n)
lemma q4p:Z ez ao5 9 [4032]:=b3 dt (I (G (F c3))) q4d (b2 (H (G (F c3))) q4o)
abbrev bj8:=F (I c3)
lemma q4q:Z ez ao5 9 []:=b3 4032 (G (G (F c3))) q4c (b2 (F bj8) q4p)
lemma Dn:Y ez ao5 9:=e6 q4q
lemma V6:Y ez ao7 9:=U (I bj8) Dn
lemma v9:Y ix ao2 6:=U (H bj8) K0
lemma Xr:Y kr ao9 4:=U (G bj8) Xc
abbrev bg9:=I (I c3)
lemma O0:Y ab4 ao7 4:=U (F bg9) Xr
lemma q4r:Y ov ao2 4:=U (I bg9) V4
lemma zP:a5 fp ly lw ej ex 0x279e59628a38e3 12 ba4 Ph ar0=true:=by decide +kernel
lemma q4s:Z fp ar0 12 ba4:=a8 (I (H m1)) (E Xm (E q49 (E q4a (E (a2 (H bg9) H3) (E (a2 (G bg9) V6) (E (a2 (H bg9) J9) (E (a2 (H bg9) v9) (E (a2 (G bg9) O0) (E (a2 (H bg9) q4r) a4))))))))) zP
lemma q4t:Y ja aq5 7:=U (F (H (I c3))) x2
lemma Xs:Y mu aq5 7:=U (I (H (I c3))) dA
lemma q4u:Y ix aq5 7:=U (H (H (I c3))) Ay
lemma q4v:Y gc ap7 8:=U (G (H (I c3))) Dk
lemma zQ:bb3 32 9 [] Pi ap7=true:=by decide +kernel
lemma q4w:Z eo ap7 9 []:=a8 (H (H m1)) (E q4v a4) zQ
abbrev bj9:=G (I c3)
lemma q4x:Z eo ar4 9 [bR]:=t9 [bR] (a2 (F bj9) V0)
lemma Do:Y ky ap6 7:=U (I bj9) Gz
lemma zR:bb3 33 9 ay6 Pj ap6=true:=by decide +kernel
lemma q4y:Z eo ap6 9 ay6:=a8 (G (H m1)) (E Do a4) zR
lemma Dp:Y lv an9 4:=U (H bj9) H2
lemma Xt:Y tf aq1 6:=U (G bj9) Dj
lemma q4z:Y ph aq1 6:=U (F (F (H c3))) Dj
lemma Dq:Y xp ao2 7:=U (I (F (H c3))) V3
lemma Xu:Y ad5 an9 7:=U (H (F (H c3))) Dq
lemma zS:a5 13844532 1261584 12582948 mg 0 0 5 [] Pk an9=true:=by decide +kernel
lemma q4A:Y 13844532 an9 5:=c9 (F (G m1)) a4 zS
lemma Xv:Y 9850917 an9 5:=U (G (F (H c3))) q4A
lemma zT:a5 3146508 1048840 2097668 511 0 0 3 [] Pl X=true:=by decide +kernel
lemma q4B:a6 3146508 3:=h7 (I (G m1)) a4 zT
lemma zU:a5 ab3 102236170 136314884 yr 0 0 4 [] Pm X=true:=by decide +kernel
lemma Xw:a6 ab3 4:=h7 (H (G m1)) a4 zU
lemma V7:a6 yq 4:=a7 (U (F (I (H c3))) (a1 Xw))
lemma H7:a6 uj 4:=a7 (U (I (I (H c3))) (a1 V7))
lemma q4C:a6 620908581 4:=a7 (U (H (I (H c3))) (a1 H7))
lemma zV:a5 il aj4 25428004 fx 2080 2209 7 [] Pn an9=true:=by decide +kernel
lemma V8:Y il an9 7:=c9 (G (G m1)) (E Xv (E (J 4091 q4C) a4)) zV
lemma Dr:Y xr an9 7:=U (G (I (H c3))) V8
lemma zW:a5 eo kk jq dx gh 0x218628a4 9 az8 Po aq1=true:=by decide +kernel
abbrev be1:=F (H (H c3))
lemma q4D:Z eo aq1 9 az8:=a8 (F (F m2)) (E (a2 be1 Dp) (E Xt (E q4z (E (a2 be1 Xu) (E (a2 be1 Dr) a4))))) zW
lemma r9:a6 sq 7:=a7 (U (I (H (H c3))) (a1 G8))
lemma n4:a6 ir 7:=a7 (U (H (H (H c3))) (a1 r9))
lemma C0:a6 lp 7:=a7 (U (G (H (H c3))) (a1 n4))
lemma o4:a6 jm 7:=a7 (U (F (G (H c3))) (a1 C0))
lemma w1:a6 gc 7:=a7 (U (I (G (H c3))) (a1 o4))
lemma V9:Y am7 an9 4:=U (H (G (H c3))) u5
lemma Xx:Y uc an9 4:=U (G (G (H c3))) H2
lemma zX:a5 eo kk jq dx gk 0x23924921861 9 at7 Pp an9=true:=by decide +kernel
lemma q4E:Z eo an9 9 at7:=a8 (I (F m2)) (E (J 4091 w1) (E Dr (E Xu (E V9 (E Dp (E Xx (E (J 4091 B7) a4))))))) zX
abbrev bh9:=F (G c3)
lemma q4F:Z eo an9 9 az8:=b3 bL (F bh9) q4D (b2 (I bh9) q4E)
lemma q4G:Z eo an9 9 ay6:=b3 dj (H bh9) q4y (b2 (G bh9) q4F)
abbrev bg5:=I (G c3)
lemma q4H:Z eo an9 9 [bR]:=b3 dq (F bg5) q4x (b2 (I bg5) q4G)
lemma q4I:Z eo an9 9 []:=b3 bR (H bg5) q4w (b2 (G bg5) q4H)
lemma O1:Y eo an9 9:=e6 q4I
lemma W0:Y li ao3 9:=U (F (H (G c3))) O1
lemma q4J:Y pc ao5 9:=U (I (H (G c3))) W0
lemma W1:Y s2 ao0 4:=U (H (H (G c3))) N9
lemma q4K:Y ov ao0 4:=U (G (H (G c3))) K2
lemma w3:Y kb ao0 4:=U (F (G (G c3))) Bc
lemma zY:a5 oj 872415569 16780324 fx fb 0x8638e38e38e1 8 [] Pq ao0=true:=by decide +kernel
lemma W2:Y oj ao0 8:=c9 (H (F m2)) (E R4 (E N9 (E W1 (E K2 (E q4K (E w3 (E Bc (E E1 a4)))))))) zY
lemma Ds:Y jp ao3 8:=U (I (G (G c3))) W2
lemma Xy:Y ad9 ao5 8:=U (H (G (G c3))) Ds
lemma W3:Y jo ao5 8:=U (G (G (G c3))) Xy
lemma zZ:bb0 32 9 [] Pr ao5=true:=by decide +kernel
lemma Dt:Y em ao5 9:=c9 (G (F m2)) (E W3 a4) zZ
lemma qa:bb7 2080 10 [] Ps ao5=true:=by decide +kernel
lemma q4L:Z ey ao5 10 []:=a8 (F (I m2)) (E q4J (E Dt a4)) qa
abbrev bi0:=F (F c7)
lemma q4M:Z em ar9 9 []:=t9 [] (a2 (F bi0) Dt)
lemma qb:bb0 32 9 [dr] Pt ap1=true:=by decide +kernel
lemma q4N:Z em ap1 9 [dr]:=a8 (I (I m2)) (E H0 a4) qb
lemma Xz:Y jd aq2 7:=U (I bi0) R9
lemma qc:bb0 33 9 az2 Pu aq2=true:=by decide +kernel
lemma q4O:Z em aq2 9 az2:=a8 (H (I m2)) (E Xz a4) qc
lemma qd:bb0 32 9 at6 Pv ap4=true:=by decide +kernel
lemma q4P:Z em ap4 9 at6:=a8 (G (I m2)) (E Cx a4) qd
lemma Du:a6 xg 7:=a7 (U (H bi0) (a1 r9))
lemma O2:a6 kp 7:=a7 (U (G bi0) (a1 Du))
lemma Dv:a6 jl 7:=a7 (U (F (I (F c7))) (a1 O2))
lemma W4:a6 rv 5:=a7 (U (I (I (F c7))) (a1 U6))
lemma Dw:a6 al8 5:=a7 (U (H (I (F c7))) (a1 W4))
lemma Dx:Y am0 ao1 4:=U (G (I (F c7))) u5
lemma qe:a5 em js jr dx fh 0x8e29248e1 9 at5 Pw ao1=true:=by decide +kernel
lemma q4Q:Z em ao1 9 at5:=a8 (F (H m2)) (E (J 4087 Dv) (E (J 4087 Dw) (E u5 (E Dx (E B6 (E (J 4087 B7) a4)))))) qe
abbrev bf8:=H (F c7)
lemma q4R:Z em ao1 9 at6:=b3 dj (F bf8) q4P (b2 (I bf8) q4Q)
lemma q4S:Z em ao1 9 az2:=b3 dq (H bf8) q4O (b2 (G bf8) q4R)
abbrev bg1:=G (F c7)
lemma q4T:Z em ao1 9 [dr]:=b3 bR (F bg1) q4N (b2 (I bg1) q4S)
lemma q4U:Z em ao1 9 []:=b3 dr (H bg1) q4M (b2 (G bg1) q4T)
lemma C1:Y em ao1 9:=e6 q4U
lemma W5:Y em ao2 9:=U (F (F (I c7))) C1
lemma q4V:Y pc ao2 9:=U (I (F (I c7))) H3
lemma qf:bb7 2080 10 [dr] Px ao2=true:=by decide +kernel
lemma q4W:Z ey ao2 10 [dr]:=a8 (I (H m2)) (E W5 (E q4V a4)) qf
lemma qg:a5 fv oa nt eu 32 33 9 [] Py ap6=true:=by decide +kernel
lemma q4X:Z fv ap6 9 []:=a8 (H (H m2)) (E Do a4) qg
lemma q4Y:Y im aq3 7:=U (H (F (I c7))) Gz
lemma qh:a5 fv oa nt eu 32 33 9 [ec] Pz aq3=true:=by decide +kernel
lemma q4Z:Z fv aq3 9 [ec]:=a8 (G (H m2)) (E q4Y a4) qh
lemma q50:Y tw ar7 7:=U (G (F (I c7))) cL
lemma qi:a5 fv oa nt eu jt 0x218a2 9 ax9 Qa ar7=true:=by decide +kernel
lemma q51:Z fv ar7 9 ax9:=a8 (F (G m2)) (E (a2 (F (I (I c7))) H5) (E (a2 (I (I (I c7))) Ar) (E q50 a4))) qi
lemma q52:Y yk ao4 4:=U (H (I (I c7))) R1
lemma q53:Y vt ao4 4:=U (G (I (I c7))) G9
lemma q54:Y ky ao4 6:=U (F (H (I c7))) H5
lemma q6:a6 jf 5:=a7 (U (I (H (I c7))) (a1 N1))
lemma j8:a6 iv 5:=a7 (U (H (H (I c7))) (a1 q6))
lemma Em:a6 os 3:=a7 (U (G (H (I c7))) (a1 q4B))
lemma I2:a6 ui 3:=a7 (U (F (G (I c7))) (a1 Em))
lemma q6X:a6 180268 3:=a7 (U (I (G (I c7))) (a1 cM))
lemma q1C:a5 aa4 637681674 134258724 fx gh 0x218a2820 6 [] Se X=true:=by decide +kernel
lemma Zf:a6 aa4 6:=h7 (I (G m2)) (E q6 (E j8 (E I2 (E q6X (E H7 a4))))) q1C
lemma w7:a6 pp 6:=a7 (U (H (G (I c7))) (a1 Zf))
lemma xZ:a6 14176748365 6:=a7 (U (G (G (I c7))) (a1 w7))
lemma yA:a6 15267323918 6:=a7 (U (F (F (H c7))) (a1 xZ))
lemma qj:a5 fv oa nt eu ex 0x228a49249248a4 9 [63,ec,dt] Qb ao4=true:=by decide +kernel
lemma q55:Z fv ao4 9 [63,ec,dt]:=a8 (H (G m2)) (E G9 (E H5 (E cH (E q52 (E H4 (E q53 (E Gt (E q54 (E (J 3583 yA) a4))))))))) qj
lemma q56:Z fv ao4 9 ax9:=b3 63 (I (F (H c7))) q51 (b2 (H (F (H c7))) q55)
abbrev bi7:=I (H c7)
lemma q57:Z fv ao4 9 [ec]:=b3 dt (G (F (H c7))) q4Z (b2 (F bi7) q56)
lemma q58:Z fv ao4 9 []:=b3 ec (I bi7) q4X (b2 (H bi7) q57)
lemma Dy:Y fv ao4 9:=e6 q58
lemma W6:Y jj ao6 9:=U (G bi7) Dy
lemma q59:Y fv ap2 9:=U (F (H (H c7))) W6
lemma W7:Y nh ao8 8:=U (I (H (H c7))) Xj
lemma W8:Y jp ao0 8:=U (H (H (H c7))) W7
lemma W9:Y rf ao5 8:=U (G (H (H c7))) W8
abbrev bk0:=G (H c7)
lemma q5a:Y yf ap2 8:=U (F bk0) W9
lemma qk:bb7 2144 10 az2 Qc ap2=true:=by decide +kernel
lemma q5b:Z ey ap2 10 az2:=a8 (G (G m2)) (E q59 (E q5a a4)) qk
lemma q5c:Z em ap5 9 []:=t9 [] (a2 (G bg0) W5)
lemma q5d:Y vu ar6 7:=U (I bk0) Do
lemma ql:bb0 33 9 [bR] Qd ar6=true:=by decide +kernel
lemma q5e:Z em ar6 9 [bR]:=a8 (F (F m3)) (E q5d a4) ql
lemma q5f:Z em as0 9 ay6:=t9 ay6 (a2 (H bk0) Dt)
lemma qm:bb0 33 9 at6 Qe aq7=true:=by decide +kernel
lemma q5g:Z em aq7 9 at6:=a8 (I (F m3)) (E dE a4) qm
lemma Dz:a6 xj 5:=a7 (U (G bk0) (a1 Wz))
lemma q5h:a6 mt 5:=a7 (U (F (F (G c7))) (a1 Dz))
lemma O3:a6 tz 5:=a7 (U (I (F (G c7))) (a1 q5h))
lemma Ea:a6 ky 5:=a7 (U (H (F (G c7))) (a1 O3))
lemma q5i:Y vv ao9 4:=U (G (F (G c7))) H2
lemma q5j:Y vu ao9 6:=U (F (I (G c7))) Ar
lemma qn:a5 em js jr dx fh 0x8629248e2 9 at5 Qf ao9=true:=by decide +kernel
lemma q5k:Z em ao9 9 at5:=a8 (H (F m3)) (E Cz (E (J 4063 Ea) (E Xr (E q5i (E q5j (E V2 a4)))))) qn
lemma q5l:Z em ao9 9 at6:=b3 dj (I bf7) q5g (b2 (I bf8) q5k)
lemma q5m:Z em ao9 9 ay6:=b3 dr (I (I (G c7))) q5f (b2 (H (I (G c7))) q5l)
lemma q5n:Z em ao9 9 [bR]:=b3 dq (I bj7) q5e (b2 (I bg5) q5m)
lemma q5o:Z em ao9 9 []:=b3 bR (G bj6) q5c (b2 (G bg5) q5n)
lemma X0:Y em ao9 9:=e6 q5o
lemma X1:Y kd ao4 9:=U (G (I (G c7))) X0
lemma Eb:Y em ao4 9:=U (F (H (G c7))) X1
lemma qo:bb7 2080 10 at6 Qg ao4=true:=by decide +kernel
lemma q5p:Z ey ao4 10 at6:=a8 (G (F m3)) (E Dy (E Eb a4)) qo
lemma Ec:Y wl an9 8:=U (I (H (G c7))) W2
lemma Ed:Y yf ao8 8:=U (H (H (G c7))) Ec
lemma qp:bb8 33 10 at5 Qh ao8=true:=by decide +kernel
lemma q5q:Z ey ao8 10 at5:=a8 (F (I m3)) (E Ed a4) qp
lemma q5r:Y im ao0 6:=U (G (H (G c7))) H5
lemma qq:a5 nc 838861011 16780320 lk 2080 2208 7 [] Qi ao0=true:=by decide +kernel
lemma X2:Y nc ao0 7:=c9 (I (I m3)) (E R4 (E u6 a4)) qq
lemma q5s:Y vi ao0 7:=U (F (G (G c7))) X2
lemma qr:a5 il aj4 25428004 fx 32 32 6 [] Qj X=true:=by decide +kernel
lemma q7:a6 il 6:=h7 (H (I m3)) (E o2 a4) qr
lemma C2:a6 s7 6:=a7 (U (I (G (G c7))) (a1 q7))
lemma X3:a6 s4 6:=a7 (U (H (G (G c7))) (a1 C2))
lemma qs:a5 aa9 370671642 140509188 lk 2080 2144 6 [] Qk X=true:=by decide +kernel
lemma Ya:a6 aa9 6:=h7 (G (I m3)) (E W4 (E Xw a4)) qs
lemma Yb:a6 px 6:=a7 (U (G (G (G c7))) (a1 Ya))
lemma C3:a6 so 6:=a7 (U (F (F (F b8))) (a1 Yb))
lemma O4:a6 ma 6:=a7 (U (I (F (F b8))) (a1 C3))
lemma X4:a6 nc 6:=a7 (U (H (F (F b8))) (a1 O4))
lemma Yc:a6 ab9 6:=a7 (U (G (F (F b8))) (a1 X4))
lemma Yd:a6 ab6 6:=a7 (U (F (I (F b8))) (a1 Yc))
lemma Ye:a6 tw 6:=a7 (U (I (I (F b8))) (a1 Yd))
lemma X5:a6 vr 6:=a7 (U (H (I (F b8))) (a1 Ye))
lemma O5:a6 we 6:=a7 (U (G (I (F b8))) (a1 X5))
lemma O6:a6 wg 6:=a7 (U (F (H (F b8))) (a1 O5))
lemma qt:a5 po aj3 ak8 dx fb 0x8638618a28a0 8 [] Ql X=true:=by decide +kernel
lemma Ee:a6 po 8:=h7 (F (H m3)) (E G8 (E p4 (E j8 (E q6 (E X3 (E O6 (E H7 (E Zf a4)))))))) qt
lemma q5t:a6 pc 8:=a7 (U (I (H (F b8))) (a1 Ee))
lemma Ef:Y am2 ao1 4:=U (H (H (F b8))) O0
lemma Eg:Y xu ao1 7:=U (G (H (F b8))) y8
lemma H8:Y ry ao1 7:=U (F (G (F b8))) Eg
lemma Eh:Y aa8 ao1 7:=U (I (G (F b8))) H8
lemma X6:Y rp ao1 7:=U (H (G (F b8))) Eh
lemma qu:a5 gw rj tr eu jt 0x208e3 8 [] Qm ao1=true:=by decide +kernel
lemma q5u:Z gw ao1 8 []:=a8 (I (H m3)) (E Ef (E N4 (E X6 a4))) qu
lemma y9:a6 iz 5:=a7 (U (G (G (F b8))) (a1 r8))
lemma Yf:Y mv ao3 4:=U (F (F (I b8))) H4
lemma Yg:Y ur ao0 4:=U (I (F (I b8))) Yf
lemma qv:a5 gw rj tr eu gh 0x218e38e2 8 [eb] Qn ao0=true:=by decide +kernel
lemma q5v:Z gw ao0 8 [eb]:=a8 (H (H m3)) (E (J 4079 y9) (E Yg (E W1 (E Am (E (J 4079 O5) a4))))) qv
lemma Ei:Y zy ao8 4:=U (H (F (I b8))) H4
lemma q5w:Y s2 ao8 4:=U (G (F (I b8))) Ei
lemma q5x:Y s9 ao8 4:=U (F (I (I b8))) Ei
lemma Ej:a6 ab2 6:=a7 (U (I (I (I b8))) (a1 O5))
lemma qw:a5 gw rj tr eu gh 0x218e38a2 8 [eb,dt] Qo ao8=true:=by decide +kernel
lemma q5y:Z gw ao8 8 [eb,dt]:=a8 (G (H m3)) (E (J 4094 U8) (E (J 4094 r8) (E q5w (E q5x (E (J 4094 Ej) a4))))) qw
lemma qx:a5 ja ak5 16786432 yr 0 0 5 [] Qp X=true:=by decide +kernel
lemma u3:a6 ja 5:=h7 (F (G m3)) a4 qx
lemma p6:a6 it 5:=a7 (U (H (I (I b8))) (a1 u3))
lemma j9:a6 fr 5:=a7 (U (G (I (I b8))) (a1 p6))
lemma Yh:Y ob an9 6:=U (F (H (I b8))) R3
lemma Ek:Y sr an9 6:=U (I (H (I b8))) J8
lemma qy:a5 gw rj tr eu ex 0x218618628a28a2 8 ba5 Qq an9=true:=by decide +kernel
lemma q5z:Z gw an9 8 ba5:=a8 (I (G m3)) (E (J 4091 U8) (E (J 4091 y9) (E (J 4091 r8) (E (J 4091 j9) (E (J 4091 N2) (E (J 4091 O5) (E (J 4091 Ej) (E Yh (E Ek a4))))))))) qy
lemma q14:a5 ve 9663811584 34370519040 mg 0 0 4 [] Qw X=true:=by decide +kernel
lemma El:a6 ve 4:=h7 (H (G m3)) a4 q14
lemma Ad:a6 ye 4:=a7 (U (H (H (I b8))) (a1 El))
lemma qz:a5 gw rj tr eu fb 0x8e18628a28a2 8 [63,ec,eb,dt] Qr X=true:=by decide +kernel
lemma q5A:Z gw X 8 [63,ec,eb,dt]:=a8 (G (G m3)) (E (a1 U8) (E (a1 y9) (E (a1 r8) (E (a1 j9) (E (a1 N2) (E (a1 O5) (E (a1 Ej) (E (a1 Ad) a4)))))))) qz
abbrev be2:=G (I b8)
abbrev be9:=G (H (I b8))
lemma q5B:Z gw X 8 ba5:=b3 ec be9 q5z (b2 (F be2) q5A)
lemma q5C:Z gw X 8 [eb,dt]:=b3 63 (I be2) q5y (b2 (H be2) q5B)
abbrev bf3:=F (H b8)
lemma q5D:Z gw X 8 [eb]:=b3 dt (G be2) q5v (b2 (F bf3) q5C)
lemma q5E:Z gw X 8 []:=b3 eb (I bf3) q5u (b2 (H bf3) q5D)
lemma w4:a6 gw 8:=a7 (e6 q5E)
lemma O7:a6 xx 8:=a7 (U (G bf3) (a1 w4))
lemma C4:a6 pg 8:=a7 (U (F (I (H b8))) (a1 O7))
lemma q5F:a6 16357848000 8:=a7 (U (I (I (H b8))) (a1 C4))
lemma O8:a6 ub 8:=a7 (U (H (I (H b8))) (a1 q5F))
lemma C5:a6 ww 8:=a7 (U (G (I (H b8))) (a1 O8))
lemma j5:a6 ju 8:=a7 (U (F (H (H b8))) (a1 C5))
lemma Yi:a6 ak0 8:=a7 (U (I (H (H b8))) (a1 j5))
lemma O9:a6 wh 8:=a7 (U (H (H (H b8))) (a1 Yi))
lemma q5G:Y vt ao0 4:=U (G (H (H b8))) H2
lemma q5H:Y kq ao0 4:=U (F (G (H b8))) H4
lemma q5I:Y yk ao0 4:=U (I (G (H b8))) N9
lemma xT:a6 vk 5:=a7 (U (H (G (H b8))) (a1 N3))
set_option maxHeartbeats 0 in
lemma q10:a5 ey ip io ds ex 0x248e59658618a3 10 aw9 Qs ao0=true:=by decide +kernel
lemma q5J:Z ey ao0 10 aw9:=a8 (F (F m4)) (E q5r (E q5s (E (J 4079 q5t) (E (J 4079 O9) (E q5G (E q5H (E q5I (E (J 4079 X5) (E (J 4079 xT) a4))))))))) q10
lemma q11:bb8 32 10 av6 Qt ao1=true:=by decide +kernel
lemma q5K:Z ey ao1 10 av6:=a8 (I (F m4)) (E C1 a4) q11
lemma q12:bb8 32 10 au4 Qu ao9=true:=by decide +kernel
lemma q5L:Z ey ao9 10 au4:=a8 (H (F m4)) (E X0 a4) q12
lemma Yj:Y jo an9 8:=U (G (G (H b8))) W8
lemma q13:bb8 33 10 at2 Qv an9=true:=by decide +kernel
lemma q5M:Z ey an9 10 at2:=a8 (G (F m4)) (E Yj a4) q13
lemma Yk:a6 ae0 5:=a7 (U (F (F (G b8))) (a1 Ea))
lemma Yl:a6 uo 4:=a7 (U (I (F (G b8))) (a1 El))
lemma X7:a6 im 5:=a7 (U (H (F (G b8))) (a1 O3))
lemma X8:a6 mr 5:=a7 (U (G (F (G b8))) (a1 j8))
lemma q5N:a6 15267323904 5:=a7 (U (F (I (G b8))) (a1 X8))
lemma q5O:a6 vi 6:=a7 (U (I (I (G b8))) (a1 Yd))
lemma q5P:a6 503439390 6:=a7 (U (H (I (G b8))) (a1 X5))
lemma z3:a6 si 3:=a7 (U (G (I (G b8))) (a1 Em))
lemma En:a6 am4 3:=a7 (U (F (H (G b8))) (a1 z3))
lemma yC:a6 30534647836 6:=a7 (U (I (H (G b8))) (a1 w7))
lemma yD:a6 32715694080 6:=a7 (U (H (H (G b8))) (a1 w7))
lemma q15:a5 fv oa nt eu fm 0x8618618618a28a28a2 8 [] Qx X=true:=by decide +kernel
lemma Eo:a6 fv 8:=h7 (F (I m4)) (E X7 (E Ea (E q5N (E X8 (E Yk (E j8 (E q5O (E Ye (E X5 (E q5P (E yC (E yD a4)))))))))))) q15
set_option maxHeartbeats 0 in
lemma q16:a5 ey ip io ds ex 0x218629259248a2 10 [63,ec,eb,dt,dv,dr,dq,dj,bR] Qy X=true:=by decide +kernel
lemma q5Q:Z ey X 10 [63,ec,eb,dt,dv,dr,dq,dj,bR]:=a8 (I (I m4)) (E (a1 w1) (E (a1 o4) (E (a1 Yk) (E (a1 j8) (E (a1 Yl) (E (a1 U3) (E (a1 Dv) (E (a1 Eo) (E (a1 O9) a4))))))))) q16
lemma q5R:Z ey X 10 at2:=b3 ec be9 q5M (b2 (G (H (G b8))) q5Q)
abbrev bh0:=G (G b8)
lemma q5S:Z ey X 10 au4:=b3 dv (F bh0) q5L (b2 (I bh0) q5R)
lemma q5T:Z ey X 10 av6:=b3 eb (I bf3) q5K (b2 (H bh0) q5S)
lemma q5U:Z ey X 10 aw9:=b3 dt (G be2) q5J (b2 (G bh0) q5T)
abbrev be0:=F (F b5)
lemma q5V:Z ey X 10 at5:=b3 63 (I be2) q5q (b2 (F be0) q5U)
lemma q5W:Z ey X 10 at6:=b3 dj (I be0) q5p (b2 (I bf8) q5V)
lemma q5X:Z ey X 10 az2:=b3 dq (H be0) q5b (b2 (G bf8) q5W)
lemma q5Y:Z ey X 10 [dr]:=b3 bR (G be0) q4W (b2 (I bg1) q5X)
abbrev bh4:=I (F b5)
lemma q5Z:Z ey X 10 []:=b3 dr (F bh4) q4L (b2 (G bg1) q5Y)
lemma Ym:a6 ey 10:=a7 (e6 q5Z)
lemma X9:a6 vh 10:=a7 (U (I bh4) (a1 Ym))
lemma q17:bc8 0x864924 12 ax3 Qz aq5=true:=by decide +kernel
lemma q60:Z fp aq5 12 ax3:=a8 (H (I m4)) (E q4t (E Xs (E q4u (E (J 3055 X9) a4)))) q17
lemma Ep:Y kd ao2 9:=U (H bh4) W5
lemma Eq:Y ns ao2 9:=U (G bh4) Ep
lemma Yn:Y ez ao2 9:=U (F (H (F b5))) Dn
lemma Y0:a6 kf 7:=a7 (U (I (H (F b5))) (a1 o4))
lemma Y1:a6 lr 7:=a7 (U (H (H (F b5))) (a1 w1))
lemma C6:Y tc ao0 4:=U (G (H (F b5))) s1
lemma q18:a5 pw 370757651 21241860 gi fq 0x8e38e3 8 [] Ra ao0=true:=by decide +kernel
lemma q61:Y pw ao0 8:=c9 (G (I m4)) (E N9 (E C6 (E Yg (E s1 a4)))) q18
lemma P0:Y pw ao2 8:=U (F (G (F b5))) q61
lemma Er:Y se ao2 8:=U (I (G (F b5))) P0
lemma Es:Y lc ao2 4:=U (H (G (F b5))) H4
lemma q62:Y kr ao2 4:=U (G (G (F b5))) R5
lemma q63:Y wj ao2 4:=U (F (F (I b5))) G9
lemma q64:Y 83220 ao2 4:=U (I (F (I b5))) An
lemma q65:Y ag5 ao2 4:=U (H (F (I b5))) O0
lemma q66:a6 tq 5:=a7 (U (G (F (I b5))) (a1 B7))
abbrev bi8:=I (I b5)
lemma q67:a6 469763868 5:=a7 (U (F bi8) (a1 U7))
set_option maxHeartbeats 0 in
lemma q19:a5 fp ly lw ej gj yv 12 [63,4032,ec,dt,dv] Rb ao2=true:=by decide +kernel
lemma q68:Z fp ao2 12 [63,4032,ec,dt,dv]:=a8 (F (H m4)) (E Xf (E Ep (E H3 (E Eq (E Dh (E Yn (E J9 (E v9 (E (J 3071 Y0) (E (J 3071 Y1) (E Er (E Es (E q62 (E Xh (E Df (E Xi (E N5 (E q63 (E q64 (E q65 (E (J 3071 V1) (E (J 3071 q66) (E (J 3071 q67) a4))))))))))))))))))))))) q19
lemma q69:Z fp ao2 12 ax3:=b3 dt (I bi8) q60 (b2 (H bi8) q68)
abbrev bi1:=H (I b5)
lemma q6a:Z fp ao2 12 ba4:=b3 4032 (G bi8) q4s (b2 (F bi1) q69)
lemma q6b:Z fp ao2 12 [ec,dv]:=b3 63 (I bi1) q48 (b2 (H bi1) q6a)
abbrev bi2:=G (I b5)
lemma q6c:Z fp ao2 12 [ec]:=b3 dv (G bi1) q3Y (b2 (F bi2) q6b)
lemma q6d:Z fp ao2 12 []:=b3 ec (I bi2) q3S (b2 (H bi7) q6c)
lemma H9:Y fp ao2 12:=e6 q6d
lemma q6e:Z a9 aq5 14 aq5:=f8 f6 f9 (H bi2) (a2 (G bi2) H9)
lemma q6f:Y mj ap8 7:=U (F (F (H b5))) At
lemma q6g:Y mt ap8 7:=U (I (F (H b5))) At
lemma q1a:a5 xe 1946157393 55851355172 eg jt yw 10 [] Rc ap8=true:=by decide +kernel
lemma Yo:Y xe ap8 10:=c9 (I (H m4)) (E q6f (E q6g (E Ha a4))) q1a
lemma q6h:Z a9 ap8 14 ap8:=f8 f6 f9 (H (F (H b5))) Yo
lemma Yp:Y wj ao0 4:=U (G (F (H b5))) u6
abbrev bh1:=I (H b5)
lemma q6i:Y mf ao5 4:=U (F bh1) R5
lemma q1b:a5 ab1 370753554 4202500 al6 2080 2210 7 [] Rd ap3=true:=by decide +kernel
lemma Yq:Y ab1 ap3 7:=c9 (H (H m4)) (E (a2 (I bh1) J6) (E (a2 (I bh1) q6i) a4)) q1b
lemma q6j:Y 369190294 ap3 7:=U (H bh1) Yq
lemma q6k:Y 385877463 ap3 7:=U (G bh1) Yq
set_option maxHeartbeats 0 in
lemma q1c:a5 ez rz ua lh el 0x9658a29659658a2 10 [] Re ap3=true:=by decide +kernel
abbrev bd9:=H (H b5)
lemma Et:Y ez ap3 10:=c9 (G (H m4)) (E V5 (E Xn (E (a2 (I bh1) Xo) (E (a2 (I bh1) Dm) (E (a2 (F bd9) Yp) (E (a2 (F bd9) C6) (E q6j (E q6k (E (a2 (I bh1) J6) (E (a2 (I bh1) Xp) a4)))))))))) q1c
lemma q6l:Z a9 ap3 14 ap3:=f8 f6 f9 (I bd9) Et
lemma q1d:bd0 33 9 [] Rf ap0=true:=by decide +kernel
lemma q6m:Z fc ap0 9 []:=a8 (F (G m4)) (E R9 a4) q1d
lemma q1e:a5 uk aj5 25430052 ie 32 32 7 [] Rg ao0=true:=by decide +kernel
lemma q6n:Y uk ao0 7:=c9 (I (G m4)) (E E1 a4) q1e
lemma q6o:Y ow ap2 6:=U (H bd9) R3
lemma q1f:a5 fc kn jw dx fh 0x9638a18e4 9 [dp] Rh ar5=true:=by decide +kernel
lemma q6p:Z fc ar5 9 [dp]:=a8 (H (G m4)) (E (a2 (G bd9) w3) (E (J 3823 p4) (E (a2 (G bd9) q6n) (E (a2 (F (G (H b5))) q6o) (E (J 3823 U5) (E (J 3823 z3) a4)))))) q1f
lemma C7:Y gr ao4 6:=U (I (G (H b5))) Au
lemma Fn:Y pt ao4 6:=U (H (G (H b5))) C7
lemma q1g:a5 fc kn jw dx fq 0x8a28a3 9 ay0 Ri aq3=true:=by decide +kernel
abbrev bf0:=G (G (H b5))
abbrev bh5:=F (G b5)
lemma q6q:Z fc aq3 9 ay0:=a8 (G (G m4)) (E (J 3567 U7) (E (a2 bf0 x3) (E (a2 (F bh5) C7) (E (a2 (F bh5) Fn) a4)))) q1g
lemma q1h:bd0 33 9 az7 Rj ap8=true:=by decide +kernel
lemma q6r:Z fc ap8 9 az7:=a8 (F (F m5)) (E Ha a4) q1h
lemma Yr:Y aj7 ao0 4:=U (I bh5) E2
lemma q1i:a5 fc kn jw dx gk 0x22924924922 9 as4 Rk ao0=true:=by decide +kernel
lemma q6s:Z fc ao0 9 as4:=a8 (I (F m5)) (E x3 (E dB (E E2 (E Yr (E K2 (E w3 (E E1 a4))))))) q1i
lemma q6t:Z fc ao0 9 az7:=b3 bL (H bh5) q6r (b2 (G bh5) q6s)
abbrev bi9:=I (G b5)
lemma q6u:Z fc ao0 9 ay0:=b3 dj (F bi9) q6q (b2 (I bi9) q6t)
lemma q6v:Z fc ao0 9 [dp]:=b3 dq (H bi9) q6p (b2 (G bi9) q6u)
abbrev bk1:=H (G b5)
lemma q6w:Z fc ao0 9 []:=b3 dp (F bk1) q6m (b2 (I bk1) q6v)
lemma Eu:Y fc ao0 9:=e6 q6w
lemma q6x:Y ml ao0 9:=U (H bk1) Eu
lemma q6y:Y pb an9 6:=U (G bk1) N6
lemma q6z:Y vc an9 6:=U (F (G (G b5))) S0
lemma q6A:Y kz an9 6:=U (I (G (G b5))) S0
lemma Ys:Y ti an9 6:=U (H (G (G b5))) J8
lemma q1j:a5 gl 10738139162 51554328608 eg fh 0x8a28a28a2 9 [] Rl an9=true:=by decide +kernel
lemma Yt:Y gl an9 9:=c9 (H (F m5)) (E q6y (E q6z (E q6A (E Ys (E S0 (E Ek a4)))))) q1j
lemma Yu:Y gb ao0 9:=U (G (G (G b5))) Yt
lemma q1k:a5 ai7 839061523 16785440 al6 32 32 8 [] Rm ap0=true:=by decide +kernel
lemma q6B:Y ai7 ap0 8:=c9 (G (F m5)) (E x2 a4) q1k
lemma q6C:Y 318846163 aq5 8:=U (F (F (F c5))) q6B
lemma q1l:bb9 32 9 [] Rn aq5=true:=by decide +kernel
lemma q6D:Z fy aq5 9 []:=a8 (F (I m5)) (E q6C a4) q1l
lemma q1m:bb9 33 9 [bR] Ro ap0=true:=by decide +kernel
lemma q6E:Z fy ap0 9 [bR]:=a8 (I (I m5)) (E R2 a4) q1m
lemma q6F:Y fr ap3 7:=U (I (F (F c5))) x2
lemma q1n:bb9 33 9 [bR,dp] Rp ap3=true:=by decide +kernel
lemma q6G:Z fy ap3 9 [bR,dp]:=a8 (H (I m5)) (E q6F a4) q1n
lemma q1o:bb9 33 9 az6 Rq ap8=true:=by decide +kernel
lemma q6H:Z fy ap8 9 az6:=a8 (G (I m5)) (E At a4) q1o
lemma q6I:Y yo ao0 4:=U (H (F (F c5))) Cv
lemma q1p:a5 fy ol rd gi gh 0x24924922 9 ax1 Rr ao0=true:=by decide +kernel
lemma q6J:Z fy ao0 9 ax1:=a8 (F (H m5)) (E R4 (E u6 (E W1 (E Yp (E q6I a4))))) q1p
lemma q6K:Z fy ao0 9 az6:=b3 bL (H bh5) q6H (b2 (G (F (F c5))) q6J)
abbrev bk2:=I (F c5)
lemma q6L:Z fy ao0 9 [bR,dp]:=b3 dr (F bk2) q6G (b2 (I bk2) q6K)
lemma q6M:Z fy ao0 9 [bR]:=b3 dp (F bk1) q6E (b2 (H bk2) q6L)
lemma q6N:Z fy ao0 9 []:=b3 bR (G bk2) q6D (b2 (G bg5) q6M)
lemma Yv:Y fy ao0 9:=e6 q6N
lemma Yw:Y kw ao0 9:=U (F (H (F c5))) Yv
lemma q6O:Y ow ao8 6:=U (I (H (F c5))) Gx
lemma q1q:a5 ta ak4 yp fx 32 32 7 [] Rs an9=true:=by decide +kernel
lemma Yx:Y ta an9 7:=c9 (I (H m5)) (E J8 a4) q1q
lemma Y2:Y jg ao6 7:=U (H (H (F c5))) Yx
lemma I0:Y jn ao2 7:=U (G (H (F c5))) Y2
lemma Y3:Y gx ao3 7:=U (F (G (F c5))) I0
lemma Ev:Y nl ao4 7:=U (I (G (F c5))) Y3
lemma q6P:Y re ao8 7:=U (H (G (F c5))) Ev
lemma q1r:a5 fc kn jw dx fh 0x9218628a2 9 [] Rt ao8=true:=by decide +kernel
lemma Y4:Y fc ao8 9:=c9 (H (H m5)) (E q6O (E Av (E Aw (E q6P (E (J 4094 n4) (E Yy a4)))))) q1r
lemma Yz:Y ml ao9 9:=U (G (G (F c5))) Y4
lemma Y5:Y jc ao4 9:=U (F (F (I c5))) Yz
lemma Za:Y jz ao4 9:=U (I (F (I c5))) Y5
lemma q1s:a5 ep gq gm dz 2080 2145 11 [] Ru ao4=true:=by decide +kernel
lemma q6Q:Z ep ao4 11 []:=a8 (G (H m5)) (E Za (E Y5 a4)) q1s
lemma Ew:Y kc ao6 7:=U (H (F (I c5))) Y2
lemma q1t:a5 oo 605028361 161742884 fx gh 0x228a2820 6 [] Rv X=true:=by decide +kernel
lemma w5:a6 oo 6:=h7 (F (G m5)) (E p4 (E o2 (E Em (E z3 (E En a4))))) q1t
lemma P1:a6 zh 4:=a7 (U (G (F (I c5))) (a1 Yl))
lemma q1u:a5 yh 69696 6587904 yr 0 0 3 [] Rw X=true:=by decide +kernel
lemma P2:a6 yh 3:=h7 (I (G m5)) a4 q1u
lemma q1v:a5 al9 594112 6596096 fx jt 0x208a1 6 [] Rx X=true:=by decide +kernel
lemma Zb:a6 al9 6:=h7 (H (G m5)) (E P1 (E P2 (E B4 a4))) q1v
lemma P3:a6 tp 6:=a7 (U (F (I (I c5))) (a1 Zb))
lemma C8:a6 re 6:=a7 (U (I (I (I c5))) (a1 P3))
lemma q1w:a5 fc kn jw dx fb 0x8648618a28a0 8 [] Ry ao4=true:=by decide +kernel
lemma q6R:Z fc ao4 8 []:=a8 (G (G m5)) (E (J 3583 n4) (E (J 3583 p4) (E (J 3583 o2) (E (J 3583 B3) (E (J 3583 w5) (E (J 3583 C8) (E (J 3583 En) (E C7 a4)))))))) q1w
lemma q1x:a5 fc kn jw dx gk 0x248618a28a0 8 [dj] Rz X=true:=by decide +kernel
lemma q6S:Z fc X 8 [dj]:=a8 (F (F m6)) (E (a1 n4) (E (a1 p4) (E (a1 o2) (E (a1 B3) (E (a1 w5) (E (a1 C8) (E (a1 En) a4))))))) q1x
lemma q6T:Z fc X 8 []:=b3 dj (I be0) q6R (b2 (H bf7) q6S)
lemma C9:a6 fc 8:=a7 (e6 q6T)
lemma Zc:a6 ml 8:=a7 (U (H (I (I c5))) (a1 C9))
lemma D0:a6 kx 8:=a7 (U (G (I (I c5))) (a1 Zc))
lemma Ex:a6 xc 8:=a7 (U (F (H (I c5))) (a1 D0))
lemma w6:a6 jz 8:=a7 (U (I (H (I c5))) (a1 Ex))
lemma D1:a6 jc 8:=a7 (U (H (H (I c5))) (a1 w6))
lemma q1y:a5 yd 805507097 165969952 eg 32 32 8 [] Sa ao6=true:=by decide +kernel
lemma Ey:Y yd ao6 8:=c9 (I (F m6)) (E Y2 a4) q1y
lemma Y6:a6 am6 6:=a7 (U (G (H (I c5))) (a1 X3))
lemma Zd:a6 af2 6:=a7 (U (F (G (I c5))) (a1 X4))
lemma Ez:a6 am3 6:=a7 (U (I (G (I c5))) (a1 Zd))
lemma P4:a6 62415 6:=a7 (U (H (G (I c5))) (a1 Ez))
lemma D2:a6 ri 6:=a7 (U (G (G (I c5))) (a1 P4))
abbrev be3:=F (H c5)
lemma Y7:Y vm ao3 7:=U (F be3) V8
lemma P5:Y uu ao3 7:=U (I be3) Y7
lemma q1z:a5 rb 152011 43556 ra gh 0x20861860 8 [] Sb ao3=true:=by decide +kernel
lemma q6U:Z rb ao3 8 []:=a8 (H (F m6)) (E (J 4031 r9) (E (J 4031 Y6) (E (J 4031 P4) (E (J 4031 D2) (E P5 a4))))) q1z
lemma q1A:a5 rb 152011 43556 ra fq 0x861860 8 [bL] Sc X=true:=by decide +kernel
lemma q6V:Z rb X 8 [bL]:=a8 (G (F m6)) (E (a1 r9) (E (a1 Y6) (E (a1 P4) (E (a1 D2) a4)))) q1A
lemma q6W:Z rb X 8 []:=b3 bL (H be3) q6U (b2 (G be3) q6V)
lemma I1:a6 rb 8:=a7 (e6 q6W)
lemma Fa:a6 aa3 8:=a7 (U (F (I (H c5))) (a1 I1))
lemma z4:a6 rk 6:=a7 (U (I (I (H c5))) (a1 X3))
lemma q1B:a5 aa1 639107531 jw ea fh 0x8a28a2820 9 [] Sd X=true:=by decide +kernel
lemma Ze:a6 aa1 9:=h7 (F (I m6)) (E Fa (E C9 (E z4 (E X3 (E Ez (E C2 a4)))))) q1B
lemma Fb:a6 xd 9:=a7 (U (H (I (H c5))) (a1 Ze))
lemma Zg:Y ko ar8 10:=U (G (I (H c5))) Ax
abbrev bh2:=H (H c5)
lemma P7:a6 la 5:=a7 (U (F bh2) (a1 X8))
lemma w9:a6 mo 5:=a7 (U (I bh2) (a1 P7))
lemma l8:a6 jh 5:=a7 (U (H bh2) (a1 w9))
lemma q1D:a5 ep gq gm dz fj am8 11 [dj] Sf ar8=true:=by decide +kernel
lemma q6Y:Z ep ar8 11 [dj]:=a8 (I (I m6)) (E (a2 (G bh2) Ew) (E (J 2015 D1) (E (J 2015 w6) (E (a2 (G bh2) Ey) (E (J 2015 Fb) (E (a2 (G bh2) R7) (E (a2 (G bh2) K1) (E (a2 (G bh2) R8) (E (a2 (G bh2) J7) (E (J 2015 p5) (E Zg (E (J 2015 w9) (E (J 2015 l8) a4))))))))))))) q1D
lemma Fk:Y mj ao0 6:=U (F (G (H c5))) R4
lemma Fl:Y ln ao0 6:=U (I (G (H c5))) N6
lemma oC:a5 ep gq gm dz et ah7 11 [dv,dj] My ap0=true:=by decide +kernel
lemma wY:Z ep ap0 11 [dv,dj]:=a8 (H (I m6)) (E (a2 (H bd7) Ew) (E (J 2031 D1) (E (J 2031 w6) (E (a2 (H bd7) Ey) (E (J 2031 Fb) (E (a2 (H bd7) R7) (E (a2 (H bd7) K1) (E (a2 (H bd7) R8) (E (a2 (H bd7) J7) (E (J 2031 p5) (E (a2 (I bd7) Fk) (E (a2 (I bd7) Fl) (E (a2 (I bd7) W1) (E (J 2031 w9) (E (J 2031 l8) a4))))))))))))))) oC
lemma xY:Y lm ao6 9:=U (H (G (H c5))) W6
lemma Y9:a6 yg 6:=a7 (U (G (G (H c5))) (a1 Zb))
lemma o5:a6 jg 6:=a7 (U (F (F (G c5))) (a1 Y9))
lemma z6:a6 kc 6:=a7 (U (I (F (G c5))) (a1 o5))
lemma Fg:a6 nl 6:=a7 (U (H (F (G c5))) (a1 z6))
lemma t0:a6 jk 6:=a7 (U (G (F (G c5))) (a1 Fg))
lemma z5:a6 sh 5:=a7 (U (F (I (G c5))) (a1 U7))
lemma I6:a6 tf 5:=a7 (U (I (I (G c5))) (a1 B3))
lemma Zq:a6 ak1 3:=a7 (U (H (I (G c5))) (a1 P2))
lemma D4:a6 s5 3:=a7 (U (G (I (G c5))) (a1 Zq))
lemma Zh:Y ad0 ao3 7:=U (F (H (G c5))) Cs
lemma Zi:Y il ao3 7:=U (I (H (G c5))) Zh
lemma q1O:bc0 ll 8 [] Sq ao3=true:=by decide +kernel
lemma q7k:Z fe ao3 8 []:=a8 (G (I m6)) (E (J 4031 p4) (E (J 4031 p5) (E (J 4031 z5) (E (J 4031 I6) (E (J 4031 o2) (E (J 4031 w5) (E (J 4031 w7) (E (J 4031 o5) (E (J 4031 q7) (E (J 4031 I2) (E (J 4031 z3) (E (J 4031 D4) (E Zi a4))))))))))))) q1O
lemma q1P:bc0 ll 8 [bL] Sr ao6=true:=by decide +kernel
lemma q7l:Z fe ao6 8 [bL]:=a8 (F (H m6)) (E (J 2047 p4) (E (J 2047 p5) (E (J 2047 z5) (E (J 2047 I6) (E (J 2047 o2) (E (J 2047 w5) (E (J 2047 w7) (E (J 2047 o5) (E (J 2047 q7) (E (J 2047 I2) (E (J 2047 z3) (E (J 2047 D4) (E Y2 a4))))))))))))) q1P
lemma q1Q:bc0 ll 8 ba7 Ss an9=true:=by decide +kernel
lemma q7m:Z fe an9 8 ba7:=a8 (I (H m6)) (E (J 4091 p4) (E (J 4091 p5) (E (J 4091 z5) (E (J 4091 I6) (E (J 4091 o2) (E (J 4091 w5) (E (J 4091 w7) (E (J 4091 o5) (E (J 4091 q7) (E (J 4091 I2) (E (J 4091 z3) (E (J 4091 D4) (E V8 a4))))))))))))) q1Q
lemma q1R:bc0 an1 8 az5 Su ao4=true:=by decide +kernel
lemma q7n:Z fe ao4 8 az5:=a8 (H (H m6)) (E (J 3583 p4) (E (J 3583 p5) (E (J 3583 z5) (E (J 3583 I6) (E (J 3583 o2) (E (J 3583 w5) (E (J 3583 w7) (E (J 3583 o5) (E (J 3583 q7) (E (J 3583 I2) (E (J 3583 z3) (E (J 3583 D4) (E C7 a4))))))))))))) q1R
lemma q1S:a5 fe ot ox eg fm 0x9249218618628a28a2 8 [ec,bL,dj,dp] Sv X=true:=by decide +kernel
lemma q7o:Z fe X 8 [ec,bL,dj,dp]:=a8 (G (H m6)) (E (a1 p4) (E (a1 p5) (E (a1 z5) (E (a1 I6) (E (a1 o2) (E (a1 w5) (E (a1 w7) (E (a1 o5) (E (a1 q7) (E (a1 I2) (E (a1 z3) (E (a1 D4) a4)))))))))))) q1S
lemma q7p:Z fe X 8 az5:=b3 dj (I be0) q7n (b2 (H (H (G c5))) q7o)
lemma q7q:Z fe X 8 ba7:=b3 ec be9 q7m (b2 (G (H (G c5))) q7p)
abbrev bg2:=G (G c5)
lemma q7r:Z fe X 8 [bL]:=b3 dp (F bg2) q7l (b2 (I bg2) q7q)
lemma q7s:Z fe X 8 []:=b3 bL (H be3) q7k (b2 (G be3) q7r)
lemma s6:a6 fe 8:=a7 (e6 q7s)
lemma z7:a6 nm 6:=a7 (U (H bg2) (a1 t0))
lemma oD:a5 ep gq gm dz iw ah4 11 [dt,dv,dj] Mz ao6=true:=by decide +kernel
lemma wZ:Z ep ao6 11 [dt,dv,dj]:=a8 (F (G m6)) (E Ew (E (J 2047 D1) (E (J 2047 w6) (E Ey (E (J 2047 Fb) (E R7 (E K1 (E R8 (E J7 (E (J 2047 p5) (E xY (E (J 2047 t0) (E (J 2047 s6) (E (J 2047 z7) (E (J 2047 w9) (E (J 2047 l8) a4)))))))))))))))) oD
abbrev bk3:=F (F b7)
lemma q6Z:Z ep ao6 11 [dv,dj]:=b3 dt (G bg2) wY (b2 (F bk3) wZ)
lemma q70:Z ep ao6 11 [dj]:=b3 dv (I bk3) q6Y (b2 (H bk3) q6Z)
lemma P6:Y nn ao3 9:=U (G bk3) Za
lemma I3:Y ma ao0 7:=U (F (I (F b7))) X2
lemma q71:Y 53435633713 ao3 7:=U (I (I (F b7))) I3
lemma Zj:a6 sg 8:=a7 (U (H (I (F b7))) (a1 Fa))
lemma q72:Y wv ao3 4:=U (G (I (F b7))) Yf
lemma I4:Y aa2 ao3 4:=U (F (H (F b7))) V4
lemma I5:Y rh ao3 4:=U (I (H (F b7))) I4
lemma Zk:a6 ac9 6:=a7 (U (H (H (F b7))) (a1 Zd))
lemma q73:a6 54761041971 6:=a7 (U (G (H (F b7))) (a1 Zk))
lemma Zl:a6 ab7 6:=a7 (U (F (G (F b7))) (a1 q73))
lemma q1E:a5 ep gq gm dz fb 0x9269a28e38e1 11 av7 Sg ao3=true:=by decide +kernel
lemma q74:Z ep ao3 11 av7:=a8 (I (G m6)) (E P6 (E Zh (E q71 (E Zi (E (J 4031 Zj) (E q72 (E I5 (E (J 4031 Zl) a4)))))))) q1E
lemma Zm:Y nr ap2 9:=U (I (G (F b7))) W6
lemma q1F:a5 ep gq gm dz 2080 2145 11 as5 Sh ap2=true:=by decide +kernel
lemma q75:Z ep ap2 11 as5:=a8 (H (G m6)) (E Zm (E V0 a4)) q1F
lemma q8:a6 fz 7:=a7 (U (H (G (F b7))) (a1 o4))
lemma D3:Y ag6 an9 4:=U (G (G (F b7))) u5
lemma Fc:a6 am1 6:=a7 (U (F (F (I b7))) (a1 C3))
lemma q1G:a5 o0 1134937 6587908 dx fq 0x8618e3 8 [] Si aq1=true:=by decide +kernel
lemma q76:Z o0 aq1 8 []:=a8 (G (G m6)) (E (a2 be1 V9) (E (a2 be1 D3) (E (J 4027 Fc) (E Xt a4)))) q1G
lemma q1H:a5 o0 1134937 6587908 dx jt 0x218e3 8 [bL] Sj an9=true:=by decide +kernel
lemma q77:Z o0 an9 8 [bL]:=a8 (F (F m7)) (E V9 (E D3 (E (J 4091 Fc) a4))) q1H
lemma q78:Z o0 an9 8 []:=b3 bL (F bh9) q76 (b2 (G be3) q77)
lemma q79:Y o0 an9 8:=e6 q78
lemma Zn:Y o0 ao3 8:=U (I (F (I b7))) q79
lemma Fd:Y ru ao2 8:=U (H (F (I b7))) Zn
lemma q1I:a5 pd af7 ae6 ea fa 0x208628a59659628a2 10 [] Sk ap7=true:=by decide +kernel
lemma q7a:Z pd ap7 10 []:=a8 (I (F m7)) (E (J 3067 q8) (E (J 3067 o4) (E (J 3067 w1) (E (a2 bf4 Es) (E (a2 bf4 An) (E (a2 bf4 N5) (E (a2 bf4 N7) (E (a2 bf4 I0) (E (a2 bf4 Dq) (E (a2 bf4 Fd) (E (a2 (G (F (I b7))) O1) a4))))))))))) q1I
lemma q1J:a5 pd af7 ae6 ea fa 0x248628a59659628a2 10 [ec] Sl ao2=true:=by decide +kernel
lemma q7b:Z pd ao2 10 [ec]:=a8 (H (F m7)) (E (J 3071 q8) (E (J 3071 o4) (E (J 3071 w1) (E Es (E An (E N5 (E N7 (E I0 (E Dq (E Fd (E (J 3071 B7) a4))))))))))) q1J
lemma q7c:Z pd ao2 10 []:=b3 ec (I bi2) q7a (b2 (H bi7) q7b)
lemma q7d:Y pd ao2 10:=e6 q7c
lemma q1K:bd1 32 11 as4 Sm ao2=true:=by decide +kernel
lemma q7e:Z ep ao2 11 as4:=a8 (G (F m7)) (E q7d a4) q1K
lemma q1L:bd1 33 11 aw8 Sn an9=true:=by decide +kernel
lemma q7f:Z ep an9 11 aw8:=a8 (F (I m7)) (E O1 a4) q1L
lemma q7g:Y 9320640 an9 6:=U (F (I (I b7))) R3
lemma q7h:Y td an9 6:=U (I (I (I b7))) J8
lemma Zo:Y 212211 an9 7:=U (H (I (I b7))) X2
lemma q7i:Y 4793472 an9 4:=U (G (I (I b7))) cX
lemma q1M:a5 ah2 725203 12856352 dx fh 0x9218a28a2 9 [] So an9=true:=by decide +kernel
lemma Zp:Y ah2 an9 9:=c9 (I (I m7)) (E Yh (E Ek (E q7g (E q7h (E Zo (E q7i a4)))))) q1M
lemma Fe:Y ru ao8 9:=U (F (H (I b7))) Zp
lemma q1N:bd1 33 11 au8 Sp ao8=true:=by decide +kernel
lemma q7j:Z ep ao8 11 au8:=a8 (H (I m7)) (E Fe a4) q1N
lemma p7:a6 lz 8:=a7 (U (I (H (I b7))) (a1 Ee))
lemma Ff:a6 eo 8:=a7 (U (H (H (I b7))) (a1 p7))
lemma Y8:a6 nr 8:=a7 (U (G (H (I b7))) (a1 Eo))
lemma Z0:a6 ko 8:=a7 (U (F (G (I b7))) (a1 s6))
lemma Z1:a6 vj 8:=a7 (U (I (G (I b7))) (a1 Z0))
lemma D5:a6 lm 8:=a7 (U (H (G (I b7))) (a1 Y8))
lemma I7:a6 jn 6:=a7 (U (G (G (I b7))) (a1 z6))
lemma w8:a6 gx 6:=a7 (U (F (F (H b7))) (a1 t0))
lemma Fh:a6 xf 3:=a7 (U (I (F (H b7))) (a1 P2))
lemma q1T:a5 mi 10469183513 51705577504 ee ex 0x259628a28a28a0 9 [] Sw X=true:=by decide +kernel
lemma z8:a6 mi 9:=h7 (G (I m7)) (E D5 (E z6 (E t0 (E z7 (E I7 (E w8 (E o5 (E Fh (E Zq a4))))))))) q1T
lemma Fi:a6 ks 5:=a7 (U (H (F (H b7))) (a1 Da))
lemma q1U:a5 ep gq gm dz og ag2 11 au3 Sx ao9=true:=by decide +kernel
lemma q7t:Z ep ao9 11 au3:=a8 (F (H m7)) (E (J 4063 o4) (E (J 4063 q8) (E Db (E (J 4063 Y8) (E (J 4063 Z1) (E (J 4063 w6) (E (J 4063 D5) (E (J 4063 s6) (E (J 4063 Z0) (E (J 4063 z8) (E (J 4063 P7) (E (J 4063 z5) (E (J 4063 l8) (E (J 4063 w9) (E (J 4063 X7) (E (J 4063 Fi) (E (J 4063 O3) a4))))))))))))))))) q1U
lemma oA:a5 ep gq gm dz zx zw 11 at1 Mw ao0=true:=by decide +kernel
lemma wW:Z ep ao0 11 at1:=a8 (I (H m7)) (E (J 4079 o4) (E (J 4079 q8) (E (J 4079 Ff) (E (J 4079 Y8) (E (J 4079 Z1) (E (J 4079 w6) (E (J 4079 D5) (E (J 4079 s6) (E (J 4079 Z0) (E (J 4079 z8) (E (J 4079 P7) (E (J 4079 z5) (E (J 4079 l8) (E (J 4079 w9) (E (J 4079 X7) (E (J 4079 Fi) (E (J 4079 O3) (E Fk (E Fl a4))))))))))))))))))) oA
set_option maxHeartbeats 0 in
lemma oB:a5 ep gq gm dz og ag1 11 [63,ec,dt,dv,bL,dq,dj,bR,dp] Mx X=true:=by decide +kernel
lemma wX:Z ep X 11 [63,ec,dt,dv,bL,dq,dj,bR,dp]:=a8 (H (H m7)) (E (a1 o4) (E (a1 q8) (E (a1 Ff) (E (a1 Y8) (E (a1 Z1) (E (a1 w6) (E (a1 D5) (E (a1 s6) (E (a1 Z0) (E (a1 z8) (E (a1 P7) (E (a1 z5) (E (a1 l8) (E (a1 w9) (E (a1 X7) (E (a1 Fi) (E (a1 O3) a4))))))))))))))))) oB
lemma q7u:Z ep X 11 at1:=b3 dt (G be2) wW (b2 (G (F (H b7))) wX)
lemma q7v:Z ep X 11 au3:=b3 dv (F bh0) q7t (b2 (F (I (H b7))) q7u)
lemma q7w:Z ep X 11 au8:=b3 63 (I be2) q7j (b2 (I (I (H b7))) q7v)
lemma q7x:Z ep X 11 aw8:=b3 ec be9 q7f (b2 (H (I (H b7))) q7w)
lemma q7y:Z ep X 11 as4:=b3 bR (G be0) q7e (b2 (G (I (H b7))) q7x)
abbrev bg3:=H (H b7)
lemma q7z:Z ep X 11 as5:=b3 dq (H be0) q75 (b2 (F bg3) q7y)
lemma q7A:Z ep X 11 av7:=b3 bL (H be3) q74 (b2 (I bg3) q7z)
lemma q7B:Z ep X 11 [dj]:=b3 dp (F bg2) q70 (b2 (H bg3) q7A)
lemma q7C:Z ep X 11 []:=b3 dj (I be0) q6Q (b2 (H bf7) q7B)
lemma Fj:a6 ep 11:=a7 (e6 q7C)
abbrev Ob:=f3 a9 eh Sy ao0
abbrev yH:=i8 a9 eh er aN gk
abbrev q3y:List d6:=[⟨0,Nat.sub 0x228e4924925 (d5 Ob),Ob⟩]
lemma q1V:q3y.all (yH 14)=true:=by decide +kernel
lemma q7D:Z a9 ao0 14 ao0:=j6 (G (H m7)) (E W8 (E q6x (E Yu (E Yw (E Eu (E (J 4079 X9) (E (J 4079 Fj) a4))))))) q1V
lemma q1W:a5 ai4 805306457 150998560 ie 32 32 8 [] Sz ap0=true:=by decide +kernel
lemma q7E:Y ai4 ap0 8:=c9 (F (G m7)) (E R9 a4) q1W
lemma q1X:a5 gb af5 51690606112 eg fh 0x9658e3862 10 [] Ta ap0=true:=by decide +kernel
lemma Fm:Y gb ap0 10:=c9 (I (G m7)) (E Ay (E q7E (E (a2 (I bd7) Fk) (E (a2 (I bd7) Fl) (E (a2 (H bd7) R8) (E (a2 (I bd7) dC) a4)))))) q1X
lemma q7F:Y gz aq2 10:=U (G bg3) Fm
lemma q7G:Z a9 aq2 14 aq2:=f8 f6 f9 (F (G (H b7))) q7F
lemma D6:Y ks ao1 6:=U (I (G (H b7))) K0
lemma z9:a6 va 5:=a7 (U (H (G (H b7))) (a1 B3))
lemma Zr:a6 10750569 3:=a7 (U (G (G (H b7))) (a1 Fh))
lemma q7H:a6 26850100800 3:=a7 (U (F (F (G b7))) (a1 Zr))
set_option maxHeartbeats 0 in
lemma q1Y:a5 gz ag4 21481391620 eg gh 0x258a38a2 9 [] Tb ap1=true:=by decide +kernel
abbrev bd8:=I (F (G b7))
lemma Zs:Y gz ap1 9:=c9 (H (G m7)) (E (a2 bd8 B6) (E (a2 bd8 D6) (E (J 3063 z9) (E (J 3063 P3) (E (J 3063 q7H) a4))))) q1Y
lemma Z2:Y fe ap4 9:=U (H (F (G b7))) Zs
lemma Z3:Y gl aq6 9:=U (G (F (G b7))) Z2
lemma Z4:Y vq ao2 7:=U (F (I (G b7))) Eg
lemma q7I:Y pu ao1 4:=U (I (I (G b7))) s0
lemma Z5:a6 ms 5:=a7 (U (H (I (G b7))) (a1 o2))
set_option maxHeartbeats 0 in
lemma q1Z:a5 ty 3591983104 21496078336 eu fh 0x8e3924861 9 [] Tc ap1=true:=by decide +kernel
abbrev be4:=G (I (G b7))
lemma q7J:Y ty ap1 9:=c9 (G (G m7)) (E (a2 be4 Z4) (E (a2 bd8 Eg) (E (a2 bd8 N4) (E (a2 bd8 q7I) (E (J 3063 Z5) (E (J 3063 Cu) a4)))))) q1Z
lemma Zt:Y km aq6 9:=U (F (H (G b7))) q7J
lemma q7K:Y tg aq2 7:=U (I (H (G b7))) V5
lemma q20:bd2 34 10 [] Td aq2=true:=by decide +kernel
lemma q7L:Z ft aq2 10 []:=a8 (F (F m8)) (E q7K a4) q20
lemma Zu:Y tj ao4 6:=U (H (H (G b7))) Fn
lemma Fo:Y ig ao3 6:=U (G (H (G b7))) Zu
lemma Z6:Y wy ao3 4:=U (F (G (G b7))) I4
lemma D7:Y gu ao0 9:=U (I (G (G b7))) Yv
lemma P8:Y gu ao3 9:=U (H (G (G b7))) D7
lemma q21:a5 ft mh od ei ex 0x228a0965921963 10 [] Te aq8=true:=by decide +kernel
abbrev be5:=G (G (G b7))
abbrev bf5:=F (F (F c2))
lemma q7M:Z ft aq8 10 []:=a8 (I (F m8)) (E (a2 be5 Fo) (E (a2 be5 I4) (E (J 4023 O7) (E (J 4023 y9) (E (a2 be5 Z6) (E (a2 be5 I5) (E (a2 be5 P8) (E (a2 bf5 Eh) (E (a2 bf5 X6) a4))))))))) q21
lemma q22:a5 ft mh od ei gk 0x20965921963 10 [eb] Tf ao3=true:=by decide +kernel
lemma q7N:Z ft ao3 10 [eb]:=a8 (H (F m8)) (E Fo (E I4 (E (J 4031 O7) (E (J 4031 y9) (E Z6 (E I5 (E P8 a4))))))) q22
lemma q7O:Z ft ao3 10 []:=b3 eb (I (F (F c2))) q7M (b2 (H bf3) q7N)
lemma Zv:Y ft ao3 10:=e6 q7O
lemma q7P:Z ft aq8 10 [dq]:=t9 [dq] (a2 be5 Zv)
lemma Z7:Y rf an9 8:=U (H (F (F c2))) W2
lemma Zw:Y rp ao5 8:=U (G (F (F c2))) Z7
lemma q23:bd2 33 10 [bL,dq] Tg ar9=true:=by decide +kernel
lemma q7Q:Z ft ar9 10 [bL,dq]:=a8 (G (F m8)) (E (a2 (F bi0) Zw) a4) q23
lemma q24:bd2 32 10 az9 Th aq6=true:=by decide +kernel
lemma q7R:Z ft aq6 10 az9:=a8 (F (I m8)) (E Zt a4) q24
abbrev bj0:=I (F c2)
lemma Z8:Y rh ao1 4:=U (F bj0) K2
lemma q7S:Y vs ao1 4:=U (I bj0) N8
set_option maxHeartbeats 0 in
lemma q25:a5 ft mh od ei ex 0x238e49259618a2 10 [bL,dr,dq,dp] Ti ao1=true:=by decide +kernel
lemma q7T:Z ft ao1 10 [bL,dr,dq,dp]:=a8 (I (I m8)) (E X6 (E Eh (E (J 4087 O7) (E Z8 (E q7S (E (J 4087 r8) (E (J 4087 G7) (E (J 4087 C2) (E (J 4087 q7) a4))))))))) q25
lemma q7U:Z ft ao1 10 az9:=b3 dp (H bj0) q7R (b2 (G bj0) q7T)
abbrev bh6:=H (F c2)
lemma q7V:Z ft ao1 10 [bL,dq]:=b3 dr (H bg1) q7Q (b2 (F bh6) q7U)
lemma q7W:Z ft ao1 10 [dq]:=b3 bL (I bh6) q7P (b2 (H bh6) q7V)
lemma q7X:Z ft ao1 10 []:=b3 dq (H bf8) q7L (b2 (G bh6) q7W)
lemma P9:Y ft ao1 10:=e6 q7X
lemma Fp:Y xi ao1 10:=U (F (G (F c2))) P9
lemma Zx:Y rm ao4 9:=U (I (G (F c2))) P6
lemma q26:a5 ek fw fu dw 2080 2145 11 [] Tj ao4=true:=by decide +kernel
lemma q7Y:Z ek ao4 11 []:=a8 (H (I m8)) (E Zx (E Y5 a4)) q26
lemma Q0:Y nh ao1 7:=U (H (G (F c2))) y8
lemma Z9:a6 pn 6:=a7 (U (G (G (F c2))) (a1 Fg))
lemma Ny:a6 13897077 6:=a7 (U (F (F (I c2))) (a1 C8))
lemma q27:a5 zz 873464145 29625380 eg fq 0x8618a0 8 [] Tk ao1=true:=by decide +kernel
lemma Zy:Y zz ao1 8:=c9 (G (I m8)) (E Q0 (E (J 4087 o2) (E (J 4087 Z9) (E (J 4087 Ny) a4)))) q27
lemma Zz:a6 ac4 6:=a7 (U (I (F (I c2))) (a1 C8))
lemma q28:a5 rl ag4 55849520676 ds fq 0x8a28a2 9 [] Tl ao1=true:=by decide +kernel
lemma aA:Y rl ao1 9:=c9 (F (H m8)) (E B6 (E D6 (E (J 4087 Zz) (E (J 4087 C8) a4)))) q28
lemma aB:Y pa ao6 9:=U (H (F (I c2))) aA
lemma q29:a5 ek fw fu dw fb 0x9648618a28a2 11 [dj] Tm aq6=true:=by decide +kernel
abbrev bf1:=G (F (I c2))
abbrev bi3:=I (I c2)
lemma q7Z:Z ek aq6 11 [dj]:=a8 (I (H m8)) (E (J 2039 Zc) (E (J 2039 D1) (E (J 2039 C9) (E (a2 bf1 Zy) (E (a2 bf1 aA) (E (a2 (F bi3) aB) (E (a2 bf1 D6) (E (J 2039 o2) a4)))))))) q29
lemma q80:Y lp ap9 8:=U (I bi3) B8
lemma q2a:ba9 34 11 [eb,dj] Tn ap9=true:=by decide +kernel
lemma q81:Z ek ap9 11 [eb,dj]:=a8 (H (H m8)) (E q80 a4) q2a
lemma q2b:ba9 33 11 az0 To ar1=true:=by decide +kernel
lemma q82:Z ek ar1 11 az0:=a8 (G (H m8)) (E (a2 (H bf9) Y4) a4) q2b
lemma q2c:ba9 35 11 ax5 Tp ap0=true:=by decide +kernel
lemma q83:Z ek ap0 11 ax5:=a8 (F (G m8)) (E R9 a4) q2c
lemma q2d:ba9 33 11 aw0 Tq ar8=true:=by decide +kernel
lemma q84:Z ek ar8 11 aw0:=a8 (I (G m8)) (E (a2 (H bi3) Yz) a4) q2d
lemma Fq:Y lq ao6 6:=U (G bi3) v9
lemma Aa:Y fs ao6 6:=U (F (H (I c2))) Fq
lemma Fr:Y oj ao6 7:=U (I (H (I c2))) Dc
lemma aC:a6 rm 8:=a7 (U (H (H (I c2))) (a1 D1))
lemma q85:a6 nn 8:=a7 (U (G (H (I c2))) (a1 D1))
lemma q2e:a5 ek fw fu dw gk 0x249628a3924 11 [63,4032,eb,dt,dv,dj] Tr ao6=true:=by decide +kernel
lemma q86:Z ek ao6 11 [63,4032,eb,dt,dv,dj]:=a8 (H (G m8)) (E Fq (E Aa (E Fr (E (J 2047 aC) (E (J 2047 q85) (E (J 2047 p4) (E (J 2047 C8) a4))))))) q2e
lemma q87:Z ek ao6 11 aw0:=b3 dv (I bk3) q84 (b2 (F (G (I c2))) q86)
lemma q88:Z ek ao6 11 ax5:=b3 dt (G bg2) q83 (b2 (I (G (I c2))) q87)
lemma q89:Z ek ao6 11 az0:=b3 63 (H (G (I c2))) q82 (b2 (G (G (I c2))) q88)
abbrev bk4:=F (H c2)
lemma q8a:Z ek ao6 11 [eb,dj]:=b3 4032 (F bk4) q81 (b2 (I bk4) q89)
lemma q8b:Z ek ao6 11 [dj]:=b3 eb (H bk4) q7Z (b2 (G bk4) q8a)
lemma q2f:a5 ek fw fu dw 2080 2146 11 av7 Ts ao3=true:=by decide +kernel
lemma q8c:Z ek ao3 11 av7:=a8 (G (G m8)) (E Ds (E P6 a4)) q2f
abbrev bi4:=I (H c2)
lemma Q1:a6 kv 8:=a7 (U (F bi4) (a1 s6))
lemma I8:a6 gb 8:=a7 (U (I bi4) (a1 Q1))
lemma x0:a6 gz 8:=a7 (U (H bi4) (a1 I8))
lemma q2g:a5 nq af8 ae7 ee ex 0x219258618a28e0 10 [] Tt ap1=true:=by decide +kernel
lemma q8d:Z nq ap1 10 []:=a8 (F (F k5)) (E (a2 be4 Eq) (E (a2 be4 v9) (E (J 3063 q8) (E (J 3063 o4) (E (J 3063 D0) (E (J 3063 x0) (E (a2 be4 Ao) (E (J 3063 z9) (E B8 a4))))))))) q2g
lemma q2h:a5 nq af8 ae7 ee fb 0x9258618a28e0 10 [eb] Tu ao2=true:=by decide +kernel
lemma q8e:Z nq ao2 10 [eb]:=a8 (I (F k5)) (E Eq (E v9 (E (J 3071 q8) (E (J 3071 o4) (E (J 3071 D0) (E (J 3071 x0) (E Ao (E (J 3071 z9) a4)))))))) q2h
lemma q8f:Z nq ao2 10 []:=b3 eb (G bi4) q8d (b2 (H bf3) q8e)
lemma aD:Y nq ao2 10:=e6 q8f
lemma q2i:ba9 32 11 as5 Tv ao2=true:=by decide +kernel
lemma q8g:Z ek ao2 11 as5:=a8 (H (F k5)) (E aD a4) q2i
lemma aE:Y kx ao9 9:=U (F (H (H c2))) Y4
lemma q2j:ba9 33 11 at8 Tw ao9=true:=by decide +kernel
lemma q8h:Z ek ao9 11 at8:=a8 (G (F k5)) (E aE a4) q2j
lemma q2k:ba9 34 11 aw6 Tx ao8=true:=by decide +kernel
lemma q8i:Z ek ao8 11 aw6:=a8 (F (I k5)) (E W7 a4) q2k
lemma aG:Y kd ao7 9:=U (I (H (H c2))) C1
lemma Fs:Y ns ao7 9:=U (H (H (H c2))) aG
lemma q2l:ba9 33 11 av5 Ty ao7=true:=by decide +kernel
lemma q8j:Z ek ao7 11 av5:=a8 (I (I k5)) (E Fs a4) q2l
lemma Ft:a6 ka 5:=a7 (U (G (H (H c2))) (a1 Dz))
abbrev bh7:=G (H c2)
lemma I9:a6 iy 5:=a7 (U (F bh7) (a1 Ft))
lemma Fu:a6 ix 5:=a7 (U (I bh7) (a1 Ct))
lemma q2m:a5 ek fw fu dw ag0 af9 11 au2 Tz ao1=true:=by decide +kernel
lemma q8k:Z ek ao1 11 au2:=a8 (H (I k5)) (E (J 4087 Y0) (E (J 4087 o4) (E (J 4087 q8) (E (J 4087 C0) (E (J 4087 I8) (E (J 4087 C9) (E (J 4087 w5) (E (J 4087 w8) (E (J 4087 B3) (E (J 4087 z9) (E B6 (E (J 4087 I9) (E (J 4087 Fu) (E (J 4087 N3) (E (J 4087 x0) (E (J 4087 D0) (E D6 (E Q0 a4)))))))))))))))))) q2m
set_option maxHeartbeats 0 in
lemma q2n:a5 ek fw fu dw iw ah6 11 [63,4032,eb,dv,bL,dj,bR,dp] Ua X=true:=by decide +kernel
lemma q8l:Z ek X 11 [63,4032,eb,dv,bL,dj,bR,dp]:=a8 (G (I k5)) (E (a1 Y0) (E (a1 o4) (E (a1 q8) (E (a1 C0) (E (a1 I8) (E (a1 C9) (E (a1 w5) (E (a1 w8) (E (a1 B3) (E (a1 z9) (E (a1 Da) (E (a1 I9) (E (a1 Fu) (E (a1 N3) (E (a1 x0) (E (a1 D0) a4)))))))))))))))) q2n
lemma q8m:Z ek X 11 au2:=b3 eb (I bf3) q8k (b2 (H bh7) q8l)
abbrev bk5:=F (G c2)
lemma q8n:Z ek X 11 av5:=b3 4032 (G bh7) q8j (b2 (F bk5) q8m)
lemma q8o:Z ek X 11 aw6:=b3 63 (I be2) q8i (b2 (I bk5) q8n)
lemma q8p:Z ek X 11 at8:=b3 dv (F bh0) q8h (b2 (H bk5) q8o)
lemma q8q:Z ek X 11 as5:=b3 bR (G be0) q8g (b2 (G bk5) q8p)
lemma q8r:Z ek X 11 av7:=b3 bL (H be3) q8c (b2 (I bg3) q8q)
lemma q8s:Z ek X 11 [dj]:=b3 dp (F bg2) q8b (b2 (H bg3) q8r)
lemma q8t:Z ek X 11 []:=b3 dj (I be0) q7Y (b2 (H bf7) q8s)
lemma Ab:a6 ek 11:=a7 (e6 q8t)
lemma q8u:a6 10918464 3:=a7 (U (F (I (G c2))) (a1 P2))
lemma q8v:a6 44034165312 3:=a7 (U (I (I (G c2))) (a1 D4))
lemma q2o:a5 vd 9663811648 34370521600 fx jt 0x228a1 6 [] Ub ao1=true:=by decide +kernel
lemma Fv:Y vd ao1 6:=c9 (F (H k5)) (E (J 4087 El) (E (J 4087 q8u) (E (J 4087 q8v) a4))) q2o
lemma aH:Y uv ao1 6:=U (H (I (G c2))) Fv
lemma Oa:a6 11451072 6:=a7 (U (G (I (G c2))) (a1 C8))
lemma q2p:a5 jx wz ud eg fh 0x8639218a2 8 [] Uc ao1=true:=by decide +kernel
lemma aI:Y jx ao1 8:=c9 (I (H k5)) (E (J 4087 U4) (E (J 4087 r8) (E aH (E (J 4087 Zr) (E Xg (E (J 4087 Oa) a4)))))) q2p
lemma Fw:Y lf ao1 8:=U (F (H (G c2))) aI
lemma aJ:Y ac3 ao1 8:=U (I (H (G c2))) Fw
abbrev Oc:=f3 a9 eh Ud aq6
abbrev yI:=i8 a9 eh er aN fm
abbrev q3z:List d6:=[⟨0,Nat.sub 0x9e79e79259658a3924 (d5 Oc),Oc⟩]
lemma q2q:q3z.all (yI 14)=true:=by decide +kernel
lemma q8w:Z a9 aq6 14 aq6:=j6 (H (H k5)) (E Z3 (E Zt (E (a2 bf1 Fp) (E (J 2039 Ab) (E (J 2039 w6) (E (a2 bf1 Fw) (E (a2 bf1 aJ) (E (a2 (F bi3) aB) (E (J 2039 t0) (E (J 2039 z7) (E (a2 (F bi3) Aa) (E (a2 bf1 Fv) a4)))))))))))) q2q
lemma q8x:Y 613416996 ap0 3:=U (H (H (G c2))) cK
lemma q8y:Y 562300992 ao0 4:=U (G (H (G c2))) E2
lemma q2r:a5 uk aj5 25430052 ie fh 0x8638e38e4 8 [] Ue ap0=true:=by decide +kernel
lemma q8z:Y uk ap0 8:=c9 (G (H k5)) (E q8x (E (a2 (I bd7) w3) (E (a2 (I bd7) q8y) (E (a2 (I bd7) Yr) (E (a2 (I bd7) cI) (E (a2 (I bd7) E1) a4)))))) q2r
lemma q8A:Y 11980845 aq2 8:=U (F (G (G c2))) q8z
lemma q2s:a5 lf 1200457 10783268 eg 32 32 9 [] Uf aq2=true:=by decide +kernel
lemma q8B:Y lf aq2 9:=c9 (F (G k5)) (E q8A a4) q2s
lemma q2t:bc1 32 10 [] Ug aq2=true:=by decide +kernel
lemma q8C:Z fd aq2 10 []:=a8 (I (G k5)) (E q8B a4) q2t
lemma q8D:Y yo ao2 4:=U (I (G (G c2))) V4
lemma q2u:a5 yl 268505152 157582848 lk 32 33 6 [] Uh ao2=true:=by decide +kernel
lemma Fx:Y yl ao2 6:=c9 (H (G k5)) (E q8D a4) q2u
lemma aK:Y ad7 ao1 6:=U (H (G (G c2))) Fv
lemma Fy:Y ji ao1 8:=U (G (G (G c2))) aJ
set_option maxHeartbeats 0 in
lemma q2v:a5 ke af6 ae5 ee el 0x8638e39248628e0 10 [] Ui ap1=true:=by decide +kernel
lemma q8E:Z ke ap1 10 []:=a8 (G (G k5)) (E (a2 be4 H3) (E (a2 be4 v9) (E (a2 be4 I0) (E (J 3063 D0) (E (J 3063 Z5) (E (J 3063 B7) (E (a2 be4 Fx) (E (J 3063 P3) (E (a2 bd8 aK) (E (a2 bd8 Fy) a4)))))))))) q2v
lemma q2w:a5 ke af6 ae5 ee fb 0x8e39248628e0 10 [eb] Uj ao2=true:=by decide +kernel
lemma q8F:Z ke ao2 10 [eb]:=a8 (F (F k6)) (E H3 (E v9 (E I0 (E (J 3071 D0) (E (J 3071 Z5) (E (J 3071 B7) (E Fx (E (J 3071 P3) a4)))))))) q2w
lemma q8G:Z ke ao2 10 []:=b3 eb (G bi4) q8E (b2 (H bf3) q8F)
lemma aL:Y ke ao2 10:=e6 q8G
lemma aM:Y fd ao6 10:=U (F (F (F d0))) aL
lemma q8H:Z fd aq6 10 [dq]:=t9 [dq] (a2 (F bi3) aM)
lemma q2x:a5 aa5 536870985 161745440 lk 32 32 6 [] Uk ao3=true:=by decide +kernel
lemma aO:Y aa5 ao3 6:=c9 (I (F k6)) (E (J 4031 u0) a4) q2x
lemma q8I:Y 698784320 ao3 6:=U (I (F (F d0))) Fx
lemma Ac:Y vo ao3 5:=U (H (F (F d0))) Xv
lemma aP:Y 170601 ao3 5:=U (G (F (F d0))) Ac
lemma q2y:a5 jx wz ud eg fq 0x8a28e0 8 [] Ul ao3=true:=by decide +kernel
lemma q8J:Y jx ao3 8:=c9 (H (F k6)) (E P5 (E Z6 (E aP (E (J 4031 r8) a4)))) q2y
lemma aQ:Y lf ao3 8:=U (F (I (F d0))) q8J
lemma q2z:a5 uv 135241 10783264 fx 32 32 6 [] Um ao3=true:=by decide +kernel
lemma aR:Y uv ao3 6:=c9 (G (F k6)) (E aP a4) q2z
set_option maxHeartbeats 0 in
lemma q2A:a5 fd ku lj ee fb 0x8e08638e38e5 10 [] Un ao3=true:=by decide +kernel
lemma Fz:Y fd ao3 10:=c9 (F (I k6)) (E I5 (E (J 4031 o5) (E Fo (E aO (E q8I (E aQ (E W0 (E aR a4)))))))) q2A
lemma q8K:Z fd aq8 10 ay0:=t9 ay0 (a2 be5 Fz)
lemma q2B:bc1 32 10 ba0 Uo ap4=true:=by decide +kernel
lemma q8L:Z fd ap4 10 ba0:=a8 (I (I k6)) (E Z2 a4) q2B
abbrev yG:=f3 fd ku Up ao1
abbrev yJ:=i8 fd ku lj ee el
abbrev Cq:=q2 ee el 0x9a38e4924961861 10 [bL,dq,dj,dp] fd yG
abbrev U1:=Cq.flatMap (fun s=>i7 fd ee el 9 (true,s))
abbrev T7:=A7 fd ku lj ee el 9
set_option maxHeartbeats 0 in
lemma jX:(U1.take 13).all (T7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jY:((U1.drop 13).take 10).all (T7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jZ:(U1.drop 23).all (T7)=true:=by decide +kernel
lemma oE:U1.all (T7)=true:=u4 jX (j0 jY jZ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2C:Cq.all (yJ 10)=true:=K4 fd ku lj ee el 7 Cq (by decide +kernel) oE
lemma q8M:Z fd ao1 10 as4:=a8 (H (I k6)) (E (J 4087 C9) (E Fw (E (J 4087 s6) (E Z8 (E (J 4087 p5) (E (J 4087 I6) (E (J 4087 o2) (E aH (E (J 4087 o5) (E (J 4087 D4) a4)))))))))) q2C
lemma q8N:Z fd ao1 10 ba0:=b3 dj (F bf8) q8L (b2 (I (I (F d0))) q8M)
lemma q8O:Z fd ao1 10 ay0:=b3 bL (I bh6) q8K (b2 (H (I (F d0))) q8N)
lemma q8P:Z fd ao1 10 [dq]:=b3 dp (H bj0) q8H (b2 (G (I (F d0))) q8O)
lemma q8Q:Z fd ao1 10 []:=b3 dq (H bf8) q8C (b2 (G bh6) q8P)
lemma aS:Y fd ao1 10:=e6 q8Q
lemma Ga:Y ke ao1 10:=U (F (H (F d0))) aS
lemma D8:a6 gl 8:=a7 (U (I (H (F d0))) (a1 Q1))
lemma Gb:Y nd ao4 8:=U (H (H (F d0))) Zy
lemma J0:Y nd ao1 8:=U (G (H (F d0))) Gb
lemma Q2:Y ts ao1 8:=U (F (G (F d0))) J0
lemma q2D:a5 pl ai6 ak6 ea gh 0x209238e0 9 [] Uq ao2=true:=by decide +kernel
lemma q8R:Z pl ao2 9 []:=a8 (G (I k6)) (E (J 3071 s6) (E (J 3071 Dw) (E (J 3071 W4) (E (J 3071 Ad) (E Fd a4))))) q2D
lemma q2E:a5 pl ai6 ak6 ea fq 0x9238e0 9 [bR] Ur X=true:=by decide +kernel
lemma q8S:Z pl X 9 [bR]:=a8 (F (H k6)) (E (a1 s6) (E (a1 Dw) (E (a1 W4) (E (a1 Ad) a4)))) q2E
lemma q8T:Z pl X 9 []:=b3 bR (G be0) q8R (b2 (G bg5) q8S)
lemma aT:a6 pl 9:=a7 (e6 q8T)
lemma Q3:a6 th 9:=a7 (U (I (G (F d0))) (a1 aT))
lemma q2F:bc2 al1 11 [] Us aq8=true:=by decide +kernel
lemma q8U:Z gv aq8 11 []:=a8 (I (H k6)) (E (a2 bf5 H8) (E (J 4023 D8) (E (a2 bf5 Q2) (E (a2 bf5 J0) (E (J 4023 w4) (E (J 4023 Q3) (E (J 4023 z8) (E (J 4023 z6) (E (J 4023 t0) (E (J 4023 z7) (E (J 4023 I7) (E (J 4023 w8) (E (J 4023 o5) (E (a2 be5 Y3) a4)))))))))))))) q2F
lemma q2G:a5 uo 302579712 140550144 mg 0 0 5 [] Ut aq3=true:=by decide +kernel
lemma q8V:Y uo aq3 5:=c9 (H (H k6)) a4 q2G
lemma q2H:a5 ta ak4 yp fx 32 33 7 [] Uu aq3=true:=by decide +kernel
lemma q8W:Y ta aq3 7:=c9 (G (H k6)) (E q8V a4) q2H
lemma Gc:Y pn ap1 7:=U (H (G (F d0))) q8W
lemma Gd:Y gx ap1 7:=U (G (G (F d0))) Gc
lemma q2I:a5 gv ny np dw et ah9 11 [bL] Uv ap1=true:=by decide +kernel
lemma q8X:Z gv ap1 11 [bL]:=a8 (F (G k6)) (E (a2 bd8 H8) (E (J 3063 D8) (E (a2 bd8 Q2) (E (a2 bd8 J0) (E (J 3063 w4) (E (J 3063 Q3) (E (J 3063 z8) (E (J 3063 z6) (E (J 3063 t0) (E (J 3063 z7) (E (J 3063 I7) (E (J 3063 w8) (E (J 3063 o5) (E (a2 be4 I0) (E Gd a4))))))))))))))) q2I
lemma q2J:bc2 sl 11 ax2 Uw aq6=true:=by decide +kernel
lemma q8Y:Z gv aq6 11 ax2:=a8 (I (G k6)) (E (a2 bf1 H8) (E (J 2039 D8) (E (a2 bf1 Q2) (E (a2 bf1 J0) (E (J 2039 w4) (E (J 2039 Q3) (E (J 2039 z8) (E (J 2039 z6) (E (J 2039 t0) (E (J 2039 z7) (E (J 2039 I7) (E (J 2039 w8) (E (J 2039 o5) (E Z3 a4)))))))))))))) q2J
abbrev bj1:=F (I d0)
lemma aU:Y ac0 ao5 9:=U (F bj1) Zp
lemma q2K:bc2 sl 11 ba3 Ux ar9=true:=by decide +kernel
lemma q8Z:Z gv ar9 11 ba3:=a8 (H (G k6)) (E (a2 (I bj1) H8) (E (J 3959 D8) (E (a2 (I bj1) Q2) (E (a2 (I bj1) J0) (E (J 3959 w4) (E (J 3959 Q3) (E (J 3959 z8) (E (J 3959 z6) (E (J 3959 t0) (E (J 3959 z7) (E (J 3959 I7) (E (J 3959 w8) (E (J 3959 o5) (E (a2 (F bi0) aU) a4)))))))))))))) q2K
set_option maxHeartbeats 0 in
lemma q2L:bc2 ak9 11 ax1 Uy ao1=true:=by decide +kernel
lemma q90:Z gv ao1 11 ax1:=a8 (G (G k6)) (E H8 (E (J 4087 D8) (E Q2 (E J0 (E (J 4087 w4) (E (J 4087 Q3) (E (J 4087 z8) (E (J 4087 z6) (E (J 4087 t0) (E (J 4087 z7) (E (J 4087 I7) (E (J 4087 w8) (E (J 4087 o5) (E (J 4087 Fh) a4)))))))))))))) q2L
lemma q91:Z gv ao1 11 ba3:=b3 dr (H bg1) q8Z (b2 (H bj1) q90)
lemma q92:Z gv ao1 11 ax2:=b3 dp (H bj0) q8Y (b2 (G bj1) q91)
abbrev bh3:=I (I d0)
lemma q93:Z gv ao1 11 [bL]:=b3 bR (F bg1) q8X (b2 (F bh3) q92)
lemma q94:Z gv ao1 11 []:=b3 bL (I bh6) q8U (b2 (G be3) q93)
lemma Ge:Y gv ao1 11:=e6 q94
abbrev Od:=f3 a9 eh Uz ap4
abbrev yK:=i8 a9 eh er aN gh
abbrev q3A:List d6:=[⟨0,Nat.sub 0x228e4924 (d5 Od),Od⟩]
lemma q2M:q3A.all (yK 14)=true:=by decide +kernel
lemma q95:Z a9 ap4 14 ap4:=j6 (F (F k7)) (E (a2 be8 Y5) (E (a2 (I bh3) C1) (E Z2 (E (a2 (I bh3) Ga) (E (a2 (I bh3) Ge) a4))))) q2M
lemma q96:a6 ph 5:=a7 (U (H bh3) (a1 U6))
set_option maxHeartbeats 0 in
lemma q2N:a5 ji 9664811328 21481424384 eg fh 0x9229638e2 9 [] Va ap4=true:=by decide +kernel
lemma aV:Y ji ap4 9:=c9 (I (F k7)) (E (a2 be8 R6) (E (J 3575 q96) (E (J 3575 U6) (E (J 3575 P2) (E (a2 (I bh3) aK) (E (a2 be8 Cw) a4)))))) q2N
lemma q97:Y lu ap1 9:=U (G bh3) aV
lemma q2O:a5 sd af4 af0 ds 32 32 10 [] Vb ap1=true:=by decide +kernel
lemma q98:Y sd ap1 10:=c9 (H (F k7)) (E q97 a4) q2O
lemma Gf:Y uh ao1 4:=U (F (H (I d0))) O0
set_option maxHeartbeats 0 in
lemma q2P:a5 mz ai5 29633572 ej fm 0x8a39249a69a68a38e0 11 [] Vc ap1=true:=by decide +kernel
lemma q99:Z mz ap1 11 []:=a8 (G (F k7)) (E (a2 bd8 P9) (E (a2 bd8 Q0) (E (a2 bd8 y8) (E (J 3063 w4) (E (a2 bd8 Dx) (E (a2 bd8 Gf) (E (a2 bd8 Ef) (E (a2 bd8 N4) (E (J 3063 Z9) (E (J 3063 C3) (E Gc (E (a2 be4 P0) a4)))))))))))) q2P
lemma q2Q:a5 mz ai5 29633572 ej el 0x9249a69a68a38e0 11 [bR] Vd ao1=true:=by decide +kernel
lemma q9a:Z mz ao1 11 [bR]:=a8 (F (I k7)) (E P9 (E Q0 (E y8 (E (J 4087 w4) (E Dx (E Gf (E Ef (E N4 (E (J 4087 Z9) (E (J 4087 C3) a4)))))))))) q2Q
lemma q9b:Z mz ao1 11 []:=b3 bR (F bg1) q99 (b2 (G bg5) q9a)
lemma aW:Y mz ao1 11:=e6 q9b
lemma q9c:Y jk ap1 7:=U (I (H (I d0))) Gd
set_option maxHeartbeats 0 in
lemma q2R:a5 pa af5 ac1 ds fq 0x8a28a3 10 [] Ve ap1=true:=by decide +kernel
lemma aX:Y pa ap1 10:=c9 (I (I k7)) (E (a2 be4 v9) (E q9c (E Gc (E Gd a4)))) q2R
lemma q2S:a5 ab5 12650545371 ac1 dz 32 32 11 [] Vf ap1=true:=by decide +kernel
lemma q9d:Y ab5 ap1 11:=c9 (H (I k7)) (E aX a4) q2S
abbrev Oe:=f3 a9 eh Vg ap1
abbrev yL:=i8 a9 eh er aN ex
abbrev q3B:List d6:=[⟨0,Nat.sub 0x259a28a38e4925 (d5 Oe),Oe⟩]
lemma q2T:q3B.all (yL 14)=true:=by decide +kernel
lemma q9e:Z a9 ap1 14 ap1:=j6 (G (I k7)) (E B8 (E Zs (E (a2 bd8 C1) (E (a2 be4 aL) (E q98 (E (a2 bd8 aW) (E q9d (E (a2 bd8 y8) (E (J 3063 O9) a4))))))))) q2T
lemma q2U:a5 tn 9664811008 21481422848 ie fq 0x8e38e1 8 [] Vh ap6=true:=by decide +kernel
lemma q9f:Y tn ap6 8:=c9 (F (H k7)) (E (a2 (I be7) R6) (E (a2 (H be7) Dp) (E (a2 (H be7) Xx) (E (a2 (I be7) Gt) a4)))) q2U
lemma aY:Y ae2 aq8 8:=U (H (H (I d0))) q9f
lemma q2V:bc3 33 10 [] Vi aq8=true:=by decide +kernel
lemma q9g:Z gy aq8 10 []:=a8 (I (H k7)) (E aY a4) q2V
lemma q2W:bc3 33 10 [bL] Vj ap1=true:=by decide +kernel
lemma q9h:Z gy ap1 10 [bL]:=a8 (H (H k7)) (E H0 a4) q2W
lemma q2X:bc3 34 10 ax2 Vk aq2=true:=by decide +kernel
lemma q9i:Z gy aq2 10 ax2:=a8 (G (H k7)) (E Xz a4) q2X
lemma q2Y:bc3 32 10 av8 Vl ap4=true:=by decide +kernel
lemma q9j:Z gy ap4 10 av8:=a8 (F (G k7)) (E aV a4) q2Y
lemma q2Z:a5 gy o3 nx ea gh 0x219658e3 10 at7 Vm ao1=true:=by decide +kernel
lemma q9k:Z gy ao1 10 at7:=a8 (I (G k7)) (E B6 (E D6 (E Z8 (E Gf (E Fy a4))))) q2Z
lemma q9l:Z gy ao1 10 av8:=b3 dj (F bf8) q9j (b2 (G (H (I d0))) q9k)
abbrev bk6:=G (I d0)
lemma q9m:Z gy ao1 10 ax2:=b3 dq (H bf8) q9i (b2 (F bk6) q9l)
lemma q9n:Z gy ao1 10 [bL]:=b3 bR (F bg1) q9h (b2 (F bh3) q9m)
lemma q9o:Z gy ao1 10 []:=b3 bL (I bh6) q9g (b2 (G be3) q9n)
lemma aZ:Y gy ao1 10:=e6 q9o
abbrev Of:=f3 a9 eh Vn aq8
abbrev yM:=i8 a9 eh er aN ex
abbrev q3C:List d6:=[⟨0,Nat.sub 0x259e69e28e38e4 (d5 Of),Of⟩]
lemma q30:q3C.all (yM 14)=true:=by decide +kernel
lemma q9p:Z a9 aq8 14 aq8:=j6 (H (G k7)) (E (a2 be5 P6) (E (a2 bf5 aZ) (E (a2 bf5 Ga) (E (a2 be5 Fz) (E (a2 bf5 Ge) (E (a2 bf5 D6) (E (a2 be5 Y3) (E (a2 be5 aO) (E aY a4))))))))) q30
lemma q9q:Y vf ao5 8:=U (I bk6) W9
lemma q9r:Y wl ao5 8:=U (H bk6) W9
lemma q9s:Y mq ao5 6:=U (G bk6) De
lemma q9t:Y ti ao5 6:=U (F (F (H d0))) H5
lemma q9u:Y 24702091287 ao5 7:=U (I (F (H d0))) Dr
lemma q9v:Y 53687296000 ao5 4:=U (H (F (H d0))) As
set_option maxHeartbeats 0 in
lemma q31:a5 rq 3223015443 55847428132 ea fa 0x269a68e49218a28a2 11 [] Vo ao5=true:=by decide +kernel
lemma Q4:Y rq ao5 11:=c9 (G (G k7)) (E q9q (E W3 (E W9 (E q9r (E aU (E q9s (E q9t (E q9u (E q9v (E Aq (E Xq a4))))))))))) q31
lemma q9w:Z a9 ar9 14 ar9:=f8 f6 f9 (G (F (H d0))) (a2 (F bi0) Q4)
lemma t1:a6 kh 5:=a7 (U (F (I (H d0))) (a1 j9))
lemma D9:a6 tg 5:=a7 (U (I (I (H d0))) (a1 t1))
lemma Gg:a6 aa7 6:=a7 (U (H (I (H d0))) (a1 Yb))
lemma q32:a5 km yi zj eu es al5 8 [] Vp ao1=true:=by decide +kernel
lemma q9x:Z km ao1 8 []:=a8 (F (F k8)) (E (J 4087 j9) (E (J 4087 r8) (E (J 4087 G7) (E (J 4087 t1) (E (J 4087 D9) (E (J 4087 y9) (E (J 4087 C2) (E (J 4087 q7) (E (J 4087 O6) (E (J 4087 Gg) (E (J 4087 H7) (E (J 4087 V7) (E Z8 (E X6 a4)))))))))))))) q32
lemma q33:a5 km yi zj eu fj an2 8 [eb] Vq ao8=true:=by decide +kernel
lemma q9y:Z km ao8 8 [eb]:=a8 (I (F k8)) (E (J 4094 j9) (E (J 4094 r8) (E (J 4094 G7) (E (J 4094 t1) (E (J 4094 D9) (E (J 4094 y9) (E (J 4094 C2) (E (J 4094 q7) (E (J 4094 O6) (E (J 4094 Gg) (E (J 4094 H7) (E (J 4094 V7) (E Av a4))))))))))))) q33
lemma q34:a5 km yi zj eu fm 0x8e38618618a28a28a2 8 [63,eb] Vr X=true:=by decide +kernel
lemma q9z:Z km X 8 [63,eb]:=a8 (H (F k8)) (E (a1 j9) (E (a1 r8) (E (a1 G7) (E (a1 t1) (E (a1 D9) (E (a1 y9) (E (a1 C2) (E (a1 q7) (E (a1 O6) (E (a1 Gg) (E (a1 H7) (E (a1 V7) a4)))))))))))) q34
lemma q9A:Z km X 8 [eb]:=b3 63 (I be2) q9y (b2 (G (I (H d0))) q9z)
lemma q9B:Z km X 8 []:=b3 eb (I bf3) q9x (b2 (H bf3) q9A)
lemma bA:a6 km 8:=a7 (e6 q9B)
lemma q9C:Y lu ao1 8:=U (F (H (H d0))) Fy
lemma xH:a6 31625170944 6:=a7 (U (I (H (H d0))) (a1 w7))
lemma xI:a6 13962104845 6:=a7 (U (H (H (H d0))) (a1 xH))
lemma q3f:a5 tv 11039473792 17314129408 ie 2080 2080 6 [] Wc X=true:=by decide +kernel
lemma Af:a6 tv 6:=h7 (G (F k8)) (E X8 (E Ct a4)) q3f
lemma Nx:a6 241338 6:=a7 (U (G (H (H d0))) (a1 Af))
lemma xJ:a6 11448363 6:=a7 (U (F (G (H d0))) (a1 Nx))
lemma xK:a6 20406153235 6:=a7 (U (I (G (H d0))) (a1 P4))
abbrev Og:=f3 a9 eh Vs ao1
abbrev yN:=i8 a9 eh er aN gj
abbrev Cr:List d6:=[⟨0,Nat.sub yu (d5 Og),Og⟩]
abbrev Co:=Cr.flatMap (fun s=>i7 a9 aN gj 13 (true,s))
abbrev Cg:=A7 a9 eh er aN gj 13
set_option maxHeartbeats 0 in
lemma kA:(Co.take 9).all (Cg)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kB:(Co.drop 9).all (Cg)=true:=by decide +kernel
lemma oF:Co.all (Cg)=true:=u4 kA kB
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q35:Cr.all (yN 14)=true:=K4 a9 eh er aN gj 11 Cr (by decide +kernel) oF
lemma q9D:Z a9 ao1 14 ao1:=j6 (F (I k8)) (E C1 (E Ga (E aZ (E (J 4087 Fj) (E (J 4087 Ab) (E Ge (E D6 (E Q0 (E y8 (E (J 4087 bA) (E (J 4087 O9) (E (J 4087 C5) (E (J 4087 D8) (E aI (E q9C (E aS (E Fp (E (J 4087 t0) (E (J 4087 w8) (E (J 4087 Fc) (E (J 4087 xI) (E (J 4087 xJ) (E (J 4087 xK) a4))))))))))))))))))))))) q35
lemma Gh:Y ez aq0 10:=U (H (G (H d0))) Et
lemma bB:Y ez ar4 10:=U (G (G (H d0))) Gh
lemma q9E:Z a9 ar4 14 ar4:=f8 f6 f9 (F (F (G d0))) bB
lemma q9F:Y kv (B 2043) 10:=U (I (F (G d0))) Fm
lemma q9G:Z a9 (B 2043) 14 (B 2043):=f8 f6 f9 (H (F (G d0))) q9F
lemma q9H:Z a9 ap6 14 ap6:=f8 f6 f9 (G (F (G d0))) cZ
abbrev bj2:=I (G d0)
lemma q9I:Z a9 ap7 14 ap7:=f8 f6 f9 (F bj2) (a2 bf4 H9)
lemma q9J:Y it aq1 7:=U (I bj2) R2
lemma q9K:Y fr aq1 7:=U (H bj2) x2
lemma q36:a5 ft mh od ei fh 0x8e69a38a3 11 [] Vt aq1=true:=by decide +kernel
lemma q9L:Y ft aq1 11:=c9 (I (I k8)) (E (a2 be1 V8) (E (a2 be1 Z7) (E q9J (E (a2 (G bj2) I5) (E (a2 (G bj2) Z6) (E q9K a4)))))) q36
abbrev bj3:=H (G d0)
lemma q9M:Z a9 aq1 14 aq1:=f8 f6 f9 (F bj3) q9L
lemma q9N:Z a9 as3 14 as3:=f8 f6 f9 (I bj3) (a2 (H bj3) Q4)
lemma q9O:Y vf an9 8:=U (G bj3) Ec
lemma bC:Y zd an9 8:=U (F (G (G d0))) Z7
lemma bD:Y ab8 ao4 7:=U (I (G (G d0))) Y3
lemma t4:a6 ld 5:=a7 (U (H (G (G d0))) (a1 U4))
lemma q37:a5 ab0 ak5 151037440 ie 32 32 6 [] Vu X=true:=by decide +kernel
lemma bE:a6 ab0 6:=h7 (H (I k8)) (E u3 a4) q37
lemma k3:a6 jy 6:=a7 (U (G (G (G d0))) (a1 bE))
lemma q38:a5 L3 839385107 29622304 fx 32 32 5 [] Vv X=true:=by decide +kernel
lemma bF:a6 L3 5:=h7 (G (I k8)) (E Ad a4) q38
lemma Q5:a6 wk 5:=a7 (U (F (F (F c6))) (a1 bF))
lemma bG:Y pv ao3 4:=U (I (F (F c6))) R0
lemma q39:a5 ga rr sj dx fa 0x238228618a28a28a2 8 [] Vw ao3=true:=by decide +kernel
lemma q9P:Z ga ao3 8 []:=a8 (F (H k8)) (E (J 4031 u0) (E (J 4031 l8) (E (J 4031 t4) (E (J 4031 q6) (E (J 4031 j9) (E (J 4031 p6) (E (J 4031 z4) (E (J 4031 k3) (E (J 4031 Q5) (E P5 (E bG a4))))))))))) q39
lemma q3a:a5 ga rr sj dx el 0x8228618a28a28a2 8 [bL] Vx an9=true:=by decide +kernel
lemma q9Q:Z ga an9 8 [bL]:=a8 (I (H k8)) (E (J 4091 u0) (E (J 4091 l8) (E (J 4091 t4) (E (J 4091 q6) (E (J 4091 j9) (E (J 4091 p6) (E (J 4091 z4) (E (J 4091 k3) (E (J 4091 Q5) (E Cs a4)))))))))) q3a
lemma J1:Y sp ao0 4:=U (H (F (F c6))) E0
lemma q3b:a5 ga rr sj dx fa 0x238e28618a28a28a1 8 [ec,bL] Vy ao0=true:=by decide +kernel
lemma q9R:Z ga ao0 8 [ec,bL]:=a8 (H (H k8)) (E x3 (E (J 4079 l8) (E (J 4079 t4) (E (J 4079 q6) (E (J 4079 j9) (E (J 4079 p6) (E (J 4079 z4) (E (J 4079 k3) (E (J 4079 Q5) (E Am (E J1 a4))))))))))) q3b
lemma Gi:Y jv ao8 8:=U (G (F (F c6))) Z7
lemma Ae:Y oq ao8 8:=U (F (I (F c6))) Gi
lemma q3c:a5 ga rr sj dx el 0x7e28618a28a28a2 8 az4 Vz ao8=true:=by decide +kernel
lemma q9S:Z ga ao8 8 az4:=a8 (G (H k8)) (E (J 4094 u0) (E (J 4094 l8) (E (J 4094 t4) (E (J 4094 q6) (E (J 4094 j9) (E (J 4094 p6) (E (J 4094 z4) (E (J 4094 k3) (E (J 4094 Q5) (E Ae a4)))))))))) q3c
lemma q3d:a5 ga rr sj dx ex 0x228618a28a28a2 8 [63,ec,dt,bL] Wa X=true:=by decide +kernel
lemma q9T:Z ga X 8 [63,ec,dt,bL]:=a8 (F (G k8)) (E (a1 u0) (E (a1 l8) (E (a1 t4) (E (a1 q6) (E (a1 j9) (E (a1 p6) (E (a1 z4) (E (a1 k3) (E (a1 Q5) a4))))))))) q3d
lemma q9U:Z ga X 8 az4:=b3 63 (I be2) q9S (b2 (I (I (F c6))) q9T)
lemma q9V:Z ga X 8 [ec,bL]:=b3 dt (G be2) q9R (b2 (H (I (F c6))) q9U)
lemma q9W:Z ga X 8 [bL]:=b3 ec be9 q9Q (b2 (G (I (F c6))) q9V)
lemma q9X:Z ga X 8 []:=b3 bL (H be3) q9P (b2 (G be3) q9W)
lemma q9:a6 ga 8:=a7 (e6 q9X)
lemma Gj:a6 xh 8:=a7 (U (F (H (F c6))) (a1 q9))
lemma Q6:a6 tu 8:=a7 (U (I (H (F c6))) (a1 Gj))
lemma q3e:a5 vn 9932181568 17330898432 ie 2080 2080 6 [] Wb X=true:=by decide +kernel
lemma Gk:a6 vn 6:=h7 (I (G k8)) (E P7 (E Fu a4)) q3e
lemma Gl:Y mm ao9 8:=U (H (H (F c6))) Zw
lemma q3g:a5 en gp gn du fm 0x9249659659a28a38e2 11 [] Wd aq7=true:=by decide +kernel
abbrev bj4:=G (F c6)
lemma q9Y:Z en aq7 11 []:=a8 (H (G k8)) (E (a2 (G (H (F c6))) Gl) (E (a2 (F bj4) Ev) (E (a2 (F bj4) bD) (E (J 3551 q9) (E (J 3551 Q6) (E (a2 (F bj4) As) (E (J 3551 w9) (E (J 3551 u0) (E (J 3551 t4) (E (J 3551 q6) (E (J 3551 Gk) (E (J 3551 Af) a4)))))))))))) q3g
lemma xW:Y jj ao4 9:=U (I bj4) Zm
lemma xX:a6 44711451200 6:=a7 (U (H bj4) (a1 Nx))
lemma Nz:a6 ac6 5:=a7 (U (G bj4) (a1 N3))
lemma q3h:a5 en gp gn du es al0 11 [dv] We ao4=true:=by decide +kernel
lemma q9Z:Z en ao4 11 [dv]:=a8 (G (G k8)) (E Ev (E bD (E (J 3583 q9) (E (J 3583 Q6) (E As (E (J 3583 w9) (E (J 3583 u0) (E (J 3583 t4) (E (J 3583 q6) (E (J 3583 Gk) (E (J 3583 Af) (E xW (E (J 3583 xX) (E (J 3583 Nz) a4)))))))))))))) q3h
lemma qa0:Z en ao4 11 []:=b3 dv (F (F (I c6))) q9Y (b2 (I (F (I c6))) q9Z)
lemma Ag:Y mm ao6 8:=U (H (F (I c6))) Dg
lemma Ah:Y oq ao6 8:=U (G (F (I c6))) Ag
lemma Ai:Y ld ao6 6:=U (F (I (I c6))) J9
lemma q3i:a5 L0 839385299 29625376 dx jt 0x21820 7 [] Wf X=true:=by decide +kernel
lemma bH:a6 L0 7:=h7 (F (F k9)) (E X4 (E Z9 (E bF a4))) q3i
lemma J2:a6 rn 7:=a7 (U (I (I (I c6))) (a1 bH))
lemma Aj:a6 uy 7:=a7 (U (H (I (I c6))) (a1 J2))
lemma bI:Y gb ap9 9:=U (G (I (I c6))) Z3
abbrev bk7:=H (I c6)
lemma x1:Y oz ao7 4:=U (F bk7) Di
lemma q3j:a5 en gp gn du el 0x9a18e39a69248a2 11 [dj] Wg ap9=true:=by decide +kernel
abbrev be6:=I (H (I c6))
lemma qa1:Z en ap9 11 [dj]:=a8 (I (F k9)) (E (a2 be6 Ag) (E (a2 be6 Ah) (E (a2 be6 Aa) (E (a2 be6 Ai) (E (a2 be6 R0) (E (a2 be6 Gv) (E (J 2045 Aj) (E (J 2045 J2) (E bI (E (a2 (H bk7) x1) a4)))))))))) q3j
lemma q3k:a5 en gp gn du fb 0x8e39a69248a2 11 [4032,dj] Wh ao6=true:=by decide +kernel
lemma qa2:Z en ao6 11 [4032,dj]:=a8 (H (F k9)) (E Ag (E Ah (E Aa (E Ai (E R0 (E Gv (E (J 2047 Aj) (E (J 2047 J2) a4)))))))) q3k
lemma qa3:Z en ao6 11 [dj]:=b3 4032 (F bk4) qa1 (b2 (G bk7) qa2)
lemma Gm:Y kw ao5 9:=U (F (G (I c6))) Yw
lemma bJ:Y kw ao3 9:=U (I (G (I c6))) Gm
lemma qa4:Y iy ao3 6:=U (H (G (I c6))) N6
lemma q3l:bd3 0x9668e3921 11 av7 Wi ao3=true:=by decide +kernel
lemma qa5:Z en ao3 11 av7:=a8 (G (F k9)) (E bJ (E qa4 (E Y7 (E P5 (E bG (E Ac a4)))))) q3l
lemma bK:Y fy ao2 8:=U (G (G (I c6))) Er
lemma q3m:bd3 0x8e38a4921 11 as5 Wj ao2=true:=by decide +kernel
lemma qa6:Z en ao2 11 as5:=a8 (F (I k9)) (E Dh (E v9 (E J9 (E bK (E (J 3071 Aj) (E (J 3071 J2) a4)))))) q3m
lemma qa7:Y fy ao5 9:=U (F (F (H c6))) D7
lemma q3n:a5 en gp gn du 2080 2145 11 at8 Wk ao5=true:=by decide +kernel
lemma qa8:Z en ao5 11 at8:=a8 (I (I k9)) (E Gm (E qa7 a4)) q3n
lemma q3o:bd4 34 11 aw7 Wl ao9=true:=by decide +kernel
lemma qa9:Z en ao9 11 aw7:=a8 (H (I k9)) (E Gl a4) q3o
lemma q3p:bd4 34 11 au9 Wm ao8=true:=by decide +kernel
lemma qaa:Z en ao8 11 au9:=a8 (G (I k9)) (E Ae a4) q3p
lemma bM:a6 jj 8:=a7 (U (I (F (H c6))) (a1 Eo))
lemma bN:a6 mu 5:=a7 (U (H (F (H c6))) (a1 j9))
lemma bO:a6 ad6 6:=a7 (U (G (F (H c6))) (a1 q7))
lemma Q7:a6 tx 6:=a7 (U (F (I (H c6))) (a1 bO))
lemma q3q:bd4 33 11 au5 Wn ao0=true:=by decide +kernel
lemma qab:Z en ao0 11 au5:=a8 (F (H k9)) (E Yu a4) q3q
lemma yE:Y jj an9 9:=U (I (I (H c6))) Dy
lemma q3r:bd3 0x8649228a2 11 at3 Wo an9=true:=by decide +kernel
lemma qac:Z en an9 11 at3:=a8 (I (H k9)) (E (J 4091 D5) (E (J 4091 Gj) (E (J 4091 Q6) (E E3 (E Ys (E yE a4)))))) q3r
set_option maxHeartbeats 0 in
lemma q3s:a5 en gp gn du zg zf 11 [63,ec,dt,dv,bL,dr,dj,bR,dp] Wp X=true:=by decide +kernel
lemma qad:Z en X 11 [63,ec,dt,dv,bL,dr,dj,bR,dp]:=a8 (H (H k9)) (E (a1 I8) (E (a1 D5) (E (a1 Gj) (E (a1 Q1) (E (a1 bM) (E (a1 Q6) (E (a1 q9) (E (a1 bN) (E (a1 u0) (E (a1 t4) (E (a1 j9) (E (a1 B5) (E (a1 u3) (E (a1 Q7) (E (a1 Gk) (E (a1 bO) (E (a1 Af) (E (a1 X4) (E (a1 bE) (E (a1 Aj) (E (a1 J2) a4))))))))))))))))))))) q3s
lemma qae:Z en X 11 at3:=b3 ec be9 qac (b2 (H (I (H c6))) qad)
lemma qaf:Z en X 11 au5:=b3 dt (G be2) qab (b2 (G (I (H c6))) qae)
lemma qag:Z en X 11 au9:=b3 63 (I be2) qaa (b2 (F (H (H c6))) qaf)
lemma qah:Z en X 11 aw7:=b3 dv (F bh0) qa9 (b2 (I (H (H c6))) qag)
lemma qai:Z en X 11 at8:=b3 dr (F bh4) qa8 (b2 (H (H (H c6))) qah)
lemma qaj:Z en X 11 as5:=b3 bR (G be0) qa6 (b2 (G bk5) qai)
lemma qak:Z en X 11 av7:=b3 bL (H be3) qa5 (b2 (I bg3) qaj)
lemma qal:Z en X 11 [dj]:=b3 dp (F bg2) qa3 (b2 (H bg3) qak)
lemma qam:Z en X 11 []:=b3 dj (I be0) qa0 (b2 (H bf7) qal)
lemma Q8:a6 en 11:=a7 (e6 qam)
lemma xN:Y vw ao9 6:=U (G (H (H c6))) R3
lemma xO:Y 23622411648 an9 6:=U (F (G (H c6))) xN
lemma xP:Y mq an9 6:=U (I (G (H c6))) xO
abbrev Oh:=f3 a9 eh Wq an9
abbrev yO:=i8 a9 eh er aN gk
abbrev q3D:List d6:=[⟨0,Nat.sub 0x299e2924965 (d5 Oh),Oh⟩]
lemma q3t:q3D.all (yO 14)=true:=by decide +kernel
lemma qan:Z a9 an9 14 an9:=j6 (G (H k9)) (E q9O (E bC (E Yt (E O1 (E (J 4091 Q8) (E xP (E s0 a4))))))) q3t
lemma qao:Y ez ar3 10:=U (H (G (H c6))) Et
lemma qap:Z a9 ar3 14 ar3:=f8 f6 f9 (G (G (H c6))) qao
lemma q3u:a5 sg 1410420753 21496070148 ra 32 32 9 [] Wr ap1=true:=by decide +kernel
lemma qaq:Y sg ap1 9:=c9 (F (G k9)) (E B8 a4) q3u
lemma bP:Y rb ap9 9:=U (F (F (G c6))) qaq
lemma qar:Y kv ap9 9:=U (I (F (G c6))) Z3
lemma qas:Y rl ap9 10:=U (H (F (G c6))) aX
lemma qat:Y mz ao6 11:=U (G (F (G c6))) aW
lemma Gn:Y zd ao6 7:=U (F (I (G c6))) y8
lemma Ak:Y gu ao7 8:=U (I (I (G c6))) P0
lemma xQ:a6 50163878784 6:=a7 (U (H (I (G c6))) (a1 Q7))
lemma xR:a6 771754926 6:=a7 (U (G (I (G c6))) (a1 q7))
abbrev Oi:=f3 a9 eh Ws ap9
abbrev yP:=i8 a9 eh er aN fm
abbrev q3E:List d6:=[⟨0,Nat.sub 0x9e79659a68a3924924 (d5 Oi),Oi⟩]
lemma q3v:q3E.all (yP 14)=true:=by decide +kernel
lemma qau:Z a9 ap9 14 ap9:=j6 (I (G k9)) (E bP (E bI (E (a2 be6 Xe) (E qar (E qas (E (a2 be6 qat) (E (a2 be6 Fr) (E (a2 be6 Gn) (E (J 2045 aC) (E (a2 (H bk7) Ak) (E (J 2045 xQ) (E (J 2045 xR) a4)))))))))))) q3v
lemma q3w:a5 ed ff fg ds 2080 2145 10 [] Wt ao8=true:=by decide +kernel
lemma qav:Z ed ao8 10 []:=a8 (H (G k9)) (E Ae (E Gi a4)) q3w
lemma q3x:bb4 32 10 [63] Wu ap9=true:=by decide +kernel
lemma qaw:Z ed ap9 10 [63]:=a8 (G (G k9)) (E bP a4) q3x
abbrev bh8:=H (G c6)
lemma J3:Y 845 ao7 4:=U (F bh8) u5
lemma J4:Y kb ao7 4:=U (I bh8) Di
lemma Na:Y ir ar3 8:=U (H bh8) Dk
lemma kT:bb5 vz 10 [63,dp] Jp ar3=true:=by decide +kernel
lemma oM:Z ed ar3 10 [63,dp]:=a8 (F (F l3)) (E Na (E (J 3837 I1) (E (J 3837 q9) (E (J 3837 p7) (E (J 3837 j5) (E (a2 (G bh8) Ak) (E (a2 (G bh8) J3) (E (a2 (G bh8) H1) (E (a2 (G bh8) J4) (E (a2 (G bh8) x1) a4)))))))))) kT
abbrev bi5:=G (G c6)
lemma Ck:Y gu ao5 9:=U (F bi5) D7
lemma kU:bb5 wc 10 ba6 Jq ar2=true:=by decide +kernel
lemma oN:Z ed ar2 10 ba6:=a8 (I (F l3)) (E (J 3965 n4) (E (J 3965 I1) (E (J 3965 q9) (E (J 3965 p7) (E (J 3965 j5) (E (a2 (I bi5) Ck) (E (a2 (H bi5) J3) (E (a2 (H bi5) H1) (E (a2 (H bi5) J4) (E (a2 (H bi5) x1) a4)))))))))) kU
lemma kV:bb5 wc 10 ay4 Jr aq0=true:=by decide +kernel
lemma oO:Z ed aq0 10 ay4:=a8 (H (F l3)) (E (J 4029 n4) (E (J 4029 I1) (E (J 4029 q9) (E (J 4029 p7) (E (J 4029 j5) (E (a2 (F bg4) P8) (E (a2 (G bg8) J3) (E (a2 (G bg8) H1) (E (a2 (G bg8) J4) (E (a2 (G bg8) x1) a4)))))))))) kV
lemma T8:Y ni ap4 8:=U (G bi5) Cx
abbrev bf6:=F (F c0)
lemma Nb:Y ir aq9 8:=U (F bf6) T8
lemma kW:bb5 vz 10 ax0 Js aq9=true:=by decide +kernel
lemma oP:Z ed aq9 10 ax0:=a8 (G (F l3)) (E Nb (E (J 3581 I1) (E (J 3581 q9) (E (J 3581 p7) (E (J 3581 j5) (E (a2 (I bf6) Ak) (E (a2 (I bf6) J3) (E (a2 (I bf6) H1) (E (a2 (I bf6) J4) (E (a2 (I bf6) x1) a4)))))))))) kW
lemma kX:bb5 0x965965861861862 10 [63,bL,dr,dq,dj,dp] Jt ao7=true:=by decide +kernel
lemma oQ:Z ed ao7 10 [63,bL,dr,dq,dj,dp]:=a8 (F (I l3)) (E (J 4093 n4) (E (J 4093 I1) (E (J 4093 q9) (E (J 4093 p7) (E (J 4093 j5) (E Ak (E J3 (E H1 (E J4 (E x1 a4)))))))))) kX
lemma oR:Z ed ao7 10 ax0:=b3 dj (H bf6) oP (b2 (G bf6) oQ)
abbrev bj5:=I (F c0)
lemma oS:Z ed ao7 10 ay4:=b3 bL (F bj5) oO (b2 (I bj5) oR)
lemma oT:Z ed ao7 10 ba6:=b3 dr (H bj5) oN (b2 (G bj5) oS)
abbrev bi6:=H (F c0)
lemma oU:Z ed ao7 10 [63,dp]:=b3 dq (F bi6) oM (b2 (I bi6) oT)
lemma oV:Z ed ao7 10 [63]:=b3 dp (H bi6) qaw (b2 (G bi6) oU)
lemma kY:bb1 kt 10 ay5 Ju ap8=true:=by decide +kernel
abbrev bf2:=F (G (F c0))
lemma oW:Z ed ap8 10 ay5:=a8 (I (I l3)) (E (a2 bf2 x3) (E (J 4015 n4) (E (a2 bf2 I3) (E (J 4015 p7) (E (J 4015 j5) (E (a2 bf2 C6) (E (a2 bf2 E0) (E (a2 bf2 J1) (E (a2 bf2 w3) (E (a2 bf2 u6) (E (a2 bf2 e7) (E (a2 bf2 s1) (E (J 4015 j8) (E (J 4015 k3) (E (a2 bf2 D7) a4))))))))))))))) kY
lemma kZ:bb1 kt 10 ay8 Jv ap3=true:=by decide +kernel
lemma oX:Z ed ap3 10 ay8:=a8 (H (I l3)) (E (a2 (F bd9) x3) (E (J 3951 n4) (E (a2 (F bd9) I3) (E (J 3951 p7) (E (J 3951 j5) (E (a2 (F bd9) C6) (E (a2 (F bd9) E0) (E (a2 (F bd9) J1) (E (a2 (F bd9) w3) (E (a2 (F bd9) u6) (E (a2 (F bd9) e7) (E (a2 (F bd9) s1) (E (J 3951 j8) (E (J 3951 k3) (E (a2 (F bd9) D7) a4))))))))))))))) kZ
lemma lA:bb1 ai2 10 ax7 Jw ar5=true:=by decide +kernel
lemma oY:Z ed ar5 10 ax7:=a8 (G (I l3)) (E (a2 (G bd9) x3) (E (J 3823 n4) (E (a2 (G bd9) I3) (E (J 3823 p7) (E (J 3823 j5) (E (a2 (G bd9) C6) (E (a2 (G bd9) E0) (E (a2 (G bd9) J1) (E (a2 (G bd9) w3) (E (a2 (G bd9) u6) (E (a2 (G bd9) e7) (E (a2 (G bd9) s1) (E (J 3823 j8) (E (J 3823 k3) (E (a2 (F (G (H b5))) H6) a4))))))))))))))) lA
lemma Cl:Y ym ao4 7:=U (I (G (F c0))) V2
lemma M5:Y jv ao4 7:=U (H (G (F c0))) Cl
lemma lB:bb1 ai0 10 aw2 Jx aq3=true:=by decide +kernel
lemma oZ:Z ed aq3 10 aw2:=a8 (F (H l3)) (E (a2 bf0 x3) (E (J 3567 n4) (E (a2 bf0 I3) (E (J 3567 p7) (E (J 3567 j5) (E (a2 bf0 C6) (E (a2 bf0 E0) (E (a2 bf0 J1) (E (a2 bf0 w3) (E (a2 bf0 u6) (E (a2 bf0 e7) (E (a2 bf0 s1) (E (J 3567 j8) (E (J 3567 k3) (E (a2 (F bh5) M5) a4))))))))))))))) lB
lemma lC:bb1 kt 10 [63,4032,bL,dr,dq,dj] Jy ao0=true:=by decide +kernel
lemma pA:Z ed ao0 10 [63,4032,bL,dr,dq,dj]:=a8 (I (H l3)) (E x3 (E (J 4079 n4) (E I3 (E (J 4079 p7) (E (J 4079 j5) (E C6 (E E0 (E J1 (E w3 (E u6 (E e7 (E s1 (E (J 4079 j8) (E (J 4079 k3) (E D7 a4))))))))))))))) lC
lemma pB:Z ed ao0 10 aw2:=b3 dj (F bi9) oZ (b2 (G (G (F c0))) pA)
lemma pC:Z ed ao0 10 ax7:=b3 dq (H bi9) oY (b2 (F (F (I c0))) pB)
lemma pD:Z ed ao0 10 ay8:=b3 dr (F bk2) oX (b2 (I (F (I c0))) pC)
lemma pE:Z ed ao0 10 ay5:=b3 bL (H bh5) oW (b2 (H (F (I c0))) pD)
lemma F8:Y ri an9 7:=U (G (F (I c0))) Xk
abbrev bg6:=I (I c0)
lemma y3:a6 li 8:=a7 (U (F bg6) (a1 Ee))
lemma F9:Y ug an9 4:=U (I bg6) Ap
lemma G0:Y zi an9 4:=U (H bg6) N8
lemma lD:bb1 ah8 10 at4 Jz as3=true:=by decide +kernel
lemma pF:Z ed as3 10 at4:=a8 (H (H l3)) (E (a2 (G bg6) E3) (E (J 3963 r9) (E (a2 (G bg6) F8) (E (J 3963 y3) (E (J 3963 j5) (E (a2 (G bg6) D3) (E (a2 (G bg6) F9) (E (a2 (G bg6) G0) (E (a2 (G bg6) B2) (E (a2 (G bg6) B9) (E (J 3963 l8) (E (J 3963 j8) (E (J 3963 k3) (E (a2 (H bj3) Ck) (E (a2 (H bj3) Dm) a4))))))))))))))) lD
lemma lE:bc4 sn 10 ax6 Ka aq1=true:=by decide +kernel
lemma pG:Z ed aq1 10 ax6:=a8 (G (H l3)) (E (a2 be1 E3) (E (J 4027 r9) (E (a2 be1 F8) (E (J 4027 y3) (E (J 4027 j5) (E (a2 be1 D3) (E (a2 be1 F9) (E (a2 be1 G0) (E (a2 be1 B2) (E (a2 be1 B9) (E (J 4027 l8) (E (J 4027 j8) (E (J 4027 k3) (E (a2 (G bj2) P8) a4)))))))))))))) lE
lemma lF:bc4 al4 10 aw1 Kb ar4=true:=by decide +kernel
abbrev bg7:=H (I c0)
lemma pH:Z ed ar4 10 aw1:=a8 (F (G l3)) (E (a2 (F bg7) E3) (E (J 3835 r9) (E (a2 (F bg7) F8) (E (J 3835 y3) (E (J 3835 j5) (E (a2 (F bg7) D3) (E (a2 (F bg7) F9) (E (a2 (F bg7) G0) (E (a2 (F bg7) B2) (E (a2 (F bg7) B9) (E (J 3835 l8) (E (J 3835 j8) (E (J 3835 k3) (E (a2 (F bj9) H6) a4)))))))))))))) lF
lemma lG:bc4 al2 10 au7 Kc ap6=true:=by decide +kernel
lemma pI:Z ed ap6 10 au7:=a8 (I (G l3)) (E (a2 (H be7) E3) (E (J 3579 r9) (E (a2 (H be7) F8) (E (J 3579 y3) (E (J 3579 j5) (E (a2 (H be7) D3) (E (a2 (H be7) F9) (E (a2 (H be7) G0) (E (a2 (H be7) B2) (E (a2 (H be7) B9) (E (J 3579 l8) (E (J 3579 j8) (E (J 3579 k3) (E (a2 (I be7) M5) a4)))))))))))))) lG
lemma yB:Y gu an9 9:=U (I bg7) Gm
lemma lH:bc4 sn 10 [63,4032,dt,bL,dr,dq,dj] Kd an9=true:=by decide +kernel
lemma pJ:Z ed an9 10 [63,4032,dt,bL,dr,dq,dj]:=a8 (H (G l3)) (E E3 (E (J 4091 r9) (E F8 (E (J 4091 y3) (E (J 4091 j5) (E D3 (E F9 (E G0 (E B2 (E B9 (E (J 4091 l8) (E (J 4091 j8) (E (J 4091 k3) (E yB a4)))))))))))))) lH
lemma pK:Z ed an9 10 au7:=b3 dj (H bh9) pI (b2 (H bg7) pJ)
lemma pL:Z ed an9 10 aw1:=b3 dq (F bg5) pH (b2 (G bg7) pK)
lemma pM:Z ed an9 10 ax6:=b3 bL (F bh9) pG (b2 (F (G (I c0))) pL)
lemma pN:Z ed an9 10 at4:=b3 dr (I (G (I c0))) pF (b2 (H (G (I c0))) pM)
lemma lI:bb4 33 10 ax4 Ke ao6=true:=by decide +kernel
lemma pO:Z ed ao6 10 ax4:=a8 (G (G l3)) (E Ah a4) lI
lemma lJ:bb4 33 10 av9 Kf ap2=true:=by decide +kernel
lemma pP:Z ed ap2 10 av9:=a8 (F (F l4)) (E H6 a4) lJ
lemma lK:bb4 32 10 au6 Kg ao5=true:=by decide +kernel
lemma pQ:Z ed ao5 10 au6:=a8 (I (F l4)) (E Ck a4) lK
lemma lL:bb4 32 10 at9 Kh ao3=true:=by decide +kernel
lemma pR:Z ed ao3 10 at9:=a8 (H (F l4)) (E P8 a4) lL
lemma Nc:a6 158118 5:=a7 (U (G (G (I c0))) (a1 G7))
lemma lM:a5 ed ff fg ds fj an0 10 as8 Ki ao4=true:=by decide +kernel
lemma pS:Z ed ao4 10 as8:=a8 (G (F l4)) (E (J 3583 k3) (E (J 3583 r9) (E (J 3583 q9) (E (J 3583 j5) (E (J 3583 n4) (E (J 3583 p6) (E (J 3583 t1) (E (J 3583 j8) (E (J 3583 Nc) (E (J 3583 Ft) (E (J 3583 p7) (E (J 3583 y3) (E M5 a4))))))))))))) lM
lemma Ns:a6 ae3 4:=a7 (U (F (F (H c0))) (a1 P1))
lemma xM:a6 184595136 4:=a7 (U (I (F (H c0))) (a1 Ns))
set_option maxHeartbeats 0 in
lemma lN:a5 ed ff fg ds fj am9 10 [63,4032,ec,dt,bL,dr,dq,dj,dp] Kj X=true:=by decide +kernel
lemma pT:Z ed X 10 [63,4032,ec,dt,bL,dr,dq,dj,dp]:=a8 (F (I l4)) (E (a1 k3) (E (a1 r9) (E (a1 q9) (E (a1 j5) (E (a1 n4) (E (a1 p6) (E (a1 t1) (E (a1 j8) (E (a1 Nc) (E (a1 Ft) (E (a1 p7) (E (a1 y3) (E (a1 xM) a4))))))))))))) lN
lemma pU:Z ed X 10 as8:=b3 dj (I be0) pS (b2 (H (F (H c0))) pT)
lemma pV:Z ed X 10 at9:=b3 bL (H be3) pR (b2 (G (F (H c0))) pU)
lemma pW:Z ed X 10 au6:=b3 dr (F bh4) pQ (b2 (F (I (H c0))) pV)
lemma pX:Z ed X 10 av9:=b3 dq (H be0) pP (b2 (I (I (H c0))) pW)
lemma pY:Z ed X 10 ax4:=b3 dp (F bg2) pO (b2 (H (I (H c0))) pX)
lemma pZ:Z ed X 10 at4:=b3 ec be9 pN (b2 (G (I (H c0))) pY)
lemma qA:Z ed X 10 ay5:=b3 dt (G be2) pE (b2 (F (H (H c0))) pZ)
lemma qB:Z ed X 10 [63]:=b3 4032 (G bh7) oV (b2 (I (H (H c0))) qA)
lemma qC:Z ed X 10 []:=b3 63 (I be2) qav (b2 (H (H (H c0))) qB)
lemma G1:a6 ed 10:=a7 (e6 qC)
lemma lO:bc1 33 10 [] Kk aq9=true:=by decide +kernel
lemma qD:Z fd aq9 10 []:=a8 (I (I l4)) (E Nb a4) lO
lemma qE:Z fd ap9 10 [dj]:=t9 [dj] (a2 be6 aM)
lemma qF:Z fd aq0 10 av7:=t9 av7 (a2 (F bg4) Fz)
lemma lP:bd0 32 9 [] Kl ar3=true:=by decide +kernel
lemma qG:Y fc ar3 9:=c9 (H (I l4)) (E Na a4) lP
lemma lQ:bc1 32 10 as5 Km ar3=true:=by decide +kernel
lemma qH:Z fd ar3 10 as5:=a8 (G (I l4)) (E qG a4) lQ
lemma lR:a5 jx wz ud eg gh 0x218238a3 8 [] Kn aq0=true:=by decide +kernel
lemma qI:Z jx aq0 8 []:=a8 (F (H l4)) (E (a2 (G bg8) x1) (E (J 4029 t4) (E (J 4029 P1) (E (a2 (F bg4) P5) (E (a2 (F bg4) aR) a4))))) lR
lemma lS:a5 jx wz ud eg jt 0x23863 8 [bL] Ko ap9=true:=by decide +kernel
lemma qJ:Z jx ap9 8 [bL]:=a8 (I (H l4)) (E (a2 (H bk7) x1) (E (a2 be6 Ai) (E (J 2045 P1) a4))) lS
lemma lT:a5 jx wz ud eg fq 0x8638a3 8 ba7 Kp ao7=true:=by decide +kernel
lemma qK:Z jx ao7 8 ba7:=a8 (H (H l4)) (E x1 (E (J 4093 t4) (E (J 4093 P1) (E (J 4093 Oa) a4)))) lT
lemma qL:Z jx ao7 8 [bL]:=b3 dp (H bi6) qJ (b2 (I bg2) qK)
lemma qM:Z jx ao7 8 []:=b3 bL (F bj5) qI (b2 (G be3) qL)
lemma Nd:Y jx ao7 8:=e6 qM
lemma T9:Y lf ao7 8:=U (G (H (H c0))) Nd
set_option maxHeartbeats 0 in
lemma lU:a5 fd ku lj ee gk 0x24925961861 10 as4 Kq ao7=true:=by decide +kernel
lemma qN:Z fd ao7 10 as4:=a8 (G (H l4)) (E (J 4093 y3) (E T9 (E (J 4093 C9) (E J4 (E J3 (E (J 4093 U5) (E (J 4093 u0) a4))))))) lU
lemma qO:Z fd ao7 10 as5:=b3 dq (F bi6) qH (b2 (F bg3) qN)
lemma qP:Z fd ao7 10 av7:=b3 bL (F bj5) qF (b2 (I bg3) qO)
lemma qQ:Z fd ao7 10 [dj]:=b3 dp (H bi6) qE (b2 (H bg3) qP)
lemma qR:Z fd ao7 10 []:=b3 dj (H bf6) qD (b2 (H bf7) qQ)
lemma Cm:Y fd ao7 10:=e6 qR
abbrev bk8:=G (H c0)
lemma Nf:Y ac2 ao7 10:=U (F bk8) Cm
lemma xU:Y kp aq9 8:=U (I bk8) T8
lemma xV:Y sq aq9 8:=U (H bk8) T8
abbrev Jg:=f3 a9 eh Kr aq9
abbrev kJ:=i8 a9 eh er aN el
abbrev oG:List d6:=[⟨0,Nat.sub 0x9639659e28e3924 (d5 Jg),Jg⟩]
lemma lV:oG.all (kJ 14)=true:=by decide +kernel
lemma qS:Z a9 aq9 14 aq9:=j6 (F (G l4)) (E (a2 (I bf6) Fs) (E (a2 (G bk8) X1) (E (J 3581 G1) (E (a2 (I bf6) Nf) (E (J 3581 Q8) (E (a2 (G bk8) Fn) (E (a2 (I bf6) T9) (E xU (E (a2 (I bf6) Cm) (E xV a4)))))))))) lV
lemma qT:Z a9 ar0 14 ar0:=f8 f6 f9 (F (F (G c0))) (a2 (H bg9) H9)
lemma qU:Z a9 aq0 14 aq0:=f8 f6 f9 (I (F (G c0))) Gh
lemma qV:Y ez ar2 10:=U (H (F (G c0))) Gh
lemma qW:Z a9 ar2 14 ar2:=f8 f6 f9 (G (F (G c0))) qV
lemma qX:Y 66572251070 ao7 10:=U (F (I (G c0))) aD
lemma Ng:a6 ad1 10:=a7 (U (I (I (G c0))) (a1 G1))
lemma qY:Y ji ao7 8:=U (H (I (G c0))) T9
lemma Nh:Y ac5 ao7 8:=U (G (I (G c0))) Nd
lemma qZ:Y lu ao7 8:=U (F (H (G c0))) Nh
lemma xE:Y ul ao7 4:=U (I (H (G c0))) U9
lemma xF:Y 1365 ao7 4:=U (H (H (G c0))) u5
lemma xG:Y 1430 ao7 4:=U (G (H (G c0))) u5
abbrev Jh:=f3 a9 eh Ks ao7
abbrev kK:=i8 a9 eh er aN ij
abbrev Ch:List d6:=[⟨0,Nat.sub vy (d5 Jh),Jh⟩]
abbrev M3:=Ch.flatMap (fun s=>i7 a9 aN ij 13 (true,s))
abbrev M1:=A7 a9 eh er aN ij 13
set_option maxHeartbeats 0 in
lemma iX:(M3.take 3).all (M1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iY:((M3.drop 3).take 6).all (M1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iZ:((M3.drop 9).take 3).all (M1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jA:(M3.drop 12).all (M1)=true:=by decide +kernel
lemma kD:M3.all (M1)=true:=u4 iX (j0 iY (j0 iZ jA))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lW:Ch.all (kK 14)=true:=K4 a9 eh er aN ij 11 Ch (by decide +kernel) kD
lemma rA:Z a9 ao7 14 ao7:=j6 (I (G l4)) (E V6 (E Fs (E qX (E (J 4093 G1) (E (J 4093 Ng) (E Nf (E (J 4093 Q8) (E K0 (E (J 4093 Du) (E (J 4093 Yi) (E (J 4093 I8) (E (J 4093 Q1) (E T9 (E (J 4093 C4) (E qY (E qZ (E Nh (E Cm (E (J 4093 J2) (E (J 4093 Y6) (E (J 4093 z4) (E (J 4093 Q7) (E xE (E O0 (E xF (E xG (E (J 4093 V1) (E (J 4093 U5) (E (J 4093 t4) (E (J 4093 Nz) a4)))))))))))))))))))))))))))))) lW
lemma rB:Y 494143325 (B 3838) 10:=U (F (G (G c0))) Yo
lemma rC:Z a9 (B 3838) 14 (B 3838):=f8 f6 f9 (I (G (G c0))) rB
lemma rD:Z a9 ar1 14 ar1:=f8 f6 f9 (H (G (G c0))) Ax
lemma Ni:Y ko aq7 10:=U (G (G (G c0))) Fm
lemma rE:Y fe ar7 10:=U (F (F (F d4))) Ni
lemma rF:Z a9 ar7 14 ar7:=f8 f6 f9 (I (F (F d4))) rE
lemma rG:Z a9 aq4 14 aq4:=f8 f6 f9 (H (F (F d4))) (a2 (G bg4) H9)
lemma rH:Y ez (B 4030) 10:=U (G (F (F d4))) bB
lemma rI:Z a9 (B 4030) 14 (B 4030):=f8 f6 f9 (F (I (F d4))) rH
lemma rJ:Z a9 as2 14 as2:=f8 f6 f9 (I (I (F d4))) (a2 (H (I (F d4))) Q4)
lemma rK:Y yj ao8 8:=U (G (I (F d4))) W2
lemma rL:Y ym ao8 8:=U (F (H (F d4))) Gi
lemma rM:Y o0 ao8 9:=U (I (H (F d4))) Fe
abbrev Ji:=f3 a9 eh Kt ao8
abbrev kL:=i8 a9 eh er aN fa
abbrev oH:List d6:=[⟨0,Nat.sub 0x299e7924925965965 (d5 Ji),Ji⟩]
lemma lX:oH.all (kL 14)=true:=by decide +kernel
lemma rN:Z a9 ao8 14 ao8:=j6 (H (G l4)) (E Ae (E rK (E rL (E Ed (E W7 (E Y4 (E rM (E Fe (E Aw (E cN (E Ei a4))))))))))) lX
lemma rO:Y gz ar6 10:=U (H (H (F d4))) Ax
lemma rP:Z a9 ar6 14 ar6:=f8 f6 f9 (G (H (F d4))) rO
lemma rQ:Z a9 ar8 14 ar8:=f8 f6 f9 (F (G (F d4))) Zg
lemma rR:Z a9 aq7 14 aq7:=f8 f6 f9 (I (G (F d4))) Ni
lemma rS:Z a9 ap5 14 ap5:=f8 f6 f9 (H (G (F d4))) (a2 (G bg0) H9)
lemma rT:Y vp as1 10:=U (G (G (F d4))) Gy
lemma rU:Z a9 as1 14 as1:=f8 f6 f9 (F (F (I d4))) rT
lemma rV:Z a9 as0 14 as0:=f8 f6 f9 (I (F (I d4))) (a2 (H bk0) Q4)
lemma Nj:Y rt ao9 9:=U (H (F (I d4))) Xd
lemma rW:Y vb ao9 9:=U (G (F (I d4))) Nj
lemma lY:a5 ah1 1785882 14721060 wn fh 0x8e39248a0 9 [] Ku an9=true:=by decide +kernel
lemma Nl:Y ah1 an9 9:=c9 (G (G l4)) (E Ec (E S0 (E Nk (E V9 (E (J 4091 p5) (E (J 4091 Xa) a4)))))) lY
lemma rX:Y 257982 an9 9:=U (F (I (I d4))) Nl
lemma rY:Y ag5 an9 4:=U (I (I (I d4))) s0
lemma lZ:a5 am5 217555 11300 0x3ffffffffffff gk yy 9 [] Kv an9=true:=by decide +kernel
lemma Cn:Y am5 an9 9:=c9 (F (F l5)) (E bC (E F8 (E Zo (E F9 (E G0 (E B2 (E rY a4))))))) lZ
lemma mA:a5 262143 217563 44580 an3 2080 2080 10 [] Kw an9=true:=by decide +kernel
lemma rZ:Y 262143 an9 10:=c9 (I (F l5)) (E rX (E Cn a4)) mA
lemma sB:Y 22906492245 ao3 10:=U (H (I (I d4))) rZ
lemma mB:bb2 32 11 [] Kx ao3=true:=by decide +kernel
lemma sC:Z ew ao3 11 []:=a8 (H (F l5)) (E sB a4) mB
lemma mC:bb6 34 10 [] Ky aq5=true:=by decide +kernel
lemma sD:Z gg aq5 10 []:=a8 (G (F l5)) (E Xs a4) mC
lemma sE:Y ag3 ap7 7:=U (G (I (I d4))) Dl
lemma mD:bb6 34 10 [dt] Kz ap7=true:=by decide +kernel
lemma sF:Z gg ap7 10 [dt]:=a8 (F (I l5)) (E sE a4) mD
lemma mE:bb6 33 10 ax9 La ap1=true:=by decide +kernel
lemma sG:Z gg ap1 10 ax9:=a8 (I (I l5)) (E B8 a4) mE
lemma sH:Y fz ap5 8:=U (F (H (I d4))) T8
lemma mF:bb6 33 10 az3 Lb ap5=true:=by decide +kernel
lemma sI:Z gg ap5 10 az3:=a8 (H (I l5)) (E sH a4) mF
lemma sJ:Y ag3 aq4 7:=U (I (H (I d4))) Dl
lemma mG:bb6 34 10 ay1 Lc aq4=true:=by decide +kernel
lemma sK:Z gg aq4 10 ay1:=a8 (G (I l5)) (E sJ a4) mG
lemma mH:a5 gg my lx ei fq 0x862862 10 [63,ec,eb,dt,dv] Ld ao2=true:=by decide +kernel
lemma sL:Z gg ao2 10 [63,ec,eb,dt,dv]:=a8 (F (H l5)) (E (J 3071 q8) (E Er (E Z4 (E P0 a4)))) mH
lemma sM:Z gg ao2 10 ay1:=b3 63 (I bi1) sK (b2 (H (H (I d4))) sL)
lemma sN:Z gg ao2 10 az3:=b3 dv (G bi1) sI (b2 (G (H (I d4))) sM)
abbrev bk9:=G (I d4)
lemma sO:Z gg ao2 10 ax9:=b3 eb (G bi4) sG (b2 (F bk9) sN)
lemma sP:Z gg ao2 10 [dt]:=b3 ec (I bi2) sF (b2 (I bk9) sO)
lemma sQ:Z gg ao2 10 []:=b3 dt (I bi8) sD (b2 (H bk9) sP)
lemma sR:Y gg ao2 10:=e6 sQ
lemma mI:bc6 2081 11 [bL] Le ao2=true:=by decide +kernel
lemma sS:Z ew ao2 11 [bL]:=a8 (I (H l5)) (E Yn (E sR a4)) mI
lemma Nm:Y ae1 ap2 9:=U (G bk9) Nl
lemma sT:Y 357913941 ap2 9:=U (F (F (H d4))) Cn
lemma mJ:bc6 2145 11 ax2 Lf ap2=true:=by decide +kernel
lemma sU:Z ew ap2 11 ax2:=a8 (H (H l5)) (E Nm (E sT a4)) mJ
lemma mK:bc6 2146 11 av8 Lg ao5=true:=by decide +kernel
lemma sV:Z ew ao5 11 av8:=a8 (G (H l5)) (E W3 (E Dn a4)) mK
lemma xS:Y 24702186967 ao9 10:=U (I (F (H d4))) P9
lemma mL:a5 ew iu ia ef fq 0x9608e3 11 ay2 Lh ao9=true:=by decide +kernel
lemma sW:Z ew ao9 11 ay2:=a8 (F (G l5)) (E Dc (E V2 (E xS (E (J 4063 Z5) a4)))) mL
lemma mM:bb2 34 11 aw4 Li ao8=true:=by decide +kernel
lemma sX:Z ew ao8 11 aw4:=a8 (I (G l5)) (E W7 a4) mM
lemma mN:a5 uq 370758099 21242884 fl 32 32 10 [] Lj ao7=true:=by decide +kernel
lemma sY:Y uq ao7 10:=c9 (H (G l5)) (E V6 a4) mN
lemma mO:bb2 32 11 av3 Lk ao7=true:=by decide +kernel
lemma sZ:Z ew ao7 11 av3:=a8 (G (G l5)) (E sY a4) mO
lemma Nn:a6 ac8 8:=a7 (U (H (F (H d4))) (a1 bA))
lemma tA:a6 ty 8:=a7 (U (G (F (H d4))) (a1 Nn))
lemma mP:a5 ro 604131649 16779300 lk 32 32 7 [] Ll ao0=true:=by decide +kernel
lemma tB:Y ro ao0 7:=c9 (F (F l6)) (E E1 a4) mP
lemma mQ:a5 iq oi rc fl 2080 2145 9 [] Lm ao0=true:=by decide +kernel
lemma tC:Z iq ao0 9 []:=a8 (I (F l6)) (E tB (E X2 a4)) mQ
lemma mR:a5 iq oi rc fl 32 31 9 [dt] Ln ao7=true:=by decide +kernel
lemma tD:Z iq ao7 9 [dt]:=a8 (H (F l6)) (E V6 a4) mR
lemma v8:a6 sy 5:=a7 (U (F (I (H d4))) (a1 u3))
lemma U0:a6 ro 6:=a7 (U (I (I (H d4))) (a1 O6))
lemma mS:bd5 0x208a28a38e38e38e3 9 aw3 Lo ao2=true:=by decide +kernel
lemma tE:Z iq ao2 9 aw3:=a8 (G (F l6)) (E (J 3071 t1) (E (J 3071 j9) (E (J 3071 p6) (E (J 3071 u3) (E (J 3071 I9) (E (J 3071 B5) (E (J 3071 v8) (E (J 3071 U0) (E (J 3071 O4) (E (J 3071 D2) (E bK a4))))))))))) mS
lemma mT:bd5 0x1f8a28a38e38e38e3 9 az1 Lp an9=true:=by decide +kernel
lemma tF:Z iq an9 9 az1:=a8 (F (I l6)) (E (J 4091 t1) (E (J 4091 j9) (E (J 4091 p6) (E (J 4091 u3) (E (J 4091 I9) (E (J 4091 B5) (E (J 4091 v8) (E (J 4091 U0) (E (J 4091 O4) (E (J 4091 D2) (E Cn a4))))))))))) mT
lemma mU:bd5 0x218a28a38e38e38e3 9 ax8 Lq ao6=true:=by decide +kernel
lemma tG:Z iq ao6 9 ax8:=a8 (I (I l6)) (E (J 2047 t1) (E (J 2047 j9) (E (J 2047 p6) (E (J 2047 u3) (E (J 2047 I9) (E (J 2047 B5) (E (J 2047 v8) (E (J 2047 U0) (E (J 2047 O4) (E (J 2047 D2) (E Gn a4))))))))))) mU
lemma mV:a5 iq oi rc fl el 0x8a28a38e38e38e3 9 [4032,ec,dt,bR,dp] Lr X=true:=by decide +kernel
lemma tH:Z iq X 9 [4032,ec,dt,bR,dp]:=a8 (H (I l6)) (E (a1 t1) (E (a1 j9) (E (a1 p6) (E (a1 u3) (E (a1 I9) (E (a1 B5) (E (a1 v8) (E (a1 U0) (E (a1 O4) (E (a1 D2) a4)))))))))) mV
lemma tI:Z iq X 9 ax8:=b3 dp (F bg2) tG (b2 (H (I (H d4))) tH)
lemma tJ:Z iq X 9 az1:=b3 ec be9 tF (b2 (G (I (H d4))) tI)
lemma tK:Z iq X 9 aw3:=b3 bR (G be0) tE (b2 (F (H (H d4))) tJ)
lemma tL:Z iq X 9 [dt]:=b3 4032 (G bh7) tD (b2 (I (H (H d4))) tK)
lemma tM:Z iq X 9 []:=b3 dt (G be2) tC (b2 (H bk9) tL)
lemma tN:a6 iq 9:=a7 (e6 tM)
lemma No:a6 uq 9:=a7 (U (H (H (H d4))) (a1 tN))
lemma Np:a6 ad8 9:=a7 (U (G (H (H d4))) (a1 No))
lemma tO:a6 7633661952 5:=a7 (U (F (G (H d4))) (a1 bN))
lemma mW:bb2 34 11 au0 Ls ao0=true:=by decide +kernel
lemma tP:Z ew ao0 11 au0:=a8 (G (I l6)) (E W8 a4) mW
lemma tQ:Y 25088062912 ao1 10:=U (I (G (H d4))) Fp
lemma mX:bb2 32 11 at0 Lt ao1=true:=by decide +kernel
lemma tR:Z ew ao1 11 at0:=a8 (F (H l6)) (E tQ a4) mX
lemma mY:bb2 34 11 as7 Lu an9=true:=by decide +kernel
lemma tS:Z ew an9 11 as7:=a8 (I (H l6)) (E Yj a4) mY
lemma G2:a6 sf 8:=a7 (U (H (G (H d4))) (a1 tA))
set_option maxHeartbeats 0 in
lemma mZ:a5 ew iu ia ef el 0x8629659618a28e5 11 [63,4032,ec,eb,dt,dv,bL,dr,dq,bR] Lv X=true:=by decide +kernel
lemma tT:Z ew X 11 [63,4032,ec,eb,dt,dv,bL,dr,dq,bR]:=a8 (H (H l6)) (E (a1 u3) (E (a1 q8) (E (a1 C4) (E (a1 G2) (E (a1 Np) (E (a1 v8) (E (a1 tO) (E (a1 D9) (E (a1 Zj) (E (a1 No) a4)))))))))) mZ
lemma tU:Z ew X 11 as7:=b3 ec be9 tS (b2 (G (G (H d4))) tT)
lemma tV:Z ew X 11 at0:=b3 eb (I bf3) tR (b2 (F (F (G d4))) tU)
lemma tW:Z ew X 11 au0:=b3 dt (G be2) tP (b2 (I (F (G d4))) tV)
lemma tX:Z ew X 11 av3:=b3 4032 (G bh7) sZ (b2 (H (F (G d4))) tW)
lemma tY:Z ew X 11 aw4:=b3 63 (I be2) sX (b2 (G (F (G d4))) tX)
lemma tZ:Z ew X 11 ay2:=b3 dv (F bh0) sW (b2 (F (I (G d4))) tY)
lemma uA:Z ew X 11 av8:=b3 dr (F bh4) sV (b2 (I (I (G d4))) tZ)
lemma uB:Z ew X 11 ax2:=b3 dq (H be0) sU (b2 (F bk6) uA)
lemma uC:Z ew X 11 [bL]:=b3 bR (G be0) sS (b2 (F bh3) uB)
lemma uD:Z ew X 11 []:=b3 bL (H be3) sC (b2 (G be3) uC)
lemma Nq:a6 ew 11:=a7 (e6 uD)
lemma uE:Y tj ao9 6:=U (H (I (G d4))) Au
lemma uF:Y vk ao9 6:=U (G (I (G d4))) B6
abbrev Jj:=f3 a9 eh Lw ao9
abbrev kM:=i8 a9 eh er aN fa
abbrev oI:List d6:=[⟨0,Nat.sub 0x279e78a3924924925 (d5 Jj),Jj⟩]
set_option maxHeartbeats 0 in
lemma nA:oI.all (kM 14)=true:=by decide +kernel
lemma uG:Z a9 ao9 14 ao9:=j6 (G (H l6)) (E Gl (E rW (E Nj (E Db (E aE (E X0 (E (J 4063 X9) (E (J 4063 Nq) (E uE (E uF (E Au a4))))))))))) nA
lemma Nr:Y af1 ap2 8:=U (F (H (G d4))) Dg
lemma uH:Y yj ap2 8:=U (I (H (G d4))) H6
lemma uI:Y jc ap2 9:=U (H (H (G d4))) Eu
lemma uJ:Y oc ap2 6:=U (G (H (G d4))) Dd
abbrev Jk:=f3 a9 eh Lx ap2
abbrev kN:=i8 a9 eh er aN fb
abbrev oJ:List d6:=[⟨0,Nat.sub 0x9a7924925965 (d5 Jk),Jk⟩]
lemma nB:oJ.all (kN 14)=true:=by decide +kernel
lemma uK:Z a9 ap2 14 ap2:=j6 (F (G l6)) (E Nr (E uH (E H6 (E Nm (E uI (E V0 (E uJ (E (J 3839 C0) a4)))))))) nB
lemma uL:Y 937390135 ao6 10:=U (F (G (G d4))) P9
lemma nC:bd6 33 10 [] Ly ar0=true:=by decide +kernel
lemma uM:Z ii ar0 10 []:=a8 (I (G l6)) (E Xm a4) nC
lemma nD:a5 aj9 ak3 yp wn 2080 2080 8 [] Lz an9=true:=by decide +kernel
lemma uN:Y aj9 an9 8:=c9 (H (G l6)) (E Yx (E V3 a4)) nD
lemma uO:Y 33294124992 ao9 8:=U (I (G (G d4))) uN
lemma nE:a5 ii nz nv ea fq 0x8628e3 10 [4032] Ma ap5=true:=by decide +kernel
lemma uQ:Z ii ap5 10 [4032]:=a8 (G (G l6)) (E (a2 (H bg0) Cz) (E (a2 (G bg0) J9) (E (a2 (G bg0) Z4) (E (a2 (H bg0) uO) a4)))) nE
lemma nF:bd6 34 10 ba8 Mb ap7=true:=by decide +kernel
lemma uR:Z ii ap7 10 ba8:=a8 (F (F l7)) (E dD a4) nF
lemma nG:bd6 33 10 ay9 Mc ap1=true:=by decide +kernel
lemma uS:Z ii ap1 10 ay9:=a8 (I (F l7)) (E Cy a4) nG
set_option maxHeartbeats 0 in
lemma nH:a5 ii nz nv ea fb 0x9639259628a3 10 [4032,ec,eb,dv] Md ao2=true:=by decide +kernel
lemma uT:Z ii ao2 10 [4032,ec,eb,dv]:=a8 (H (F l7)) (E cU (E (J 3071 O2) (E Z4 (E N7 (E Df (E (J 3071 B4) (E (J 3071 P3) (E (J 3071 Ns) a4)))))))) nH
lemma uU:Z ii ao2 10 ay9:=b3 eb (G bi4) uS (b2 (H (G (G d4))) uT)
lemma uV:Z ii ao2 10 ba8:=b3 ec (I bi2) uR (b2 (G (G (G d4))) uU)
lemma uW:Z ii ao2 10 [4032]:=b3 dv (G bi1) uQ (b2 (h5 (F (F f4))) uV)
lemma uX:Z ii ao2 10 []:=b3 4032 (G bi8) uM (b2 (F bj8) uW)
lemma uY:Y ii ao2 10:=e6 uX
lemma uZ:Y 12516335 ao6 10:=U (h6 (F (F f4))) uY
lemma vA:a6 47982840576 5:=a7 (U (h5 (I (F f4))) (a1 V1))
lemma vB:Y vc ao6 6:=U (h6 (I (F f4))) R6
lemma xB:Y 5452595520 ao9 4:=U (h5 (H (F f4))) U9
lemma xC:Y 24966 ao8 4:=U (h6 (H (F f4))) xB
lemma xD:Y 45801799680 ao6 4:=U (h5 (G (F f4))) xC
abbrev Jl:=f3 a9 eh Me ao6
abbrev kO:=i8 a9 eh er aN fk
abbrev Ci:List d6:=[⟨0,Nat.sub wu (d5 Jl),Jl⟩]
abbrev B0:=Ci.flatMap (fun s=>i7 a9 aN fk 13 (true,s))
abbrev M2:=A7 a9 eh er aN fk 13
abbrev L8:=A7 a9 eh er aN fk 12
set_option maxHeartbeats 0 in
lemma jB:(B0.take 3).all (M2)=true:=by decide +kernel
abbrev L7:=((B0.drop 3).take 1).flatMap (i7 a9 aN fk 12)
set_option maxHeartbeats 0 in
lemma fZ:(L7.take 4).all (L8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gA:((L7.drop 4).take 1).all (L8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gB:((L7.drop 5).take 4).all (L8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gC:(L7.drop 9).all (L8)=true:=by decide +kernel
lemma gV:L7.all (L8)=true:=u4 fZ (j0 gA (j0 gB gC))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jC:((B0.drop 3).take 1).all (M2)=true:=E4 a9 eh er aN fk 10 ((B0.drop 3).take 1) (by decide +kernel) gV
set_option maxHeartbeats 0 in
lemma jD:((B0.drop 4).take 5).all (M2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jE:(B0.drop 9).all (M2)=true:=by decide +kernel
lemma kE:B0.all (M2)=true:=u4 jB (j0 jC (j0 jD jE))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nI:Ci.all (kO 14)=true:=K4 a9 eh er aN fk 11 Ci (by decide +kernel) kE
lemma vC:Z a9 ao6 14 ao6:=j6 (G (F l7)) (E Fq (E W6 (E (J 2047 D1) (E (J 2047 w6) (E Fr (E (J 2047 Ab) (E Ag (E Ah (E Gn (E uL (E (J 2047 Ex) (E uZ (E (J 2047 Zz) (E (J 2047 vA) (E Ai (E (J 2047 p4) (E (J 2047 p5) (E vB (E (J 2047 Y6) (E (J 2047 Zk) (E (J 2047 Fg) (E (J 2047 Yc) (E (J 2047 Dz) (E K1 (E xD (E Nw (E cY a4))))))))))))))))))))))))))) nI
lemma nJ:a5 s3 aj2 ak7 ea ex 0x208628e48628a3 10 [] Mf ap4=true:=by decide +kernel
lemma vD:Z s3 ap4 10 []:=a8 (F (I l7)) (E (a2 be8 C7) (E (a2 be8 M5) (E (J 3575 G8) (E (J 3575 s6) (E (J 3575 q6) (E (J 3575 Y9) (E (a2 be8 Cl) (E (a2 be8 Gb) (E Z2 a4))))))))) nJ
lemma nK:a5 s3 aj2 ak7 ea fb 0x8628e48628a3 10 [eb] Mg ao4=true:=by decide +kernel
lemma vE:Z s3 ao4 10 [eb]:=a8 (I (I l7)) (E C7 (E M5 (E (J 3583 G8) (E (J 3583 s6) (E (J 3583 q6) (E (J 3583 Y9) (E Cl (E Gb a4)))))))) nK
lemma vF:Z s3 ao4 10 []:=b3 eb (h6 (G (F f4))) vD (b2 (H bf3) vE)
lemma vG:Y s3 ao4 10:=e6 vF
lemma vH:Y 51266908160 ao4 10:=U (h5 (F (I f4))) vG
lemma vI:Y ag9 ao4 6:=U (h6 (F (I f4))) cV
abbrev Jm:=f3 a9 eh Mh ao4
abbrev kP:=i8 a9 eh er aN fa
abbrev oK:List d6:=[⟨0,Nat.sub 0x269e79e78a38e4924 (d5 Jm),Jm⟩]
set_option maxHeartbeats 0 in
lemma nL:oK.all (kP 14)=true:=by decide +kernel
lemma vJ:Z a9 ao4 14 ao4:=j6 (H (I l7)) (E Zx (E X1 (E Eb (E vH (E (J 3583 G1) (E (J 3583 Q8) (E Zu (E cT (E vI (E C7 (E (J 3583 C0) a4))))))))))) nL
lemma vK:Z a9 ao2 14 ao2:=f8 f6 f9 (h5 (I (I f4))) H9
lemma vL:Y vb ao3 9:=U (h6 (I (I f4))) W0
lemma vM:Y vp ao3 9:=U (h5 (H (I f4))) D7
lemma nM:bc7 2145 11 [] Mi ao4=true:=by decide +kernel
lemma vN:Z ev ao4 11 []:=a8 (G (I l7)) (E X1 (E Eb a4)) nM
lemma Nt:Y ad4 ao3 7:=U (h6 (H (I f4))) Y7
lemma vO:Y 31138514781 ao3 7:=U (h5 (G (I f4))) Nt
lemma Nu:Y ji ao3 8:=U (h5 (h6 (G (I f4)))) aQ
lemma vQ:Y 6125015 ao3 8:=U (h6 (h6 (G (I f4)))) P0
lemma vR:Y lu ao3 8:=U (h5 (F (H f4))) Nu
lemma nN:a5 sd af4 af0 ds fq 0x8e4821 9 [] Mj ao3=true:=by decide +kernel
lemma vS:Y sd ao3 9:=c9 (F (H l7)) (E Y7 (E vR (E I4 (E Ac a4)))) nN
lemma vT:Y 22548579669 ao3 5:=U (h6 (F (H f4))) Ac
lemma nO:a5 ev ic ib du iw ah5 11 [dj] Mk ao3=true:=by decide +kernel
lemma vU:Z ev ao3 11 [dj]:=a8 (I (H l7)) (E vO (E Nt (E (J 4031 x0) (E (J 4031 Ff) (E Nu (E (J 4031 O8) (E (J 4031 C4) (E Zn (E vQ (E vS (E I5 (E I4 (E vT (E (J 4031 Ez) (E (J 4031 P4) (E (J 4031 C5) a4)))))))))))))))) nO
lemma nP:bc7 2145 11 ay7 Ml ao2=true:=by decide +kernel
lemma vV:Z ev ao2 11 ay7:=a8 (H (H l7)) (E Ep (E W5 a4)) nP
lemma nQ:bc7 2210 11 ba2 Mm ao5=true:=by decide +kernel
lemma vW:Z ev ao5 11 ba2:=a8 (G (H l7)) (E Xy (E W3 a4)) nQ
lemma nR:bc5 33 11 ay3 Mn ao9=true:=by decide +kernel
lemma vX:Z ev ao9 11 ay3:=a8 (F (G l7)) (E X0 a4) nR
lemma nS:bc5 34 11 aw5 Mo ao8=true:=by decide +kernel
lemma vY:Z ev ao8 11 aw5:=a8 (I (G l7)) (E Ed a4) nS
lemma nT:bc5 33 11 av4 Mp ao7=true:=by decide +kernel
lemma vZ:Z ev ao7 11 av4:=a8 (H (G l7)) (E aG a4) nT
lemma nU:bc5 33 11 au1 Mq ao1=true:=by decide +kernel
lemma wB:Z ev ao1 11 au1:=a8 (G (G l7)) (E C1 a4) nU
lemma nV:a5 ev ic ib du et ai3 11 as9 Mr an9=true:=by decide +kernel
lemma wC:Z ev an9 11 as9:=a8 (F N0) (E (J 4091 O2) (E (J 4091 w1) (E (J 4091 Y1) (E (J 4091 x0) (E (J 4091 C3) (E (J 4091 G2) (E (J 4091 B4) (E (J 4091 v8) (E (J 4091 z9) (E (J 4091 D9) (E (J 4091 N1) (E (J 4091 O8) (E (J 4091 C5) (E (J 4091 C4) (E O1 a4))))))))))))))) nV
lemma nW:a5 ev ic ib du et ai1 11 as6 Ms ap2=true:=by decide +kernel
lemma wD:Z ev ap2 11 as6:=a8 (I N0) (E (J 3839 O2) (E (J 3839 w1) (E (J 3839 Y1) (E (J 3839 x0) (E (J 3839 C3) (E (J 3839 G2) (E (J 3839 B4) (E (J 3839 v8) (E (J 3839 z9) (E (J 3839 D9) (E (J 3839 N1) (E (J 3839 O8) (E (J 3839 C5) (E (J 3839 C4) (E Nr a4))))))))))))))) nW
set_option maxHeartbeats 0 in
lemma nX:a5 ev ic ib du es al3 11 [63,4032,ec,eb,dv,bL,dr,dq,dj,bR] Mt X=true:=by decide +kernel
lemma wE:Z ev X 11 [63,4032,ec,eb,dv,bL,dr,dq,dj,bR]:=a8 (H N0) (E (a1 O2) (E (a1 w1) (E (a1 Y1) (E (a1 x0) (E (a1 C3) (E (a1 G2) (E (a1 B4) (E (a1 v8) (E (a1 z9) (E (a1 D9) (E (a1 N1) (E (a1 O8) (E (a1 C5) (E (a1 C4) a4)))))))))))))) nX
lemma wF:Z ev X 11 as6:=b3 dq (H be0) wD (b2 (h5 (I (H f4))) wE)
lemma wG:Z ev X 11 as9:=b3 ec be9 wC (b2 (h6 (I (H f4))) wF)
lemma wH:Z ev X 11 au1:=b3 eb (I bf3) wB (b2 (h5 (H (H f4))) wG)
lemma wI:Z ev X 11 av4:=b3 4032 (G bh7) vZ (b2 (h6 (H (H f4))) wH)
lemma wJ:Z ev X 11 aw5:=b3 63 (I be2) vY (b2 (h5 (G (H f4))) wI)
lemma wK:Z ev X 11 ay3:=b3 dv (F bh0) vX (b2 (h5 (h6 (G (H f4)))) wJ)
lemma wL:Z ev X 11 ba2:=b3 dr (F bh4) vW (b2 (h6 (h6 (G (H f4)))) wK)
lemma wM:Z ev X 11 ay7:=b3 bR (G be0) vV (b2 (h5 (F (G f4))) wL)
lemma wN:Z ev X 11 [dj]:=b3 bL (H be3) vU (b2 (F bf7) wM)
lemma wO:Z ev X 11 []:=b3 dj (I be0) vN (b2 (H bf7) wN)
lemma Nv:a6 ev 11:=a7 (e6 wO)
lemma wP:Y mj ao3 6:=U (h6 (F (G f4))) N6
lemma wQ:a6 51254397888 8:=a7 (U (h5 (I (G f4))) (a1 Fa))
lemma xL:a6 16357786560 6:=a7 (U (h6 (I (G f4))) (a1 Zl))
abbrev Jn:=f3 a9 eh Mu ao3
abbrev kQ:=i8 a9 eh er aN iw
abbrev oL:List d6:=[⟨0,Nat.sub ah3 (d5 Jn),Jn⟩]
set_option maxHeartbeats 0 in
lemma nY:oL.all (kQ 14)=true:=by decide +kernel
lemma wR:Z a9 ao3 14 ao3:=j6 (h5 (G N0)) (E Ds (E vL (E P6 (E bJ (E vM (E W0 (E Zv (E (J 4031 Nv) (E wP (E (J 4031 wQ) (E (J 4031 z4) (E (J 4031 Ny) (E (J 4031 D2) (E (J 4031 Q7) (E (J 4031 xL) (E (J 4031 G2) a4)))))))))))))))) nY
lemma wS:Z a9 ao5 14 ao5:=f8 f6 f9 (h5 (H (G f4))) Q4
lemma wT:a6 pe 7:=a7 (U (h6 (H (G f4))) (a1 C0))
lemma wU:a6 391905303 6:=a7 (U (h5 (G (G f4))) (a1 Ya))
lemma xA:a6 51254590400 10:=a7 (U (h5 (h6 (G (G f4)))) (a1 G1))
lemma yF:a6 tm 5:=a7 (U (h6 (h6 (G (G f4)))) (a1 p6))
abbrev Jo:=f3 a9 eh Mv (B 4095)
abbrev kR:=i8 a9 eh er aN dy
abbrev Cj:List d6:=[⟨0,Nat.sub oe (d5 Jo),Jo⟩]
abbrev h8:=Cj.flatMap (fun s=>i7 a9 aN dy 13 (true,s))
abbrev n1:=A7 a9 eh er aN dy 13
abbrev q1:=A7 a9 eh er aN dy 12
abbrev Bw:=(h8.take 1).flatMap (i7 a9 aN dy 12)
set_option maxHeartbeats 0 in
lemma gD:(Bw.take 10).all (q1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gE:(Bw.drop 10).all (q1)=true:=by decide +kernel
lemma gW:Bw.all (q1)=true:=u4 gD gE
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jF:(h8.take 1).all (n1)=true:=E4 a9 eh er aN dy 10 (h8.take 1) (by decide +kernel) gW
abbrev Bx:=((h8.drop 1).take 1).flatMap (i7 a9 aN dy 12)
set_option maxHeartbeats 0 in
lemma gI:(Bx.take 15).all (q1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gJ:(Bx.drop 15).all (q1)=true:=by decide +kernel
lemma gX:Bx.all (q1)=true:=u4 gI gJ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jG:((h8.drop 1).take 1).all (n1)=true:=E4 a9 eh er aN dy 10 ((h8.drop 1).take 1) (by decide +kernel) gX
set_option maxHeartbeats 0 in
lemma jH:((h8.drop 2).take 4).all (n1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jI:((h8.drop 6).take 3).all (n1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jJ:((h8.drop 9).take 3).all (n1)=true:=by decide +kernel
abbrev By:=((h8.drop 12).take 1).flatMap (i7 a9 aN dy 12)
set_option maxHeartbeats 0 in
lemma gK:(By.take 10).all (q1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gM:(By.drop 10).all (q1)=true:=by decide +kernel
lemma gY:By.all (q1)=true:=u4 gK gM
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK:((h8.drop 12).take 1).all (n1)=true:=E4 a9 eh er aN dy 10 ((h8.drop 12).take 1) (by decide +kernel) gY
set_option maxHeartbeats 0 in
lemma jL:((h8.drop 13).take 1).all (n1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jM:((h8.drop 14).take 3).all (n1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jN:((h8.drop 17).take 4).all (n1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jO:((h8.drop 21).take 3).all (n1)=true:=by decide +kernel
abbrev Bs:=((h8.drop 24).take 1).flatMap (i7 a9 aN dy 12)
set_option maxHeartbeats 0 in
lemma fT:(Bs.take 9).all (q1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma fU:(Bs.drop 9).all (q1)=true:=by decide +kernel
lemma gH:Bs.all (q1)=true:=u4 fT fU
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iF:((h8.drop 24).take 1).all (n1)=true:=E4 a9 eh er aN dy 10 ((h8.drop 24).take 1) (by decide +kernel) gH
set_option maxHeartbeats 0 in
lemma iG:((h8.drop 25).take 1).all (n1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iH:((h8.drop 26).take 2).all (n1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iI:(h8.drop 28).all (n1)=true:=by decide +kernel
lemma kF:h8.all (n1)=true:=u4 jF (j0 jG (j0 jH (j0 jI (j0 jJ (j0 jK (j0 jL (j0 jM (j0 jN (j0 jO (j0 iF (j0 iG (j0 iH iI))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nZ:Cj.all (kR 14)=true:=K4 a9 eh er aN dy 11 Cj (by decide +kernel) kF
lemma wV:Z a9 (B 4095) 14 (B 4095):=j6 (h6 (G N0)) (E (J 4095 Ng) (E (J 4095 Ym) (E (J 4095 G1) (E (J 4095 Nq) (E (J 4095 Nv) (E (J 4095 Q8) (E (J 4095 Fj) (E (J 4095 Dv) (E (J 4095 G8) (E (J 4095 Du) (E (J 4095 w1) (E (J 4095 wT) (E (J 4095 q8) (E (J 4095 o4) (E (J 4095 Y0) (E (J 4095 n4) (E (J 4095 C0) (E (J 4095 Q6) (E (J 4095 G2) (E (J 4095 w4) (E (J 4095 O9) (E (J 4095 D8) (E (J 4095 Q1) (E (J 4095 q9) (E (J 4095 Nn) (E (J 4095 D5) (E (J 4095 I8) (E (J 4095 u3) (E (J 4095 B4) (E (J 4095 N2) (E (J 4095 Ab) (E (J 4095 X9) (E (J 4095 aT) (E (J 4095 Np) (E (J 4095 Ze) (E (J 4095 O7) (E (J 4095 x0) (E (J 4095 C5) (E (J 4095 Ex) (E (J 4095 bM) (E (J 4095 Z1) (E (J 4095 bH) (E (J 4095 Y9) (E (J 4095 C2) (E (J 4095 Q7) (E (J 4095 wU) (E (J 4095 U3) (E (J 4095 xA) (E (J 4095 v8) (E (J 4095 yF) (E (J 4095 t1) (E (J 4095 B5) a4)))))))))))))))))))))))))))))))))))))))))))))))))))) nZ
abbrev hW:List ℕ:=[3823,2031,3567,3055,4015,3951,4079,3831,2039,3575,3063,4023,3959,4087,3835,2043,3579,3067,4027,3963,4091,3837,2045,3581,3069,4029,3965,4093,3838,2046,3582,3070,4030,3966,4094,3807,2015,3551,3039,3999,3935,4063,3839,2047,3583,3071,4031,3967,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iA:a3 a9 e0 er aN 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fW:(q2 aN 0 0 14 [] a9 (f3 a9 e0 [] X)).all (fun s=>hW.any (fun m=>s.ws.map V.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gN:a6 a9 14:=fY iA f6 fW (E qaP (E qaQ (E qaS (E q6e (E q6h (E q6l (E q7D (E q7G (E q8w (E q95 (E q9e (E q9p (E q9w (E q9D (E q9E (E q9G (E q9H (E q9I (E q9M (E q9N (E qan (E qap (E qau (E qS (E qT (E qU (E qW (E rA (E rC (E rD (E rF (E rG (E rI (E rJ (E rN (E rP (E rQ (E rR (E rS (E rU (E rV (E uG (E uK (E vC (E vJ (E vK (E wR (E wS (E wV a4)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ce g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(12718920155:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,g0 a9 (Go a9) (d9 v6 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp iC i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:d9 v6 i=0
      . exact Or.inl hx0
      . by_cases hx1:d9 v6 i=a9
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (gS Jb (Nat.le_of_not_lt h))
 have hfin:d9 (M0 C.gates v6) C.output=e0:=by
  rw [← iB,d9,hC,List.map_map]
  congr 1;unfold v6;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=S7 (nu2:=1) (hE C.gates hF K8.1 K8.2.1 12 v6 (Go a9) Jb jW hinv C.output hfin) hs (by rw [dN];exact hN)
 rw [← K8.2.2] at hb
 exact gN hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem kS (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (12718920155:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125000__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Cf:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[2,6]⟩,⟨.or,[9,12]⟩,⟨.or,[4,7]⟩,⟨.or,[9,14]⟩,⟨.or,[3,15]⟩,⟨.and,[13,16]⟩,⟨.or,[10,16]⟩,⟨.or,[12,15]⟩,⟨.not,[17]⟩,⟨.or,[5,20]⟩,⟨.and,[19,21]⟩,⟨.or,[0,8]⟩,⟨.or,[1,18]⟩,⟨.and,[23,24]⟩,⟨.or,[22,25]⟩],26⟩
theorem kI:PEqualNP.MetaComplexity.FanInTwo Cf:=by
 intro g hg
 simp only [Cf,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125000__k15_aux
open PEqualNP.Outside.V_meta_125000__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125000__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12718920155 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12718920155 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Cf, kI, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => kS C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
