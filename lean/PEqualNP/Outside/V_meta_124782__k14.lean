import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_124782__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def Pu (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def El (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Pu bop uop A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i6:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',El bop uop s z s'/\i6 zs s'
variable {bop uop goal}
theorem k8 {zs:List α} {s:Finset α} (h:i6 bop uop goal zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=ih htl;rw [Finset.card_insert_of_notMem hzr] at ht
  have hu:=Finset.card_union_le A rest
  rcases hok with ⟨a,b,_,rfl,_⟩ | ⟨a,rfl,_⟩
  . have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    simp only [List.length_cons];omega
  . simp only [Finset.card_singleton,List.length_cons] at hu ⊢;omega
theorem E6 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {zs:List α} {s:Finset α} (h:i6 bop uop goal zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,rfl,rfl⟩,htl⟩
  obtain ⟨w,hw,hD⟩:=ih htl
  rcases Finset.mem_insert.mp hw with rfl | hw
  . rcases hok with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,hz⟩
    . rcases hbop a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨a,Finset.mem_union_left _ (by simp),huop a w hz hD⟩
  . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
theorem B3 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i6 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=k8 htl;rw [Finset.card_insert_of_notMem hzr] at ht
  have hu:=Finset.card_union_le A rest
  rcases hok with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,_⟩
  . have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];simp only [List.length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih htl hcard'
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases hbop a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
def u7:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\u7 xs ys)
 | _,_=>False
lemma Bw (pfx:List ℕ) {xs ys:List ℕ} (h:u7 xs ys) :
  u7 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Cy:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ u7 ys xs:=by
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
end Por
section Lists
theorem B8 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem w9 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem Z {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Dv {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem w2 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma C2 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma e3 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma d4 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma v2 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem g7 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a4 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma y8 (x l:ℕ):a4 x l=(x/64^l) % 64:=by
 unfold a4
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma g3 (x:ℕ):a4 x 0=x % 64:=by rw [y8];simp
lemma g2 (x l:ℕ):a4 x (l+1)=a4 (x/64) l:=by
 rw [y8,y8,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma m3 (x y l:ℕ):a4 (x&&&y) l=a4 x l&&&a4 y l:=by
 unfold a4
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma w8 (x y l:ℕ):a4 (x|||y) l=a4 x l|||a4 y l:=by
 unfold a4
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma E9:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a4 x l+a4 y l < 64) ->
  x+y < 64^L/\∀ l < L,a4 (x+y) l=a4 x l+a4 y l:=by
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
  have h0:x % 64+y % 64 < 64:=by simpa [g3] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a4 (x/64) l+a4 (y/64) l < 64:=fun l hl=>by
   simpa [g2] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [g3,g3,g3,hmod]
    | succ l=>rw [g2,g2,g2,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma g1:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a4 y l<=a4 x l) ->
  x - y < 64^L/\∀ l < L,a4 (x - y) l=a4 x l - a4 y l:=by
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
  have h0:y % 64<=x % 64:=by simpa [g3] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a4 (y/64) l<=a4 (x/64) l:=fun l hl=>by
   simpa [g2] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64<=x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,a4 b l<=a4 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64<=a % 64:=by simpa [g3] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [g2] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [g3,g3,g3,hmod]
  | succ l=>rw [g2,g2,g2,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def f5:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f5 L
def j5 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j5 K rest
lemma t6:∀ (L x:ℕ),x < 64^L ->
  (x&&&f5 L=f5 L<->∀ l < L,32<=a4 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [f5]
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
  unfold f5
  have hm:(32+64*f5 L) % 64=32:=by omega
  have hd:(32+64*f5 L)/64=f5 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [g3];exact h0
    | succ l=>rw [g2];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [g3] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [g2] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma F2 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (hLb:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  j5 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a4 (j5 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j5],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold j5
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [g3];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [g2]
     have hdiv:((32+K - p.2)+64*j5 K rest)/64=j5 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma w1 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma C3 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma B9 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Da {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Cj {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Cq {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Db {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Dd {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma r3 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def b4 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def c7 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d7 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma z3 (M a b:ℕ):b4 M a b=b4 M b a:=by
 simp [b4,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma g4 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma g9 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma w7 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma m4 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma F5 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:d7 M' av (a&&&M')) (hb:d7 M' av (b&&&M'))
  (hz:z ∈ b4 M a b) :
  d7 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ b4 M' a' b'):=by
 simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [g4] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,g4];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [g9] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,m4 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,m4 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma F6 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:d7 M' av (a&&&M')) (hz:z ∈ c7 M a) :
  d7 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ c7 M' a'):=by
 simp only [c7,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [w7 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def c3 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma i1 (M' w:ℕ):c3 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold c3;simp
end MaskOps
section Encoding
def l8:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*l8 l
theorem B7 (l:List Bool) (i:ℕ):(l8 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [l8]
 | cons b l ih =>
  cases i with
  | zero=>simp only [l8,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [l8];cases b
   . simp
   . simp;omega
def e7 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=l8 (pairs.map fun pq=>w.testBit pq.1)
def e8 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=l8 (pairs.map fun pq=>w.testBit pq.2)
lemma G1 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma i3 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (e7 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [e7,B7,G1]
lemma i2 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (e8 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [e8,B7,G1]
lemma Em (pairs:List (ℕ×ℕ)) (a b:ℕ):e7 pairs (a&&&b)=e7 pairs a&&&e7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i3,i3,i3]
 split_ifs <;> simp
lemma Gc (pairs:List (ℕ×ℕ)) (a b:ℕ):e7 pairs (a|||b)=e7 pairs a|||e7 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i3,i3,i3]
 split_ifs <;> simp
lemma Eg (pairs:List (ℕ×ℕ)) (a b:ℕ):e8 pairs (a&&&b)=e8 pairs a&&&e8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i2,i2,i2]
 split_ifs <;> simp
lemma Fv (pairs:List (ℕ×ℕ)) (a b:ℕ):e8 pairs (a|||b)=e8 pairs a|||e8 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i2,i2,i2]
 split_ifs <;> simp
lemma En {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  e7 pairs (M^^^a)=(2^pairs.length - 1)^^^e7 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i3,i3]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Eh {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  e8 pairs (M^^^a)=(2^pairs.length - 1)^^^e8 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i2,i2]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def j8 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
lemma G4 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ j8 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 simp only [j8,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end Encoding
structure E where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 deriving DecidableEq
structure l9 where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
section FastEval
def d1 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def y1 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem k5 (n:ℕ) (f:ℕ->Bool):d1 n f=f n:=by cases n <;> rfl
theorem Pt {α:Type} (n:ℕ) (f:ℕ->α):y1 n f=f n:=by cases n <;> rfl
def c1 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem e6 (x y:Bool):c1 x y=(x||y):=by cases x <;> rfl
def q4 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def t1 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Eo (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):q4 ls a b s=true:=by
 unfold q4;simp only [g7]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Ea (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):t1 ls a s=true:=by
 unfold t1;simp only [g7]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def c5 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b3 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (c5 d w) ih) ws
theorem r7 (d:Bool):b3 d []=0:=rfl
theorem h5 (d:Bool) (w:E) (ws:List E):b3 d (w::ws)=(c5 d w)|||b3 d ws:=rfl
theorem G8 (d:Bool) (l1 l2:List E):b3 d (l1++l2)=b3 d l1|||b3 d l2:=by
 induction l1 with
 | nil=>simp [r7]
 | cons x xs ih=>simp [h5,ih,Nat.or_assoc]
theorem y6 (d:Bool) (ws:List E) (r:ℕ) :
  (b3 d ws).testBit r=ws.any (fun w=>(c5 d w).testBit r):=by
 induction ws with
 | nil=>simp [r7]
 | cons w ws ih=>simp [h5,ih]
def t9 (m60:ℕ) (ws:List E):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun b7 sA=>Nat.beq (Nat.lor b7 sA) m60)
  (fun w tl ih =>
   y1 (Nat.land w.hi w.s1) (fun wA =>
   y1 (b3 true tl) (fun suf =>
   fun b7 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (d1 (Nat.lor b7 w.s0) (fun r1 =>
      d1 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (c1
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih b7 s1) (Nat.beq (Nat.lor (Nat.lor b7 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih b7 s1) (Nat.beq (Nat.lor (Nat.lor b7 s1) suf) m60))
        (Nat.beq r1 b7))))
     true (Nat.beq (Nat.lor b7 sA) m60))))
  ws
def u3 (m60:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool) (t9 m60 ws 0 0) true (Nat.beq (b3 false ws) m60)
def D1 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Gd (z:ℕ) (ws:List E):D1 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (D1 z xs) true (Nat.beq z x.tt)=_
  rw [g7,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def i8 (cell z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (D1 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem G2 {cell z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map E.tt) :
  i8 cell z ws=true:=by
 unfold i8;simp only [g7,Gd]
 have b0:Nat.beq z 0=false:=by
  cases h:Nat.beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:Nat.beq z cell=false:=by
  cases h:Nat.beq z cell
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map E.tt).contains z=false:=by
  cases h:(ws.map E.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,Bool.false_eq_true,↓reduceIte]
def x4 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem K5 (xs:List E):∀ acc k,x4 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change x4 xs (x::acc) k=_;rw [ih];simp
def j7 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem H2 (target:ℕ) (ws:List E):j7 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [j7];rfl
  | cons _ _=>simp [j7]
def j9 (target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c1 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c1 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def t0 (cell target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c1 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (d1 (Nat.land a.tt b.tt) fun ab =>
     d1 (Nat.lor a.tt b.tt) fun aob =>
      c1 (Nat.beq a.tt target)
      (c1 (Nat.beq b.tt target)
      (c1 (Nat.beq ab target)
      (c1 (Nat.beq aob target)
      (c1 (Nat.beq ab ngoal)
      (c1 (Nat.beq aob ngoal)
       (d1 (Nat.xor cell a.tt) fun na =>
       d1 (Nat.xor cell b.tt) fun nb =>
        c1 (Nat.beq (Nat.land na b.tt) target)
        (c1 (Nat.beq (Nat.lor na b.tt) target)
        (c1 (Nat.beq (Nat.land a.tt nb) target)
           (Nat.beq (Nat.lor a.tt nb) target))))))))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d1 (Nat.land a.tt b.tt) fun ab =>
      d1 (Nat.lor a.tt b.tt) fun aob =>
       c1 (Nat.beq a.tt target)
       (c1 (Nat.beq b.tt target)
       (c1 (Nat.beq c.tt target)
       (c1 (Nat.beq (Nat.land ab c.tt) target)
       (c1 (Nat.beq (Nat.lor aob c.tt) target)
       (c1 (Nat.beq (Nat.lor ab c.tt) target)
       (c1 (Nat.beq (Nat.land aob c.tt) target)
       (c1 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (c1 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (c1 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def v4 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem K4 (ws:List E):v4 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change v4 _+1=_+1;rw [ih]
def u6 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls z:ℕ) (c:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (u3 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (b3 false c) m60))
  chkT
def R4 (m60 guard:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 (d1 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
  d1 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
  d1 (Nat.xor zlo zhi) fun zs1 =>
  d1 (Nat.land zlo zs1) fun zs0 =>
  d1 (Nat.lor (Nat.lor pmCut (b3 d post)) (Bool.rec (motive:=fun _=>ℕ) zs0 zs1 d)) fun baseZ =>
  x4 mid post fun m=>x4 pre m fun r =>
   c1
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (u6 m60 false (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
      (Nat.beq baseZ m60))
     (Nat.ble (Nat.sub sz 1) maxNext))
   (c1
    (Bool.rec (motive:=fun _=>Bool) false
     (d1 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (u6 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
        (Nat.beq (Nat.lor baseZ sa) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble sz maxNext))
   (c1
    (Bool.rec (motive:=fun _=>Bool) false
     (d1 (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (u6 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
        (Nat.beq (Nat.lor baseZ sb) m60))
       (Nat.beq (Nat.land pzb guard) guard))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (d1 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
      Bool.rec (motive:=fun _=>Bool) false
       (u6 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
       (Nat.beq (Nat.land pzab guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))))
def R5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 d1 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 d1 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 d1 (Nat.lor x y) fun zc =>
 d1 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (R4 m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
    (i8 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def v3 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 d1 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (R5 cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
   (q4 ls a.tt b.tt tt)
def z7 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (sa:ℕ) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   d1 (c5 d b) fun sb =>
    Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut sb)) true
      (v3 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
     true
     (v3 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
  rem mid pmCut
def x3 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   d1 (c5 d a) fun sa =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut sa)) true
     (z7 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
  rem pre preCut
def j1 (pre mid post:List E):List E:=pre.reverse++(mid.reverse++post)
def p0 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List l9 :=
 if chkT then (if Nat.beq (b3 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if u3 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem Dm (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (c:List E) :
  u6 m60 chkT chkS next ls pz c=(p0 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold u6 p0;simp only [g7]
 cases chkT <;> cases chkS <;> cases Nat.beq (b3 false c) m60 <;> cases u3 m60 c <;> simp
def i9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r post:List E) (isOr:Bool):List l9 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !q4 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !i8 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (b3 d post)) (if d then zs1 else zs0)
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
def m8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  List E->List E->ℕ->List l9
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=c5 d b
  let r:=j1 pre mid post
  i9 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  i9 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  m8 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def i4 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List l9
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=c5 d a
  m8 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  i4 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma B6 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem K2 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  v3 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
   (i9 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (j1 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold v3 R5 R4 i9 j1
 simp only [k5,g7,K5,e6,Dm]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases q4 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases i8 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          B6,hd,Bool.and_assoc]
 . cases q4 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases i8 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          B6,hd,Bool.and_assoc]
theorem Du (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  ∀ rem mid pmCut,
   z7 cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
    (m8 cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change d1 (c5 d b) (fun sb =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (z7 cell m60 guard d maxNext sz ls pz next ws a sa pre post (b::mid) (Nat.lor pmCut sb)) true
     (v3 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
    true
    (v3 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))=_
  rw [k5,g7,g7,ih,K2,K2]
  simp only [m8,List.any_append]
  cases (i9 cell m60 guard d maxNext sz ls pz ws a b sa (c5 d b) pmCut (j1 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (i9 cell m60 guard d maxNext sz ls pz ws a b sa (c5 d b) pmCut (j1 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem H5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   x3 cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
    (i4 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change d1 (c5 d a) (fun sa =>
   Bool.rec (motive:=fun _=>Bool)
    (x3 cell m60 guard d maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut sa)) true
    (z7 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))=_
  rw [k5,g7,ih,Du]
  simp only [i4,List.any_append]
  cases (m8 cell m60 guard d maxNext sz ls pz ws a (c5 d a) pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
def O (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def V (m60 guard binit k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (O l)) guard) guard &&
 Nat.beq (b3 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then u3 m60 l else true)
end FastEval
section Soundness
def x1 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a4 x l<=1/\(a4 x l=1->P l)
structure b8 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=e7 pairs w.tt
 hhi:w.hi=e8 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:x1 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:x1 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma k9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b8 M pairs lanes w) :
  x1 w.c lanes.length (fun l=>c3 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r3 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,w8]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=C3 ha1 hb1
 refine ⟨h1,fun he=>(i1 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma m2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b8 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i3,i2]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma y3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b8 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i3,i2]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma w5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b8 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,i3,i2]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Fg {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b8 M pairs lanes a) (hb:b8 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  b8 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [g4,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Em]
 . rw [ha.hhi,hb.hhi,Eg]
 . refine ⟨r3 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [w8]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=C3 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g4]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨w1 ha.hb.1,fun l hl=>?_⟩
   rw [m3]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=B9 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g4,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Kk {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b8 M pairs lanes a) (hb:b8 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  b8 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [g9,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Gc]
 . rw [ha.hhi,hb.hhi,Fv]
 . refine ⟨w1 ha.ha.1,fun l hl=>?_⟩
   rw [m3]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=B9 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g9,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r3 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [w8]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=C3 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g9]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,m4 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,m4 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Fh {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:b8 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  b8 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,En (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Eh (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i3,i2]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [w7 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [w7 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma By {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b8 M pairs lanes a) (hb:b8 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a4 (a.c&&&b.c) l<=a4 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m3,w8]
 . exact Cj h1 h2 h3 h4
 . exact Cq h1 h2 h3 h4
lemma Ed (M p q a b z:ℕ) (hz:z ∈ b4 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Er (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ c7 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [c7,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma u0 (M p q a b z:ℕ) (hz:z ∈ b4 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Dw (M p q a b z:ℕ) (hz:z ∈ b4 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma t8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  (h:i6 (b4 M) (c7 M) target zs (ws.map E.tt).toFinset) :
  b3 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [y6,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=E6 (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Ed M pairs[r].1 pairs[r].2) (Er M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [w5 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c5 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [w5 (hwf w hw)] at hwr;simp [hr] at hwr
lemma t7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  (h:i6 (b4 M) (c7 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  b3 false ws=2^pairs.length - 1:=by
 have hcard_le:=k8 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [y6,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=B3 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (u0 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [m2 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c5 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [m2 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Bo {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),i6 (b4 M) (c7 M) target zs s->s.card=zs.length ->
  ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < pairs.length),
    (∃ w ∈ R,w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false) \/
    (∃ w ∈ S,w.testBit pairs[r].1=false/\w.testBit pairs[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro s htr hc
  rcases htr with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
  have htcard:=k8 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have hs':s=insert a (insert b rest):=by rw [hs];ext x;simp
    by_cases hreuse:a ∈ rest\/b ∈ rest
    . have hrc:rest.card>=zs.length:=by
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
      obtain ⟨w,hw,hd⟩:=B3 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (u0 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases u0 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
        . exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
      . exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at hreuse;obtain ⟨ha_nr,hb_nr⟩:=hreuse
      have hsc:s.card=rest.card+2:=by
       rw [hs',Finset.card_insert_of_notMem (by simp [hab,ha_nr]),Finset.card_insert_of_notMem hb_nr]
      have ht_eq:(insert z rest).card=zs.length:=by
       rw [Finset.card_insert_of_notMem hzr];simp only [List.length_cons] at hc;omega
      obtain ⟨R',S',hR',hS',hdisj,hcov⟩:=ih (insert z rest) htl ht_eq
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
              rcases u0 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Dw M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
        . have hRrest:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
          have hSrest:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
          exact ⟨R',S',hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),hdisj,hcov⟩
  . have hs':s=insert a rest:=by rw [hs];ext x;simp
    have ha_nr:a ∉ rest:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [List.length_cons] at hc;omega
    have hsc:s.card=rest.card+1:=by rw [hs',Finset.card_insert_of_notMem ha_nr]
    have ht_eq:(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];simp only [List.length_cons] at hc;omega
    have hzeq:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    refine ⟨rest,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr ha_nr,fun r hr=>?_⟩
    have hpr:=hp _ (List.getElem_mem hr)
    obtain ⟨w,hw,hd⟩:=B3 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (u0 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma y9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List E) (hwf:∀ w ∈ rest,b8 M pairs lanes w)
  (R S:Finset ℕ) (b7 sA:ℕ)
  (hR:R ⊆ (rest.map E.tt).toFinset) (hS:S ⊆ (rest.map E.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),b7.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length<=r->b7.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor b7 sA) (b3 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,d4,d4]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,y6,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [w5 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [w5 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(c5 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(c5 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [w5 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Bv {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List E),(ws.map E.tt).Nodup->(∀ w ∈ ws,b8 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (b7 sA:ℕ),
   R ⊆ (ws.map E.tt).toFinset->S ⊆ (ws.map E.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),b7.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length<=r->b7.testBit r=false/\sA.testBit r=false) ->
   t9 (2^pairs.length - 1) ws b7 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S b7 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor b7 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,d4];apply Nat.eq_of_testBit_eq;intro r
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
  intro hnd hwf R S b7 sA hR hS hdisj hcov hhi
  have hnd':w.tt ∉ rest.map E.tt/\(rest.map E.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b8 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (y1 (Nat.land w.hi w.s1) (fun wA=>y1 (b3 true rest) (fun suf =>
   fun b7 sA=>Bool.rec (d1 (Nat.lor b7 w.s0) (fun r1=>d1 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (c1
     (Bool.rec false (t9 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (t9 (2^pairs.length - 1) rest b7 s1) (Nat.beq (Nat.lor (Nat.lor b7 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (t9 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (t9 (2^pairs.length - 1) rest b7 s1) (Nat.beq (Nat.lor (Nat.lor b7 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 b7))))
    true (Nat.beq (Nat.lor b7 sA) (2^pairs.length - 1))))) b7 sA=true
  simp only [Pt,k5,g7]
  by_cases hdone:Nat.beq (Nat.lor b7 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map E.tt).toFinset->A.erase w.tt ⊆ (rest.map E.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length<=r->(Nat.lor b7 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d4,Nat.testBit_lor,m2 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length<=r->b7.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d4,Nat.testBit_lor,e3,y3 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor b7 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [d4,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [d4,Nat.testBit_lor,m2 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),b7.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [d4,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [d4,Nat.testBit_lor,e3,y3 hwf_w];simp [hr,hu1,hu2]
       . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
    by_cases hr1:Nat.beq (Nat.lor b7 w.s0) b7=true
    . simp only [hr1,↓reduceIte]
      have heq_r:Nat.lor b7 w.s0=b7:=Nat.beq_eq.mp hr1
      have hcov':∀ r (hr:r < pairs.length),b7.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
        (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
        (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
       intro r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       . left;exact h1
       . right;left;rw [d4,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,d4,Nat.testBit_lor,m2 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [d4,Nat.testBit_lor,e3,y3 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=y9 rest hwf_r (R.erase w.tt) (S.erase w.tt) b7 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
      simp only [hsuf,↓reduceIte]
      exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) b7 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
    . simp only [hr1,Bool.false_eq_true,↓reduceIte]
      by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA=true
      . simp only [hs1,↓reduceIte]
        have heq_s:Nat.lor sA (Nat.land w.hi w.s1)=sA:=Nat.beq_eq.mp hs1
        have hcov':∀ r (hr:r < pairs.length),(Nat.lor b7 w.s0).testBit r=true\/sA.testBit r=true \/
          (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
          (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         . left;rw [d4,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [d4,Nat.testBit_lor,m2 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,d4,Nat.testBit_lor,e3,y3 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=y9 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b7 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b7 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,e6,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=y9 rest hwf_r R (S.erase w.tt) b7 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) b7 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=y9 rest hwf_r (R.erase w.tt) S (Nat.lor b7 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor b7 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma B0 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  (h:i6 (b4 M) (c7 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  u3 (2^pairs.length - 1) ws=true:=by
 unfold u3;rw [g7]
 by_cases h0:Nat.beq (b3 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=k8 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=t7 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Bo hp zs (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Bv ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma F8 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:i6 (b4 M) (c7 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  j9 target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=w2 hnd h
  simp [j9,e6,ha]
 | cons z zs =>
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle;omega)
  subst hz0
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  change insert z rest={target} at htl
  have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
  have hr0:rest=∅:=by
   have hc:=congrArg Finset.card htl
   rw [Finset.card_insert_of_notMem hzr,Finset.card_singleton] at hc
   exact Finset.card_eq_zero.mp (by omega)
  subst hr0
  have hzg:z=target:=Finset.singleton_injective (by simpa using htl)
  subst hzg
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have hs':(ws.map E.tt).toFinset={a,b}:=by simpa using hs
    have hlen:ws.length=2:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs',Finset.card_pair hab]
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
     simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [j9,e6,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [j9,e6,Bool.or_eq_true,Nat.beq_eq,e3];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [j9,e6,Bool.or_eq_true,Nat.beq_eq,d4];right;rw [h1,h2,Nat.or_comm,← he]
  . have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=w2 hnd hs'
    simp only [c7,Finset.mem_filter,Finset.mem_singleton] at hz
    have hae:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
    simp [j9,e6,hx,hae]
lemma F9 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:i6 (b4 M) (c7 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  t0 M target (M^^^target) ws=true:=by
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
 by_cases h1:zs.length<=1
 . have hr1:=F8 hnd h h1
   cases ws with
   | nil=>simp [j9] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [t0,j9] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [j9,e6,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [t0,k5,e6,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [j9] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=k8 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨d6,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
    change insert z2 rest2={target} at htl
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
     rcases hok1 with ⟨a,_,_,rfl,_⟩ | ⟨a,rfl,_⟩ <;>
      exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
    match ws,hcard_ws,hws_ne with
    | [x],_,_ =>
     have hxfs:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . exfalso
       have ha:a ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
       have hb:b ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
       simp only [Finset.mem_singleton] at ha hb;exact hab (ha.trans hb.symm)
     . have hxa:x.tt=a:=by
        have ha:a ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
        exact (Finset.mem_singleton.mp ha).symm
       have hz1_eq:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
       have hr1_sub:rest1 ⊆ {a}:=by
        intro u hu;have:u ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_right _ hu
        simpa [hxa] using this
       rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
       . exfalso
         have hsub2:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
         have hu:u=z1\/u=a:=by simpa using hsub2 (by simp)
         have hv:v=z1\/v=a:=by simpa using hsub2 (by simp)
         have huv_pair:(u=z1/\v=a)\/(u=a/\v=z1):=by
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
           first | exact absurd rfl huv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
         have hza:=hcomp_and_or a (hxa ▸ hsub x (by simp))
         simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
         rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . rcases hz2.1 with h | h
           . exact ht0 (h.trans (hz1_eq ▸ hza.1))
           . exact ht1 (h.trans (hz1_eq ▸ hza.2))
         . rcases hz2.1 with h | h
           . exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
           . exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
       . have hu_eq:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
         have hz2_eq:target=M^^^z1:=by
          have:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
          rwa [← hu_eq] at this
         have hxt:x.tt=target:=by rw [hz2_eq,hz1_eq,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,hxa]
         simp [t0,e6,hxt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [t0,k5,e6,Bool.or_eq_true,Nat.beq_eq,e3,d4,v2]
     have hmem_xy:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [← hxyfs] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . have hab_xy:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
        have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
        have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
         first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hz1_op:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
        simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
        rcases hab_xy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact hz1.1
        . rcases hz1.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
       . have hz1_uv:z1=u\/z1=v:=by
          have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
          simpa using this
         have hother:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
          rcases hz1_uv with rfl | rfl
          . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left huv.symm
            exact ⟨v,hmem_xy v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
          . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left huv
            exact ⟨u,hmem_xy u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
         obtain ⟨w,hw,hpair⟩:=hother
         simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
         have htz:target=z1&&&w\/target=z1|||w:=by
          rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         have habsorb:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
           (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
          refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor];cases p.testBit r <;> cases q.testBit r <;> rfl)
         rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
         . right;right;left;rw [h,(habsorb x.tt y.tt).1]
         . left;rw [h,(habsorb x.tt y.tt).2.1]
         . right;right;left;rw [h,Nat.and_comm x.tt y.tt,(habsorb y.tt x.tt).1,Nat.and_comm]
         . right;left;rw [h,Nat.and_comm x.tt y.tt,(habsorb y.tt x.tt).2.1]
         . left;rw [h,(habsorb x.tt y.tt).2.2.1]
         . right;right;right;left;rw [h,(habsorb x.tt y.tt).2.2.2]
         . right;left;rw [h,Nat.or_comm x.tt y.tt,(habsorb y.tt x.tt).2.2.1]
         . right;right;right;left;rw [h,Nat.or_comm x.tt y.tt,(habsorb y.tt x.tt).2.2.2,Nat.or_comm]
       . have hu_eq:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
         have hz2_eq:z1=M^^^target:=by
          have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
          rw [← hu_eq] at h1
          have:=congrArg (M^^^·) h1;simpa [← Nat.xor_assoc] using this.symm
         rcases hz1_op with he | he
         . right;right;right;right;left;exact he.symm.trans hz2_eq
         . right;right;right;right;right;left;exact he.symm.trans hz2_eq
     . have ha_xy:a=x.tt\/a=y.tt:=hmem_xy a (Finset.mem_union_left _ (by simp))
       have hz1_eq:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
       rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
       . have hz1_uv:z1=u\/z1=v:=by
          have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
          simpa using this
         have hother:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
          rcases hz1_uv with rfl | rfl
          . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left huv.symm
            exact ⟨v,hmem_xy v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
          . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left huv
            exact ⟨u,hmem_xy u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
         obtain ⟨w,hw,hpair⟩:=hother
         simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
         have htz:target=z1&&&w\/target=z1|||w:=by
          rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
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
       . have hu_eq:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
         have hz2_eq:target=M^^^z1:=by
          have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
          rwa [← hu_eq] at h1
         have hat:a=target:=by rw [hz2_eq,hz1_eq,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
         rcases ha_xy with rfl | rfl
         . left;exact hat
         . right;left;exact hat
    | [x,y,w],_,_ =>
     have hnd3:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp hnd
      have h2:=List.nodup_cons.mp h1.2
      exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have h3fs:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have hcard3:(A1 ∪ rest1).card=3:=by
      rw [← h3fs,Finset.card_insert_of_notMem (by simp [hnd3.1,hnd3.2.1]),
        Finset.card_insert_of_notMem (by simp [hnd3.2.2]),Finset.card_singleton]
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,_⟩
     . rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,_⟩
       . have hrcard:rest1.card=1:=by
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
         simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
         have htz:target=z1&&&c\/target=z1|||c:=by
          rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         simp only [t0,k5,e6,Bool.or_eq_true,Nat.beq_eq,e3,d4]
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
       . exfalso
         have hc1:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
         rw [Finset.card_insert_of_notMem hzr1] at hc1
         have hr0:rest1.card=0:=by omega
         have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1
         have h2:=Finset.card_insert_le a {b};simp at h2;omega
     . exfalso
       have hrcard:rest1.card<=1:=by
        rcases hok2 with ⟨u,v,huv,rfl,_⟩ | ⟨u,rfl,_⟩
        . have hc2:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair huv]
          rw [Finset.card_insert_of_notMem hzr1] at hc2;omega
        . have hc1:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
          rw [Finset.card_insert_of_notMem hzr1] at hc1;omega
       have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
    | _::_::_::_::_,hc,_=>simp only [List.length_cons] at hc;omega
def d2 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a4 w.c l).sum
lemma Cc {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d2 ws l<=((ws.map E.tt).toFinset.filter (fun t=>c3 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d2]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b8 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(k9 hwf_w).2 l hl
  simp only [d2,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>c3 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:c3 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d2 at iht;omega
  . have hc0:a4 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
lemma Ca {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (post:List E) (c:l9),
   (c ∈ i9 cell m60 guard d maxNext sz ls pz ws a b (c5 d a) (c5 d b)
      (Nat.lor accCut (b3 d l1)) (j1 pre (l1.reverse++acc) post) post false \/
    c ∈ i9 cell m60 guard d maxNext sz ls pz ws a b (c5 d a) (c5 d b)
      (Nat.lor accCut (b3 d l1)) (j1 pre (l1.reverse++acc) post) post true) ->
   c ∈ m8 cell m60 guard d maxNext sz ls pz ws a (c5 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,m8,List.mem_append,List.reverse_nil,r7,d4,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,m8,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c5 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,h5,d4,Nat.or_assoc] using hc
lemma Cb {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 post:List E) (c:l9),
   (c ∈ i9 cell m60 guard d maxNext sz ls pz ws a b (c5 d a) (c5 d b)
      (Nat.lor (Nat.lor accCut (b3 d l0)) (b3 d l1)) (j1 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ i9 cell m60 guard d maxNext sz ls pz ws a b (c5 d a) (c5 d b)
      (Nat.lor (Nat.lor accCut (b3 d l0)) (b3 d l1)) (j1 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ i4 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,i4,List.mem_append,List.reverse_nil,r7,d4,Nat.or_zero] at hc ⊢
  left;exact Ca l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,i4,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c5 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,h5,d4,Nat.or_assoc] using hc
lemma G3 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):d2 l1 l=d2 l2 l :=
 (hp.map _).sum_eq
def h7 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*h7 tt rest
def h8 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*h8 tt rest
lemma Cd (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  x1 (h7 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [h7],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold h7
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [g3];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*h7 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e3] using he
    | succ l =>
     rw [g2]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*h7 tt rest)/64 =
       h7 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Ce (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  x1 (h8 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [h8],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold h8
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [g3];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*h8 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e3] using he
    | succ l =>
     rw [g2]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*h8 tt rest)/64 =
       h8 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma H4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,b8 M pairs lanes w) (hlen:ws.length<=63) :
  O ws < 64^lanes.length /\
  ∀ l < lanes.length,a4 (O ws) l=d2 ws l/\d2 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [O,d2,y8],by simp [d2]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b8 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=k9 hwf_w
  have hadd:=E9 lanes.length w.c (O rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a4 (w.c+O rest) l=a4 w.c l+d2 rest l /\
   a4 w.c l+d2 rest l<=rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section LiveNB
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def d8:Bool->ℕ->Finset α->Prop
 | _,0,av=>goal ∈ av
 | nb,k+1,av=>d8 nb k av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,d8 nb k (insert z av)) \/
   (nb=true/\∃ a ∈ av,∃ z ∈ uop a,d8 false k (insert z av))
def e0:Bool->ℕ->Finset α->Finset α->Prop
 | _,0,av0,av=>av ⊆ av0
 | used,u+1,av0,av=>e0 used u av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,e0 used u (insert z av0) av) \/
   (used=true/\∃ a ∈ av0,∃ z ∈ uop a,e0 false u (insert z av0) av)
def I3:Bool->Finset α->α->Prop
 | false,A,z=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true,A,z=>∃ a,A={a}/\z ∈ uop a
def g5 (u:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,I3 bop uop u A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def d9:Bool->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nb,z::zs,s =>
   (∃ s',g5 bop uop false s z s'/\d9 nb zs s') \/
   (nb=true/\∃ s',g5 bop uop true s z s'/\d9 false zs s')
variable {bop uop goal}
theorem G5 {nb:Bool} {k n:ℕ} {av:Finset α} (h:d8 bop uop goal nb k av) (hle:k<=n) :
  d8 bop uop goal nb n av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact Or.inl ih
theorem B2 {k:ℕ} {av:Finset α} (h:d8 bop uop goal false k av) :
  d8 bop uop goal true k av:=by
 induction k generalizing av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem y4 {nb:Bool} {k:ℕ} {av1 av2:Finset α} (h:d8 bop uop goal nb k av1) (hsub:av1 ⊆ av2) :
  d8 bop uop goal nb k av2:=by
 induction k generalizing nb av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hnb,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hnb,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem A8 {used:Bool} {u:ℕ} {av0 av1 av2:Finset α}
  (h:e0 bop uop used u av0 av1) (hsub:av2 ⊆ av1):e0 bop uop used u av0 av2:=by
 induction u generalizing used av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hu,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hu,a,ha,z,hz,ih tail⟩)
theorem E8 {u:ℕ} {av0 av:Finset α} (h:e0 bop uop false u av0 av) :
  e0 bop uop true u av0 av:=by
 induction u generalizing av0 with
 | zero=>exact h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem F4 {nb:Bool} {u m:ℕ} {av0 av:Finset α}
  (hr:e0 bop uop (!nb) u av0 av) (hb:d8 bop uop goal nb m av) :
  d8 bop uop goal true (u+m) av0:=by
 have go:∀ (used nb':Bool) (u:ℕ) (av0:Finset α),
   (used=true->nb'=false) ->
   e0 bop uop used u av0 av->d8 bop uop goal nb' m av ->
   d8 bop uop goal (used||nb') (u+m) av0:=by
  intro used nb' u;induction u generalizing used with
  | zero =>
   intro av0 _ hr hb
   have hsub:=y4 hb hr
   rw [Nat.zero_add]
   cases used <;> cases nb' <;> simp only [Bool.false_or,Bool.true_or] at *
   . exact hsub
   . exact hsub
   . exact B2 hsub
   . exact hsub
  | succ u ih =>
   intro av0 hdisj hr hb
   rw [Nat.succ_add]
   rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨hu,a,ha,z,hz,tail⟩
   . exact Or.inl (ih used av0 hdisj skip hb)
   . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih used (insert z av0) hdisj tail hb⟩)
   . subst hu
     have hnb0:nb'=false:=hdisj rfl
     subst hnb0
     have htl:=ih false (insert z av0) (fun h=>Bool.noConfusion h) tail hb
     exact Or.inr (Or.inr ⟨rfl,a,ha,z,hz,htl⟩)
 have hres:=go (!nb) nb u av0 (by cases nb <;> simp) hr hb
 cases nb <;> simpa using hres
theorem E7 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:e0 bop uop used u av0 av) :
  e0 bop uop used (u+1) av0 av:=Or.inl h
theorem F0 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:e0 bop uop used u av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  e0 bop uop used (u+1) av0 (insert z av):=by
 induction u generalizing used av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hu,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hu,x,hx,w,hw,ih tail⟩)
theorem F1 {u:ℕ} {av0 av:Finset α} (h:e0 bop uop false u av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  e0 bop uop true (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨rfl,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem Bi {used:Bool} {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e0 bop uop used u av0 s) (hs:g5 bop uop false s z s') :
  e0 bop uop used (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact A8 (F0 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
theorem Bj {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e0 bop uop false u av0 s) (hs:g5 bop uop true s z s') :
  e0 bop uop true (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact A8 (F1 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem A9 {zs:List α} {s:Finset α} (h:d9 bop uop goal false zs s) :
  d9 bop uop goal true zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',hs,htl⟩ | ⟨hfl,_⟩
  . exact Or.inl ⟨s',hs,ih htl⟩
  . exact Bool.noConfusion hfl
theorem g8 {nb:Bool} {zs:List α} {s:Finset α}
  (h:d9 bop uop goal nb zs s):i6 bop uop goal zs s:=by
 induction zs generalizing nb s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨_,s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inr hok,hout,hs,rfl⟩,ih htl⟩
theorem Bh {zs:List α} {s:Finset α}
  (h:d9 bop uop goal false zs s):i6 bop (fun _=>∅) goal zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨hfl,_⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact Bool.noConfusion hfl
theorem F7 {nb:Bool} {k:ℕ} {av:Finset α} (h:d8 bop uop goal nb k av) :
  ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,d9 bop uop goal nb zs s:=by
 induction k generalizing nb av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hnb,a,ha,z,hz,tail⟩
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
      refine ⟨z::zs,Nat.succ_le_succ hlen,s,hs,Or.inl ⟨insert z rest,
       ⟨{a,b},rest,⟨a,b,hab,rfl,hz⟩,fun hm=>hzout (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [rest,Finset.insert_erase hzmem] using htr
  . subst hnb
    obtain ⟨zs,hlen,t,ht,htr⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,A9 htr⟩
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
      refine ⟨z::zs,Nat.succ_le_succ hlen,s,hs,Or.inr ⟨rfl,insert z rest,
       ⟨{a},rest,⟨a,rfl,hz⟩,fun hm=>hzout (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [rest,Finset.insert_erase hzmem] using htr
theorem Bn {nb:Bool} {zs:List α} {s:Finset α} (h:d9 bop uop goal nb zs s) :
  d8 bop uop goal nb zs.length s:=by
 induction zs generalizing nb s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩,htl⟩ |
         ⟨hnb,s',⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩,htl⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,y4 hb hsub⟩)
  . subst hnb
    have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    exact Or.inr (Or.inr ⟨rfl,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,y4 hb hsub⟩)
end LiveNB
section PorNB
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def w6 (u:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,I3 bop uop u A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def g0:Bool->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nb,ls,z::zs,s =>
   (∃ s',w6 bop uop false ls s z s'/\g0 nb z zs s') \/
   (nb=true/\∃ s',w6 bop uop true ls s z s'/\g0 false z zs s')
def j3:Bool->List ℕ->Finset ℕ->Finset ℕ->Prop
 | used,[],s0,s=>used=false/\s=s0
 | used,z::zs,s0,s =>
   (∃ sm,g5 bop uop false s0 z sm/\j3 used zs sm s) \/
   (used=true/\∃ sm,g5 bop uop true s0 z sm/\j3 false zs sm s)
variable {bop uop goal}
theorem k7 {nb:Bool} {ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:g0 bop uop goal nb ls zs s):d9 bop uop goal nb zs s:=by
 induction zs generalizing nb ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hnb,s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
  . exact Or.inl ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
  . exact Or.inr ⟨hnb,s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma Ch {u1 u2:Bool} {s0 s1 d6:Finset ℕ} {z1 z2:ℕ}
  (h1:g5 bop uop u1 s0 z1 s1) (h2:g5 bop uop u2 s1 z2 d6)
  (hnot:¬ w6 bop uop u2 z1 s1 z2 d6) :
  (∃ s' ⊆ s0,g5 bop uop u1 s' z1 d6) \/
  (z2 < z1/\∃ sm,g5 bop uop u2 s0 z2 sm/\g5 bop uop u1 sm z1 d6):=by
 rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,j2,hok2,hz2_1,hs1',hs2⟩
 have hne:z1≠z2:=fun he=>hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have hcond:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  hnot ⟨A2,j2,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1 ∉ A2:=fun hm=>hcond (Or.inr (Or.inl hm))
 have hlt:z2 < z1:=by
  have hle:z2<=z1:=Nat.le_of_not_lt (fun h=>hcond (Or.inr (Or.inr h)))
  omega
 have hz1_r2:z1 ∈ j2:=by
  have hm:z1 ∈ A2 ∪ j2:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
 let Q:=j2.erase z1
 have hz1_nQ:z1 ∉ Q:=Finset.notMem_erase z1 j2
 have hr2_eq:j2=insert z1 Q:=(Finset.insert_erase hz1_r2).symm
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
lemma Ci {u1 u2:Bool} {p:List ℕ} {s0 s1 d6:Finset ℕ} {z:ℕ}
  (hdisj:u1=true->u2=false)
  (h1:j3 bop uop u1 p s0 s1) (h2:g5 bop uop u2 s1 z d6) :
  j3 bop uop (u1||u2) (p++[z]) s0 d6:=by
 induction p generalizing u1 s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases u2
  . exact Or.inl ⟨d6,h2,rfl,rfl⟩
  . exact Or.inr ⟨rfl,d6,h2,rfl,rfl⟩
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu1,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu1
    have hu2:u2=false:=hdisj rfl
    subst hu2
    exact Or.inr ⟨rfl,sm,hs,ih (fun h=>Bool.noConfusion h) htr⟩
lemma Bg {used nb:Bool} {p q:List ℕ} {s0 s1:Finset ℕ}
  (hdisj:used=true->nb=false)
  (h1:j3 bop uop used p s0 s1) (h2:d9 bop uop goal nb q s1) :
  d9 bop uop goal true (p++q) s0:=by
 induction p generalizing used s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases nb
  . exact A9 h2
  . exact h2
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu
    have hnb0:nb=false:=hdisj rfl
    subst hnb0
    have htl:d9 bop uop goal false (p++q) sm:=by
     clear hdisj hs ih
     induction p generalizing sm with
     | nil=>rcases htr with ⟨_,rfl⟩;exact h2
     | cons y ps ihp =>
      rcases htr with ⟨sm',hs',htr'⟩ | ⟨hfl,_⟩
      . exact Or.inl ⟨sm',hs',ihp sm' htr'⟩
      . exact Bool.noConfusion hfl
    exact Or.inr ⟨rfl,sm,hs,htl⟩
lemma Bp {used:Bool} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:j3 bop uop used p s0 s) :
  e0 bop uop used p.length av0 s:=by
 have go:∀ (p:List ℕ) (u:ℕ) (u_pre u_rem:Bool) (s1 d6:Finset ℕ),
   (u_pre=true->u_rem=false) ->
   e0 bop uop u_pre u av0 s1->j3 bop uop u_rem p s1 d6 ->
   e0 bop uop (u_pre||u_rem) (u+p.length) av0 d6:=by
  intro p;induction p with
  | nil =>
   intro u u_pre u_rem s1 d6 _ hr htr
   rcases htr with ⟨rfl,rfl⟩
   simpa using hr
  | cons z p ih =>
   intro u u_pre u_rem s1 d6 hdisj hr htr
   rcases htr with ⟨sm,hst,htl⟩ | ⟨hu,sm,hst,htl⟩
   . have hr':=Bi hr hst
     have res:=ih (u+1) u_pre u_rem sm d6 hdisj hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . subst hu
     have hup:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj rfl))
     subst hup
     have hr':=Bj hr hst
     have res:=ih (u+1) true false sm d6 (fun _=>rfl) hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 have hres:=go p 0 false used s0 s (fun h=>Bool.noConfusion h) hsub h
 simpa using hres
lemma Bm {used:Bool} {L:List ℕ} {z1:ℕ} {s0 s:Finset ℕ}
  (h:j3 bop uop used (L++[z1]) s0 s) :
  ∃ u_pre u1 s_prev,(u_pre=true->u1=false)/\(u_pre||u1)=used /\
   j3 bop uop u_pre L s0 s_prev/\g5 bop uop u1 s_prev z1 s:=by
 induction L generalizing used s0 with
 | nil =>
  simp only [List.nil_append] at h
  rcases h with ⟨sm,hs1,hsm⟩ | ⟨hu,sm,hs1,hsm⟩
  . rcases hsm with ⟨rfl,rfl⟩
    exact ⟨false,false,s0,fun h=>Bool.noConfusion h,rfl,⟨rfl,rfl⟩,hs1⟩
  . subst hu;rcases hsm with ⟨_,rfl⟩
    exact ⟨false,true,s0,fun h=>Bool.noConfusion h,rfl,⟨rfl,rfl⟩,hs1⟩
 | cons w L ih =>
  rcases h with ⟨sm,hsw,htl⟩ | ⟨hu,sm,hsw,htl⟩
  . obtain ⟨u_pre,u1,s_prev,hdisj,hor,htr_p,hst1⟩:=ih htl
    exact ⟨u_pre,u1,s_prev,hdisj,hor,Or.inl ⟨sm,hsw,htr_p⟩,hst1⟩
  . subst hu
    obtain ⟨u_pre,u1,s_prev,_,hor,htr_p,hst1⟩:=ih htl
    have hu0:u_pre=false/\u1=false:=by cases u_pre <;> cases u1 <;> simp at hor ⊢
    obtain ⟨rfl,rfl⟩:=hu0
    exact ⟨true,false,s_prev,fun _=>rfl,rfl,Or.inr ⟨rfl,sm,hsw,htr_p⟩,hst1⟩
lemma Bx {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ d9 bop uop goal true zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,d9 bop uop goal true ys s')->¬ u7 ys full_zs) :
  ∀ (sfx pfx:List ℕ) (used:Bool) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   j3 bop uop used pfx s0 s ->
   d9 bop uop goal (!used) sfx s ->
   g0 bop uop goal (!used) (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx used s _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx used s heq_full hlen hreach htr
  have step_case:∀ (u2:Bool) (s_next:Finset ℕ),
    (used=true->u2=false) ->
    g5 bop uop u2 s z2 s_next ->
    d9 bop uop goal (!(used||u2)) sfx s_next ->
    w6 bop uop u2 (pfx.getLastD 0) s z2 s_next /\
    g0 bop uop goal (!(used||u2)) z2 sfx s_next:=by
   intro u2 s_next hdisj2 hst2 htr_tl
   have hpor2:w6 bop uop u2 (pfx.getLastD 0) s z2 s_next:=by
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
     rw [hp] at hreach
     obtain ⟨u_pre,u1,s_prev,hdisj1,hor1,hr_prev,hst1⟩:=Bm hreach
     rcases Ch hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:e0 bop uop u_pre prev_rev.reverse.length av0 s' :=
        A8 (Bp hs0 hr_prev) hs'sub
       have htr_short:d9 bop uop goal (!u_pre) (z1::sfx) s':=by
        subst hor1
        cases u1
        . refine Or.inl ⟨s_next,hst_short,?_⟩
          cases u_pre <;> cases u2 <;> simp at hdisj2 htr_tl ⊢
          . exact htr_tl
          . exact A9 htr_tl
          . exact htr_tl
        . have hup0:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj1 rfl))
          subst hup0
          simp at hdisj2 htr_tl
          subst hdisj2
          exact Or.inr ⟨rfl,s_next,hst_short,by simpa using htr_tl⟩
       have hb_tl:d8 bop uop goal (!u_pre) (1+sfx.length) s':=by
        simpa [Nat.add_comm] using Bn htr_short
       have hinv_u:e0 bop uop (!(!u_pre)) prev_rev.reverse.length av0 s':=by simpa using hr_av
       have hb_all:d8 bop uop goal true (prev_rev.reverse.length+(1+sfx.length)) av0 :=
        F4 hinv_u hb_tl
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=F7 hb_all
       have hlt_t:zs'.length < t:=by
        rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
       exact hmin_len zs' hlt_t s_w hs_w htr_w
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have htr_pair:d9 bop uop goal (!u_pre) (z2::z1::sfx) s_prev:=by
        subst hor1
        cases u_pre <;> cases u1 <;> cases u2 <;> simp at hdisj1 hdisj2 htr_tl ⊢
        . exact Or.inl ⟨sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
        . exact Or.inr ⟨rfl,sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
        . exact Or.inl ⟨sm,hst_a,Or.inr ⟨rfl,s_next,hst_b,htr_tl⟩⟩
        . exact Or.inl ⟨sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
       have htr_ys:d9 bop uop goal true ys s0 :=
        Bg (by cases u_pre <;> simp) hr_prev htr_pair
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:u7 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Bw prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':j3 bop uop (used||u2) (pfx++[z2]) s0 s_next :=
    Ci hdisj2 hreach hst2
   have heq':(pfx++[z2])++sfx=full_zs:=by simpa [List.append_assoc] using heq_full
   have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
   have htl_por:=ih (pfx++[z2]) (used||u2) s_next heq' hlen hreach' htr_tl
   rw [hlast'] at htl_por
   exact ⟨hpor2,htl_por⟩
  rcases htr with ⟨s_next,hst2,htr_tl⟩ | ⟨hnb,s_next,hst2,htr_tl⟩
  . have ⟨hpor2,htl_por⟩:=step_case false s_next (fun _=>rfl) hst2 (by simpa using htr_tl)
    exact Or.inl ⟨s_next,hpor2,by simpa using htl_por⟩
  . have hu0:used=false:=by cases used;rfl;simp at hnb
    subst hu0
    have ⟨hpor2,htl_por⟩:=step_case true s_next (fun h=>Bool.noConfusion h) hst2 (by simpa using htr_tl)
    exact Or.inr ⟨rfl,s_next,hpor2,by simpa using htl_por⟩
theorem Ck {k:ℕ} {av0:Finset ℕ} (h:d8 bop uop goal true k av0) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ av0,g0 bop uop goal true 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=F7 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,d9 bop uop goal true zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t<=k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,d9 bop uop goal true zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ d9 bop uop goal true zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Cy t (fun xs=>∃ s ⊆ av0,d9 bop uop goal true xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Bx hs hmin_len hlex_min zs [] false s rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end PorNB
section NB1Kernel
theorem Bk {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (nb:Bool) (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   d9 (b4 M) (c7 M) target nb zs s ->
   (∀ w ∈ s,d7 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>c3 M' w=true)).card<=zs.length /\
    d8 (b4 M') (c7 M') (target&&&M') nb m av:=by
 intro nb zs;induction zs generalizing nb with
 | nil =>
  intro s av htr hinv
  change s={target} at htr;subst htr
  have hnf:c3 M' target=false:=by
   cases h:c3 M' target
   . rfl
   . rcases (i1 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>c3 M' w=true)=∅:=by
   ext x;simp only [Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
   rintro rfl;simp [hnf]
  refine ⟨0,by simp [hfc],?_⟩
  rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hm
 | cons z zs ih =>
  intro s av htr hinv
  rcases htr with ⟨s',⟨A,rest,⟨a,b,hab,rfl,hz⟩,hout,hs,rfl⟩,htl⟩ |
          ⟨hnb,s',⟨A,rest,⟨a,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest:∀ w ∈ rest,d7 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>c3 M' w=true)).card <=
      (rest.filter (fun w=>c3 M' w=true)).card +
      (if c3 M' a=true then 1 else 0)+(if c3 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>c3 M' w=true))
      (rest.filter (fun w=>c3 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>c3 M' w=true)).card <=
       (if c3 M' a=true then 1 else 0)+(if c3 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>c3 M' w=true)).card =
      (rest.filter (fun w=>c3 M' w=true)).card+(if c3 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:c3 M' a=true->c3 M' b=true->c3 M' z=true:=by
     intro hfa hfb
     rw [i1] at hfa hfb ⊢
     simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [g4]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [g9]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:c3 M' a=true\/c3 M' b=true\/c3 M' z=true
    . have hz_in:d7 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (i1 M' a).mp hfa with h0 | h1
         . simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g4,h0];left;simp
           . rw [g9,h0,Nat.zero_or];exact hb_inv
         . simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g4,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [g9,h1,Nat.or_comm,m4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i1 M' b).mp hfb with h0 | h1
         . simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g4,h0];left;simp
           . rw [g9,h0,Nat.or_zero];exact ha_inv
         . simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g4,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [g9,h1,m4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i1 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d7 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih nb (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:c3 M' a <;> cases hfb:c3 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':c3 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':c3 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':c3 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases F5 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,d7 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih nb (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,d7 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases hinv_rest w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih nb (insert z rest) (insert (z&&&M') av) htl hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . subst hnb
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest:∀ w ∈ rest,d7 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:c3 M' z=c3 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,i1,i1,w7 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>c3 M' w=true)).card <=
      (rest.filter (fun w=>c3 M' w=true)).card+(if c3 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if c3 M' a=true then {a} else ∅)
      (rest.filter (fun w=>c3 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>c3 M' w=true)).card =
      (rest.filter (fun w=>c3 M' w=true)).card+(if c3 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:c3 M' a=true
    . have hz_in:d7 M' av (z&&&M'):=by
       rcases (i1 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d7 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,B2 hb'⟩
    . rcases F6 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,d7 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,B2 hb'⟩
      . have hinv':∀ w ∈ insert z rest,d7 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases hinv_rest w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) (insert (z&&&M') av) htl hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inr ⟨rfl,a',ha',z&&&M',hz',hb'⟩)⟩
lemma G0 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  (h:d9 (b4 M) (c7 M) target false zs (ws.map E.tt).toFinset) :
  b3 false ws=2^pairs.length - 1:=by
 have hm:=Bh h
 apply Nat.eq_of_testBit_eq;intro r
 rw [y6,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=E6 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (u0 M pairs[r].1 pairs[r].2) (fun _ _ hz=>False.elim (Finset.notMem_empty _ hz)) hm
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [m2 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c5 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [m2 (hwf w hw)] at hwr;simp [hr] at hwr
def k3 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c1 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def x0 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c1 (Nat.beq a.tt target)
    (c1 (Nat.beq b.tt target)
    (c1 (Nat.beq (Nat.land a.tt b.tt) target)
       (Nat.beq (Nat.lor a.tt b.tt) target))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d1 (Nat.land a.tt b.tt) fun ab =>
      d1 (Nat.lor a.tt b.tt) fun aob =>
       c1 (Nat.beq a.tt target)
       (c1 (Nat.beq b.tt target)
       (c1 (Nat.beq c.tt target)
       (c1 (Nat.beq (Nat.land ab c.tt) target)
       (c1 (Nat.beq (Nat.lor aob c.tt) target)
       (c1 (Nat.beq (Nat.lor ab c.tt) target)
       (c1 (Nat.beq (Nat.land aob c.tt) target)
       (c1 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (c1 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (c1 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
lemma F3 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:d9 (b4 M) (c7 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  k3 target ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=w2 hnd h
  simp [k3,ha]
 | cons z zs =>
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle;omega)
  subst hz0
  rcases h with ⟨s',⟨A,rest,⟨a,b,hab,rfl,hz⟩,hout,hs,rfl⟩,htl⟩ | ⟨hfl,_⟩
  . change insert z rest={target} at htl
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0:rest=∅:=by
     have hc:=congrArg Finset.card htl
     rw [Finset.card_insert_of_notMem hzr,Finset.card_singleton] at hc
     exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg:z=target:=Finset.singleton_injective (by simpa using htl)
    subst hzg
    have hs':(ws.map E.tt).toFinset={a,b}:=by simpa using hs
    have hlen:ws.length=2:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs',Finset.card_pair hab]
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
     simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [k3,e6,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [k3,e6,Bool.or_eq_true,Nat.beq_eq,e3];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [k3,e6,Bool.or_eq_true,Nat.beq_eq,d4];right;rw [h1,h2,Nat.or_comm,← he]
  . exact Bool.noConfusion hfl
lemma Cg {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:d9 (b4 M) (c7 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  x0 target ws=true:=by
 by_cases h1:zs.length<=1
 . have hr1:=F3 hnd h h1
   cases ws with
   | nil=>simp [k3] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [k3,x0] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [k3,e6,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [x0,e6,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h' | h'
      . exact Or.inr (Or.inr (Or.inl h'))
      . exact Or.inr (Or.inr (Or.inr h'))
     | cons _ _=>simp [k3] at hr1
 . have hlen2:zs.length=2:=by omega
   match zs,hlen2,h with
   | [z1,z2],_,h =>
    rcases h with ⟨s1,⟨A1,r1,⟨a,b,hab,rfl,hz1⟩,hout1,hs0,rfl⟩,htl1⟩ | ⟨hfl,_⟩
    . rcases htl1 with ⟨d6,⟨A2,j2,⟨u,v,huv,rfl,hz2⟩,hout2,hs1,rfl⟩,htl2⟩ | ⟨hfl,_⟩
      . change insert z2 j2={target} at htl2
        have hz2_nr2:z2 ∉ j2:=fun hm=>hout2 (hs1 ▸ Finset.mem_union_right _ hm)
        have hr2_0:j2=∅:=by
         have hc:=congrArg Finset.card htl2
         rw [Finset.card_insert_of_notMem hz2_nr2,Finset.card_singleton] at hc
         exact Finset.card_eq_zero.mp (by omega)
        subst hr2_0
        have hz2_eq:z2=target:=Finset.singleton_injective (by simpa using htl2)
        subst hz2_eq
        have hs1':insert z1 r1={u,v}:=by simpa using hs1
        have hz1_nr1:z1 ∉ r1:=fun hm=>hout1 (hs0 ▸ Finset.mem_union_right _ hm)
        have hr1_card:r1.card=1:=by
         have hc:=congrArg Finset.card hs1'
         rw [Finset.card_insert_of_notMem hz1_nr1,Finset.card_pair huv] at hc;omega
        obtain ⟨c,rfl⟩:=Finset.card_eq_one.mp hr1_card
        have hz1_nc:z1≠c:=fun he=>hz1_nr1 (he ▸ Finset.mem_singleton_self _)
        have huv_eq:({u,v}:Finset ℕ)={z1,c}:=by simpa using hs1'.symm
        have hz2_zc:z2 ∈ b4 M z1 c:=by
         have hu:u ∈ ({z1,c}:Finset ℕ):=huv_eq ▸ by simp
         have hv:v ∈ ({z1,c}:Finset ℕ):=huv_eq ▸ by simp
         simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
         rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
         . exact absurd rfl huv
         . exact hz2
         . exact z3 M u v ▸ hz2
         . exact absurd rfl huv
        have hcard_s:(ws.map E.tt).toFinset.card=ws.length:=by
         rw [List.toFinset_card_of_nodup hnd,List.length_map]
        by_cases hc_ab:c=a\/c=b
        ·
         have hs0':(ws.map E.tt).toFinset={a,b}:=by
          rw [hs0];ext x;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];rcases hc_ab with rfl | rfl <;> tauto
         have hlen:ws.length=2:=by rw [← hcard_s,hs0',Finset.card_pair hab]
         have hz2_simpl:z2=a\/z2=b\/z2=(a&&&b)\/z2=(a|||b):=by
          simp only [b4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2_zc
          rcases hz1.1 with hz1e | hz1e <;> rcases hc_ab with hce | hce <;> rcases hz2_zc.1 with he | he
          . right;right;left;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and];cases a.testBit i <;> cases b.testBit i <;> rfl
          . left;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and,Nat.testBit_or];cases a.testBit i <;> cases b.testBit i <;> rfl
          . right;right;left;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and];cases a.testBit i <;> cases b.testBit i <;> rfl
          . right;left;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and,Nat.testBit_or];cases a.testBit i <;> cases b.testBit i <;> rfl
          . left;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and,Nat.testBit_or];cases a.testBit i <;> cases b.testBit i <;> rfl
          . right;right;right;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_or];cases a.testBit i <;> cases b.testBit i <;> rfl
          . right;left;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and,Nat.testBit_or];cases a.testBit i <;> cases b.testBit i <;> rfl
          . right;right;right;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_or];cases a.testBit i <;> cases b.testBit i <;> rfl
         match ws,hlen,hs0' with
         | [x,y],_,hs0' =>
          have hxy_fs:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs0'
          have hxy:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
           have hx:x.tt ∈ ({a,b}:Finset ℕ):=hxy_fs ▸ by simp
           have hy:y.tt ∈ ({a,b}:Finset ℕ):=hxy_fs ▸ by simp
           simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
           have hne:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
           rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
          simp only [x0,e6,Bool.or_eq_true,Nat.beq_eq,e3,d4]
          rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . rcases hz2_simpl with he | he | he | he <;> simp [he]
          . rcases hz2_simpl with he | he | he | he
            . exact Or.inr (Or.inl he.symm)
            . exact Or.inl he.symm
            . exact Or.inr (Or.inr (Or.inl (by rw [Nat.and_comm,← he])))
            . exact Or.inr (Or.inr (Or.inr (by rw [Nat.or_comm,← he])))
        ·
         have hca:c≠a:=fun h=>hc_ab (Or.inl h)
         have hcb:c≠b:=fun h=>hc_ab (Or.inr h)
         have hlen3:ws.length=3:=by
          rw [← hcard_s,hs0]
          have h1:(({a,b}:Finset ℕ) ∪ {c})=insert c {a,b}:=by ext x;simp;tauto
          rw [h1,Finset.card_insert_of_notMem (by simp [hca,hcb]),Finset.card_pair hab]
         have h3:=F9 hnd hsub ht0 ht1 (g8 h) (by omega)
         match ws,hlen3,h3 with
         | [x,y,w],_,h3=>exact h3
      . exact Bool.noConfusion hfl
    . exact Bool.noConfusion hfl
def R2 (m60 guard:ℕ) (maxNext sz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt pz0:ℕ):Bool :=
 (d1 (Nat.xor m60 a.lo) fun zlo =>
  d1 (Nat.xor m60 a.hi) fun zhi =>
  d1 (Nat.land a.hi a.s1) fun zs0 =>
  d1 (Nat.lor (Nat.lor preCut0 (b3 false post)) zs0) fun baseZ0 =>
  x4 pre post fun r =>
   c1
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (next0 tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
      (Nat.beq baseZ0 m60))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (d1 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (next0 tt pza (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::a::r))
        (Nat.beq (Nat.lor baseZ0 a.s0) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))
def R3 (cell m60 guard:ℕ) (maxNext sz pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt:ℕ):Bool :=
 d1 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (R2 m60 guard maxNext sz next0 a preCut0 pre post tt pz0)
    (i8 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def z8 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E):Bool :=
 d1 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (R3 cell m60 guard maxNext sz pz next0 ws a preCut0 pre post tt)
   (t1 ls a.tt tt)
def D0 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (z8 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post))
  rem pre preCut0
def r5 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (preCut0:ℕ) (r post:List E):List l9 :=
 let tt:=Nat.xor cell a.tt
 if !t1 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !i8 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:E:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (b3 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def q3 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List l9
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  r5 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  q3 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
theorem Eq (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (preCut0:ℕ) (pre post:List E) :
  z8 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post =
   (r5 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any
    (fun s=>next0 s.ls s.pz s.ws):=by
 unfold z8 R3 R2 r5
 simp only [k5,g7,K5,e6]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases t1 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases i8 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,B6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem Ep (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut0,
   D0 cell m60 guard maxNext sz ls pz next0 ws rem pre preCut0 =
    (q3 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool)
   (D0 cell m60 guard maxNext sz ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (z8 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post)=_
  rw [g7,ih,Eq]
  simp only [q3,List.any_append]
  cases (r5 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
lemma Cz {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut0:ℕ) (post:List E) (c:l9),
   c ∈ r5 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut0 (b3 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ q3 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut0:=by
 intro l0;induction l0 with
 | nil=>intro acc accCut0 post c hc;simp only [List.nil_append,List.reverse_nil,r7,d4,Nat.or_zero] at hc ⊢;exact List.mem_append_left _ hc
 | cons x l0 ih =>
  intro acc accCut0 post c hc
  simp only [List.cons_append,q3,List.mem_append];right
  apply ih (x::acc) (Nat.lor accCut0 x.s0) post c
  simpa [List.reverse_cons,List.append_assoc,h5,c5,d4,Nat.or_assoc] using hc
structure I where
 nb:Bool
 ls:ℕ
 pz:ℕ
 ws:List E
def C5 (cell target m60 guard:ℕ) (nk:ℕ) (next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d1 (v4 ws) fun sz =>
  c1 (j7 target ws) (x3 cell m60 guard false (Nat.succ nk) sz ls pz next0 ws ws [] 0)
def C8 (cell target m60 guard:ℕ) (nk:ℕ)
  (next1 next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d1 (v4 ws) fun sz =>
  d1 (Nat.succ nk) fun maxNext =>
   c1 (j7 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (c1 (x3 cell m60 guard true maxNext sz ls pz next1 ws ws [] 0)
        (D0 cell m60 guard maxNext sz ls pz next0 ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false (x3 cell m60 guard false maxNext sz ls pz next1 ws ws [] 0)
      (Nat.beq (b3 false ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def u5 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool) :=
 Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
  (fun _ _ ws=>j7 target ws,fun _ _ ws=>j7 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
    (fun _ _ ws=>j9 target ngoal ws,fun _ _ ws=>k3 target ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
      (fun _ _ ws=>t0 cell target ngoal ws,fun _ _ ws=>x0 target ws)
      (fun k2 _ =>
       Prod.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
        (fun ih1 ih0 =>
         (C8 cell target m60 guard (Nat.succ (Nat.succ k2)) ih1 ih0,
          C5 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0))
        ih)
      k1)
    k)
def T (cell target ngoal m60 guard:ℕ) (nb:Bool) (k ls pz:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
  (u5 cell target ngoal m60 guard k).2
  (u5 cell target ngoal m60 guard k).1
  nb ls pz ws
def k4 (cell m60 guard:ℕ) (nk:ℕ) (st0:I):List I :=
 let sz:=v4 st0.ws
 let maxNext:=Nat.succ nk
 if st0.nb then
  if Nat.beq sz (Nat.succ maxNext) then
   if Nat.beq (b3 false st0.ws) m60 then
    (i4 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩)
   else []
  else
   (i4 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩) ++
   (q3 cell m60 guard maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
 else
  (i4 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
theorem H7 (cell target ngoal m60 guard:ℕ) (k:ℕ) (st0:I) :
  T cell target ngoal m60 guard st0.nb (k+3) st0.ls st0.pz st0.ws =
   (j7 target st0.ws||(k4 cell m60 guard (k+2) st0).any
    (fun s=>T cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)):=by
 cases hnb:st0.nb
 . unfold T k4
   simp only [hnb,Bool.false_eq_true,↓reduceIte]
   change C5 cell target m60 guard (k+2) (u5 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold C5
   simp only [k5,e6,H5,List.any_map,Function.comp_def]
 . unfold T k4
   simp only [hnb,↓reduceIte]
   change C8 cell target m60 guard (k+2)
    (u5 cell target ngoal m60 guard (k+2)).1
    (u5 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold C8
   simp only [k5,e6,g7,H5,Ep]
   congr 1
   cases Nat.beq (v4 st0.ws) (Nat.succ (Nat.succ (k+2)))
   . simp [List.any_append,List.any_map,Function.comp_def]
   . cases Nat.beq (b3 false st0.ws) m60 <;> simp [List.any_map,Function.comp_def]
theorem Cr (cell target ngoal m60 guard k:ℕ) (L:List I)
  (h1:L.all (fun s=>!j7 target s.ws)=true)
  (h2:(L.flatMap (k4 cell m60 guard (k+2))).all
   (fun s=>!T cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!T cell target ngoal m60 guard s.nb (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true];intro s hs
 rw [H7]
 have hng:j7 target s.ws=false:=by simpa using List.all_eq_true.mp h1 s hs
 rw [hng,Bool.false_or,Bool.not_eq_true']
 cases h:(k4 cell m60 guard (k+2) s).any (fun c=>T cell target ngoal m60 guard c.nb (k+2) c.ls c.pz c.ws)
 . rfl
 . exfalso
   obtain ⟨c,hc,hnc⟩:=List.any_eq_true.mp h
   have hm:c ∈ L.flatMap (k4 cell m60 guard (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=List.all_eq_true.mp h2 c hm
   simp [hnc] at this
def i5 (nb:Bool) (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a4 pz l<=62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   e0 (b4 M_l) (c7 M_l) (!nb) u (avM_fn M_l) av /\
   (∀ w ∈ ws,d7 M_l av (w.tt&&&M_l)) /\
   a4 pz l+lb_l+d2 ws l=32+u+k
lemma w4 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d8 (b4 p.1) (c7 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  (hinv:i5 nb avM_fn lanes k pz ws)
  (htr:d9 (b4 M) (c7 M) target nb zs (ws.map E.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f5 lanes.length=f5 lanes.length:=by
 rw [t6 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map E.tt).toFinset,d7 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Bk hsub_l ht0_l ht1_l nb zs (ws.map E.tt).toFinset av htr hav_fs
 have hb_all:=F4 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact hno (G5 hb_all (by omega))
 have hfc:=Cc hnd hwf hl
 omega
lemma Bq {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {nb:Bool} {k pz:ℕ} {ws r:List E} {a b nw:E} (isOr:Bool)
  (hwf_a:b8 M pairs lanes a) (hwf_b:b8 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ b4 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:i5 nb avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a4 pz l)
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
  i5 nb avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a4 pz0 l<=62 /\
   a4 pz0 l+a4 nw.c l=a4 pz l+a4 (a.c&&&b.c) l):=by
 have hac_bl:=k9 hwf_a
 have hbc_bl:=k9 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=w1 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact r3 (r3 hwf_a.ha.1 hwf_b.ha.1) (w1 hwf_a.hb.1)
  . exact r3 (w1 hwf_a.ha.1) (r3 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a4 nw.c l<=1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m3,w8]
  . exact Db h1 h2 h3 h4
  . exact Dd h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a4 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [m3]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (B9 h1 h2).1
 have hadd:=E9 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=g1 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=By hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,a4 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=a4 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a4 ((pz+(a.c&&&b.c)) - nw.c) l+a4 nw.c l=a4 pz l+a4 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hcz:=hzc_le1 l hl
  have hle_cz:a4 (a.c&&&b.c) l<=a4 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e0 (b4 M_l) (c7 M_l) (!nb) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),d7 M_l av' (w.tt&&&M_l)) /\
    a4 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d2 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d2 ws l=a4 a.c l+a4 b.c l+d2 r l:=by
   rw [G3 hperm l];simp only [d2,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d2 (nw::r) l=a4 nw.c l+d2 r l:=by
   simp only [d2,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:a4 a.c l=0/\a4 b.c l=0
  . rcases F5 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,E7 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:a4 (a.c&&&b.c) l=0:=by rw [m3,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,F0 hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:a4 (a.c&&&b.c) l=0:=by rw [m3,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a4 a.c l=1\/a4 b.c l=1:=by omega
    have hz_in:d7 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (i1 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g4,h0];left;simp
         . rw [g9,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g4,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [g9,h1,Nat.or_comm,m4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (i1 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g4,h0];left;simp
         . rw [g9,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g4,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [g9,h1,m4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Da hca1 hcb1).2 hone
      rw [m3] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=g1 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d2 (nw::b::r) l=a4 b.c l+d2 (nw::r) l:=by
    simp only [d2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g1 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d2 (nw::a::r) l=a4 a.c l+d2 (nw::r) l:=by
    simp only [d2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g1 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=g1 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d2 (nw::a::b::r) l=a4 a.c l+a4 b.c l+d2 (nw::r) l:=by
    simp only [d2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Bt {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (hwf_a:b8 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ c7 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:i5 true avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a4 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  i5 false avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a4 pz0 l<=62/\a4 pz0 l=a4 pz l - a4 a.c l):=by
 have hac_bl:=k9 hwf_a
 have hsub0:=g1 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e0 (b4 M_l) (c7 M_l) true u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),d7 M_l av' (w.tt&&&M_l)) /\
    a4 (pz - a.c) l+lb_l+d2 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d2 ws l=a4 a.c l+d2 r l:=by
   rw [G3 hperm l];simp only [d2,List.map_cons,List.sum_cons]
  have hsum_nwr:d2 (nw::r) l=a4 a.c l+d2 r l:=by
   simp only [d2,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:a4 a.c l=0
  . rcases F6 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,E8 (E7 hr_av),?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,F1 hr_av ha' hz',?_,by omega⟩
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
  . have hca1':a4 a.c l=1:=by omega
    have hz_in:d7 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,w7 (hL_sub _ hmem)]
     rcases (i1 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,av,E8 hr_av,?_,by omega⟩
    intro w hw;simp only [List.mem_cons] at hw
    rcases hw with rfl | hwa | hrw
    . exact hz_in
    . rw [hwa];exact hav_ws a ha_in
    . exact hav_ws w (hr_in w hrw)
 refine ⟨?_,hsub0.1,fun l hl=>⟨by rw [hsub0.2 l hl];have:=(hinv.2 l hl).1;omega,hsub0.2 l hl⟩⟩
 cases keepA <;> simp only [↓reduceIte,Bool.false_eq_true]
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨by rw [hsub0.2 l hl];have:=(hinv.2 l hl).1;omega,u',av',hr',
    fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsa:=g1 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d2 (nw::a::r) l=a4 a.c l+d2 (nw::r) l:=by
    simp only [d2,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Dk {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d8 (b4 p.1) (c7 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k ls pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b8 M pairs lanes w)
  (hinv:i5 nb avM_fn lanes (k+3) pz ws)
  (hpor:g0 (b4 M) (c7 M) target nb ls zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k+3) (hng:ws.map E.tt≠[target]) :
  ∃ c ∈ k4 M (2^pairs.length - 1) (f5 lanes.length) (k+2) ⟨nb,ls,pz,ws⟩,
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b8 M pairs lanes w) /\
    i5 c.nb avM_fn lanes (k+2) c.pz c.ws /\
    g0 (b4 M) (c7 M) target c.nb c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=k7 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=w2 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  have hge32:∀ l < lanes.length,32<=a4 pz l :=
   (t6 lanes.length pz hinv.1).mp (w4 hL_ok hnd hwf hinv htr hle)
  let m60:=2^pairs.length - 1
  let gd:=f5 lanes.length
  rcases hpor with ⟨s',⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
           ⟨hnb,s',⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩
  . have htl_tr:=k7 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=k8 (g8 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
      (cws.map E.tt).Nodup->(∀ w ∈ cws,b8 M pairs lanes w) ->
      (cws.map E.tt).toFinset=insert z rest ->
      (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
      ⟨cls,cpz,cws⟩ ∈ p0 m60 chkT chkS cls cpz cws:=by
     intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
     unfold p0;cases chkT
     . simp only [Bool.false_eq_true,↓reduceIte]
       cases chkS
       . simp
       . have hd:=B0 hp hnc hwfc (hfc ▸ g8 htl_tr) hle' (hS rfl)
         simp [hd,m60]
     . have h0:=t7 hp hnc hwfc (hfc ▸ g8 htl_tr) hle' (hT rfl)
       simp [h0,m60]
    have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have hb_mem:b_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
    obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
    have hwab:wa≠wb:=fun he=>hab_tt (congrArg E.tt he)
    have go:∀ {d:Bool} {a b:E} {l0 l1 post:List E},
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map E.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ b4 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,b8 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->b3 d cws=m60) ->
      ∃ c ∈ i4 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b8 M pairs lanes w) /\
        i5 nb avM_fn lanes (k+2) c.pz c.ws /\
        g0 (b4 M) (c7 M) target nb c.ls zs' (c.ws.map E.tt).toFinset:=by
     intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
     let r:=l0++l1++post
     have hperm:ws.Perm (a::b::r):=by
      rw [hws]
      have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle
      have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have hnd_abr:((a::b::r).map E.tt).Nodup:=(hperm.map E.tt).nodup_iff.mp hnd
     have ha_nr:a.tt ∉ r.map E.tt:=fun hm=>(List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
     have hb_nr:b.tt ∉ r.map E.tt:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
     have hr_nd:(r.map E.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
     have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp hnd_abr).1 (by simp [he])
     have hr_len:ws.length=r.length+2:=by simpa using hperm.length_eq
     have hwf_a:b8 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:b8 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,b8 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:i8 M z ws=true :=
      G2 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:q4 ls a.tt b.tt z=true:=Eo ls a.tt b.tt z hpor_ab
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
     let nw:E:=⟨z,zlo,zhi,zs0,zs1,za,zb,zc⟩
     have hwf_nw:b8 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact Fg hwf_a hwf_b
      . subst hz_eq;exact Kk hwf_a hwf_b
     have henne:∀ v,v ∈ r.map E.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v
      have hbase:(ws.map E.tt).toFinset=insert a.tt (insert b.tt (r.map E.tt).toFinset):=by
       ext x;simp [(hperm.map E.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map E.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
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
     have hli:=Bq (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,b8 M pairs lanes w) /\
       (cws.map E.tt).toFinset=insert z rest/\cws.length<=k+3:=by
      have hz_nr:z ∉ r.map E.tt:=fun hm=>hzr (henne z |>.mp hm).1
      have hz_na:z≠a.tt:=fun he=>hout (hset ▸ by simp [he])
      have hz_nb:z≠b.tt:=fun he=>hout (hset ▸ by simp [he])
      cases hka:keepA <;> cases hkb:keepB
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::r).map E.tt).Nodup:=List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
        have hfs_c:((nw::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have hlen_c:(nw::r).length<=k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::r,pz0,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::b::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_nb,hz_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩
        have hfs_c:((nw::b::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=b.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h1⟩)
        have hlen_c:(nw::b::r).length<=k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
        have hfs_c:((nw::a::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have hlen_c:(nw::a::r).length<=k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::b::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nb,hz_nr],List.nodup_cons.mpr ⟨by simp [hab',ha_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩⟩
        have hfs_c:((nw::a::b::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . by_cases h2:v=b.tt
             . exact Or.inr (Or.inr (Or.inl h2))
             . exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
        have hlen_c:(nw::a::b::r).length<=k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
     obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:=h_cws_def
     have hstep_inv':i5 nb avM_fn lanes (k+2) cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=w4 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [t6 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(t6 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hac_bl:=k9 hwf_a;have hbc_bl:=k9 hwf_b
      have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
      have h31_all:∀ j < lanes.length,31<=a4 pz0 j:=by
       intro j hj
       have hrel:a4 pz0 j+a4 nw.c j=a4 pz j+a4 (a.c&&&b.c) j:=(hli.2.2 j hj).2
       have h32:=hge32 j hj
       have hzc1:a4 nw.c j<=1:=((k9 hwf_nw).2 j hj).1
       omega
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcpz_eq <;> rw [hcpz_eq] at h32c
      . exact h32c
      . have hsb:=g1 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsb.2 l hl] at h32c;omega
      . have hsa:=g1 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
      . have hsa:=g1 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        have hsab:=g1 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
         rw [hsa.2 j hj];have:=h31_all j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsab.2 l hl,hsa.2 l hl] at h32c;omega
     have hcut:b3 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (b3 d l0)) (b3 d l1)) (b3 d post)=b3 d r:=by
      simp [r,G8,Nat.or_assoc]
     have hmem_one:⟨z,cpz,cws⟩ ∈ i9 M m60 gd d (k+3) ws.length ls pz ws a b (c5 d a) (c5 d b)
       (Nat.lor (Nat.lor 0 (b3 d l0)) (b3 d l1)) (j1 (l0.reverse++[]) l1.reverse post) post isOr:=by
      have hr_of:j1 (l0.reverse++[]) l1.reverse post=r:=by simp [j1,r,List.append_assoc]
      rw [hr_of]
      unfold i9
      have htt_eq:(if isOr=true then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       rw [hz_eq];cases isOr <;> rfl
      have hpor':q4 ls a.tt b.tt z=true:=hpor_b
      have hpz0_eq':Nat.sub (Nat.add pz (Nat.land a.c b.c))
        (Nat.lor (if isOr=true then Nat.land a.a b.a else Nat.lor a.a b.a)
         (if isOr=true then Nat.lor a.b b.b else Nat.land a.b b.b))=pz0:=by
       simp only [pz0,nw,zc,za,zb];cases isOr <;> rfl
      have hpz0_gd':Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      simp only [htt_eq,hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0_eq',hpz0_gd',hfr]
      have hnw_eq:(⟨z,if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
        if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
        Nat.land (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
         (Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
        Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
         (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
        if isOr=true then Nat.land a.a b.a else Nat.lor a.a b.a,
        if isOr=true then Nat.lor a.b b.b else Nat.land a.b b.b,
        Nat.lor (if isOr=true then Nat.land a.a b.a else Nat.lor a.a b.a)
         (if isOr=true then Nat.lor a.b b.b else Nat.land a.b b.b)⟩:E)=nw:=by
       cases isOr <;> rfl
      have hbz_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b3 d l0)) (b3 d l1)) (b3 d post))
        (if d=true then
         Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else
         Nat.land (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
           (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        c5 d nw|||b3 d r:=by
       rw [hbase_cut,d4,Nat.or_comm];cases d <;> cases isOr <;> rfl
      simp only [List.mem_append,hnw_eq,hbz_eq]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq <;> subst hcws_eq hcpz_eq
      . left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (c5 d nw|||b3 d r) m60=true:=by simpa [Nat.beq_eq,h5] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc
         (fun h=>Bool.noConfusion h)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c5 d nw|||b3 d r) (c5 d b)) m60=true:=by
         rw [Nat.beq_eq];rw [h5,h5] at hcut
         rw [d4,Nat.or_assoc,Nat.or_comm (b3 d r) (c5 d b)];exact hcut
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c5 d nw|||b3 d r) (c5 d a)) m60=true:=by
         rw [Nat.beq_eq];rw [h5,h5] at hcut
         rw [d4,Nat.or_assoc,Nat.or_comm (b3 d r) (c5 d a)];exact hcut
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . right
        have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        simp only [hle_b,hgd_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq (Nat.succ ws.length) (k+3)) (d&&Nat.beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
     have hmem_out:⟨z,cpz,cws⟩ ∈ i4 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ i4 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Cb l0 [] 0 l1 post ⟨z,cpz,cws⟩
       cases isOr
       . exact Or.inl hmem_one
       . exact Or.inr hmem_one
      rwa [← hws] at htmp
     exact ⟨⟨z,cpz,cws⟩,hmem_out,zs',hle',hnc,hwfc,hstep_inv',hfc ▸ htl_por⟩
    have hpor_pair:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases hpor_c with h0 | hm | hlt
     . exact Or.inl h0
     . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
       rcases hm with h | h
       . exact Or.inr (Or.inl h)
       . exact Or.inr (Or.inr (Or.inl h))
     . exact Or.inr (Or.inr (Or.inr hlt))
    unfold k4;simp only [K4]
    cases hnb:nb
    . simp only [Bool.false_eq_true,↓reduceIte]
      have hcut_m:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,b8 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->b3 false cws=m60 :=
       fun _ _ hwfc hfc=>G0 hp hwfc (hfc ▸ (hnb ▸ htl_tr))
      obtain ⟨l0,l1,post,hws | hws⟩:=C2 hwa_in hwb_in hwab
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (z3 M wa.tt wb.tt ▸ hz) (by tauto) hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
    . simp only [↓reduceIte]
      split_ifs with htight hcut0
      . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
        have hcut_child:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,b8 M pairs lanes w) ->
          (cws.map E.tt).toFinset=insert z rest->b3 false cws=m60:=by
         intro cws hnc hwfc hfc
         have hwr:ws.length<=rest.card+2:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
          have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
          have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have hclen:cws.length=k+3:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr];omega
         exact t7 hp hnc hwfc (hfc ▸ g8 htl_tr) hle' hclen
        obtain ⟨l0,l1,post,hws | hws⟩:=C2 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (z3 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . exfalso
        have h0:=t7 hp hnd hwf (g8 htr) hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      . obtain ⟨l0,l1,post,hws | hws⟩:=C2 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair
           (fun _ _ hwfc hfc=>t8 hp hwfc (hfc ▸ g8 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (z3 M wa.tt wb.tt ▸ hz) (by tauto)
           (fun _ _ hwfc hfc=>t8 hp hwfc (hfc ▸ g8 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
  . subst hnb
    have htl_tr:=k7 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=k8 (g8 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
    have hz_props:=Finset.mem_filter.mp hz
    have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
    have hws_le:ws.length<=k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
     have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
    have hfr:i8 M z ws=true :=
     G2 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
    have hpor_u:t1 ls a.tt z=true:=Ea ls a.tt z (by
     rcases hpor_c with h0 | hm | hlt
     . exact Or.inl h0
     . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
     . exact Or.inr (Or.inr hlt))
    obtain ⟨l0,post,hws⟩:=List.append_of_mem ha_in
    let r:=l0++post
    have hperm:ws.Perm (a::r):=by rw [hws];exact List.perm_middle
    have hnd_ar:((a::r).map E.tt).Nodup:=(hperm.map E.tt).nodup_iff.mp hnd
    have ha_nr:a.tt ∉ r.map E.tt:=(List.nodup_cons.mp hnd_ar).1
    have hr_nd:(r.map E.tt).Nodup:=(List.nodup_cons.mp hnd_ar).2
    have hr_len:ws.length=r.length+1:=by simpa using hperm.length_eq
    have hwf_a:b8 M pairs lanes a:=hwf a ha_in
    have hwf_r:∀ w ∈ r,b8 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
    let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
    have hwf_nw:b8 M pairs lanes nw:=by
     subst hzeq
     exact Fh (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
    have henne:∀ v,v ∈ r.map E.tt<->v ∈ rest/\v≠a.tt:=by
     intro v
     have hbase:(ws.map E.tt).toFinset=insert a.tt (r.map E.tt).toFinset:=by
      ext x;simp [(hperm.map E.tt).mem_iff]
     have he:v ∈ insert a.tt (r.map E.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← hbase,← hs]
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
    have hli:=Bt (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
    have hstep_inv:=hli.1
    have hpz0_lt:=hli.2.1
    have hz_nr:z ∉ r.map E.tt:=fun hm=>hzr (henne z |>.mp hm).1
    have hz_na:z≠a.tt:=fun he=>hout (hs ▸ by simp [he])
    let cws:=if keepA then nw::a::r else nw::r
    let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
    have hnd_c:(cws.map E.tt).Nodup:=by
     cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
     . exact List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
     . exact List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
    have hwfc:∀ w ∈ cws,b8 M pairs lanes w:=by
     cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
     . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw
     . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw
    have hfc:(cws.map E.tt).toFinset=insert z rest:=by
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
    have hlen_c:cws.length<=k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfc,Finset.card_insert_of_notMem hzr];omega
    have hcpz_gd:cpz&&&gd=gd:=w4 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
    have hpz0_gd:(pz - a.c)&&&gd=gd:=by
     rw [t6 lanes.length (pz - a.c) hpz0_lt]
     intro l hl
     have h32c:=(t6 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
     cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
     . exact h32c
     . have hac_bl:=k9 hwf_a
       have hsa:=g1 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
        (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
       rw [hsa.2 l hl] at h32c;omega
    have hcut0:b3 false cws=m60:=G0 hp hwfc (hfc ▸ htl_tr)
    have hbase_cut0:Nat.lor (Nat.lor 0 (b3 false l0)) (b3 false post)=b3 false r:=by
     simp [r,G8]
    have hun:⟨z,cpz,cws⟩ ∈ r5 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (b3 false l0)) r post:=by
     unfold r5
     have hpor':t1 ls a.tt (Nat.xor M a.tt)=true:=by simpa [v2,← hzeq] using hpor_u
     have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
     have hfr':i8 M (Nat.xor M a.tt) ws=true:=by simpa [v2,← hzeq] using hfr
     simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
     have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩:E)=nw:=by
      simp [nw,hzeq]
     have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (b3 false l0)) (b3 false post)) (Nat.land a.hi a.s1)=c5 false nw|||b3 false r:=by
      rw [hbase_cut0,d4,Nat.or_comm];rfl
     rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
     cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
     . left
       have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
       have hcut_b:Nat.beq (c5 false nw|||b3 false r) m60=true:=by simpa [Nat.beq_eq,h5] using hcut0
       simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     . right
       have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
       have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
       have hcut_b:Nat.beq (Nat.lor (c5 false nw|||b3 false r) a.s0) m60=true:=by
        rw [Nat.beq_eq];rw [h5,h5] at hcut0;simp only [c5] at hcut0
        change (nw.s0|||b3 false r)|||a.s0=m60
        rw [Nat.or_assoc,Nat.or_comm (b3 false r) a.s0];exact hcut0
       simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
    have hmem_un:⟨z,cpz,cws⟩ ∈ q3 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
     have htmp:⟨z,cpz,cws⟩ ∈ q3 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
      apply Cz l0 [] 0 post ⟨z,cpz,cws⟩
      simpa [r] using hun
     rwa [← hws] at htmp
    unfold k4;simp only [K4,↓reduceIte]
    have hne_cap:Nat.beq ws.length (k+4)=false:=by
     cases hb:Nat.beq ws.length (k+4)
     . rfl
     . have:=Nat.beq_eq.mp hb;omega
    simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
    exact ⟨⟨false,z,cpz,cws⟩,List.mem_append_right _ (List.mem_map.mpr ⟨⟨z,cpz,cws⟩,hmem_un,rfl⟩),
     zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem Ct {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d8 (b4 p.1) (c7 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,b8 M pairs lanes w) ->
   i5 nb avM_fn lanes k pz ws ->
   g0 (b4 M) (c7 M) target nb ls zs (ws.map E.tt).toFinset ->
   zs.length<=k ->
   T M target (M^^^target) (2^pairs.length - 1) (f5 lanes.length) nb k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=w2 hnd hpor
  cases nb <;> simp [T,u5,H2,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . exact F3 hnd (k7 hpor) hle
   . exact F8 hnd (g8 (k7 hpor)) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . exact Cg hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (k7 hpor) hle
    . exact F9 hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (g8 (k7 hpor)) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    have hst:=H7 M target (M^^^target) (2^pairs.length - 1) (f5 lanes.length) k ⟨nb,ls,pz,ws⟩
    rw [hst,Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [H2,hg]
    . right;rw [List.any_eq_true]
      obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Dk hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c,hc,ih c.nb c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
end NB1Kernel
section CircP
def d3:ℕ:=36
def d0:ℕ:=68719476735
def e1:ℕ:=5551942363
lemma Dx:d0=2^d3 - 1:=by decide +kernel
lemma m6 (r:ℕ):d0.testBit r=decide (r < d3):=by
 rw [Dx,Nat.testBit_two_pow_sub_one]
def H8:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Pq (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def l7:List (List Bool):=H8.map Pq
def F:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def D5 (M:ℕ):Finset ℕ:=(F.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def u8 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (e7 pairs w.tt)&&Nat.beq w.hi (e8 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (h7 w.tt lanes)&&Nat.beq w.b (h8 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def v7 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=e7 pairs w
 let hi:=e8 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=h7 w lanes
 let b:=h8 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def i7:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then i7 xs acc else i7 xs (x::acc)
lemma H1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:u8 M pairs lanes w=true):b8 M pairs lanes w:=by
 unfold u8 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e3,d4,v2] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Cd w.tt lanes
 . rw [hb];exact Ce w.tt lanes
def e9 (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def b9 (E:List (List Bool)) (i:ℕ):ℕ:=l8 (E.map fun w=>w.getD i false)
theorem De (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem j4 (E:List (List Bool)) (i r:ℕ) :
  (b9 E i).testBit r=(E.getD r []).getD i false:=by
 rw [b9,B7,De]
theorem C1 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem C0 {E:List (List Bool)} {r:ℕ} (h:E.length<=r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Dg {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (e9 w g).getD i false=w.getD i false:=by
 simp only [e9,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Df {w:List Bool} {g:Gate} :
  (e9 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [e9,List.getD_eq_getElem?_getD]
theorem G9 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>e9 w g)).getD r []=if r < E.length then e9 (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem C6 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):b9 (E.map (fun w=>e9 w g)) i=b9 E i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j4,j4,G9]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Dg (by rw [hl _ (C1 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [C0 (Nat.le_of_not_lt h)]
theorem Dl {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L<=i):b9 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j4,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (C1 h)];exact hi)
 . rw [C0 (Nat.le_of_not_lt h)];rfl
theorem Ec {E:List (List Bool)} (hN:E.length=d3) (i r:ℕ) (hr:d3<=r) :
  (b9 E i).testBit r=false:=by
 rw [j4,C0 (by omega)];rfl
lemma H6 {x:ℕ} (hx:∀ r,d3<=r->x.testBit r=false):x&&&d0=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,m6]
 by_cases h:r < d3 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma I1 {x:ℕ} (hx:∀ r,d3<=r->x.testBit r=false):x|||d0=d0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,m6]
 by_cases h:r < d3 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def C7 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem l6 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d3) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < d3->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (d3<=r->z.testBit r=false)) :
  b9 (E.map (fun w=>e9 w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j4,G9]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Df (w:=E.getD r []) (g:=g)
   rw [hl _ (C1 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def x2 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>e9 w g)) E
theorem Dq (gs:List Gate) :
  ∀ E,x2 gs E=E.map (fun w=>gs.foldl e9 w):=by
 induction gs with
 | nil=>intro E;simp [x2]
 | cons g gs ih=>intro E;show x2 gs (E.map (fun w=>e9 w g))=_;rw [ih,List.map_map];rfl
lemma Ng:l7.length=d3:=by decide +kernel
lemma K3:∀ w ∈ l7,w.length=12:=by decide +kernel
lemma B4:e1≠0/\e1≠d0/\e1&&&d0=e1:=by decide +kernel
lemma Ef:(List.range 12).all (fun i =>
  let x:=b9 l7 i
  Nat.beq x 0||Nat.beq x d0||(F.map (fun u=>Nat.land u d0)).contains x)=true:=by decide +kernel
lemma Ee:l8 (H8.map (fun p=>(5551942363:ℕ).testBit (6*p.1.val+p.2.val)))=e1:=by decide +kernel
def m5 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Cp (i j w k:Nat) :
  (m5 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [m5]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m5,if_pos h] using h
   . simp only [m5,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m5,if_pos h] using h.symm
   . simp only [m5,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold m5
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def e2:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>m5 i j (e2 xs w)
def B5:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (B5 xs)
theorem w3 (xs:List (Nat×Nat)) (w k:Nat) :
  (e2 xs w).testBit k=w.testBit (B5 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Cp i j _ k).trans (ih _)
theorem Cn (xs:List (Nat×Nat)):Function.Injective (e2 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(B5 xs).surjective k
 simpa only [w3] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Cm (xs:List (Nat×Nat)) (a b:Nat) :
  e2 xs (a&&&b)=e2 xs a&&&e2 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w3,Nat.testBit_land]
theorem Cu (xs:List (Nat×Nat)) (a b:Nat) :
  e2 xs (a|||b)=e2 xs a|||e2 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w3,Nat.testBit_lor]
theorem Co (xs:List (Nat×Nat)) (a b:Nat) :
  e2 xs (a^^^b)=e2 xs a^^^e2 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w3,Nat.testBit_xor]
theorem Cf (xs:List (Nat×Nat)):e2 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [w3]
def e4 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def u4:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::u4 xs (am/2) else u4 xs (am/2)
def B (am:ℕ):List ℕ:=u4 F am
theorem Dt {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):e4 M A ⊆ e4 M A':=by
 intro x hx
 simp only [e4,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem G7 (L:List ℕ):∀ (am a:ℕ),a ∈ u4 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [u4] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [u4] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
def d5 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def U (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=j8 M target (List.range d3)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (i7 raw []).map (v7 pairs lanes)
def m7 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ):Bool :=
 let pairs:=j8 M target (List.range d3)
 Nat.beq (Nat.land M d0) M &&
 Nat.beq target (Nat.land e1 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f5 lanes.length) &&
 Nat.beq binit (j5 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e1 p.1) 0&&!Nat.beq (Nat.land e1 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K)) &&
 decide (inpw.map E.tt).Nodup &&
 inpw.all (u8 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
theorem Cl (M:ℕ) (p:List E->Bool) (L:List (List E)) :
  L.filter (fun l=>d5 M [] l&&p l)=L.filter p:=by
 have h:(fun l=>d5 M [] l&&p l)=p:=by
  funext l;simp [d5]
 rw [h]
def Y (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=j8 M target (List.range d3)
 Nat.beq (Nat.land M d0) M &&
 Nat.beq target (Nat.land e1 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f5 lanes.length) &&
 Nat.beq binit (j5 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e1 p.1) 0&&!Nat.beq (Nat.land e1 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
theorem Cv (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ) :
  m7 M target ngoal m60 guard binit K lanes inpw A =
   (Y M target ngoal m60 guard binit K lanes &&
   decide (inpw.map E.tt).Nodup &&
   inpw.all (u8 M (j8 M target (List.range d3)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem G6:∀ (xs acc:List ℕ) (y:ℕ),y ∈ i7 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [i7]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [i7,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [i7,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Cx:∀ (xs acc:List ℕ),acc.Nodup->(i7 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [i7];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [i7,if_pos hc];exact ih acc h
  . rw [i7,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Nh (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(v7 pairs lanes w).tt=w:=rfl
theorem Dp (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (v7 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Nh]
theorem H3 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (U M target lanes A).map E.tt =
   i7 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Dp _ _ _
theorem Dn {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  u8 M pairs lanes (v7 pairs lanes y)=true:=by
 have e:u8 M pairs lanes (v7 pairs lanes y) =
   (Nat.beq (Nat.land y M) y&&!Nat.beq y 0&&!Nat.beq y M &&
   Nat.beq (e7 pairs y) (e7 pairs y)&&Nat.beq (e8 pairs y) (e8 pairs y) &&
   Nat.beq (Nat.xor (e7 pairs y) (e8 pairs y)) (Nat.xor (e7 pairs y) (e8 pairs y)) &&
   Nat.beq (Nat.land (e7 pairs y) (Nat.xor (e7 pairs y) (e8 pairs y)))
    (Nat.land (e7 pairs y) (Nat.xor (e7 pairs y) (e8 pairs y))) &&
   Nat.beq (h7 y lanes) (h7 y lanes)&&Nat.beq (h8 y lanes) (h8 y lanes) &&
   Nat.beq (Nat.lor (h7 y lanes) (h8 y lanes))
    (Nat.lor (h7 y lanes) (h8 y lanes))):=rfl
 rw [e,hy,h0,h1]
 simp [Nat.beq_refl]
theorem H0 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ U M target lanes A) :
  ∃ x ∈ A,w=v7 (j8 M target (List.range d3)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [U,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(G6 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem y5 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:Y M target ngoal m60 guard binit K lanes=true) :
  m7 M target ngoal m60 guard binit K lanes (U M target lanes A) A=true:=by
 rw [Cv,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [H3];exact Cx _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=H0 hw
   exact Dn (by rw [e3,e3,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((U M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [H3]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (G6 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=H0 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem G {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=Dv ha hl
theorem a1 {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem a2 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem a9 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=a1 (a1 h)
theorem b2 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=a2 (a1 h)
theorem b5 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=a1 (a2 h)
theorem a7 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=a2 (a2 h)
def z6 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
def J (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (e2 xs M) M' &&
 Nat.beq (e2 xs (Nat.land e1 M)) (Nat.land e1 M') &&
 let L1:=(z6 M A).map (e2 xs)
 let y2:=z6 M' A'
 L1.all (fun x=>y2.contains x)&&y2.all (fun x=>L1.contains x)
theorem Bl {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ z6 M A<->x ∈ e4 M A:=by
 simp only [z6,e4,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',e3]
 have hne:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (Nat.beq_eq.mp hb) h
 simp only [hne]
theorem Bs {l inpw:List E}
  (hsub:l.Sublist inpw) (hnd:(inpw.map E.tt).Nodup)
  (hcov:∀ x ∈ inpw,x.tt ∈ l.map E.tt):l=inpw:=by
 have hle:inpw.length<=l.length:=by
  have hcard:(inpw.map E.tt).toFinset.card<=(l.map E.tt).toFinset.card :=
   Finset.card_le_card (fun y hy=>List.mem_toFinset.mpr (by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hy)
    exact hcov x hx))
  rw [List.toFinset_card_of_nodup hnd,List.length_map] at hcard
  exact hcard.trans ((List.toFinset_card_le _).trans (by simp))
 exact List.Sublist.eq_of_length hsub (Nat.le_antisymm hsub.length_le hle)
section CircPNB
def h6 (g:Gate):Bool :=
 match g.op with
 | .not=>true
 | _=>false
theorem Br (C:Circuit) :
  PEqualNP.NotBracket.notCount C=(C.gates.filter h6).length:=by
 unfold PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 rcases g with ⟨op,ins⟩
 cases op <;> rfl
theorem Dc {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d3) (av:Finset ℕ) (hinv:∀ i,d7 d0 av (b9 E i))
  (g:Gate) (hg:C7 g) :
  ∃ z,(d7 d0 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ b4 d0 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ c7 d0 a)) /\
   b9 (E.map (fun w=>e9 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Ec hN
 have hmk:∀ r,d3<=r->d0.testBit r=false:=fun r hr=>by rw [m6];simp;omega
 have hmk':∀ r,r < d3->d0.testBit r=true:=fun r hr=>by rw [m6];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d0,Or.inl (Or.inr (Or.inl rfl)),l6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),l6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨d0,Or.inl (Or.inr (Or.inl rfl)),l6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨b9 E i,Or.inl (hinv i),l6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j4,GateOp.eval],hi i r⟩
  . refine ⟨b9 E i,Or.inl (hinv i),l6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j4,GateOp.eval],hi i r⟩
  . refine ⟨d0^^^b9 E i,?_,l6 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d0^^^b9 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d0^^^b9 E i=d0
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,b9 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j4,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨b9 E i&&&b9 E j,?_,l6 hl hN _ _ ?_⟩
    . by_cases hz0:b9 E i&&&b9 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:b9 E i&&&b9 E j=d0
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,H6 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,H6 (hi i)];exact hinv i
            . by_cases he:b9 E i=b9 E j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j4,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨b9 E i|||b9 E j,?_,l6 hl hN _ _ ?_⟩
    . by_cases hz0:b9 E i|||b9 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:b9 E i|||b9 E j=d0
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,I1 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,I1 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:b9 E i=b9 E j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j4,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨d0^^^b9 E i,?_,l6 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d0^^^b9 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d0^^^b9 E i=d0
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,b9 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j4,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
theorem Dr (gs:List Gate) (hg:∀ g ∈ gs,C7 g)
  (ht0:e1≠0) (ht1:e1≠d0) :
  ∀ (nb:Bool) (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),
   (gs.filter h6).length<=(if nb then 1 else 0) ->
   (∀ w ∈ E,w.length=L)->E.length=d3 ->
   (∀ i,d7 d0 av (b9 E i))->∀ o,b9 (x2 gs E) o=e1 ->
   d8 (b4 d0) (c7 d0) e1 nb gs.length av:=by
 induction gs with
 | nil =>
  intro nb L E av _ _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro nb L E av hnot hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Dc hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>e9 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [e9,hl w0 hw0]
  have hN':(E.map (fun w=>e9 w g)).length=d3:=by simp [hN]
  have hnot_tail:(gs.filter h6).length<=(if nb then 1 else 0):=by
   have hfc:((g::gs).filter h6).length =
     (if h6 g then 1 else 0)+(gs.filter h6).length:=by
    cases h:h6 g <;> simp [h,Nat.add_comm]
   omega
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hgnot,a,ha,hz⟩
  . have hinv':∀ i,d7 d0 av (b9 (E.map (fun w=>e9 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [C6 hl g hi];exact hinv i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ av hnot_tail hl' hN' hinv' o ho)
  . have hinv':∀ i,d7 d0 (insert z av) (b9 (E.map (fun w=>e9 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [C6 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ (insert z av) hnot_tail hl' hN' hinv' o ho⟩)
  . have hfc:((g::gs).filter h6).length=1+(gs.filter h6).length:=by
     have hng:h6 g=true:=by simp [h6,hgnot]
     simp [hng,Nat.add_comm]
    have hnb_true:nb=true:=by
     cases nb
     . simp only [Bool.false_eq_true,↓reduceIte] at hnot;omega
     . rfl
    subst hnb_true
    have hnot0:(gs.filter h6).length<=0:=by
     simp only [↓reduceIte] at hnot;omega
    have hinv':∀ i,d7 d0 (insert z av) (b9 (E.map (fun w=>e9 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [C6 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨rfl,a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) false (L+1) _ (insert z av) hnot0 hl' hN' hinv' o ho⟩)
theorem Bu (xs:List (Nat×Nat)) (m g:Nat) (nb:Bool) (k:Nat) (s:Finset Nat) :
  d8 (b4 m) (c7 m) g nb k s ->
  d8 (b4 (e2 xs m)) (c7 (e2 xs m))
   (e2 xs g) nb k (s.image (e2 xs)):=by
 let f:=e2 xs
 have fi:Function.Injective f:=Cn xs
 have z0:f 0=0:=Cf xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nb s with
 | zero =>
  intro h
  exact Finset.mem_image_of_mem f h
 | succ k ih =>
  rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨hnb,a,ha,z,hz,next⟩)
  . exact Or.inl (ih nb s skip)
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
     fun e=>ne (fi e),f z,Finset.mem_filter.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_insert.mp member with rfl | h
      . exact Finset.mem_insert.mpr (Or.inl (Cm xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Cu xs a b)))
    . simpa only [Finset.image_insert] using ih nb _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hnb,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Co xs m a)
    . simpa only [Finset.image_insert] using ih false _ next
def y7 (M:ℕ) (k:ℕ):Prop :=
 ¬ d8 (b4 M) (c7 M) (e1&&&M) true k (D5 M)
def H (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ d8 (b4 M) (c7 M) (e1&&&M) true k (e4 M A)
theorem a5 {M k:ℕ} (h:H M F k):y7 M k:=h
theorem E5 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':H M A' k):H M A k :=
 fun hb=>h' (y4 hb (Dt h))
theorem a3 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':H M A' k):H M A k :=
 E5 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem a6 (am:ℕ) {M k:ℕ} (h:y7 M k):H M (B am) k :=
 E5 (G7 F am) h
def X (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ e4 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ g0 (b4 M) (c7 M) (e1&&&M) true 0 zs S
theorem q9 {M K:ℕ} {A:List ℕ} (h:X M A K []) :
  H M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Ck hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem i0 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:X M A' K req) (h2:X M A K (w::req)):X M A K req:=by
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
   simp only [e4,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
theorem B1 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:m7 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (fun l=>d5 M req l&&V m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (O l),l⟩:I))).all
   (fun s=>!T M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  X M A K req:=by
 unfold m7 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e3,v2,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=j8 M target (List.range d3)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=G4 M target (List.range d3)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d8 (b4 p.1) (c7 p.1) (target&&&p.1) true (p.2 - 1) (e4 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e1&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1<=p.2/\p.2<=13+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S hzs_le hS_sub hreq hpor
 rw [← ht_eq] at hpor
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
 have hl_nd:(l.map E.tt).Nodup :=
  hnd_inpw.sublist (List.Sublist.map E.tt List.filter_sublist)
 have hwf_l:∀ w ∈ l,b8 M pairs lanes w:=fun w hw =>
  H1 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [e4,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':g0 (b4 M) (c7 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=k7 hpor'
 have htr_u:=g8 htr'
 have hcard_l:l.length<=K+1:=by
  have:=k8 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=F2 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=H4 hwf_l (by omega)
 have hsub_bi:=g1 lanes.length (j5 K lanes) (O l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i5 true (fun M'=>e4 M' A) lanes K (binit - O l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,e4 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - O l)&&&guard=guard:=by
  rw [hguard]
  exact w4 (avM_fn:=fun M'=>e4 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=t8 hpairs hwf_l htr_u
    rw [hl,r7] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d3,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d3
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m6] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d3,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d3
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
         rw [Nat.testBit_land,m6] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,j8,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:V m60 guard binit K l=true:=by
  unfold V
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e3]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact t8 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact t7 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact B0 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:d5 M req l=true:=by
  simp only [d5,List.all_eq_true,e3,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d5 M req l&&V m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=Ct (avM_fn:=fun M'=>e4 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - O l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨true,0,Nat.sub binit (O l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
 change !T M target ngoal m60 guard true K 0 (binit - O l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem a8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Y M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((U M target lanes A).sublists.filter (V m60 guard binit K)).map
   (fun l=>(⟨true,0,Nat.sub binit (O l),l⟩:I))).all
   (fun s=>!T M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  H M A K:=by
 refine q9 (B1 (req:=[]) (y5 hchk) hL ?_)
 rw [Cl];exact hRoots
theorem f3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:Y M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((U M target lanes A).sublists.filter
   (fun l=>d5 M req l&&V m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (O l),l⟩:I))).all
   (fun s=>!T M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  X M A K req :=
 B1 (y5 hchk) hL hRoots
theorem b6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Y M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hOne:(let inpw:=U M target lanes A
       if V m60 guard binit K inpw then
        !T M target ngoal m60 guard true K 0 (Nat.sub binit (O inpw)) inpw
       else true)=true) :
  X M A K A:=by
 have hchkA:=y5 (A:=A) hchk
 apply B1 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((U M target lanes A).map E.tt).Nodup:=by
  unfold m7 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ U M target lanes A,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold m7 at hchkA
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA
  exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map E.tt:=by
  simp only [d5,List.all_eq_true,List.contains_iff_mem] at hreq
  exact hreq
 have hcov:∀ w ∈ U M target lanes A,w.tt ∈ l.map E.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw)
  exact heq ▸ hreq' r hr
 have hleq:l=U M target lanes A:=Bs hsub hnd hcov
 subst hleq
 simpa [hok] using hOne
theorem Di (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hM:e2 xs M=M')
  (hT:e2 xs (e1&&&M)=e1&&&M')
  (hA:(e4 M A).image (e2 xs)=e4 M' A')
  (h:H M' A' k):H M A k:=by
 intro hb
 have hb':=Bu xs M (e1&&&M) true k (e4 M A) hb
 rw [hM,hT,hA] at hb'
 exact h hb'
theorem N (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hchk:J xs M M' A A'=true)
  (h:H M' A' k):H M A k:=by
 unfold J at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e3,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12,h21⟩:=hchk
 apply Di xs hM hT ?_ h
 ext y
 simp only [Finset.mem_image,← Bl]
 constructor
 . rintro ⟨x,hx,rfl⟩
   exact h12 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
 . intro hy
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (h21 y hy)
   exact ⟨x,hx,rfl⟩
theorem Cw {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:m7 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>d5 M req l&&V m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ g0 (b4 M) (c7 M) target true 0 zs (l.map E.tt).toFinset) :
  X M A K req:=by
 unfold m7 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e3,v2,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=j8 M target (List.range d3)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=G4 M target (List.range d3)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d8 (b4 p.1) (c7 p.1) (target&&&p.1) true (p.2 - 1) (e4 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e1&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1<=p.2/\p.2<=13+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S hzs_le hS_sub hreq hpor
 rw [← ht_eq] at hpor
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
 have hl_nd:(l.map E.tt).Nodup:=hnd_inpw.sublist (List.Sublist.map E.tt List.filter_sublist)
 have hwf_l:∀ w ∈ l,b8 M pairs lanes w:=fun w hw=>H1 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [e4,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':g0 (b4 M) (c7 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=k7 hpor'
 have htr_u:=g8 htr'
 have hcard_l:l.length<=K+1:=by
  have:=k8 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=F2 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=H4 hwf_l (by omega)
 have hsub_bi:=g1 lanes.length (j5 K lanes) (O l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i5 true (fun M'=>e4 M' A) lanes K (binit - O l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,e4 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - O l)&&&guard=guard:=by
  rw [hguard]
  exact w4 (avM_fn:=fun M'=>e4 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=t8 hpairs hwf_l htr_u
    rw [hl,r7] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d3,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d3
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m6] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d3,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d3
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
         rw [Nat.testBit_land,m6] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,j8,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:V m60 guard binit K l=true:=by
  unfold V
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e3]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact t8 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact t7 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact B0 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:d5 M req l=true:=by
  simp only [d5,List.all_eq_true,e3,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d5 M req l&&V m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
end CircPNB
abbrev Ba:List (ℕ×ℕ):=[]
abbrev kK:List E:=U 151589 147457 Ba F
abbrev kW (k:ℕ) (s:I):Bool:=!T 151589 147457 4132 0x1ff 0 s.nb k s.ls s.pz s.ws
abbrev b7:List I:=(kK.sublists.filter (V 0x1ff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (O l),l⟩)
abbrev y2:List (ℕ×ℕ):=[(87360,4)]
abbrev kL:List E:=U 87381 82001 y2 (B 4091)
abbrev kX (k:ℕ) (s:I):Bool:=!T 87381 82001 5380 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev j2:List I:=(kL.sublists.filter (V 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev Bb:List (ℕ×ℕ):=[]
abbrev kM:List E:=U 3185 2129 Bb F
abbrev kY (k:ℕ) (s:I):Bool:=!T 3185 2129 1056 0xff 0 s.nb k s.ls s.pz s.ws
abbrev lI:List I:=(kM.sublists.filter (V 0xff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (O l),l⟩)
abbrev Bc:List (ℕ×ℕ):=[(3271557123,4)]
abbrev kN:List E:=U 20719861779 1107296275 Bc (B 4094)
abbrev kZ (k:ℕ) (s:I):Bool:=!T 20719861779 1107296275 19612565504 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev lJ:List I:=(kN.sublists.filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev Bd:List (ℕ×ℕ):=[(3185,4)]
abbrev kO:List E:=U 203889 198737 Bd F
abbrev lA (k:ℕ) (s:I):Bool:=!T 203889 198737 5152 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev lK:List I:=(kO.sublists.filter (V 0x3ffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev Be:List (ℕ×ℕ):=[(151589,4)]
abbrev kP:List E:=U 159783 155651 Be F
abbrev lB (k:ℕ) (s:I):Bool:=!T 159783 155651 4132 0x7fff 32 s.nb k s.ls s.pz s.ws
abbrev lL:List I:=(kP.sublists.filter (V 0x7fff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev Y5:List (ℕ×ℕ):=[(153957,7),(87381,7),(216372,6),(203889,6),(220480,5),(217141,5)]
abbrev dH:List E:=U 220533 215121 Y5 (B 4091)
abbrev fF (k:ℕ) (s:I):Bool:=!T 220533 215121 5412 0x7ffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev hG:List I:=(dH.sublists.filter (V 0x7ffffffff 34905131040 38177220705 8)).map (fun l=>⟨true,0,Nat.sub 38177220705 (O l),l⟩)
abbrev Y6:List (ℕ×ℕ):=[(20719861779,6)]
abbrev dI:List E:=U 20719862995 1107296467 Y6 (B 4094)
abbrev fG (k:ℕ) (s:I):Bool:=!T 20719862995 1107296467 19612566528 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev hH:List I:=(dI.sublists.filter (V 0x7ffffffff 32 33 7)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev Y7:List (ℕ×ℕ):=[(7633633287,7)]
abbrev dJ:List E:=U 25081937943 5402263571 Y7 (B 3967)
abbrev fH (k:ℕ) (s:I):Bool:=!T 25081937943 5402263571 19679674372 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev hI:List I:=(dJ.sublists.filter (V 0xfffffffff 32 32 7)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev Y8:List (ℕ×ℕ):=[(151589,4)]
abbrev dK:List E:=U 9850917 8536065 Y8 F
abbrev fI (k:ℕ) (s:I):Bool:=!T 9850917 8536065 1314852 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev hJ:List I:=(dK.sublists.filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev Y9:List (ℕ×ℕ):=[(22548664320,4)]
abbrev dL:List E:=U 22900985856 5368791040 Y9 (B 3823)
abbrev fJ (k:ℕ) (s:I):Bool:=!T 22900985856 5368791040 17532194816 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev hO:List I:=(dL.sublists.filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev Z0:List (ℕ×ℕ):=[(22900985856,6)]
abbrev dM:List E:=U 22900985877 5368791057 Z0 (B 3823)
abbrev fK (k:ℕ) (s:I):Bool:=!T 22900985877 5368791057 17532194820 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev hQ:List I:=(dM.sublists.filter (V 0xfffffffff 32 34 8)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev Z1:List (ℕ×ℕ):=[(87360,4)]
abbrev dN:List E:=U 87381 82001 Z1 F
abbrev fL (k:ℕ) (s:I):Bool:=!T 87381 82001 5380 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev hU:List I:=(dN.sublists.filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev Z2:List (ℕ×ℕ):=[(39728599077,6),(153957,6)]
abbrev dO:List E:=U 39728601445 5368858689 Z2 (B 4094)
abbrev fM (k:ℕ) (s:I):Bool:=!T 39728601445 5368858689 34359742756 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev hV:List I:=(dO.sublists.filter (V 0x7ffffffff 2080 2145 7)).map (fun l=>⟨true,0,Nat.sub 2145 (O l),l⟩)
abbrev Z3:List (ℕ×ℕ):=[(4457553,4)]
abbrev dP:List E:=U 5506389 4194385 Z3 F
abbrev fN (k:ℕ) (s:I):Bool:=!T 5506389 4194385 1312004 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev hW:List I:=(dP.sublists.filter (V 0xfffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev Z4:List (ℕ×ℕ):=[(12848241,6),(9701733,5),(5506389,5),(13634868,5)]
abbrev dQ:List E:=U 13897077 12585041 Z4 F
abbrev fO (k:ℕ) (s:I):Bool:=!T 13897077 12585041 1312036 0xfffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev hX:List I:=(dQ.sublists.filter (V 0xfffffffff 8521760 8788064 6)).map (fun l=>⟨true,0,Nat.sub 8788064 (O l),l⟩)
abbrev Z5:List (ℕ×ℕ):=[(822086769,5)]
abbrev dR:List E:=U 855641331 33556691 Z5 F
abbrev fP (k:ℕ) (s:I):Bool:=!T 855641331 33556691 822084640 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev hY:List I:=(dR.sublists.filter (V 0x7ffffffff 32 32 5)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev Q9:List (ℕ×ℕ):=[(385970199,8),(25081937943,8),(7633661952,7),(117469191,6),(23991418902,6),(20719939584,6)]
abbrev Kh:List E:=U 25082032151 5402353683 Q9 (B 3951)
abbrev Nd (k:ℕ) (s:I):Bool:=!T 25082032151 5402353683 19679678468 0x7fffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Pr:List I:=(Kh.sublists.filter (fun l=>d5 25082032151 [] l&&V 0x7fffffffffffffff 34905131040 38177482849 9 l)).map (fun l=>⟨true,0,Nat.sub 38177482849 (O l),l⟩)
abbrev R0:List (ℕ×ℕ):=[(22900985877,9)]
abbrev Ki:List E:=U 25082032151 5402353683 R0 (B 3055)
abbrev Nf (k:ℕ) (s:I):Bool:=!T 25082032151 5402353683 19679678468 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ps:List I:=(Ki.sublists.filter (fun l=>d5 25082032151 [2181570690] l&&V 0x7fffffffffffffff 32 32 9 l)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev R1:List (ℕ×ℕ):=[(7633661959,8),(22900985877,7),(7633633287,6),(7633661952,6),(385970199,6),(20719939584,6),(23991418902,6)]
abbrev Kj:List E:=U 25082032151 5402353683 R1 (B 4079)
abbrev u9 (k:ℕ) (s:I):Bool:=!T 25082032151 5402353683 19679678468 0x7fffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev v0:List I:=(Kj.sublists.filter (fun l=>d5 25082032151 [17452565520,2181570690] l&&V 0x7fffffffffffffff 2233928386592 2443359172769 9 l)).map (fun l=>⟨true,0,Nat.sub 2443359172769 (O l),l⟩)
abbrev Z6:List (ℕ×ℕ):=[(25082032151,10)]
abbrev dS:List E:=U 25088061463 5407072275 Z6 (B 4079)
abbrev fQ (k:ℕ) (s:I):Bool:=!T 25088061463 5407072275 19680989188 0x7ffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev hZ:List I:=(dS.sublists.filter (V 0x7ffffffffffffffffffffffff 32 32 10)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev Z7:List (ℕ×ℕ):=[(25088061463,11)]
abbrev dT:List E:=U 25088062935 5407072467 Z7 (B 4079)
abbrev fR (k:ℕ) (s:I):Bool:=!T 25088062935 5407072467 19680990468 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev iA:List I:=(dT.sublists.filter (V 0x7fffffffffffffffffffffffffffffffffff 32 32 11)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev Z8:List (ℕ×ℕ):=[(151589,4)]
abbrev dU:List E:=U 9850917 8536065 Z8 (B 4094)
abbrev fS (k:ℕ) (s:I):Bool:=!T 9850917 8536065 1314852 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev iB:List I:=(dU.sublists.filter (V 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev Z9:List (ℕ×ℕ):=[(9850917,7)]
abbrev dV:List E:=U 9853285 8538177 Z9 (B 4094)
abbrev fT (k:ℕ) (s:I):Bool:=!T 9853285 8538177 1315108 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev iC:List I:=(dV.sublists.filter (V 0xfffffffff 32 32 7)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev Aa:List (ℕ×ℕ):=[(40812150822,6),(39738146853,6),(37590138915,6),(7518027783,6)]
abbrev dW:List E:=U 41886154791 5377622019 Aa F
abbrev fU (k:ℕ) (s:I):Bool:=!T 41886154791 5377622019 36508532772 0xfffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev iD:List I:=(dW.sublists.filter (V 0xfffffffff 8521760 8788065 7)).map (fun l=>⟨true,0,Nat.sub 8788065 (O l),l⟩)
abbrev Ab:List (ℕ×ℕ):=[(23991418902,6),(7633633287,6)]
abbrev dX:List E:=U 25081937943 5402263571 Ab F
abbrev fV (k:ℕ) (s:I):Bool:=!T 25081937943 5402263571 19679674372 0xfffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev iE:List I:=(dX.sublists.filter (V 0xfffffffff 2080 2080 6)).map (fun l=>⟨true,0,Nat.sub 2080 (O l),l⟩)
abbrev Ac:List (ℕ×ℕ):=[(20805,4)]
abbrev dY:List E:=U 29127 24771 Ac F
abbrev fW (k:ℕ) (s:I):Bool:=!T 29127 24771 4356 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev iF:List I:=(dY.sublists.filter (V 0x3ffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev Ad:List (ℕ×ℕ):=[(13962051597,6),(7518027783,6),(11814043659,5),(15032385550,4),(15036055552,4)]
abbrev dZ:List E:=U 16110059535 5371330571 Ad F
abbrev fX (k:ℕ) (s:I):Bool:=!T 16110059535 5371330571 10738728964 0x7ffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev iG:List I:=(dZ.sublists.filter (V 0x7ffffffff 545392672 579475488 6)).map (fun l=>⟨true,0,Nat.sub 579475488 (O l),l⟩)
abbrev Ae:List (ℕ×ℕ):=[(9850917,6)]
abbrev eA:List E:=U 10383399 9068547 Ae F
abbrev fY (k:ℕ) (s:I):Bool:=!T 10383399 9068547 1314852 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev iH:List I:=(eA.sublists.filter (V 0x7ffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev Af:List (ℕ×ℕ):=[(14114112,7),(14110773,7),(13897077,7),(203889,6),(153957,6),(87381,6),(5592384,6),(9850917,6),(12848241,6),(13634868,5)]
abbrev eB:List E:=U 14114165 12798033 Af F
abbrev fZ (k:ℕ) (s:I):Bool:=!T 14114165 12798033 1316132 0x7fffffffffffffff 585610922974906400 s.nb k s.ls s.pz s.ws
abbrev iI:List I:=(eB.sublists.filter (V 0x7fffffffffffffff 585610922974906400 640226004170315873 8)).map (fun l=>⟨true,0,Nat.sub 640226004170315873 (O l),l⟩)
abbrev Ag:List (ℕ×ℕ):=[(40802191782,6),(23622321558,6),(53687094450,5)]
abbrev eC:List E:=U 57982062006 4294969490 Ag (B 3967)
abbrev gA (k:ℕ) (s:I):Bool:=!T 57982062006 4294969490 53687092516 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev iJ:List I:=(eC.sublists.filter (V 0x7ffffffff 133152 141409 7)).map (fun l=>⟨true,0,Nat.sub 141409 (O l),l⟩)
abbrev Ah:List (ℕ×ℕ):=[(153957,6),(87381,6)]
abbrev eD:List E:=U 220533 215121 Ah F
abbrev gB (k:ℕ) (s:I):Bool:=!T 220533 215121 5412 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev iK:List I:=(eD.sublists.filter (V 0x7ffffffff 2080 2080 6)).map (fun l=>⟨true,0,Nat.sub 2080 (O l),l⟩)
abbrev Ai:List (ℕ×ℕ):=[(56908537152,7),(39728601445,7),(56908533813,7),(52613553265,7),(22548665685,7),(87381,6),(153957,6)]
abbrev eE:List E:=U 56908537205 5368924241 Ai F
abbrev gC (k:ℕ) (s:I):Bool:=!T 56908537205 5368924241 51539612964 0x7fffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev iL:List I:=(eE.sublists.filter (V 0x7fffffffffffffff 2233928386592 2373531867233 8)).map (fun l=>⟨true,0,Nat.sub 2373531867233 (O l),l⟩)
abbrev Aj:List (ℕ×ℕ):=[(39738298405,8),(41886154791,8),(40812306470,7),(10383399,7),(37581107235,6),(7518056448,6)]
abbrev eF:List E:=U 41886314535 5377777667 Aj F
abbrev gD (k:ℕ) (s:I):Bool:=!T 41886314535 5377777667 36508536868 0x7fffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev iM:List I:=(eF.sublists.filter (V 0x7fffffffffffffff 34905131040 37086435360 8)).map (fun l=>⟨true,0,Nat.sub 37086435360 (O l),l⟩)
abbrev I5:List (ℕ×ℕ):=[(39738300736,9)]
abbrev Es:List E:=U 56922430837 5381507153 I5 (B 2045)
abbrev Fi (k:ℕ) (s:I):Bool:=!T 56922430837 5381507153 51540923684 0x7ffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Gs:List I:=(Es.sublists.filter (fun l=>d5 56922430837 [] l&&V 0x7ffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev I7:List (ℕ×ℕ):=[(22548665685,8),(5592405,8),(56922213696,8),(22554084693,7),(9853285,7),(52626398272,7),(55848422656,7)]
abbrev Et:List E:=U 56922430837 5381507153 I7 (B 4093)
abbrev Fj (k:ℕ) (s:I):Bool:=!T 56922430837 5381507153 51540923684 0x7ffffffffffffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev Gt:List I:=(Et.sublists.filter (fun l=>d5 56922430837 [34905131040] l&&V 0x7ffffffffffffffffffffffff 2233928386592 2443359168674 10 l)).map (fun l=>⟨true,0,Nat.sub 2443359168674 (O l),l⟩)
abbrev J0:List (ℕ×ℕ):=[(22554169365,8),(14114165,9),(52626194481,7),(55848209716,8),(39738300736,8),(39738146853,7),(22554084693,8),(52626197568,7)]
abbrev Eu:List E:=U 56922430837 5381507153 J0 (B 4087)
abbrev Fk (k:ℕ) (s:I):Bool:=!T 56922430837 5381507153 51540923684 0x7ffffffffffffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev Gu:List I:=(Eu.sublists.filter (fun l=>d5 56922430837 [4032] l&&V 0x7ffffffffffffffffffffffff 142971416741920 156306250545250 10 l)).map (fun l=>⟨true,0,Nat.sub 156306250545250 (O l),l⟩)
abbrev J1:List (ℕ×ℕ):=[(22554169365,9)]
abbrev Ev:List E:=U 56922430837 5381507153 J1 (B 3071)
abbrev Fl (k:ℕ) (s:I):Bool:=!T 56922430837 5381507153 51540923684 0x7ffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Gv:List I:=(Ev.sublists.filter (fun l=>d5 56922430837 [16515072,4032] l&&V 0x7ffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev J2:List (ℕ×ℕ):=[(39738298405,8),(56908537205,9),(56922210357,8),(14114165,9),(56922430784,9),(22554170688,8),(52613550129,6),(55848419380,7),(39728601408,6),(39738146853,6),(22548664341,6),(153957,6)]
abbrev Ew:List E:=U 56922430837 5381507153 J2 F
abbrev z4 (k:ℕ) (s:I):Bool:=!T 56922430837 5381507153 51540923684 0x7ffffffffffffffffffffffff 2398662340505216616480 s.nb k s.ls s.pz s.ws
abbrev z5:List I:=(Ew.sublists.filter (fun l=>d5 56922430837 [17452565520,16515072,4032] l&&V 0x7ffffffffffffffffffffffff 2398662340505216616480 2698495128668123572322 10 l)).map (fun l=>⟨true,0,Nat.sub 2698495128668123572322 (O l),l⟩)
abbrev R6:List (ℕ×ℕ):=[(7633662400,9),(7633661959,9)]
abbrev Sk:List E:=U 25082033623 5402353875 R6 (B 3455)
abbrev Vj (k:ℕ) (s:I):Bool:=!T 25082033623 5402353875 19679679748 0x7ffffffffffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Yh:List I:=(Sk.sublists.filter (V 0x7ffffffffffffffffffffffff 2080 2145 10)).map (fun l=>⟨true,0,Nat.sub 2145 (O l),l⟩)
abbrev R7:List (ℕ×ℕ):=[(25081937943,8),(7633633728,7)]
abbrev Sl:List E:=U 25081939415 5402263763 R7 (B 3455)
abbrev Vk (k:ℕ) (s:I):Bool:=!T 25081939415 5402263763 19679675652 0xffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Yi:List I:=(Sl.sublists.filter (V 0xffffffffffffffff 2080 2144 8)).map (fun l=>⟨true,0,Nat.sub 2144 (O l),l⟩)
abbrev R8:List (ℕ×ℕ):=[(57982062006,8),(838864050,6),(41439725952,6),(23991418902,6)]
abbrev Sm:List E:=U 58888031670 4328523922 R8 (B 3455)
abbrev Vl (k:ℕ) (s:I):Bool:=!T 58888031670 4328523922 54559507748 0xfffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Yj:List I:=(Sm.sublists.filter (V 0xfffffffffffffff 8521760 9054368 8)).map (fun l=>⟨true,0,Nat.sub 9054368 (O l),l⟩)
abbrev R9:List (ℕ×ℕ):=[(20719861779,6),(38168166435,5)]
abbrev Sn:List E:=U 55616471091 1107296275 R9 (B 4094)
abbrev Vm (k:ℕ) (s:I):Bool:=!T 55616471091 1107296275 54509174816 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Yk:List I:=(Sn.sublists.filter (V 0x7ffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (O l),l⟩)
abbrev S0:List (ℕ×ℕ):=[(28679,4)]
abbrev So:List E:=U 1863687 548867 S0 (B 4094)
abbrev Vn (k:ℕ) (s:I):Bool:=!T 1863687 548867 1314820 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev Yl:List I:=(So.sublists.filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev S1:List (ℕ×ℕ):=[(855641331,8),(54525955250,7),(20719861779,6),(38168168640,6),(53687094450,5)]
abbrev Sp:List E:=U 55616474355 1107298515 S1 (B 3455)
abbrev Vo (k:ℕ) (s:I):Bool:=!T 55616474355 1107298515 54509175840 0xffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Ym:List I:=(Sp.sublists.filter (V 0xffffffffffffffff 545392672 596256864 8)).map (fun l=>⟨true,0,Nat.sub 596256864 (O l),l⟩)
abbrev S2:List (ℕ×ℕ):=[(7633633287,7)]
abbrev Sq:List E:=U 42530242599 5402263555 S2 (B 3967)
abbrev Vp (k:ℕ) (s:I):Bool:=!T 42530242599 5402263555 37127979044 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Yn:List I:=(Sq.sublists.filter (V 0x7ffffffff 32 32 7)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev S3:List (ℕ×ℕ):=[(23991418902,6)]
abbrev Sr:List E:=U 58888028214 4328521746 S3 (B 3967)
abbrev Vq (k:ℕ) (s:I):Bool:=!T 58888028214 4328521746 54559506468 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Yo:List I:=(Sr.sublists.filter (V 0xffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev S4:List (ℕ×ℕ):=[(25081939415,9),(58888031670,9),(55616474355,9),(42530242599,8),(42530245056,8),(25081937943,8),(57982062006,8),(855641331,8),(58888028214,7),(58888031616,7)]
abbrev Ss:List E:=U 59978550775 5402265811 S4 (B 3455)
abbrev Vr (k:ℕ) (s:I):Bool:=!T 59978550775 5402265811 54576284964 0x7ffffffffffffffffffffffff 585610922974906400 s.nb k s.ls s.pz s.ws
abbrev Yp:List I:=(Ss.sublists.filter (V 0x7ffffffffffffffffffffffff 585610922974906400 640507479147026529 10)).map (fun l=>⟨true,0,Nat.sub 640507479147026529 (O l),l⟩)
abbrev S5:List (ℕ×ℕ):=[(87381,6),(29127,5)]
abbrev Su:List E:=U 95703 90323 S5 F
abbrev Vs (k:ℕ) (s:I):Bool:=!T 95703 90323 5380 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Yq:List I:=(Su.sublists.filter (V 0xffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (O l),l⟩)
abbrev S6:List (ℕ×ℕ):=[(385970199,8),(95703,7),(117469632,6),(318846144,6)]
abbrev Sv:List E:=U 385971671 33644755 S6 (B 3455)
abbrev Vt (k:ℕ) (s:I):Bool:=!T 385971671 33644755 352326916 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Yr:List I:=(Sv.sublists.filter (V 0x7fffffffffffffff 8521760 9054304 8)).map (fun l=>⟨true,0,Nat.sub 9054304 (O l),l⟩)
abbrev S7:List (ℕ×ℕ):=[(385971671,9),(654473703,9),(855641331,8),(654473664,8),(855846963,8),(385970199,8),(162279,7),(838864050,6)]
abbrev Sw:List E:=U 922975735 33777875 S7 (B 3455)
abbrev Vu (k:ℕ) (s:I):Bool:=!T 922975735 33777875 889197860 0x7ffffffffffffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev Ys:List I:=(Sw.sublists.filter (V 0x7ffffffffffffffffffffffff 142971416741920 160771942787169 10)).map (fun l=>⟨true,0,Nat.sub 160771942787169 (O l),l⟩)
abbrev S8:List (ℕ×ℕ):=[(39728599040,4)]
abbrev Sx:List E:=U 39728601408 5368858688 S8 (B 2045)
abbrev Vv (k:ℕ) (s:I):Bool:=!T 39728601408 5368858688 34359742720 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev Yt:List I:=(Sx.sublists.filter (V 0x3ffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (O l),l⟩)
abbrev S9:List (ℕ×ℕ):=[(3250,4)]
abbrev Sy:List E:=U 53687094450 2194 S9 (B 1407)
abbrev Vw (k:ℕ) (s:I):Bool:=!T 53687094450 2194 53687092256 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev Yu:List I:=(Sy.sublists.filter (V 0xfffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (O l),l⟩)
abbrev T0:List (ℕ×ℕ):=[(20401173715,7),(24696063447,7),(95703,7),(23622411670,7),(7516221447,6),(87381,6),(22548665664,6),(22548664341,6),(7516221888,6),(20401173696,6)]
abbrev Sz:List E:=U 24696157655 5368799443 T0 F
abbrev Vx (k:ℕ) (s:I):Bool:=!T 24696157655 5368799443 19327358212 0xfffffffffffffff 585610922974906400 s.nb k s.ls s.pz s.ws
abbrev Yv:List I:=(Sz.sublists.filter (V 0xfffffffffffffff 585610922974906400 622211605660571745 8)).map (fun l=>⟨true,0,Nat.sub 622211605660571745 (O l),l⟩)
abbrev T1:List (ℕ×ℕ):=[(37581109475,7),(20401173715,7),(52613553216,6),(37581107235,6),(203889,6),(54760836339,6),(53687094450,5),(20401173696,6),(52613550129,6)]
abbrev Ta:List E:=U 54761045235 1073948883 T1 F
abbrev Vy (k:ℕ) (s:I):Bool:=!T 54761045235 1073948883 53687096352 0xfffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev Yw:List I:=(Ta.sublists.filter (V 0xfffffffffffffff 9150170671482912 9722125057927265 8)).map (fun l=>⟨true,0,Nat.sub 9722125057927265 (O l),l⟩)
abbrev J3:List (ℕ×ℕ):=[(7516221447,8)]
abbrev Ex:List E:=U 59056029175 5368932563 J3 (B 3451)
abbrev Fm (k:ℕ) (s:I):Bool:=!T 59056029175 5368932563 53687096612 0xffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Gw:List I:=(Ex.sublists.filter (fun l=>d5 59056029175 [] l&&V 0xffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev J4:List (ℕ×ℕ):=[(53687094450,8)]
abbrev Ey:List E:=U 59056029175 5368932563 J4 (B 1407)
abbrev Fn (k:ℕ) (s:I):Bool:=!T 59056029175 5368932563 53687096612 0xffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Gx:List I:=(Ey.sublists.filter (fun l=>d5 59056029175 [258048] l&&V 0xffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev J5:List (ℕ×ℕ):=[(24696157655,9),(57982062006,8),(41876093415,9),(54761045235,9),(95703,7),(7516221447,6),(23622321558,6),(23622411648,6),(20401173696,6),(7516221888,6),(40802191782,6),(162279,7)]
abbrev Ez:List E:=U 59056029175 5368932563 J5 (B 3455)
abbrev Fo (k:ℕ) (s:I):Bool:=!T 59056029175 5368932563 53687096612 0xffffffffffffffffffffffff 2398662340505216616480 s.nb k s.ls s.pz s.ws
abbrev Gy:List I:=(Ez.sublists.filter (fun l=>d5 59056029175 [34905131040,258048] l&&V 0xffffffffffffffffffffffff 2398662340505216616480 2624708156773512911009 10 l)).map (fun l=>⟨true,0,Nat.sub 2624708156773512911009 (O l),l⟩)
abbrev T2:List (ℕ×ℕ):=[(3185,4)]
abbrev Tb:List E:=U 822086769 2129 T2 (B 4094)
abbrev Vz (k:ℕ) (s:I):Bool:=!T 822086769 2129 822084640 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev Yx:List I:=(Tb.sublists.filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev T3:List (ℕ×ℕ):=[(20719939584,7),(20719862976,6),(20401173696,6)]
abbrev Tc:List E:=U 20719940800 1107370176 T3 (B 3423)
abbrev Wa (k:ℕ) (s:I):Bool:=!T 20719940800 1107370176 19612570624 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev Yy:List I:=(Tc.sublists.filter (V 0xfffffffff 133152 141473 8)).map (fun l=>⟨true,0,Nat.sub 141473 (O l),l⟩)
abbrev T4:List (ℕ×ℕ):=[(143395,4)]
abbrev Td:List E:=U 145635 141507 T4 (B 4094)
abbrev Wb (k:ℕ) (s:I):Bool:=!T 145635 141507 4128 0x3fff 32 s.nb k s.ls s.pz s.ws
abbrev Yz:List I:=(Td.sublists.filter (V 0x3fff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev T5:List (ℕ×ℕ):=[(208050,6),(145635,6)]
abbrev Te:List E:=U 212211 207059 T5 (B 3454)
abbrev Wc (k:ℕ) (s:I):Bool:=!T 212211 207059 5152 0x7ffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Za:List I:=(Te.sublists.filter (V 0x7ffffff 2080 2145 7)).map (fun l=>⟨true,0,Nat.sub 2145 (O l),l⟩)
abbrev T6:List (ℕ×ℕ):=[(20719861779,6),(20401172499,5)]
abbrev Tf:List E:=U 20719939603 1107370003 T6 (B 4094)
abbrev Wd (k:ℕ) (s:I):Bool:=!T 20719939603 1107370003 19612569600 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Zb:List I:=(Tf.sublists.filter (V 0x7ffffffff 2080 2209 7)).map (fun l=>⟨true,0,Nat.sub 2209 (O l),l⟩)
abbrev T7:List (ℕ×ℕ):=[(143395,4)]
abbrev Tg:List E:=U 37581107235 1073881091 T7 (B 3454)
abbrev We (k:ℕ) (s:I):Bool:=!T 37581107235 1073881091 36507226144 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev Zc:List I:=(Tg.sublists.filter (V 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev T8:List (ℕ×ℕ):=[(37581107235,7)]
abbrev Th:List E:=U 38168309795 1107435523 T8 (B 3454)
abbrev Wf (k:ℕ) (s:I):Bool:=!T 38168309795 1107435523 37060874272 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Zd:List I:=(Th.sublists.filter (V 0xfffffffff 32 32 7)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev T9:List (ℕ×ℕ):=[(838864050,6),(822086769,6)]
abbrev Ti:List E:=U 855641331 33556691 T9 (B 4094)
abbrev Wg (k:ℕ) (s:I):Bool:=!T 855641331 33556691 822084640 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Ze:List I:=(Ti.sublists.filter (V 0x7ffffffff 2080 2080 6)).map (fun l=>⟨true,0,Nat.sub 2080 (O l),l⟩)
abbrev J6:List (ℕ×ℕ):=[(20719940800,9)]
abbrev Fa:List E:=U 55616683251 1107503315 J6 (B 3423)
abbrev Fp (k:ℕ) (s:I):Bool:=!T 55616683251 1107503315 54509179936 0x7ffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Gz:List I:=(Fa.sublists.filter (fun l=>d5 55616683251 [] l&&V 0x7ffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev J7:List (ℕ×ℕ):=[(855641331,8),(212211,8),(38168312000,8),(20719940800,8),(838864050,6),(20719862995,7)]
abbrev Fb:List E:=U 55616683251 1107503315 J7 (B 3453)
abbrev Fq (k:ℕ) (s:I):Bool:=!T 55616683251 1107503315 54509179936 0x7ffffffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Ha:List I:=(Fb.sublists.filter (fun l=>d5 55616683251 [67645734912] l&&V 0x7ffffffffffffffffffffffff 34905131040 38193997986 10 l)).map (fun l=>⟨true,0,Nat.sub 38193997986 (O l),l⟩)
abbrev J8:List (ℕ×ℕ):=[(855846963,8),(855850176,8),(855641331,8),(54761045235,9),(587345955,6),(838864050,6),(20719939584,6),(38168166435,6),(318846144,6),(38168309760,6),(20401173715,7)]
abbrev Fc:List E:=U 55616683251 1107503315 J8 (B 3455)
abbrev Fr (k:ℕ) (s:I):Bool:=!T 55616683251 1107503315 54509179936 0x7ffffffffffffffffffffffff 37479099070394009632 s.nb k s.ls s.pz s.ws
abbrev Hb:List I:=(Fc.sublists.filter (fun l=>d5 55616683251 [4032,67645734912] l&&V 0x7ffffffffffffffffffffffff 37479099070394009632 41011064949585619106 10 l)).map (fun l=>⟨true,0,Nat.sub 41011064949585619106 (O l),l⟩)
abbrev U0:List (ℕ×ℕ):=[(7633661959,9)]
abbrev Tj:List E:=U 25082032151 5402353683 U0 (B 3455)
abbrev Wh (k:ℕ) (s:I):Bool:=!T 25082032151 5402353683 19679678468 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Zf:List I:=(Tj.sublists.filter (V 0x7fffffffffffffff 32 32 9)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev U1:List (ℕ×ℕ):=[(57982062006,8),(23622411648,6),(40802344998,6)]
abbrev Tk:List E:=U 57982283190 4295190674 U1 (B 3455)
abbrev Wi (k:ℕ) (s:I):Bool:=!T 57982283190 4295190674 53687092516 0x7fffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev Zg:List I:=(Tk.sublists.filter (V 0x7fffffffffffffff 133152 141472 8)).map (fun l=>⟨true,0,Nat.sub 141472 (O l),l⟩)
abbrev U2:List (ℕ×ℕ):=[(58888031670,9),(57982283190,9)]
abbrev Tl:List E:=U 58888252854 4328745106 U2 (B 3455)
abbrev Wj (k:ℕ) (s:I):Bool:=!T 58888252854 4328745106 54559507748 0xfffffffffffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Zh:List I:=(Tl.sublists.filter (V 0xfffffffffffffffffffffffff 2080 2080 9)).map (fun l=>⟨true,0,Nat.sub 2080 (O l),l⟩)
abbrev U3:List (ℕ×ℕ):=[(25082033623,11),(42530404839,11),(59978550775,11),(922975735,11),(59056029175,11),(55616683251,11),(25082032151,10),(42530404800,10),(58888252854,10)]
abbrev Tm:List E:=U 59978776055 5402486995 U3 (B 3455)
abbrev h9 (k:ℕ) (s:I):Bool:=!T 59978776055 5402486995 54576289060 0xfffffffffffffffffffffffffffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev z9:List I:=(Tm.sublists.filter (V 0xfffffffffffffffffffffffffffffffffffffff 9150170671482912 9722055247665249 12)).map (fun l=>⟨true,0,Nat.sub 9722055247665249 (O l),l⟩)
abbrev j0:List I:=z9.flatMap (k4 59978776055 0xfffffffffffffffffffffffffffffffffffffff 9150170671482912 11)
abbrev U4:List (ℕ×ℕ):=[(13372659,8),(869010624,8),(869007411,8),(323749056,6),(596377635,6)]
abbrev Tn:List E:=U 869010675 46663891 U4 (B 3447)
abbrev Wk (k:ℕ) (s:I):Bool:=!T 869010675 46663891 822346784 0xfffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Zi:List I:=(Tn.sublists.filter (V 0xfffffffffffffff 545392672 596514913 9)).map (fun l=>⟨true,0,Nat.sub 596514913 (O l),l⟩)
abbrev U5:List (ℕ×ℕ):=[(23991418902,6)]
abbrev To:List E:=U 58888028214 4328521746 U5 (B 4094)
abbrev Wl (k:ℕ) (s:I):Bool:=!T 58888028214 4328521746 54559506468 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Zj:List I:=(To.sublists.filter (V 0xffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev U6:List (ℕ×ℕ):=[]
abbrev Tp:List E:=U 55834578228 4294969360 U6 (B 4094)
abbrev Wm (k:ℕ) (s:I):Bool:=!T 55834578228 4294969360 51539608868 0x3ffff 0 s.nb k s.ls s.pz s.ws
abbrev Zk:List I:=(Tp.sublists.filter (V 0x3ffff 0 0 5)).map (fun l=>⟨true,0,Nat.sub 0 (O l),l⟩)
abbrev U7:List (ℕ×ℕ):=[(55834578228,6)]
abbrev Tq:List E:=U 56706993460 4294969360 U7 (B 4094)
abbrev Wn (k:ℕ) (s:I):Bool:=!T 56706993460 4294969360 52412024100 0x7ffffff 32 s.nb k s.ls s.pz s.ws
abbrev Zl:List I:=(Tq.sublists.filter (V 0x7ffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev U8:List (ℕ×ℕ):=[(58888031616,7),(56706993460,7),(838864050,6),(23622321558,6),(40802191782,6),(53687094450,6)]
abbrev Tr:List E:=U 58888031670 4328523922 U8 (B 4093)
abbrev Wo (k:ℕ) (s:I):Bool:=!T 58888031670 4328523922 54559507748 0xfffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Zm:List I:=(Tr.sublists.filter (V 0xfffffffffffffff 34905131040 37086701665 8)).map (fun l=>⟨true,0,Nat.sub 37086701665 (O l),l⟩)
abbrev U9:List (ℕ×ℕ):=[(40802191782,6),(23622321558,6)]
abbrev Ts:List E:=U 57982062006 4294969490 U9 F
abbrev Wp (k:ℕ) (s:I):Bool:=!T 57982062006 4294969490 53687092516 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Zn:List I:=(Ts.sublists.filter (V 0x7ffffffff 2080 2080 6)).map (fun l=>⟨true,0,Nat.sub 2080 (O l),l⟩)
abbrev V0:List (ℕ×ℕ):=[(57982062006,7),(23991418902,6),(41439725952,6)]
abbrev Tt:List E:=U 58888031670 4328523922 V0 F
abbrev Wq (k:ℕ) (s:I):Bool:=!T 58888031670 4328523922 54559507748 0xfffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev Zo:List I:=(Tt.sublists.filter (V 0xfffffffffffffff 133152 137312 7)).map (fun l=>⟨true,0,Nat.sub 137312 (O l),l⟩)
abbrev V1:List (ℕ×ℕ):=[(38168166435,5)]
abbrev Tu:List E:=U 55616471091 1107296275 V1 F
abbrev Wr (k:ℕ) (s:I):Bool:=!T 55616471091 1107296275 54509174816 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Zp:List I:=(Tu.sublists.filter (V 0x7ffffffff 32 32 5)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev J9:List (ℕ×ℕ):=[(58888031670,9)]
abbrev Fd:List E:=U 58902187446 4341631122 J9 (B 4093)
abbrev Fs (k:ℕ) (s:I):Bool:=!T 58902187446 4341631122 54560556324 0x7ffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hc:List I:=(Fd.sublists.filter (fun l=>d5 58902187446 [] l&&V 0x7ffffffffffffffffffffffff 32 32 9 l)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev K0:List (ℕ×ℕ):=[(58888031670,9)]
abbrev Fe:List E:=U 58902187446 4341631122 K0 (B 4094)
abbrev Ft (k:ℕ) (s:I):Bool:=!T 58902187446 4341631122 54560556324 0x7ffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hd:List I:=(Fe.sublists.filter (fun l=>d5 58902187446 [4032] l&&V 0x7ffffffffffffffffffffffff 32 32 9 l)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev K1:List (ℕ×ℕ):=[(41449684992,6),(23997186048,6),(58888031670,8),(55848209664,6),(54525955250,6),(13634868,5),(40812150822,6),(23628088704,6),(55848206388,6)]
abbrev Ff:List E:=U 58902187446 4341631122 K1 F
abbrev Fu (k:ℕ) (s:I):Bool:=!T 58902187446 4341631122 54560556324 0x7ffffffffffffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev He:List I:=(Ff.sublists.filter (fun l=>d5 58902187446 [63,4032] l&&V 0x7ffffffffffffffffffffffff 9150170671482912 10008000245668067 9 l)).map (fun l=>⟨true,0,Nat.sub 10008000245668067 (O l),l⟩)
abbrev V2:List (ℕ×ℕ):=[(58902187446,10),(41439881600,7),(23622411670,7),(55848422656,7),(23997276160,7),(55848419380,7)]
abbrev Tv:List E:=U 58902408630 4341852306 V2 F
abbrev Ws (k:ℕ) (s:I):Bool:=!T 58902408630 4341852306 54560556324 0x7fffffffffffffffffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Zq:List I:=(Tv.sublists.filter (V 0x7fffffffffffffffffffffffffffffffffff 34905131040 38177487072 10)).map (fun l=>⟨true,0,Nat.sub 38177487072 (O l),l⟩)
abbrev V3:List (ℕ×ℕ):=[(7518027783,7),(23628088704,6),(7518028224,7),(20406076608,7),(4981971,6)]
abbrev Tw:List E:=U 24702092759 5373427923 V3 (B 3447)
abbrev Wt (k:ℕ) (s:I):Bool:=!T 24702092759 5373427923 19328664836 0x7fffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Zr:List I:=(Tw.sublists.filter (V 0x7fffffffffffffff 545392672 596256994 9)).map (fun l=>⟨true,0,Nat.sub 596256994 (O l),l⟩)
abbrev K6:List (ℕ×ℕ):=[(39738300736,9)]
abbrev Id:List E:=U 68719476735 5551942363 K6 (B 2015)
abbrev K7:List (ℕ×ℕ):=[(42540628455,12)]
abbrev Ie:List E:=U 68719476735 5551942363 K7 (B 2031)
abbrev K8:List (ℕ×ℕ):=[(39738300736,9)]
abbrev If:List E:=U 68719476735 5551942363 K8 (B 2039)
abbrev K9:List (ℕ×ℕ):=[(39738300736,9)]
abbrev Ig:List E:=U 68719476735 5551942363 K9 (B 2043)
abbrev L3:List (ℕ×ℕ):=[(39738300736,9)]
abbrev Ih:List E:=U 68719476735 5551942363 L3 (B 2045)
abbrev L5:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Ii:List E:=U 68719476735 5551942363 L5 (B 2046)
abbrev L7:List (ℕ×ℕ):=[(39738300736,9)]
abbrev Ij:List E:=U 68719476735 5551942363 L7 (B 2047)
abbrev M0:List (ℕ×ℕ):=[(22554169365,9)]
abbrev Ik:List E:=U 68719476735 5551942363 M0 (B 3039)
abbrev M1:List (ℕ×ℕ):=[(31632775005,12)]
abbrev Il:List E:=U 68719476735 5551942363 M1 (B 3055)
abbrev M2:List (ℕ×ℕ):=[(22554169365,9)]
abbrev Im:List E:=U 68719476735 5551942363 M2 (B 3063)
abbrev M3:List (ℕ×ℕ):=[(220533,9)]
abbrev In:List E:=U 68719476735 5551942363 M3 (B 3067)
abbrev M4:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Io:List E:=U 68719476735 5551942363 M4 (B 3069)
abbrev M5:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Ip:List E:=U 68719476735 5551942363 M5 (B 3070)
abbrev M6:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Iq:List E:=U 68719476735 5551942363 M6 (B 3071)
abbrev M7:List (ℕ×ℕ):=[(66521915261,13)]
abbrev Ir:List E:=U 68719476735 5551942363 M7 (B 3423)
abbrev M8:List (ℕ×ℕ):=[(59978776055,13)]
abbrev Is:List E:=U 68719476735 5551942363 M8 (B 3439)
abbrev M9:List (ℕ×ℕ):=[(7518056455,9),(971247225,10),(65447120700,11),(7518056896,9),(31146116957,10),(48330181485,10)]
abbrev It:List E:=U 68719476735 5551942363 M9 (B 3447)
abbrev N0:List (ℕ×ℕ):=[(59978776055,13)]
abbrev Iu:List E:=U 68719476735 5551942363 N0 (B 3451)
abbrev N1:List (ℕ×ℕ):=[(59978776055,13)]
abbrev Iv:List E:=U 68719476735 5551942363 N1 (B 3453)
abbrev N2:List (ℕ×ℕ):=[(59978776055,13)]
abbrev Iw:List E:=U 68719476735 5551942363 N2 (B 3454)
abbrev N3:List (ℕ×ℕ):=[(66521915261,13)]
abbrev Ix:List E:=U 68719476735 5551942363 N3 (B 3455)
abbrev N4:List (ℕ×ℕ):=[(13962104845,9)]
abbrev Iy:List E:=U 68719476735 5551942363 N4 (B 3551)
abbrev N5:List (ℕ×ℕ):=[(49085340480,11)]
abbrev Iz:List E:=U 68719476735 5551942363 N5 (B 3567)
abbrev N6:List (ℕ×ℕ):=[(13962104845,9)]
abbrev Ja:List E:=U 68719476735 5551942363 N6 (B 3575)
abbrev N7:List (ℕ×ℕ):=[(13962104845,9)]
abbrev Jb:List E:=U 68719476735 5551942363 N7 (B 3579)
abbrev N8:List (ℕ×ℕ):=[(14176748352,7),(44711451200,8),(64424513340,8),(755161920,8)]
abbrev Jc:List E:=U 68719476735 5551942363 N8 (B 3581)
abbrev N9:List (ℕ×ℕ):=[(13962104845,9)]
abbrev Jd:List E:=U 68719476735 5551942363 N9 (B 3582)
abbrev O0:List (ℕ×ℕ):=[(13962104845,9)]
abbrev Je:List E:=U 68719476735 5551942363 O0 (B 3583)
abbrev O1:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Jf:List E:=U 68719476735 5551942363 O1 (B 3807)
abbrev O2:List (ℕ×ℕ):=[(42540628455,12)]
abbrev Jg:List E:=U 68719476735 5551942363 O2 (B 3823)
abbrev O3:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Jh:List E:=U 68719476735 5551942363 O3 (B 3831)
abbrev O4:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Ji:List E:=U 68719476735 5551942363 O4 (B 3835)
abbrev O5:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Jj:List E:=U 68719476735 5551942363 O5 (B 3837)
abbrev O6:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Jk:List E:=U 68719476735 5551942363 O6 (B 3838)
abbrev O7:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Jl:List E:=U 68719476735 5551942363 O7 (B 3839)
abbrev O8:List (ℕ×ℕ):=[(7518056455,9)]
abbrev Jm:List E:=U 68719476735 5551942363 O8 (B 3935)
abbrev O9:List (ℕ×ℕ):=[(42530404800,10)]
abbrev Jn:List E:=U 68719476735 5551942363 O9 (B 3951)
abbrev P0:List (ℕ×ℕ):=[(7518056455,9)]
abbrev Jo:List E:=U 68719476735 5551942363 P0 (B 3959)
abbrev P1:List (ℕ×ℕ):=[(7518056455,9)]
abbrev Jp:List E:=U 68719476735 5551942363 P1 (B 3963)
abbrev P2:List (ℕ×ℕ):=[(7633633728,7),(57982062006,8),(38168312000,8),(654473664,8)]
abbrev Jq:List E:=U 68719476735 5551942363 P2 (B 3965)
abbrev P3:List (ℕ×ℕ):=[(7518056455,9)]
abbrev Jr:List E:=U 68719476735 5551942363 P3 (B 3966)
abbrev P4:List (ℕ×ℕ):=[(7518056455,9)]
abbrev Js:List E:=U 68719476735 5551942363 P4 (B 3967)
abbrev P5:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Jt:List E:=U 68719476735 5551942363 P5 (B 3999)
abbrev P6:List (ℕ×ℕ):=[(42540628455,12)]
abbrev Ju:List E:=U 68719476735 5551942363 P6 (B 4015)
abbrev P7:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Jv:List E:=U 68719476735 5551942363 P7 (B 4023)
abbrev P8:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Jw:List E:=U 68719476735 5551942363 P8 (B 4027)
abbrev P9:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Jx:List E:=U 68719476735 5551942363 P9 (B 4029)
abbrev Q0:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Jy:List E:=U 68719476735 5551942363 Q0 (B 4030)
abbrev Q1:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Jz:List E:=U 68719476735 5551942363 Q1 (B 4031)
abbrev Q2:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Ka:List E:=U 68719476735 5551942363 Q2 (B 4063)
abbrev Q3:List (ℕ×ℕ):=[(25088062935,12)]
abbrev Kb:List E:=U 68719476735 5551942363 Q3 (B 4079)
abbrev Q4:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Kc:List E:=U 68719476735 5551942363 Q4 (B 4087)
abbrev Q5:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Kd:List E:=U 68719476735 5551942363 Q5 (B 4091)
abbrev Q6:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Ke:List E:=U 68719476735 5551942363 Q6 (B 4093)
abbrev Q7:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Kf:List E:=U 68719476735 5551942363 Q7 (B 4094)
abbrev Q8:List (ℕ×ℕ):=[(56922430837,11)]
abbrev Kg:List E:=U 68719476735 5551942363 Q8 (B 4095)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kQ:Y 151589 147457 4132 0x1ff 0 0 3 Ba=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kR:Y 87381 82001 5380 0xfffff 32 34 6 y2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kS:Y 3185 2129 1056 0xff 0 0 3 Bb=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kT:Y 20719861779 1107296275 19612565504 0xfffff 32 33 5 Bc=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kU:Y 203889 198737 5152 0x3ffff 32 33 5 Bd=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kV:Y 159783 155651 4132 0x7fff 32 32 4 Be=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eG:Y 220533 215121 5412 0x7ffffffff 34905131040 38177220705 8 Y5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eH:Y 20719862995 1107296467 19612566528 0x7ffffffff 32 33 7 Y6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eI:Y 25081937943 5402263571 19679674372 0xfffffffff 32 32 7 Y7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eJ:Y 9850917 8536065 1314852 0xfffff 32 33 5 Y8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eK:Y 22900985856 5368791040 17532194816 0xfffff 32 33 5 Y9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eL:Y 22900985877 5368791057 17532194820 0xfffffffff 32 34 8 Z0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eM:Y 87381 82001 5380 0xfffff 32 33 5 Z1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eN:Y 39728601445 5368858689 34359742756 0x7ffffffff 2080 2145 7 Z2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eO:Y 5506389 4194385 1312004 0xfffff 32 32 4 Z3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eP:Y 13897077 12585041 1312036 0xfffffffff 8521760 8788064 6 Z4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eQ:Y 855641331 33556691 822084640 0x7ffffffff 32 32 5 Z5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sf:Y 25082032151 5402353683 19679678468 0x7fffffffffffffff 34905131040 38177482849 9 Q9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sg:Y 25082032151 5402353683 19679678468 0x7fffffffffffffff 32 32 9 R0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sh:Y 25082032151 5402353683 19679678468 0x7fffffffffffffff 2233928386592 2443359172769 9 R1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eR:Y 25088061463 5407072275 19680989188 0x7ffffffffffffffffffffffff 32 32 10 Z6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eS:Y 25088062935 5407072467 19680990468 0x7fffffffffffffffffffffffffffffffffff 32 32 11 Z7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eT:Y 9850917 8536065 1314852 0xfffff 32 34 6 Z8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eU:Y 9853285 8538177 1315108 0xfffffffff 32 32 7 Z9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eV:Y 41886154791 5377622019 36508532772 0xfffffffff 8521760 8788065 7 Aa=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eW:Y 25081937943 5402263571 19679674372 0xfffffffff 2080 2080 6 Ab=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eX:Y 29127 24771 4356 0x3ffff 32 32 4 Ac=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eY:Y 16110059535 5371330571 10738728964 0x7ffffffff 545392672 579475488 6 Ad=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eZ:Y 10383399 9068547 1314852 0x7ffffffff 32 32 6 Ae=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fA:Y 14114165 12798033 1316132 0x7fffffffffffffff 585610922974906400 640226004170315873 8 Af=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fB:Y 57982062006 4294969490 53687092516 0x7ffffffff 133152 141409 7 Ag=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fC:Y 220533 215121 5412 0x7ffffffff 2080 2080 6 Ah=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fD:Y 56908537205 5368924241 51539612964 0x7fffffffffffffff 2233928386592 2373531867233 8 Ai=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fE:Y 41886314535 5377777667 36508536868 0x7fffffffffffffff 34905131040 37086435360 8 Aj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mp:Y 56922430837 5381507153 51540923684 0x7ffffffffffffffffffffffff 32 33 10 I5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mq:Y 56922430837 5381507153 51540923684 0x7ffffffffffffffffffffffff 2233928386592 2443359168674 10 I7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mr:Y 56922430837 5381507153 51540923684 0x7ffffffffffffffffffffffff 142971416741920 156306250545250 10 J0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ms:Y 56922430837 5381507153 51540923684 0x7ffffffffffffffffffffffff 32 33 10 J1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mt:Y 56922430837 5381507153 51540923684 0x7ffffffffffffffffffffffff 2398662340505216616480 2698495128668123572322 10 J2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tx:Y 25082033623 5402353875 19679679748 0x7ffffffffffffffffffffffff 2080 2145 10 R6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ty:Y 25081939415 5402263763 19679675652 0xffffffffffffffff 2080 2144 8 R7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tz:Y 58888031670 4328523922 54559507748 0xfffffffffffffff 8521760 9054368 8 R8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ua:Y 55616471091 1107296275 54509174816 0x7ffffffff 2080 2144 6 R9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ub:Y 1863687 548867 1314820 0xfffff 32 33 5 S0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uc:Y 55616474355 1107298515 54509175840 0xffffffffffffffff 545392672 596256864 8 S1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ud:Y 42530242599 5402263555 37127979044 0x7ffffffff 32 32 7 S2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ue:Y 58888028214 4328521746 54559506468 0xffffffff 32 32 6 S3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uf:Y 59978550775 5402265811 54576284964 0x7ffffffffffffffffffffffff 585610922974906400 640507479147026529 10 S4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ug:Y 95703 90323 5380 0xffffffff 2080 2144 6 S5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uh:Y 385971671 33644755 352326916 0x7fffffffffffffff 8521760 9054304 8 S6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ui:Y 922975735 33777875 889197860 0x7ffffffffffffffffffffffff 142971416741920 160771942787169 10 S7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uj:Y 39728601408 5368858688 34359742720 0x3ffff 32 35 7 S8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uk:Y 53687094450 2194 53687092256 0xfffff 32 35 7 S9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ul:Y 24696157655 5368799443 19327358212 0xfffffffffffffff 585610922974906400 622211605660571745 8 T0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Um:Y 54761045235 1073948883 53687096352 0xfffffffffffffff 9150170671482912 9722125057927265 8 T1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mu:Y 59056029175 5368932563 53687096612 0xffffffffffffffffffffffff 32 34 10 J3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mv:Y 59056029175 5368932563 53687096612 0xffffffffffffffffffffffff 32 34 10 J4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mw:Y 59056029175 5368932563 53687096612 0xffffffffffffffffffffffff 2398662340505216616480 2624708156773512911009 10 J5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un:Y 822086769 2129 822084640 0xfffff 32 33 5 T2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uo:Y 20719940800 1107370176 19612570624 0xfffffffff 133152 141473 8 T3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Up:Y 145635 141507 4128 0x3fff 32 33 5 T4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uq:Y 212211 207059 5152 0x7ffffff 2080 2145 7 T5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ur:Y 20719939603 1107370003 19612569600 0x7ffffffff 2080 2209 7 T6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Us:Y 37581107235 1073881091 36507226144 0xfffff 32 34 6 T7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ut:Y 38168309795 1107435523 37060874272 0xfffffffff 32 32 7 T8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uu:Y 855641331 33556691 822084640 0x7ffffffff 2080 2080 6 T9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mx:Y 55616683251 1107503315 54509179936 0x7ffffffffffffffffffffffff 32 33 10 J6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma My:Y 55616683251 1107503315 54509179936 0x7ffffffffffffffffffffffff 34905131040 38193997986 10 J7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mz:Y 55616683251 1107503315 54509179936 0x7ffffffffffffffffffffffff 37479099070394009632 41011064949585619106 10 J8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uv:Y 25082032151 5402353683 19679678468 0x7fffffffffffffff 32 32 9 U0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uw:Y 57982283190 4295190674 53687092516 0x7fffffffffffffff 133152 141472 8 U1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ux:Y 58888252854 4328745106 54559507748 0xfffffffffffffffffffffffff 2080 2080 9 U2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uy:Y 59978776055 5402486995 54576289060 0xfffffffffffffffffffffffffffffffffffffff 9150170671482912 9722055247665249 12 U3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uz:Y 869010675 46663891 822346784 0xfffffffffffffff 545392672 596514913 9 U4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Va:Y 58888028214 4328521746 54559506468 0xffffffff 32 32 6 U5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vb:Y 55834578228 4294969360 51539608868 0x3ffff 0 0 5 U6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vc:Y 56706993460 4294969360 52412024100 0x7ffffff 32 32 6 U7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vd:Y 58888031670 4328523922 54559507748 0xfffffffffffffff 34905131040 37086701665 8 U8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ve:Y 57982062006 4294969490 53687092516 0x7ffffffff 2080 2080 6 U9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vf:Y 58888031670 4328523922 54559507748 0xfffffffffffffff 133152 137312 7 V0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vg:Y 55616471091 1107296275 54509174816 0x7ffffffff 32 32 5 V1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Na:Y 58902187446 4341631122 54560556324 0x7ffffffffffffffffffffffff 32 32 9 J9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nb:Y 58902187446 4341631122 54560556324 0x7ffffffffffffffffffffffff 32 32 9 K0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nc:Y 58902187446 4341631122 54560556324 0x7ffffffffffffffffffffffff 9150170671482912 10008000245668067 9 K1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vh:Y 58902408630 4341852306 54560556324 0x7fffffffffffffffffffffffffffffffffff 34905131040 38177487072 10 V2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vi:Y 24702092759 5373427923 19328664836 0x7fffffffffffffff 545392672 596256994 9 V3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kl:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 K6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Km:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 K7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kn:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 K8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ko:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 K9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kp:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 L3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kq:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 L5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kr:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 L7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ks:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 M0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kt:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ku:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 M2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kv:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 M3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kw:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 M4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kx:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 M5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ky:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 M6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kz:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 M7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma La:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 M8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lb:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 38177745124 13 M9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lc:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 N0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ld:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 N1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Le:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 N2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lf:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 N3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lg:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 N4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lh:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Li:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 N6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lj:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 N7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lk:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9853286 13 N8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ll:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 N9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lm:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 O0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ln:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lo:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lp:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lq:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lr:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ls:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lt:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lu:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 O8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lv:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 O9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lw:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lx:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ly:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9853286 13 P2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lz:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ma:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mb:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mc:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Md:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Me:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mf:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mg:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mh:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mi:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mj:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 Q3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mk:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ml:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mm:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mn:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mo:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p3:(((J [(16,17),(5,10),(2,8),(0,6)] 87360 151589 F F&&J [(16,17),(4,11),(4,10),(4,5),(2,8),(0,6)] 153957 87381 (B 4091) (B 4091))&&(J [(10,4),(4,11),(11,31),(10,30),(4,25),(5,24),(4,1),(1,6)] 3271557123 3185 F F&&J [(17,16),(11,10),(10,8),(17,1),(16,0),(14,4),(11,25),(10,24),(8,28),(1,31),(4,30),(0,34),(1,5),(0,2)] 216372 20719861779 (B 4091) (B 4094)))&&((J [(13,17),(13,16),(1,5),(1,2),(5,11),(2,10),(1,8),(0,6)] 220480 159783 F F&&J [(13,16),(1,4)] 217141 159783 F F)&&(J [(12,6),(12,0),(6,14),(0,8),(0,2),(14,35),(14,11),(12,5),(11,16),(8,32),(8,10),(6,4),(5,30),(4,23),(2,20),(0,18)] 39738300736 220533 (B 2047) (B 4091)&&J [(26,14),(26,10),(26,28),(14,4),(4,34),(16,7),(14,25),(10,1),(7,31),(10,13),(7,12),(4,2),(4,6),(2,24),(1,0),(0,30)] 385970199 20719862995 (B 3967) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4:(((J [(6,12),(12,0),(6,8),(8,14),(6,2),(0,32),(14,31),(12,30),(2,26),(8,25),(6,24),(0,1),(2,10),(1,16),(0,4)] 7633633287 87381 (B 3967) (B 4091)&&J [(6,2),(2,8),(0,32),(14,4),(0,16),(12,10),(10,31),(8,30),(6,26),(4,25),(2,24),(0,13)] 7633661952 87381 (B 3967) (B 4091))&&(J [(26,14),(26,12),(26,28),(14,4),(4,34),(14,25),(13,1),(12,31),(4,2),(2,24),(1,0),(0,30)] 117469191 20719861779 (B 3967) (B 4094)&&J [(0,20),(5,18),(2,23),(23,34),(20,32),(18,31),(0,28),(5,26),(2,25),(5,4),(4,14),(2,12),(0,17),(0,1)] 23991418902 9850917 F F))&&((J [(5,0),(0,20),(2,23),(5,18),(23,34),(20,31),(18,30),(0,28),(2,14),(14,25),(0,17),(5,24),(2,16),(0,13)] 20719939584 9850917 F F&&J [(10,6),(6,11),(4,0),(0,5),(11,34),(10,32),(6,30),(5,16),(4,14),(0,12)] 22548664320 3185 F F)&&(J [(26,28),(14,16),(4,32),(2,34),(0,30)] 22900985877 22900985877 (B 3055) (B 3823)&&J [(2,4),(4,0),(0,14),(14,35),(14,16),(2,32),(4,30),(0,17),(4,8),(4,5),(2,10),(0,6)] 39728599077 87381 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p5:(((J [(16,17),(4,11),(4,10),(4,5),(2,8),(0,6)] 153957 87381 F F&&J [(31,12),(17,14),(17,5),(14,0),(12,2),(17,26),(14,11),(12,8),(11,25),(8,24),(6,13),(5,1),(2,35),(1,30),(0,32)] 7633661959 39728601445 (B 4079) (B 4094))&&(J [(17,23),(16,22),(12,18)] 12848241 203889 F F&&J [(11,22),(5,18),(4,6)] 4457553 3185 F F))&&((J [(22,23),(4,11),(4,10),(4,5),(2,8),(0,6)] 9701733 5506389 F F&&J [(4,0),(0,23),(4,22),(0,18),(2,20),(4,11),(0,10),(4,6),(2,8),(0,5)] 13634868 5506389 F F)&&(J [(18,6),(18,0),(18,20),(6,8),(8,34),(0,32),(20,30),(18,28),(8,23),(6,11),(11,26),(2,24),(8,16),(6,14),(5,12),(0,22),(2,10),(0,4)] 22900985877 13897077 F F&&J [(14,12),(12,16),(8,6),(6,10),(16,32),(14,31),(12,30),(10,26),(8,25),(6,24),(1,0),(0,4)] 7633633287 87381 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p6:(((J [(12,14),(14,10),(14,6),(12,8),(16,32),(14,4),(12,2),(10,31),(8,30),(6,26),(4,25),(2,24),(0,13)] 7633661952 87381 F F&&J [(20,8),(8,29),(20,28),(2,24),(8,22),(8,11),(2,18),(4,6),(2,5)] 822086769 5506389 F F)&&(J [(26,29),(24,28),(6,11),(6,10),(11,16),(10,14),(7,13),(6,12),(2,5),(0,4)] 385970199 855641331 F F&&((B 3951)).all (fun a=>((B 3967)).contains a)))&&((((B 3951)).all (fun a=>((B 3967)).contains a)&&((B 3951)).all (fun a=>((B 3967)).contains a))&&(((B 3951)).all (fun a=>((B 3967)).contains a)&&((B 4079)).all (fun a=>a==17452565520||((B 3055)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p7:(((((B 4079)).all (fun a=>a==2181570690||((B 3951)).contains a)&&J [(34,35),(28,29),(22,23),(16,17),(4,11),(4,10),(4,5),(2,8),(1,7),(0,6)] 42540628455 25088062935 (B 4079) (B 4079))&&(J [(34,35),(16,17),(10,5),(5,4),(4,11),(2,8),(0,6)] 22548665685 39728601445 (B 4093) (B 4094)&&J [(22,23),(16,17),(10,5),(5,4),(4,11),(2,8),(0,6)] 5592405 9853285 (B 4093) (B 4094)))&&((J [(0,5),(0,14),(5,12),(12,17),(2,35),(17,32),(14,31),(12,19),(5,20),(2,18),(0,23),(0,1)] 40812150822 9850917 F F&&J [(12,17),(17,35),(14,32),(12,30),(5,18),(2,20),(0,23)] 39738146853 9850917 F F)&&(J [(10,14),(8,16),(6,12),(16,35),(14,31),(12,30),(10,23),(8,19),(6,18),(2,5),(2,1),(1,4)] 37590138915 87381 F F&&J [(14,12),(12,16),(8,6),(6,10),(16,32),(14,31),(12,30),(10,20),(8,19),(6,18),(1,0),(0,4)] 7518027783 87381 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p8:(((J [(31,35),(31,34),(19,23),(19,22),(1,5),(1,2),(5,11),(2,10),(1,8),(0,6)] 56922213696 41886154791 F F&&J [(31,25),(31,22),(20,18),(25,10),(18,8),(22,32),(20,26),(18,2),(10,34),(8,28),(1,4),(4,30),(2,24),(1,6)] 22554084693 25081937943 F F)&&(J [(23,18),(23,17),(20,14),(17,12),(14,11),(23,4),(20,28),(18,34),(17,1),(14,25),(12,31),(11,0),(8,24),(4,30),(1,2),(4,6),(2,26),(1,5),(0,32)] 9853285 25081937943 F F&&J [(12,16),(6,10),(16,33),(14,32),(12,30),(10,21),(8,20),(6,18),(3,0),(0,4)] 13962051597 87381 F F))&&((J [(8,5),(5,17),(5,6),(0,14)] 20805 151589 F F&&J [(8,14),(8,6),(2,0),(6,12),(14,33),(0,31),(12,30),(8,21),(2,19),(6,18),(2,7),(2,3),(0,13)] 11814043659 29127 F F)&&(J [(5,33),(0,32),(2,31),(5,3),(3,17),(2,12),(0,14),(0,1)] 15032385550 151589 F F&&J [(5,17),(2,12),(0,14),(17,33),(14,32),(12,31),(5,21),(2,20),(0,19)] 15036055552 151589 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p9:(((J [(2,20),(20,35),(2,34),(2,32),(23,3),(21,22),(20,17),(17,33),(17,1),(16,19),(3,31),(2,0),(1,18),(0,30),(3,12),(2,11),(1,10),(0,6)] 52626398272 16110059535 F F&&J [(12,0),(12,17),(12,23),(0,5),(5,35),(18,34),(17,13),(5,19),(0,1),(13,32),(12,22),(0,14),(1,20),(0,2),(5,16),(2,11),(1,10),(0,8)] 55848422656 10383399 F F)&&(J [(34,12),(17,0),(14,5),(12,2),(17,22),(14,11),(12,8),(11,20),(8,18),(6,16),(5,4),(4,30),(2,35),(0,32)] 22554169365 39728601445 (B 4087) (B 4094)&&J [(19,23),(19,22),(13,17),(13,16),(1,5),(1,2),(5,11),(2,10),(1,8),(0,6)] 14114112 10383399 F F))&&((J [(19,22),(13,16),(1,4)] 14110773 10383399 F F&&J [(22,23),(16,17),(5,10),(2,8),(0,6)] 5592384 9850917 F F)&&(J [(10,14),(8,16),(6,12),(16,35),(14,34),(12,30),(10,23),(8,22),(6,18),(2,5)] 52626194481 87381 (B 4087) (B 4091)&&J [(2,0),(2,5),(0,35),(5,32),(2,31),(11,8),(8,7),(11,14),(8,12),(7,17),(5,20),(2,18),(0,23),(0,1)] 40802191782 9850917 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q0:(((J [(2,34),(0,32),(5,31),(0,10),(5,8),(2,7),(10,20),(8,18),(7,23),(5,4),(4,14),(2,12),(0,17),(0,1)] 23622321558 9850917 F F&&J [(20,8),(8,35),(20,34),(2,31),(8,22),(8,11),(4,7),(2,18),(4,6),(2,5),(0,1)] 53687094450 5506389 F F)&&(J [(23,7),(7,1),(1,31),(8,35),(7,22),(5,10),(2,34),(1,20)] 55848209716 57982062006 (B 4087) (B 3967)&&J [(0,5),(0,2),(17,6),(14,11),(12,8),(11,30),(8,35),(6,32),(5,23),(2,20),(0,18)] 39738300736 39728601445 (B 4087) (B 4094)))&&((J [(12,17),(17,35),(14,32),(12,30),(5,18),(2,20),(0,23)] 39738146853 9850917 (B 4087) (B 4094)&&J [(14,17),(12,34),(12,0),(0,5),(17,32),(14,30),(12,22),(0,10),(10,18),(2,20),(5,23),(5,4),(4,6),(2,8),(0,11)] 22554084693 9853285 (B 4087) (B 4094))&&(J [(10,8),(10,6),(8,16),(6,14),(10,12),(16,35),(14,34),(12,30),(6,4),(10,2),(8,23),(6,0),(4,22),(2,18),(0,11)] 52626197568 87381 (B 4087) (B 4091)&&J [(12,0),(6,14),(6,8),(12,2),(0,34),(0,17),(14,11),(12,5),(11,32),(2,30),(8,22),(6,20),(5,18),(0,16),(2,10),(0,4)] 22554169365 220533 (B 3071) (B 4091))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1:(((J [(31,1),(31,17),(17,19),(19,32),(1,2),(19,14),(1,20),(17,30),(14,0),(1,18),(2,35),(2,5),(1,12),(0,23)] 39738298405 41886154791 F F&&J [(10,8),(10,11),(16,14),(14,17),(11,4),(10,2),(8,5),(6,0),(5,35),(4,34),(2,32),(0,30)] 56908537152 220533 F F)&&(J [(10,4),(4,16),(16,35),(10,32),(6,17),(5,8),(4,30),(0,14)] 39728601445 220533 F F&&J [(8,11),(14,17),(11,35),(10,34),(8,32),(6,30),(2,5)] 56908533813 220533 F F))&&((J [(8,2),(2,14),(14,35),(8,34),(6,17),(5,10),(2,30),(0,16)] 52613553265 220533 F F&&J [(10,16),(16,34),(16,6),(6,0),(4,32),(10,8),(8,2),(6,14),(2,30),(4,11),(2,5),(0,17)] 22548665685 220533 F F)&&(J [(31,34),(19,22),(1,4)] 56922210357 41886154791 F F&&J [(0,12),(18,35),(17,19),(12,32),(5,20),(1,14),(0,31)] 40812306470 10383399 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2:(((J [(8,10),(10,6),(8,14),(6,35),(14,31),(6,16),(10,30),(8,17),(6,13),(2,5),(2,1),(1,4)] 37581107235 87381 F F&&J [(12,14),(14,10),(14,6),(12,8),(16,32),(14,4),(12,2),(10,31),(8,30),(6,20),(4,19),(2,18),(0,13)] 7518056448 87381 F F)&&(J [(31,35),(31,34),(19,23),(19,22),(13,17),(13,16),(1,5),(1,2),(5,11),(2,10),(1,8),(0,6)] 56922430784 41886314535 F F&&J [(34,31),(31,1),(31,22),(19,16),(22,32),(1,2),(19,14),(1,20),(16,30),(14,0),(1,18),(2,35),(1,5),(0,23),(5,12),(2,10),(1,8),(0,6)] 22554170688 41886154791 F F))&&((J [(8,6),(6,14),(14,35),(10,34),(8,30),(6,17),(2,5)] 52613550129 87381 F F&&J [(18,12),(12,17),(17,35),(18,34),(17,19),(0,13),(0,1),(13,32),(12,22),(5,20),(0,14),(1,16),(0,4)] 55848419380 10383399 F F)&&(J [(12,17),(17,16),(17,6),(16,35),(6,11),(12,10),(11,0),(10,32),(0,5),(6,4),(5,30),(4,14),(0,8)] 39728601408 203889 F F&&J [(12,17),(12,16),(17,34),(16,6),(6,11),(12,10),(11,32),(10,30),(6,14),(2,5),(0,4)] 22548664341 203889 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l3:(((((B 2045)).all (fun a=>((B 2047)).contains a)&&((B 4093)).all (fun a=>a==34905131040||((B 2045)).contains a))&&((F).all (fun a=>a==17452565520||((B 3071)).contains a)&&(F).all (fun a=>a==16515072||((B 4087)).contains a)))&&(((F).all (fun a=>a==4032||((B 4093)).contains a)&&J [(31,33),(25,27),(19,21),(13,15),(7,9),(1,3)] 31632775005 25088062935 (B 4079) (B 4079))&&(J [(12,0),(12,14),(6,2),(2,32),(0,31),(14,11),(2,17),(12,5),(11,30),(8,26),(8,10),(0,16),(6,4),(5,25),(4,24),(2,13),(0,7)] 7633662400 220533 (B 3455) (B 4091)&&J [(6,12),(6,0),(6,8),(8,14),(6,2),(12,32),(0,31),(14,11),(12,17),(12,5),(11,30),(2,26),(8,25),(6,24),(5,13),(0,1),(2,10),(1,16),(0,4)] 7633661959 220533 (B 3455) (B 4091))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g6:(((J [(34,35),(28,29),(16,17),(4,11),(4,10),(4,5),(2,8),(1,7),(0,6)] 42530404839 25082033623 (B 3455) (B 3455)&&J [(6,12),(12,0),(6,14),(0,32),(14,31),(12,30),(8,26),(8,10),(0,16),(6,4),(4,25),(2,24),(0,7)] 7633633728 87381 (B 3967) (B 4091))&&(((B 3455)).all (fun a=>((B 3967)).contains a)&&((B 3455)).all (fun a=>((B 3967)).contains a)))&&((J [(11,10),(29,28),(28,34),(11,4),(11,25),(10,31),(7,1),(1,24),(4,30),(1,0),(0,5)] 838864050 20719861779 (B 3967) (B 4094)&&J [(0,20),(5,18),(2,23),(23,35),(20,32),(18,31),(0,29),(5,26),(2,25),(5,14),(2,12),(0,17),(5,11),(2,8),(0,7)] 41439725952 9850917 F F)&&(((B 3455)).all (fun a=>((B 3967)).contains a)&&((B 3455)).all (fun a=>((B 3967)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j6:(((J [(11,5),(29,28),(28,34),(11,4),(5,10),(11,25),(10,31),(1,7),(5,24),(4,30),(1,0),(0,6)] 855641331 20719862995 (B 3967) (B 4094)&&J [(10,20),(8,22),(6,18),(22,35),(20,31),(18,30),(10,29),(8,25),(6,24),(2,5),(2,1),(1,4)] 38168166435 5506389 F F)&&(J [(29,34),(11,30),(10,24),(5,31),(4,25),(0,7)] 54525955250 55616471091 (B 3455) (B 4094)&&J [(6,10),(11,14),(10,13),(6,12),(2,5),(1,0),(0,4)] 28679 3185 F F))&&((J [(14,18),(20,34),(2,31),(18,30),(14,28),(0,25),(12,24),(2,19),(2,4),(0,13)] 20719861779 1863687 (B 3967) (B 4094)&&J [(14,18),(20,35),(2,31),(18,30),(14,29),(0,25),(12,24),(2,19),(0,13),(2,11),(1,7),(0,6)] 38168168640 1863687 (B 3967) (B 4094))&&(((B 3455)).all (fun a=>((B 3967)).contains a)&&((B 3455)).all (fun a=>((B 3967)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m9:(((((B 3455)).all (fun a=>((B 3967)).contains a)&&J [(34,35),(28,29),(4,11),(2,8),(1,7),(0,6)] 42530245056 25081937943 (B 3967) (B 3967))&&(J [(34,35),(28,29),(4,5),(5,11),(4,10),(2,8),(1,7)] 58888031616 58888028214 (B 3967) (B 3967)&&((B 3455)).all (fun a=>((B 3967)).contains a)))&&((((B 3455)).all (fun a=>((B 3967)).contains a)&&((B 3455)).all (fun a=>((B 3967)).contains a))&&(((B 3455)).all (fun a=>((B 3967)).contains a)&&J [(26,14),(26,12),(26,28),(14,4),(4,34),(14,25),(13,1),(12,31),(4,24),(1,0),(0,30),(4,8),(1,7),(0,6)] 117469632 20719861779 (B 3967) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k0:(((J [(13,12),(16,4),(4,34),(16,25),(13,1),(12,31),(4,24),(1,0),(0,30),(4,10),(1,7),(0,6)] 318846144 20719861779 (B 3967) (B 4094)&&((B 3455)).all (fun a=>((B 3967)).contains a))&&(((B 3455)).all (fun a=>((B 3967)).contains a)&&((B 3455)).all (fun a=>((B 3967)).contains a)))&&((J [(28,29),(16,17),(4,11),(4,10),(4,5),(2,8),(1,7),(0,6)] 654473703 385971671 (B 3455) (B 3455)&&J [(29,17),(29,10),(26,14),(26,28),(14,4),(17,34),(17,7),(14,25),(10,1),(4,31),(1,6),(10,13),(7,24),(7,0),(6,30),(4,12),(1,11),(0,8)] 654473664 20719862995 (B 3967) (B 4094))&&(J [(29,17),(29,16),(29,28),(28,10),(17,4),(4,34),(17,25),(16,7),(10,1),(7,31),(10,13),(7,12),(4,5),(5,24),(4,6),(1,0),(0,30)] 855846963 20719862995 (B 3967) (B 4094)&&J [(16,17),(4,11),(4,10),(4,5),(2,8),(1,7),(0,6)] 162279 95703 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l4:(((((B 3455)).all (fun a=>((B 3967)).contains a)&&((B 3455)).all (fun a=>((B 3967)).contains a))&&(J [(10,6),(6,11),(4,0),(0,5),(11,35),(10,32),(6,30),(5,17),(4,14),(0,12)] 39728599040 3185 F F&&J [(31,35),(30,32),(13,11),(11,8),(11,2),(8,1),(6,0),(2,12),(1,17),(0,14)] 7516221447 39728601408 (B 3451) (B 2045)))&&((J [(6,7),(0,1)] 3250 3185 F F&&J [(8,2),(2,14),(14,34),(8,31),(6,16),(4,7),(2,30),(0,13)] 20401173715 95703 F F)&&(J [(2,0),(2,5),(5,1),(0,34),(1,32),(2,31),(5,30),(1,10),(5,8),(0,7),(2,6),(10,20),(8,18),(7,23),(6,19),(5,4),(4,14),(2,12),(1,17),(0,13)] 24696063447 10383399 F F&&J [(18,0),(18,12),(0,34),(12,32),(18,31),(18,16),(12,10),(16,19),(12,1),(12,8),(10,20),(8,2),(2,14),(2,7),(0,23),(2,5),(1,17),(0,4)] 23622411670 10383399 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n0:(((J [(12,16),(17,32),(16,31),(12,11),(12,10),(11,30),(10,14),(6,13),(2,5),(1,0),(0,4)] 7516221447 203889 F F&&J [(2,4),(14,16),(8,10),(4,34),(2,32),(0,30)] 22548665664 87381 F F)&&(J [(12,16),(17,32),(16,31),(12,11),(12,10),(11,30),(10,14),(6,5),(6,4),(5,13),(4,8),(0,7)] 7516221888 203889 F F&&J [(8,10),(10,14),(14,34),(10,16),(10,2),(8,31),(6,4),(6,0),(4,30),(2,13),(0,7)] 20401173696 87381 F F))&&((J [(34,35),(16,17),(4,11),(4,10),(4,5),(2,8),(1,7),(0,6)] 41876093415 24696157655 F F&&J [(2,14),(8,6),(6,35),(14,31),(6,0),(2,30),(8,17),(7,1),(6,13),(2,10),(1,11),(2,5),(1,4),(0,16)] 37581109475 95703 F F)&&(J [(10,16),(16,14),(14,35),(6,4),(10,2),(8,34),(6,0),(4,30),(2,17),(0,11)] 52613553216 87381 F F&&J [(24,25),(29,35),(28,34),(25,31),(24,30),(6,7),(0,1)] 54760836339 855641331 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l5:(((J [(20,34),(14,32),(2,31),(14,19),(14,13),(13,1),(1,16),(2,18),(1,12),(2,10),(1,8),(0,7)] 23622411648 1863687 (B 3967) (B 4094)&&((B 3455)).all (fun a=>((B 3967)).contains a))&&(((B 3455)).all (fun a=>a==34905131040||((B 1407)).contains a)&&((B 3455)).all (fun a=>a==258048||((B 3451)).contains a)))&&((J [(5,0),(0,20),(2,23),(5,18),(23,34),(20,31),(18,30),(0,28),(2,14),(14,25),(0,17),(5,24),(2,16),(0,13)] 20719939584 9850917 (B 4063) (B 4094)&&J [(5,11),(29,34),(11,31),(10,24),(5,30),(4,25),(0,7)] 20719862976 822086769 (B 3967) (B 4094))&&(((B 3423)).all (fun a=>((B 4063)).contains a)&&((B 3423)).all (fun a=>((B 3967)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n1:(((J [(6,10),(11,17),(10,13),(6,12),(1,0),(0,4)] 143395 3185 F F&&J [(6,16),(11,17),(6,12),(7,13),(6,10),(0,4)] 208050 145635 (B 4094) (B 4094))&&(((B 3454)).all (fun a=>((B 4094)).contains a)&&((B 3454)).all (fun a=>((B 4094)).contains a)))&&((J [(16,17),(5,10),(4,11),(1,7),(0,6)] 212211 212211 (B 3453) (B 3454)&&J [(8,2),(2,14),(14,34),(8,31),(2,30),(6,16),(2,7),(2,4),(0,13)] 20401172499 29127 F F)&&(J [(34,35),(28,29),(16,17),(4,11),(1,7),(0,6)] 38168312000 20719939603 (B 4093) (B 4094)&&J [(34,35),(28,29),(16,17),(5,10),(1,7),(0,6)] 20719940800 38168309795 (B 3453) (B 3454))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n2:(((J [(18,20),(18,19),(20,29),(19,28),(18,25),(10,7),(11,0),(10,2),(7,1),(2,12),(0,14),(2,5),(1,13),(0,4)] 838864050 1863687 (B 4093) (B 4094)&&J [(18,19),(20,29),(19,28),(18,25),(10,7),(11,14),(10,12),(7,13),(2,5),(0,4)] 838864050 1863687 (B 4094) (B 4094))&&(J [(5,11),(29,34),(11,31),(10,24),(5,30),(4,25),(0,7)] 20719862995 855641331 (B 3455) (B 4094)&&J [(17,16),(29,10),(16,4),(10,34),(17,7),(16,25),(4,1),(1,31),(7,6),(10,24),(7,0),(6,30),(4,13),(1,12),(0,11)] 855850176 20719862995 (B 3967) (B 4094)))&&((J [(29,17),(29,28),(28,12),(17,4),(4,34),(17,25),(13,1),(12,31),(4,24),(4,5),(1,0),(0,30)] 587345955 20719861779 (B 3967) (B 4094)&&J [(5,11),(29,28),(28,35),(5,10),(11,31),(10,30),(4,25),(5,24),(4,1),(1,0),(0,6)] 38168166435 822086769 (B 3967) (B 4094))&&(J [(2,5),(2,0),(0,20),(5,23),(2,18),(23,35),(20,31),(18,30),(0,14),(14,29),(0,17),(5,25),(2,24),(0,13)] 38168309760 9850917 F F&&((B 3453)).all (fun a=>((B 3967)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n3:(((((B 3453)).all (fun a=>((B 4093)).contains a)&&((B 3453)).all (fun a=>((B 4093)).contains a))&&(((B 3453)).all (fun a=>((B 3455)).contains a)&&((B 3455)).all (fun a=>((B 3967)).contains a)))&&((((B 3455)).all (fun a=>((B 3967)).contains a)&&((B 3455)).all (fun a=>((B 3967)).contains a))&&(((B 3455)).all (fun a=>a==4032||((B 3453)).contains a)&&((B 3455)).all (fun a=>a==67645734912||((B 3423)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n4:(((J [(34,35),(28,29),(16,17),(4,11),(2,8),(1,7),(0,6)] 42530404800 25082032151 (B 3455) (B 3455)&&J [(14,2),(20,35),(2,32),(14,31),(2,19),(14,13),(13,1),(2,17),(1,18),(2,12),(1,0),(0,5)] 40802344998 1863687 (B 3967) (B 4094))&&(((B 3455)).all (fun a=>((B 3967)).contains a)&&J [(31,33),(25,27),(13,15),(7,9),(1,3)] 66521915261 59978776055 (B 3455) (B 3455)))&&((J [(6,12),(6,0),(6,8),(8,14),(6,2),(12,32),(0,31),(14,11),(12,17),(12,5),(11,30),(2,20),(8,19),(6,18),(5,13),(0,1),(2,10),(1,16),(0,4)] 7518056455 220533 (B 3967) (B 4091)&&J [(4,23),(0,22),(1,19),(5,18),(0,16),(5,12),(1,13),(4,17),(5,10),(4,6),(1,7),(0,11)] 13372659 212211 (B 3447) (B 3454))&&(J [(23,22),(29,10),(22,4),(10,34),(23,7),(22,25),(4,1),(1,31),(7,6),(10,24),(7,0),(6,30),(4,19),(1,18),(0,11)] 869010624 20719862995 (B 3967) (B 4094)&&J [(29,23),(29,22),(29,28),(28,10),(23,4),(4,34),(23,25),(22,7),(10,1),(7,31),(10,19),(7,18),(4,5),(5,24),(4,6),(1,0),(0,30)] 869007411 20719862995 (B 3967) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n5:(((J [(18,19),(19,20),(18,0),(20,28),(19,1),(18,2),(0,25),(1,24),(2,22),(2,12),(1,13),(0,14),(2,10),(1,7),(0,6)] 323749056 1863687 (B 4087) (B 4094)&&J [(18,19),(19,20),(18,0),(20,29),(19,1),(18,2),(0,25),(1,24),(2,23),(2,12),(2,5),(1,13),(0,14)] 596377635 1863687 (B 4087) (B 4094))&&(((B 3447)).all (fun a=>((B 3967)).contains a)&&((B 3447)).all (fun a=>((B 3967)).contains a)))&&((((B 3447)).all (fun a=>((B 4087)).contains a)&&((B 3447)).all (fun a=>((B 4087)).contains a))&&(J [(25,27),(19,21),(7,9),(1,3)] 971247225 869010675 (B 3447) (B 3447)&&J [(34,35),(28,29),(4,5),(5,11),(4,10),(2,8),(1,7)] 58888031616 58888028214 (B 4093) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n6:(((J [(34,35),(28,29),(5,10),(4,11),(2,8)] 56706993460 56706993460 (B 4093) (B 4094)&&J [(28,29),(29,35),(28,34),(24,31),(0,7),(5,10),(4,11),(0,6),(0,1)] 53687094450 822086769 (B 4093) (B 4094))&&(J [(34,35),(28,29),(5,10),(4,11),(2,8),(1,7)] 58888031670 58888031670 (B 4094) (B 4093)&&J [(2,5),(5,18),(2,23),(23,14),(20,12),(0,17),(18,35),(17,32),(14,31),(12,29),(5,26),(2,25),(0,19)] 41449684992 9850917 F F))&&((J [(2,0),(0,5),(2,20),(20,18),(5,23),(23,34),(2,14),(20,12),(0,17),(18,32),(17,31),(14,28),(12,26),(5,25),(2,22),(0,19)] 23997186048 9850917 F F&&J [(5,2),(2,0),(5,17),(2,14),(2,12),(0,35),(17,34),(14,32),(12,22),(5,23),(2,20),(0,18),(5,11),(2,10),(0,8)] 55848209664 9850917 F F)&&(J [(29,34),(11,30),(10,24),(5,31),(4,25),(0,7)] 54525955250 55616471091 F F&&J [(2,0),(0,34),(5,12),(12,17),(2,32),(17,31),(14,22),(12,19),(5,20),(2,18),(0,23),(5,10),(2,8),(0,7)] 23628088704 9850917 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n7:(((J [(0,14),(5,17),(5,12),(2,35),(17,34),(14,32),(12,22),(5,20),(0,23),(2,18),(0,4)] 55848206388 9850917 F F&&(F).all (fun a=>a==63||((B 4094)).contains a))&&((F).all (fun a=>a==4032||((B 4093)).contains a)&&J [(18,0),(0,12),(18,20),(12,2),(2,35),(20,32),(0,31),(18,29),(0,19),(14,1),(12,26),(2,23),(1,5),(0,17),(5,25),(2,11),(1,8),(0,7)] 41439881600 10383399 F F))&&((J [(18,0),(0,12),(12,20),(20,2),(2,14),(14,34),(14,23),(20,5),(0,17),(18,32),(17,31),(0,19),(14,1),(12,28),(5,26),(2,25),(1,22),(0,16)] 23997276160 10383399 F F&&J [(31,33),(25,27),(19,21),(13,15),(7,9),(1,3)] 65447120700 58902408630 F F)&&(J [(12,0),(12,14),(6,2),(2,32),(0,31),(14,11),(2,17),(12,5),(11,30),(8,20),(8,10),(0,16),(6,4),(5,19),(4,18),(2,13),(0,7)] 7518056896 220533 (B 3455) (B 4091)&&J [(6,12),(12,0),(6,8),(8,14),(6,2),(0,32),(14,31),(12,30),(2,20),(8,19),(6,18),(0,1),(2,10),(1,16),(0,4)] 7518027783 87381 (B 3967) (B 4091))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n8:(((J [(6,12),(12,0),(6,14),(0,32),(14,31),(12,30),(8,20),(8,10),(0,16),(6,4),(4,19),(2,18),(0,7)] 7518028224 87381 (B 3967) (B 4091)&&J [(8,10),(10,6),(8,14),(6,16),(10,12),(16,34),(14,31),(12,30),(10,2),(8,22),(6,4),(6,0),(4,19),(2,18),(0,7)] 20406076608 87381 (B 4087) (B 4091))&&(J [(0,5),(5,22),(1,19),(0,18),(0,10),(10,12),(1,13),(5,17),(5,4),(4,6),(1,7),(0,11)] 4981971 145635 (B 4087) (B 4094)&&((B 3447)).all (fun a=>((B 3967)).contains a)))&&((((B 3447)).all (fun a=>((B 3967)).contains a)&&((B 3447)).all (fun a=>((B 4087)).contains a))&&(((B 3447)).all (fun a=>((B 4087)).contains a)&&J [(31,33),(19,21),(7,9),(1,3)] 31146116957 24702092759 (B 3447) (B 3447))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n9:(((J [(34,35),(31,33),(22,23),(19,21),(4,11),(1,9),(4,10),(4,5),(1,7),(2,8),(1,3),(0,6)] 48330181485 24702092759 (B 3447) (B 3447)&&J [(6,0),(6,14),(6,2),(12,33),(0,32),(12,17),(14,11),(12,5),(11,30),(2,21),(8,20),(6,18),(5,15),(0,3),(3,16),(2,10),(0,4)] 13962104845 220533 (B 3583) (B 4091))&&(J [(34,35),(31,33),(28,29),(25,27),(22,23),(19,21),(16,17),(13,15),(1,2),(4,11),(2,9),(1,8),(0,6)] 49085340480 25088061463 (B 4079) (B 4079)&&J [(12,0),(6,14),(6,8),(0,33),(14,32),(12,30),(8,27),(0,16),(8,10),(6,4),(4,26),(2,24),(0,9)] 14176748352 87381 (B 3583) (B 4091)))&&((J [(34,35),(31,33),(28,29),(25,27),(16,17),(13,15),(4,11),(1,9),(0,6)] 44711451200 20719939603 (B 4093) (B 4094)&&J [(31,33),(7,9),(1,3)] 64424513340 57982062006 (B 3583) (B 3967))&&(J [(27,26),(29,10),(26,17),(27,4),(26,28),(10,15),(15,34),(17,7),(15,1),(10,25),(7,31),(4,6),(10,14),(1,0),(0,24),(7,12),(6,30),(4,11),(1,9),(0,8)] 755161920 20719862995 (B 3583) (B 4094)&&J [(34,35),(28,29),(16,17),(4,11),(2,8),(1,7),(0,6)] 42530404800 25082032151 (B 4079) (B 4079))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1:(((((B 2015)).all (fun a=>((B 2047)).contains a)&&((B 2031)).all (fun a=>((B 4079)).contains a))&&(((B 2039)).all (fun a=>((B 2047)).contains a)&&((B 2043)).all (fun a=>((B 2047)).contains a)))&&((((B 3039)).all (fun a=>((B 3071)).contains a)&&((B 3055)).all (fun a=>((B 4079)).contains a))&&(((B 3063)).all (fun a=>((B 3071)).contains a)&&((B 3067)).all (fun a=>((B 4091)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o3:(((((B 3423)).all (fun a=>((B 3455)).contains a)&&((B 3439)).all (fun a=>((B 3455)).contains a))&&(((B 3447)).all (fun a=>((B 3967)).contains a)&&((B 3447)).all (fun a=>((B 3455)).contains a)))&&((((B 3451)).all (fun a=>((B 3455)).contains a)&&((B 3453)).all (fun a=>((B 3455)).contains a))&&(((B 3454)).all (fun a=>((B 3455)).contains a)&&((B 3551)).all (fun a=>((B 3583)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o5:(((((B 3567)).all (fun a=>((B 4079)).contains a)&&((B 3575)).all (fun a=>((B 3583)).contains a))&&(((B 3579)).all (fun a=>((B 3583)).contains a)&&((B 3581)).all (fun a=>((B 3583)).contains a)))&&((((B 3581)).all (fun a=>((B 4093)).contains a)&&((B 3581)).all (fun a=>((B 3583)).contains a))&&(((B 3581)).all (fun a=>((B 3583)).contains a)&&((B 3582)).all (fun a=>((B 3583)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o7:(((((B 3823)).all (fun a=>((B 4079)).contains a)&&((B 3935)).all (fun a=>((B 3967)).contains a))&&(((B 3951)).all (fun a=>((B 4079)).contains a)&&((B 3959)).all (fun a=>((B 3967)).contains a)))&&((((B 3963)).all (fun a=>((B 3967)).contains a)&&((B 3965)).all (fun a=>((B 3967)).contains a))&&(((B 3965)).all (fun a=>((B 3967)).contains a)&&((B 3965)).all (fun a=>((B 4093)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C4:(((B 3965)).all (fun a=>((B 3967)).contains a)&&(((B 3966)).all (fun a=>((B 3967)).contains a)&&((B 4015)).all (fun a=>((B 4079)).contains a)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lC:b7.all (kW 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lD:j2.all (kX 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lE:lI.all (kY 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lF:lJ.all (kZ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lG:lK.all (lA 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lH:lL.all (lB 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gE:hG.all (fF 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gF:hH.all (fG 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gG:hI.all (fH 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gH:hJ.all (fI 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gI:hO.all (fJ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gJ:hQ.all (fK 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gK:hU.all (fL 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gL:hV.all (fM 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gM:hW.all (fN 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gN:hX.all (fO 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gO:hY.all (fP 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pn:Pr.all (Nd 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Po:Ps.all (Nf 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ei:(v0.take 1).all (u9 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ej:((v0.drop 1).take 1).all (u9 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ek:(v0.drop 2).all (u9 9)=true:=by decide +kernel
lemma Pp:v0.all (u9 9)=true:=B8 v0 (u9 9) 1 Ei (w9 v0 (u9 9) 1 1 Ej Ek)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gP:hZ.all (fQ 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gQ:iA.all (fR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gR:iB.all (fS 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS:iC.all (fT 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gT:iD.all (fU 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gU:iE.all (fV 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gV:iF.all (fW 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gW:iG.all (fX 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gX:iH.all (fY 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gY:iI.all (fZ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gZ:iJ.all (gA 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hB:iK.all (gB 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC:iL.all (gC 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hE:iM.all (gD 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ge:Gs.all (Fi 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gf:Gt.all (Fj 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gg:Gu.all (Fk 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gh:Gv.all (Fl 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dy:(z5.take 8).all (z4 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dz:(z5.drop 8).all (z4 10)=true:=by decide +kernel
lemma Gi:z5.all (z4 10)=true:=B8 z5 (z4 10) 8 Dy Dz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wv:Yh.all (Vj 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ww:Yi.all (Vk 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wx:Yj.all (Vl 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wy:Yk.all (Vm 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wz:Yl.all (Vn 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xa:Ym.all (Vo 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xb:Yn.all (Vp 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xc:Yo.all (Vq 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xd:Yp.all (Vr 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xe:Yq.all (Vs 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xf:Yr.all (Vt 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xg:Ys.all (Vu 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xh:Yt.all (Vv 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xi:Yu.all (Vw 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xj:Yv.all (Vx 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xk:Yw.all (Vy 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gj:Gw.all (Fm 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gk:Gx.all (Fn 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gl:Gy.all (Fo 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xl:Yx.all (Vz 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xm:Yy.all (Wa 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xn:Yz.all (Wb 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xo:Za.all (Wc 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xp:Zb.all (Wd 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xq:Zc.all (We 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xr:Zd.all (Wf 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xs:Ze.all (Wg 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gm:Gz.all (Fp 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gn:Ha.all (Fq 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Go:Hb.all (Fr 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xt:Zf.all (Wh 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xu:Zg.all (Wi 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xv:Zh.all (Wj 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wu:z9.all (fun s=>!j7 5402486995 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fw:(j0.take 20).all (h9 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fx:((j0.drop 20).take 9).all (h9 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fy:((j0.drop 29).take 8).all (h9 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fz:((j0.drop 37).take 5).all (h9 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ga:((j0.drop 42).take 8).all (h9 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gb:(j0.drop 50).all (h9 11)=true:=by decide +kernel
lemma Sj:j0.all (h9 11)=true:=B8 j0 (h9 11) 20 Fw (w9 j0 (h9 11) 20 9 Fx (w9 j0 (h9 11) 29 8 Fy (w9 j0 (h9 11) 37 5 Fz (w9 j0 (h9 11) 42 8 Ga Gb))))
lemma Xw:z9.all (h9 12)=true:=Cr 59978776055 5402486995 54576289060 0xfffffffffffffffffffffffffffffffffffffff 9150170671482912 9 z9 Wu Sj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xx:Zi.all (Wk 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xy:Zj.all (Wl 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xz:Zk.all (Wm 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ya:Zl.all (Wn 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yb:Zm.all (Wo 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yc:Zn.all (Wp 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yd:Zo.all (Wq 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ye:Zp.all (Wr 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gp:Hc.all (Fs 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gq:Hd.all (Ft 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gr:He.all (Fu 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yf:Zq.all (Ws 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yg:Zr.all (Wt 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ni:(let inpw:=Id;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nj:(let inpw:=Ie;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nk:(let inpw:=If;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nl:(let inpw:=Ig;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nm:(let inpw:=Ih;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nn:(let inpw:=Ii;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma No:(let inpw:=Ij;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Np:(let inpw:=Ik;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nq:(let inpw:=Il;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nr:(let inpw:=Im;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ns:(let inpw:=In;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nt:(let inpw:=Io;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nu:(let inpw:=Ip;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nv:(let inpw:=Iq;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nw:(let inpw:=Ir;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nx:(let inpw:=Is;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ny:(let inpw:=It;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 38177745124 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 true 13 0 (Nat.sub 38177745124 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nz:(let inpw:=Iu;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oa:(let inpw:=Iv;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ob:(let inpw:=Iw;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oc:(let inpw:=Ix;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Od:(let inpw:=Iy;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oe:(let inpw:=Iz;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Of:(let inpw:=Ja;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Og:(let inpw:=Jb;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oh:(let inpw:=Jc;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9853286 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 true 13 0 (Nat.sub 9853286 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oi:(let inpw:=Jd;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oj:(let inpw:=Je;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ok:(let inpw:=Jf;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ol:(let inpw:=Jg;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Om:(let inpw:=Jh;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma On:(let inpw:=Ji;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oo:(let inpw:=Jj;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Op:(let inpw:=Jk;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oq:(let inpw:=Jl;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Os:(let inpw:=Jm;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ot:(let inpw:=Jn;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ou:(let inpw:=Jo;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ov:(let inpw:=Jp;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ow:(let inpw:=Jq;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9853286 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 true 13 0 (Nat.sub 9853286 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ox:(let inpw:=Jr;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oy:(let inpw:=Js;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oz:(let inpw:=Jt;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pa:(let inpw:=Ju;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pb:(let inpw:=Jv;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pc:(let inpw:=Jw;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pd:(let inpw:=Jx;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pe:(let inpw:=Jy;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pf:(let inpw:=Jz;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pg:(let inpw:=Ka;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ph:(let inpw:=Kb;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pi:(let inpw:=Kc;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pj:(let inpw:=Kd;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pk:(let inpw:=Ke;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pl:(let inpw:=Kf;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pm:(let inpw:=Kg;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
lemma s0:H 151589 F 3:=a8 kQ Z lC
lemma s1:H 87360 F 3:=N (M':=151589) (A':=F) [(16,17),(5,10),(2,8),(0,6)] (a1 (a9 p3)) s0
lemma d6:H 87381 (B 4091) 6:=a8 kR (G (a6 4091 (a5 s1)) Z) lD
lemma lM:H 153957 (B 4091) 6:=N (M':=87381) (A':=(B 4091)) [(16,17),(4,11),(4,10),(4,5),(2,8),(0,6)] (a2 (a9 p3)) d6
lemma m0:H 3185 F 3:=a8 kS Z lE
lemma lN:H 3271557123 F 3:=N (M':=3185) (A':=F) [(10,4),(4,11),(11,31),(10,30),(4,25),(5,24),(4,1),(1,6)] (a1 (b2 p3)) m0
lemma m1:H 20719861779 (B 4094) 5:=a8 kT (G (a6 4094 (a5 lN)) Z) lF
lemma lO:H 216372 (B 4091) 5:=N (M':=20719861779) (A':=(B 4094)) [(17,16),(11,10),(10,8),(17,1),(16,0),(14,4),(11,25),(10,24),(8,28),(1,31),(4,30),(0,34),(1,5),(0,2)] (a2 (b2 p3)) m1
lemma q8:H 203889 F 5:=a8 kU (G m0 Z) lG
lemma Bf:H 159783 F 4:=a8 kV (G s0 Z) lH
lemma iN:H 220480 F 4:=N (M':=159783) (A':=F) [(13,17),(13,16),(1,5),(1,2),(5,11),(2,10),(1,8),(0,6)] (a1 (b5 p3)) Bf
lemma iO:H 217141 F 4:=N (M':=159783) (A':=F) [(13,16),(1,4)] (a2 (b5 p3)) Bf
lemma q6:H 220533 (B 4091) 8:=a8 eG (G lM (G d6 (G lO (G (a6 4091 (a5 q8)) (G (a6 4091 (a5 iN)) (G (a6 4091 (a5 iO)) Z)))))) gE
lemma v8:H 39738300736 (B 2047) 8:=N (M':=220533) (A':=(B 4091)) [(12,6),(12,0),(6,14),(0,8),(0,2),(14,35),(14,11),(12,5),(11,16),(8,32),(8,10),(6,4),(5,30),(4,23),(2,20),(0,18)] (a1 (a7 p3)) q6
lemma q7:H 20719862995 (B 4094) 7:=a8 eH (G m1 Z) gF
lemma D6:H 385970199 (B 3967) 7:=N (M':=20719862995) (A':=(B 4094)) [(26,14),(26,10),(26,28),(14,4),(4,34),(16,7),(14,25),(10,1),(7,31),(10,13),(7,12),(4,2),(4,6),(2,24),(1,0),(0,30)] (a2 (a7 p3)) q7
lemma Ak:H 7633633287 (B 3967) 6:=N (M':=87381) (A':=(B 4091)) [(6,12),(12,0),(6,8),(8,14),(6,2),(0,32),(14,31),(12,30),(2,26),(8,25),(6,24),(0,1),(2,10),(1,16),(0,4)] (a1 (a9 p4)) d6
lemma A4:H 25081937943 (B 3967) 7:=a8 eI (G Ak Z) gG
lemma iP:H 7633661952 (B 3967) 6:=N (M':=87381) (A':=(B 4091)) [(6,2),(2,8),(0,32),(14,4),(0,16),(12,10),(10,31),(8,30),(6,26),(4,25),(2,24),(0,13)] (a2 (a9 p4)) d6
lemma iQ:H 117469191 (B 3967) 5:=N (M':=20719861779) (A':=(B 4094)) [(26,14),(26,12),(26,28),(14,4),(4,34),(14,25),(13,1),(12,31),(4,2),(2,24),(1,0),(0,30)] (a1 (b2 p4)) m1
lemma f7:H 9850917 F 5:=a8 eJ (G s0 Z) gH
lemma t4:H 23991418902 F 5:=N (M':=9850917) (A':=F) [(0,20),(5,18),(2,23),(23,34),(20,32),(18,31),(0,28),(5,26),(2,25),(5,4),(4,14),(2,12),(0,17),(0,1)] (a2 (b2 p4)) f7
lemma D7:H 20719939584 F 5:=N (M':=9850917) (A':=F) [(5,0),(0,20),(2,23),(5,18),(23,34),(20,31),(18,30),(0,28),(2,14),(14,25),(0,17),(5,24),(2,16),(0,13)] (a1 (b5 p4)) f7
lemma iR:H 22548664320 F 3:=N (M':=3185) (A':=F) [(10,6),(6,11),(4,0),(0,5),(11,34),(10,32),(6,30),(5,16),(4,14),(0,12)] (a2 (b5 p4)) m0
lemma iS:H 22900985856 (B 3823) 5:=a8 eK (G (a6 3823 (a5 iR)) Z) gI
lemma iT:H 22900985877 (B 3823) 8:=a8 eL (G iS Z) gJ
lemma iU:H 22900985877 (B 3055) 8:=N (M':=22900985877) (A':=(B 3823)) [(26,28),(14,16),(4,32),(2,34),(0,30)] (a1 (a7 p4)) iT
lemma f1:H 87381 F 5:=a8 eM (G s1 Z) gK
lemma iV:H 39728599077 F 5:=N (M':=87381) (A':=F) [(2,4),(4,0),(0,14),(14,35),(14,16),(2,32),(4,30),(0,17),(4,8),(4,5),(2,10),(0,6)] (a2 (a7 p4)) f1
lemma x8:H 153957 F 5:=N (M':=87381) (A':=F) [(16,17),(4,11),(4,10),(4,5),(2,8),(0,6)] (a1 (a9 p5)) f1
lemma A5:H 39728601445 (B 4094) 7:=a8 eN (G (a6 4094 (a5 iV)) (G (a6 4094 (a5 x8)) Z)) gL
lemma iW:H 7633661959 (B 4079) 7:=N (M':=39728601445) (A':=(B 4094)) [(31,12),(17,14),(17,5),(14,0),(12,2),(17,26),(14,11),(12,8),(11,25),(8,24),(6,13),(5,1),(2,35),(1,30),(0,32)] (a2 (a9 p5)) A5
lemma Al:H 12848241 F 5:=N (M':=203889) (A':=F) [(17,23),(16,22),(12,18)] (a1 (b2 p5)) q8
lemma iX:H 4457553 F 3:=N (M':=3185) (A':=F) [(11,22),(5,18),(4,6)] (a2 (b2 p5)) m0
lemma v9:H 5506389 F 4:=a8 eO (G iX Z) gM
lemma iY:H 9701733 F 4:=N (M':=5506389) (A':=F) [(22,23),(4,11),(4,10),(4,5),(2,8),(0,6)] (a1 (b5 p5)) v9
lemma D8:H 13634868 F 4:=N (M':=5506389) (A':=F) [(4,0),(0,23),(4,22),(0,18),(2,20),(4,11),(0,10),(4,6),(2,8),(0,5)] (a2 (b5 p5)) v9
lemma Am:H 13897077 F 6:=a8 eP (G Al (G iY (G v9 (G D8 Z)))) gN
lemma iZ:H 22900985877 F 6:=N (M':=13897077) (A':=F) [(18,6),(18,0),(18,20),(6,8),(8,34),(0,32),(20,30),(18,28),(8,23),(6,11),(11,26),(2,24),(8,16),(6,14),(5,12),(0,22),(2,10),(0,4)] (a1 (a7 p5)) Am
lemma An:H 7633633287 F 5:=N (M':=87381) (A':=F) [(14,12),(12,16),(8,6),(6,10),(16,32),(14,31),(12,30),(10,26),(8,25),(6,24),(1,0),(0,4)] (a2 (a7 p5)) f1
lemma jA:H 7633661952 F 5:=N (M':=87381) (A':=F) [(12,14),(14,10),(14,6),(12,8),(16,32),(14,4),(12,2),(10,31),(8,30),(6,26),(4,25),(2,24),(0,13)] (a1 (a9 p6)) f1
lemma jB:H 822086769 F 4:=N (M':=5506389) (A':=F) [(20,8),(8,29),(20,28),(2,24),(8,22),(8,11),(2,18),(4,6),(2,5)] (a2 (a9 p6)) v9
lemma Ao:H 855641331 F 5:=a8 eQ (G jB Z) gO
lemma jC:H 385970199 F 5:=N (M':=855641331) (A':=F) [(26,29),(24,28),(6,11),(6,10),(11,16),(10,14),(7,13),(6,12),(2,5),(0,4)] (a1 (b2 p6)) Ao
lemma Rz:X 25082032151 (B 3951) 9 []:=f3 Sf (G (a3 (a2 (b2 p6)) D6) (G (a3 (a1 (b5 p6)) A4) (G (a3 (a2 (b5 p6)) iP) (G (a3 (a1 (a7 p6)) iQ) (G (a6 3951 (a5 t4)) (G (a6 3951 (a5 D7)) Z)))))) Pn
lemma Sa:X 25082032151 (B 3055) 9 [2181570690]:=f3 Sg (G iU Z) Po
lemma Sb:X 25082032151 (B 4079) 9 [17452565520,2181570690]:=f3 Sh (G iW (G (a6 4079 (a5 iZ)) (G (a6 4079 (a5 An)) (G (a6 4079 (a5 jA)) (G (a6 4079 (a5 jC)) (G (a6 4079 (a5 D7)) (G (a6 4079 (a5 t4)) Z))))))) Pp
lemma Sc:X 25082032151 (B 4079) 9 [2181570690]:=i0 17452565520 (a2 (a7 p6)) Sa Sb
lemma Sd:X 25082032151 (B 4079) 9 []:=i0 2181570690 (a1 (a9 p7)) Rz Sc
lemma Ap:H 25082032151 (B 4079) 9:=q9 Sd
lemma Aq:H 25088061463 (B 4079) 10:=a8 eR (G Ap Z) gP
lemma D9:H 25088062935 (B 4079) 11:=a8 eS (G Aq Z) gQ
lemma E0:H 42540628455 (B 4079) 11:=N (M':=25088062935) (A':=(B 4079)) [(34,35),(28,29),(22,23),(16,17),(4,11),(4,10),(4,5),(2,8),(1,7),(0,6)] (a2 (a9 p7)) D9
lemma jD:H 22548665685 (B 4093) 7:=N (M':=39728601445) (A':=(B 4094)) [(34,35),(16,17),(10,5),(5,4),(4,11),(2,8),(0,6)] (a1 (b2 p7)) A5
lemma E1:H 9850917 (B 4094) 6:=a8 eT (G (a6 4094 (a5 s0)) Z) gR
lemma Ar:H 9853285 (B 4094) 7:=a8 eU (G E1 Z) gS
lemma jE:H 5592405 (B 4093) 7:=N (M':=9853285) (A':=(B 4094)) [(22,23),(16,17),(10,5),(5,4),(4,11),(2,8),(0,6)] (a2 (b2 p7)) Ar
lemma As:H 40812150822 F 5:=N (M':=9850917) (A':=F) [(0,5),(0,14),(5,12),(12,17),(2,35),(17,32),(14,31),(12,19),(5,20),(2,18),(0,23),(0,1)] (a1 (b5 p7)) f7
lemma At:H 39738146853 F 5:=N (M':=9850917) (A':=F) [(12,17),(17,35),(14,32),(12,30),(5,18),(2,20),(0,23)] (a2 (b5 p7)) f7
lemma jF:H 37590138915 F 5:=N (M':=87381) (A':=F) [(10,14),(8,16),(6,12),(16,35),(14,31),(12,30),(10,23),(8,19),(6,18),(2,5),(2,1),(1,4)] (a1 (a7 p7)) f1
lemma Au:H 7518027783 F 5:=N (M':=87381) (A':=F) [(14,12),(12,16),(8,6),(6,10),(16,32),(14,31),(12,30),(10,20),(8,19),(6,18),(1,0),(0,4)] (a2 (a7 p7)) f1
lemma x9:H 41886154791 F 7:=a8 eV (G As (G At (G jF (G Au Z)))) gT
lemma jG:H 56922213696 F 7:=N (M':=41886154791) (A':=F) [(31,35),(31,34),(19,23),(19,22),(1,5),(1,2),(5,11),(2,10),(1,8),(0,6)] (a1 (a9 p8)) x9
lemma Av:H 25081937943 F 6:=a8 eW (G t4 (G An Z)) gU
lemma jH:H 22554084693 F 6:=N (M':=25081937943) (A':=F) [(31,25),(31,22),(20,18),(25,10),(18,8),(22,32),(20,26),(18,2),(10,34),(8,28),(1,4),(4,30),(2,24),(1,6)] (a2 (a9 p8)) Av
lemma jI:H 9853285 F 6:=N (M':=25081937943) (A':=F) [(23,18),(23,17),(20,14),(17,12),(14,11),(23,4),(20,28),(18,34),(17,1),(14,25),(12,31),(11,0),(8,24),(4,30),(1,2),(4,6),(2,26),(1,5),(0,32)] (a1 (b2 p8)) Av
lemma jJ:H 13962051597 F 5:=N (M':=87381) (A':=F) [(12,16),(6,10),(16,33),(14,32),(12,30),(10,21),(8,20),(6,18),(3,0),(0,4)] (a2 (b2 p8)) f1
lemma jK:H 20805 F 3:=N (M':=151589) (A':=F) [(8,5),(5,17),(5,6),(0,14)] (a1 (b5 p8)) s0
lemma E2:H 29127 F 4:=a8 eX (G jK Z) gV
lemma jL:H 11814043659 F 4:=N (M':=29127) (A':=F) [(8,14),(8,6),(2,0),(6,12),(14,33),(0,31),(12,30),(8,21),(2,19),(6,18),(2,7),(2,3),(0,13)] (a2 (b5 p8)) E2
lemma jM:H 15032385550 F 3:=N (M':=151589) (A':=F) [(5,33),(0,32),(2,31),(5,3),(3,17),(2,12),(0,14),(0,1)] (a1 (a7 p8)) s0
lemma jN:H 15036055552 F 3:=N (M':=151589) (A':=F) [(5,17),(2,12),(0,14),(17,33),(14,32),(12,31),(5,21),(2,20),(0,19)] (a2 (a7 p8)) s0
lemma jO:H 16110059535 F 6:=a8 eY (G jJ (G Au (G jL (G jM (G jN Z))))) gW
lemma jP:H 52626398272 F 6:=N (M':=16110059535) (A':=F) [(2,20),(20,35),(2,34),(2,32),(23,3),(21,22),(20,17),(17,33),(17,1),(16,19),(3,31),(2,0),(1,18),(0,30),(3,12),(2,11),(1,10),(0,6)] (a1 (a9 p9)) jO
lemma k6:H 10383399 F 6:=a8 eZ (G f7 Z) gX
lemma Aw:H 55848422656 F 6:=N (M':=10383399) (A':=F) [(12,0),(12,17),(12,23),(0,5),(5,35),(18,34),(17,13),(5,19),(0,1),(13,32),(12,22),(0,14),(1,20),(0,2),(5,16),(2,11),(1,10),(0,8)] (a2 (a9 p9)) k6
lemma jQ:H 22554169365 (B 4087) 7:=N (M':=39728601445) (A':=(B 4094)) [(34,12),(17,0),(14,5),(12,2),(17,22),(14,11),(12,8),(11,20),(8,18),(6,16),(5,4),(4,30),(2,35),(0,32)] (a1 (b2 p9)) A5
lemma jR:H 14114112 F 6:=N (M':=10383399) (A':=F) [(19,23),(19,22),(13,17),(13,16),(1,5),(1,2),(5,11),(2,10),(1,8),(0,6)] (a2 (b2 p9)) k6
lemma jS:H 14110773 F 6:=N (M':=10383399) (A':=F) [(19,22),(13,16),(1,4)] (a1 (b5 p9)) k6
lemma jT:H 5592384 F 5:=N (M':=9850917) (A':=F) [(22,23),(16,17),(5,10),(2,8),(0,6)] (a2 (b5 p9)) f7
lemma Ax:H 14114165 F 8:=a8 fA (G jR (G jS (G Am (G q8 (G x8 (G f1 (G jT (G f7 (G Al (G D8 Z)))))))))) gY
lemma jU:H 52626194481 (B 4087) 6:=N (M':=87381) (A':=(B 4091)) [(10,14),(8,16),(6,12),(16,35),(14,34),(12,30),(10,23),(8,22),(6,18),(2,5)] (a1 (a7 p9)) d6
lemma A6:H 40802191782 F 5:=N (M':=9850917) (A':=F) [(2,0),(2,5),(0,35),(5,32),(2,31),(11,8),(8,7),(11,14),(8,12),(7,17),(5,20),(2,18),(0,23),(0,1)] (a2 (a7 p9)) f7
lemma A7:H 23622321558 F 5:=N (M':=9850917) (A':=F) [(2,34),(0,32),(5,31),(0,10),(5,8),(2,7),(10,20),(8,18),(7,23),(5,4),(4,14),(2,12),(0,17),(0,1)] (a1 (a9 q0)) f7
lemma E3:H 53687094450 F 4:=N (M':=5506389) (A':=F) [(20,8),(8,35),(20,34),(2,31),(8,22),(8,11),(4,7),(2,18),(4,6),(2,5),(0,1)] (a2 (a9 q0)) v9
lemma t5:H 57982062006 (B 3967) 7:=a8 fB (G (a6 3967 (a5 A6)) (G (a6 3967 (a5 A7)) (G (a6 3967 (a5 E3)) Z))) gZ
lemma jV:H 55848209716 (B 4087) 7:=N (M':=57982062006) (A':=(B 3967)) [(23,7),(7,1),(1,31),(8,35),(7,22),(5,10),(2,34),(1,20)] (a1 (b2 q0)) t5
lemma jW:H 39738300736 (B 4087) 7:=N (M':=39728601445) (A':=(B 4094)) [(0,5),(0,2),(17,6),(14,11),(12,8),(11,30),(8,35),(6,32),(5,23),(2,20),(0,18)] (a2 (b2 q0)) A5
lemma jX:H 39738146853 (B 4087) 6:=N (M':=9850917) (A':=(B 4094)) [(12,17),(17,35),(14,32),(12,30),(5,18),(2,20),(0,23)] (a1 (b5 q0)) E1
lemma jY:H 22554084693 (B 4087) 7:=N (M':=9853285) (A':=(B 4094)) [(14,17),(12,34),(12,0),(0,5),(17,32),(14,30),(12,22),(0,10),(10,18),(2,20),(5,23),(5,4),(4,6),(2,8),(0,11)] (a2 (b5 q0)) Ar
lemma jZ:H 52626197568 (B 4087) 6:=N (M':=87381) (A':=(B 4091)) [(10,8),(10,6),(8,16),(6,14),(10,12),(16,35),(14,34),(12,30),(6,4),(10,2),(8,23),(6,0),(4,22),(2,18),(0,11)] (a1 (a7 q0)) d6
lemma E4:H 22554169365 (B 3071) 8:=N (M':=220533) (A':=(B 4091)) [(12,0),(6,14),(6,8),(12,2),(0,34),(0,17),(14,11),(12,5),(11,32),(2,30),(8,22),(6,20),(5,18),(0,16),(2,10),(0,4)] (a2 (a7 q0)) q6
lemma Ay:H 39738298405 F 7:=N (M':=41886154791) (A':=F) [(31,1),(31,17),(17,19),(19,32),(1,2),(19,14),(1,20),(17,30),(14,0),(1,18),(2,35),(2,5),(1,12),(0,23)] (a1 (a9 q1)) x9
lemma y0:H 220533 F 6:=a8 fC (G x8 (G f1 Z)) hB
lemma kA:H 56908537152 F 6:=N (M':=220533) (A':=F) [(10,8),(10,11),(16,14),(14,17),(11,4),(10,2),(8,5),(6,0),(5,35),(4,34),(2,32),(0,30)] (a2 (a9 q1)) y0
lemma kB:H 39728601445 F 6:=N (M':=220533) (A':=F) [(10,4),(4,16),(16,35),(10,32),(6,17),(5,8),(4,30),(0,14)] (a1 (b2 q1)) y0
lemma kC:H 56908533813 F 6:=N (M':=220533) (A':=F) [(8,11),(14,17),(11,35),(10,34),(8,32),(6,30),(2,5)] (a2 (b2 q1)) y0
lemma kD:H 52613553265 F 6:=N (M':=220533) (A':=F) [(8,2),(2,14),(14,35),(8,34),(6,17),(5,10),(2,30),(0,16)] (a1 (b5 q1)) y0
lemma kE:H 22548665685 F 6:=N (M':=220533) (A':=F) [(10,16),(16,34),(16,6),(6,0),(4,32),(10,8),(8,2),(6,14),(2,30),(4,11),(2,5),(0,17)] (a2 (b5 q1)) y0
lemma kF:H 56908537205 F 8:=a8 fD (G kA (G kB (G kC (G kD (G kE (G f1 (G x8 Z))))))) hC
lemma kG:H 56922210357 F 7:=N (M':=41886154791) (A':=F) [(31,34),(19,22),(1,4)] (a1 (a7 q1)) x9
lemma kH:H 40812306470 F 6:=N (M':=10383399) (A':=F) [(0,12),(18,35),(17,19),(12,32),(5,20),(1,14),(0,31)] (a2 (a7 q1)) k6
lemma Az:H 37581107235 F 5:=N (M':=87381) (A':=F) [(8,10),(10,6),(8,14),(6,35),(14,31),(6,16),(10,30),(8,17),(6,13),(2,5),(2,1),(1,4)] (a1 (a9 q2)) f1
lemma kI:H 7518056448 F 5:=N (M':=87381) (A':=F) [(12,14),(14,10),(14,6),(12,8),(16,32),(14,4),(12,2),(10,31),(8,30),(6,20),(4,19),(2,18),(0,13)] (a2 (a9 q2)) f1
lemma kJ:H 41886314535 F 8:=a8 fE (G Ay (G x9 (G kH (G k6 (G Az (G kI Z)))))) hE
lemma Zs:H 56922430784 F 8:=N (M':=41886314535) (A':=F) [(31,35),(31,34),(19,23),(19,22),(13,17),(13,16),(1,5),(1,2),(5,11),(2,10),(1,8),(0,6)] (a1 (b2 q2)) kJ
lemma Zt:H 22554170688 F 7:=N (M':=41886154791) (A':=F) [(34,31),(31,1),(31,22),(19,16),(22,32),(1,2),(19,14),(1,20),(16,30),(14,0),(1,18),(2,35),(1,5),(0,23),(5,12),(2,10),(1,8),(0,6)] (a2 (b2 q2)) x9
lemma V4:H 52613550129 F 5:=N (M':=87381) (A':=F) [(8,6),(6,14),(14,35),(10,34),(8,30),(6,17),(2,5)] (a1 (b5 q2)) f1
lemma V5:H 55848419380 F 6:=N (M':=10383399) (A':=F) [(18,12),(12,17),(17,35),(18,34),(17,19),(0,13),(0,1),(13,32),(12,22),(5,20),(0,14),(1,16),(0,4)] (a2 (b5 q2)) k6
lemma Zu:H 39728601408 F 5:=N (M':=203889) (A':=F) [(12,17),(17,16),(17,6),(16,35),(6,11),(12,10),(11,0),(10,32),(0,5),(6,4),(5,30),(4,14),(0,8)] (a1 (a7 q2)) q8
lemma V6:H 22548664341 F 5:=N (M':=203889) (A':=F) [(12,17),(12,16),(17,34),(16,6),(6,11),(12,10),(11,32),(10,30),(6,14),(2,5),(0,4)] (a2 (a7 q2)) q8
lemma Hf:X 56922430837 (B 2045) 10 []:=f3 Mp (G (a3 (a1 (a9 l3)) v8) Z) Ge
lemma Hg:X 56922430837 (B 4093) 10 [34905131040]:=f3 Mq (G jD (G jE (G (a6 4093 (a5 jG)) (G (a6 4093 (a5 jH)) (G (a6 4093 (a5 jI)) (G (a6 4093 (a5 jP)) (G (a6 4093 (a5 Aw)) Z))))))) Gf
lemma Hh:X 56922430837 (B 4093) 10 []:=i0 34905131040 (a2 (a9 l3)) Hf Hg
lemma Hi:X 56922430837 (B 4087) 10 [4032]:=f3 Mr (G jQ (G (a6 4087 (a5 Ax)) (G jU (G jV (G jW (G jX (G jY (G jZ Z)))))))) Gg
lemma Hj:X 56922430837 (B 3071) 10 [16515072,4032]:=f3 Ms (G E4 Z) Gh
lemma Hk:X 56922430837 F 10 [17452565520,16515072,4032]:=f3 Mt (G Ay (G kF (G kG (G Ax (G Zs (G Zt (G V4 (G V5 (G Zu (G At (G V6 (G x8 Z)))))))))))) Gi
lemma Hl:X 56922430837 F 10 [16515072,4032]:=i0 17452565520 (a1 (b2 l3)) Hj Hk
lemma Hm:X 56922430837 F 10 [4032]:=i0 16515072 (a2 (b2 l3)) Hi Hl
lemma Hn:X 56922430837 F 10 []:=i0 4032 (a1 (b5 l3)) Hh Hm
lemma e5:H 56922430837 F 10:=q9 Hn
lemma Zv:H 31632775005 (B 4079) 11:=N (M':=25088062935) (A':=(B 4079)) [(31,33),(25,27),(19,21),(13,15),(7,9),(1,3)] (a2 (b5 l3)) D9
lemma Zw:H 7633662400 (B 3455) 8:=N (M':=220533) (A':=(B 4091)) [(12,0),(12,14),(6,2),(2,32),(0,31),(14,11),(2,17),(12,5),(11,30),(8,26),(8,10),(0,16),(6,4),(5,25),(4,24),(2,13),(0,7)] (a1 (a7 l3)) q6
lemma V7:H 7633661959 (B 3455) 8:=N (M':=220533) (A':=(B 4091)) [(6,12),(6,0),(6,8),(8,14),(6,2),(12,32),(0,31),(14,11),(12,17),(12,5),(11,30),(2,26),(8,25),(6,24),(5,13),(0,1),(2,10),(1,16),(0,4)] (a2 (a7 l3)) q6
lemma V8:H 25082033623 (B 3455) 10:=a8 Tx (G Zw (G V7 Z)) Wv
lemma Zx:H 42530404839 (B 3455) 10:=N (M':=25082033623) (A':=(B 3455)) [(34,35),(28,29),(16,17),(4,11),(4,10),(4,5),(2,8),(1,7),(0,6)] (a1 (a9 g6)) V8
lemma V9:H 7633633728 (B 3967) 6:=N (M':=87381) (A':=(B 4091)) [(6,12),(12,0),(6,14),(0,32),(14,31),(12,30),(8,26),(8,10),(0,16),(6,4),(4,25),(2,24),(0,7)] (a2 (a9 g6)) d6
lemma Zy:H 25081939415 (B 3455) 8:=a8 Ty (G (a3 (a1 (b2 g6)) A4) (G (a3 (a2 (b2 g6)) V9) Z)) Ww
lemma D2:H 838864050 (B 3967) 5:=N (M':=20719861779) (A':=(B 4094)) [(11,10),(29,28),(28,34),(11,4),(11,25),(10,31),(7,1),(1,24),(4,30),(1,0),(0,5)] (a1 (b5 g6)) m1
lemma W0:H 41439725952 F 5:=N (M':=9850917) (A':=F) [(0,20),(5,18),(2,23),(23,35),(20,32),(18,31),(0,29),(5,26),(2,25),(5,14),(2,12),(0,17),(5,11),(2,8),(0,7)] (a2 (b5 g6)) f7
lemma W1:H 58888031670 (B 3455) 8:=a8 Tz (G (a3 (a1 (a7 g6)) t5) (G (a3 (a2 (a7 g6)) D2) (G (a6 3455 (a5 W0)) (G (a6 3455 (a5 t4)) Z)))) Wx
lemma x5:H 855641331 (B 3967) 7:=N (M':=20719862995) (A':=(B 4094)) [(11,5),(29,28),(28,34),(11,4),(5,10),(11,25),(10,31),(1,7),(5,24),(4,30),(1,0),(0,6)] (a1 (a9 j6)) q7
lemma W2:H 38168166435 F 4:=N (M':=5506389) (A':=F) [(10,20),(8,22),(6,18),(22,35),(20,31),(18,30),(10,29),(8,25),(6,24),(2,5),(2,1),(1,4)] (a2 (a9 j6)) v9
lemma Zz:H 55616471091 (B 4094) 6:=a8 Ua (G m1 (G (a6 4094 (a5 W2)) Z)) Wy
lemma aA:H 54525955250 (B 3455) 6:=N (M':=55616471091) (A':=(B 4094)) [(29,34),(11,30),(10,24),(5,31),(4,25),(0,7)] (a1 (b2 j6)) Zz
lemma aB:H 28679 F 3:=N (M':=3185) (A':=F) [(6,10),(11,14),(10,13),(6,12),(2,5),(1,0),(0,4)] (a2 (b2 j6)) m0
lemma q5:H 1863687 (B 4094) 5:=a8 Ub (G (a6 4094 (a5 aB)) Z) Wz
lemma aC:H 20719861779 (B 3967) 5:=N (M':=1863687) (A':=(B 4094)) [(14,18),(20,34),(2,31),(18,30),(14,28),(0,25),(12,24),(2,19),(2,4),(0,13)] (a1 (b5 j6)) q5
lemma aD:H 38168168640 (B 3967) 5:=N (M':=1863687) (A':=(B 4094)) [(14,18),(20,35),(2,31),(18,30),(14,29),(0,25),(12,24),(2,19),(0,13),(2,11),(1,7),(0,6)] (a2 (b5 j6)) q5
lemma aE:H 55616474355 (B 3455) 8:=a8 Uc (G (a3 (a1 (a7 j6)) x5) (G aA (G (a3 (a2 (a7 j6)) aC) (G (a3 (a1 (a9 m9)) aD) (G (a6 3455 (a5 E3)) Z))))) Xa
lemma aF:H 42530242599 (B 3967) 7:=a8 Ud (G Ak Z) Xb
lemma aG:H 42530245056 (B 3967) 7:=N (M':=25081937943) (A':=(B 3967)) [(34,35),(28,29),(4,11),(2,8),(1,7),(0,6)] (a2 (a9 m9)) A4
lemma W3:H 58888028214 (B 3967) 6:=a8 Ue (G (a6 3967 (a5 t4)) Z) Xc
lemma aH:H 58888031616 (B 3967) 6:=N (M':=58888028214) (A':=(B 3967)) [(34,35),(28,29),(4,5),(5,11),(4,10),(2,8),(1,7)] (a1 (b2 m9)) W3
lemma aI:H 59978550775 (B 3455) 10:=a8 Uf (G Zy (G W1 (G aE (G (a3 (a2 (b2 m9)) aF) (G (a3 (a1 (b5 m9)) aG) (G (a3 (a1 (b2 g6)) A4) (G (a3 (a1 (a7 g6)) t5) (G (a3 (a1 (a7 j6)) x5) (G (a3 (a2 (b5 m9)) W3) (G (a3 (a1 (a7 m9)) aH) Z)))))))))) Xd
lemma v5:H 95703 F 6:=a8 Ug (G f1 (G E2 Z)) Xe
lemma aJ:H 117469632 (B 3967) 5:=N (M':=20719861779) (A':=(B 4094)) [(26,14),(26,12),(26,28),(14,4),(4,34),(14,25),(13,1),(12,31),(4,24),(1,0),(0,30),(4,8),(1,7),(0,6)] (a2 (a7 m9)) m1
lemma W4:H 318846144 (B 3967) 5:=N (M':=20719861779) (A':=(B 4094)) [(13,12),(16,4),(4,34),(16,25),(13,1),(12,31),(4,24),(1,0),(0,30),(4,10),(1,7),(0,6)] (a1 (a9 k0)) m1
lemma W5:H 385971671 (B 3455) 8:=a8 Uh (G (a3 (a2 (a9 k0)) D6) (G (a6 3455 (a5 v5)) (G (a3 (a1 (b2 k0)) aJ) (G (a3 (a2 (b2 k0)) W4) Z)))) Xf
lemma aK:H 654473703 (B 3455) 8:=N (M':=385971671) (A':=(B 3455)) [(28,29),(16,17),(4,11),(4,10),(4,5),(2,8),(1,7),(0,6)] (a1 (b5 k0)) W5
lemma W6:H 654473664 (B 3967) 7:=N (M':=20719862995) (A':=(B 4094)) [(29,17),(29,10),(26,14),(26,28),(14,4),(17,34),(17,7),(14,25),(10,1),(4,31),(1,6),(10,13),(7,24),(7,0),(6,30),(4,12),(1,11),(0,8)] (a2 (b5 k0)) q7
lemma W7:H 855846963 (B 3967) 7:=N (M':=20719862995) (A':=(B 4094)) [(29,17),(29,16),(29,28),(28,10),(17,4),(4,34),(17,25),(16,7),(10,1),(7,31),(10,13),(7,12),(4,5),(5,24),(4,6),(1,0),(0,30)] (a1 (a7 k0)) q7
lemma W8:H 162279 F 6:=N (M':=95703) (A':=F) [(16,17),(4,11),(4,10),(4,5),(2,8),(1,7),(0,6)] (a2 (a7 k0)) v5
lemma aL:H 922975735 (B 3455) 10:=a8 Ui (G W5 (G aK (G (a3 (a1 (a7 j6)) x5) (G (a3 (a1 (a9 l4)) W6) (G (a3 (a2 (a9 l4)) W7) (G (a3 (a2 (a9 k0)) D6) (G (a6 3455 (a5 W8)) (G (a3 (a2 (a7 g6)) D2) Z)))))))) Xg
lemma aM:H 39728599040 F 3:=N (M':=3185) (A':=F) [(10,6),(6,11),(4,0),(0,5),(11,35),(10,32),(6,30),(5,17),(4,14),(0,12)] (a1 (b2 l4)) m0
lemma aN:H 39728601408 (B 2045) 7:=a8 Uj (G (a6 2045 (a5 aM)) Z) Xh
lemma aO:H 7516221447 (B 3451) 7:=N (M':=39728601408) (A':=(B 2045)) [(31,35),(30,32),(13,11),(11,8),(11,2),(8,1),(6,0),(2,12),(1,17),(0,14)] (a2 (b2 l4)) aN
lemma aP:H 3250 F 3:=N (M':=3185) (A':=F) [(6,7),(0,1)] (a1 (b5 l4)) m0
lemma aQ:H 53687094450 (B 1407) 7:=a8 Uk (G (a6 1407 (a5 aP)) Z) Xi
lemma D3:H 20401173715 F 6:=N (M':=95703) (A':=F) [(8,2),(2,14),(14,34),(8,31),(6,16),(4,7),(2,30),(0,13)] (a2 (b5 l4)) v5
lemma aR:H 24696063447 F 6:=N (M':=10383399) (A':=F) [(2,0),(2,5),(5,1),(0,34),(1,32),(2,31),(5,30),(1,10),(5,8),(0,7),(2,6),(10,20),(8,18),(7,23),(6,19),(5,4),(4,14),(2,12),(1,17),(0,13)] (a1 (a7 l4)) k6
lemma W9:H 23622411670 F 6:=N (M':=10383399) (A':=F) [(18,0),(18,12),(0,34),(12,32),(18,31),(18,16),(12,10),(16,19),(12,1),(12,8),(10,20),(8,2),(2,14),(2,7),(0,23),(2,5),(1,17),(0,4)] (a2 (a7 l4)) k6
lemma X0:H 7516221447 F 5:=N (M':=203889) (A':=F) [(12,16),(17,32),(16,31),(12,11),(12,10),(11,30),(10,14),(6,13),(2,5),(1,0),(0,4)] (a1 (a9 n0)) q8
lemma aS:H 22548665664 F 5:=N (M':=87381) (A':=F) [(2,4),(14,16),(8,10),(4,34),(2,32),(0,30)] (a2 (a9 n0)) f1
lemma X1:H 7516221888 F 5:=N (M':=203889) (A':=F) [(12,16),(17,32),(16,31),(12,11),(12,10),(11,30),(10,14),(6,5),(6,4),(5,13),(4,8),(0,7)] (a1 (b2 n0)) q8
lemma A0:H 20401173696 F 5:=N (M':=87381) (A':=F) [(8,10),(10,14),(14,34),(10,16),(10,2),(8,31),(6,4),(6,0),(4,30),(2,13),(0,7)] (a2 (b2 n0)) f1
lemma X2:H 24696157655 F 8:=a8 Ul (G D3 (G aR (G v5 (G W9 (G X0 (G f1 (G aS (G V6 (G X1 (G A0 Z)))))))))) Xj
lemma aT:H 41876093415 F 8:=N (M':=24696157655) (A':=F) [(34,35),(16,17),(4,11),(4,10),(4,5),(2,8),(1,7),(0,6)] (a1 (b5 n0)) X2
lemma aU:H 37581109475 F 6:=N (M':=95703) (A':=F) [(2,14),(8,6),(6,35),(14,31),(6,0),(2,30),(8,17),(7,1),(6,13),(2,10),(1,11),(2,5),(1,4),(0,16)] (a2 (b5 n0)) v5
lemma aV:H 52613553216 F 5:=N (M':=87381) (A':=F) [(10,16),(16,14),(14,35),(6,4),(10,2),(8,34),(6,0),(4,30),(2,17),(0,11)] (a1 (a7 n0)) f1
lemma aW:H 54760836339 F 5:=N (M':=855641331) (A':=F) [(24,25),(29,35),(28,34),(25,31),(24,30),(6,7),(0,1)] (a2 (a7 n0)) Ao
lemma X3:H 54761045235 F 8:=a8 Um (G aU (G D3 (G aV (G Az (G q8 (G aW (G E3 (G A0 (G V4 Z))))))))) Xk
lemma X4:H 23622411648 (B 3967) 5:=N (M':=1863687) (A':=(B 4094)) [(20,34),(14,32),(2,31),(14,19),(14,13),(13,1),(1,16),(2,18),(1,12),(2,10),(1,8),(0,7)] (a1 (a9 l5)) q5
lemma Ho:X 59056029175 (B 3451) 10 []:=f3 Mu (G aO Z) Gj
lemma Hp:X 59056029175 (B 1407) 10 [258048]:=f3 Mv (G aQ Z) Gk
lemma Hq:X 59056029175 (B 3455) 10 [34905131040,258048]:=f3 Mw (G (a6 3455 (a5 X2)) (G (a3 (a1 (a7 g6)) t5) (G (a6 3455 (a5 aT)) (G (a6 3455 (a5 X3)) (G (a6 3455 (a5 v5)) (G (a6 3455 (a5 X0)) (G (a6 3455 (a5 A7)) (G (a3 (a2 (a9 l5)) X4) (G (a6 3455 (a5 A0)) (G (a6 3455 (a5 X1)) (G (a6 3455 (a5 A6)) (G (a6 3455 (a5 W8)) Z)))))))))))) Gl
lemma Hr:X 59056029175 (B 3455) 10 [258048]:=i0 34905131040 (a1 (b2 l5)) Hp Hq
lemma Hs:X 59056029175 (B 3455) 10 []:=i0 258048 (a2 (b2 l5)) Ho Hr
lemma aX:H 59056029175 (B 3455) 10:=q9 Hs
lemma aY:H 20719939584 (B 4063) 6:=N (M':=9850917) (A':=(B 4094)) [(5,0),(0,20),(2,23),(5,18),(23,34),(20,31),(18,30),(0,28),(2,14),(14,25),(0,17),(5,24),(2,16),(0,13)] (a1 (b5 l5)) E1
lemma A3:H 822086769 (B 4094) 5:=a8 Un (G (a6 4094 (a5 m0)) Z) Xl
lemma aZ:H 20719862976 (B 3967) 5:=N (M':=822086769) (A':=(B 4094)) [(5,11),(29,34),(11,31),(10,24),(5,30),(4,25),(0,7)] (a2 (b5 l5)) A3
lemma bA:H 20719940800 (B 3423) 8:=a8 Uo (G (a3 (a1 (a7 l5)) aY) (G (a3 (a2 (a7 l5)) aZ) (G (a6 3423 (a5 A0)) Z))) Xm
lemma X5:H 143395 F 3:=N (M':=3185) (A':=F) [(6,10),(11,17),(10,13),(6,12),(1,0),(0,4)] (a1 (a9 n1)) m0
lemma D4:H 145635 (B 4094) 5:=a8 Up (G (a6 4094 (a5 X5)) Z) Xn
lemma bB:H 208050 (B 4094) 5:=N (M':=145635) (A':=(B 4094)) [(6,16),(11,17),(6,12),(7,13),(6,10),(0,4)] (a2 (a9 n1)) D4
lemma X6:H 212211 (B 3454) 7:=a8 Uq (G (a3 (a1 (b2 n1)) bB) (G (a3 (a2 (b2 n1)) D4) Z)) Xo
lemma bC:H 212211 (B 3453) 7:=N (M':=212211) (A':=(B 3454)) [(16,17),(5,10),(4,11),(1,7),(0,6)] (a1 (b5 n1)) X6
lemma bD:H 20401172499 F 4:=N (M':=29127) (A':=F) [(8,2),(2,14),(14,34),(8,31),(2,30),(6,16),(2,7),(2,4),(0,13)] (a2 (b5 n1)) E2
lemma X7:H 20719939603 (B 4094) 7:=a8 Ur (G m1 (G (a6 4094 (a5 bD)) Z)) Xp
lemma X8:H 38168312000 (B 4093) 7:=N (M':=20719939603) (A':=(B 4094)) [(34,35),(28,29),(16,17),(4,11),(1,7),(0,6)] (a1 (a7 n1)) X7
lemma bE:H 37581107235 (B 3454) 6:=a8 Us (G (a6 3454 (a5 X5)) Z) Xq
lemma bF:H 38168309795 (B 3454) 7:=a8 Ut (G bE Z) Xr
lemma bG:H 20719940800 (B 3453) 7:=N (M':=38168309795) (A':=(B 3454)) [(34,35),(28,29),(16,17),(5,10),(1,7),(0,6)] (a2 (a7 n1)) bF
lemma X9:H 838864050 (B 4093) 5:=N (M':=1863687) (A':=(B 4094)) [(18,20),(18,19),(20,29),(19,28),(18,25),(10,7),(11,0),(10,2),(7,1),(2,12),(0,14),(2,5),(1,13),(0,4)] (a1 (a9 n2)) q5
lemma bH:H 838864050 (B 4094) 5:=N (M':=1863687) (A':=(B 4094)) [(18,19),(20,29),(19,28),(18,25),(10,7),(11,14),(10,12),(7,13),(2,5),(0,4)] (a2 (a9 n2)) q5
lemma bI:H 855641331 (B 4094) 6:=a8 Uu (G bH (G A3 Z)) Xs
lemma bJ:H 20719862995 (B 3455) 6:=N (M':=855641331) (A':=(B 4094)) [(5,11),(29,34),(11,31),(10,24),(5,30),(4,25),(0,7)] (a1 (b2 n2)) bI
lemma bK:H 855850176 (B 3967) 7:=N (M':=20719862995) (A':=(B 4094)) [(17,16),(29,10),(16,4),(10,34),(17,7),(16,25),(4,1),(1,31),(7,6),(10,24),(7,0),(6,30),(4,13),(1,12),(0,11)] (a2 (b2 n2)) q7
lemma bL:H 587345955 (B 3967) 5:=N (M':=20719861779) (A':=(B 4094)) [(29,17),(29,28),(28,12),(17,4),(4,34),(17,25),(13,1),(12,31),(4,24),(4,5),(1,0),(0,30)] (a1 (b5 n2)) m1
lemma bM:H 38168166435 (B 3967) 5:=N (M':=822086769) (A':=(B 4094)) [(5,11),(29,28),(28,35),(5,10),(11,31),(10,30),(4,25),(5,24),(4,1),(1,0),(0,6)] (a2 (b5 n2)) A3
lemma bN:H 38168309760 F 5:=N (M':=9850917) (A':=F) [(2,5),(2,0),(0,20),(5,23),(2,18),(23,35),(20,31),(18,30),(0,14),(14,29),(0,17),(5,25),(2,24),(0,13)] (a1 (a7 n2)) f7
lemma Ht:X 55616683251 (B 3423) 10 []:=f3 Mx (G bA Z) Gm
lemma Hu:X 55616683251 (B 3453) 10 [67645734912]:=f3 My (G (a3 (a2 (a7 n2)) x5) (G bC (G (a3 (a1 (a9 n3)) X8) (G bG (G (a3 (a2 (a9 n3)) X9) (G (a3 (a1 (b2 n3)) bJ) Z)))))) Gn
lemma Hv:X 55616683251 (B 3455) 10 [4032,67645734912]:=f3 Mz (G (a3 (a2 (a9 l4)) W7) (G (a3 (a2 (b2 n3)) bK) (G (a3 (a1 (a7 j6)) x5) (G (a6 3455 (a5 X3)) (G (a3 (a1 (b5 n3)) bL) (G (a3 (a2 (a7 g6)) D2) (G (a6 3455 (a5 D7)) (G (a3 (a2 (b5 n3)) bM) (G (a3 (a2 (b2 k0)) W4) (G (a6 3455 (a5 bN)) (G (a6 3455 (a5 D3)) Z))))))))))) Go
lemma Hw:X 55616683251 (B 3455) 10 [67645734912]:=i0 4032 (a1 (a7 n3)) Hu Hv
lemma Hx:X 55616683251 (B 3455) 10 []:=i0 67645734912 (a2 (a7 n3)) Ht Hw
lemma bO:H 55616683251 (B 3455) 10:=q9 Hx
lemma Y0:H 25082032151 (B 3455) 9:=a8 Uv (G V7 Z) Xt
lemma bP:H 42530404800 (B 3455) 9:=N (M':=25082032151) (A':=(B 3455)) [(34,35),(28,29),(16,17),(4,11),(2,8),(1,7),(0,6)] (a1 (a9 n4)) Y0
lemma bQ:H 40802344998 (B 3967) 5:=N (M':=1863687) (A':=(B 4094)) [(14,2),(20,35),(2,32),(14,31),(2,19),(14,13),(13,1),(2,17),(1,18),(2,12),(1,0),(0,5)] (a2 (a9 n4)) q5
lemma bR:H 57982283190 (B 3455) 8:=a8 Uw (G (a3 (a1 (a7 g6)) t5) (G (a3 (a2 (a9 l5)) X4) (G (a3 (a1 (b2 n4)) bQ) Z))) Xu
lemma bS:H 58888252854 (B 3455) 9:=a8 Ux (G W1 (G bR Z)) Xv
lemma x6:H 59978776055 (B 3455) 12:=a8 Uy (G V8 (G Zx (G aI (G aL (G aX (G bO (G Y0 (G bP (G bS Z))))))))) Xw
lemma Y1:H 66521915261 (B 3455) 12:=N (M':=59978776055) (A':=(B 3455)) [(31,33),(25,27),(13,15),(7,9),(1,3)] (a2 (b2 n4)) x6
lemma v6:H 7518056455 (B 3967) 8:=N (M':=220533) (A':=(B 4091)) [(6,12),(6,0),(6,8),(8,14),(6,2),(12,32),(0,31),(14,11),(12,17),(12,5),(11,30),(2,20),(8,19),(6,18),(5,13),(0,1),(2,10),(1,16),(0,4)] (a1 (b5 n4)) q6
lemma bT:H 13372659 (B 3447) 7:=N (M':=212211) (A':=(B 3454)) [(4,23),(0,22),(1,19),(5,18),(0,16),(5,12),(1,13),(4,17),(5,10),(4,6),(1,7),(0,11)] (a2 (b5 n4)) X6
lemma bU:H 869010624 (B 3967) 7:=N (M':=20719862995) (A':=(B 4094)) [(23,22),(29,10),(22,4),(10,34),(23,7),(22,25),(4,1),(1,31),(7,6),(10,24),(7,0),(6,30),(4,19),(1,18),(0,11)] (a1 (a7 n4)) q7
lemma bV:H 869007411 (B 3967) 7:=N (M':=20719862995) (A':=(B 4094)) [(29,23),(29,22),(29,28),(28,10),(23,4),(4,34),(23,25),(22,7),(10,1),(7,31),(10,19),(7,18),(4,5),(5,24),(4,6),(1,0),(0,30)] (a2 (a7 n4)) q7
lemma bW:H 323749056 (B 4087) 5:=N (M':=1863687) (A':=(B 4094)) [(18,19),(19,20),(18,0),(20,28),(19,1),(18,2),(0,25),(1,24),(2,22),(2,12),(1,13),(0,14),(2,10),(1,7),(0,6)] (a1 (a9 n5)) q5
lemma bX:H 596377635 (B 4087) 5:=N (M':=1863687) (A':=(B 4094)) [(18,19),(19,20),(18,0),(20,29),(19,1),(18,2),(0,25),(1,24),(2,23),(2,12),(2,5),(1,13),(0,14)] (a2 (a9 n5)) q5
lemma bY:H 869010675 (B 3447) 9:=a8 Uz (G bT (G (a3 (a1 (b2 n5)) bU) (G (a3 (a2 (b2 n5)) bV) (G (a3 (a1 (b5 n5)) bW) (G (a3 (a2 (b5 n5)) bX) Z))))) Xx
lemma bZ:H 971247225 (B 3447) 9:=N (M':=869010675) (A':=(B 3447)) [(25,27),(19,21),(7,9),(1,3)] (a1 (a7 n5)) bY
lemma cA:H 58888028214 (B 4094) 6:=a8 Va (G (a6 4094 (a5 t4)) Z) Xy
lemma cB:H 58888031616 (B 4093) 6:=N (M':=58888028214) (A':=(B 4094)) [(34,35),(28,29),(4,5),(5,11),(4,10),(2,8),(1,7)] (a2 (a7 n5)) cA
lemma cC:H 55834578228 (B 4094) 5:=a8 Vb Z Xz
lemma cD:H 56706993460 (B 4094) 6:=a8 Vc (G cC Z) Ya
lemma cE:H 56706993460 (B 4093) 6:=N (M':=56706993460) (A':=(B 4094)) [(34,35),(28,29),(5,10),(4,11),(2,8)] (a1 (a9 n6)) cD
lemma cF:H 53687094450 (B 4093) 5:=N (M':=822086769) (A':=(B 4094)) [(28,29),(29,35),(28,34),(24,31),(0,7),(5,10),(4,11),(0,6),(0,1)] (a2 (a9 n6)) A3
lemma Y2:H 58888031670 (B 4093) 8:=a8 Vd (G cB (G cE (G X9 (G (a6 4093 (a5 A7)) (G (a6 4093 (a5 A6)) (G cF Z)))))) Yb
lemma cG:H 58888031670 (B 4094) 8:=N (M':=58888031670) (A':=(B 4093)) [(34,35),(28,29),(5,10),(4,11),(2,8),(1,7)] (a1 (b2 n6)) Y2
lemma cH:H 41449684992 F 5:=N (M':=9850917) (A':=F) [(2,5),(5,18),(2,23),(23,14),(20,12),(0,17),(18,35),(17,32),(14,31),(12,29),(5,26),(2,25),(0,19)] (a2 (b2 n6)) f7
lemma cI:H 23997186048 F 5:=N (M':=9850917) (A':=F) [(2,0),(0,5),(2,20),(20,18),(5,23),(23,34),(2,14),(20,12),(0,17),(18,32),(17,31),(14,28),(12,26),(5,25),(2,22),(0,19)] (a1 (b5 n6)) f7
lemma cJ:H 57982062006 F 6:=a8 Ve (G A6 (G A7 Z)) Yc
lemma cK:H 58888031670 F 7:=a8 Vf (G cJ (G t4 (G W0 Z))) Yd
lemma cL:H 55848209664 F 5:=N (M':=9850917) (A':=F) [(5,2),(2,0),(5,17),(2,14),(2,12),(0,35),(17,34),(14,32),(12,22),(5,23),(2,20),(0,18),(5,11),(2,10),(0,8)] (a2 (b5 n6)) f7
lemma cM:H 55616471091 F 5:=a8 Vg (G W2 Z) Ye
lemma cN:H 54525955250 F 5:=N (M':=55616471091) (A':=F) [(29,34),(11,30),(10,24),(5,31),(4,25),(0,7)] (a1 (a7 n6)) cM
lemma Y3:H 23628088704 F 5:=N (M':=9850917) (A':=F) [(2,0),(0,34),(5,12),(12,17),(2,32),(17,31),(14,22),(12,19),(5,20),(2,18),(0,23),(5,10),(2,8),(0,7)] (a2 (a7 n6)) f7
lemma cO:H 55848206388 F 5:=N (M':=9850917) (A':=F) [(0,14),(5,17),(5,12),(2,35),(17,34),(14,32),(12,22),(5,20),(0,23),(2,18),(0,4)] (a1 (a9 n7)) f7
lemma Hy:X 58902187446 (B 4093) 9 []:=f3 Na (G Y2 Z) Gp
lemma Hz:X 58902187446 (B 4094) 9 [4032]:=f3 Nb (G cG Z) Gq
lemma Ia:X 58902187446 F 9 [63,4032]:=f3 Nc (G cH (G cI (G cK (G cL (G cN (G D8 (G As (G Y3 (G cO Z))))))))) Gr
lemma Ib:X 58902187446 F 9 [4032]:=i0 63 (a2 (a9 n7)) Hz Ia
lemma Ic:X 58902187446 F 9 []:=i0 4032 (a1 (b2 n7)) Hy Ib
lemma cP:H 58902187446 F 9:=q9 Ic
lemma cQ:H 41439881600 F 6:=N (M':=10383399) (A':=F) [(18,0),(0,12),(18,20),(12,2),(2,35),(20,32),(0,31),(18,29),(0,19),(14,1),(12,26),(2,23),(1,5),(0,17),(5,25),(2,11),(1,8),(0,7)] (a2 (b2 n7)) k6
lemma cR:H 23997276160 F 6:=N (M':=10383399) (A':=F) [(18,0),(0,12),(12,20),(20,2),(2,14),(14,34),(14,23),(20,5),(0,17),(18,32),(17,31),(0,19),(14,1),(12,28),(5,26),(2,25),(1,22),(0,16)] (a1 (b5 n7)) k6
lemma cS:H 58902408630 F 10:=a8 Vh (G cP (G cQ (G W9 (G Aw (G cR (G V5 Z)))))) Yf
lemma cT:H 65447120700 F 10:=N (M':=58902408630) (A':=F) [(31,33),(25,27),(19,21),(13,15),(7,9),(1,3)] (a2 (b5 n7)) cS
lemma cU:H 7518056896 (B 3455) 8:=N (M':=220533) (A':=(B 4091)) [(12,0),(12,14),(6,2),(2,32),(0,31),(14,11),(2,17),(12,5),(11,30),(8,20),(8,10),(0,16),(6,4),(5,19),(4,18),(2,13),(0,7)] (a1 (a7 n7)) q6
lemma cV:H 7518027783 (B 3967) 6:=N (M':=87381) (A':=(B 4091)) [(6,12),(12,0),(6,8),(8,14),(6,2),(0,32),(14,31),(12,30),(2,20),(8,19),(6,18),(0,1),(2,10),(1,16),(0,4)] (a2 (a7 n7)) d6
lemma cW:H 7518028224 (B 3967) 6:=N (M':=87381) (A':=(B 4091)) [(6,12),(12,0),(6,14),(0,32),(14,31),(12,30),(8,20),(8,10),(0,16),(6,4),(4,19),(2,18),(0,7)] (a1 (a9 n8)) d6
lemma cX:H 20406076608 (B 4087) 6:=N (M':=87381) (A':=(B 4091)) [(8,10),(10,6),(8,14),(6,16),(10,12),(16,34),(14,31),(12,30),(10,2),(8,22),(6,4),(6,0),(4,19),(2,18),(0,7)] (a2 (a9 n8)) d6
lemma cY:H 4981971 (B 4087) 5:=N (M':=145635) (A':=(B 4094)) [(0,5),(5,22),(1,19),(0,18),(0,10),(10,12),(1,13),(5,17),(5,4),(4,6),(1,7),(0,11)] (a1 (b2 n8)) D4
lemma Y4:H 24702092759 (B 3447) 9:=a8 Vi (G (a3 (a2 (b2 n8)) cV) (G (a6 3447 (a5 Y3)) (G (a3 (a1 (b5 n8)) cW) (G (a3 (a2 (b5 n8)) cX) (G (a3 (a1 (a7 n8)) cY) Z))))) Yg
lemma cZ:H 31146116957 (B 3447) 9:=N (M':=24702092759) (A':=(B 3447)) [(31,33),(19,21),(7,9),(1,3)] (a2 (a7 n8)) Y4
lemma dA:H 48330181485 (B 3447) 9:=N (M':=24702092759) (A':=(B 3447)) [(34,35),(31,33),(22,23),(19,21),(4,11),(1,9),(4,10),(4,5),(1,7),(2,8),(1,3),(0,6)] (a1 (a9 n9)) Y4
lemma x7:H 13962104845 (B 3583) 8:=N (M':=220533) (A':=(B 4091)) [(6,0),(6,14),(6,2),(12,33),(0,32),(12,17),(14,11),(12,5),(11,30),(2,21),(8,20),(6,18),(5,15),(0,3),(3,16),(2,10),(0,4)] (a2 (a9 n9)) q6
lemma dB:H 49085340480 (B 4079) 10:=N (M':=25088061463) (A':=(B 4079)) [(34,35),(31,33),(28,29),(25,27),(22,23),(19,21),(16,17),(13,15),(1,2),(4,11),(2,9),(1,8),(0,6)] (a1 (b2 n9)) Aq
lemma dC:H 14176748352 (B 3583) 6:=N (M':=87381) (A':=(B 4091)) [(12,0),(6,14),(6,8),(0,33),(14,32),(12,30),(8,27),(0,16),(8,10),(6,4),(4,26),(2,24),(0,9)] (a2 (b2 n9)) d6
lemma dD:H 44711451200 (B 4093) 7:=N (M':=20719939603) (A':=(B 4094)) [(34,35),(31,33),(28,29),(25,27),(16,17),(13,15),(4,11),(1,9),(0,6)] (a1 (b5 n9)) X7
lemma dE:H 64424513340 (B 3583) 7:=N (M':=57982062006) (A':=(B 3967)) [(31,33),(7,9),(1,3)] (a2 (b5 n9)) t5
lemma dF:H 755161920 (B 3583) 7:=N (M':=20719862995) (A':=(B 4094)) [(27,26),(29,10),(26,17),(27,4),(26,28),(10,15),(15,34),(17,7),(15,1),(10,25),(7,31),(4,6),(10,14),(1,0),(0,24),(7,12),(6,30),(4,11),(1,9),(0,8)] (a1 (a7 n9)) q7
lemma dG:H 42530404800 (B 4079) 9:=N (M':=25082032151) (A':=(B 4079)) [(34,35),(28,29),(16,17),(4,11),(2,8),(1,7),(0,6)] (a2 (a7 n9)) Ap
lemma Pv:X 68719476735 (B 2015) 13 (B 2015):=b6 Kl (G (a3 (a1 (a9 o1)) v8) Z) Ni
lemma Pw:X 68719476735 (B 2031) 13 (B 2031):=b6 Km (G (a3 (a2 (a9 o1)) E0) Z) Nj
lemma Px:X 68719476735 (B 2039) 13 (B 2039):=b6 Kn (G (a3 (a1 (b2 o1)) v8) Z) Nk
lemma Py:X 68719476735 (B 2043) 13 (B 2043):=b6 Ko (G (a3 (a2 (b2 o1)) v8) Z) Nl
lemma Pz:X 68719476735 (B 2045) 13 (B 2045):=b6 Kp (G (a3 (a1 (a9 l3)) v8) Z) Nm
lemma Qa:X 68719476735 (B 2046) 13 (B 2046):=b6 Kq (G (a6 2046 (a5 e5)) Z) Nn
lemma Qb:X 68719476735 (B 2047) 13 (B 2047):=b6 Kr (G v8 Z) No
lemma Qc:X 68719476735 (B 3039) 13 (B 3039):=b6 Ks (G (a3 (a1 (b5 o1)) E4) Z) Np
lemma Qd:X 68719476735 (B 3055) 13 (B 3055):=b6 Kt (G (a3 (a2 (b5 o1)) Zv) Z) Nq
lemma Qe:X 68719476735 (B 3063) 13 (B 3063):=b6 Ku (G (a3 (a1 (a7 o1)) E4) Z) Nr
lemma Qf:X 68719476735 (B 3067) 13 (B 3067):=b6 Kv (G (a3 (a2 (a7 o1)) q6) Z) Ns
lemma Qg:X 68719476735 (B 3069) 13 (B 3069):=b6 Kw (G (a6 3069 (a5 e5)) Z) Nt
lemma Qh:X 68719476735 (B 3070) 13 (B 3070):=b6 Kx (G (a6 3070 (a5 e5)) Z) Nu
lemma Qi:X 68719476735 (B 3071) 13 (B 3071):=b6 Ky (G (a6 3071 (a5 e5)) Z) Nv
lemma Qj:X 68719476735 (B 3423) 13 (B 3423):=b6 Kz (G (a3 (a1 (a9 o3)) Y1) Z) Nw
lemma Qk:X 68719476735 (B 3439) 13 (B 3439):=b6 La (G (a3 (a2 (a9 o3)) x6) Z) Nx
lemma Ql:X 68719476735 (B 3447) 13 (B 3447):=b6 Lb (G (a3 (a1 (b2 o3)) v6) (G bZ (G (a6 3447 (a5 cT)) (G (a3 (a2 (b2 o3)) cU) (G cZ (G dA Z)))))) Ny
lemma Qm:X 68719476735 (B 3451) 13 (B 3451):=b6 Lc (G (a3 (a1 (b5 o3)) x6) Z) Nz
lemma Qn:X 68719476735 (B 3453) 13 (B 3453):=b6 Ld (G (a3 (a2 (b5 o3)) x6) Z) Oa
lemma Qo:X 68719476735 (B 3454) 13 (B 3454):=b6 Le (G (a3 (a1 (a7 o3)) x6) Z) Ob
lemma Qp:X 68719476735 (B 3455) 13 (B 3455):=b6 Lf (G Y1 Z) Oc
lemma Qq:X 68719476735 (B 3551) 13 (B 3551):=b6 Lg (G (a3 (a2 (a7 o3)) x7) Z) Od
lemma Qr:X 68719476735 (B 3567) 13 (B 3567):=b6 Lh (G (a3 (a1 (a9 o5)) dB) Z) Oe
lemma Qs:X 68719476735 (B 3575) 13 (B 3575):=b6 Li (G (a3 (a2 (a9 o5)) x7) Z) Of
lemma Qt:X 68719476735 (B 3579) 13 (B 3579):=b6 Lj (G (a3 (a1 (b2 o5)) x7) Z) Og
lemma Qu:X 68719476735 (B 3581) 13 (B 3581):=b6 Lk (G (a3 (a2 (b2 o5)) dC) (G (a3 (a1 (b5 o5)) dD) (G (a3 (a2 (b5 o5)) dE) (G (a3 (a1 (a7 o5)) dF) Z)))) Oh
lemma Qv:X 68719476735 (B 3582) 13 (B 3582):=b6 Ll (G (a3 (a2 (a7 o5)) x7) Z) Oi
lemma Qw:X 68719476735 (B 3583) 13 (B 3583):=b6 Lm (G x7 Z) Oj
lemma Qx:X 68719476735 (B 3807) 13 (B 3807):=b6 Ln (G (a6 3807 (a5 e5)) Z) Ok
lemma Qy:X 68719476735 (B 3823) 13 (B 3823):=b6 Lo (G (a3 (a1 (a9 o7)) E0) Z) Ol
lemma Qz:X 68719476735 (B 3831) 13 (B 3831):=b6 Lp (G (a6 3831 (a5 e5)) Z) Om
lemma Ra:X 68719476735 (B 3835) 13 (B 3835):=b6 Lq (G (a6 3835 (a5 e5)) Z) On
lemma Rb:X 68719476735 (B 3837) 13 (B 3837):=b6 Lr (G (a6 3837 (a5 e5)) Z) Oo
lemma Rc:X 68719476735 (B 3838) 13 (B 3838):=b6 Ls (G (a6 3838 (a5 e5)) Z) Op
lemma Rd:X 68719476735 (B 3839) 13 (B 3839):=b6 Lt (G (a6 3839 (a5 e5)) Z) Oq
lemma Re:X 68719476735 (B 3935) 13 (B 3935):=b6 Lu (G (a3 (a2 (a9 o7)) v6) Z) Os
lemma Rf:X 68719476735 (B 3951) 13 (B 3951):=b6 Lv (G (a3 (a1 (b2 o7)) dG) Z) Ot
lemma Rg:X 68719476735 (B 3959) 13 (B 3959):=b6 Lw (G (a3 (a2 (b2 o7)) v6) Z) Ou
lemma Rh:X 68719476735 (B 3963) 13 (B 3963):=b6 Lx (G (a3 (a1 (b5 o7)) v6) Z) Ov
lemma Ri:X 68719476735 (B 3965) 13 (B 3965):=b6 Ly (G (a3 (a2 (b5 o7)) V9) (G (a3 (a1 (a7 o7)) t5) (G (a3 (a2 (a7 o7)) X8) (G (a3 (a1 C4) W6) Z)))) Ow
lemma Rj:X 68719476735 (B 3966) 13 (B 3966):=b6 Lz (G (a3 (a1 (a2 C4)) v6) Z) Ox
lemma Rk:X 68719476735 (B 3967) 13 (B 3967):=b6 Ma (G v6 Z) Oy
lemma Rl:X 68719476735 (B 3999) 13 (B 3999):=b6 Mb (G (a6 3999 (a5 e5)) Z) Oz
lemma Rm:X 68719476735 (B 4015) 13 (B 4015):=b6 Mc (G (a3 (a2 (a2 C4)) E0) Z) Pa
lemma Rn:X 68719476735 (B 4023) 13 (B 4023):=b6 Md (G (a6 4023 (a5 e5)) Z) Pb
lemma Ro:X 68719476735 (B 4027) 13 (B 4027):=b6 Me (G (a6 4027 (a5 e5)) Z) Pc
lemma Rp:X 68719476735 (B 4029) 13 (B 4029):=b6 Mf (G (a6 4029 (a5 e5)) Z) Pd
lemma Rq:X 68719476735 (B 4030) 13 (B 4030):=b6 Mg (G (a6 4030 (a5 e5)) Z) Pe
lemma Rr:X 68719476735 (B 4031) 13 (B 4031):=b6 Mh (G (a6 4031 (a5 e5)) Z) Pf
lemma Rs:X 68719476735 (B 4063) 13 (B 4063):=b6 Mi (G (a6 4063 (a5 e5)) Z) Pg
lemma Rt:X 68719476735 (B 4079) 13 (B 4079):=b6 Mj (G D9 Z) Ph
lemma Ru:X 68719476735 (B 4087) 13 (B 4087):=b6 Mk (G (a6 4087 (a5 e5)) Z) Pi
lemma Rv:X 68719476735 (B 4091) 13 (B 4091):=b6 Ml (G (a6 4091 (a5 e5)) Z) Pj
lemma Rw:X 68719476735 (B 4093) 13 (B 4093):=b6 Mm (G (a6 4093 (a5 e5)) Z) Pk
lemma Rx:X 68719476735 (B 4094) 13 (B 4094):=b6 Mn (G (a6 4094 (a5 e5)) Z) Pl
lemma Ry:X 68719476735 (B 4095) 13 (B 4095):=b6 Mo (G e5 Z) Pm
abbrev H9:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3423,3439,3447,3451,3453,3454,3455,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev Eb:List E:=U 68719476735 5551942363 [] F
abbrev Ds:List (List E):=Eb.sublists.filter (fun l=>d5 68719476735 [] l&&V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dh:Ds.all (fun l=>H9.any (fun m=>l.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cs:F.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=by decide +kernel
theorem Bz {m:ℕ} (h:X 68719476735 (B m) 13 (B m)) (zs:List ℕ)
  (hk:zs.length<=13) :
  ¬g0 (b4 68719476735) (c7 68719476735) 5551942363 true 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp Cs x (G7 F m x hx)
  simpa [Bool.and_eq_true,e3,and_assoc] using hp
 apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Do
  (every:∀ m ∈ H9,X 68719476735 (B m) 13 (B m)):y7 68719476735 13:=by
 apply a5
 apply q9
 have chk:Y 68719476735 5551942363 63167534372 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 []=true:=by decide +kernel
 apply Cw (y5 (A:=F) chk) Z
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Dh l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Bz (every m hm) zs hz hp
lemma Dj:y7 68719476735 13:=Do (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Pv (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Pw (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Px (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Py (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Pz (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qa (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qb (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qc (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qd (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qe (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qf (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qg (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qh (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qi (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qj (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qk (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Ql (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qm (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qn (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qo (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qp (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qq (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qr (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qs (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qt (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qu (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qv (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qw (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qx (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qy (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Qz (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Ra (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rb (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rc (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rd (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Re (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rf (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rg (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rh (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Ri (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rj (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rk (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rl (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rm (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rn (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Ro (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rp (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rq (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rr (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rs (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rt (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Ru (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rv (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rw (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Rx (G (P:=fun m:ℕ=>X 68719476735 (B m) 13 (B m)) Ry Z))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,C7 g)
  (hnc:PEqualNP.NotBracket.notCount C<=1) (hs:C.size<=13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(5551942363:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,d7 d0 (D5 d0) (b9 l7 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Ef i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:b9 l7 i=0
      . exact Or.inl hx0
      . by_cases hx1:b9 l7 i=d0
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Dl K3 (Nat.le_of_not_lt h))
 have hfin:b9 (x2 C.gates l7) C.output=e1:=by
  rw [← Ee,b9,Dq,List.map_map]
  congr 1;unfold l7;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hnc':(C.gates.filter h6).length<=(if true then 1 else 0):=by
  rw [← Br C]
  exact hnc
 have hb:=G5 (Dr C.gates hF B4.1 B4.2.1 true 12 l7 (D5 d0) hnc' K3 Ng hinv C.output hfin) hs
 rw [← B4.2.2] at hb
 exact Dj hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Si (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hnc:PEqualNP.NotBracket.notCount C<=1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (5551942363:ℕ).testBit (6*u.val+v.val)) C):14<=C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124782__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hnc (by omega) hr
def C9:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[1,8]⟩,⟨.or,[2,11]⟩,⟨.or,[6,13]⟩,⟨.or,[0,12]⟩,⟨.and,[14,15]⟩,⟨.or,[4,12]⟩,⟨.or,[5,16]⟩,⟨.or,[6,17]⟩,⟨.or,[18,19]⟩,⟨.or,[9,18]⟩,⟨.or,[7,21]⟩,⟨.not,[20]⟩,⟨.and,[19,22]⟩,⟨.or,[23,24]⟩],25⟩
theorem Se:PEqualNP.MetaComplexity.FanInTwo C9:=by
 intro g hg
 simp only [C9,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124782__k14_aux
open PEqualNP.Outside.V_meta_124782__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124782__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5551942363 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5551942363 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨C9, Se, ?_, ?_, ?_, ?_⟩, fun C hb hrb hnc hr => Si C hb hrb hnc hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
