import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_124943__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def Ro (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def Ff (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Ro bop uop A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def j4:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',Ff bop uop s z s'/\j4 zs s'
variable {bop uop goal}
theorem l5 {zs:List α} {s:Finset α} (h:j4 bop uop goal zs s) :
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
theorem D7 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {zs:List α} {s:Finset α} (h:j4 bop uop goal zs s):∃ w ∈ s,D w:=by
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
theorem A0 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:j4 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=l5 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
def u6:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\u6 xs ys)
 | _,_=>False
lemma Bd (pfx:List ℕ) {xs ys:List ℕ} (h:u6 xs ys) :
  u6 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Ce:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ u6 ys xs:=by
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
theorem w3 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem d9 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem a1 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Du {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem v5 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma B1 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma e7 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma d8 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma u8 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem i1 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a6 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma y1 (x l:ℕ):a6 x l=(x/64^l) % 64:=by
 unfold a6
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma h7 (x:ℕ):a6 x 0=x % 64:=by rw [y1];simp
lemma h6 (x l:ℕ):a6 x (l+1)=a6 (x/64) l:=by
 rw [y1,y1,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma m6 (x y l:ℕ):a6 (x&&&y) l=a6 x l&&&a6 y l:=by
 unfold a6
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma w2 (x y l:ℕ):a6 (x|||y) l=a6 x l|||a6 y l:=by
 unfold a6
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma E0:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a6 x l+a6 y l < 64) ->
  x+y < 64^L/\∀ l < L,a6 (x+y) l=a6 x l+a6 y l:=by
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
  have h0:x % 64+y % 64 < 64:=by simpa [h7] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a6 (x/64) l+a6 (y/64) l < 64:=fun l hl=>by
   simpa [h6] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [h7,h7,h7,hmod]
    | succ l=>rw [h6,h6,h6,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma h5:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a6 y l<=a6 x l) ->
  x - y < 64^L/\∀ l < L,a6 (x - y) l=a6 x l - a6 y l:=by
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
  have h0:y % 64<=x % 64:=by simpa [h7] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a6 (y/64) l<=a6 (x/64) l:=fun l hl=>by
   simpa [h6] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64<=x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,a6 b l<=a6 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64<=a % 64:=by simpa [h7] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [h6] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [h7,h7,h7,hmod]
  | succ l=>rw [h6,h6,h6,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def g5:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g5 L
def k5 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*k5 K rest
lemma t4:∀ (L x:ℕ),x < 64^L ->
  (x&&&g5 L=g5 L<->∀ l < L,32<=a6 x l):=by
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
  have hbit32:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [h7];exact h0
    | succ l=>rw [h6];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [h7] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [h6] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma E3 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (hLb:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  k5 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a6 (k5 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [k5],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold k5
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [h7];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [h6]
     have hdiv:((32+K - p.2)+64*k5 K rest)/64=k5 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma v4 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma B2 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma A8 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Cg {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Br {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Bx {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Ch {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Cj {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma q8 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def b2 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d2 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def e0 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma y3 (M a b:ℕ):b2 M a b=b2 M b a:=by
 simp [b2,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma h8 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma i4 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma w1 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma m7 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma E6 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:e0 M' av (a&&&M')) (hb:e0 M' av (b&&&M'))
  (hz:z ∈ b2 M a b) :
  e0 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ b2 M' a' b'):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [h8] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,h8];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [i4] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,m7 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,m7 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma E7 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:e0 M' av (a&&&M')) (hz:z ∈ d2 M a) :
  e0 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d2 M' a'):=by
 simp only [d2,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [w1 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def c7 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma i9 (M' w:ℕ):c7 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold c7;simp
end MaskOps
section Encoding
def m3:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*m3 l
theorem A7 (l:List Bool) (i:ℕ):(m3 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [m3]
 | cons b l ih =>
  cases i with
  | zero=>simp only [m3,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [m3];cases b
   . simp
   . simp;omega
def f3 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=m3 (pairs.map fun pq=>w.testBit pq.1)
def g1 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=m3 (pairs.map fun pq=>w.testBit pq.2)
lemma F3 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma j1 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (f3 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [f3,A7,F3]
lemma j0 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (g1 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [g1,A7,F3]
lemma Fg (pairs:List (ℕ×ℕ)) (a b:ℕ):f3 pairs (a&&&b)=f3 pairs a&&&f3 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,j1,j1,j1]
 split_ifs <;> simp
lemma Gr (pairs:List (ℕ×ℕ)) (a b:ℕ):f3 pairs (a|||b)=f3 pairs a|||f3 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,j1,j1,j1]
 split_ifs <;> simp
lemma Et (pairs:List (ℕ×ℕ)) (a b:ℕ):g1 pairs (a&&&b)=g1 pairs a&&&g1 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,j0,j0,j0]
 split_ifs <;> simp
lemma Gq (pairs:List (ℕ×ℕ)) (a b:ℕ):g1 pairs (a|||b)=g1 pairs a|||g1 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,j0,j0,j0]
 split_ifs <;> simp
lemma Fh {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  f3 pairs (M^^^a)=(2^pairs.length - 1)^^^f3 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,j1,j1]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Eu {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  g1 pairs (M^^^a)=(2^pairs.length - 1)^^^g1 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,j0,j0]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def k6 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
lemma F6 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ k6 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 simp only [k6,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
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
structure m4 where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
section FastEval
def d4 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def x5 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem k9 (n:ℕ) (f:ℕ->Bool):d4 n f=f n:=by cases n <;> rfl
theorem Rn {α:Type} (n:ℕ) (f:ℕ->α):x5 n f=f n:=by cases n <;> rfl
def c5 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem f2 (x y:Bool):c5 x y=(x||y):=by cases x <;> rfl
def q6 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def r7 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Fk (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):q6 ls a b s=true:=by
 unfold q6;simp only [i1]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem El (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):r7 ls a s=true:=by
 unfold r7;simp only [i1]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def d0 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a9 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (d0 d w) ih) ws
theorem r3 (d:Bool):a9 d []=0:=rfl
theorem i5 (d:Bool) (w:E) (ws:List E):a9 d (w::ws)=(d0 d w)|||a9 d ws:=rfl
theorem G0 (d:Bool) (l1 l2:List E):a9 d (l1++l2)=a9 d l1|||a9 d l2:=by
 induction l1 with
 | nil=>simp [r3]
 | cons x xs ih=>simp [i5,ih,Nat.or_assoc]
theorem x9 (d:Bool) (ws:List E) (r:ℕ) :
  (a9 d ws).testBit r=ws.any (fun w=>(d0 d w).testBit r):=by
 induction ws with
 | nil=>simp [r3]
 | cons w ws ih=>simp [i5,ih]
def t7 (m60:ℕ) (ws:List E):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun b9 sA=>Nat.beq (Nat.lor b9 sA) m60)
  (fun w tl ih =>
   x5 (Nat.land w.hi w.s1) (fun wA =>
   x5 (a9 true tl) (fun suf =>
   fun b9 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (d4 (Nat.lor b9 w.s0) (fun e8 =>
      d4 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (c5
          (Bool.rec (motive:=fun _=>Bool) false (ih e8 sA) (Nat.beq (Nat.lor (Nat.lor e8 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih b9 s1) (Nat.beq (Nat.lor (Nat.lor b9 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih e8 sA) (Nat.beq (Nat.lor (Nat.lor e8 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih b9 s1) (Nat.beq (Nat.lor (Nat.lor b9 s1) suf) m60))
        (Nat.beq e8 b9))))
     true (Nat.beq (Nat.lor b9 sA) m60))))
  ws
def t9 (m60:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool) (t7 m60 ws 0 0) true (Nat.beq (a9 false ws) m60)
def C0 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Gs (z:ℕ) (ws:List E):C0 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (C0 z xs) true (Nat.beq z x.tt)=_
  rw [i1,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def j6 (cell z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (C0 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem F4 {cell z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map E.tt) :
  j6 cell z ws=true:=by
 unfold j6;simp only [i1,Gs]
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
def x0 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem K3 (xs:List E):∀ acc k,x0 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change x0 xs (x::acc) k=_;rw [ih];simp
def g9 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem G4 (target:ℕ) (ws:List E):g9 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [g9];rfl
  | cons _ _=>simp [g9]
def k7 (target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c5 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c5 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def r5 (cell target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c5 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (d4 (Nat.land a.tt b.tt) fun ab =>
     d4 (Nat.lor a.tt b.tt) fun aob =>
      c5 (Nat.beq a.tt target)
      (c5 (Nat.beq b.tt target)
      (c5 (Nat.beq ab target)
      (c5 (Nat.beq aob target)
      (c5 (Nat.beq ab ngoal)
      (c5 (Nat.beq aob ngoal)
       (d4 (Nat.xor cell a.tt) fun na =>
       d4 (Nat.xor cell b.tt) fun nb =>
        c5 (Nat.beq (Nat.land na b.tt) target)
        (c5 (Nat.beq (Nat.lor na b.tt) target)
        (c5 (Nat.beq (Nat.land a.tt nb) target)
           (Nat.beq (Nat.lor a.tt nb) target))))))))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d4 (Nat.land a.tt b.tt) fun ab =>
      d4 (Nat.lor a.tt b.tt) fun aob =>
       c5 (Nat.beq a.tt target)
       (c5 (Nat.beq b.tt target)
       (c5 (Nat.beq c.tt target)
       (c5 (Nat.beq (Nat.land ab c.tt) target)
       (c5 (Nat.beq (Nat.lor aob c.tt) target)
       (c5 (Nat.beq (Nat.lor ab c.tt) target)
       (c5 (Nat.beq (Nat.land aob c.tt) target)
       (c5 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (c5 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (c5 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def v0 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem K0 (ws:List E):v0 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change v0 _+1=_+1;rw [ih]
def u5 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls z:ℕ) (c:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (t9 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (a9 false c) m60))
  chkT
def R8 (m60 guard:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 (d4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
  d4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
  d4 (Nat.xor zlo zhi) fun zs1 =>
  d4 (Nat.land zlo zs1) fun zs0 =>
  d4 (Nat.lor (Nat.lor pmCut (a9 d post)) (Bool.rec (motive:=fun _=>ℕ) zs0 zs1 d)) fun baseZ =>
  x0 mid post fun m=>x0 pre m fun r =>
   c5
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (u5 m60 false (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
      (Nat.beq baseZ m60))
     (Nat.ble (Nat.sub sz 1) maxNext))
   (c5
    (Bool.rec (motive:=fun _=>Bool) false
     (d4 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (u5 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
        (Nat.beq (Nat.lor baseZ sa) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble sz maxNext))
   (c5
    (Bool.rec (motive:=fun _=>Bool) false
     (d4 (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (u5 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
        (Nat.beq (Nat.lor baseZ sb) m60))
       (Nat.beq (Nat.land pzb guard) guard))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (d4 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
      Bool.rec (motive:=fun _=>Bool) false
       (u5 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
       (Nat.beq (Nat.land pzab guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))))
def R9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 d4 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 d4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 d4 (Nat.lor x y) fun zc =>
 d4 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (R8 m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
    (j6 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def u9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 d4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (R9 cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
   (q6 ls a.tt b.tt tt)
def y6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (sa:ℕ) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   d4 (d0 d b) fun sb =>
    Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut sb)) true
      (u9 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
     true
     (u9 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
  rem mid pmCut
def w9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   d4 (d0 d a) fun sa =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut sa)) true
     (y6 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
  rem pre preCut
def j9 (pre mid post:List E):List E:=pre.reverse++(mid.reverse++post)
def p5 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List m4 :=
 if chkT then (if Nat.beq (a9 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if t9 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem Dj (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (c:List E) :
  u5 m60 chkT chkS next ls pz c=(p5 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold u5 p5;simp only [i1]
 cases chkT <;> cases chkS <;> cases Nat.beq (a9 false c) m60 <;> cases t9 m60 c <;> simp
def j7 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r post:List E) (isOr:Bool):List m4 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !q6 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !j6 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (a9 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then p5 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then p5 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then p5 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then p5 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def n0 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  List E->List E->ℕ->List m4
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=d0 d b
  let r:=j9 pre mid post
  j7 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  j7 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  n0 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def j2 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List m4
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=d0 d a
  n0 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  j2 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma A6 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem J8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  u9 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
   (j7 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (j9 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold u9 R9 R8 j7 j9
 simp only [k9,i1,K3,f2,Dj]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases q6 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases j6 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          A6,hd,Bool.and_assoc]
 . cases q6 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases j6 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          A6,hd,Bool.and_assoc]
theorem Dt (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  ∀ rem mid pmCut,
   y6 cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
    (n0 cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change d4 (d0 d b) (fun sb =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (y6 cell m60 guard d maxNext sz ls pz next ws a sa pre post (b::mid) (Nat.lor pmCut sb)) true
     (u9 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
    true
    (u9 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))=_
  rw [k9,i1,i1,ih,J8,J8]
  simp only [n0,List.any_append]
  cases (j7 cell m60 guard d maxNext sz ls pz ws a b sa (d0 d b) pmCut (j9 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (j7 cell m60 guard d maxNext sz ls pz ws a b sa (d0 d b) pmCut (j9 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem G8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   w9 cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
    (j2 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change d4 (d0 d a) (fun sa =>
   Bool.rec (motive:=fun _=>Bool)
    (w9 cell m60 guard d maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut sa)) true
    (y6 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))=_
  rw [k9,i1,ih,Dt]
  simp only [j2,List.any_append]
  cases (n0 cell m60 guard d maxNext sz ls pz ws a (d0 d a) pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
def T (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def V (m60 guard binit k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (T l)) guard) guard &&
 Nat.beq (a9 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then t9 m60 l else true)
end FastEval
section Soundness
def w5 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a6 x l<=1/\(a6 x l=1->P l)
structure c2 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=f3 pairs w.tt
 hhi:w.hi=g1 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:w5 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:w5 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma l6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c2 M pairs lanes w) :
  w5 w.c lanes.length (fun l=>c7 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q8 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,w2]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=B2 ha1 hb1
 refine ⟨h1,fun he=>(i9 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma m5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c2 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,j1,j0]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma x7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c2 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,j1,j0]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma v8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c2 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,j1,j0]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Gb {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c2 M pairs lanes a) (hb:c2 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  c2 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [h8,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Fg]
 . rw [ha.hhi,hb.hhi,Et]
 . refine ⟨q8 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [w2]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=B2 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h8]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨v4 ha.hb.1,fun l hl=>?_⟩
   rw [m6]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=A8 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h8,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Lj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c2 M pairs lanes a) (hb:c2 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  c2 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [i4,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Gr]
 . rw [ha.hhi,hb.hhi,Gq]
 . refine ⟨v4 ha.ha.1,fun l hl=>?_⟩
   rw [m6]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=A8 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i4,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q8 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [w2]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=B2 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i4]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,m7 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,m7 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Gc {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:c2 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  c2 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Fh (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Eu (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,j1,j0]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [w1 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [w1 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Bg {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c2 M pairs lanes a) (hb:c2 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a6 (a.c&&&b.c) l<=a6 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m6,w2]
 . exact Br h1 h2 h3 h4
 . exact Bx h1 h2 h3 h4
lemma Eo (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Fn (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d2 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d2,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma t8 (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Dv (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma t6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,c2 M pairs lanes w)
  (h:j4 (b2 M) (d2 M) target zs (ws.map E.tt).toFinset) :
  a9 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [x9,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=D7 (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Eo M pairs[r].1 pairs[r].2) (Fn M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [v8 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d0 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [v8 (hwf w hw)] at hwr;simp [hr] at hwr
lemma t5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,c2 M pairs lanes w)
  (h:j4 (b2 M) (d2 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  a9 false ws=2^pairs.length - 1:=by
 have hcard_le:=l5 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [x9,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=A0 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (t8 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [m5 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d0 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [m5 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Av {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),j4 (b2 M) (d2 M) target zs s->s.card=zs.length ->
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
  have htcard:=l5 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w,hw,hd⟩:=A0 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (t8 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases t8 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases t8 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Dv M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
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
    obtain ⟨w,hw,hd⟩:=A0 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (t8 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma y2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List E) (hwf:∀ w ∈ rest,c2 M pairs lanes w)
  (R S:Finset ℕ) (b9 sA:ℕ)
  (hR:R ⊆ (rest.map E.tt).toFinset) (hS:S ⊆ (rest.map E.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),b9.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length<=r->b9.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor b9 sA) (a9 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,d8,d8]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,x9,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [v8 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [v8 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(d0 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(d0 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [v8 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Bc {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List E),(ws.map E.tt).Nodup->(∀ w ∈ ws,c2 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (b9 sA:ℕ),
   R ⊆ (ws.map E.tt).toFinset->S ⊆ (ws.map E.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),b9.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length<=r->b9.testBit r=false/\sA.testBit r=false) ->
   t7 (2^pairs.length - 1) ws b9 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S b9 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor b9 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,d8];apply Nat.eq_of_testBit_eq;intro r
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
  intro hnd hwf R S b9 sA hR hS hdisj hcov hhi
  have hnd':w.tt ∉ rest.map E.tt/\(rest.map E.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c2 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (x5 (Nat.land w.hi w.s1) (fun wA=>x5 (a9 true rest) (fun suf =>
   fun b9 sA=>Bool.rec (d4 (Nat.lor b9 w.s0) (fun e8=>d4 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (c5
     (Bool.rec false (t7 (2^pairs.length - 1) rest e8 sA) (Nat.beq (Nat.lor (Nat.lor e8 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (t7 (2^pairs.length - 1) rest b9 s1) (Nat.beq (Nat.lor (Nat.lor b9 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (t7 (2^pairs.length - 1) rest e8 sA) (Nat.beq (Nat.lor (Nat.lor e8 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (t7 (2^pairs.length - 1) rest b9 s1) (Nat.beq (Nat.lor (Nat.lor b9 s1) suf) (2^pairs.length - 1)))
     (Nat.beq e8 b9))))
    true (Nat.beq (Nat.lor b9 sA) (2^pairs.length - 1))))) b9 sA=true
  simp only [Rn,k9,i1]
  by_cases hdone:Nat.beq (Nat.lor b9 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map E.tt).toFinset->A.erase w.tt ⊆ (rest.map E.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length<=r->(Nat.lor b9 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d8,Nat.testBit_lor,m5 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length<=r->b9.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d8,Nat.testBit_lor,e7,x7 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor b9 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [d8,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [d8,Nat.testBit_lor,m5 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),b9.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [d8,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [d8,Nat.testBit_lor,e7,x7 hwf_w];simp [hr,hu1,hu2]
       . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
    by_cases hr1:Nat.beq (Nat.lor b9 w.s0) b9=true
    . simp only [hr1,↓reduceIte]
      have heq_r:Nat.lor b9 w.s0=b9:=Nat.beq_eq.mp hr1
      have hcov':∀ r (hr:r < pairs.length),b9.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
        (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
        (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
       intro r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       . left;exact h1
       . right;left;rw [d8,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,d8,Nat.testBit_lor,m5 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [d8,Nat.testBit_lor,e7,x7 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=y2 rest hwf_r (R.erase w.tt) (S.erase w.tt) b9 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
      simp only [hsuf,↓reduceIte]
      exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) b9 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
    . simp only [hr1,Bool.false_eq_true,↓reduceIte]
      by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA=true
      . simp only [hs1,↓reduceIte]
        have heq_s:Nat.lor sA (Nat.land w.hi w.s1)=sA:=Nat.beq_eq.mp hs1
        have hcov':∀ r (hr:r < pairs.length),(Nat.lor b9 w.s0).testBit r=true\/sA.testBit r=true \/
          (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
          (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         . left;rw [d8,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [d8,Nat.testBit_lor,m5 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,d8,Nat.testBit_lor,e7,x7 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=y2 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b9 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b9 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,f2,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=y2 rest hwf_r R (S.erase w.tt) b9 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) b9 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=y2 rest hwf_r (R.erase w.tt) S (Nat.lor b9 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor b9 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma z7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,c2 M pairs lanes w)
  (h:j4 (b2 M) (d2 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  t9 (2^pairs.length - 1) ws=true:=by
 unfold t9;rw [i1]
 by_cases h0:Nat.beq (a9 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=l5 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=t5 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Av hp zs (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Bc ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma F0 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:j4 (b2 M) (d2 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  k7 target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=v5 hnd h
  simp [k7,f2,ha]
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
     simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [k7,f2,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [k7,f2,Bool.or_eq_true,Nat.beq_eq,e7];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [k7,f2,Bool.or_eq_true,Nat.beq_eq,d8];right;rw [h1,h2,Nat.or_comm,← he]
  . have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=v5 hnd hs'
    simp only [d2,Finset.mem_filter,Finset.mem_singleton] at hz
    have hae:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
    simp [k7,f2,hx,hae]
lemma F1 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:j4 (b2 M) (d2 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  r5 M target (M^^^target) ws=true:=by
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
 . have hr1:=F0 hnd h h1
   cases ws with
   | nil=>simp [k7] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [r5,k7] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [k7,f2,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [r5,k9,f2,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [k7] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=l5 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨f7,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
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
         simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp [r5,f2,hxt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [r5,k9,f2,Bool.or_eq_true,Nat.beq_eq,e7,d8,u8]
     have hmem_xy:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [← hxyfs] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . have hab_xy:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
        have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
        have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
         first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hz1_op:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
        simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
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
         simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
         have htz:target=z1&&&c\/target=z1|||c:=by
          rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         simp only [r5,k9,f2,Bool.or_eq_true,Nat.beq_eq,e7,d8]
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
def d5 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a6 w.c l).sum
lemma Bk {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c2 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d5 ws l<=((ws.map E.tt).toFinset.filter (fun t=>c7 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d5]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c2 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(l6 hwf_w).2 l hl
  simp only [d5,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>c7 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:c7 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d5 at iht;omega
  . have hc0:a6 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
lemma Bi {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (post:List E) (c:m4),
   (c ∈ j7 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor accCut (a9 d l1)) (j9 pre (l1.reverse++acc) post) post false \/
    c ∈ j7 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor accCut (a9 d l1)) (j9 pre (l1.reverse++acc) post) post true) ->
   c ∈ n0 cell m60 guard d maxNext sz ls pz ws a (d0 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,n0,List.mem_append,List.reverse_nil,r3,d8,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,n0,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d0 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,i5,d8,Nat.or_assoc] using hc
lemma Bj {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 post:List E) (c:m4),
   (c ∈ j7 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor (Nat.lor accCut (a9 d l0)) (a9 d l1)) (j9 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ j7 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor (Nat.lor accCut (a9 d l0)) (a9 d l1)) (j9 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ j2 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,j2,List.mem_append,List.reverse_nil,r3,d8,Nat.or_zero] at hc ⊢
  left;exact Bi l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,j2,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d0 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,i5,d8,Nat.or_assoc] using hc
lemma F5 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):d5 l1 l=d5 l2 l :=
 (hp.map _).sum_eq
def i7 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*i7 tt rest
def i8 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*i8 tt rest
lemma Bl (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  w5 (i7 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [i7],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold i7
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [h7];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*i7 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e7] using he
    | succ l =>
     rw [h6]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*i7 tt rest)/64 =
       i7 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Bm (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  w5 (i8 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [i8],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold i8
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [h7];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*i8 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e7] using he
    | succ l =>
     rw [h6]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*i8 tt rest)/64 =
       i8 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma G6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,c2 M pairs lanes w) (hlen:ws.length<=63) :
  T ws < 64^lanes.length /\
  ∀ l < lanes.length,a6 (T ws) l=d5 ws l/\d5 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [T,d5,y1],by simp [d5]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c2 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=l6 hwf_w
  have hadd:=E0 lanes.length w.c (T rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a6 (w.c+T rest) l=a6 w.c l+d5 rest l /\
   a6 w.c l+d5 rest l<=rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section LiveNB
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def e1:Bool->ℕ->Finset α->Prop
 | _,0,av=>goal ∈ av
 | nb,k+1,av=>e1 nb k av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,e1 nb k (insert z av)) \/
   (nb=true/\∃ a ∈ av,∃ z ∈ uop a,e1 false k (insert z av))
def e3:Bool->ℕ->Finset α->Finset α->Prop
 | _,0,av0,av=>av ⊆ av0
 | used,u+1,av0,av=>e3 used u av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,e3 used u (insert z av0) av) \/
   (used=true/\∃ a ∈ av0,∃ z ∈ uop a,e3 false u (insert z av0) av)
def H4:Bool->Finset α->α->Prop
 | false,A,z=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true,A,z=>∃ a,A={a}/\z ∈ uop a
def h9 (u:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,H4 bop uop u A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def e2:Bool->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nb,z::zs,s =>
   (∃ s',h9 bop uop false s z s'/\e2 nb zs s') \/
   (nb=true/\∃ s',h9 bop uop true s z s'/\e2 false zs s')
variable {bop uop goal}
theorem F7 {nb:Bool} {k n:ℕ} {av:Finset α} (h:e1 bop uop goal nb k av) (hle:k<=n) :
  e1 bop uop goal nb n av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact Or.inl ih
theorem z8 {k:ℕ} {av:Finset α} (h:e1 bop uop goal false k av) :
  e1 bop uop goal true k av:=by
 induction k generalizing av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem x8 {nb:Bool} {k:ℕ} {av1 av2:Finset α} (h:e1 bop uop goal nb k av1) (hsub:av1 ⊆ av2) :
  e1 bop uop goal nb k av2:=by
 induction k generalizing nb av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hnb,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hnb,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem z5 {used:Bool} {u:ℕ} {av0 av1 av2:Finset α}
  (h:e3 bop uop used u av0 av1) (hsub:av2 ⊆ av1):e3 bop uop used u av0 av2:=by
 induction u generalizing used av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hu,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hu,a,ha,z,hz,ih tail⟩)
theorem D9 {u:ℕ} {av0 av:Finset α} (h:e3 bop uop false u av0 av) :
  e3 bop uop true u av0 av:=by
 induction u generalizing av0 with
 | zero=>exact h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem E5 {nb:Bool} {u m:ℕ} {av0 av:Finset α}
  (hr:e3 bop uop (!nb) u av0 av) (hb:e1 bop uop goal nb m av) :
  e1 bop uop goal true (u+m) av0:=by
 have go:∀ (used nb':Bool) (u:ℕ) (av0:Finset α),
   (used=true->nb'=false) ->
   e3 bop uop used u av0 av->e1 bop uop goal nb' m av ->
   e1 bop uop goal (used||nb') (u+m) av0:=by
  intro used nb' u;induction u generalizing used with
  | zero =>
   intro av0 _ hr hb
   have hsub:=x8 hb hr
   rw [Nat.zero_add]
   cases used <;> cases nb' <;> simp only [Bool.false_or,Bool.true_or] at *
   . exact hsub
   . exact hsub
   . exact z8 hsub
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
theorem D8 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:e3 bop uop used u av0 av) :
  e3 bop uop used (u+1) av0 av:=Or.inl h
theorem E1 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:e3 bop uop used u av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  e3 bop uop used (u+1) av0 (insert z av):=by
 induction u generalizing used av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hu,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hu,x,hx,w,hw,ih tail⟩)
theorem E2 {u:ℕ} {av0 av:Finset α} (h:e3 bop uop false u av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  e3 bop uop true (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨rfl,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem Ap {used:Bool} {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e3 bop uop used u av0 s) (hs:h9 bop uop false s z s') :
  e3 bop uop used (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact z5 (E1 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
theorem Aq {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e3 bop uop false u av0 s) (hs:h9 bop uop true s z s') :
  e3 bop uop true (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact z5 (E2 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem z6 {zs:List α} {s:Finset α} (h:e2 bop uop goal false zs s) :
  e2 bop uop goal true zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',hs,htl⟩ | ⟨hfl,_⟩
  . exact Or.inl ⟨s',hs,ih htl⟩
  . exact Bool.noConfusion hfl
theorem i3 {nb:Bool} {zs:List α} {s:Finset α}
  (h:e2 bop uop goal nb zs s):j4 bop uop goal zs s:=by
 induction zs generalizing nb s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨_,s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inr hok,hout,hs,rfl⟩,ih htl⟩
theorem Ao {zs:List α} {s:Finset α}
  (h:e2 bop uop goal false zs s):j4 bop (fun _=>∅) goal zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨hfl,_⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact Bool.noConfusion hfl
theorem E8 {nb:Bool} {k:ℕ} {av:Finset α} (h:e1 bop uop goal nb k av) :
  ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,e2 bop uop goal nb zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,z6 htr⟩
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
theorem Au {nb:Bool} {zs:List α} {s:Finset α} (h:e2 bop uop goal nb zs s) :
  e1 bop uop goal nb zs.length s:=by
 induction zs generalizing nb s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩,htl⟩ |
         ⟨hnb,s',⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩,htl⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,x8 hb hsub⟩)
  . subst hnb
    have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    exact Or.inr (Or.inr ⟨rfl,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,x8 hb hsub⟩)
end LiveNB
section PorNB
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def v9 (u:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,H4 bop uop u A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def g8:Bool->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nb,ls,z::zs,s =>
   (∃ s',v9 bop uop false ls s z s'/\g8 nb z zs s') \/
   (nb=true/\∃ s',v9 bop uop true ls s z s'/\g8 false z zs s')
def k3:Bool->List ℕ->Finset ℕ->Finset ℕ->Prop
 | used,[],s0,s=>used=false/\s=s0
 | used,z::zs,s0,s =>
   (∃ sm,h9 bop uop false s0 z sm/\k3 used zs sm s) \/
   (used=true/\∃ sm,h9 bop uop true s0 z sm/\k3 false zs sm s)
variable {bop uop goal}
theorem l4 {nb:Bool} {ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:g8 bop uop goal nb ls zs s):e2 bop uop goal nb zs s:=by
 induction zs generalizing nb ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hnb,s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
  . exact Or.inl ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
  . exact Or.inr ⟨hnb,s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma Bp {u1 u2:Bool} {s0 s1 f7:Finset ℕ} {z1 z2:ℕ}
  (h1:h9 bop uop u1 s0 z1 s1) (h2:h9 bop uop u2 s1 z2 f7)
  (hnot:¬ v9 bop uop u2 z1 s1 z2 f7) :
  (∃ s' ⊆ s0,h9 bop uop u1 s' z1 f7) \/
  (z2 < z1/\∃ sm,h9 bop uop u2 s0 z2 sm/\h9 bop uop u1 sm z1 f7):=by
 rcases h1 with ⟨A1,e8,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,r2,hok2,hz2_1,hs1',hs2⟩
 have hne:z1≠z2:=fun he=>hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have hcond:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  hnot ⟨A2,r2,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1 ∉ A2:=fun hm=>hcond (Or.inr (Or.inl hm))
 have hlt:z2 < z1:=by
  have hle:z2<=z1:=Nat.le_of_not_lt (fun h=>hcond (Or.inr (Or.inr h)))
  omega
 have hz1_r2:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
 let Q:=r2.erase z1
 have hz1_nQ:z1 ∉ Q:=Finset.notMem_erase z1 r2
 have hr2_eq:r2=insert z1 Q:=(Finset.insert_erase hz1_r2).symm
 have hz1_nr1:z1 ∉ e8:=fun hm=>hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
 have hr1_eq:e8=A2 ∪ Q:=by
  ext x
  have hmem:x ∈ insert z1 e8<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 e8=A2 ∪ insert z1 Q:=by rw [← hs1,hs1',← hr2_eq]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [hz1_nr1,hz1_nA2,hz1_nQ]
  . simpa [Finset.mem_insert,hx] using hmem
 by_cases hz2_0:z2 ∈ s0
 . left
   have hz2_nr1:z2 ∉ e8:=fun hm=>hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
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
lemma Bq {u1 u2:Bool} {p:List ℕ} {s0 s1 f7:Finset ℕ} {z:ℕ}
  (hdisj:u1=true->u2=false)
  (h1:k3 bop uop u1 p s0 s1) (h2:h9 bop uop u2 s1 z f7) :
  k3 bop uop (u1||u2) (p++[z]) s0 f7:=by
 induction p generalizing u1 s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases u2
  . exact Or.inl ⟨f7,h2,rfl,rfl⟩
  . exact Or.inr ⟨rfl,f7,h2,rfl,rfl⟩
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu1,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu1
    have hu2:u2=false:=hdisj rfl
    subst hu2
    exact Or.inr ⟨rfl,sm,hs,ih (fun h=>Bool.noConfusion h) htr⟩
lemma Am {used nb:Bool} {p q:List ℕ} {s0 s1:Finset ℕ}
  (hdisj:used=true->nb=false)
  (h1:k3 bop uop used p s0 s1) (h2:e2 bop uop goal nb q s1) :
  e2 bop uop goal true (p++q) s0:=by
 induction p generalizing used s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases nb
  . exact z6 h2
  . exact h2
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu
    have hnb0:nb=false:=hdisj rfl
    subst hnb0
    have htl:e2 bop uop goal false (p++q) sm:=by
     clear hdisj hs ih
     induction p generalizing sm with
     | nil=>rcases htr with ⟨_,rfl⟩;exact h2
     | cons y ps ihp =>
      rcases htr with ⟨sm',hs',htr'⟩ | ⟨hfl,_⟩
      . exact Or.inl ⟨sm',hs',ihp sm' htr'⟩
      . exact Bool.noConfusion hfl
    exact Or.inr ⟨rfl,sm,hs,htl⟩
lemma Aw {used:Bool} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:k3 bop uop used p s0 s) :
  e3 bop uop used p.length av0 s:=by
 have go:∀ (p:List ℕ) (u:ℕ) (u_pre u_rem:Bool) (s1 f7:Finset ℕ),
   (u_pre=true->u_rem=false) ->
   e3 bop uop u_pre u av0 s1->k3 bop uop u_rem p s1 f7 ->
   e3 bop uop (u_pre||u_rem) (u+p.length) av0 f7:=by
  intro p;induction p with
  | nil =>
   intro u u_pre u_rem s1 f7 _ hr htr
   rcases htr with ⟨rfl,rfl⟩
   simpa using hr
  | cons z p ih =>
   intro u u_pre u_rem s1 f7 hdisj hr htr
   rcases htr with ⟨sm,hst,htl⟩ | ⟨hu,sm,hst,htl⟩
   . have hr':=Ap hr hst
     have res:=ih (u+1) u_pre u_rem sm f7 hdisj hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . subst hu
     have hup:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj rfl))
     subst hup
     have hr':=Aq hr hst
     have res:=ih (u+1) true false sm f7 (fun _=>rfl) hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 have hres:=go p 0 false used s0 s (fun h=>Bool.noConfusion h) hsub h
 simpa using hres
lemma At {used:Bool} {L:List ℕ} {z1:ℕ} {s0 s:Finset ℕ}
  (h:k3 bop uop used (L++[z1]) s0 s) :
  ∃ u_pre u1 s_prev,(u_pre=true->u1=false)/\(u_pre||u1)=used /\
   k3 bop uop u_pre L s0 s_prev/\h9 bop uop u1 s_prev z1 s:=by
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
lemma Bf {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e2 bop uop goal true zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,e2 bop uop goal true ys s')->¬ u6 ys full_zs) :
  ∀ (sfx pfx:List ℕ) (used:Bool) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   k3 bop uop used pfx s0 s ->
   e2 bop uop goal (!used) sfx s ->
   g8 bop uop goal (!used) (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx used s _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx used s heq_full hlen hreach htr
  have step_case:∀ (u2:Bool) (s_next:Finset ℕ),
    (used=true->u2=false) ->
    h9 bop uop u2 s z2 s_next ->
    e2 bop uop goal (!(used||u2)) sfx s_next ->
    v9 bop uop u2 (pfx.getLastD 0) s z2 s_next /\
    g8 bop uop goal (!(used||u2)) z2 sfx s_next:=by
   intro u2 s_next hdisj2 hst2 htr_tl
   have hpor2:v9 bop uop u2 (pfx.getLastD 0) s z2 s_next:=by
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
     obtain ⟨u_pre,u1,s_prev,hdisj1,hor1,hr_prev,hst1⟩:=At hreach
     rcases Bp hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:e3 bop uop u_pre prev_rev.reverse.length av0 s' :=
        z5 (Aw hs0 hr_prev) hs'sub
       have htr_short:e2 bop uop goal (!u_pre) (z1::sfx) s':=by
        subst hor1
        cases u1
        . refine Or.inl ⟨s_next,hst_short,?_⟩
          cases u_pre <;> cases u2 <;> simp at hdisj2 htr_tl ⊢
          . exact htr_tl
          . exact z6 htr_tl
          . exact htr_tl
        . have hup0:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj1 rfl))
          subst hup0
          simp at hdisj2 htr_tl
          subst hdisj2
          exact Or.inr ⟨rfl,s_next,hst_short,by simpa using htr_tl⟩
       have hb_tl:e1 bop uop goal (!u_pre) (1+sfx.length) s':=by
        simpa [Nat.add_comm] using Au htr_short
       have hinv_u:e3 bop uop (!(!u_pre)) prev_rev.reverse.length av0 s':=by simpa using hr_av
       have hb_all:e1 bop uop goal true (prev_rev.reverse.length+(1+sfx.length)) av0 :=
        E5 hinv_u hb_tl
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=E8 hb_all
       have hlt_t:zs'.length < t:=by
        rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
       exact hmin_len zs' hlt_t s_w hs_w htr_w
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have htr_pair:e2 bop uop goal (!u_pre) (z2::z1::sfx) s_prev:=by
        subst hor1
        cases u_pre <;> cases u1 <;> cases u2 <;> simp at hdisj1 hdisj2 htr_tl ⊢
        . exact Or.inl ⟨sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
        . exact Or.inr ⟨rfl,sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
        . exact Or.inl ⟨sm,hst_a,Or.inr ⟨rfl,s_next,hst_b,htr_tl⟩⟩
        . exact Or.inl ⟨sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
       have htr_ys:e2 bop uop goal true ys s0 :=
        Am (by cases u_pre <;> simp) hr_prev htr_pair
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:u6 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Bd prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':k3 bop uop (used||u2) (pfx++[z2]) s0 s_next :=
    Bq hdisj2 hreach hst2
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
theorem Bs {k:ℕ} {av0:Finset ℕ} (h:e1 bop uop goal true k av0) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ av0,g8 bop uop goal true 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=E8 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e2 bop uop goal true zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t<=k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e2 bop uop goal true zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e2 bop uop goal true zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Ce t (fun xs=>∃ s ⊆ av0,e2 bop uop goal true xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Bf hs hmin_len hlex_min zs [] false s rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end PorNB
section NB1Kernel
theorem Ar {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (nb:Bool) (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   e2 (b2 M) (d2 M) target nb zs s ->
   (∀ w ∈ s,e0 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>c7 M' w=true)).card<=zs.length /\
    e1 (b2 M') (d2 M') (target&&&M') nb m av:=by
 intro nb zs;induction zs generalizing nb with
 | nil =>
  intro s av htr hinv
  change s={target} at htr;subst htr
  have hnf:c7 M' target=false:=by
   cases h:c7 M' target
   . rfl
   . rcases (i9 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>c7 M' w=true)=∅:=by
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
    have hinv_rest:∀ w ∈ rest,e0 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>c7 M' w=true)).card <=
      (rest.filter (fun w=>c7 M' w=true)).card +
      (if c7 M' a=true then 1 else 0)+(if c7 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>c7 M' w=true))
      (rest.filter (fun w=>c7 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>c7 M' w=true)).card <=
       (if c7 M' a=true then 1 else 0)+(if c7 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>c7 M' w=true)).card =
      (rest.filter (fun w=>c7 M' w=true)).card+(if c7 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:c7 M' a=true->c7 M' b=true->c7 M' z=true:=by
     intro hfa hfb
     rw [i9] at hfa hfb ⊢
     simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [h8]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [i4]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:c7 M' a=true\/c7 M' b=true\/c7 M' z=true
    . have hz_in:e0 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (i9 M' a).mp hfa with h0 | h1
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [h8,h0];left;simp
           . rw [i4,h0,Nat.zero_or];exact hb_inv
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [h8,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [i4,h1,Nat.or_comm,m7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i9 M' b).mp hfb with h0 | h1
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [h8,h0];left;simp
           . rw [i4,h0,Nat.or_zero];exact ha_inv
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [h8,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [i4,h1,m7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i9 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,e0 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih nb (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:c7 M' a <;> cases hfb:c7 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':c7 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':c7 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':c7 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases E6 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,e0 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih nb (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,e0 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have hinv_rest:∀ w ∈ rest,e0 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:c7 M' z=c7 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,i9,i9,w1 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>c7 M' w=true)).card <=
      (rest.filter (fun w=>c7 M' w=true)).card+(if c7 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if c7 M' a=true then {a} else ∅)
      (rest.filter (fun w=>c7 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>c7 M' w=true)).card =
      (rest.filter (fun w=>c7 M' w=true)).card+(if c7 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:c7 M' a=true
    . have hz_in:e0 M' av (z&&&M'):=by
       rcases (i9 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,e0 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,z8 hb'⟩
    . rcases E7 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,e0 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,z8 hb'⟩
      . have hinv':∀ w ∈ insert z rest,e0 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases hinv_rest w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) (insert (z&&&M') av) htl hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inr ⟨rfl,a',ha',z&&&M',hz',hb'⟩)⟩
lemma F2 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,c2 M pairs lanes w)
  (h:e2 (b2 M) (d2 M) target false zs (ws.map E.tt).toFinset) :
  a9 false ws=2^pairs.length - 1:=by
 have hm:=Ao h
 apply Nat.eq_of_testBit_eq;intro r
 rw [x9,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=D7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (t8 M pairs[r].1 pairs[r].2) (fun _ _ hz=>False.elim (Finset.notMem_empty _ hz)) hm
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [m5 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d0 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [m5 (hwf w hw)] at hwr;simp [hr] at hwr
def k8 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c5 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def w4 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c5 (Nat.beq a.tt target)
    (c5 (Nat.beq b.tt target)
    (c5 (Nat.beq (Nat.land a.tt b.tt) target)
       (Nat.beq (Nat.lor a.tt b.tt) target))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d4 (Nat.land a.tt b.tt) fun ab =>
      d4 (Nat.lor a.tt b.tt) fun aob =>
       c5 (Nat.beq a.tt target)
       (c5 (Nat.beq b.tt target)
       (c5 (Nat.beq c.tt target)
       (c5 (Nat.beq (Nat.land ab c.tt) target)
       (c5 (Nat.beq (Nat.lor aob c.tt) target)
       (c5 (Nat.beq (Nat.lor ab c.tt) target)
       (c5 (Nat.beq (Nat.land aob c.tt) target)
       (c5 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (c5 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (c5 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
lemma E4 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:e2 (b2 M) (d2 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  k8 target ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=v5 hnd h
  simp [k8,ha]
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
     simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [k8,f2,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [k8,f2,Bool.or_eq_true,Nat.beq_eq,e7];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [k8,f2,Bool.or_eq_true,Nat.beq_eq,d8];right;rw [h1,h2,Nat.or_comm,← he]
  . exact Bool.noConfusion hfl
lemma Bo {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:e2 (b2 M) (d2 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  w4 target ws=true:=by
 by_cases h1:zs.length<=1
 . have hr1:=E4 hnd h h1
   cases ws with
   | nil=>simp [k8] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [k8,w4] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [k8,f2,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [w4,f2,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h' | h'
      . exact Or.inr (Or.inr (Or.inl h'))
      . exact Or.inr (Or.inr (Or.inr h'))
     | cons _ _=>simp [k8] at hr1
 . have hlen2:zs.length=2:=by omega
   match zs,hlen2,h with
   | [z1,z2],_,h =>
    rcases h with ⟨s1,⟨A1,e8,⟨a,b,hab,rfl,hz1⟩,hout1,hs0,rfl⟩,htl1⟩ | ⟨hfl,_⟩
    . rcases htl1 with ⟨f7,⟨A2,r2,⟨u,v,huv,rfl,hz2⟩,hout2,hs1,rfl⟩,htl2⟩ | ⟨hfl,_⟩
      . change insert z2 r2={target} at htl2
        have hz2_nr2:z2 ∉ r2:=fun hm=>hout2 (hs1 ▸ Finset.mem_union_right _ hm)
        have hr2_0:r2=∅:=by
         have hc:=congrArg Finset.card htl2
         rw [Finset.card_insert_of_notMem hz2_nr2,Finset.card_singleton] at hc
         exact Finset.card_eq_zero.mp (by omega)
        subst hr2_0
        have hz2_eq:z2=target:=Finset.singleton_injective (by simpa using htl2)
        subst hz2_eq
        have hs1':insert z1 e8={u,v}:=by simpa using hs1
        have hz1_nr1:z1 ∉ e8:=fun hm=>hout1 (hs0 ▸ Finset.mem_union_right _ hm)
        have hr1_card:e8.card=1:=by
         have hc:=congrArg Finset.card hs1'
         rw [Finset.card_insert_of_notMem hz1_nr1,Finset.card_pair huv] at hc;omega
        obtain ⟨c,rfl⟩:=Finset.card_eq_one.mp hr1_card
        have hz1_nc:z1≠c:=fun he=>hz1_nr1 (he ▸ Finset.mem_singleton_self _)
        have huv_eq:({u,v}:Finset ℕ)={z1,c}:=by simpa using hs1'.symm
        have hz2_zc:z2 ∈ b2 M z1 c:=by
         have hu:u ∈ ({z1,c}:Finset ℕ):=huv_eq ▸ by simp
         have hv:v ∈ ({z1,c}:Finset ℕ):=huv_eq ▸ by simp
         simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
         rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
         . exact absurd rfl huv
         . exact hz2
         . exact y3 M u v ▸ hz2
         . exact absurd rfl huv
        have hcard_s:(ws.map E.tt).toFinset.card=ws.length:=by
         rw [List.toFinset_card_of_nodup hnd,List.length_map]
        by_cases hc_ab:c=a\/c=b
        ·
         have hs0':(ws.map E.tt).toFinset={a,b}:=by
          rw [hs0];ext x;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];rcases hc_ab with rfl | rfl <;> tauto
         have hlen:ws.length=2:=by rw [← hcard_s,hs0',Finset.card_pair hab]
         have hz2_simpl:z2=a\/z2=b\/z2=(a&&&b)\/z2=(a|||b):=by
          simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2_zc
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
          simp only [w4,f2,Bool.or_eq_true,Nat.beq_eq,e7,d8]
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
         have h3:=F1 hnd hsub ht0 ht1 (i3 h) (by omega)
         match ws,hlen3,h3 with
         | [x,y,w],_,h3=>exact h3
      . exact Bool.noConfusion hfl
    . exact Bool.noConfusion hfl
def R6 (m60 guard:ℕ) (maxNext sz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt pz0:ℕ):Bool :=
 (d4 (Nat.xor m60 a.lo) fun zlo =>
  d4 (Nat.xor m60 a.hi) fun zhi =>
  d4 (Nat.land a.hi a.s1) fun zs0 =>
  d4 (Nat.lor (Nat.lor preCut0 (a9 false post)) zs0) fun baseZ0 =>
  x0 pre post fun r =>
   c5
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (next0 tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
      (Nat.beq baseZ0 m60))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (d4 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (next0 tt pza (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::a::r))
        (Nat.beq (Nat.lor baseZ0 a.s0) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))
def R7 (cell m60 guard:ℕ) (maxNext sz pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt:ℕ):Bool :=
 d4 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (R6 m60 guard maxNext sz next0 a preCut0 pre post tt pz0)
    (j6 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def y7 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E):Bool :=
 d4 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (R7 cell m60 guard maxNext sz pz next0 ws a preCut0 pre post tt)
   (r7 ls a.tt tt)
def B9 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (y7 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post))
  rem pre preCut0
def q9 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (preCut0:ℕ) (r post:List E):List m4 :=
 let tt:=Nat.xor cell a.tt
 if !r7 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !j6 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:E:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (a9 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def q5 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List m4
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  q9 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  q5 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
theorem Fm (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (preCut0:ℕ) (pre post:List E) :
  y7 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post =
   (q9 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any
    (fun s=>next0 s.ls s.pz s.ws):=by
 unfold y7 R7 R6 q9
 simp only [k9,i1,K3,f2]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases r7 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases j6 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,A6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem Fl (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut0,
   B9 cell m60 guard maxNext sz ls pz next0 ws rem pre preCut0 =
    (q5 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool)
   (B9 cell m60 guard maxNext sz ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (y7 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post)=_
  rw [i1,ih,Fm]
  simp only [q5,List.any_append]
  cases (q9 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
lemma Cf {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut0:ℕ) (post:List E) (c:m4),
   c ∈ q9 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut0 (a9 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ q5 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut0:=by
 intro l0;induction l0 with
 | nil=>intro acc accCut0 post c hc;simp only [List.nil_append,List.reverse_nil,r3,d8,Nat.or_zero] at hc ⊢;exact List.mem_append_left _ hc
 | cons x l0 ih =>
  intro acc accCut0 post c hc
  simp only [List.cons_append,q5,List.mem_append];right
  apply ih (x::acc) (Nat.lor accCut0 x.s0) post c
  simpa [List.reverse_cons,List.append_assoc,i5,d0,d8,Nat.or_assoc] using hc
structure O where
 nb:Bool
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
def B3 (cell target m60 guard:ℕ) (nk:ℕ) (next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d4 (v0 ws) fun sz =>
  c5 (g9 target ws) (w9 cell m60 guard false (Nat.succ nk) sz ls pz next0 ws ws [] 0)
def B6 (cell target m60 guard:ℕ) (nk:ℕ)
  (next1 next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d4 (v0 ws) fun sz =>
  d4 (Nat.succ nk) fun maxNext =>
   c5 (g9 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (c5 (w9 cell m60 guard true maxNext sz ls pz next1 ws ws [] 0)
        (B9 cell m60 guard maxNext sz ls pz next0 ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false (w9 cell m60 guard false maxNext sz ls pz next1 ws ws [] 0)
      (Nat.beq (a9 false ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def u4 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool) :=
 Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
  (fun _ _ ws=>g9 target ws,fun _ _ ws=>g9 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
    (fun _ _ ws=>k7 target ngoal ws,fun _ _ ws=>k8 target ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
      (fun _ _ ws=>r5 cell target ngoal ws,fun _ _ ws=>w4 target ws)
      (fun k2 _ =>
       Prod.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
        (fun ih1 ih0 =>
         (B6 cell target m60 guard (Nat.succ (Nat.succ k2)) ih1 ih0,
          B3 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0))
        ih)
      k1)
    k)
def H (cell target ngoal m60 guard:ℕ) (nb:Bool) (k ls pz:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
  (u4 cell target ngoal m60 guard k).2
  (u4 cell target ngoal m60 guard k).1
  nb ls pz ws
def i0 (cell m60 guard:ℕ) (nk:ℕ) (st0:O):List O :=
 let sz:=v0 st0.ws
 let maxNext:=Nat.succ nk
 if st0.nb then
  if Nat.beq sz (Nat.succ maxNext) then
   if Nat.beq (a9 false st0.ws) m60 then
    (j2 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩)
   else []
  else
   (j2 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩) ++
   (q5 cell m60 guard maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
 else
  (j2 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
theorem H0 (cell target ngoal m60 guard:ℕ) (k:ℕ) (st0:O) :
  H cell target ngoal m60 guard st0.nb (k+3) st0.ls st0.pz st0.ws =
   (g9 target st0.ws||(i0 cell m60 guard (k+2) st0).any
    (fun s=>H cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)):=by
 cases hnb:st0.nb
 . unfold H i0
   simp only [hnb,Bool.false_eq_true,↓reduceIte]
   change B3 cell target m60 guard (k+2) (u4 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold B3
   simp only [k9,f2,G8,List.any_map,Function.comp_def]
 . unfold H i0
   simp only [hnb,↓reduceIte]
   change B6 cell target m60 guard (k+2)
    (u4 cell target ngoal m60 guard (k+2)).1
    (u4 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold B6
   simp only [k9,f2,i1,G8,Fl]
   congr 1
   cases Nat.beq (v0 st0.ws) (Nat.succ (Nat.succ (k+2)))
   . simp [List.any_append,List.any_map,Function.comp_def]
   . cases Nat.beq (a9 false st0.ws) m60 <;> simp [List.any_map,Function.comp_def]
theorem z9 (cell target ngoal m60 guard k:ℕ) (L:List O)
  (h1:L.all (fun s=>!g9 target s.ws)=true)
  (h2:(L.flatMap (i0 cell m60 guard (k+2))).all
   (fun s=>!H cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!H cell target ngoal m60 guard s.nb (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true];intro s hs
 rw [H0]
 have hng:g9 target s.ws=false:=by simpa using List.all_eq_true.mp h1 s hs
 rw [hng,Bool.false_or,Bool.not_eq_true']
 cases h:(i0 cell m60 guard (k+2) s).any (fun c=>H cell target ngoal m60 guard c.nb (k+2) c.ls c.pz c.ws)
 . rfl
 . exfalso
   obtain ⟨c,hc,hnc⟩:=List.any_eq_true.mp h
   have hm:c ∈ L.flatMap (i0 cell m60 guard (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=List.all_eq_true.mp h2 c hm
   simp [hnc] at this
theorem Dd (cell target ngoal m60 guard k:ℕ) (st0:O)
  (h1:!g9 target st0.ws=true)
  (h2:(i0 cell m60 guard (k+2) st0).all
   (fun s=>!H cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  !H cell target ngoal m60 guard st0.nb (k+3) st0.ls st0.pz st0.ws=true:=by
 have h:=z9 cell target ngoal m60 guard k [st0] (by simpa using h1) (by simpa using h2)
 simpa using h
def j3 (nb:Bool) (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a6 pz l<=62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   e3 (b2 M_l) (d2 M_l) (!nb) u (avM_fn M_l) av /\
   (∀ w ∈ ws,e0 M_l av (w.tt&&&M_l)) /\
   a6 pz l+lb_l+d5 ws l=32+u+k
lemma v7 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e1 (b2 p.1) (d2 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c2 M pairs lanes w)
  (hinv:j3 nb avM_fn lanes k pz ws)
  (htr:e2 (b2 M) (d2 M) target nb zs (ws.map E.tt).toFinset) (hle:zs.length<=k) :
  pz&&&g5 lanes.length=g5 lanes.length:=by
 rw [t4 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map E.tt).toFinset,e0 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Ar hsub_l ht0_l ht1_l nb zs (ws.map E.tt).toFinset av htr hav_fs
 have hb_all:=E5 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact hno (F7 hb_all (by omega))
 have hfc:=Bk hnd hwf hl
 omega
lemma Ax {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {nb:Bool} {k pz:ℕ} {ws r:List E} {a b nw:E} (isOr:Bool)
  (hwf_a:c2 M pairs lanes a) (hwf_b:c2 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ b2 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:j3 nb avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a6 pz l)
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
  j3 nb avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a6 pz0 l<=62 /\
   a6 pz0 l+a6 nw.c l=a6 pz l+a6 (a.c&&&b.c) l):=by
 have hac_bl:=l6 hwf_a
 have hbc_bl:=l6 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=v4 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact q8 (q8 hwf_a.ha.1 hwf_b.ha.1) (v4 hwf_a.hb.1)
  . exact q8 (v4 hwf_a.ha.1) (q8 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a6 nw.c l<=1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m6,w2]
  . exact Ch h1 h2 h3 h4
  . exact Cj h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a6 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [m6]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (A8 h1 h2).1
 have hadd:=E0 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=h5 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Bg hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,a6 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=a6 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a6 ((pz+(a.c&&&b.c)) - nw.c) l+a6 nw.c l=a6 pz l+a6 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hcz:=hzc_le1 l hl
  have hle_cz:a6 (a.c&&&b.c) l<=a6 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e3 (b2 M_l) (d2 M_l) (!nb) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),e0 M_l av' (w.tt&&&M_l)) /\
    a6 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d5 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d5 ws l=a6 a.c l+a6 b.c l+d5 r l:=by
   rw [F5 hperm l];simp only [d5,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d5 (nw::r) l=a6 nw.c l+d5 r l:=by
   simp only [d5,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:a6 a.c l=0/\a6 b.c l=0
  . rcases E6 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,D8 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:a6 (a.c&&&b.c) l=0:=by rw [m6,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,E1 hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:a6 (a.c&&&b.c) l=0:=by rw [m6,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a6 a.c l=1\/a6 b.c l=1:=by omega
    have hz_in:e0 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (i9 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [h8,h0];left;simp
         . rw [i4,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [h8,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [i4,h1,Nat.or_comm,m7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (i9 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [h8,h0];left;simp
         . rw [i4,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [h8,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [i4,h1,m7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Cg hca1 hcb1).2 hone
      rw [m6] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=h5 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d5 (nw::b::r) l=a6 b.c l+d5 (nw::r) l:=by
    simp only [d5,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=h5 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d5 (nw::a::r) l=a6 a.c l+d5 (nw::r) l:=by
    simp only [d5,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=h5 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=h5 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d5 (nw::a::b::r) l=a6 a.c l+a6 b.c l+d5 (nw::r) l:=by
    simp only [d5,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Ba {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (hwf_a:c2 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d2 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:j3 true avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a6 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  j3 false avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a6 pz0 l<=62/\a6 pz0 l=a6 pz l - a6 a.c l):=by
 have hac_bl:=l6 hwf_a
 have hsub0:=h5 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e3 (b2 M_l) (d2 M_l) true u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),e0 M_l av' (w.tt&&&M_l)) /\
    a6 (pz - a.c) l+lb_l+d5 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d5 ws l=a6 a.c l+d5 r l:=by
   rw [F5 hperm l];simp only [d5,List.map_cons,List.sum_cons]
  have hsum_nwr:d5 (nw::r) l=a6 a.c l+d5 r l:=by
   simp only [d5,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:a6 a.c l=0
  . rcases E7 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,D9 (D8 hr_av),?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,E2 hr_av ha' hz',?_,by omega⟩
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
  . have hca1':a6 a.c l=1:=by omega
    have hz_in:e0 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,w1 (hL_sub _ hmem)]
     rcases (i9 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,av,D9 hr_av,?_,by omega⟩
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
 . have hsa:=h5 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d5 (nw::a::r) l=a6 a.c l+d5 (nw::r) l:=by
    simp only [d5,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Dh {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e1 (b2 p.1) (d2 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k ls pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c2 M pairs lanes w)
  (hinv:j3 nb avM_fn lanes (k+3) pz ws)
  (hpor:g8 (b2 M) (d2 M) target nb ls zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k+3) (hng:ws.map E.tt≠[target]) :
  ∃ c ∈ i0 M (2^pairs.length - 1) (g5 lanes.length) (k+2) ⟨nb,ls,pz,ws⟩,
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c2 M pairs lanes w) /\
    j3 c.nb avM_fn lanes (k+2) c.pz c.ws /\
    g8 (b2 M) (d2 M) target c.nb c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=l4 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=v5 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  have hge32:∀ l < lanes.length,32<=a6 pz l :=
   (t4 lanes.length pz hinv.1).mp (v7 hL_ok hnd hwf hinv htr hle)
  let m60:=2^pairs.length - 1
  let gd:=g5 lanes.length
  rcases hpor with ⟨s',⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
           ⟨hnb,s',⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩
  . have htl_tr:=l4 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=l5 (i3 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
      (cws.map E.tt).Nodup->(∀ w ∈ cws,c2 M pairs lanes w) ->
      (cws.map E.tt).toFinset=insert z rest ->
      (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
      ⟨cls,cpz,cws⟩ ∈ p5 m60 chkT chkS cls cpz cws:=by
     intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
     unfold p5;cases chkT
     . simp only [Bool.false_eq_true,↓reduceIte]
       cases chkS
       . simp
       . have hd:=z7 hp hnc hwfc (hfc ▸ i3 htl_tr) hle' (hS rfl)
         simp [hd,m60]
     . have h0:=t5 hp hnc hwfc (hfc ▸ i3 htl_tr) hle' (hT rfl)
       simp [h0,m60]
    have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have hb_mem:b_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
    obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
    have hwab:wa≠wb:=fun he=>hab_tt (congrArg E.tt he)
    have go:∀ {d:Bool} {a b:E} {l0 l1 post:List E},
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map E.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ b2 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,c2 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->a9 d cws=m60) ->
      ∃ c ∈ j2 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c2 M pairs lanes w) /\
        j3 nb avM_fn lanes (k+2) c.pz c.ws /\
        g8 (b2 M) (d2 M) target nb c.ls zs' (c.ws.map E.tt).toFinset:=by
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
     have hwf_a:c2 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:c2 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,c2 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:j6 M z ws=true :=
      F4 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:q6 ls a.tt b.tt z=true:=Fk ls a.tt b.tt z hpor_ab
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
     have hwf_nw:c2 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact Gb hwf_a hwf_b
      . subst hz_eq;exact Lj hwf_a hwf_b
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
     have hli:=Ax (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,c2 M pairs lanes w) /\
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
     have hstep_inv':j3 nb avM_fn lanes (k+2) cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=v7 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [t4 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(t4 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hac_bl:=l6 hwf_a;have hbc_bl:=l6 hwf_b
      have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
      have h31_all:∀ j < lanes.length,31<=a6 pz0 j:=by
       intro j hj
       have hrel:a6 pz0 j+a6 nw.c j=a6 pz j+a6 (a.c&&&b.c) j:=(hli.2.2 j hj).2
       have h32:=hge32 j hj
       have hzc1:a6 nw.c j<=1:=((l6 hwf_nw).2 j hj).1
       omega
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcpz_eq <;> rw [hcpz_eq] at h32c
      . exact h32c
      . have hsb:=h5 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsb.2 l hl] at h32c;omega
      . have hsa:=h5 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
      . have hsa:=h5 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        have hsab:=h5 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
         rw [hsa.2 j hj];have:=h31_all j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsab.2 l hl,hsa.2 l hl] at h32c;omega
     have hcut:a9 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (a9 d l0)) (a9 d l1)) (a9 d post)=a9 d r:=by
      simp [r,G0,Nat.or_assoc]
     have hmem_one:⟨z,cpz,cws⟩ ∈ j7 M m60 gd d (k+3) ws.length ls pz ws a b (d0 d a) (d0 d b)
       (Nat.lor (Nat.lor 0 (a9 d l0)) (a9 d l1)) (j9 (l0.reverse++[]) l1.reverse post) post isOr:=by
      have hr_of:j9 (l0.reverse++[]) l1.reverse post=r:=by simp [j9,r,List.append_assoc]
      rw [hr_of]
      unfold j7
      have htt_eq:(if isOr=true then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       rw [hz_eq];cases isOr <;> rfl
      have hpor':q6 ls a.tt b.tt z=true:=hpor_b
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
      have hbz_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a9 d l0)) (a9 d l1)) (a9 d post))
        (if d=true then
         Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else
         Nat.land (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
           (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        d0 d nw|||a9 d r:=by
       rw [hbase_cut,d8,Nat.or_comm];cases d <;> cases isOr <;> rfl
      simp only [List.mem_append,hnw_eq,hbz_eq]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq <;> subst hcws_eq hcpz_eq
      . left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (d0 d nw|||a9 d r) m60=true:=by simpa [Nat.beq_eq,i5] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc
         (fun h=>Bool.noConfusion h)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d0 d nw|||a9 d r) (d0 d b)) m60=true:=by
         rw [Nat.beq_eq];rw [i5,i5] at hcut
         rw [d8,Nat.or_assoc,Nat.or_comm (a9 d r) (d0 d b)];exact hcut
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d0 d nw|||a9 d r) (d0 d a)) m60=true:=by
         rw [Nat.beq_eq];rw [i5,i5] at hcut
         rw [d8,Nat.or_assoc,Nat.or_comm (a9 d r) (d0 d a)];exact hcut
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
     have hmem_out:⟨z,cpz,cws⟩ ∈ j2 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ j2 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Bj l0 [] 0 l1 post ⟨z,cpz,cws⟩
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
    unfold i0;simp only [K0]
    cases hnb:nb
    . simp only [Bool.false_eq_true,↓reduceIte]
      have hcut_m:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,c2 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->a9 false cws=m60 :=
       fun _ _ hwfc hfc=>F2 hp hwfc (hfc ▸ (hnb ▸ htl_tr))
      obtain ⟨l0,l1,post,hws | hws⟩:=B1 hwa_in hwb_in hwab
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (y3 M wa.tt wb.tt ▸ hz) (by tauto) hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
    . simp only [↓reduceIte]
      split_ifs with htight hcut0
      . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
        have hcut_child:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,c2 M pairs lanes w) ->
          (cws.map E.tt).toFinset=insert z rest->a9 false cws=m60:=by
         intro cws hnc hwfc hfc
         have hwr:ws.length<=rest.card+2:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
          have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
          have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have hclen:cws.length=k+3:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr];omega
         exact t5 hp hnc hwfc (hfc ▸ i3 htl_tr) hle' hclen
        obtain ⟨l0,l1,post,hws | hws⟩:=B1 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (y3 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . exfalso
        have h0:=t5 hp hnd hwf (i3 htr) hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      . obtain ⟨l0,l1,post,hws | hws⟩:=B1 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair
           (fun _ _ hwfc hfc=>t6 hp hwfc (hfc ▸ i3 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (y3 M wa.tt wb.tt ▸ hz) (by tauto)
           (fun _ _ hwfc hfc=>t6 hp hwfc (hfc ▸ i3 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
  . subst hnb
    have htl_tr:=l4 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=l5 (i3 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
    have hz_props:=Finset.mem_filter.mp hz
    have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
    have hws_le:ws.length<=k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
     have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
    have hfr:j6 M z ws=true :=
     F4 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
    have hpor_u:r7 ls a.tt z=true:=El ls a.tt z (by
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
    have hwf_a:c2 M pairs lanes a:=hwf a ha_in
    have hwf_r:∀ w ∈ r,c2 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
    let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
    have hwf_nw:c2 M pairs lanes nw:=by
     subst hzeq
     exact Gc (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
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
    have hli:=Ba (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
    have hwfc:∀ w ∈ cws,c2 M pairs lanes w:=by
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
    have hcpz_gd:cpz&&&gd=gd:=v7 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
    have hpz0_gd:(pz - a.c)&&&gd=gd:=by
     rw [t4 lanes.length (pz - a.c) hpz0_lt]
     intro l hl
     have h32c:=(t4 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
     cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
     . exact h32c
     . have hac_bl:=l6 hwf_a
       have hsa:=h5 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
        (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
       rw [hsa.2 l hl] at h32c;omega
    have hcut0:a9 false cws=m60:=F2 hp hwfc (hfc ▸ htl_tr)
    have hbase_cut0:Nat.lor (Nat.lor 0 (a9 false l0)) (a9 false post)=a9 false r:=by
     simp [r,G0]
    have hun:⟨z,cpz,cws⟩ ∈ q9 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (a9 false l0)) r post:=by
     unfold q9
     have hpor':r7 ls a.tt (Nat.xor M a.tt)=true:=by simpa [u8,← hzeq] using hpor_u
     have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
     have hfr':j6 M (Nat.xor M a.tt) ws=true:=by simpa [u8,← hzeq] using hfr
     simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
     have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩:E)=nw:=by
      simp [nw,hzeq]
     have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (a9 false l0)) (a9 false post)) (Nat.land a.hi a.s1)=d0 false nw|||a9 false r:=by
      rw [hbase_cut0,d8,Nat.or_comm];rfl
     rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
     cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
     . left
       have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
       have hcut_b:Nat.beq (d0 false nw|||a9 false r) m60=true:=by simpa [Nat.beq_eq,i5] using hcut0
       simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     . right
       have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
       have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
       have hcut_b:Nat.beq (Nat.lor (d0 false nw|||a9 false r) a.s0) m60=true:=by
        rw [Nat.beq_eq];rw [i5,i5] at hcut0;simp only [d0] at hcut0
        change (nw.s0|||a9 false r)|||a.s0=m60
        rw [Nat.or_assoc,Nat.or_comm (a9 false r) a.s0];exact hcut0
       simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
    have hmem_un:⟨z,cpz,cws⟩ ∈ q5 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
     have htmp:⟨z,cpz,cws⟩ ∈ q5 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
      apply Cf l0 [] 0 post ⟨z,cpz,cws⟩
      simpa [r] using hun
     rwa [← hws] at htmp
    unfold i0;simp only [K0,↓reduceIte]
    have hne_cap:Nat.beq ws.length (k+4)=false:=by
     cases hb:Nat.beq ws.length (k+4)
     . rfl
     . have:=Nat.beq_eq.mp hb;omega
    simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
    exact ⟨⟨false,z,cpz,cws⟩,List.mem_append_right _ (List.mem_map.mpr ⟨⟨z,cpz,cws⟩,hmem_un,rfl⟩),
     zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem Bz {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e1 (b2 p.1) (d2 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,c2 M pairs lanes w) ->
   j3 nb avM_fn lanes k pz ws ->
   g8 (b2 M) (d2 M) target nb ls zs (ws.map E.tt).toFinset ->
   zs.length<=k ->
   H M target (M^^^target) (2^pairs.length - 1) (g5 lanes.length) nb k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=v5 hnd hpor
  cases nb <;> simp [H,u4,G4,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . exact E4 hnd (l4 hpor) hle
   . exact F0 hnd (i3 (l4 hpor)) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . exact Bo hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (l4 hpor) hle
    . exact F1 hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (i3 (l4 hpor)) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    have hst:=H0 M target (M^^^target) (2^pairs.length - 1) (g5 lanes.length) k ⟨nb,ls,pz,ws⟩
    rw [hst,Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [G4,hg]
    . right;rw [List.any_eq_true]
      obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Dh hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c,hc,ih c.nb c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
end NB1Kernel
section CircP
def d7:ℕ:=36
def d3:ℕ:=68719476735
def e4:ℕ:=17440233698
lemma Dw:d3=2^d7 - 1:=by decide +kernel
lemma m9 (r:ℕ):d3.testBit r=decide (r < d7):=by
 rw [Dw,Nat.testBit_two_pow_sub_one]
def H1:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Rd (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def m1:List (List Bool):=H1.map Rd
def G:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def C3 (M:ℕ):Finset ℕ:=(G.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def u7 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (f3 pairs w.tt)&&Nat.beq w.hi (g1 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (i7 w.tt lanes)&&Nat.beq w.b (i8 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def v2 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=f3 pairs w
 let hi:=g1 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=i7 w lanes
 let b:=i8 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def j5:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then j5 xs acc else j5 xs (x::acc)
lemma G3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:u7 M pairs lanes w=true):c2 M pairs lanes w:=by
 unfold u7 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e7,d8,u8] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Bl w.tt lanes
 . rw [hb];exact Bm w.tt lanes
def g3 (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def c3 (E:List (List Bool)) (i:ℕ):ℕ:=m3 (E.map fun w=>w.getD i false)
theorem Ck (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem k4 (E:List (List Bool)) (i r:ℕ) :
  (c3 E i).testBit r=(E.getD r []).getD i false:=by
 rw [c3,A7,Ck]
theorem B0 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem A9 {E:List (List Bool)} {r:ℕ} (h:E.length<=r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Cm {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (g3 w g).getD i false=w.getD i false:=by
 simp only [g3,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Cl {w:List Bool} {g:Gate} :
  (g3 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [g3,List.getD_eq_getElem?_getD]
theorem G1 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>g3 w g)).getD r []=if r < E.length then g3 (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem B4 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):c3 (E.map (fun w=>g3 w g)) i=c3 E i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [k4,k4,G1]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Cm (by rw [hl _ (B0 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [A9 (Nat.le_of_not_lt h)]
theorem Di {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L<=i):c3 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [k4,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (B0 h)];exact hi)
 . rw [A9 (Nat.le_of_not_lt h)];rfl
theorem En {E:List (List Bool)} (hN:E.length=d7) (i r:ℕ) (hr:d7<=r) :
  (c3 E i).testBit r=false:=by
 rw [k4,A9 (by omega)];rfl
lemma G9 {x:ℕ} (hx:∀ r,d7<=r->x.testBit r=false):x&&&d3=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,m9]
 by_cases h:r < d7 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma H3 {x:ℕ} (hx:∀ r,d7<=r->x.testBit r=false):x|||d3=d3:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,m9]
 by_cases h:r < d7 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def B5 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem l8 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d7) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < d7->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (d7<=r->z.testBit r=false)) :
  c3 (E.map (fun w=>g3 w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [k4,G1]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Cl (w:=E.getD r []) (g:=g)
   rw [hl _ (B0 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def w8 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>g3 w g)) E
theorem Dp (gs:List Gate) :
  ∀ E,w8 gs E=E.map (fun w=>gs.foldl g3 w):=by
 induction gs with
 | nil=>intro E;simp [w8]
 | cons g gs ih=>intro E;show w8 gs (E.map (fun w=>g3 w g))=_;rw [ih,List.map_map];rfl
lemma On:m1.length=d7:=by decide +kernel
lemma J9:∀ w ∈ m1,w.length=12:=by decide +kernel
lemma A3:e4≠0/\e4≠d3/\e4&&&d3=e4:=by decide +kernel
lemma Es:(List.range 12).all (fun i =>
  let x:=c3 m1 i
  Nat.beq x 0||Nat.beq x d3||(G.map (fun u=>Nat.land u d3)).contains x)=true:=by decide +kernel
lemma Er:m3 (H1.map (fun p=>(17440233698:ℕ).testBit (6*p.1.val+p.2.val)))=e4:=by decide +kernel
def m8 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Bw (i j w k:Nat) :
  (m8 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [m8]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m8,if_pos h] using h
   . simp only [m8,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m8,if_pos h] using h.symm
   . simp only [m8,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold m8
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def e6:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>m8 i j (e6 xs w)
def A5:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (A5 xs)
theorem v6 (xs:List (Nat×Nat)) (w k:Nat) :
  (e6 xs w).testBit k=w.testBit (A5 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Bw i j _ k).trans (ih _)
theorem Bu (xs:List (Nat×Nat)):Function.Injective (e6 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(A5 xs).surjective k
 simpa only [v6] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Bt (xs:List (Nat×Nat)) (a b:Nat) :
  e6 xs (a&&&b)=e6 xs a&&&e6 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v6,Nat.testBit_land]
theorem Ca (xs:List (Nat×Nat)) (a b:Nat) :
  e6 xs (a|||b)=e6 xs a|||e6 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v6,Nat.testBit_lor]
theorem Bv (xs:List (Nat×Nat)) (a b:Nat) :
  e6 xs (a^^^b)=e6 xs a^^^e6 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v6,Nat.testBit_xor]
theorem Bn (xs:List (Nat×Nat)):e6 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [v6]
def e9 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def u3:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::u3 xs (am/2) else u3 xs (am/2)
def B (am:ℕ):List ℕ:=u3 G am
theorem Ds {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):e9 M A ⊆ e9 M A':=by
 intro x hx
 simp only [e9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem F9 (L:List ℕ):∀ (am a:ℕ),a ∈ u3 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [u3] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [u3] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
def d6 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def U (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=k6 M target (List.range d7)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (j5 raw []).map (v2 pairs lanes)
def l7 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ):Bool :=
 let pairs:=k6 M target (List.range d7)
 Nat.beq (Nat.land M d3) M &&
 Nat.beq target (Nat.land e4 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g5 lanes.length) &&
 Nat.beq binit (k5 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e4 p.1) 0&&!Nat.beq (Nat.land e4 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K)) &&
 decide (inpw.map E.tt).Nodup &&
 inpw.all (u7 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def X (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=k6 M target (List.range d7)
 Nat.beq (Nat.land M d3) M &&
 Nat.beq target (Nat.land e4 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g5 lanes.length) &&
 Nat.beq binit (k5 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e4 p.1) 0&&!Nat.beq (Nat.land e4 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
theorem Cb (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ) :
  l7 M target ngoal m60 guard binit K lanes inpw A =
   (X M target ngoal m60 guard binit K lanes &&
   decide (inpw.map E.tt).Nodup &&
   inpw.all (u7 M (k6 M target (List.range d7)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem F8:∀ (xs acc:List ℕ) (y:ℕ),y ∈ j5 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [j5]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [j5,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [j5,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Cd:∀ (xs acc:List ℕ),acc.Nodup->(j5 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [j5];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [j5,if_pos hc];exact ih acc h
  . rw [j5,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Oo (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(v2 pairs lanes w).tt=w:=rfl
theorem Do (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (v2 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Oo]
theorem G5 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (U M target lanes A).map E.tt =
   j5 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Do _ _ _
theorem Dk {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  u7 M pairs lanes (v2 pairs lanes y)=true:=by
 have e:u7 M pairs lanes (v2 pairs lanes y) =
   (Nat.beq (Nat.land y M) y&&!Nat.beq y 0&&!Nat.beq y M &&
   Nat.beq (f3 pairs y) (f3 pairs y)&&Nat.beq (g1 pairs y) (g1 pairs y) &&
   Nat.beq (Nat.xor (f3 pairs y) (g1 pairs y)) (Nat.xor (f3 pairs y) (g1 pairs y)) &&
   Nat.beq (Nat.land (f3 pairs y) (Nat.xor (f3 pairs y) (g1 pairs y)))
    (Nat.land (f3 pairs y) (Nat.xor (f3 pairs y) (g1 pairs y))) &&
   Nat.beq (i7 y lanes) (i7 y lanes)&&Nat.beq (i8 y lanes) (i8 y lanes) &&
   Nat.beq (Nat.lor (i7 y lanes) (i8 y lanes))
    (Nat.lor (i7 y lanes) (i8 y lanes))):=rfl
 rw [e,hy,h0,h1]
 simp [Nat.beq_refl]
theorem G2 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ U M target lanes A) :
  ∃ x ∈ A,w=v2 (k6 M target (List.range d7)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [U,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(F8 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem A4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:X M target ngoal m60 guard binit K lanes=true) :
  l7 M target ngoal m60 guard binit K lanes (U M target lanes A) A=true:=by
 rw [Cb,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [G5];exact Cd _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=G2 hw
   exact Dk (by rw [e7,e7,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((U M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [G5]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (F8 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=G2 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem F {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=Du ha hl
theorem a2 {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem a3 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem b4 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=a2 (a2 h)
theorem b5 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=a3 (a2 h)
theorem b7 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=a2 (a3 h)
theorem b6 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=a3 (a3 h)
def y5 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
def Y (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (e6 xs M) M' &&
 Nat.beq (e6 xs (Nat.land e4 M)) (Nat.land e4 M') &&
 let x6:=(y5 M A).map (e6 xs)
 let L2:=y5 M' A'
 x6.all (fun x=>L2.contains x)&&L2.all (fun x=>x6.contains x)
theorem As {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ y5 M A<->x ∈ e9 M A:=by
 simp only [y5,e9,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',e7]
 have hne:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (Nat.beq_eq.mp hb) h
 simp only [hne]
theorem Az {l inpw:List E}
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
def i6 (g:Gate):Bool :=
 match g.op with
 | .not=>true
 | _=>false
theorem Ay (C:Circuit) :
  PEqualNP.NotBracket.notCount C=(C.gates.filter i6).length:=by
 unfold PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 rcases g with ⟨op,ins⟩
 cases op <;> rfl
theorem Ci {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d7) (av:Finset ℕ) (hinv:∀ i,e0 d3 av (c3 E i))
  (g:Gate) (hg:B5 g) :
  ∃ z,(e0 d3 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ b2 d3 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ d2 d3 a)) /\
   c3 (E.map (fun w=>g3 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=En hN
 have hmk:∀ r,d7<=r->d3.testBit r=false:=fun r hr=>by rw [m9];simp;omega
 have hmk':∀ r,r < d7->d3.testBit r=true:=fun r hr=>by rw [m9];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d3,Or.inl (Or.inr (Or.inl rfl)),l8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),l8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨d3,Or.inl (Or.inr (Or.inl rfl)),l8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c3 E i,Or.inl (hinv i),l8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [k4,GateOp.eval],hi i r⟩
  . refine ⟨c3 E i,Or.inl (hinv i),l8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [k4,GateOp.eval],hi i r⟩
  . refine ⟨d3^^^c3 E i,?_,l8 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d3^^^c3 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d3^^^c3 E i=d3
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,c3 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,k4,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c3 E i&&&c3 E j,?_,l8 hl hN _ _ ?_⟩
    . by_cases hz0:c3 E i&&&c3 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c3 E i&&&c3 E j=d3
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,G9 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,G9 (hi i)];exact hinv i
            . by_cases he:c3 E i=c3 E j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [k4,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨c3 E i|||c3 E j,?_,l8 hl hN _ _ ?_⟩
    . by_cases hz0:c3 E i|||c3 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c3 E i|||c3 E j=d3
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,H3 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,H3 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:c3 E i=c3 E j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [k4,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨d3^^^c3 E i,?_,l8 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d3^^^c3 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d3^^^c3 E i=d3
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,c3 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,k4,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
theorem Dq (gs:List Gate) (hg:∀ g ∈ gs,B5 g)
  (ht0:e4≠0) (ht1:e4≠d3) :
  ∀ (nb:Bool) (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),
   (gs.filter i6).length<=(if nb then 1 else 0) ->
   (∀ w ∈ E,w.length=L)->E.length=d7 ->
   (∀ i,e0 d3 av (c3 E i))->∀ o,c3 (w8 gs E) o=e4 ->
   e1 (b2 d3) (d2 d3) e4 nb gs.length av:=by
 induction gs with
 | nil =>
  intro nb L E av _ _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro nb L E av hnot hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Ci hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>g3 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [g3,hl w0 hw0]
  have hN':(E.map (fun w=>g3 w g)).length=d7:=by simp [hN]
  have hnot_tail:(gs.filter i6).length<=(if nb then 1 else 0):=by
   have hfc:((g::gs).filter i6).length =
     (if i6 g then 1 else 0)+(gs.filter i6).length:=by
    cases h:i6 g <;> simp [h,Nat.add_comm]
   omega
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hgnot,a,ha,hz⟩
  . have hinv':∀ i,e0 d3 av (c3 (E.map (fun w=>g3 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [B4 hl g hi];exact hinv i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ av hnot_tail hl' hN' hinv' o ho)
  . have hinv':∀ i,e0 d3 (insert z av) (c3 (E.map (fun w=>g3 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [B4 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ (insert z av) hnot_tail hl' hN' hinv' o ho⟩)
  . have hfc:((g::gs).filter i6).length=1+(gs.filter i6).length:=by
     have hng:i6 g=true:=by simp [i6,hgnot]
     simp [hng,Nat.add_comm]
    have hnb_true:nb=true:=by
     cases nb
     . simp only [Bool.false_eq_true,↓reduceIte] at hnot;omega
     . rfl
    subst hnb_true
    have hnot0:(gs.filter i6).length<=0:=by
     simp only [↓reduceIte] at hnot;omega
    have hinv':∀ i,e0 d3 (insert z av) (c3 (E.map (fun w=>g3 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [B4 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨rfl,a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) false (L+1) _ (insert z av) hnot0 hl' hN' hinv' o ho⟩)
theorem Bb (xs:List (Nat×Nat)) (m g:Nat) (nb:Bool) (k:Nat) (s:Finset Nat) :
  e1 (b2 m) (d2 m) g nb k s ->
  e1 (b2 (e6 xs m)) (d2 (e6 xs m))
   (e6 xs g) nb k (s.image (e6 xs)):=by
 let f:=e6 xs
 have fi:Function.Injective f:=Bu xs
 have z0:f 0=0:=Bn xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Bt xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Ca xs a b)))
    . simpa only [Finset.image_insert] using ih nb _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hnb,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Bv xs m a)
    . simpa only [Finset.image_insert] using ih false _ next
def y0 (M:ℕ) (k:ℕ):Prop :=
 ¬ e1 (b2 M) (d2 M) (e4&&&M) true k (C3 M)
def J (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ e1 (b2 M) (d2 M) (e4&&&M) true k (e9 M A)
theorem a4 {M k:ℕ} (h:J M G k):y0 M k:=h
theorem D6 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':J M A' k):J M A k :=
 fun hb=>h' (x8 hb (Ds h))
theorem a8 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':J M A' k):J M A k :=
 D6 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem a5 (am:ℕ) {M k:ℕ} (h:y0 M k):J M (B am) k :=
 D6 (F9 G am) h
def N (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ e9 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ g8 (b2 M) (d2 M) (e4&&&M) true 0 zs S
theorem q7 {M K:ℕ} {A:List ℕ} (h:N M A K []) :
  J M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Bs hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem g0 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:N M A' K req) (h2:N M A K (w::req)):N M A K req:=by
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
   simp only [e9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
theorem E9 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:l7 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,J p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (fun l=>d6 M req l&&V m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (T l),l⟩:O))).all
   (fun s=>!H M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  N M A K req:=by
 unfold l7 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e7,u8,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=k6 M target (List.range d7)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=F6 M target (List.range d7)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e1 (b2 p.1) (d2 p.1) (target&&&p.1) true (p.2 - 1) (e9 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e4&&&p.1:=by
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
 have hwf_l:∀ w ∈ l,c2 M pairs lanes w:=fun w hw =>
  G3 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [e9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':g8 (b2 M) (d2 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=l4 hpor'
 have htr_u:=i3 htr'
 have hcard_l:l.length<=K+1:=by
  have:=l5 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=E3 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=G6 hwf_l (by omega)
 have hsub_bi:=h5 lanes.length (k5 K lanes) (T l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:j3 true (fun M'=>e9 M' A) lanes K (binit - T l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,e9 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - T l)&&&guard=guard:=by
  rw [hguard]
  exact v7 (avM_fn:=fun M'=>e9 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=t6 hpairs hwf_l htr_u
    rw [hl,r3] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d7,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d7
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m9] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d7,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d7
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
         rw [Nat.testBit_land,m9] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,k6,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:V m60 guard binit K l=true:=by
  unfold V
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e7]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact t6 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact t5 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact z7 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:d6 M req l=true:=by
  simp only [d6,List.all_eq_true,e7,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d6 M req l&&V m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=Bz (avM_fn:=fun M'=>e9 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - T l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨true,0,Nat.sub binit (T l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
 change !H M target ngoal m60 guard true K 0 (binit - T l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
def y4:List E->ℕ->List E
 | [],_=>[]
 | w::ws,m=>if m % 2==1 then w::y4 ws (m/2) else y4 ws (m/2)
theorem G7 {α:Type} {l1 l2:List α} {p:α->Bool}
  (heq:l1=l2) (h:l2.all p=true):l1.all p=true:=heq ▸ h
def a7 (M:ℕ) (req:List ℕ):List E->List (List E)
 | []=>[[]]
 | w::ws =>
  let rest:=a7 M req ws
  if req.any (fun r=>Nat.land r M==w.tt) then
   rest.map (w::·)
  else
   rest++rest.map (w::·)
theorem Be {M:ℕ} {req:List ℕ} {I l:List E}
  (hsub:List.Sublist l I) (hnd:(I.map E.tt).Nodup)
  (hreq:∀ r ∈ req,Nat.land r M ∈ I.map E.tt->Nat.land r M ∈ l.map E.tt) :
  l ∈ a7 M req I:=by
 induction hsub with
 | slnil=>simp [a7]
 | @cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hfalse:req.any (fun r=>Nat.land r M==w.tt)=false:=by
   rw [List.any_eq_false]
   intro r hr hbeq
   have heq:Nat.land r M=w.tt:=beq_iff_eq.mp hbeq
   have hmem:w.tt ∈ l.map E.tt:=heq ▸ hreq r hr (by rw [heq];exact List.mem_cons_self)
   exact hnd.1 ((hsub'.map E.tt).subset hmem)
  simp only [a7,hfalse,Bool.false_eq_true,↓reduceIte]
  exact List.mem_append_left _ (ih hnd.2 (fun r hr hws=>hreq r hr (List.mem_cons_of_mem _ hws)))
 | @cons_cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hih:l ∈ a7 M req ws:=ih hnd.2 (fun r hr hws=>by
   have hne:Nat.land r M≠w.tt:=fun h=>hnd.1 (h ▸ hws)
   have hmem:=hreq r hr (List.mem_cons_of_mem _ hws)
   simp only [List.map_cons,List.mem_cons] at hmem
   exact hmem.resolve_left hne)
  simp only [a7]
  split
  . exact List.mem_map_of_mem hih
  . exact List.mem_append_right _ (List.mem_map_of_mem hih)
theorem e5 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:X M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,J p.1 A (p.2 - 1))
  (hRoots:(((a7 M req (U M target lanes A)).filter
   (fun l=>d6 M req l&&V m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (T l),l⟩:O))).all
   (fun s=>!H M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  N M A K req:=by
 have hchkA:=A4 (A:=A) hchk
 apply E9 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((U M target lanes A).map E.tt).Nodup:=by
  unfold l7 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hreq':∀ r ∈ req,Nat.land r M ∈ (U M target lanes A).map E.tt->Nat.land r M ∈ l.map E.tt:=by
  simp only [d6,List.all_eq_true,List.contains_iff_mem] at hreq
  exact fun r hr _=>hreq r hr
 have hmem:l ∈ a7 M req (U M target lanes A):=Be hsub hnd hreq'
 rw [List.all_eq_true] at hRoots
 exact hRoots _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hmem,(Bool.and_eq_true _ _).mpr ⟨hreq,hok⟩⟩))
theorem b8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:X M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,J p.1 A (p.2 - 1))
  (hRoots:(((a7 M [] (U M target lanes A)).filter
   (V m60 guard binit K)).map
   (fun l=>(⟨true,0,Nat.sub binit (T l),l⟩:O))).all
   (fun s=>!H M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  J M A K:=by
 refine q7 (e5 (req:=[]) hchk hL ?_)
 simpa [d6] using hRoots
theorem b3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:X M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,J p.1 A (p.2 - 1))
  (hOne:(let inpw:=U M target lanes A
       if V m60 guard binit K inpw then
        !H M target ngoal m60 guard true K 0 (Nat.sub binit (T inpw)) inpw
       else true)=true) :
  N M A K A:=by
 have hchkA:=A4 (A:=A) hchk
 apply E9 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((U M target lanes A).map E.tt).Nodup:=by
  unfold l7 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ U M target lanes A,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold l7 at hchkA
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA
  exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map E.tt:=by
  simp only [d6,List.all_eq_true,List.contains_iff_mem] at hreq
  exact hreq
 have hcov:∀ w ∈ U M target lanes A,w.tt ∈ l.map E.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw)
  exact heq ▸ hreq' r hr
 have hleq:l=U M target lanes A:=Az hsub hnd hcov
 subst hleq
 simpa [hok] using hOne
theorem An {M target ngoal m60 guard binit k:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:X M target ngoal m60 guard binit (k+3) lanes=true)
  (hL:∀ p ∈ lanes,J p.1 A (p.2 - 1))
  (h1:!g9 target (U M target lanes A)=true)
  (h2:(i0 M m60 guard (k+2) ⟨true,0,Nat.sub binit (T (U M target lanes A)),U M target lanes A⟩).all
   (fun s=>!H M target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  N M A (k+3) A:=by
 apply b3 hchk hL
 dsimp only
 split_ifs
 . exact Dd M target ngoal m60 guard k _ h1 h2
 . rfl
theorem Df (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hM:e6 xs M=M')
  (hT:e6 xs (e4&&&M)=e4&&&M')
  (hA:(e9 M A).image (e6 xs)=e9 M' A')
  (h:J M' A' k):J M A k:=by
 intro hb
 have hb':=Bb xs M (e4&&&M) true k (e9 M A) hb
 rw [hM,hT,hA] at hb'
 exact h hb'
theorem Z (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hchk:Y xs M M' A A'=true)
  (h:J M' A' k):J M A k:=by
 unfold Y at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e7,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12,h21⟩:=hchk
 apply Df xs hM hT ?_ h
 ext y
 simp only [Finset.mem_image,← As]
 constructor
 . rintro ⟨x,hx,rfl⟩
   exact h12 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
 . intro hy
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (h21 y hy)
   exact ⟨x,hx,rfl⟩
theorem Cc {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:l7 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,J p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>d6 M req l&&V m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ g8 (b2 M) (d2 M) target true 0 zs (l.map E.tt).toFinset) :
  N M A K req:=by
 unfold l7 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e7,u8,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=k6 M target (List.range d7)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=F6 M target (List.range d7)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e1 (b2 p.1) (d2 p.1) (target&&&p.1) true (p.2 - 1) (e9 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e4&&&p.1:=by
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
 have hwf_l:∀ w ∈ l,c2 M pairs lanes w:=fun w hw=>G3 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [e9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':g8 (b2 M) (d2 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=l4 hpor'
 have htr_u:=i3 htr'
 have hcard_l:l.length<=K+1:=by
  have:=l5 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=E3 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=G6 hwf_l (by omega)
 have hsub_bi:=h5 lanes.length (k5 K lanes) (T l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:j3 true (fun M'=>e9 M' A) lanes K (binit - T l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,e9 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - T l)&&&guard=guard:=by
  rw [hguard]
  exact v7 (avM_fn:=fun M'=>e9 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=t6 hpairs hwf_l htr_u
    rw [hl,r3] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d7,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d7
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m9] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d7,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d7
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
         rw [Nat.testBit_land,m9] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,k6,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:V m60 guard binit K l=true:=by
  unfold V
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e7]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact t6 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact t5 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact z7 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:d6 M req l=true:=by
  simp only [d6,List.all_eq_true,e7,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d6 M req l&&V m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
end CircPNB
abbrev Ad:List (ℕ×ℕ):=[]
abbrev iF:List E:=U 28679 20482 Ad G
abbrev iR (k:ℕ) (s:O):Bool:=!H 28679 20482 8197 0x1ff 0 s.nb k s.ls s.pz s.ws
abbrev b9:List O:=((a7 28679 [] iF).filter (V 0x1ff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (T l),l⟩)
abbrev x6:List (ℕ×ℕ):=[(28679,4)]
abbrev iG:List E:=U 1863687 282626 x6 (B 4094)
abbrev iS (k:ℕ) (s:O):Bool:=!H 1863687 282626 1581061 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev e8:List O:=((a7 1863687 [] iG).filter (V 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev Ae:List (ℕ×ℕ):=[(143395,4)]
abbrev iH:List E:=U 9318435 8654882 Ae (B 4094)
abbrev iT (k:ℕ) (s:O):Bool:=!H 9318435 8654882 663553 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev jD:List O:=((a7 9318435 [] iH).filter (V 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev Af:List (ℕ×ℕ):=[]
abbrev iI:List E:=U 29120 20672 Af G
abbrev iU (k:ℕ) (s:O):Bool:=!H 29120 20672 8448 0xff 0 s.nb k s.ls s.pz s.ws
abbrev jE:List O:=((a7 29120 [] iI).filter (V 0xff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (T l),l⟩)
abbrev Ag:List (ℕ×ℕ):=[(9175075,4)]
abbrev iJ:List E:=U 596377635 58982434 Ag G
abbrev iV (k:ℕ) (s:O):Bool:=!H 596377635 58982434 537395201 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev jF:List O:=((a7 596377635 [] iJ).filter (V 0x3ffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev Ah:List (ℕ×ℕ):=[(587345955,7),(9318435,7),(596377635,6)]
abbrev iK:List E:=U 596520995 58986530 Ah (B 4094)
abbrev iW (k:ℕ) (s:O):Bool:=!H 596520995 58986530 537534465 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev jG:List O:=((a7 596520995 [] iK).filter (V 0x7ffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (T l),l⟩)
abbrev V1:List (ℕ×ℕ):=[(637536640,4)]
abbrev bG:List E:=U 637692288 100681856 V1 (B 4073)
abbrev dG (k:ℕ) (s:O):Bool:=!H 637692288 100681856 537010432 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev fG:List O:=((a7 637692288 [] bG).filter (V 0xfffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (T l),l⟩)
abbrev V2:List (ℕ×ℕ):=[(647495680,4)]
abbrev bH:List E:=U 647651328 109068288 V2 (B 2039)
abbrev dH (k:ℕ) (s:O):Bool:=!H 647651328 109068288 538583040 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev fH:List O:=((a7 647651328 [] bH).filter (V 0xfffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (T l),l⟩)
abbrev V3:List (ℕ×ℕ):=[(51118083,4)]
abbrev bI:List E:=U 119275527 117702658 V3 (B 4079)
abbrev dI (k:ℕ) (s:O):Bool:=!H 119275527 117702658 1572869 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev fI:List O:=((a7 119275527 [] bI).filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev V4:List (ℕ×ℕ):=[(58240,4)]
abbrev bJ:List E:=U 62400 53440 V4 G
abbrev dJ (k:ℕ) (s:O):Bool:=!H 62400 53440 8960 0x7fff 32 s.nb k s.ls s.pz s.ws
abbrev fJ:List O:=((a7 62400 [] bJ).filter (V 0x7fff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev V5:List (ℕ×ℕ):=[(647495718,7),(630456357,7),(596377635,6),(119275527,6),(654311463,5),(664535040,5)]
abbrev bK:List E:=U 664535079 126091298 V5 (B 4079)
abbrev dK (k:ℕ) (s:O):Bool:=!H 664535079 126091298 538443781 0x7ffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev fK:List O:=((a7 664535079 [] bK).filter (V 0x7ffffffff 34905131040 38177220705 8)).map (fun l=>⟨true,0,Nat.sub 38177220705 (T l),l⟩)
abbrev V6:List (ℕ×ℕ):=[(28679,4)]
abbrev bL:List E:=U 29127 20674 V6 G
abbrev dL (k:ℕ) (s:O):Bool:=!H 29127 20674 8453 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev fL:List O:=((a7 29127 [] bL).filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev V7:List (ℕ×ℕ):=[(587345955,6),(9318435,6)]
abbrev bM:List E:=U 596520995 58986530 V7 (B 4091)
abbrev dM (k:ℕ) (s:O):Bool:=!H 596520995 58986530 537534465 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev fM:List O:=((a7 596520995 [] bM).filter (V 0x7ffffffff 2080 2145 7)).map (fun l=>⟨true,0,Nat.sub 2145 (T l),l⟩)
abbrev V8:List (ℕ×ℕ):=[(28679,4)]
abbrev bN:List E:=U 1863687 282626 V8 G
abbrev dN (k:ℕ) (s:O):Bool:=!H 1863687 282626 1581061 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev fN:List O:=((a7 1863687 [] bN).filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev Q7:List (ℕ×ℕ):=[(10117158,8)]
abbrev La:List E:=U 664694823 126111778 Q7 (B 3323)
abbrev Oe (k:ℕ) (s:O):Bool:=!H 664694823 126111778 538583045 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Re:List O:=((a7 664694823 [] La).filter (fun l=>d6 664694823 [] l&&V 0x7fffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev Q8:List (ℕ×ℕ):=[(664535079,9)]
abbrev Lb:List E:=U 664694823 126111778 Q8 (B 3311)
abbrev Of (k:ℕ) (s:O):Bool:=!H 664694823 126111778 538583045 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Rf:List O:=((a7 664694823 [258048] Lb).filter (fun l=>d6 664694823 [258048] l&&V 0x7fffffffffffffff 32 32 9 l)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev Q9:List (ℕ×ℕ):=[(664535079,8),(10117158,7),(637689894,7),(630456357,6),(1863687,6),(647495718,6),(9850917,6),(647651328,6)]
abbrev Lc:List E:=U 664694823 126111778 Q9 (B 3327)
abbrev Og (k:ℕ) (s:O):Bool:=!H 664694823 126111778 538583045 0x7fffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev Rg:List O:=((a7 664694823 [1056964608,258048] Lc).filter (fun l=>d6 664694823 [1056964608,258048] l&&V 0x7fffffffffffffff 142971416741920 156374987057313 9 l)).map (fun l=>⟨true,0,Nat.sub 156374987057313 (T l),l⟩)
abbrev V9:List (ℕ×ℕ):=[(637534246,4)]
abbrev bO:List E:=U 637536678 100665506 V9 (B 4077)
abbrev dO (k:ℕ) (s:O):Bool:=!H 637536678 100665506 536871172 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev fO:List O:=((a7 637536678 [] bO).filter (V 0x3ffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (T l),l⟩)
abbrev W0:List (ℕ×ℕ):=[(9175075,4)]
abbrev bP:List E:=U 9177315 8653026 W0 (B 4094)
abbrev dP (k:ℕ) (s:O):Bool:=!H 9177315 8653026 524289 0x3fff 32 s.nb k s.ls s.pz s.ws
abbrev fP:List O:=((a7 9177315 [] bP).filter (V 0x3fff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev W1:List (ℕ×ℕ):=[(143395,4)]
abbrev bQ:List E:=U 145635 6370 W1 G
abbrev dQ (k:ℕ) (s:O):Bool:=!H 145635 6370 139265 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev fQ:List O:=((a7 145635 [] bQ).filter (V 0x3ffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev W2:List (ℕ×ℕ):=[(153957,6),(29127,6),(145635,5),(158080,4),(155686,4)]
abbrev bR:List E:=U 162279 22754 W2 G
abbrev dR (k:ℕ) (s:O):Bool:=!H 162279 22754 139525 0x7ffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev fR:List O:=((a7 162279 [] bR).filter (V 0x7ffffffff 545392672 579475488 6)).map (fun l=>⟨true,0,Nat.sub 579475488 (T l),l⟩)
abbrev W3:List (ℕ×ℕ):=[(620759397,6),(637536678,5)]
abbrev bS:List E:=U 654313959 117442786 W3 G
abbrev dS (k:ℕ) (s:O):Bool:=!H 654313959 117442786 536871173 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev fS:List O:=((a7 654313959 [] bS).filter (V 0xffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (T l),l⟩)
abbrev W4:List (ℕ×ℕ):=[(12483,4)]
abbrev bT:List E:=U 79059 4290 W4 G
abbrev dT (k:ℕ) (s:O):Bool:=!H 79059 4290 74769 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev fT:List O:=((a7 79059 [] bT).filter (V 0xfffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev W5:List (ℕ×ℕ):=[(1835463,5)]
abbrev bU:List E:=U 119275975 117702850 W5 G
abbrev dU (k:ℕ) (s:O):Bool:=!H 119275975 117702850 1573125 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev fU:List O:=((a7 119275975 [] bU).filter (V 0x7ffffffff 32 32 5)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev W6:List (ℕ×ℕ):=[(654313959,7),(664537536,7),(647498112,6),(630456357,6),(596377635,6),(119275975,6),(1835463,5),(620759397,6),(647495718,6)]
abbrev bV:List E:=U 664537575 126093538 W6 G
abbrev dV (k:ℕ) (s:O):Bool:=!H 664537575 126093538 538444037 0xfffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev fV:List O:=((a7 664537575 [] bV).filter (V 0xfffffffffffffff 9150170671482912 9722125057927265 8)).map (fun l=>⟨true,0,Nat.sub 9722125057927265 (T l),l⟩)
abbrev W7:List (ℕ×ℕ):=[(153957,6)]
abbrev bW:List E:=U 9853285 8673376 W7 (B 4094)
abbrev dW (k:ℕ) (s:O):Bool:=!H 9853285 8673376 1179909 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev fW:List O:=((a7 9853285 [] bW).filter (V 0x7ffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev W8:List (ℕ×ℕ):=[(9318435,6),(9850917,6),(10117158,6),(1863687,6)]
abbrev bX:List E:=U 10383399 8671266 W8 G
abbrev dX (k:ℕ) (s:O):Bool:=!H 10383399 8671266 1712133 0xfffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev fX:List O:=((a7 10383399 [] bX).filter (V 0xfffffffff 8521760 8788065 7)).map (fun l=>⟨true,0,Nat.sub 8788065 (T l),l⟩)
abbrev W9:List (ℕ×ℕ):=[(10119552,6)]
abbrev bY:List E:=U 10385856 8673472 W9 G
abbrev dY (k:ℕ) (s:O):Bool:=!H 10385856 8673472 1712384 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev fY:List O:=((a7 10385856 [] bY).filter (V 0x7ffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev X0:List (ℕ×ℕ):=[(647653760,8),(664694784,7),(664537536,7),(654473664,7),(10385856,7)]
abbrev bZ:List E:=U 664697280 126113984 X0 G
abbrev dZ (k:ℕ) (s:O):Bool:=!H 664697280 126113984 538583296 0xfffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev fZ:List O:=((a7 664697280 [] bZ).filter (V 0xfffffffffffffff 545392672 562436192 8)).map (fun l=>⟨true,0,Nat.sub 562436192 (T l),l⟩)
abbrev X1:List (ℕ×ℕ):=[(10383399,8),(162279,7),(9320675,7),(10385856,7),(153957,6),(10119552,6),(29127,6)]
abbrev cA:List E:=U 10385895 8673506 X1 G
abbrev eA (k:ℕ) (s:O):Bool:=!H 10385895 8673506 1712389 0x7fffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev gA:List O:=((a7 10385895 [] cA).filter (V 0x7fffffffffffffff 2233928386592 2373548644448 8)).map (fun l=>⟨true,0,Nat.sub 2373548644448 (T l),l⟩)
abbrev X2:List (ℕ×ℕ):=[(654473664,7),(117469639,7),(587348195,7),(654313959,7),(637692326,7),(162279,7),(153957,6),(29127,6),(587345955,6),(637689894,6),(637692288,6),(620759397,6)]
abbrev cB:List E:=U 654473703 117463266 X2 G
abbrev eB (k:ℕ) (s:O):Bool:=!H 654473703 117463266 537010437 0xfffffffffffffff 2398662340505216616480 s.nb k s.ls s.pz s.ws
abbrev gB:List O:=((a7 654473703 [] cB).filter (V 0xfffffffffffffff 2398662340505216616480 2548578736785701869665 8)).map (fun l=>⟨true,0,Nat.sub 2548578736785701869665 (T l),l⟩)
abbrev X3:List (ℕ×ℕ):=[(9850917,6),(153957,6),(9853248,5)]
abbrev cC:List E:=U 9853285 8673376 X3 (B 4031)
abbrev eC (k:ℕ) (s:O):Bool:=!H 9853285 8673376 1179909 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev gC:List O:=((a7 9853285 [] cC).filter (V 0x7ffffffff 133152 137248 6)).map (fun l=>⟨true,0,Nat.sub 137248 (T l),l⟩)
abbrev R0:List (ℕ×ℕ):=[(637692288,8)]
abbrev Ld:List E:=U 664697319 126114018 R0 (B 4073)
abbrev Oh (k:ℕ) (s:O):Bool:=!H 664697319 126114018 538583301 0xffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Rh:List O:=((a7 664697319 [] Ld).filter (fun l=>d6 664697319 [] l&&V 0xffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev R1:List (ℕ×ℕ):=[(664694823,10)]
abbrev Le:List E:=U 664697319 126114018 R1 (B 4075)
abbrev Oi (k:ℕ) (s:O):Bool:=!H 664697319 126114018 538583301 0xffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ri:List O:=((a7 664697319 [4032] Le).filter (fun l=>d6 664697319 [4032] l&&V 0xffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev R2:List (ℕ×ℕ):=[(637536678,8)]
abbrev Lf:List E:=U 664697319 126114018 R2 (B 4076)
abbrev Oj (k:ℕ) (s:O):Bool:=!H 664697319 126114018 538583301 0xffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Rj:List O:=((a7 664697319 [258048] Lf).filter (fun l=>d6 664697319 [258048] l&&V 0xffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev R3:List (ℕ×ℕ):=[(637536678,8)]
abbrev Lg:List E:=U 664697319 126114018 R3 (B 4077)
abbrev Ok (k:ℕ) (s:O):Bool:=!H 664697319 126114018 538583301 0xffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Rk:List O:=((a7 664697319 [63,258048] Lg).filter (fun l=>d6 664697319 [63,258048] l&&V 0xffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev R4:List (ℕ×ℕ):=[(664535079,9)]
abbrev Lh:List E:=U 664697319 126114018 R4 (B 4079)
abbrev Ol (k:ℕ) (s:O):Bool:=!H 664697319 126114018 538583301 0xffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Rl:List O:=((a7 664697319 [4032,258048] Lh).filter (fun l=>d6 664697319 [4032,258048] l&&V 0xffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev R5:List (ℕ×ℕ):=[(664535079,9)]
abbrev Li:List E:=U 664697319 126114018 R5 (B 2039)
abbrev Om (k:ℕ) (s:O):Bool:=!H 664697319 126114018 538583301 0xffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Rm:List O:=((a7 664697319 [1056964608] Li).filter (fun l=>d6 664697319 [1056964608] l&&V 0xffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev J3:List (ℕ×ℕ):=[(664694823,10)]
abbrev Fx:List E:=U 664697319 126114018 J3 (B 2043)
abbrev Gm (k:ℕ) (s:O):Bool:=!H 664697319 126114018 538583301 0xffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hr:List O:=((a7 664697319 [16515072,1056964608] Fx).filter (fun l=>d6 664697319 [16515072,1056964608] l&&V 0xffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev J4:List (ℕ×ℕ):=[(664535079,9),(153957,7),(587204835,6),(647498112,7),(637692326,7)]
abbrev Fy:List E:=U 664697319 126114018 J4 (B 2047)
abbrev Gn (k:ℕ) (s:O):Bool:=!H 664697319 126114018 538583301 0xffffffffffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Hs:List O:=((a7 664697319 [258048,16515072,1056964608] Fy).filter (fun l=>d6 664697319 [258048,16515072,1056964608] l&&V 0xffffffffffffffffffffffff 545392672 596527329 10 l)).map (fun l=>⟨true,0,Nat.sub 596527329 (T l),l⟩)
abbrev J5:List (ℕ×ℕ):=[(664537575,9),(596520995,9),(9853285,7),(1863687,7),(637689894,7),(630607909,7)]
abbrev Fz:List E:=U 664697319 126114018 J5 (B 4094)
abbrev Go (k:ℕ) (s:O):Bool:=!H 664697319 126114018 538583301 0xffffffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Ht:List O:=((a7 664697319 [34905131040,1056964608] Fz).filter (fun l=>d6 664697319 [34905131040,1056964608] l&&V 0xffffffffffffffffffffffff 34905131040 38177486945 10 l)).map (fun l=>⟨true,0,Nat.sub 38177486945 (T l),l⟩)
abbrev J6:List (ℕ×ℕ):=[(664697280,9),(10385895,9),(596520995,9),(1864128,6),(654473703,9),(664537575,9),(9853285,7),(29127,6)]
abbrev Ga:List E:=U 664697319 126114018 J6 (B 4031)
abbrev Gp (k:ℕ) (s:O):Bool:=!H 664697319 126114018 538583301 0xffffffffffffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev Hu:List O:=((a7 664697319 [63,34905131040,1056964608] Ga).filter (fun l=>d6 664697319 [63,34905131040,1056964608] l&&V 0xffffffffffffffffffffffff 142971416741920 160770852788321 10 l)).map (fun l=>⟨true,0,Nat.sub 160770852788321 (T l),l⟩)
abbrev J7:List (ℕ×ℕ):=[(647653760,8),(10385895,9),(647651366,8),(664537575,9),(654473703,9),(9320675,7),(153957,6),(664697280,9),(10119552,6),(29127,6),(10117158,6),(1863687,6),(637692288,6),(647498112,6)]
abbrev H6:List E:=U 664697319 126114018 J7 G
abbrev l9 (k:ℕ) (s:O):Bool:=!H 664697319 126114018 538583301 0xffffffffffffffffffffffff 9824920946709367261104160 s.nb k s.ls s.pz s.ws
abbrev K2:List O:=((a7 664697319 [1090785345,63,34905131040,1056964608] H6).filter (fun l=>d6 664697319 [1090785345,63,34905131040,1056964608] l&&V 0xffffffffffffffffffffffff 9824920946709367261104160 11053036065034842904340578 10 l)).map (fun l=>⟨true,0,Nat.sub 11053036065034842904340578 (T l),l⟩)
abbrev m0:List O:=[445,381,509,443,379,507,439,375,503,447,383,511].map (fun m=>let l:=y4 H6 m;⟨true,0,Nat.sub 11053036065034842904340578 (T l),l⟩)
abbrev X4:List (ℕ×ℕ):=[]
abbrev cD:List E:=U 20401172499 17179873282 X4 (B 4094)
abbrev eD (k:ℕ) (s:O):Bool:=!H 20401172499 17179873282 3221299217 0x3ffff 0 s.nb k s.ls s.pz s.ws
abbrev gD:List O:=((a7 20401172499 [] cD).filter (V 0x3ffff 0 0 5)).map (fun l=>⟨true,0,Nat.sub 0 (T l),l⟩)
abbrev X5:List (ℕ×ℕ):=[(22548665664,7),(20401173696,7),(23622411648,6)]
abbrev cE:List E:=U 24696157632 17179889856 X5 (B 4063)
abbrev eE (k:ℕ) (s:O):Bool:=!H 24696157632 17179889856 7516267776 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev gE:List O:=((a7 24696157632 [] cE).filter (V 0x7ffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (T l),l⟩)
abbrev X6:List (ℕ×ℕ):=[(9318435,7)]
abbrev cF:List E:=U 13578291 8654882 X6 (B 4094)
abbrev eF (k:ℕ) (s:O):Bool:=!H 13578291 8654882 4923409 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev gF:List O:=((a7 13578291 [] cF).filter (V 0x7ffffffff 32 32 7)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev S0:List (ℕ×ℕ):=[(22548665664,7),(20401173696,7),(23622411648,6)]
abbrev Uu:List E:=U 24696157632 17179889856 S0 (B 3071)
abbrev Wg (k:ℕ) (s:O):Bool:=!H 24696157632 17179889856 7516267776 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev Xs:List O:=((a7 24696157632 [] Uu).filter (V 0x7ffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (T l),l⟩)
abbrev S1:List (ℕ×ℕ):=[(57358,4)]
abbrev Uv:List E:=U 32212377630 17179918338 S1 (B 3326)
abbrev Wh (k:ℕ) (s:O):Bool:=!H 32212377630 17179918338 15032459292 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Xt:List O:=((a7 32212377630 [] Uv).filter (V 0xffffffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (T l),l⟩)
abbrev S2:List (ℕ×ℕ):=[(637534246,4)]
abbrev Uw:List E:=U 637689894 100679714 S2 (B 3838)
abbrev Wi (k:ℕ) (s:O):Bool:=!H 637689894 100679714 537010180 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev Xu:List O:=((a7 637689894 [] Uw).filter (V 0xfffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (T l),l⟩)
abbrev S3:List (ℕ×ℕ):=[(117469632,6),(117469191,5)]
abbrev Ux:List E:=U 117469639 117461186 S3 (B 3311)
abbrev Wj (k:ℕ) (s:O):Bool:=!H 117469639 117461186 8453 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Xv:List O:=((a7 117469639 [] Ux).filter (V 0xffffffff 2080 2209 7)).map (fun l=>⟨true,0,Nat.sub 2209 (T l),l⟩)
abbrev H7:List (ℕ×ℕ):=[(637689894,8)]
abbrev Fo:List E:=U 654473703 117463266 H7 (B 3838)
abbrev Gd (k:ℕ) (s:O):Bool:=!H 654473703 117463266 537010437 0xfffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hi:List O:=((a7 654473703 [] Fo).filter (fun l=>d6 654473703 [] l&&V 0xfffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev H8:List (ℕ×ℕ):=[(637692288,7),(117469639,8),(637689894,7),(620759397,7)]
abbrev Fp:List E:=U 654473703 117463266 H8 (B 3823)
abbrev Ge (k:ℕ) (s:O):Bool:=!H 654473703 117463266 537010437 0xfffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Hj:List O:=((a7 654473703 [63] Fp).filter (fun l=>d6 654473703 [63] l&&V 0xfffffffffffffff 8521760 9054306 9 l)).map (fun l=>⟨true,0,Nat.sub 9054306 (T l),l⟩)
abbrev H9:List (ℕ×ℕ):=[(637692288,7),(637689894,7),(153957,6),(29127,6),(117469632,6),(620910949,7),(620759397,6)]
abbrev Fq:List E:=U 654473703 117463266 H9 (B 3839)
abbrev Gf (k:ℕ) (s:O):Bool:=!H 654473703 117463266 537010437 0xfffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev Hk:List O:=((a7 654473703 [1056964608,63] Fq).filter (fun l=>d6 654473703 [1056964608,63] l&&V 0xfffffffffffffff 2233928386592 2442285430946 9 l)).map (fun l=>⟨true,0,Nat.sub 2442285430946 (T l),l⟩)
abbrev S4:List (ℕ×ℕ):=[(29127,6),(79059,5)]
abbrev Uy:List E:=U 95703 20674 S4 G
abbrev Wk (k:ℕ) (s:O):Bool:=!H 95703 20674 75029 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Xw:List O:=((a7 95703 [] Uy).filter (V 0x7ffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (T l),l⟩)
abbrev S5:List (ℕ×ℕ):=[(654473703,10),(41439879206,8),(41439881600,8),(7516221895,7),(39728601445,7),(40349206885,7)]
abbrev Uz:List E:=U 42530404839 117463266 S5 (B 3327)
abbrev Wl (k:ℕ) (s:O):Bool:=!H 42530404839 117463266 42412941573 0xfffffffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Xx:List O:=((a7 42530404839 [] Uz).filter (V 0xfffffffffffffffffffffffff 34905131040 38177482912 10)).map (fun l=>⟨true,0,Nat.sub 38177482912 (T l),l⟩)
abbrev S6:List (ℕ×ℕ):=[(119275527,6)]
abbrev Va:List E:=U 119275975 117702850 S6 (B 3311)
abbrev Wm (k:ℕ) (s:O):Bool:=!H 119275975 117702850 1573125 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Xy:List O:=((a7 119275975 [] Va).filter (V 0x7ffffffff 32 33 7)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev S7:List (ℕ×ℕ):=[(664535079,9),(119275975,8),(647498112,7),(630456357,7),(620759397,7),(647495718,7)]
abbrev Vb:List E:=U 664537575 126093538 S7 (B 3311)
abbrev Wn (k:ℕ) (s:O):Bool:=!H 664537575 126093538 538444037 0xfffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Xz:List O:=((a7 664537575 [] Vb).filter (V 0xfffffffffffffff 34905131040 38177487009 10)).map (fun l=>⟨true,0,Nat.sub 38177487009 (T l),l⟩)
abbrev S8:List (ℕ×ℕ):=[]
abbrev Vc:List E:=U 55848419328 17188274176 S8 (B 3319)
abbrev Wo (k:ℕ) (s:O):Bool:=!H 55848419328 17188274176 38660145152 0x3ffff 0 s.nb k s.ls s.pz s.ws
abbrev Ya:List O:=((a7 55848419328 [] Vc).filter (V 0x3ffff 0 0 7)).map (fun l=>⟨true,0,Nat.sub 0 (T l),l⟩)
abbrev S9:List (ℕ×ℕ):=[(10117158,6)]
abbrev Vd:List E:=U 14377014 8405026 S9 (B 4094)
abbrev Wp (k:ℕ) (s:O):Bool:=!H 14377014 8405026 5971988 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Yb:List O:=((a7 14377014 [] Vd).filter (V 0xffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev T0:List (ℕ×ℕ):=[(56720621568,8),(23997276160,7),(55848419328,8),(647651328,7)]
abbrev Ve:List E:=U 58902405120 17288937472 T0 (B 3319)
abbrev Wq (k:ℕ) (s:O):Bool:=!H 58902405120 17288937472 41613467648 0x7fffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Yc:List O:=((a7 58902405120 [] Ve).filter (V 0x7fffffffffffff 8521760 9316578 10)).map (fun l=>⟨true,0,Nat.sub 9316578 (T l),l⟩)
abbrev T1:List (ℕ×ℕ):=[(29120,4)]
abbrev Vf:List E:=U 1864128 282816 T1 (B 4093)
abbrev Wr (k:ℕ) (s:O):Bool:=!H 1864128 282816 1581312 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev Yd:List O:=((a7 1864128 [] Vf).filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev T2:List (ℕ×ℕ):=[(29127,7),(1863687,6),(1864128,6)]
abbrev Vg:List E:=U 1864135 282818 T2 (B 3323)
abbrev Ws (k:ℕ) (s:O):Bool:=!H 1864135 282818 1581317 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev Ye:List O:=((a7 1864135 [] Vg).filter (V 0xfffffffff 133152 141473 8)).map (fun l=>⟨true,0,Nat.sub 141473 (T l),l⟩)
abbrev T3:List (ℕ×ℕ):=[(11182122,7),(10117158,7),(11714560,4),(57358,4),(180268,4)]
abbrev Vh:List E:=U 12247086 8437794 T3 (B 4091)
abbrev Wt (k:ℕ) (s:O):Bool:=!H 12247086 8437794 3809292 0x7ffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Yf:List O:=((a7 12247086 [] Vh).filter (V 0x7ffffffff 545392672 596523040 7)).map (fun l=>⟨true,0,Nat.sub 596523040 (T l),l⟩)
abbrev T4:List (ℕ×ℕ):=[(637689894,7),(587345955,7),(151589,4),(28679,4),(620757029,4)]
abbrev Vi:List E:=U 654471207 117461026 T4 (B 4094)
abbrev Wu (k:ℕ) (s:O):Bool:=!H 654471207 117461026 537010181 0x7ffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Yg:List O:=((a7 654471207 [] Vi).filter (V 0x7ffffffff 545392672 596523040 7)).map (fun l=>⟨true,0,Nat.sub 596523040 (T l),l⟩)
abbrev T5:List (ℕ×ℕ):=[(20406075411,6)]
abbrev Vj:List E:=U 24702091287 17180131330 T5 (B 4094)
abbrev Wv (k:ℕ) (s:O):Bool:=!H 24702091287 17180131330 7521959957 0x7ffffff 32 s.nb k s.ls s.pz s.ws
abbrev Yh:List O:=((a7 24702091287 [] Vj).filter (V 0x7ffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev T6:List (ℕ×ℕ):=[(23622410262,6),(20401172499,6),(28679,4)]
abbrev Vk:List E:=U 24696156183 17179889666 T6 (B 4094)
abbrev Ww (k:ℕ) (s:O):Bool:=!H 24696156183 17179889666 7516266517 0xffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev Yi:List O:=((a7 24696156183 [] Vk).filter (V 0xffffffff 133152 141344 6)).map (fun l=>⟨true,0,Nat.sub 141344 (T l),l⟩)
abbrev I2:List (ℕ×ℕ):=[(55848419328,8)]
abbrev Fr:List E:=U 57996435510 17188274210 I2 (B 3295)
abbrev Gg (k:ℕ) (s:O):Bool:=!H 57996435510 17188274210 40808161300 0x7fffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hl:List O:=((a7 57996435510 [] Fr).filter (fun l=>d6 57996435510 [] l&&V 0x7fffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev I3:List (ℕ×ℕ):=[(55848419328,8)]
abbrev Fs:List E:=U 57996435510 17188274210 I3 (B 3319)
abbrev Gh (k:ℕ) (s:O):Bool:=!H 57996435510 17188274210 40808161300 0x7fffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hm:List O:=((a7 57996435510 [67645734912] Fs).filter (fun l=>d6 57996435510 [67645734912] l&&V 0x7fffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev I5:List (ℕ×ℕ):=[(10117158,7),(55834787892,6),(23622410262,6),(23628177430,7),(55848419380,7),(55848419328,6)]
abbrev Ft:List E:=U 57996435510 17188274210 I5 (B 3327)
abbrev Gi (k:ℕ) (s:O):Bool:=!H 57996435510 17188274210 40808161300 0x7fffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Hn:List O:=((a7 57996435510 [16515072,67645734912] Ft).filter (fun l=>d6 57996435510 [16515072,67645734912] l&&V 0x7fffffffffffff 34905131040 38160447714 9 l)).map (fun l=>⟨true,0,Nat.sub 38160447714 (T l),l⟩)
abbrev T7:List (ℕ×ℕ):=[(22548664320,4),(28679,4)]
abbrev Vl:List E:=U 24696156183 17179889666 T7 G
abbrev Wx (k:ℕ) (s:O):Bool:=!H 24696156183 17179889666 7516266517 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Yj:List O:=((a7 24696156183 [] Vl).filter (V 0xffffffff 2080 2145 5)).map (fun l=>⟨true,0,Nat.sub 2145 (T l),l⟩)
abbrev T8:List (ℕ×ℕ):=[(7516221895,7),(95703,7),(20401095891,6),(22548665664,6),(24696156183,6),(23622411670,6),(20401173696,6),(28679,4)]
abbrev Vm:List E:=U 24696157655 17179889858 T8 G
abbrev Wy (k:ℕ) (s:O):Bool:=!H 24696157655 17179889858 7516267797 0xfffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev Yk:List O:=((a7 24696157655 [] Vm).filter (V 0xfffffffffffffff 142971416741920 160703223310433 8)).map (fun l=>⟨true,0,Nat.sub 160703223310433 (T l),l⟩)
abbrev I7:List (ℕ×ℕ):=[(664535079,9)]
abbrev Fu:List E:=U 59992965175 17305960482 I7 (B 3311)
abbrev Gj (k:ℕ) (s:O):Bool:=!H 59992965175 17305960482 42687004693 0xffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ho:List O:=((a7 59992965175 [] Fu).filter (fun l=>d6 59992965175 [] l&&V 0xffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev J0:List (ℕ×ℕ):=[(56720621568,8)]
abbrev Fv:List E:=U 59992965175 17305960482 J0 (B 3319)
abbrev Gk (k:ℕ) (s:O):Bool:=!H 59992965175 17305960482 42687004693 0xffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hp:List O:=((a7 59992965175 [1056964608] Fv).filter (fun l=>d6 59992965175 [1056964608] l&&V 0xffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev J1:List (ℕ×ℕ):=[(56706990132,8)]
abbrev Fw:List E:=U 59992965175 17305960482 J1 (B 3295)
abbrev Gl (k:ℕ) (s:O):Bool:=!H 59992965175 17305960482 42687004693 0xffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hq:List O:=((a7 59992965175 [16515072,1056964608] Fw).filter (fun l=>d6 59992965175 [16515072,1056964608] l&&V 0xffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev J2:List (ℕ×ℕ):=[(664535079,8),(57811402805,9),(58902183990,9),(630456357,6),(56706990132,6),(647495718,6),(23991418902,6),(56720621568,6),(22906404864,6)]
abbrev H5:List E:=U 59992965175 17305960482 J2 (B 3327)
abbrev w6 (k:ℕ) (s:O):Bool:=!H 59992965175 17305960482 42687004693 0xffffffffffffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev K1:List O:=((a7 59992965175 [67645734912,16515072,1056964608] H5).filter (fun l=>d6 59992965175 [67645734912,16515072,1056964608] l&&V 0xffffffffffffffffffffffff 9150170671482912 10293942005405794 10 l)).map (fun l=>⟨true,0,Nat.sub 10293942005405794 (T l),l⟩)
abbrev w7:List O:=[254,255].map (fun m=>let l:=y4 H5 m;⟨true,0,Nat.sub 10293942005405794 (T l),l⟩)
abbrev K4:List (ℕ×ℕ):=[(53700201600,7),(664535079,9),(52613352561,7)]
abbrev Ix:List E:=U 68719476735 17440233698 K4 (B 2015)
abbrev K5:List (ℕ×ℕ):=[(664697319,11)]
abbrev Iy:List E:=U 68719476735 17440233698 K5 (B 2031)
abbrev K6:List (ℕ×ℕ):=[(664697319,11)]
abbrev Iz:List E:=U 68719476735 17440233698 K6 (B 2039)
abbrev K7:List (ℕ×ℕ):=[(732871403,11)]
abbrev Ja:List E:=U 68719476735 17440233698 K7 (B 2043)
abbrev K8:List (ℕ×ℕ):=[(664697319,11)]
abbrev Jb:List E:=U 68719476735 17440233698 K8 (B 2045)
abbrev K9:List (ℕ×ℕ):=[(664697319,11)]
abbrev Jc:List E:=U 68719476735 17440233698 K9 (B 2046)
abbrev L3:List (ℕ×ℕ):=[(664697319,11)]
abbrev Jd:List E:=U 68719476735 17440233698 L3 (B 2047)
abbrev L5:List (ℕ×ℕ):=[(24696157632,9)]
abbrev Je:List E:=U 68719476735 17440233698 L5 (B 3039)
abbrev L7:List (ℕ×ℕ):=[(54525952050,7),(22906404864,7),(956305017,8)]
abbrev Jf:List E:=U 68719476735 17440233698 L7 (B 3055)
abbrev M0:List (ℕ×ℕ):=[(52626395136,7),(53700201600,7),(22906404864,7),(664697319,11)]
abbrev Jg:List E:=U 68719476735 17440233698 M0 (B 3063)
abbrev M1:List (ℕ×ℕ):=[(24696157632,9)]
abbrev Jh:List E:=U 68719476735 17440233698 M1 (B 3067)
abbrev M2:List (ℕ×ℕ):=[(24696157632,9)]
abbrev Ji:List E:=U 68719476735 17440233698 M2 (B 3069)
abbrev M3:List (ℕ×ℕ):=[(23991418902,7),(52626194481,7),(855846963,8)]
abbrev Jj:List E:=U 68719476735 17440233698 M3 (B 3070)
abbrev M4:List (ℕ×ℕ):=[(24696157632,9)]
abbrev Jk:List E:=U 68719476735 17440233698 M4 (B 3071)
abbrev M5:List (ℕ×ℕ):=[(65446871040,8),(46892497643,11),(64424755260,8),(32212379520,8)]
abbrev Jl:List E:=U 68719476735 17440233698 M5 (B 3295)
abbrev M6:List (ℕ×ℕ):=[(664537575,11)]
abbrev Jm:List E:=U 68719476735 17440233698 M6 (B 3311)
abbrev M7:List (ℕ×ℕ):=[(58902405120,11)]
abbrev Jn:List E:=U 68719476735 17440233698 M7 (B 3319)
abbrev M8:List (ℕ×ℕ):=[(721599211,10),(1864135,9),(170601,7),(732868651,10),(12249984,8)]
abbrev Jo:List E:=U 68719476735 17440233698 M8 (B 3323)
abbrev M9:List (ℕ×ℕ):=[(64424759040,8),(65431146240,8),(32212379520,8),(771943296,8)]
abbrev Jp:List E:=U 68719476735 17440233698 M9 (B 3325)
abbrev N0:List (ℕ×ℕ):=[(771940398,8),(64424755260,8),(65431142460,8),(32212377630,8)]
abbrev Jq:List E:=U 68719476735 17440233698 N0 (B 3326)
abbrev N1:List (ℕ×ℕ):=[(732868651,10),(721599211,10),(62292471424,10),(64356089915,11),(57811402805,9),(24696157655,9)]
abbrev B8:List E:=U 68719476735 17440233698 N1 (B 3327)
abbrev d1:List O:=i0 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 12 ⟨true,0,Nat.sub 39267743971 (T B8),B8⟩
abbrev g6:List O:=((d1.drop 2).take 1).flatMap (i0 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 11)
abbrev g7:List O:=((d1.drop 7).take 1).flatMap (i0 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 11)
abbrev N2:List (ℕ×ℕ):=[(27269529600,7),(28353601536,7),(26843649600,7),(732871403,11)]
abbrev Jr:List E:=U 68719476735 17440233698 N2 (B 3551)
abbrev N3:List (ℕ×ℕ):=[(732871403,11)]
abbrev Js:List E:=U 68719476735 17440233698 N3 (B 3567)
abbrev N4:List (ℕ×ℕ):=[(732871403,11)]
abbrev Jt:List E:=U 68719476735 17440233698 N4 (B 3575)
abbrev N5:List (ℕ×ℕ):=[(732871403,11)]
abbrev Ju:List E:=U 68719476735 17440233698 N5 (B 3579)
abbrev N6:List (ℕ×ℕ):=[(732871403,11)]
abbrev Jv:List E:=U 68719476735 17440233698 N6 (B 3581)
abbrev N7:List (ℕ×ℕ):=[(732871403,11)]
abbrev Jw:List E:=U 68719476735 17440233698 N7 (B 3582)
abbrev N8:List (ℕ×ℕ):=[(732871403,11)]
abbrev Jx:List E:=U 68719476735 17440233698 N8 (B 3583)
abbrev N9:List (ℕ×ℕ):=[(24696157632,9)]
abbrev Jy:List E:=U 68719476735 17440233698 N9 (B 3807)
abbrev O0:List (ℕ×ℕ):=[(664697319,11)]
abbrev Jz:List E:=U 68719476735 17440233698 O0 (B 3823)
abbrev O1:List (ℕ×ℕ):=[(664697319,11)]
abbrev Ka:List E:=U 68719476735 17440233698 O1 (B 3831)
abbrev O2:List (ℕ×ℕ):=[(664697319,11)]
abbrev Kb:List E:=U 68719476735 17440233698 O2 (B 3835)
abbrev O3:List (ℕ×ℕ):=[(664697319,11)]
abbrev Kc:List E:=U 68719476735 17440233698 O3 (B 3837)
abbrev O4:List (ℕ×ℕ):=[(664697319,11)]
abbrev Kd:List E:=U 68719476735 17440233698 O4 (B 3838)
abbrev O5:List (ℕ×ℕ):=[(664697319,11)]
abbrev Ke:List E:=U 68719476735 17440233698 O5 (B 3839)
abbrev O6:List (ℕ×ℕ):=[(24696157632,9)]
abbrev Kf:List E:=U 68719476735 17440233698 O6 (B 3935)
abbrev O7:List (ℕ×ℕ):=[(732871403,11)]
abbrev Kg:List E:=U 68719476735 17440233698 O7 (B 3951)
abbrev O8:List (ℕ×ℕ):=[(732871403,11)]
abbrev Kh:List E:=U 68719476735 17440233698 O8 (B 3959)
abbrev O9:List (ℕ×ℕ):=[(664697319,11)]
abbrev Ki:List E:=U 68719476735 17440233698 O9 (B 3963)
abbrev P0:List (ℕ×ℕ):=[(664697319,11)]
abbrev Kj:List E:=U 68719476735 17440233698 P0 (B 3965)
abbrev P1:List (ℕ×ℕ):=[(732871403,11)]
abbrev Kk:List E:=U 68719476735 17440233698 P1 (B 3966)
abbrev P2:List (ℕ×ℕ):=[(664697319,11)]
abbrev Kl:List E:=U 68719476735 17440233698 P2 (B 3967)
abbrev P3:List (ℕ×ℕ):=[(24696157632,9)]
abbrev Km:List E:=U 68719476735 17440233698 P3 (B 3999)
abbrev P4:List (ℕ×ℕ):=[(664697319,11)]
abbrev Kn:List E:=U 68719476735 17440233698 P4 (B 4015)
abbrev P5:List (ℕ×ℕ):=[(732871403,11)]
abbrev Ko:List E:=U 68719476735 17440233698 P5 (B 4023)
abbrev P6:List (ℕ×ℕ):=[(664697319,11)]
abbrev Kp:List E:=U 68719476735 17440233698 P6 (B 4027)
abbrev P7:List (ℕ×ℕ):=[(732871403,11)]
abbrev Kq:List E:=U 68719476735 17440233698 P7 (B 4029)
abbrev P8:List (ℕ×ℕ):=[(664697319,11)]
abbrev Kr:List E:=U 68719476735 17440233698 P8 (B 4030)
abbrev P9:List (ℕ×ℕ):=[(732871403,11)]
abbrev Ks:List E:=U 68719476735 17440233698 P9 (B 4031)
abbrev Q0:List (ℕ×ℕ):=[(24696157632,9)]
abbrev Kt:List E:=U 68719476735 17440233698 Q0 (B 4063)
abbrev Q1:List (ℕ×ℕ):=[(732871403,11)]
abbrev Ku:List E:=U 68719476735 17440233698 Q1 (B 4079)
abbrev Q2:List (ℕ×ℕ):=[(732871403,11)]
abbrev Kv:List E:=U 68719476735 17440233698 Q2 (B 4087)
abbrev Q3:List (ℕ×ℕ):=[(732871403,11)]
abbrev Kw:List E:=U 68719476735 17440233698 Q3 (B 4091)
abbrev Q4:List (ℕ×ℕ):=[(732871403,11)]
abbrev Kx:List E:=U 68719476735 17440233698 Q4 (B 4093)
abbrev Q5:List (ℕ×ℕ):=[(732871403,11)]
abbrev Ky:List E:=U 68719476735 17440233698 Q5 (B 4094)
abbrev Q6:List (ℕ×ℕ):=[(664697319,11)]
abbrev Kz:List E:=U 68719476735 17440233698 Q6 (B 4095)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iL:X 28679 20482 8197 0x1ff 0 0 3 Ad=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iM:X 1863687 282626 1581061 0xfffff 32 34 6 x6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iN:X 9318435 8654882 663553 0xfffff 32 34 6 Ae=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iO:X 29120 20672 8448 0xff 0 0 3 Af=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iP:X 596377635 58982434 537395201 0x3ffff 32 33 5 Ag=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iQ:X 596520995 58986530 537534465 0x7ffffffff 133152 141409 8 Ah=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cG:X 637692288 100681856 537010432 0xfffff 32 35 7 V1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cH:X 647651328 109068288 538583040 0xfffff 32 35 7 V2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cI:X 119275527 117702658 1572869 0xfffff 32 33 5 V3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cJ:X 62400 53440 8960 0x7fff 32 32 4 V4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cK:X 664535079 126091298 538443781 0x7ffffffff 34905131040 38177220705 8 V5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cL:X 29127 20674 8453 0xfffff 32 33 5 V6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM:X 596520995 58986530 537534465 0x7ffffffff 2080 2145 7 V7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cN:X 1863687 282626 1581061 0xfffff 32 33 5 V8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uk:X 664694823 126111778 538583045 0x7fffffffffffffff 32 33 9 Q7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ul:X 664694823 126111778 538583045 0x7fffffffffffffff 32 32 9 Q8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Um:X 664694823 126111778 538583045 0x7fffffffffffffff 142971416741920 156374987057313 9 Q9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cO:X 637536678 100665506 536871172 0x3ffff 32 35 7 V9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cP:X 9177315 8653026 524289 0x3fff 32 33 5 W0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cQ:X 145635 6370 139265 0x3ffff 32 32 4 W1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cR:X 162279 22754 139525 0x7ffffffff 545392672 579475488 6 W2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cS:X 654313959 117442786 536871173 0xffffffff 2080 2144 6 W3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cT:X 79059 4290 74769 0xfffff 32 32 4 W4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cU:X 119275975 117702850 1573125 0x7ffffffff 32 32 5 W5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cV:X 664537575 126093538 538444037 0xfffffffffffffff 9150170671482912 9722125057927265 8 W6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cW:X 9853285 8673376 1179909 0x7ffffffff 32 32 6 W7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cX:X 10383399 8671266 1712133 0xfffffffff 8521760 8788065 7 W8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cY:X 10385856 8673472 1712384 0x7ffffffff 32 32 6 W9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cZ:X 664697280 126113984 538583296 0xfffffffffffffff 545392672 562436192 8 X0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dA:X 10385895 8673506 1712389 0x7fffffffffffffff 2233928386592 2373548644448 8 X1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dB:X 654473703 117463266 537010437 0xfffffffffffffff 2398662340505216616480 2548578736785701869665 8 X2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dC:X 9853285 8673376 1179909 0x7ffffffff 133152 137248 6 X3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un:X 664697319 126114018 538583301 0xffffffffffffffffffffffff 32 34 10 R0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uo:X 664697319 126114018 538583301 0xffffffffffffffffffffffff 32 32 10 R1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Up:X 664697319 126114018 538583301 0xffffffffffffffffffffffff 32 34 10 R2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uq:X 664697319 126114018 538583301 0xffffffffffffffffffffffff 32 34 10 R3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ur:X 664697319 126114018 538583301 0xffffffffffffffffffffffff 32 33 10 R4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Us:X 664697319 126114018 538583301 0xffffffffffffffffffffffff 32 33 10 R5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nz:X 664697319 126114018 538583301 0xffffffffffffffffffffffff 32 32 10 J3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oa:X 664697319 126114018 538583301 0xffffffffffffffffffffffff 545392672 596527329 10 J4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ob:X 664697319 126114018 538583301 0xffffffffffffffffffffffff 34905131040 38177486945 10 J5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oc:X 664697319 126114018 538583301 0xffffffffffffffffffffffff 142971416741920 160770852788321 10 J6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Od:X 664697319 126114018 538583301 0xffffffffffffffffffffffff 9824920946709367261104160 11053036065034842904340578 10 J7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dD:X 20401172499 17179873282 3221299217 0x3ffff 0 0 5 X4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dE:X 24696157632 17179889856 7516267776 0x7ffffffff 133152 141409 8 X5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dF:X 13578291 8654882 4923409 0x7ffffffff 32 32 7 X6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vn:X 24696157632 17179889856 7516267776 0x7ffffffff 133152 141409 8 S0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vo:X 32212377630 17179918338 15032459292 0xffffffff 32 35 7 S1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vp:X 637689894 100679714 537010180 0xfffff 32 35 7 S2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vq:X 117469639 117461186 8453 0xffffffff 2080 2209 7 S3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Np:X 654473703 117463266 537010437 0xfffffffffffffff 32 33 9 H7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nq:X 654473703 117463266 537010437 0xfffffffffffffff 8521760 9054306 9 H8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nr:X 654473703 117463266 537010437 0xfffffffffffffff 2233928386592 2442285430946 9 H9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vr:X 95703 20674 75029 0x7ffffffff 2080 2144 6 S4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vs:X 42530404839 117463266 42412941573 0xfffffffffffffffffffffffff 34905131040 38177482912 10 S5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vt:X 119275975 117702850 1573125 0x7ffffffff 32 33 7 S6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vu:X 664537575 126093538 538444037 0xfffffffffffffff 34905131040 38177487009 10 S7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vv:X 55848419328 17188274176 38660145152 0x3ffff 0 0 7 S8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vw:X 14377014 8405026 5971988 0xffffffff 32 32 6 S9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vx:X 58902405120 17288937472 41613467648 0x7fffffffffffff 8521760 9316578 10 T0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vy:X 1864128 282816 1581312 0xfffff 32 33 5 T1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vz:X 1864135 282818 1581317 0xfffffffff 133152 141473 8 T2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wa:X 12247086 8437794 3809292 0x7ffffffff 545392672 596523040 7 T3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wb:X 654471207 117461026 537010181 0x7ffffffff 545392672 596523040 7 T4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wc:X 24702091287 17180131330 7521959957 0x7ffffff 32 32 6 T5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wd:X 24696156183 17179889666 7516266517 0xffffffff 133152 141344 6 T6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ns:X 57996435510 17188274210 40808161300 0x7fffffffffffff 32 33 9 I2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nt:X 57996435510 17188274210 40808161300 0x7fffffffffffff 32 33 9 I3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nu:X 57996435510 17188274210 40808161300 0x7fffffffffffff 34905131040 38160447714 9 I5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma We:X 24696156183 17179889666 7516266517 0xffffffff 2080 2145 5 T7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wf:X 24696157655 17179889858 7516267797 0xfffffffffffffff 142971416741920 160703223310433 8 T8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nv:X 59992965175 17305960482 42687004693 0xffffffffffffffffffffffff 32 33 10 I7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nw:X 59992965175 17305960482 42687004693 0xffffffffffffffffffffffff 32 34 10 J0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nx:X 59992965175 17305960482 42687004693 0xffffffffffffffffffffffff 32 34 10 J1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ny:X 59992965175 17305960482 42687004693 0xffffffffffffffffffffffff 9150170671482912 10293942005405794 10 J2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lk:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 157990 13 K4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ll:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 K5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lm:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 K6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ln:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 K7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lo:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 K8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lp:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 K9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lq:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 L3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lr:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 L5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ls:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 154022 13 L7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lt:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9071014 13 M0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lu:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 M1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lv:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 M2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lw:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 154022 13 M3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lx:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 M4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ly:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9853093 13 M5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lz:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 M6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ma:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 M7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mb:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 630090019 13 M8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mc:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9853285 13 M9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Md:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9853285 13 N0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Me:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 39267743971 13 N1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mf:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9071014 13 N2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mg:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mh:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mi:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mj:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mk:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ml:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mm:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 N9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mn:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mo:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mp:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mq:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mr:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ms:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mt:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 O6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mu:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mv:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mw:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mx:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma My:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mz:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Na:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nb:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nc:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nd:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nf:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ng:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nh:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ni:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Q0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nj:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nk:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nl:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nm:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nn:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma No:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p6:(((Y [(0,2),(1,18),(2,19),(19,35),(19,20),(18,34),(0,31),(1,23),(2,22),(2,12),(1,13),(0,14),(2,11),(1,10),(0,7)] 53700201600 1863687 (B 4063) (B 4094)&&Y [(2,17),(2,14),(2,5),(1,12),(0,13)] 143395 28679 G G)&&(Y [(19,23),(23,29),(19,25),(18,24),(13,17),(1,5)] 587345955 9318435 (B 4094) (B 4094)&&Y [(12,14),(14,23),(13,19),(12,18),(5,0),(5,6),(1,7),(0,8)] 9175075 29120 G G))&&((Y [(24,18),(18,5),(12,17),(0,29),(18,23),(17,26),(12,20),(12,2),(5,1),(2,13),(1,25),(0,19)] 664535079 596520995 (B 2047) (B 4094)&&Y [(0,35),(1,34),(2,30),(11,6),(11,12),(10,13),(6,14),(2,18),(1,19),(2,5),(1,4),(0,20)] 52613352561 1863687 (B 4063) (B 4094))&&(Y [(13,14),(14,29),(13,26),(12,25),(7,6),(6,11)] 637536640 29120 G G&&Y [(13,14),(1,2),(14,29),(13,26),(12,25),(2,23),(1,20),(0,19)] 647495680 28679 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p7:(((Y [(5,2),(17,20),(14,23),(13,19),(5,26),(2,29),(1,25)] 10117158 647651328 (B 3323) (B 2039)&&Y [(0,1),(1,5),(1,12),(12,13),(0,17),(5,29),(17,26),(13,25),(12,20),(5,18),(0,19),(1,23),(0,2)] 647495718 9318435 (B 4079) (B 4094))&&(Y [(0,1),(1,5),(5,19),(19,29),(18,23),(0,26),(1,24),(5,20),(5,12),(1,13),(1,2),(0,17)] 630456357 9318435 (B 4079) (B 4094)&&Y [(12,6),(12,13),(6,7),(7,25),(13,24),(12,19),(6,18),(7,1),(6,0),(1,14),(0,8)] 51118083 29120 G G))&&((Y [(14,12),(12,15),(0,1),(2,9),(1,8),(0,7)] 58240 28679 G G&&Y [(13,15),(13,12),(12,14),(15,29),(14,26),(13,25),(12,24),(5,2),(5,1),(1,0),(5,7),(2,9),(1,6),(0,8)] 654311463 62400 G G)&&(Y [(13,15),(13,14),(7,9),(7,8),(15,29),(14,26),(13,25),(12,24),(9,23),(8,20),(7,19),(6,18)] 664535040 62400 G G&&Y [(8,6),(6,2),(2,29),(8,25),(7,24),(6,17),(2,14),(2,5),(1,12),(0,13)] 587345955 29127 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p8:(((Y [(6,0),(0,23),(0,2),(2,1),(8,19),(7,18),(6,17),(2,12),(2,5),(1,14),(0,13)] 9318435 29127 G G&&Y [(24,18),(18,5),(12,17),(0,29),(18,23),(17,26),(12,20),(12,2),(5,1),(2,13),(1,25),(0,19)] 664535079 596520995 (B 3839) (B 4091))&&(Y [(2,20),(14,23),(2,13),(14,1),(13,19),(2,17),(2,12),(2,0),(1,18),(0,5)] 10117158 1863687 (B 3839) (B 4094)&&Y [(17,5),(5,23),(23,29),(17,26),(5,25),(17,13),(5,1),(13,19),(5,14),(5,12),(1,18),(0,2)] 637689894 9318435 (B 3839) (B 4094)))&&((Y [(13,14),(7,8),(14,29),(13,26),(12,24),(8,23),(7,20),(6,18),(1,5)] 630456357 29127 G G&&Y [(13,14),(1,2),(1,0),(14,29),(13,26),(12,25),(2,23),(0,20),(1,19),(0,7),(2,8),(1,6),(0,5)] 647495718 29127 G G)&&(Y [(7,6),(6,13),(13,23),(8,20),(7,18),(6,17),(1,5)] 9850917 29127 G G&&Y [(13,14),(13,0),(0,2),(14,29),(0,19),(14,18),(13,20),(12,26),(2,25),(1,23),(0,17)] 647651328 1863687 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j8:(((((B 3311)).all (fun a=>((B 4079)).contains a)&&((B 3327)).all (fun a=>((B 3839)).contains a))&&(((B 3327)).all (fun a=>((B 3839)).contains a)&&((B 3327)).all (fun a=>((B 3839)).contains a)))&&((((B 3327)).all (fun a=>a==1056964608||((B 3311)).contains a)&&((B 3327)).all (fun a=>a==258048||((B 3323)).contains a))&&(Y [(18,25),(13,20),(12,26),(2,17),(1,23),(0,29)] 664694823 664694823 (B 4091) (B 3327)&&Y [(13,14),(14,29),(13,26),(12,25),(5,2),(5,7),(2,8),(1,6)] 637534246 29120 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p9:(((Y [(14,11),(14,8),(8,0),(14,12),(11,6),(12,18),(11,5),(8,17),(6,23),(5,1),(1,13),(1,2),(0,19)] 153957 9318435 (B 2047) (B 4094)&&Y [(0,6),(6,29),(0,25),(18,24),(5,11),(6,23),(5,1),(1,7),(0,19)] 587204835 9177315 (B 2047) (B 4094))&&(Y [(0,12),(12,18),(0,1),(12,13),(18,29),(1,26),(13,25),(12,20),(1,17),(0,23),(5,11),(1,8),(0,7)] 647498112 9318435 (B 2047) (B 4094)&&Y [(13,17),(7,11),(1,5)] 153957 29127 G G))&&((Y [(2,1),(1,0),(0,17),(2,14),(1,13),(0,12),(2,11),(1,8),(0,7)] 158080 28679 G G&&Y [(2,1),(2,0),(1,17),(0,14),(2,13),(1,12),(0,5)] 155686 28679 G G)&&(Y [(0,12),(0,6),(2,8),(12,29),(8,17),(5,11),(6,26),(5,1),(2,13),(1,7),(0,25)] 637692326 162279 G G&&Y [(13,14),(14,29),(13,26),(12,24),(7,11),(1,5)] 620759397 29127 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q0:(((Y [(0,12),(12,6),(6,29),(0,26),(12,25),(6,17),(5,11),(6,8),(5,1),(0,13),(1,7),(0,2)] 637536678 145635 G G&&Y [(24,25),(0,1),(6,7),(5,23),(2,20),(1,19),(0,18)] 664537536 654313959 G G)&&(Y [(13,14),(1,0),(14,29),(13,26),(12,25),(0,7),(7,6),(6,23),(2,20),(1,19),(0,11)] 647498112 29127 G G&&Y [(7,12),(1,14),(0,8)] 12483 29120 G G))&&((Y [(16,20),(13,19),(12,18),(8,10),(2,4)] 1835463 79059 G G&&Y [(19,18),(18,23),(23,29),(19,26),(18,25),(13,17),(12,14),(1,5),(0,2)] 637689894 9318435 (B 4094) (B 4094))&&(Y [(5,11),(5,0),(5,6),(17,13),(5,1),(13,29),(12,7),(11,26),(0,24),(7,23),(6,20),(5,14),(1,18),(0,8)] 630607909 162279 G G&&Y [(19,20),(18,23),(0,17),(0,12),(2,13),(1,14),(0,5)] 10117158 1863687 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1:(((Y [(17,5),(5,23),(23,14),(17,2),(17,20),(14,29),(17,13),(14,1),(13,19),(2,26),(2,12),(1,0),(0,18),(5,25),(2,11),(1,8),(0,7)] 647653760 10383399 G G&&Y [(19,20),(18,23),(0,1),(1,2),(2,17),(2,12),(1,13),(0,14),(2,11),(1,8),(0,7)] 10119552 1863687 G G)&&(Y [(8,11),(17,20),(14,23),(13,19),(12,18),(11,29),(8,26),(7,25),(6,24)] 664694784 10385856 G G&&Y [(2,5),(0,1),(11,26),(8,29),(7,24),(6,25),(5,17),(2,14),(1,13),(0,12)] 654473664 654313959 G G))&&((Y [(23,19),(23,18),(18,17),(23,6),(19,0),(18,24),(17,8),(8,2),(2,26),(8,13),(7,1),(6,25),(1,11),(2,12),(1,5),(0,29)] 9320675 654313959 G G&&Y [(1,25),(1,18),(17,13),(19,0),(18,24),(17,20),(13,2),(2,26),(1,23),(2,12),(1,5),(0,29)] 596520995 664535079 (B 4031) (B 4079))&&(Y [(13,12),(13,2),(13,20),(14,26),(14,1),(13,19),(12,25),(2,0),(1,18),(0,24),(2,8),(1,7),(0,6)] 1864128 119275527 (B 4031) (B 4079)&&Y [(14,5),(5,29),(5,11),(11,13),(7,24),(5,12),(1,26),(0,8)] 117469639 654313959 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2:(((Y [(17,2),(2,26),(8,13),(6,25),(2,12),(1,11),(0,29)] 587348195 654313959 G G&&Y [(8,7),(7,6),(6,2),(2,1),(2,0),(1,29),(8,26),(7,25),(6,17),(0,14),(2,13),(1,12),(0,5)] 637689894 29127 G G)&&(Y [(8,7),(8,6),(8,2),(8,1),(8,0),(7,29),(0,14),(8,13),(7,12),(6,26),(2,25),(1,17),(0,11)] 637692288 29127 G G&&Y [(5,17),(5,11),(17,0),(11,12),(0,23),(12,6),(11,1),(0,13),(6,20),(6,7),(5,18),(1,14),(0,8)] 9853248 145635 G G))&&((Y [(17,23),(23,14),(17,2),(17,20),(14,29),(17,13),(14,1),(13,19),(5,26),(5,12),(2,0),(1,18),(0,25)] 647651366 10383399 G G&&((B 4075)).all (fun a=>((B 4091)).contains a))&&(((B 4075)).all (fun a=>a==4032||((B 4073)).contains a)&&((B 4076)).all (fun a=>((B 4077)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3:(((((B 4077)).all (fun a=>a==63||((B 4076)).contains a)&&((B 4079)).all (fun a=>a==4032||((B 4077)).contains a))&&(((B 4079)).all (fun a=>a==258048||((B 4075)).contains a)&&((B 2039)).all (fun a=>((B 2047)).contains a)))&&((((B 2043)).all (fun a=>((B 4091)).contains a)&&((B 2047)).all (fun a=>a==258048||((B 2043)).contains a))&&(((B 2047)).all (fun a=>a==16515072||((B 2039)).contains a)&&(G).all (fun a=>a==1090785345||((B 4031)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4:((((G).all (fun a=>a==63||((B 4094)).contains a)&&(G).all (fun a=>a==34905131040||((B 2047)).contains a))&&((G).all (fun a=>a==1056964608||((B 4079)).contains a)&&Y [(26,27),(20,21),(14,15),(8,9),(2,3)] 732871403 664697319 G G))&&((Y [(1,34),(2,32),(0,30),(13,16),(2,19),(1,20),(0,18),(2,10),(1,8),(0,6)] 22548665664 1863687 (B 4063) (B 4094)&&Y [(1,2),(2,34),(1,31),(0,30),(1,19),(1,16),(2,20),(0,18),(2,13),(1,14),(0,12),(2,10),(1,7),(0,6)] 20401173696 1863687 (B 4063) (B 4094))&&(Y [(1,0),(4,32),(1,31),(0,34),(4,30),(0,14),(4,13),(1,16),(0,12),(4,10),(1,8),(0,7)] 23622411648 20401172499 (B 4063) (B 4094)&&Y [(19,1),(1,20),(13,2),(1,14),(20,35),(19,34),(2,31),(14,29),(13,28),(1,25),(2,18),(2,5),(1,12),(0,4)] 54525952050 1863687 (B 3071) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n1:(((Y [(1,19),(1,0),(0,18),(1,12),(0,2),(19,34),(18,14),(14,32),(13,30),(12,28),(2,26),(1,24),(0,22)] 22906404864 1863687 (B 3071) (B 4094)&&Y [(0,5),(5,29),(4,28),(1,27),(0,24),(0,11),(4,10),(1,9),(5,6),(11,18),(10,22),(9,19),(6,23),(5,12),(4,16),(1,13),(1,3),(0,17)] 956305017 13578291 (B 4079) (B 4094))&&(Y [(19,1),(13,18),(1,35),(19,34),(18,12),(1,20),(0,2),(12,30),(13,23),(12,14),(2,22),(1,17),(0,16)] 52626395136 1863687 (B 3071) (B 4094)&&Y [(13,19),(13,14),(19,35),(19,20),(1,34),(14,31),(13,23),(2,22),(2,12),(1,0),(0,18),(2,11),(1,10),(0,7)] 53700201600 1863687 (B 3071) (B 4094)))&&((Y [(1,34),(19,32),(13,30),(13,0),(0,18),(13,16),(1,20),(0,14),(2,10),(1,8),(0,6)] 22548665664 1863687 (B 3071) (B 4094)&&Y [(1,13),(13,34),(19,31),(1,30),(2,16),(13,20),(2,14),(2,0),(1,18),(0,12),(2,10),(1,7),(0,6)] 20401173696 1863687 (B 3071) (B 4094))&&(Y [(1,31),(31,13),(1,32),(13,4),(4,34),(13,16),(4,14),(4,0),(1,30),(0,12),(4,10),(1,8),(0,7)] 23622411648 20401172499 (B 3071) (B 4094)&&Y [(1,0),(13,18),(0,34),(19,32),(18,31),(1,28),(13,26),(12,25),(0,2),(2,20),(1,14),(0,4)] 23991418902 1863687 (B 3071) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n2:(((Y [(1,19),(13,12),(12,0),(0,35),(19,34),(1,30),(13,23),(12,22),(1,14),(1,2),(2,5),(1,4),(0,20)] 52626194481 1863687 (B 3071) (B 4094)&&Y [(19,23),(23,29),(22,28),(19,25),(18,24),(13,17),(1,5)] 855846963 13578291 (B 4094) (B 4094))&&(Y [(14,12),(12,15),(2,0),(0,3)] 57358 28679 G G&&Y [(4,1),(1,3),(1,2),(3,35),(13,15),(13,14),(4,34),(3,31),(2,33),(1,32),(16,29),(15,28),(14,27),(13,26),(4,23),(3,22),(2,21),(1,20)] 65446871040 32212377630 (B 3295) (B 3326)))&&((Y [(17,5),(5,23),(23,29),(17,26),(5,25),(17,13),(5,1),(13,19),(5,14),(5,12),(1,0),(0,18),(5,11),(1,8),(0,7)] 637692288 9318435 (B 3839) (B 4094)&&Y [(5,23),(23,26),(5,25),(11,24),(11,1),(5,19),(1,7),(11,14),(7,18),(5,13),(1,12),(0,8)] 117469632 9177315 (B 3839) (B 4094))&&(Y [(11,6),(6,26),(6,5),(11,25),(7,24),(6,14),(5,2),(2,17),(1,12),(0,13)] 117469191 145635 G G&&((B 3311)).all (fun a=>((B 3839)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n3:(((Y [] 117469639 117469639 (B 3823) (B 3311)&&Y [(0,5),(5,29),(1,26),(0,24),(0,11),(1,8),(5,6),(11,18),(8,19),(6,23),(5,12),(1,13),(1,2),(0,17)] 620759397 9318435 (B 4079) (B 4094))&&(Y [(5,11),(17,13),(5,1),(13,29),(11,7),(11,12),(7,26),(5,14),(1,24),(0,8)] 620910949 162279 G G&&((B 3823)).all (fun a=>((B 3839)).contains a)))&&((((B 3823)).all (fun a=>((B 3839)).contains a)&&((B 3823)).all (fun a=>((B 4079)).contains a))&&(((B 3839)).all (fun a=>a==1056964608||((B 3823)).contains a)&&((B 3839)).all (fun a=>a==63||((B 3838)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n4:(((Y [(4,22),(4,17),(16,5),(5,23),(23,35),(22,32),(17,31),(4,29),(17,13),(16,26),(4,1),(13,19),(5,25),(5,12),(4,14),(1,18),(0,2)] 41439879206 13578291 (B 3839) (B 4094)&&Y [(16,4),(16,22),(16,17),(16,5),(4,23),(23,35),(22,32),(17,31),(5,29),(17,13),(16,26),(5,1),(13,19),(4,25),(4,12),(1,0),(0,18),(5,14),(4,11),(1,8),(0,7)] 41439881600 13578291 (B 3839) (B 4094))&&(Y [(4,16),(4,10),(16,32),(10,31),(7,12),(4,30),(1,14),(0,8)] 7516221895 95703 G G&&Y [(4,13),(16,35),(13,32),(4,7),(4,12),(10,30),(7,17),(1,14),(4,11),(1,5),(0,8)] 39728601445 95703 G G))&&((Y [(4,10),(4,13),(10,1),(16,35),(1,32),(13,30),(4,29),(4,12),(10,26),(7,24),(1,14),(4,11),(1,5),(0,8)] 40349206885 95703 G G&&((B 3327)).all (fun a=>((B 3839)).contains a))&&(((B 3327)).all (fun a=>((B 3839)).contains a)&&((B 3327)).all (fun a=>((B 3839)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n5:(((Y [(32,33),(26,27),(14,15),(8,9),(2,3)] 46892497643 42530404839 (B 3327) (B 3327)&&Y [(4,35),(16,13),(13,17),(1,34),(4,31),(3,33),(2,32),(1,5)] 64424755260 32212377630 (B 3295) (B 3326))&&(Y [(13,16),(4,31),(3,33),(2,32),(1,34),(4,10),(3,9),(2,8),(1,7)] 32212379520 32212377630 (B 3295) (B 3326)&&((B 3311)).all (fun a=>((B 4079)).contains a)))&&((Y [(0,5),(0,12),(12,13),(1,17),(5,29),(17,26),(13,25),(12,20),(5,18),(1,19),(0,23),(5,11),(1,8),(0,7)] 647498112 9318435 (B 4079) (B 4094)&&((B 3311)).all (fun a=>((B 4079)).contains a))&&(((B 3311)).all (fun a=>((B 4079)).contains a)&&((B 3311)).all (fun a=>((B 4079)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n6:(((((B 3311)).all (fun a=>((B 4079)).contains a)&&Y [(17,29),(16,28),(14,26)] 56720621568 55848419328 (B 3319) (B 3319))&&(Y [(2,20),(20,17),(2,5),(14,23),(23,34),(20,4),(16,22),(17,32),(16,13),(14,1),(13,19),(5,31),(4,28),(2,26),(1,25)] 23997276160 14377014 (B 3839) (B 4094)&&Y [(13,14),(13,0),(0,2),(14,29),(0,19),(14,18),(13,20),(12,26),(2,25),(1,23),(0,17)] 647651328 1863687 (B 4087) (B 4094)))&&((((B 3319)).all (fun a=>((B 3839)).contains a)&&((B 3319)).all (fun a=>((B 4087)).contains a))&&(Y [(26,27),(14,15),(8,9),(2,3)] 721599211 654473703 (B 3583) (B 3839)&&Y [(14,6),(14,1),(1,0),(1,5),(8,19),(7,18),(6,23),(5,2),(2,13),(1,12),(0,17)] 29127 9318435 (B 4091) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n7:(((Y [(19,20),(8,13),(7,14),(6,12)] 1864128 1864128 (B 4091) (B 4093)&&((B 3323)).all (fun a=>((B 4091)).contains a))&&(((B 3323)).all (fun a=>((B 4091)).contains a)&&Y [(11,9),(15,1),(1,6),(11,18),(9,19),(6,23),(5,12),(1,13),(1,3),(0,17)] 170601 9318435 (B 4091) (B 4094)))&&((Y [(26,27),(20,21),(14,15),(2,3)] 732868651 664694823 (B 3327) (B 3327)&&Y [(18,19),(19,23),(19,20),(18,21),(0,1),(1,17),(0,2),(2,15),(2,12),(0,13),(2,5),(1,14),(0,3)] 11182122 1863687 (B 4091) (B 4094))&&(Y [(19,20),(18,23),(0,17),(0,12),(2,13),(1,14),(0,5)] 10117158 1863687 (B 4091) (B 4094)&&Y [(2,0),(1,13),(0,14),(14,12),(13,23),(12,21),(2,20),(1,17),(0,15)] 11714560 28679 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n8:(((Y [(14,12),(13,17),(12,15),(2,0),(1,5),(0,3)] 180268 28679 G G&&Y [(5,11),(3,9),(2,8),(1,7)] 12249984 12247086 (B 4091) (B 4091))&&(Y [(31,35),(13,17),(1,4),(1,3),(1,2),(4,11),(3,10),(2,9),(1,8)] 64424759040 32212377630 (B 3325) (B 3326)&&Y [(31,35),(13,16),(13,15),(13,14),(16,29),(15,28),(14,27),(13,26),(1,4),(1,3),(1,2),(4,11),(3,10),(2,9),(1,8)] 65431146240 32212377630 (B 3325) (B 3326)))&&((Y [(4,10),(3,9),(2,8),(1,7)] 32212379520 32212377630 (B 3325) (B 3326)&&Y [(13,17),(1,5)] 151589 28679 G G)&&(Y [(13,14),(14,29),(13,26),(12,24),(1,5)] 620757029 28679 G G&&Y [(26,24),(24,27),(14,12),(12,15),(0,1),(5,11),(2,9),(1,8),(0,7)] 771943296 654471207 (B 4093) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n9:(((Y [(26,24),(24,27),(14,12),(12,15),(2,0),(0,3)] 771940398 654471207 (B 4094) (B 4094)&&Y [(31,35),(13,17),(1,5)] 64424755260 32212377630 (B 3326) (B 3326))&&(Y [(31,35),(13,16),(13,15),(13,14),(16,29),(15,28),(14,27),(13,26),(1,5)] 65431142460 32212377630 (B 3326) (B 3326)&&Y [(23,34),(22,35),(20,32),(16,17)] 55848419328 55848419328 (B 3295) (B 3319)))&&((Y [(16,35),(4,32),(16,31),(13,17),(1,14),(1,12),(4,30),(1,5),(0,2)] 55834787892 20401172499 (B 3839) (B 4094)&&Y [(4,32),(16,31),(1,14),(4,30),(1,12),(0,2)] 23622410262 20401172499 (B 3839) (B 4094))&&(Y [(16,22),(13,19),(12,18)] 20406075411 20401172499 (B 4094) (B 4094)&&Y [(4,22),(4,16),(22,32),(2,20),(16,31),(14,1),(2,19),(4,30),(2,0),(1,18),(0,13)] 23628177430 24702091287 (B 3839) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o2:(((Y [(30,32),(12,14),(0,2)] 23622410262 20401172499 (B 4094) (B 4094)&&Y [(16,35),(4,23),(23,14),(14,32),(14,13),(16,31),(14,1),(13,22),(2,20),(2,12),(4,30),(2,0),(1,17),(0,5)] 55848419380 24696156183 (B 3839) (B 4094))&&(Y [(16,35),(4,32),(4,12),(12,30),(4,0),(0,13),(16,31),(0,1),(13,23),(12,22),(4,20),(1,17),(0,14)] 55848419328 20401172499 (B 3839) (B 4094)&&((B 3327)).all (fun a=>((B 3839)).contains a)))&&((((B 3327)).all (fun a=>((B 3839)).contains a)&&((B 3327)).all (fun a=>((B 3839)).contains a))&&(((B 3327)).all (fun a=>((B 3839)).contains a)&&((B 3327)).all (fun a=>((B 3839)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o3:(((((B 3327)).all (fun a=>a==16515072||((B 3319)).contains a)&&((B 3327)).all (fun a=>a==67645734912||((B 3295)).contains a))&&(Y [(32,33),(20,21),(14,15),(5,11),(4,10),(2,9),(1,7)] 62292471424 57996435510 (B 3327) (B 3327)&&Y [(22,23),(23,16),(22,17),(20,14),(23,29),(22,28),(20,26),(17,5),(16,4),(14,2),(5,34),(4,35),(2,32)] 56706990132 55848419328 (B 3295) (B 3319)))&&((Y [(1,0),(1,2),(0,34),(2,31),(1,30),(10,7),(7,6),(10,13),(7,12),(6,14),(2,19),(2,4),(1,18),(0,20)] 20401095891 1863687 G G&&Y [(1,34),(2,32),(0,30),(13,16),(2,19),(1,20),(0,18),(2,10),(1,8),(0,6)] 22548665664 1863687 G G)&&(Y [(1,0),(0,13),(13,34),(2,32),(1,30),(0,16)] 22548664320 28679 G G&&Y [(4,10),(16,31),(1,8),(10,32),(8,2),(2,14),(4,30),(2,0),(1,12),(0,7)] 23622411670 24696156183 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o5:(((Y [(1,2),(2,34),(1,31),(0,30),(1,19),(1,16),(2,20),(0,18),(2,13),(1,14),(0,12),(2,10),(1,7),(0,6)] 20401173696 1863687 G G&&Y [(31,35),(13,16),(13,14),(7,10),(7,8),(16,29),(14,28),(13,26),(12,24),(10,23),(8,22),(7,20),(6,18),(1,5)] 57811402805 24696157655 G G)&&(Y [(31,30),(30,35),(13,16),(13,14),(1,4),(1,2),(1,0),(16,29),(14,28),(13,26),(12,25),(4,23),(2,22),(0,20),(1,19),(0,7),(4,10),(2,8),(1,6),(0,5)] 58902183990 24696157655 G G&&Y [(16,35),(4,32),(16,13),(13,31),(16,29),(13,28),(1,26),(1,12),(4,30),(1,5),(0,2)] 56706990132 20401172499 (B 3839) (B 4094)))&&((Y [(1,2),(1,0),(13,14),(2,34),(0,32),(1,31),(14,28),(13,26),(12,25),(0,19),(2,20),(1,18),(0,4)] 23991418902 1863687 G G&&Y [(16,35),(4,32),(16,13),(13,31),(4,1),(4,12),(1,30),(16,29),(13,28),(12,26),(4,23),(1,22),(0,20)] 56720621568 20401172499 (B 3839) (B 4094))&&(Y [(1,0),(1,13),(2,14),(1,12),(0,19),(19,34),(14,32),(13,30),(12,28),(2,26),(1,24),(0,22)] 22906404864 1863687 G G&&((B 3327)).all (fun a=>((B 3839)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o7:(((((B 3327)).all (fun a=>((B 3839)).contains a)&&((B 3327)).all (fun a=>a==67645734912||((B 3295)).contains a))&&(((B 3327)).all (fun a=>a==16515072||((B 3319)).contains a)&&((B 3327)).all (fun a=>a==1056964608||((B 3311)).contains a)))&&((Y [(32,33),(26,27),(20,21),(2,3)] 64356089915 59992965175 (B 3327) (B 3327)&&Y [(1,2),(2,0),(2,14),(2,12),(1,19),(0,20),(20,34),(19,33),(14,30),(13,28),(12,27),(2,24),(1,22),(0,21)] 27269529600 1863687 (B 4063) (B 4094))&&(Y [(1,0),(0,2),(2,13),(2,14),(13,34),(1,33),(0,31),(1,19),(0,18),(14,28),(13,20),(12,27),(2,25),(1,16),(0,15)] 28353601536 1863687 (B 4063) (B 4094)&&Y [(1,34),(2,33),(0,30),(13,14),(14,16),(13,15),(2,19),(1,20),(0,18),(2,10),(1,9),(0,6)] 26843649600 1863687 (B 4063) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p0:(((((B 2015)).all (fun a=>((B 4063)).contains a)&&((B 2015)).all (fun a=>((B 2047)).contains a))&&(((B 2015)).all (fun a=>((B 4063)).contains a)&&((B 3039)).all (fun a=>((B 4063)).contains a)))&&((((B 3055)).all (fun a=>((B 3071)).contains a)&&((B 3055)).all (fun a=>((B 3071)).contains a))&&(((B 3055)).all (fun a=>((B 4079)).contains a)&&((B 3063)).all (fun a=>((B 3071)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p3:(((((B 3063)).all (fun a=>((B 3071)).contains a)&&((B 3063)).all (fun a=>((B 3071)).contains a))&&(((B 3067)).all (fun a=>((B 3071)).contains a)&&((B 3069)).all (fun a=>((B 3071)).contains a)))&&((((B 3070)).all (fun a=>((B 3071)).contains a)&&((B 3070)).all (fun a=>((B 3071)).contains a))&&(((B 3070)).all (fun a=>((B 4094)).contains a)&&((B 3295)).all (fun a=>((B 3327)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4:(((((B 3323)).all (fun a=>((B 3583)).contains a)&&((B 3323)).all (fun a=>((B 4091)).contains a))&&(((B 3323)).all (fun a=>((B 3327)).contains a)&&((B 3323)).all (fun a=>((B 4091)).contains a)))&&((((B 3325)).all (fun a=>((B 4093)).contains a)&&((B 3326)).all (fun a=>((B 4094)).contains a))&&(((B 3327)).all (fun a=>((B 3583)).contains a)&&!g9 17440233698 B8)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u0:((((B 3551)).all (fun a=>((B 4063)).contains a)&&(((B 3551)).all (fun a=>((B 4063)).contains a)&&((B 3551)).all (fun a=>((B 4063)).contains a)))&&(((B 3807)).all (fun a=>((B 4063)).contains a)&&(((B 3935)).all (fun a=>((B 4063)).contains a)&&((B 3999)).all (fun a=>((B 4063)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iX:b9.all (iR 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iY:e8.all (iS 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iZ:jD.all (iT 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jA:jE.all (iU 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jB:jF.all (iV 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jC:jG.all (iW 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eG:fG.all (dG 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eH:fH.all (dH 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eI:fI.all (dI 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eJ:fJ.all (dJ 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eK:fK.all (dK 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eL:fL.all (dL 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eM:fM.all (dM 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eN:fN.all (dN 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qu:Re.all (Oe 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qv:Rf.all (Of 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qw:Rg.all (Og 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eO:fO.all (dO 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eP:fP.all (dP 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eQ:fQ.all (dQ 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eR:fR.all (dR 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eS:fS.all (dS 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eT:fT.all (dT 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eU:fU.all (dU 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eV:fV.all (dV 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eW:fW.all (dW 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eX:fX.all (dX 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eY:fY.all (dY 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eZ:fZ.all (dZ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fA:gA.all (eA 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fB:gB.all (eB 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fC:gC.all (eC 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qx:Rh.all (Oh 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qy:Ri.all (Oi 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qz:Rj.all (Oj 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ra:Rk.all (Ok 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rb:Rl.all (Ol 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rc:Rm.all (Om 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hd:Hr.all (Gm 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma He:Hs.all (Gn 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hf:Ht.all (Go 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hg:Hu.all (Gp 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eq:K2=m0:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eh:(m0.take 5).all (l9 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ei:((m0.drop 5).take 4).all (l9 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ej:((m0.drop 9).take 2).all (l9 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ek:(m0.drop 11).all (l9 10)=true:=by decide +kernel
lemma Fj:m0.all (l9 10)=true:=w3 m0 (l9 10) 5 Eh (d9 m0 (l9 10) 5 4 Ei (d9 m0 (l9 10) 9 2 Ej Ek))
lemma Hh:K2.all (l9 10)=true:=G7 Eq Fj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fD:gD.all (eD 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fE:gE.all (eE 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fF:gF.all (eF 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wz:Xs.all (Wg 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xa:Xt.all (Wh 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xb:Xu.all (Wi 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xc:Xv.all (Wj 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gt:Hi.all (Gd 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gu:Hj.all (Ge 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gv:Hk.all (Gf 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xd:Xw.all (Wk 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xe:Xx.all (Wl 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xf:Xy.all (Wm 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xg:Xz.all (Wn 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xh:Ya.all (Wo 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xi:Yb.all (Wp 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xj:Yc.all (Wq 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xk:Yd.all (Wr 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xl:Ye.all (Ws 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xm:Yf.all (Wt 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xn:Yg.all (Wu 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xo:Yh.all (Wv 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xp:Yi.all (Ww 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gw:Hl.all (Gg 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gx:Hm.all (Gh 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gy:Hn.all (Gi 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xq:Yj.all (Wx 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xr:Yk.all (Wy 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gz:Ho.all (Gj 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ha:Hp.all (Gk 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hb:Hq.all (Gl 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ep:K1=w7:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ef:(w7.take 1).all (w6 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eg:(w7.drop 1).all (w6 10)=true:=by decide +kernel
lemma Fi:w7.all (w6 10)=true:=w3 w7 (w6 10) 1 Ef Eg
lemma Hc:K1.all (w6 10)=true:=G7 Ep Fi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Op:(let inpw:=Ix;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 157990 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 true 13 0 (Nat.sub 157990 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oq:(let inpw:=Iy;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Os:(let inpw:=Iz;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ot:(let inpw:=Ja;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ou:(let inpw:=Jb;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ov:(let inpw:=Jc;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ow:(let inpw:=Jd;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ox:(let inpw:=Je;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oy:(let inpw:=Jf;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 154022 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 true 13 0 (Nat.sub 154022 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oz:(let inpw:=Jg;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9071014 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 true 13 0 (Nat.sub 9071014 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pa:(let inpw:=Jh;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pb:(let inpw:=Ji;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pc:(let inpw:=Jj;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 154022 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 true 13 0 (Nat.sub 154022 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pd:(let inpw:=Jk;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pe:(let inpw:=Jl;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9853093 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 true 13 0 (Nat.sub 9853093 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pf:(let inpw:=Jm;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pg:(let inpw:=Jn;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ph:(let inpw:=Jo;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 630090019 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 true 13 0 (Nat.sub 630090019 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pi:(let inpw:=Jp;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9853285 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 true 13 0 (Nat.sub 9853285 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pj:(let inpw:=Jq;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9853285 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 true 13 0 (Nat.sub 9853285 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ev:(d1.take 1).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ew:((d1.drop 1).take 1).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dm:((d1.drop 2).take 1).all (fun s=>!g9 17440233698 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cn:(g6.take 5).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Co:((g6.drop 5).take 5).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cp:((g6.drop 10).take 5).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cq:((g6.drop 15).take 5).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cr:((g6.drop 20).take 5).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cs:((g6.drop 25).take 5).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ct:((g6.drop 30).take 5).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cu:(g6.drop 35).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Ex:((d1.drop 2).take 1).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=z9 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 9 ((d1.drop 2).take 1) Dm (w3 g6 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws) 5 Cn (d9 g6 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws) 5 5 Co (d9 g6 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws) 10 5 Cp (d9 g6 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws) 15 5 Cq (d9 g6 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws) 20 5 Cr (d9 g6 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws) 25 5 Cs (d9 g6 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws) 30 5 Ct Cu)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ey:((d1.drop 3).take 2).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ez:((d1.drop 5).take 1).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fa:((d1.drop 6).take 1).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dn:((d1.drop 7).take 1).all (fun s=>!g9 17440233698 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cv:(g7.take 5).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cw:((g7.drop 5).take 5).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cx:((g7.drop 10).take 5).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cy:((g7.drop 15).take 5).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cz:((g7.drop 20).take 5).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Da:((g7.drop 25).take 5).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Db:((g7.drop 30).take 5).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dc:(g7.drop 35).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Fb:((d1.drop 7).take 1).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=z9 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 9 ((d1.drop 7).take 1) Dn (w3 g7 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws) 5 Cv (d9 g7 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws) 5 5 Cw (d9 g7 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws) 10 5 Cx (d9 g7 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws) 15 5 Cy (d9 g7 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws) 20 5 Cz (d9 g7 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws) 25 5 Da (d9 g7 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 11 s.ls s.pz s.ws) 30 5 Db Dc)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fc:((d1.drop 8).take 1).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fd:((d1.drop 9).take 2).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fe:((d1.drop 11).take 1).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dx:((d1.drop 12).take 2).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dy:((d1.drop 14).take 1).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dz:((d1.drop 15).take 1).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ea:((d1.drop 16).take 4).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eb:((d1.drop 20).take 3).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ec:((d1.drop 23).take 1).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ed:((d1.drop 24).take 3).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ee:(d1.drop 27).all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Pk:d1.all (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws)=true:=w3 d1 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 1 Ev (d9 d1 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 1 1 Ew (d9 d1 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 2 1 Ex (d9 d1 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 3 2 Ey (d9 d1 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 5 1 Ez (d9 d1 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 6 1 Fa (d9 d1 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 7 1 Fb (d9 d1 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 8 1 Fc (d9 d1 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 9 2 Fd (d9 d1 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 11 1 Fe (d9 d1 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 12 2 Dx (d9 d1 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 14 1 Dy (d9 d1 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 15 1 Dz (d9 d1 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 16 4 Ea (d9 d1 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 20 3 Eb (d9 d1 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 23 1 Ec (d9 d1 (fun s=>!H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 s.nb 12 s.ls s.pz s.ws) 24 3 Ed Ee))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pl:(let inpw:=Jr;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9071014 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 true 13 0 (Nat.sub 9071014 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pm:(let inpw:=Js;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pn:(let inpw:=Jt;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Po:(let inpw:=Ju;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pp:(let inpw:=Jv;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pq:(let inpw:=Jw;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pr:(let inpw:=Jx;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ps:(let inpw:=Jy;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pt:(let inpw:=Jz;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pu:(let inpw:=Ka;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pv:(let inpw:=Kb;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pw:(let inpw:=Kc;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Px:(let inpw:=Kd;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Py:(let inpw:=Ke;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pz:(let inpw:=Kf;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qa:(let inpw:=Kg;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qb:(let inpw:=Kh;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qc:(let inpw:=Ki;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qd:(let inpw:=Kj;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qe:(let inpw:=Kk;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qf:(let inpw:=Kl;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qg:(let inpw:=Km;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qh:(let inpw:=Kn;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qi:(let inpw:=Ko;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qj:(let inpw:=Kp;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qk:(let inpw:=Kq;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ql:(let inpw:=Kr;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qm:(let inpw:=Ks;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qn:(let inpw:=Kt;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qo:(let inpw:=Ku;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qp:(let inpw:=Kv;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qq:(let inpw:=Kw;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qr:(let inpw:=Kx;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qs:(let inpw:=Ky;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qt:(let inpw:=Kz;if V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !H 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
lemma s0:J 28679 G 3:=b8 iL a1 iX
lemma s1:J 1863687 (B 4094) 6:=b8 iM (F (a5 4094 (a4 s0)) a1) iY
lemma f7:J 53700201600 (B 4063) 6:=Z (M':=1863687) (A':=(B 4094)) [(0,2),(1,18),(2,19),(19,35),(19,20),(18,34),(0,31),(1,23),(2,22),(2,12),(1,13),(0,14),(2,11),(1,10),(0,7)] (a2 (b4 p6)) s1
lemma Ai:J 143395 G 3:=Z (M':=28679) (A':=G) [(2,17),(2,14),(2,5),(1,12),(0,13)] (a3 (b4 p6)) s0
lemma i2:J 9318435 (B 4094) 6:=b8 iN (F (a5 4094 (a4 Ai)) a1) iZ
lemma Aj:J 587345955 (B 4094) 6:=Z (M':=9318435) (A':=(B 4094)) [(19,23),(23,29),(19,25),(18,24),(13,17),(1,5)] (a2 (b5 p6)) i2
lemma v3:J 29120 G 3:=b8 iO a1 jA
lemma Ak:J 9175075 G 3:=Z (M':=29120) (A':=G) [(12,14),(14,23),(13,19),(12,18),(5,0),(5,6),(1,7),(0,8)] (a3 (b5 p6)) v3
lemma D5:J 596377635 G 5:=b8 iP (F Ak a1) jB
lemma Al:J 596520995 (B 4094) 8:=b8 iQ (F Aj (F i2 (F (a5 4094 (a4 D5)) a1))) jC
lemma C4:J 664535079 (B 2047) 8:=Z (M':=596520995) (A':=(B 4094)) [(24,18),(18,5),(12,17),(0,29),(18,23),(17,26),(12,20),(12,2),(5,1),(2,13),(1,25),(0,19)] (a2 (b7 p6)) Al
lemma gG:J 52613352561 (B 4063) 6:=Z (M':=1863687) (A':=(B 4094)) [(0,35),(1,34),(2,30),(11,6),(11,12),(10,13),(6,14),(2,18),(1,19),(2,5),(1,4),(0,20)] (a3 (b7 p6)) s1
lemma gH:J 637536640 G 3:=Z (M':=29120) (A':=G) [(13,14),(14,29),(13,26),(12,25),(7,6),(6,11)] (a2 (b6 p6)) v3
lemma gI:J 637692288 (B 4073) 7:=b8 cG (F (a5 4073 (a4 gH)) a1) eG
lemma gJ:J 647495680 G 3:=Z (M':=28679) (A':=G) [(13,14),(1,2),(14,29),(13,26),(12,25),(2,23),(1,20),(0,19)] (a3 (b6 p6)) s0
lemma gK:J 647651328 (B 2039) 7:=b8 cH (F (a5 2039 (a4 gJ)) a1) eH
lemma gL:J 10117158 (B 3323) 7:=Z (M':=647651328) (A':=(B 2039)) [(5,2),(17,20),(14,23),(13,19),(5,26),(2,29),(1,25)] (a2 (b4 p7)) gK
lemma X7:J 647495718 (B 4079) 6:=Z (M':=9318435) (A':=(B 4094)) [(0,1),(1,5),(1,12),(12,13),(0,17),(5,29),(17,26),(13,25),(12,20),(5,18),(0,19),(1,23),(0,2)] (a3 (b4 p7)) i2
lemma X8:J 630456357 (B 4079) 6:=Z (M':=9318435) (A':=(B 4094)) [(0,1),(1,5),(5,19),(19,29),(18,23),(0,26),(1,24),(5,20),(5,12),(1,13),(1,2),(0,17)] (a2 (b5 p7)) i2
lemma gM:J 51118083 G 3:=Z (M':=29120) (A':=G) [(12,6),(12,13),(6,7),(7,25),(13,24),(12,19),(6,18),(7,1),(6,0),(1,14),(0,8)] (a3 (b5 p7)) v3
lemma C5:J 119275527 (B 4079) 5:=b8 cI (F (a5 4079 (a4 gM)) a1) eI
lemma gN:J 58240 G 3:=Z (M':=28679) (A':=G) [(14,12),(12,15),(0,1),(2,9),(1,8),(0,7)] (a2 (b7 p7)) s0
lemma X9:J 62400 G 4:=b8 cJ (F gN a1) eJ
lemma gO:J 654311463 G 4:=Z (M':=62400) (A':=G) [(13,15),(13,12),(12,14),(15,29),(14,26),(13,25),(12,24),(5,2),(5,1),(1,0),(5,7),(2,9),(1,6),(0,8)] (a3 (b7 p7)) X9
lemma gP:J 664535040 G 4:=Z (M':=62400) (A':=G) [(13,15),(13,14),(7,9),(7,8),(15,29),(14,26),(13,25),(12,24),(9,23),(8,20),(7,19),(6,18)] (a2 (b6 p7)) X9
lemma x2:J 664535079 (B 4079) 8:=b8 cK (F X7 (F X8 (F (a5 4079 (a4 D5)) (F C5 (F (a5 4079 (a4 gO)) (F (a5 4079 (a4 gP)) a1)))))) eK
lemma g4:J 29127 G 5:=b8 cL (F s0 a1) eL
lemma Y0:J 587345955 G 5:=Z (M':=29127) (A':=G) [(8,6),(6,2),(2,29),(8,25),(7,24),(6,17),(2,14),(2,5),(1,12),(0,13)] (a3 (b6 p7)) g4
lemma Y1:J 9318435 G 5:=Z (M':=29127) (A':=G) [(6,0),(0,23),(0,2),(2,1),(8,19),(7,18),(6,17),(2,12),(2,5),(1,14),(0,13)] (a2 (b4 p8)) g4
lemma gQ:J 596520995 (B 4091) 7:=b8 cM (F (a5 4091 (a4 Y0)) (F (a5 4091 (a4 Y1)) a1)) eM
lemma Y2:J 664535079 (B 3839) 7:=Z (M':=596520995) (A':=(B 4091)) [(24,18),(18,5),(12,17),(0,29),(18,23),(17,26),(12,20),(12,2),(5,1),(2,13),(1,25),(0,19)] (a3 (b4 p8)) gQ
lemma Y3:J 10117158 (B 3839) 6:=Z (M':=1863687) (A':=(B 4094)) [(2,20),(14,23),(2,13),(14,1),(13,19),(2,17),(2,12),(2,0),(1,18),(0,5)] (a2 (b5 p8)) s1
lemma C6:J 637689894 (B 3839) 6:=Z (M':=9318435) (A':=(B 4094)) [(17,5),(5,23),(23,29),(17,26),(5,25),(17,13),(5,1),(13,19),(5,14),(5,12),(1,18),(0,2)] (a3 (b5 p8)) i2
lemma C7:J 630456357 G 5:=Z (M':=29127) (A':=G) [(13,14),(7,8),(14,29),(13,26),(12,24),(8,23),(7,20),(6,18),(1,5)] (a2 (b7 p8)) g4
lemma k0:J 1863687 G 5:=b8 cN (F s0 a1) eN
lemma C8:J 647495718 G 5:=Z (M':=29127) (A':=G) [(13,14),(1,2),(1,0),(14,29),(13,26),(12,25),(2,23),(0,20),(1,19),(0,7),(2,8),(1,6),(0,5)] (a3 (b7 p8)) g4
lemma C9:J 9850917 G 5:=Z (M':=29127) (A':=G) [(7,6),(6,13),(13,23),(8,20),(7,18),(6,17),(1,5)] (a2 (b6 p8)) g4
lemma gR:J 647651328 G 5:=Z (M':=1863687) (A':=G) [(13,14),(13,0),(0,2),(14,29),(0,19),(14,18),(13,20),(12,26),(2,25),(1,23),(0,17)] (a3 (b6 p8)) k0
lemma Tu:N 664694823 (B 3323) 9 []:=e5 Uk (F gL a1) Qu
lemma Tv:N 664694823 (B 3311) 9 [258048]:=e5 Ul (F (a8 (a2 (b4 j8)) x2) a1) Qv
lemma Tw:N 664694823 (B 3327) 9 [1056964608,258048]:=e5 Um (F (a8 (a3 (b4 j8)) Y2) (F (a8 (a2 (b5 j8)) Y3) (F (a8 (a3 (b5 j8)) C6) (F (a5 3327 (a4 C7)) (F (a5 3327 (a4 k0)) (F (a5 3327 (a4 C8)) (F (a5 3327 (a4 C9)) (F (a5 3327 (a4 gR)) a1)))))))) Qw
lemma Tx:N 664694823 (B 3327) 9 [258048]:=g0 1056964608 (a2 (b7 j8)) Tv Tw
lemma Ty:N 664694823 (B 3327) 9 []:=g0 258048 (a3 (b7 j8)) Tu Tx
lemma Y4:J 664694823 (B 3327) 9:=q7 Ty
lemma Y5:J 664694823 (B 4091) 9:=Z (M':=664694823) (A':=(B 3327)) [(18,25),(13,20),(12,26),(2,17),(1,23),(0,29)] (a2 (b6 j8)) Y4
lemma Y6:J 637534246 G 3:=Z (M':=29120) (A':=G) [(13,14),(14,29),(13,26),(12,25),(5,2),(5,7),(2,8),(1,6)] (a3 (b6 j8)) v3
lemma Y7:J 637536678 (B 4077) 7:=b8 cO (F (a5 4077 (a4 Y6)) a1) eO
lemma gS:J 153957 (B 2047) 6:=Z (M':=9318435) (A':=(B 4094)) [(14,11),(14,8),(8,0),(14,12),(11,6),(12,18),(11,5),(8,17),(6,23),(5,1),(1,13),(1,2),(0,19)] (a2 (b4 p9)) i2
lemma Y8:J 9177315 (B 4094) 5:=b8 cP (F (a5 4094 (a4 Ak)) a1) eP
lemma gT:J 587204835 (B 2047) 5:=Z (M':=9177315) (A':=(B 4094)) [(0,6),(6,29),(0,25),(18,24),(5,11),(6,23),(5,1),(1,7),(0,19)] (a3 (b4 p9)) Y8
lemma gU:J 647498112 (B 2047) 6:=Z (M':=9318435) (A':=(B 4094)) [(0,12),(12,18),(0,1),(12,13),(18,29),(1,26),(13,25),(12,20),(1,17),(0,23),(5,11),(1,8),(0,7)] (a2 (b5 p9)) i2
lemma t0:J 153957 G 5:=Z (M':=29127) (A':=G) [(13,17),(7,11),(1,5)] (a3 (b5 p9)) g4
lemma y9:J 145635 G 4:=b8 cQ (F Ai a1) eQ
lemma gV:J 158080 G 3:=Z (M':=28679) (A':=G) [(2,1),(1,0),(0,17),(2,14),(1,13),(0,12),(2,11),(1,8),(0,7)] (a2 (b7 p9)) s0
lemma gW:J 155686 G 3:=Z (M':=28679) (A':=G) [(2,1),(2,0),(1,17),(0,14),(2,13),(1,12),(0,5)] (a3 (b7 p9)) s0
lemma x3:J 162279 G 6:=b8 cR (F t0 (F g4 (F y9 (F gV (F gW a1))))) eR
lemma Y9:J 637692326 G 6:=Z (M':=162279) (A':=G) [(0,12),(0,6),(2,8),(12,29),(8,17),(5,11),(6,26),(5,1),(2,13),(1,7),(0,25)] (a2 (b6 p9)) x3
lemma z3:J 620759397 G 5:=Z (M':=29127) (A':=G) [(13,14),(14,29),(13,26),(12,24),(7,11),(1,5)] (a3 (b6 p9)) g4
lemma gX:J 637536678 G 4:=Z (M':=145635) (A':=G) [(0,12),(12,6),(6,29),(0,26),(12,25),(6,17),(5,11),(6,8),(5,1),(0,13),(1,7),(0,2)] (a2 (b4 q0)) y9
lemma t1:J 654313959 G 6:=b8 cS (F z3 (F gX a1)) eS
lemma Z0:J 664537536 G 6:=Z (M':=654313959) (A':=G) [(24,25),(0,1),(6,7),(5,23),(2,20),(1,19),(0,18)] (a3 (b4 q0)) t1
lemma Z1:J 647498112 G 5:=Z (M':=29127) (A':=G) [(13,14),(1,0),(14,29),(13,26),(12,25),(0,7),(7,6),(6,23),(2,20),(1,19),(0,11)] (a2 (b5 q0)) g4
lemma gY:J 12483 G 3:=Z (M':=29120) (A':=G) [(7,12),(1,14),(0,8)] (a3 (b5 q0)) v3
lemma Z2:J 79059 G 4:=b8 cT (F gY a1) eT
lemma Z3:J 1835463 G 4:=Z (M':=79059) (A':=G) [(16,20),(13,19),(12,18),(8,10),(2,4)] (a2 (b7 q0)) Z2
lemma gZ:J 119275975 G 5:=b8 cU (F Z3 a1) eU
lemma D0:J 664537575 G 8:=b8 cV (F t1 (F Z0 (F Z1 (F C7 (F D5 (F gZ (F Z3 (F z3 (F C8 a1))))))))) eV
lemma hB:J 9853285 (B 4094) 6:=b8 cW (F (a5 4094 (a4 t0)) a1) eW
lemma Z4:J 637689894 (B 4094) 6:=Z (M':=9318435) (A':=(B 4094)) [(19,18),(18,23),(23,29),(19,26),(18,25),(13,17),(12,14),(1,5),(0,2)] (a3 (b7 q0)) i2
lemma hC:J 630607909 G 6:=Z (M':=162279) (A':=G) [(5,11),(5,0),(5,6),(17,13),(5,1),(13,29),(12,7),(11,26),(0,24),(7,23),(6,20),(5,14),(1,18),(0,8)] (a2 (b6 q0)) x3
lemma D1:J 10117158 G 5:=Z (M':=1863687) (A':=G) [(19,20),(18,23),(0,17),(0,12),(2,13),(1,14),(0,5)] (a3 (b6 q0)) k0
lemma D2:J 10383399 G 7:=b8 cX (F Y1 (F C9 (F D1 (F k0 a1)))) eX
lemma Z5:J 647653760 G 7:=Z (M':=10383399) (A':=G) [(17,5),(5,23),(23,14),(17,2),(17,20),(14,29),(17,13),(14,1),(13,19),(2,26),(2,12),(1,0),(0,18),(5,25),(2,11),(1,8),(0,7)] (a2 (b4 q1)) D2
lemma D3:J 10119552 G 5:=Z (M':=1863687) (A':=G) [(19,20),(18,23),(0,1),(1,2),(2,17),(2,12),(1,13),(0,14),(2,11),(1,8),(0,7)] (a3 (b4 q1)) k0
lemma D4:J 10385856 G 6:=b8 cY (F D3 a1) eY
lemma hE:J 664694784 G 6:=Z (M':=10385856) (A':=G) [(8,11),(17,20),(14,23),(13,19),(12,18),(11,29),(8,26),(7,25),(6,24)] (a2 (b5 q1)) D4
lemma Z6:J 654473664 G 6:=Z (M':=654313959) (A':=G) [(2,5),(0,1),(11,26),(8,29),(7,24),(6,25),(5,17),(2,14),(1,13),(0,12)] (a3 (b5 q1)) t1
lemma Z7:J 664697280 G 8:=b8 cZ (F Z5 (F hE (F Z0 (F Z6 (F D4 a1))))) eZ
lemma Z8:J 9320675 G 6:=Z (M':=654313959) (A':=G) [(23,19),(23,18),(18,17),(23,6),(19,0),(18,24),(17,8),(8,2),(2,26),(8,13),(7,1),(6,25),(1,11),(2,12),(1,5),(0,29)] (a2 (b7 q1)) t1
lemma Z9:J 10385895 G 8:=b8 dA (F D2 (F x3 (F Z8 (F D4 (F t0 (F D3 (F g4 a1))))))) fA
lemma hG:J 596520995 (B 4031) 8:=Z (M':=664535079) (A':=(B 4079)) [(1,25),(1,18),(17,13),(19,0),(18,24),(17,20),(13,2),(2,26),(1,23),(2,12),(1,5),(0,29)] (a3 (b7 q1)) x2
lemma hH:J 1864128 (B 4031) 5:=Z (M':=119275527) (A':=(B 4079)) [(13,12),(13,2),(13,20),(14,26),(14,1),(13,19),(12,25),(2,0),(1,18),(0,24),(2,8),(1,7),(0,6)] (a2 (b6 q1)) C5
lemma hI:J 117469639 G 6:=Z (M':=654313959) (A':=G) [(14,5),(5,29),(5,11),(11,13),(7,24),(5,12),(1,26),(0,8)] (a3 (b6 q1)) t1
lemma hJ:J 587348195 G 6:=Z (M':=654313959) (A':=G) [(17,2),(2,26),(8,13),(6,25),(2,12),(1,11),(0,29)] (a2 (b4 q2)) t1
lemma hO:J 637689894 G 5:=Z (M':=29127) (A':=G) [(8,7),(7,6),(6,2),(2,1),(2,0),(1,29),(8,26),(7,25),(6,17),(0,14),(2,13),(1,12),(0,5)] (a3 (b4 q2)) g4
lemma Aa:J 637692288 G 5:=Z (M':=29127) (A':=G) [(8,7),(8,6),(8,2),(8,1),(8,0),(7,29),(0,14),(8,13),(7,12),(6,26),(2,25),(1,17),(0,11)] (a2 (b5 q2)) g4
lemma Ab:J 654473703 G 8:=b8 dB (F Z6 (F hI (F hJ (F t1 (F Y9 (F x3 (F t0 (F g4 (F Y0 (F hO (F Aa (F z3 a1)))))))))))) fB
lemma hQ:J 9853248 G 4:=Z (M':=145635) (A':=G) [(5,17),(5,11),(17,0),(11,12),(0,23),(12,6),(11,1),(0,13),(6,20),(6,7),(5,18),(1,14),(0,8)] (a3 (b5 q2)) y9
lemma hU:J 9853285 (B 4031) 6:=b8 dC (F (a5 4031 (a4 C9)) (F (a5 4031 (a4 t0)) (F (a5 4031 (a4 hQ)) a1))) fC
lemma hV:J 647651366 G 7:=Z (M':=10383399) (A':=G) [(17,23),(23,14),(17,2),(17,20),(14,29),(17,13),(14,1),(13,19),(5,26),(5,12),(2,0),(1,18),(0,25)] (a2 (b7 q2)) D2
lemma Tz:N 664697319 (B 4073) 10 []:=e5 Un (F gI a1) Qx
lemma Ua:N 664697319 (B 4075) 10 [4032]:=e5 Uo (F (a8 (a3 (b7 q2)) Y5) a1) Qy
lemma Ub:N 664697319 (B 4075) 10 []:=g0 4032 (a2 (b6 q2)) Tz Ua
lemma Uc:N 664697319 (B 4076) 10 [258048]:=e5 Up (F (a8 (a3 (b6 q2)) Y7) a1) Qz
lemma Ud:N 664697319 (B 4077) 10 [63,258048]:=e5 Uq (F Y7 a1) Ra
lemma Ue:N 664697319 (B 4077) 10 [258048]:=g0 63 (a2 (b4 q3)) Uc Ud
lemma Uf:N 664697319 (B 4079) 10 [4032,258048]:=e5 Ur (F x2 a1) Rb
lemma Ug:N 664697319 (B 4079) 10 [258048]:=g0 4032 (a3 (b4 q3)) Ue Uf
lemma Uh:N 664697319 (B 4079) 10 []:=g0 258048 (a2 (b5 q3)) Ub Ug
lemma Ui:N 664697319 (B 2039) 10 [1056964608]:=e5 Us (F (a8 (a3 (b5 q3)) C4) a1) Rc
lemma Im:N 664697319 (B 2043) 10 [16515072,1056964608]:=e5 Nz (F (a8 (a2 (b7 q3)) Y5) a1) Hd
lemma In:N 664697319 (B 2047) 10 [258048,16515072,1056964608]:=e5 Oa (F C4 (F gS (F gT (F gU (F (a5 2047 (a4 Y9)) a1))))) He
lemma Io:N 664697319 (B 2047) 10 [16515072,1056964608]:=g0 258048 (a3 (b7 q3)) Im In
lemma Ip:N 664697319 (B 2047) 10 [1056964608]:=g0 16515072 (a2 (b6 q3)) Ui Io
lemma Iq:N 664697319 (B 4094) 10 [34905131040,1056964608]:=e5 Ob (F (a5 4094 (a4 D0)) (F Al (F hB (F s1 (F Z4 (F (a5 4094 (a4 hC)) a1)))))) Hf
lemma Ir:N 664697319 (B 4031) 10 [63,34905131040,1056964608]:=e5 Oc (F (a5 4031 (a4 Z7)) (F (a5 4031 (a4 Z9)) (F hG (F hH (F (a5 4031 (a4 Ab)) (F (a5 4031 (a4 D0)) (F hU (F (a5 4031 (a4 g4)) a1)))))))) Hg
lemma Is:N 664697319 G 10 [1090785345,63,34905131040,1056964608]:=e5 Od (F Z5 (F Z9 (F hV (F D0 (F Ab (F Z8 (F t0 (F Z7 (F D3 (F g4 (F D1 (F k0 (F Aa (F Z1 a1)))))))))))))) Hh
lemma It:N 664697319 G 10 [63,34905131040,1056964608]:=g0 1090785345 (a3 (b6 q3)) Ir Is
lemma Iu:N 664697319 G 10 [34905131040,1056964608]:=g0 63 (a2 (b4 q4)) Iq It
lemma Iv:N 664697319 G 10 [1056964608]:=g0 34905131040 (a3 (b4 q4)) Ip Iu
lemma Iw:N 664697319 G 10 []:=g0 1056964608 (a2 (b5 q4)) Uh Iv
lemma f5:J 664697319 G 10:=q7 Iw
lemma g2:J 732871403 G 10:=Z (M':=664697319) (A':=G) [(26,27),(20,21),(14,15),(8,9),(2,3)] (a3 (b5 q4)) f5
lemma hW:J 22548665664 (B 4063) 6:=Z (M':=1863687) (A':=(B 4094)) [(1,34),(2,32),(0,30),(13,16),(2,19),(1,20),(0,18),(2,10),(1,8),(0,6)] (a2 (b7 q4)) s1
lemma hX:J 20401173696 (B 4063) 6:=Z (M':=1863687) (A':=(B 4094)) [(1,2),(2,34),(1,31),(0,30),(1,19),(1,16),(2,20),(0,18),(2,13),(1,14),(0,12),(2,10),(1,7),(0,6)] (a3 (b7 q4)) s1
lemma l3:J 20401172499 (B 4094) 5:=b8 dD a1 fD
lemma hY:J 23622411648 (B 4063) 5:=Z (M':=20401172499) (A':=(B 4094)) [(1,0),(4,32),(1,31),(0,34),(4,30),(0,14),(4,13),(1,16),(0,12),(4,10),(1,8),(0,7)] (a2 (b6 q4)) l3
lemma x4:J 24696157632 (B 4063) 8:=b8 dE (F hW (F hX (F hY a1))) fE
lemma hZ:J 54525952050 (B 3071) 6:=Z (M':=1863687) (A':=(B 4094)) [(19,1),(1,20),(13,2),(1,14),(20,35),(19,34),(2,31),(14,29),(13,28),(1,25),(2,18),(2,5),(1,12),(0,4)] (a3 (b6 q4)) s1
lemma Ac:J 22906404864 (B 3071) 6:=Z (M':=1863687) (A':=(B 4094)) [(1,19),(1,0),(0,18),(1,12),(0,2),(19,34),(18,14),(14,32),(13,30),(12,28),(2,26),(1,24),(0,22)] (a2 (b4 n1)) s1
lemma z4:J 13578291 (B 4094) 7:=b8 dF (F i2 a1) fF
lemma iA:J 956305017 (B 4079) 7:=Z (M':=13578291) (A':=(B 4094)) [(0,5),(5,29),(4,28),(1,27),(0,24),(0,11),(4,10),(1,9),(5,6),(11,18),(10,22),(9,19),(6,23),(5,12),(4,16),(1,13),(1,3),(0,17)] (a3 (b4 n1)) z4
lemma iB:J 52626395136 (B 3071) 6:=Z (M':=1863687) (A':=(B 4094)) [(19,1),(13,18),(1,35),(19,34),(18,12),(1,20),(0,2),(12,30),(13,23),(12,14),(2,22),(1,17),(0,16)] (a2 (b5 n1)) s1
lemma iC:J 53700201600 (B 3071) 6:=Z (M':=1863687) (A':=(B 4094)) [(13,19),(13,14),(19,35),(19,20),(1,34),(14,31),(13,23),(2,22),(2,12),(1,0),(0,18),(2,11),(1,10),(0,7)] (a3 (b5 n1)) s1
lemma iD:J 22548665664 (B 3071) 6:=Z (M':=1863687) (A':=(B 4094)) [(1,34),(19,32),(13,30),(13,0),(0,18),(13,16),(1,20),(0,14),(2,10),(1,8),(0,6)] (a2 (b7 n1)) s1
lemma iE:J 20401173696 (B 3071) 6:=Z (M':=1863687) (A':=(B 4094)) [(1,13),(13,34),(19,31),(1,30),(2,16),(13,20),(2,14),(2,0),(1,18),(0,12),(2,10),(1,7),(0,6)] (a3 (b7 n1)) s1
lemma Yl:J 23622411648 (B 3071) 5:=Z (M':=20401172499) (A':=(B 4094)) [(1,31),(31,13),(1,32),(13,4),(4,34),(13,16),(4,14),(4,0),(1,30),(0,12),(4,10),(1,8),(0,7)] (a2 (b6 n1)) l3
lemma C1:J 24696157632 (B 3071) 8:=b8 Vn (F iD (F iE (F Yl a1))) Wz
lemma Ym:J 23991418902 (B 3071) 6:=Z (M':=1863687) (A':=(B 4094)) [(1,0),(13,18),(0,34),(19,32),(18,31),(1,28),(13,26),(12,25),(0,2),(2,20),(1,14),(0,4)] (a3 (b6 n1)) s1
lemma Yn:J 52626194481 (B 3071) 6:=Z (M':=1863687) (A':=(B 4094)) [(1,19),(13,12),(12,0),(0,35),(19,34),(1,30),(13,23),(12,22),(1,14),(1,2),(2,5),(1,4),(0,20)] (a2 (b4 n2)) s1
lemma Yo:J 855846963 (B 4094) 7:=Z (M':=13578291) (A':=(B 4094)) [(19,23),(23,29),(22,28),(19,25),(18,24),(13,17),(1,5)] (a3 (b4 n2)) z4
lemma T9:J 57358 G 3:=Z (M':=28679) (A':=G) [(14,12),(12,15),(2,0),(0,3)] (a2 (b5 n2)) s0
lemma m2:J 32212377630 (B 3326) 7:=b8 Vo (F (a5 3326 (a4 T9)) a1) Xa
lemma Yp:J 65446871040 (B 3295) 7:=Z (M':=32212377630) (A':=(B 3326)) [(4,1),(1,3),(1,2),(3,35),(13,15),(13,14),(4,34),(3,31),(2,33),(1,32),(16,29),(15,28),(14,27),(13,26),(4,23),(3,22),(2,21),(1,20)] (a3 (b5 n2)) m2
lemma Yq:J 637689894 (B 3838) 7:=b8 Vp (F (a5 3838 (a4 Y6)) a1) Xb
lemma U0:J 637692288 (B 3839) 6:=Z (M':=9318435) (A':=(B 4094)) [(17,5),(5,23),(23,29),(17,26),(5,25),(17,13),(5,1),(13,19),(5,14),(5,12),(1,0),(0,18),(5,11),(1,8),(0,7)] (a2 (b7 n2)) i2
lemma U1:J 117469632 (B 3839) 5:=Z (M':=9177315) (A':=(B 4094)) [(5,23),(23,26),(5,25),(11,24),(11,1),(5,19),(1,7),(11,14),(7,18),(5,13),(1,12),(0,8)] (a3 (b7 n2)) Y8
lemma Yr:J 117469191 G 4:=Z (M':=145635) (A':=G) [(11,6),(6,26),(6,5),(11,25),(7,24),(6,14),(5,2),(2,17),(1,12),(0,13)] (a2 (b6 n2)) y9
lemma Ys:J 117469639 (B 3311) 7:=b8 Vq (F (a8 (a3 (b6 n2)) U1) (F (a5 3311 (a4 Yr)) a1)) Xc
lemma Yt:J 117469639 (B 3823) 7:=Z (M':=117469639) (A':=(B 3311)) [] (a2 (b4 n3)) Ys
lemma U2:J 620759397 (B 4079) 6:=Z (M':=9318435) (A':=(B 4094)) [(0,5),(5,29),(1,26),(0,24),(0,11),(1,8),(5,6),(11,18),(8,19),(6,23),(5,12),(1,13),(1,2),(0,17)] (a3 (b4 n3)) i2
lemma Yu:J 620910949 G 6:=Z (M':=162279) (A':=G) [(5,11),(17,13),(5,1),(13,29),(11,7),(11,12),(7,26),(5,14),(1,24),(0,8)] (a2 (b5 n3)) x3
lemma Hv:N 654473703 (B 3838) 9 []:=e5 Np (F Yq a1) Gt
lemma Hw:N 654473703 (B 3823) 9 [63]:=e5 Nq (F (a8 (a3 (b5 n3)) U0) (F Yt (F (a8 (a2 (b7 n3)) C6) (F (a8 (a3 (b7 n3)) U2) a1)))) Gu
lemma Hx:N 654473703 (B 3839) 9 [1056964608,63]:=e5 Nr (F U0 (F C6 (F (a5 3839 (a4 t0)) (F (a5 3839 (a4 g4)) (F U1 (F (a5 3839 (a4 Yu)) (F (a5 3839 (a4 z3)) a1))))))) Gv
lemma Hy:N 654473703 (B 3839) 9 [63]:=g0 1056964608 (a2 (b6 n3)) Hw Hx
lemma Hz:N 654473703 (B 3839) 9 []:=g0 63 (a3 (b6 n3)) Hv Hy
lemma U3:J 654473703 (B 3839) 9:=q7 Hz
lemma Yv:J 41439879206 (B 3839) 7:=Z (M':=13578291) (A':=(B 4094)) [(4,22),(4,17),(16,5),(5,23),(23,35),(22,32),(17,31),(4,29),(17,13),(16,26),(4,1),(13,19),(5,25),(5,12),(4,14),(1,18),(0,2)] (a2 (b4 n4)) z4
lemma Yw:J 41439881600 (B 3839) 7:=Z (M':=13578291) (A':=(B 4094)) [(16,4),(16,22),(16,17),(16,5),(4,23),(23,35),(22,32),(17,31),(5,29),(17,13),(16,26),(5,1),(13,19),(4,25),(4,12),(1,0),(0,18),(5,14),(4,11),(1,8),(0,7)] (a3 (b4 n4)) z4
lemma y8:J 95703 G 6:=b8 Vr (F g4 (F Z2 a1)) Xd
lemma U4:J 7516221895 G 6:=Z (M':=95703) (A':=G) [(4,16),(4,10),(16,32),(10,31),(7,12),(4,30),(1,14),(0,8)] (a2 (b5 n4)) y8
lemma Yx:J 39728601445 G 6:=Z (M':=95703) (A':=G) [(4,13),(16,35),(13,32),(4,7),(4,12),(10,30),(7,17),(1,14),(4,11),(1,5),(0,8)] (a3 (b5 n4)) y8
lemma Yy:J 40349206885 G 6:=Z (M':=95703) (A':=G) [(4,10),(4,13),(10,1),(16,35),(1,32),(13,30),(4,29),(4,12),(10,26),(7,24),(1,14),(4,11),(1,5),(0,8)] (a2 (b7 n4)) y8
lemma Yz:J 42530404839 (B 3327) 10:=b8 Vs (F (a8 (a3 (b7 n4)) U3) (F (a8 (a2 (b6 n4)) Yv) (F (a8 (a3 (b6 n4)) Yw) (F (a5 3327 (a4 U4)) (F (a5 3327 (a4 Yx)) (F (a5 3327 (a4 Yy)) a1)))))) Xe
lemma Za:J 46892497643 (B 3327) 10:=Z (M':=42530404839) (A':=(B 3327)) [(32,33),(26,27),(14,15),(8,9),(2,3)] (a2 (b4 n5)) Yz
lemma Zb:J 64424755260 (B 3295) 7:=Z (M':=32212377630) (A':=(B 3326)) [(4,35),(16,13),(13,17),(1,34),(4,31),(3,33),(2,32),(1,5)] (a3 (b4 n5)) m2
lemma Zc:J 32212379520 (B 3295) 7:=Z (M':=32212377630) (A':=(B 3326)) [(13,16),(4,31),(3,33),(2,32),(1,34),(4,10),(3,9),(2,8),(1,7)] (a2 (b5 n5)) m2
lemma Zd:J 119275975 (B 3311) 7:=b8 Vt (F (a8 (a3 (b5 n5)) C5) a1) Xf
lemma Ze:J 647498112 (B 4079) 6:=Z (M':=9318435) (A':=(B 4094)) [(0,5),(0,12),(12,13),(1,17),(5,29),(17,26),(13,25),(12,20),(5,18),(1,19),(0,23),(5,11),(1,8),(0,7)] (a2 (b7 n5)) i2
lemma Zf:J 664537575 (B 3311) 10:=b8 Vu (F (a8 (a2 (b4 j8)) x2) (F Zd (F (a8 (a3 (b7 n5)) Ze) (F (a8 (a2 (b6 n5)) X8) (F (a8 (a3 (b6 n5)) U2) (F (a8 (a2 (b4 n6)) X7) a1)))))) Xg
lemma x1:J 55848419328 (B 3319) 7:=b8 Vv a1 Xh
lemma U5:J 56720621568 (B 3319) 7:=Z (M':=55848419328) (A':=(B 3319)) [(17,29),(16,28),(14,26)] (a3 (b4 n6)) x1
lemma Zg:J 14377014 (B 4094) 6:=b8 Vw (F (a5 4094 (a4 D1)) a1) Xi
lemma Zh:J 23997276160 (B 3839) 6:=Z (M':=14377014) (A':=(B 4094)) [(2,20),(20,17),(2,5),(14,23),(23,34),(20,4),(16,22),(17,32),(16,13),(14,1),(13,19),(5,31),(4,28),(2,26),(1,25)] (a2 (b5 n6)) Zg
lemma Zi:J 647651328 (B 4087) 6:=Z (M':=1863687) (A':=(B 4094)) [(13,14),(13,0),(0,2),(14,29),(0,19),(14,18),(13,20),(12,26),(2,25),(1,23),(0,17)] (a3 (b5 n6)) s1
lemma Zj:J 58902405120 (B 3319) 10:=b8 Vx (F U5 (F (a8 (a2 (b7 n6)) Zh) (F x1 (F (a8 (a3 (b7 n6)) Zi) a1)))) Xj
lemma U6:J 721599211 (B 3583) 9:=Z (M':=654473703) (A':=(B 3839)) [(26,27),(14,15),(8,9),(2,3)] (a2 (b6 n6)) U3
lemma Zk:J 29127 (B 4091) 6:=Z (M':=9318435) (A':=(B 4094)) [(14,6),(14,1),(1,0),(1,5),(8,19),(7,18),(6,23),(5,2),(2,13),(1,12),(0,17)] (a3 (b6 n6)) i2
lemma Zl:J 1864128 (B 4093) 5:=b8 Vy (F (a5 4093 (a4 v3)) a1) Xk
lemma Zm:J 1864128 (B 4091) 5:=Z (M':=1864128) (A':=(B 4093)) [(19,20),(8,13),(7,14),(6,12)] (a2 (b4 n7)) Zl
lemma Zn:J 1864135 (B 3323) 8:=b8 Vz (F (a8 (a3 (b4 n7)) Zk) (F (a5 3323 (a4 k0)) (F (a8 (a2 (b5 n7)) Zm) a1))) Xl
lemma Zo:J 170601 (B 4091) 6:=Z (M':=9318435) (A':=(B 4094)) [(11,9),(15,1),(1,6),(11,18),(9,19),(6,23),(5,12),(1,13),(1,3),(0,17)] (a3 (b5 n7)) i2
lemma U7:J 732868651 (B 3327) 9:=Z (M':=664694823) (A':=(B 3327)) [(26,27),(20,21),(14,15),(2,3)] (a2 (b7 n7)) Y4
lemma Zp:J 11182122 (B 4091) 6:=Z (M':=1863687) (A':=(B 4094)) [(18,19),(19,23),(19,20),(18,21),(0,1),(1,17),(0,2),(2,15),(2,12),(0,13),(2,5),(1,14),(0,3)] (a3 (b7 n7)) s1
lemma Zq:J 10117158 (B 4091) 6:=Z (M':=1863687) (A':=(B 4094)) [(19,20),(18,23),(0,17),(0,12),(2,13),(1,14),(0,5)] (a2 (b6 n7)) s1
lemma Zr:J 11714560 G 3:=Z (M':=28679) (A':=G) [(2,0),(1,13),(0,14),(14,12),(13,23),(12,21),(2,20),(1,17),(0,15)] (a3 (b6 n7)) s0
lemma Zs:J 180268 G 3:=Z (M':=28679) (A':=G) [(14,12),(13,17),(12,15),(2,0),(1,5),(0,3)] (a2 (b4 n8)) s0
lemma Zt:J 12247086 (B 4091) 7:=b8 Wa (F Zp (F Zq (F (a5 4091 (a4 Zr)) (F (a5 4091 (a4 T9)) (F (a5 4091 (a4 Zs)) a1))))) Xm
lemma Zu:J 12249984 (B 4091) 7:=Z (M':=12247086) (A':=(B 4091)) [(5,11),(3,9),(2,8),(1,7)] (a3 (b4 n8)) Zt
lemma Zv:J 64424759040 (B 3325) 7:=Z (M':=32212377630) (A':=(B 3326)) [(31,35),(13,17),(1,4),(1,3),(1,2),(4,11),(3,10),(2,9),(1,8)] (a2 (b5 n8)) m2
lemma Zw:J 65431146240 (B 3325) 7:=Z (M':=32212377630) (A':=(B 3326)) [(31,35),(13,16),(13,15),(13,14),(16,29),(15,28),(14,27),(13,26),(1,4),(1,3),(1,2),(4,11),(3,10),(2,9),(1,8)] (a3 (b5 n8)) m2
lemma Zx:J 32212379520 (B 3325) 7:=Z (M':=32212377630) (A':=(B 3326)) [(4,10),(3,9),(2,8),(1,7)] (a2 (b7 n8)) m2
lemma Zy:J 151589 G 3:=Z (M':=28679) (A':=G) [(13,17),(1,5)] (a3 (b7 n8)) s0
lemma Zz:J 620757029 G 3:=Z (M':=28679) (A':=G) [(13,14),(14,29),(13,26),(12,24),(1,5)] (a2 (b6 n8)) s0
lemma U8:J 654471207 (B 4094) 7:=b8 Wb (F Z4 (F Aj (F (a5 4094 (a4 Zy)) (F (a5 4094 (a4 s0)) (F (a5 4094 (a4 Zz)) a1))))) Xn
lemma aA:J 771943296 (B 4093) 7:=Z (M':=654471207) (A':=(B 4094)) [(26,24),(24,27),(14,12),(12,15),(0,1),(5,11),(2,9),(1,8),(0,7)] (a3 (b6 n8)) U8
lemma aB:J 771940398 (B 4094) 7:=Z (M':=654471207) (A':=(B 4094)) [(26,24),(24,27),(14,12),(12,15),(2,0),(0,3)] (a2 (b4 n9)) U8
lemma aC:J 64424755260 (B 3326) 7:=Z (M':=32212377630) (A':=(B 3326)) [(31,35),(13,17),(1,5)] (a3 (b4 n9)) m2
lemma aD:J 65431142460 (B 3326) 7:=Z (M':=32212377630) (A':=(B 3326)) [(31,35),(13,16),(13,15),(13,14),(16,29),(15,28),(14,27),(13,26),(1,5)] (a2 (b5 n9)) m2
lemma aE:J 55848419328 (B 3295) 7:=Z (M':=55848419328) (A':=(B 3319)) [(23,34),(22,35),(20,32),(16,17)] (a3 (b5 n9)) x1
lemma aF:J 55834787892 (B 3839) 5:=Z (M':=20401172499) (A':=(B 4094)) [(16,35),(4,32),(16,31),(13,17),(1,14),(1,12),(4,30),(1,5),(0,2)] (a2 (b7 n9)) l3
lemma aG:J 23622410262 (B 3839) 5:=Z (M':=20401172499) (A':=(B 4094)) [(4,32),(16,31),(1,14),(4,30),(1,12),(0,2)] (a3 (b7 n9)) l3
lemma aH:J 20406075411 (B 4094) 5:=Z (M':=20401172499) (A':=(B 4094)) [(16,22),(13,19),(12,18)] (a2 (b6 n9)) l3
lemma aI:J 24702091287 (B 4094) 6:=b8 Wc (F aH a1) Xo
lemma aJ:J 23628177430 (B 3839) 6:=Z (M':=24702091287) (A':=(B 4094)) [(4,22),(4,16),(22,32),(2,20),(16,31),(14,1),(2,19),(4,30),(2,0),(1,18),(0,13)] (a3 (b6 n9)) aI
lemma aK:J 23622410262 (B 4094) 5:=Z (M':=20401172499) (A':=(B 4094)) [(30,32),(12,14),(0,2)] (a2 (b4 o2)) l3
lemma aL:J 24696156183 (B 4094) 6:=b8 Wd (F aK (F l3 (F (a5 4094 (a4 s0)) a1))) Xp
lemma aM:J 55848419380 (B 3839) 6:=Z (M':=24696156183) (A':=(B 4094)) [(16,35),(4,23),(23,14),(14,32),(14,13),(16,31),(14,1),(13,22),(2,20),(2,12),(4,30),(2,0),(1,17),(0,5)] (a3 (b4 o2)) aL
lemma aN:J 55848419328 (B 3839) 5:=Z (M':=20401172499) (A':=(B 4094)) [(16,35),(4,32),(4,12),(12,30),(4,0),(0,13),(16,31),(0,1),(13,23),(12,22),(4,20),(1,17),(0,14)] (a2 (b5 o2)) l3
lemma Ia:N 57996435510 (B 3295) 9 []:=e5 Ns (F aE a1) Gw
lemma Ib:N 57996435510 (B 3319) 9 [67645734912]:=e5 Nt (F x1 a1) Gx
lemma Ic:N 57996435510 (B 3327) 9 [16515072,67645734912]:=e5 Nu (F (a8 (a2 (b5 j8)) Y3) (F (a8 (a3 (b5 o2)) aF) (F (a8 (a2 (b7 o2)) aG) (F (a8 (a3 (b7 o2)) aJ) (F (a8 (a2 (b6 o2)) aM) (F (a8 (a3 (b6 o2)) aN) a1)))))) Gy
lemma Id:N 57996435510 (B 3327) 9 [67645734912]:=g0 16515072 (a2 (b4 o3)) Ib Ic
lemma Ie:N 57996435510 (B 3327) 9 []:=g0 67645734912 (a3 (b4 o3)) Ia Id
lemma aO:J 57996435510 (B 3327) 9:=q7 Ie
lemma aP:J 62292471424 (B 3327) 9:=Z (M':=57996435510) (A':=(B 3327)) [(32,33),(20,21),(14,15),(5,11),(4,10),(2,9),(1,7)] (a2 (b5 o3)) aO
lemma aQ:J 56706990132 (B 3295) 7:=Z (M':=55848419328) (A':=(B 3319)) [(22,23),(23,16),(22,17),(20,14),(23,29),(22,28),(20,26),(17,5),(16,4),(14,2),(5,34),(4,35),(2,32)] (a3 (b5 o3)) x1
lemma aR:J 20401095891 G 5:=Z (M':=1863687) (A':=G) [(1,0),(1,2),(0,34),(2,31),(1,30),(10,7),(7,6),(10,13),(7,12),(6,14),(2,19),(2,4),(1,18),(0,20)] (a2 (b7 o3)) k0
lemma aS:J 22548665664 G 5:=Z (M':=1863687) (A':=G) [(1,34),(2,32),(0,30),(13,16),(2,19),(1,20),(0,18),(2,10),(1,8),(0,6)] (a3 (b7 o3)) k0
lemma aT:J 22548664320 G 3:=Z (M':=28679) (A':=G) [(1,0),(0,13),(13,34),(2,32),(1,30),(0,16)] (a2 (b6 o3)) s0
lemma U9:J 24696156183 G 5:=b8 We (F aT (F s0 a1)) Xq
lemma aU:J 23622411670 G 5:=Z (M':=24696156183) (A':=G) [(4,10),(16,31),(1,8),(10,32),(8,2),(2,14),(4,30),(2,0),(1,12),(0,7)] (a3 (b6 o3)) U9
lemma aV:J 20401173696 G 5:=Z (M':=1863687) (A':=G) [(1,2),(2,34),(1,31),(0,30),(1,19),(1,16),(2,20),(0,18),(2,13),(1,14),(0,12),(2,10),(1,7),(0,6)] (a2 (b4 o5)) k0
lemma C2:J 24696157655 G 8:=b8 Wf (F U4 (F y8 (F aR (F aS (F U9 (F aU (F aV (F s0 a1)))))))) Xr
lemma V0:J 57811402805 G 8:=Z (M':=24696157655) (A':=G) [(31,35),(13,16),(13,14),(7,10),(7,8),(16,29),(14,28),(13,26),(12,24),(10,23),(8,22),(7,20),(6,18),(1,5)] (a3 (b4 o5)) C2
lemma aW:J 58902183990 G 8:=Z (M':=24696157655) (A':=G) [(31,30),(30,35),(13,16),(13,14),(1,4),(1,2),(1,0),(16,29),(14,28),(13,26),(12,25),(4,23),(2,22),(0,20),(1,19),(0,7),(4,10),(2,8),(1,6),(0,5)] (a2 (b5 o5)) C2
lemma aX:J 56706990132 (B 3839) 5:=Z (M':=20401172499) (A':=(B 4094)) [(16,35),(4,32),(16,13),(13,31),(16,29),(13,28),(1,26),(1,12),(4,30),(1,5),(0,2)] (a3 (b5 o5)) l3
lemma aY:J 23991418902 G 5:=Z (M':=1863687) (A':=G) [(1,2),(1,0),(13,14),(2,34),(0,32),(1,31),(14,28),(13,26),(12,25),(0,19),(2,20),(1,18),(0,4)] (a2 (b7 o5)) k0
lemma aZ:J 56720621568 (B 3839) 5:=Z (M':=20401172499) (A':=(B 4094)) [(16,35),(4,32),(16,13),(13,31),(4,1),(4,12),(1,30),(16,29),(13,28),(12,26),(4,23),(1,22),(0,20)] (a3 (b7 o5)) l3
lemma bA:J 22906404864 G 5:=Z (M':=1863687) (A':=G) [(1,0),(1,13),(2,14),(1,12),(0,19),(19,34),(14,32),(13,30),(12,28),(2,26),(1,24),(0,22)] (a2 (b6 o5)) k0
lemma If:N 59992965175 (B 3311) 10 []:=e5 Nv (F (a8 (a2 (b4 j8)) x2) a1) Gz
lemma Ig:N 59992965175 (B 3319) 10 [1056964608]:=e5 Nw (F U5 a1) Ha
lemma Ih:N 59992965175 (B 3295) 10 [16515072,1056964608]:=e5 Nx (F aQ a1) Hb
lemma Ii:N 59992965175 (B 3327) 10 [67645734912,16515072,1056964608]:=e5 Ny (F (a8 (a3 (b4 j8)) Y2) (F (a5 3327 (a4 V0)) (F (a5 3327 (a4 aW)) (F (a5 3327 (a4 C7)) (F (a8 (a3 (b6 o5)) aX) (F (a5 3327 (a4 C8)) (F (a5 3327 (a4 aY)) (F (a8 (a2 (b4 o7)) aZ) (F (a5 3327 (a4 bA)) a1))))))))) Hc
lemma Ij:N 59992965175 (B 3327) 10 [16515072,1056964608]:=g0 67645734912 (a3 (b4 o7)) Ih Ii
lemma Ik:N 59992965175 (B 3327) 10 [1056964608]:=g0 16515072 (a2 (b5 o7)) Ig Ij
lemma Il:N 59992965175 (B 3327) 10 []:=g0 1056964608 (a3 (b5 o7)) If Ik
lemma bB:J 59992965175 (B 3327) 10:=q7 Il
lemma bC:J 64356089915 (B 3327) 10:=Z (M':=59992965175) (A':=(B 3327)) [(32,33),(26,27),(20,21),(2,3)] (a2 (b7 o7)) bB
lemma bD:J 27269529600 (B 4063) 6:=Z (M':=1863687) (A':=(B 4094)) [(1,2),(2,0),(2,14),(2,12),(1,19),(0,20),(20,34),(19,33),(14,30),(13,28),(12,27),(2,24),(1,22),(0,21)] (a3 (b7 o7)) s1
lemma bE:J 28353601536 (B 4063) 6:=Z (M':=1863687) (A':=(B 4094)) [(1,0),(0,2),(2,13),(2,14),(13,34),(1,33),(0,31),(1,19),(0,18),(14,28),(13,20),(12,27),(2,25),(1,16),(0,15)] (a2 (b6 o7)) s1
lemma bF:J 26843649600 (B 4063) 6:=Z (M':=1863687) (A':=(B 4094)) [(1,34),(2,33),(0,30),(13,14),(14,16),(13,15),(2,19),(1,20),(0,18),(2,10),(1,9),(0,6)] (a3 (b6 o7)) s1
lemma Rp:N 68719476735 (B 2015) 13 (B 2015):=b3 Lk (F (a8 (a2 (b4 p0)) f7) (F (a8 (a3 (b4 p0)) C4) (F (a8 (a2 (b5 p0)) gG) a1))) Op
lemma Rq:N 68719476735 (B 2031) 13 (B 2031):=b3 Ll (F (a5 2031 (a4 f5)) a1) Oq
lemma Rr:N 68719476735 (B 2039) 13 (B 2039):=b3 Lm (F (a5 2039 (a4 f5)) a1) Os
lemma Rs:N 68719476735 (B 2043) 13 (B 2043):=b3 Ln (F (a5 2043 (a4 g2)) a1) Ot
lemma Rt:N 68719476735 (B 2045) 13 (B 2045):=b3 Lo (F (a5 2045 (a4 f5)) a1) Ou
lemma Ru:N 68719476735 (B 2046) 13 (B 2046):=b3 Lp (F (a5 2046 (a4 f5)) a1) Ov
lemma Rv:N 68719476735 (B 2047) 13 (B 2047):=b3 Lq (F (a5 2047 (a4 f5)) a1) Ow
lemma Rw:N 68719476735 (B 3039) 13 (B 3039):=b3 Lr (F (a8 (a3 (b5 p0)) x4) a1) Ox
lemma Rx:N 68719476735 (B 3055) 13 (B 3055):=b3 Ls (F (a8 (a2 (b7 p0)) hZ) (F (a8 (a3 (b7 p0)) Ac) (F (a8 (a2 (b6 p0)) iA) a1))) Oy
lemma Ry:N 68719476735 (B 3063) 13 (B 3063):=b3 Lt (F (a8 (a3 (b6 p0)) iB) (F (a8 (a2 (b4 p3)) iC) (F (a8 (a3 (b4 p3)) Ac) (F (a5 3063 (a4 f5)) a1)))) Oz
lemma Rz:N 68719476735 (B 3067) 13 (B 3067):=b3 Lu (F (a8 (a2 (b5 p3)) C1) a1) Pa
lemma Sa:N 68719476735 (B 3069) 13 (B 3069):=b3 Lv (F (a8 (a3 (b5 p3)) C1) a1) Pb
lemma Sb:N 68719476735 (B 3070) 13 (B 3070):=b3 Lw (F (a8 (a2 (b7 p3)) Ym) (F (a8 (a3 (b7 p3)) Yn) (F (a8 (a2 (b6 p3)) Yo) a1))) Pc
lemma Sc:N 68719476735 (B 3071) 13 (B 3071):=b3 Lx (F C1 a1) Pd
lemma Sd:N 68719476735 (B 3295) 13 (B 3295):=b3 Ly (F Yp (F (a8 (a3 (b6 p3)) Za) (F Zb (F Zc a1)))) Pe
lemma Se:N 68719476735 (B 3311) 13 (B 3311):=b3 Lz (F Zf a1) Pf
lemma Sf:N 68719476735 (B 3319) 13 (B 3319):=b3 Ma (F Zj a1) Pg
lemma Sg:N 68719476735 (B 3323) 13 (B 3323):=b3 Mb (F (a8 (a2 (b4 p4)) U6) (F Zn (F (a8 (a3 (b4 p4)) Zo) (F (a8 (a2 (b5 p4)) U7) (F (a8 (a3 (b5 p4)) Zu) a1))))) Ph
lemma Sh:N 68719476735 (B 3325) 13 (B 3325):=b3 Mc (F Zv (F Zw (F Zx (F (a8 (a2 (b7 p4)) aA) a1)))) Pi
lemma Si:N 68719476735 (B 3326) 13 (B 3326):=b3 Md (F (a8 (a3 (b7 p4)) aB) (F aC (F aD (F m2 a1)))) Pj
lemma Sj:N 68719476735 (B 3327) 13 (B 3327):=An (k:=10) Me (F U7 (F (a8 (a2 (b6 p4)) U6) (F aP (F bC (F (a5 3327 (a4 V0)) (F (a5 3327 (a4 C2)) a1)))))) (a3 (b6 p4)) Pk
lemma Sk:N 68719476735 (B 3551) 13 (B 3551):=b3 Mf (F (a8 (b4 u0) bD) (F (a8 (a2 (b5 u0)) bE) (F (a8 (a3 (b5 u0)) bF) (F (a5 3551 (a4 g2)) a1)))) Pl
lemma Sl:N 68719476735 (B 3567) 13 (B 3567):=b3 Mg (F (a5 3567 (a4 g2)) a1) Pm
lemma Sm:N 68719476735 (B 3575) 13 (B 3575):=b3 Mh (F (a5 3575 (a4 g2)) a1) Pn
lemma Sn:N 68719476735 (B 3579) 13 (B 3579):=b3 Mi (F (a5 3579 (a4 g2)) a1) Po
lemma So:N 68719476735 (B 3581) 13 (B 3581):=b3 Mj (F (a5 3581 (a4 g2)) a1) Pp
lemma Sp:N 68719476735 (B 3582) 13 (B 3582):=b3 Mk (F (a5 3582 (a4 g2)) a1) Pq
lemma Sq:N 68719476735 (B 3583) 13 (B 3583):=b3 Ml (F (a5 3583 (a4 g2)) a1) Pr
lemma Sr:N 68719476735 (B 3807) 13 (B 3807):=b3 Mm (F (a8 (b7 u0) x4) a1) Ps
lemma Ss:N 68719476735 (B 3823) 13 (B 3823):=b3 Mn (F (a5 3823 (a4 f5)) a1) Pt
lemma Su:N 68719476735 (B 3831) 13 (B 3831):=b3 Mo (F (a5 3831 (a4 f5)) a1) Pu
lemma Sv:N 68719476735 (B 3835) 13 (B 3835):=b3 Mp (F (a5 3835 (a4 f5)) a1) Pv
lemma Sw:N 68719476735 (B 3837) 13 (B 3837):=b3 Mq (F (a5 3837 (a4 f5)) a1) Pw
lemma Sx:N 68719476735 (B 3838) 13 (B 3838):=b3 Mr (F (a5 3838 (a4 f5)) a1) Px
lemma Sy:N 68719476735 (B 3839) 13 (B 3839):=b3 Ms (F (a5 3839 (a4 f5)) a1) Py
lemma Sz:N 68719476735 (B 3935) 13 (B 3935):=b3 Mt (F (a8 (a2 (b6 u0)) x4) a1) Pz
lemma Ta:N 68719476735 (B 3951) 13 (B 3951):=b3 Mu (F (a5 3951 (a4 g2)) a1) Qa
lemma Tb:N 68719476735 (B 3959) 13 (B 3959):=b3 Mv (F (a5 3959 (a4 g2)) a1) Qb
lemma Tc:N 68719476735 (B 3963) 13 (B 3963):=b3 Mw (F (a5 3963 (a4 f5)) a1) Qc
lemma Td:N 68719476735 (B 3965) 13 (B 3965):=b3 Mx (F (a5 3965 (a4 f5)) a1) Qd
lemma Te:N 68719476735 (B 3966) 13 (B 3966):=b3 My (F (a5 3966 (a4 g2)) a1) Qe
lemma Tf:N 68719476735 (B 3967) 13 (B 3967):=b3 Mz (F (a5 3967 (a4 f5)) a1) Qf
lemma Tg:N 68719476735 (B 3999) 13 (B 3999):=b3 Na (F (a8 (a3 (b6 u0)) x4) a1) Qg
lemma Th:N 68719476735 (B 4015) 13 (B 4015):=b3 Nb (F (a5 4015 (a4 f5)) a1) Qh
lemma Ti:N 68719476735 (B 4023) 13 (B 4023):=b3 Nc (F (a5 4023 (a4 g2)) a1) Qi
lemma Tj:N 68719476735 (B 4027) 13 (B 4027):=b3 Nd (F (a5 4027 (a4 f5)) a1) Qj
lemma Tk:N 68719476735 (B 4029) 13 (B 4029):=b3 Nf (F (a5 4029 (a4 g2)) a1) Qk
lemma Tl:N 68719476735 (B 4030) 13 (B 4030):=b3 Ng (F (a5 4030 (a4 f5)) a1) Ql
lemma Tm:N 68719476735 (B 4031) 13 (B 4031):=b3 Nh (F (a5 4031 (a4 g2)) a1) Qm
lemma Tn:N 68719476735 (B 4063) 13 (B 4063):=b3 Ni (F x4 a1) Qn
lemma To:N 68719476735 (B 4079) 13 (B 4079):=b3 Nj (F (a5 4079 (a4 g2)) a1) Qo
lemma Tp:N 68719476735 (B 4087) 13 (B 4087):=b3 Nk (F (a5 4087 (a4 g2)) a1) Qp
lemma Tq:N 68719476735 (B 4091) 13 (B 4091):=b3 Nl (F (a5 4091 (a4 g2)) a1) Qq
lemma Tr:N 68719476735 (B 4093) 13 (B 4093):=b3 Nm (F (a5 4093 (a4 g2)) a1) Qr
lemma Ts:N 68719476735 (B 4094) 13 (B 4094):=b3 Nn (F (a5 4094 (a4 g2)) a1) Qs
lemma Tt:N 68719476735 (B 4095) 13 (B 4095):=b3 No (F f5 a1) Qt
abbrev H2:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3295,3311,3319,3323,3325,3326,3327,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev Em:List E:=U 68719476735 17440233698 [] G
abbrev Dr:List (List E):=Em.sublists.filter (fun l=>d6 68719476735 [] l&&V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma De:Dr.all (fun l=>H2.any (fun m=>l.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma By:G.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=by decide +kernel
theorem Bh {m:ℕ} (h:N 68719476735 (B m) 13 (B m)) (zs:List ℕ)
  (hk:zs.length<=13) :
  ¬g8 (b2 68719476735) (d2 68719476735) 17440233698 true 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp By x (F9 G m x hx)
  simpa [Bool.and_eq_true,e7,and_assoc] using hp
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
theorem Dl
  (every:∀ m ∈ H2,N 68719476735 (B m) 13 (B m)):y0 68719476735 13:=by
 apply a4
 apply q7
 have chk:X 68719476735 17440233698 51279243037 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 []=true:=by decide +kernel
 apply Cc (A4 (A:=G) chk) a1
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp De l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Bh (every m hm) zs hz hp
lemma Dg:y0 68719476735 13:=Dl (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Rp (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Rq (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Rr (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Rs (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Rt (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Ru (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Rv (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Rw (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Rx (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Ry (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Rz (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Sa (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Sb (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Sc (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Sd (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Se (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Sf (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Sg (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Sh (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Si (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Sj (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Sk (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Sl (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Sm (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Sn (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) So (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Sp (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Sq (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Sr (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Ss (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Su (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Sv (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Sw (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Sx (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Sy (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Sz (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Ta (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tb (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tc (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Td (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Te (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tf (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tg (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Th (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Ti (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tj (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tk (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tl (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tm (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tn (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) To (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tp (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tq (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tr (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Ts (F (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tt a1))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,B5 g)
  (hnc:PEqualNP.NotBracket.notCount C<=1) (hs:C.size<=13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(17440233698:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,e0 d3 (C3 d3) (c3 m1 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Es i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:c3 m1 i=0
      . exact Or.inl hx0
      . by_cases hx1:c3 m1 i=d3
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Di J9 (Nat.le_of_not_lt h))
 have hfin:c3 (w8 C.gates m1) C.output=e4:=by
  rw [← Er,c3,Dp,List.map_map]
  congr 1;unfold m1;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hnc':(C.gates.filter i6).length<=(if true then 1 else 0):=by
  rw [← Ay C]
  exact hnc
 have hb:=F7 (Dq C.gates hF A3.1 A3.2.1 true 12 m1 (C3 d3) hnc' J9 On hinv C.output hfin) hs
 rw [← A3.2.2] at hb
 exact Dg hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Ut (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hnc:PEqualNP.NotBracket.notCount C<=1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (17440233698:ℕ).testBit (6*u.val+v.val)) C):14<=C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124943__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hnc (by omega) hr
def B7:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[5,11]⟩,⟨.or,[0,1]⟩,⟨.or,[1,10]⟩,⟨.or,[2,13]⟩,⟨.and,[7,15]⟩,⟨.or,[3,14]⟩,⟨.or,[12,16]⟩,⟨.and,[6,17]⟩,⟨.or,[18,19]⟩,⟨.or,[13,17]⟩,⟨.or,[18,21]⟩,⟨.not,[22]⟩,⟨.and,[20,21]⟩,⟨.or,[23,24]⟩],25⟩
theorem Uj:PEqualNP.MetaComplexity.FanInTwo B7:=by
 intro g hg
 simp only [B7,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124943__k14_aux
open PEqualNP.Outside.V_meta_124943__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124943__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17440233698 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17440233698 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨B7, Uj, ?_, ?_, ?_, ?_⟩, fun C hb hrb hnc hr => Ut C hb hrb hnc hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
