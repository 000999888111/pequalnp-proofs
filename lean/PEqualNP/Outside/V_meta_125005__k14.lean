import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_125005__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def Tl (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def Ey (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Tl bop uop A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def j0:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',Ey bop uop s z s'/\j0 zs s'
variable {bop uop goal}
theorem l3 {zs:List α} {s:Finset α} (h:j0 bop uop goal zs s) :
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
theorem E8 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {zs:List α} {s:Finset α} (h:j0 bop uop goal zs s):∃ w ∈ s,D w:=by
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
theorem B4 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:j0 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=l3 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
def u5:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\u5 xs ys)
 | _,_=>False
lemma Ca (pfx:List ℕ) {xs ys:List ℕ} (h:u5 xs ys) :
  u5 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Db:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ u5 ys xs:=by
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
theorem C0 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem t5 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem a1 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Ek {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem v3 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma C5 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma u7 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem h6 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma y7 (x l:ℕ):a7 x l=(x/64^l) % 64:=by
 unfold a7
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma g8 (x:ℕ):a7 x 0=x % 64:=by rw [y7];simp
lemma g7 (x l:ℕ):a7 x (l+1)=a7 (x/64) l:=by
 rw [y7,y7,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma m3 (x y l:ℕ):a7 (x&&&y) l=a7 x l&&&a7 y l:=by
 unfold a7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma v9 (x y l:ℕ):a7 (x|||y) l=a7 x l|||a7 y l:=by
 unfold a7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma F1:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a7 x l+a7 y l < 64) ->
  x+y < 64^L/\∀ l < L,a7 (x+y) l=a7 x l+a7 y l:=by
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
  have h0:x % 64+y % 64 < 64:=by simpa [g8] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a7 (x/64) l+a7 (y/64) l < 64:=fun l hl=>by
   simpa [g7] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [g8,g8,g8,hmod]
    | succ l=>rw [g7,g7,g7,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma g6:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a7 y l<=a7 x l) ->
  x - y < 64^L/\∀ l < L,a7 (x - y) l=a7 x l - a7 y l:=by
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
  have h0:y % 64<=x % 64:=by simpa [g8] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a7 (y/64) l<=a7 (x/64) l:=fun l hl=>by
   simpa [g7] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64<=x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,a7 b l<=a7 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64<=a % 64:=by simpa [g8] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [g7] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [g8,g8,g8,hmod]
  | succ l=>rw [g7,g7,g7,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def g1:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g1 L
def k0 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*k0 K rest
lemma r7:∀ (L x:ℕ),x < 64^L ->
  (x&&&g1 L=g1 L<->∀ l < L,32<=a7 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [g1]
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
  unfold g1
  have hm:(32+64*g1 L) % 64=32:=by omega
  have hd:(32+64*g1 L)/64=g1 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [g8];exact h0
    | succ l=>rw [g7];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [g8] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [g7] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma F4 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (hLb:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  k0 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a7 (k0 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [k0],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold k0
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [g8];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [g7]
     have hdiv:((32+K - p.2)+64*k0 K rest)/64=k0 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma v2 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma C6 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma C2 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Dd {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Co {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Cu {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma De {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Dg {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma q5 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def a9 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d1 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d9 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma y9 (M a b:ℕ):a9 M a b=a9 M b a:=by
 simp [a9,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma g9 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma h9 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma v8 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma m4 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma F7 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:d9 M' av (a&&&M')) (hb:d9 M' av (b&&&M'))
  (hz:z ∈ a9 M a b) :
  d9 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ a9 M' a' b'):=by
 simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [g9] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,g9];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [h9] at h0 h1 ⊢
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
lemma F8 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:d9 M' av (a&&&M')) (hz:z ∈ d1 M a) :
  d9 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d1 M' a'):=by
 simp only [d1,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [v8 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def c5 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma i5 (M' w:ℕ):c5 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold c5;simp
end MaskOps
section Encoding
def l9:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*l9 l
theorem B9 (l:List Bool) (i:ℕ):(l9 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [l9]
 | cons b l ih =>
  cases i with
  | zero=>simp only [l9,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [l9];cases b
   . simp
   . simp;omega
def f1 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=l9 (pairs.map fun pq=>w.testBit pq.1)
def f5 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=l9 (pairs.map fun pq=>w.testBit pq.2)
lemma G4 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma i7 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (f1 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [f1,B9,G4]
lemma i6 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (f5 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [f5,B9,G4]
lemma Ez (pairs:List (ℕ×ℕ)) (a b:ℕ):f1 pairs (a&&&b)=f1 pairs a&&&f1 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i7,i7,i7]
 split_ifs <;> simp
lemma Hm (pairs:List (ℕ×ℕ)) (a b:ℕ):f1 pairs (a|||b)=f1 pairs a|||f1 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i7,i7,i7]
 split_ifs <;> simp
lemma Ew (pairs:List (ℕ×ℕ)) (a b:ℕ):f5 pairs (a&&&b)=f5 pairs a&&&f5 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i6,i6,i6]
 split_ifs <;> simp
lemma Hl (pairs:List (ℕ×ℕ)) (a b:ℕ):f5 pairs (a|||b)=f5 pairs a|||f5 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i6,i6,i6]
 split_ifs <;> simp
lemma Fa {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  f1 pairs (M^^^a)=(2^pairs.length - 1)^^^f1 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i7,i7]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Ex {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  f5 pairs (M^^^a)=(2^pairs.length - 1)^^^f5 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i6,i6]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def k3 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
lemma G7 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ k3 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 simp only [k3,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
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
structure m1 where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
section FastEval
def d4 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def y0 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem k7 (n:ℕ) (f:ℕ->Bool):d4 n f=f n:=by cases n <;> rfl
theorem Tk {α:Type} (n:ℕ) (f:ℕ->α):y0 n f=f n:=by cases n <;> rfl
def c3 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem e9 (x y:Bool):c3 x y=(x||y):=by cases x <;> rfl
def q4 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def q9 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Fh (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):q4 ls a b s=true:=by
 unfold q4;simp only [h6]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem En (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):q9 ls a s=true:=by
 unfold q9;simp only [h6]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def d0 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a8 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (d0 d w) ih) ws
theorem q7 (d:Bool):a8 d []=0:=rfl
theorem i0 (d:Bool) (w:E) (ws:List E):a8 d (w::ws)=(d0 d w)|||a8 d ws:=rfl
theorem H1 (d:Bool) (l1 l2:List E):a8 d (l1++l2)=a8 d l1|||a8 d l2:=by
 induction l1 with
 | nil=>simp [q7]
 | cons x xs ih=>simp [i0,ih,Nat.or_assoc]
theorem y5 (d:Bool) (ws:List E) (r:ℕ) :
  (a8 d ws).testBit r=ws.any (fun w=>(d0 d w).testBit r):=by
 induction ws with
 | nil=>simp [q7]
 | cons w ws ih=>simp [i0,ih]
def t4 (m60:ℕ) (ws:List E):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun b8 sA=>Nat.beq (Nat.lor b8 sA) m60)
  (fun w tl ih =>
   y0 (Nat.land w.hi w.s1) (fun wA =>
   y0 (a8 true tl) (fun suf =>
   fun b8 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (d4 (Nat.lor b8 w.s0) (fun r1 =>
      d4 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (c3
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih b8 s1) (Nat.beq (Nat.lor (Nat.lor b8 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih b8 s1) (Nat.beq (Nat.lor (Nat.lor b8 s1) suf) m60))
        (Nat.beq r1 b8))))
     true (Nat.beq (Nat.lor b8 sA) m60))))
  ws
def t7 (m60:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool) (t4 m60 ws 0 0) true (Nat.beq (a8 false ws) m60)
def D3 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Hn (z:ℕ) (ws:List E):D3 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (D3 z xs) true (Nat.beq z x.tt)=_
  rw [h6,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def j2 (cell z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (D3 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem G5 {cell z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map E.tt) :
  j2 cell z ws=true:=by
 unfold j2;simp only [h6,Hn]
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
def w9 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem N0 (xs:List E):∀ acc k,w9 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change w9 xs (x::acc) k=_;rw [ih];simp
def i4 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem H5 (target:ℕ) (ws:List E):i4 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [i4];rfl
  | cons _ _=>simp [i4]
def k4 (target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c3 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c3 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def q8 (cell target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c3 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (d4 (Nat.land a.tt b.tt) fun ab =>
     d4 (Nat.lor a.tt b.tt) fun aob =>
      c3 (Nat.beq a.tt target)
      (c3 (Nat.beq b.tt target)
      (c3 (Nat.beq ab target)
      (c3 (Nat.beq aob target)
      (c3 (Nat.beq ab ngoal)
      (c3 (Nat.beq aob ngoal)
       (d4 (Nat.xor cell a.tt) fun na =>
       d4 (Nat.xor cell b.tt) fun nb =>
        c3 (Nat.beq (Nat.land na b.tt) target)
        (c3 (Nat.beq (Nat.lor na b.tt) target)
        (c3 (Nat.beq (Nat.land a.tt nb) target)
           (Nat.beq (Nat.lor a.tt nb) target))))))))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d4 (Nat.land a.tt b.tt) fun ab =>
      d4 (Nat.lor a.tt b.tt) fun aob =>
       c3 (Nat.beq a.tt target)
       (c3 (Nat.beq b.tt target)
       (c3 (Nat.beq c.tt target)
       (c3 (Nat.beq (Nat.land ab c.tt) target)
       (c3 (Nat.beq (Nat.lor aob c.tt) target)
       (c3 (Nat.beq (Nat.lor ab c.tt) target)
       (c3 (Nat.beq (Nat.land aob c.tt) target)
       (c3 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (c3 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (c3 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def u9 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem M6 (ws:List E):u9 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change u9 _+1=_+1;rw [ih]
def u0 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls z:ℕ) (c:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (t7 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (a8 false c) m60))
  chkT
def T6 (m60 guard:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 (d4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
  d4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
  d4 (Nat.xor zlo zhi) fun zs1 =>
  d4 (Nat.land zlo zs1) fun zs0 =>
  d4 (Nat.lor (Nat.lor pmCut (a8 d post)) (Bool.rec (motive:=fun _=>ℕ) zs0 zs1 d)) fun baseZ =>
  w9 mid post fun m=>w9 pre m fun r =>
   c3
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (u0 m60 false (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
      (Nat.beq baseZ m60))
     (Nat.ble (Nat.sub sz 1) maxNext))
   (c3
    (Bool.rec (motive:=fun _=>Bool) false
     (d4 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (u0 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
        (Nat.beq (Nat.lor baseZ sa) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble sz maxNext))
   (c3
    (Bool.rec (motive:=fun _=>Bool) false
     (d4 (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (u0 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
        (Nat.beq (Nat.lor baseZ sb) m60))
       (Nat.beq (Nat.land pzb guard) guard))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (d4 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
      Bool.rec (motive:=fun _=>Bool) false
       (u0 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
       (Nat.beq (Nat.land pzab guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))))
def T7 (cell m60 guard:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 d4 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 d4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 d4 (Nat.lor x y) fun zc =>
 d4 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (T6 m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
    (j2 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def u8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 d4 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (T7 cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
   (q4 ls a.tt b.tt tt)
def z7 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (sa:ℕ) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   d4 (d0 d b) fun sb =>
    Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut sb)) true
      (u8 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
     true
     (u8 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
  rem mid pmCut
def w8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   d4 (d0 d a) fun sa =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut sa)) true
     (z7 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
  rem pre preCut
def j5 (pre mid post:List E):List E:=pre.reverse++(mid.reverse++post)
def p0 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List m1 :=
 if chkT then (if Nat.beq (a8 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if t7 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem Dp (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (c:List E) :
  u0 m60 chkT chkS next ls pz c=(p0 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold u0 p0;simp only [h6]
 cases chkT <;> cases chkS <;> cases Nat.beq (a8 false c) m60 <;> cases t7 m60 c <;> simp
def j3 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r post:List E) (isOr:Bool):List m1 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !q4 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !j2 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (a8 d post)) (if d then zs1 else zs0)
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
def m7 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  List E->List E->ℕ->List m1
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=d0 d b
  let r:=j5 pre mid post
  j3 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  j3 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  m7 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def i8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List m1
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=d0 d a
  m7 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  i8 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma B8 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem M4 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  u8 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
   (j3 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (j5 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold u8 T7 T6 j3 j5
 simp only [k7,h6,N0,e9,Dp]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases q4 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases j2 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          B8,hd,Bool.and_assoc]
 . cases q4 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases j2 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          B8,hd,Bool.and_assoc]
theorem Ej (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  ∀ rem mid pmCut,
   z7 cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
    (m7 cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change d4 (d0 d b) (fun sb =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (z7 cell m60 guard d maxNext sz ls pz next ws a sa pre post (b::mid) (Nat.lor pmCut sb)) true
     (u8 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
    true
    (u8 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))=_
  rw [k7,h6,h6,ih,M4,M4]
  simp only [m7,List.any_append]
  cases (j3 cell m60 guard d maxNext sz ls pz ws a b sa (d0 d b) pmCut (j5 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (j3 cell m60 guard d maxNext sz ls pz ws a b sa (d0 d b) pmCut (j5 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem H8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   w8 cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
    (i8 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change d4 (d0 d a) (fun sa =>
   Bool.rec (motive:=fun _=>Bool)
    (w8 cell m60 guard d maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut sa)) true
    (z7 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))=_
  rw [k7,h6,ih,Ej]
  simp only [i8,List.any_append]
  cases (m7 cell m60 guard d maxNext sz ls pz ws a (d0 d a) pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
def O (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def V (m60 guard binit k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (O l)) guard) guard &&
 Nat.beq (a8 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then t7 m60 l else true)
end FastEval
section Soundness
def w3 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a7 x l<=1/\(a7 x l=1->P l)
structure b9 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=f1 pairs w.tt
 hhi:w.hi=f5 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:w3 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:w3 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma l4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) :
  w3 w.c lanes.length (fun l=>c5 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q5 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,v9]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=C6 ha1 hb1
 refine ⟨h1,fun he=>(i5 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma m2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i7,i6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma y3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i7,i6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma v6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,i7,i6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Gm {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  b9 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [g9,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Ez]
 . rw [ha.hhi,hb.hhi,Ew]
 . refine ⟨q5 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [v9]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=C6 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g9]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨v2 ha.hb.1,fun l hl=>?_⟩
   rw [m3]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=C2 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g9,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Nd {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  b9 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [h9,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Hm]
 . rw [ha.hhi,hb.hhi,Hl]
 . refine ⟨v2 ha.ha.1,fun l hl=>?_⟩
   rw [m3]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=C2 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h9,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q5 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [v9]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=C6 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h9]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,m4 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,m4 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Gn {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:b9 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  b9 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Fa (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Ex (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i7,i6]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [v8 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [v8 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Cd {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a7 (a.c&&&b.c) l<=a7 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m3,v9]
 . exact Co h1 h2 h3 h4
 . exact Cu h1 h2 h3 h4
lemma Eq (M p q a b z:ℕ) (hz:z ∈ a9 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Fr (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d1 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d1,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma t6 (M p q a b z:ℕ) (hz:z ∈ a9 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma El (M p q a b z:ℕ) (hz:z ∈ a9 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma t1 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:j0 (a9 M) (d1 M) target zs (ws.map E.tt).toFinset) :
  a8 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [y5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=E8 (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Eq M pairs[r].1 pairs[r].2) (Fr M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [v6 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d0 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [v6 (hwf w hw)] at hwr;simp [hr] at hwr
lemma t0 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:j0 (a9 M) (d1 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  a8 false ws=2^pairs.length - 1:=by
 have hcard_le:=l3 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [y5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=B4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (t6 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [m2 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d0 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [m2 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Bs {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),j0 (a9 M) (d1 M) target zs s->s.card=zs.length ->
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
  have htcard:=l3 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w,hw,hd⟩:=B4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (t6 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases t6 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases t6 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases El M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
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
    obtain ⟨w,hw,hd⟩:=B4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (t6 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma y8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List E) (hwf:∀ w ∈ rest,b9 M pairs lanes w)
  (R S:Finset ℕ) (b8 sA:ℕ)
  (hR:R ⊆ (rest.map E.tt).toFinset) (hS:S ⊆ (rest.map E.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),b8.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length<=r->b8.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor b8 sA) (a8 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,d8,d8]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,y5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [v6 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [v6 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(d0 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(d0 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [v6 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Bz {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List E),(ws.map E.tt).Nodup->(∀ w ∈ ws,b9 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (b8 sA:ℕ),
   R ⊆ (ws.map E.tt).toFinset->S ⊆ (ws.map E.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),b8.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length<=r->b8.testBit r=false/\sA.testBit r=false) ->
   t4 (2^pairs.length - 1) ws b8 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S b8 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor b8 sA) (2^pairs.length - 1)=true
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
  intro hnd hwf R S b8 sA hR hS hdisj hcov hhi
  have hnd':w.tt ∉ rest.map E.tt/\(rest.map E.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (y0 (Nat.land w.hi w.s1) (fun wA=>y0 (a8 true rest) (fun suf =>
   fun b8 sA=>Bool.rec (d4 (Nat.lor b8 w.s0) (fun r1=>d4 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (c3
     (Bool.rec false (t4 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (t4 (2^pairs.length - 1) rest b8 s1) (Nat.beq (Nat.lor (Nat.lor b8 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (t4 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (t4 (2^pairs.length - 1) rest b8 s1) (Nat.beq (Nat.lor (Nat.lor b8 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 b8))))
    true (Nat.beq (Nat.lor b8 sA) (2^pairs.length - 1))))) b8 sA=true
  simp only [Tk,k7,h6]
  by_cases hdone:Nat.beq (Nat.lor b8 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map E.tt).toFinset->A.erase w.tt ⊆ (rest.map E.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length<=r->(Nat.lor b8 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d8,Nat.testBit_lor,m2 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length<=r->b8.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d8,Nat.testBit_lor,e7,y3 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor b8 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [d8,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [d8,Nat.testBit_lor,m2 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),b8.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [d8,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [d8,Nat.testBit_lor,e7,y3 hwf_w];simp [hr,hu1,hu2]
       . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
    by_cases hr1:Nat.beq (Nat.lor b8 w.s0) b8=true
    . simp only [hr1,↓reduceIte]
      have heq_r:Nat.lor b8 w.s0=b8:=Nat.beq_eq.mp hr1
      have hcov':∀ r (hr:r < pairs.length),b8.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
        (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
        (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
       intro r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       . left;exact h1
       . right;left;rw [d8,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,d8,Nat.testBit_lor,m2 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [d8,Nat.testBit_lor,e7,y3 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=y8 rest hwf_r (R.erase w.tt) (S.erase w.tt) b8 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
      simp only [hsuf,↓reduceIte]
      exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) b8 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
    . simp only [hr1,Bool.false_eq_true,↓reduceIte]
      by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA=true
      . simp only [hs1,↓reduceIte]
        have heq_s:Nat.lor sA (Nat.land w.hi w.s1)=sA:=Nat.beq_eq.mp hs1
        have hcov':∀ r (hr:r < pairs.length),(Nat.lor b8 w.s0).testBit r=true\/sA.testBit r=true \/
          (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
          (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         . left;rw [d8,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [d8,Nat.testBit_lor,m2 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,d8,Nat.testBit_lor,e7,y3 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=y8 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b8 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b8 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,e9,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=y8 rest hwf_r R (S.erase w.tt) b8 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) b8 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=y8 rest hwf_r (R.erase w.tt) S (Nat.lor b8 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor b8 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma B1 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:j0 (a9 M) (d1 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  t7 (2^pairs.length - 1) ws=true:=by
 unfold t7;rw [h6]
 by_cases h0:Nat.beq (a8 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=l3 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=t0 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Bs hp zs (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Bz ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma G1 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:j0 (a9 M) (d1 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  k4 target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=v3 hnd h
  simp [k4,e9,ha]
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
     simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [k4,e9,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [k4,e9,Bool.or_eq_true,Nat.beq_eq,e7];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [k4,e9,Bool.or_eq_true,Nat.beq_eq,d8];right;rw [h1,h2,Nat.or_comm,← he]
  . have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=v3 hnd hs'
    simp only [d1,Finset.mem_filter,Finset.mem_singleton] at hz
    have hae:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
    simp [k4,e9,hx,hae]
lemma G2 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:j0 (a9 M) (d1 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  q8 M target (M^^^target) ws=true:=by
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
 . have hr1:=G1 hnd h h1
   cases ws with
   | nil=>simp [k4] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [q8,k4] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [k4,e9,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [q8,k7,e9,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [k4] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=l3 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨f3,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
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
         simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp [q8,e9,hxt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [q8,k7,e9,Bool.or_eq_true,Nat.beq_eq,e7,d8,u7]
     have hmem_xy:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [← hxyfs] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . have hab_xy:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
        have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
        have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
         first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hz1_op:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
        simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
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
         simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
         have htz:target=z1&&&c\/target=z1|||c:=by
          rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         simp only [q8,k7,e9,Bool.or_eq_true,Nat.beq_eq,e7,d8]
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
def d5 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a7 w.c l).sum
lemma Ch {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d5 ws l<=((ws.map E.tt).toFinset.filter (fun t=>c5 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d5]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(l4 hwf_w).2 l hl
  simp only [d5,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>c5 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:c5 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d5 at iht;omega
  . have hc0:a7 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
lemma Cf {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (post:List E) (c:m1),
   (c ∈ j3 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor accCut (a8 d l1)) (j5 pre (l1.reverse++acc) post) post false \/
    c ∈ j3 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor accCut (a8 d l1)) (j5 pre (l1.reverse++acc) post) post true) ->
   c ∈ m7 cell m60 guard d maxNext sz ls pz ws a (d0 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,m7,List.mem_append,List.reverse_nil,q7,d8,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,m7,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d0 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,i0,d8,Nat.or_assoc] using hc
lemma Cg {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 post:List E) (c:m1),
   (c ∈ j3 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor (Nat.lor accCut (a8 d l0)) (a8 d l1)) (j5 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ j3 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor (Nat.lor accCut (a8 d l0)) (a8 d l1)) (j5 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ i8 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,i8,List.mem_append,List.reverse_nil,q7,d8,Nat.or_zero] at hc ⊢
  left;exact Cf l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,i8,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d0 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,i0,d8,Nat.or_assoc] using hc
lemma G6 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):d5 l1 l=d5 l2 l :=
 (hp.map _).sum_eq
def i2 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*i2 tt rest
def i3 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*i3 tt rest
lemma Ci (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  w3 (i2 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [i2],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold i2
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [g8];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*i2 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e7] using he
    | succ l =>
     rw [g7]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*i2 tt rest)/64 =
       i2 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Cj (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  w3 (i3 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [i3],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold i3
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [g8];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*i3 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e7] using he
    | succ l =>
     rw [g7]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*i3 tt rest)/64 =
       i3 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma H7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,b9 M pairs lanes w) (hlen:ws.length<=63) :
  O ws < 64^lanes.length /\
  ∀ l < lanes.length,a7 (O ws) l=d5 ws l/\d5 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [O,d5,y7],by simp [d5]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=l4 hwf_w
  have hadd:=F1 lanes.length w.c (O rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a7 (w.c+O rest) l=a7 w.c l+d5 rest l /\
   a7 w.c l+d5 rest l<=rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section LiveNB
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def e0:Bool->ℕ->Finset α->Prop
 | _,0,av=>goal ∈ av
 | nb,k+1,av=>e0 nb k av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,e0 nb k (insert z av)) \/
   (nb=true/\∃ a ∈ av,∃ z ∈ uop a,e0 false k (insert z av))
def e2:Bool->ℕ->Finset α->Finset α->Prop
 | _,0,av0,av=>av ⊆ av0
 | used,u+1,av0,av=>e2 used u av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,e2 used u (insert z av0) av) \/
   (used=true/\∃ a ∈ av0,∃ z ∈ uop a,e2 false u (insert z av0) av)
def J0:Bool->Finset α->α->Prop
 | false,A,z=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true,A,z=>∃ a,A={a}/\z ∈ uop a
def h5 (u:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,J0 bop uop u A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def e1:Bool->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nb,z::zs,s =>
   (∃ s',h5 bop uop false s z s'/\e1 nb zs s') \/
   (nb=true/\∃ s',h5 bop uop true s z s'/\e1 false zs s')
variable {bop uop goal}
theorem G8 {nb:Bool} {k n:ℕ} {av:Finset α} (h:e0 bop uop goal nb k av) (hle:k<=n) :
  e0 bop uop goal nb n av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact Or.inl ih
theorem B2 {k:ℕ} {av:Finset α} (h:e0 bop uop goal false k av) :
  e0 bop uop goal true k av:=by
 induction k generalizing av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem y4 {nb:Bool} {k:ℕ} {av1 av2:Finset α} (h:e0 bop uop goal nb k av1) (hsub:av1 ⊆ av2) :
  e0 bop uop goal nb k av2:=by
 induction k generalizing nb av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hnb,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hnb,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem A9 {used:Bool} {u:ℕ} {av0 av1 av2:Finset α}
  (h:e2 bop uop used u av0 av1) (hsub:av2 ⊆ av1):e2 bop uop used u av0 av2:=by
 induction u generalizing used av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hu,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hu,a,ha,z,hz,ih tail⟩)
theorem F0 {u:ℕ} {av0 av:Finset α} (h:e2 bop uop false u av0 av) :
  e2 bop uop true u av0 av:=by
 induction u generalizing av0 with
 | zero=>exact h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem F6 {nb:Bool} {u m:ℕ} {av0 av:Finset α}
  (hr:e2 bop uop (!nb) u av0 av) (hb:e0 bop uop goal nb m av) :
  e0 bop uop goal true (u+m) av0:=by
 have go:∀ (used nb':Bool) (u:ℕ) (av0:Finset α),
   (used=true->nb'=false) ->
   e2 bop uop used u av0 av->e0 bop uop goal nb' m av ->
   e0 bop uop goal (used||nb') (u+m) av0:=by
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
theorem E9 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:e2 bop uop used u av0 av) :
  e2 bop uop used (u+1) av0 av:=Or.inl h
theorem F2 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:e2 bop uop used u av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  e2 bop uop used (u+1) av0 (insert z av):=by
 induction u generalizing used av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hu,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hu,x,hx,w,hw,ih tail⟩)
theorem F3 {u:ℕ} {av0 av:Finset α} (h:e2 bop uop false u av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  e2 bop uop true (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨rfl,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem Bm {used:Bool} {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e2 bop uop used u av0 s) (hs:h5 bop uop false s z s') :
  e2 bop uop used (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact A9 (F2 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
theorem Bn {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e2 bop uop false u av0 s) (hs:h5 bop uop true s z s') :
  e2 bop uop true (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact A9 (F3 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem B0 {zs:List α} {s:Finset α} (h:e1 bop uop goal false zs s) :
  e1 bop uop goal true zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',hs,htl⟩ | ⟨hfl,_⟩
  . exact Or.inl ⟨s',hs,ih htl⟩
  . exact Bool.noConfusion hfl
theorem h8 {nb:Bool} {zs:List α} {s:Finset α}
  (h:e1 bop uop goal nb zs s):j0 bop uop goal zs s:=by
 induction zs generalizing nb s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨_,s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inr hok,hout,hs,rfl⟩,ih htl⟩
theorem Bl {zs:List α} {s:Finset α}
  (h:e1 bop uop goal false zs s):j0 bop (fun _=>∅) goal zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨hfl,_⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact Bool.noConfusion hfl
theorem F9 {nb:Bool} {k:ℕ} {av:Finset α} (h:e0 bop uop goal nb k av) :
  ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,e1 bop uop goal nb zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,B0 htr⟩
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
theorem Br {nb:Bool} {zs:List α} {s:Finset α} (h:e1 bop uop goal nb zs s) :
  e0 bop uop goal nb zs.length s:=by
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
def v7 (u:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,J0 bop uop u A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def g4:Bool->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nb,ls,z::zs,s =>
   (∃ s',v7 bop uop false ls s z s'/\g4 nb z zs s') \/
   (nb=true/\∃ s',v7 bop uop true ls s z s'/\g4 false z zs s')
def j8:Bool->List ℕ->Finset ℕ->Finset ℕ->Prop
 | used,[],s0,s=>used=false/\s=s0
 | used,z::zs,s0,s =>
   (∃ sm,h5 bop uop false s0 z sm/\j8 used zs sm s) \/
   (used=true/\∃ sm,h5 bop uop true s0 z sm/\j8 false zs sm s)
variable {bop uop goal}
theorem k9 {nb:Bool} {ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:g4 bop uop goal nb ls zs s):e1 bop uop goal nb zs s:=by
 induction zs generalizing nb ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hnb,s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
  . exact Or.inl ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
  . exact Or.inr ⟨hnb,s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma Cm {u1 u2:Bool} {s0 s1 f3:Finset ℕ} {z1 z2:ℕ}
  (h1:h5 bop uop u1 s0 z1 s1) (h2:h5 bop uop u2 s1 z2 f3)
  (hnot:¬ v7 bop uop u2 z1 s1 z2 f3) :
  (∃ s' ⊆ s0,h5 bop uop u1 s' z1 f3) \/
  (z2 < z1/\∃ sm,h5 bop uop u2 s0 z2 sm/\h5 bop uop u1 sm z1 f3):=by
 rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,j7,hok2,hz2_1,hs1',hs2⟩
 have hne:z1≠z2:=fun he=>hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have hcond:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  hnot ⟨A2,j7,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1 ∉ A2:=fun hm=>hcond (Or.inr (Or.inl hm))
 have hlt:z2 < z1:=by
  have hle:z2<=z1:=Nat.le_of_not_lt (fun h=>hcond (Or.inr (Or.inr h)))
  omega
 have hz1_r2:z1 ∈ j7:=by
  have hm:z1 ∈ A2 ∪ j7:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
 let Q:=j7.erase z1
 have hz1_nQ:z1 ∉ Q:=Finset.notMem_erase z1 j7
 have hr2_eq:j7=insert z1 Q:=(Finset.insert_erase hz1_r2).symm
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
lemma Cn {u1 u2:Bool} {p:List ℕ} {s0 s1 f3:Finset ℕ} {z:ℕ}
  (hdisj:u1=true->u2=false)
  (h1:j8 bop uop u1 p s0 s1) (h2:h5 bop uop u2 s1 z f3) :
  j8 bop uop (u1||u2) (p++[z]) s0 f3:=by
 induction p generalizing u1 s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases u2
  . exact Or.inl ⟨f3,h2,rfl,rfl⟩
  . exact Or.inr ⟨rfl,f3,h2,rfl,rfl⟩
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu1,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu1
    have hu2:u2=false:=hdisj rfl
    subst hu2
    exact Or.inr ⟨rfl,sm,hs,ih (fun h=>Bool.noConfusion h) htr⟩
lemma Bk {used nb:Bool} {p q:List ℕ} {s0 s1:Finset ℕ}
  (hdisj:used=true->nb=false)
  (h1:j8 bop uop used p s0 s1) (h2:e1 bop uop goal nb q s1) :
  e1 bop uop goal true (p++q) s0:=by
 induction p generalizing used s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases nb
  . exact B0 h2
  . exact h2
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu
    have hnb0:nb=false:=hdisj rfl
    subst hnb0
    have htl:e1 bop uop goal false (p++q) sm:=by
     clear hdisj hs ih
     induction p generalizing sm with
     | nil=>rcases htr with ⟨_,rfl⟩;exact h2
     | cons y ps ihp =>
      rcases htr with ⟨sm',hs',htr'⟩ | ⟨hfl,_⟩
      . exact Or.inl ⟨sm',hs',ihp sm' htr'⟩
      . exact Bool.noConfusion hfl
    exact Or.inr ⟨rfl,sm,hs,htl⟩
lemma Bt {used:Bool} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:j8 bop uop used p s0 s) :
  e2 bop uop used p.length av0 s:=by
 have go:∀ (p:List ℕ) (u:ℕ) (u_pre u_rem:Bool) (s1 f3:Finset ℕ),
   (u_pre=true->u_rem=false) ->
   e2 bop uop u_pre u av0 s1->j8 bop uop u_rem p s1 f3 ->
   e2 bop uop (u_pre||u_rem) (u+p.length) av0 f3:=by
  intro p;induction p with
  | nil =>
   intro u u_pre u_rem s1 f3 _ hr htr
   rcases htr with ⟨rfl,rfl⟩
   simpa using hr
  | cons z p ih =>
   intro u u_pre u_rem s1 f3 hdisj hr htr
   rcases htr with ⟨sm,hst,htl⟩ | ⟨hu,sm,hst,htl⟩
   . have hr':=Bm hr hst
     have res:=ih (u+1) u_pre u_rem sm f3 hdisj hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . subst hu
     have hup:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj rfl))
     subst hup
     have hr':=Bn hr hst
     have res:=ih (u+1) true false sm f3 (fun _=>rfl) hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 have hres:=go p 0 false used s0 s (fun h=>Bool.noConfusion h) hsub h
 simpa using hres
lemma Bq {used:Bool} {L:List ℕ} {z1:ℕ} {s0 s:Finset ℕ}
  (h:j8 bop uop used (L++[z1]) s0 s) :
  ∃ u_pre u1 s_prev,(u_pre=true->u1=false)/\(u_pre||u1)=used /\
   j8 bop uop u_pre L s0 s_prev/\h5 bop uop u1 s_prev z1 s:=by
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
lemma Cc {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e1 bop uop goal true zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,e1 bop uop goal true ys s')->¬ u5 ys full_zs) :
  ∀ (sfx pfx:List ℕ) (used:Bool) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   j8 bop uop used pfx s0 s ->
   e1 bop uop goal (!used) sfx s ->
   g4 bop uop goal (!used) (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx used s _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx used s heq_full hlen hreach htr
  have step_case:∀ (u2:Bool) (s_next:Finset ℕ),
    (used=true->u2=false) ->
    h5 bop uop u2 s z2 s_next ->
    e1 bop uop goal (!(used||u2)) sfx s_next ->
    v7 bop uop u2 (pfx.getLastD 0) s z2 s_next /\
    g4 bop uop goal (!(used||u2)) z2 sfx s_next:=by
   intro u2 s_next hdisj2 hst2 htr_tl
   have hpor2:v7 bop uop u2 (pfx.getLastD 0) s z2 s_next:=by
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
     obtain ⟨u_pre,u1,s_prev,hdisj1,hor1,hr_prev,hst1⟩:=Bq hreach
     rcases Cm hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:e2 bop uop u_pre prev_rev.reverse.length av0 s' :=
        A9 (Bt hs0 hr_prev) hs'sub
       have htr_short:e1 bop uop goal (!u_pre) (z1::sfx) s':=by
        subst hor1
        cases u1
        . refine Or.inl ⟨s_next,hst_short,?_⟩
          cases u_pre <;> cases u2 <;> simp at hdisj2 htr_tl ⊢
          . exact htr_tl
          . exact B0 htr_tl
          . exact htr_tl
        . have hup0:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj1 rfl))
          subst hup0
          simp at hdisj2 htr_tl
          subst hdisj2
          exact Or.inr ⟨rfl,s_next,hst_short,by simpa using htr_tl⟩
       have hb_tl:e0 bop uop goal (!u_pre) (1+sfx.length) s':=by
        simpa [Nat.add_comm] using Br htr_short
       have hinv_u:e2 bop uop (!(!u_pre)) prev_rev.reverse.length av0 s':=by simpa using hr_av
       have hb_all:e0 bop uop goal true (prev_rev.reverse.length+(1+sfx.length)) av0 :=
        F6 hinv_u hb_tl
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=F9 hb_all
       have hlt_t:zs'.length < t:=by
        rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
       exact hmin_len zs' hlt_t s_w hs_w htr_w
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have htr_pair:e1 bop uop goal (!u_pre) (z2::z1::sfx) s_prev:=by
        subst hor1
        cases u_pre <;> cases u1 <;> cases u2 <;> simp at hdisj1 hdisj2 htr_tl ⊢
        . exact Or.inl ⟨sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
        . exact Or.inr ⟨rfl,sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
        . exact Or.inl ⟨sm,hst_a,Or.inr ⟨rfl,s_next,hst_b,htr_tl⟩⟩
        . exact Or.inl ⟨sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
       have htr_ys:e1 bop uop goal true ys s0 :=
        Bk (by cases u_pre <;> simp) hr_prev htr_pair
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:u5 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Ca prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':j8 bop uop (used||u2) (pfx++[z2]) s0 s_next :=
    Cn hdisj2 hreach hst2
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
theorem Cp {k:ℕ} {av0:Finset ℕ} (h:e0 bop uop goal true k av0) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ av0,g4 bop uop goal true 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=F9 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e1 bop uop goal true zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t<=k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e1 bop uop goal true zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e1 bop uop goal true zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Db t (fun xs=>∃ s ⊆ av0,e1 bop uop goal true xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Cc hs hmin_len hlex_min zs [] false s rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end PorNB
section NB1Kernel
theorem Bo {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (nb:Bool) (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   e1 (a9 M) (d1 M) target nb zs s ->
   (∀ w ∈ s,d9 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>c5 M' w=true)).card<=zs.length /\
    e0 (a9 M') (d1 M') (target&&&M') nb m av:=by
 intro nb zs;induction zs generalizing nb with
 | nil =>
  intro s av htr hinv
  change s={target} at htr;subst htr
  have hnf:c5 M' target=false:=by
   cases h:c5 M' target
   . rfl
   . rcases (i5 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>c5 M' w=true)=∅:=by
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
    have hinv_rest:∀ w ∈ rest,d9 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>c5 M' w=true)).card <=
      (rest.filter (fun w=>c5 M' w=true)).card +
      (if c5 M' a=true then 1 else 0)+(if c5 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>c5 M' w=true))
      (rest.filter (fun w=>c5 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>c5 M' w=true)).card <=
       (if c5 M' a=true then 1 else 0)+(if c5 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>c5 M' w=true)).card =
      (rest.filter (fun w=>c5 M' w=true)).card+(if c5 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:c5 M' a=true->c5 M' b=true->c5 M' z=true:=by
     intro hfa hfb
     rw [i5] at hfa hfb ⊢
     simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [g9]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [h9]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:c5 M' a=true\/c5 M' b=true\/c5 M' z=true
    . have hz_in:d9 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (i5 M' a).mp hfa with h0 | h1
         . simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g9,h0];left;simp
           . rw [h9,h0,Nat.zero_or];exact hb_inv
         . simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g9,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [h9,h1,Nat.or_comm,m4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i5 M' b).mp hfb with h0 | h1
         . simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g9,h0];left;simp
           . rw [h9,h0,Nat.or_zero];exact ha_inv
         . simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g9,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [h9,h1,m4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i5 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d9 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih nb (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:c5 M' a <;> cases hfb:c5 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':c5 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':c5 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':c5 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases F7 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,d9 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih nb (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,d9 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have hinv_rest:∀ w ∈ rest,d9 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:c5 M' z=c5 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,i5,i5,v8 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>c5 M' w=true)).card <=
      (rest.filter (fun w=>c5 M' w=true)).card+(if c5 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if c5 M' a=true then {a} else ∅)
      (rest.filter (fun w=>c5 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>c5 M' w=true)).card =
      (rest.filter (fun w=>c5 M' w=true)).card+(if c5 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:c5 M' a=true
    . have hz_in:d9 M' av (z&&&M'):=by
       rcases (i5 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d9 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,B2 hb'⟩
    . rcases F8 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,d9 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,B2 hb'⟩
      . have hinv':∀ w ∈ insert z rest,d9 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases hinv_rest w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) (insert (z&&&M') av) htl hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inr ⟨rfl,a',ha',z&&&M',hz',hb'⟩)⟩
lemma G3 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:e1 (a9 M) (d1 M) target false zs (ws.map E.tt).toFinset) :
  a8 false ws=2^pairs.length - 1:=by
 have hm:=Bl h
 apply Nat.eq_of_testBit_eq;intro r
 rw [y5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=E8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (t6 M pairs[r].1 pairs[r].2) (fun _ _ hz=>False.elim (Finset.notMem_empty _ hz)) hm
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [m2 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d0 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [m2 (hwf w hw)] at hwr;simp [hr] at hwr
def k6 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c3 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def w2 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c3 (Nat.beq a.tt target)
    (c3 (Nat.beq b.tt target)
    (c3 (Nat.beq (Nat.land a.tt b.tt) target)
       (Nat.beq (Nat.lor a.tt b.tt) target))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d4 (Nat.land a.tt b.tt) fun ab =>
      d4 (Nat.lor a.tt b.tt) fun aob =>
       c3 (Nat.beq a.tt target)
       (c3 (Nat.beq b.tt target)
       (c3 (Nat.beq c.tt target)
       (c3 (Nat.beq (Nat.land ab c.tt) target)
       (c3 (Nat.beq (Nat.lor aob c.tt) target)
       (c3 (Nat.beq (Nat.lor ab c.tt) target)
       (c3 (Nat.beq (Nat.land aob c.tt) target)
       (c3 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (c3 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (c3 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
lemma F5 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:e1 (a9 M) (d1 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  k6 target ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=v3 hnd h
  simp [k6,ha]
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
     simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [k6,e9,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [k6,e9,Bool.or_eq_true,Nat.beq_eq,e7];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [k6,e9,Bool.or_eq_true,Nat.beq_eq,d8];right;rw [h1,h2,Nat.or_comm,← he]
  . exact Bool.noConfusion hfl
lemma Cl {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:e1 (a9 M) (d1 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  w2 target ws=true:=by
 by_cases h1:zs.length<=1
 . have hr1:=F5 hnd h h1
   cases ws with
   | nil=>simp [k6] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [k6,w2] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [k6,e9,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [w2,e9,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h' | h'
      . exact Or.inr (Or.inr (Or.inl h'))
      . exact Or.inr (Or.inr (Or.inr h'))
     | cons _ _=>simp [k6] at hr1
 . have hlen2:zs.length=2:=by omega
   match zs,hlen2,h with
   | [z1,z2],_,h =>
    rcases h with ⟨s1,⟨A1,r1,⟨a,b,hab,rfl,hz1⟩,hout1,hs0,rfl⟩,htl1⟩ | ⟨hfl,_⟩
    . rcases htl1 with ⟨f3,⟨A2,j7,⟨u,v,huv,rfl,hz2⟩,hout2,hs1,rfl⟩,htl2⟩ | ⟨hfl,_⟩
      . change insert z2 j7={target} at htl2
        have hz2_nr2:z2 ∉ j7:=fun hm=>hout2 (hs1 ▸ Finset.mem_union_right _ hm)
        have hr2_0:j7=∅:=by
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
        have hz2_zc:z2 ∈ a9 M z1 c:=by
         have hu:u ∈ ({z1,c}:Finset ℕ):=huv_eq ▸ by simp
         have hv:v ∈ ({z1,c}:Finset ℕ):=huv_eq ▸ by simp
         simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
         rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
         . exact absurd rfl huv
         . exact hz2
         . exact y9 M u v ▸ hz2
         . exact absurd rfl huv
        have hcard_s:(ws.map E.tt).toFinset.card=ws.length:=by
         rw [List.toFinset_card_of_nodup hnd,List.length_map]
        by_cases hc_ab:c=a\/c=b
        ·
         have hs0':(ws.map E.tt).toFinset={a,b}:=by
          rw [hs0];ext x;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];rcases hc_ab with rfl | rfl <;> tauto
         have hlen:ws.length=2:=by rw [← hcard_s,hs0',Finset.card_pair hab]
         have hz2_simpl:z2=a\/z2=b\/z2=(a&&&b)\/z2=(a|||b):=by
          simp only [a9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2_zc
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
          simp only [w2,e9,Bool.or_eq_true,Nat.beq_eq,e7,d8]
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
         have h3:=G2 hnd hsub ht0 ht1 (h8 h) (by omega)
         match ws,hlen3,h3 with
         | [x,y,w],_,h3=>exact h3
      . exact Bool.noConfusion hfl
    . exact Bool.noConfusion hfl
def T4 (m60 guard:ℕ) (maxNext sz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt pz0:ℕ):Bool :=
 (d4 (Nat.xor m60 a.lo) fun zlo =>
  d4 (Nat.xor m60 a.hi) fun zhi =>
  d4 (Nat.land a.hi a.s1) fun zs0 =>
  d4 (Nat.lor (Nat.lor preCut0 (a8 false post)) zs0) fun baseZ0 =>
  w9 pre post fun r =>
   c3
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
def T5 (cell m60 guard:ℕ) (maxNext sz pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt:ℕ):Bool :=
 d4 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (T4 m60 guard maxNext sz next0 a preCut0 pre post tt pz0)
    (j2 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def z8 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E):Bool :=
 d4 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (T5 cell m60 guard maxNext sz pz next0 ws a preCut0 pre post tt)
   (q9 ls a.tt tt)
def D2 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (z8 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post))
  rem pre preCut0
def q6 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (preCut0:ℕ) (r post:List E):List m1 :=
 let tt:=Nat.xor cell a.tt
 if !q9 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !j2 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:E:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (a8 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def q3 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List m1
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  q6 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  q3 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
theorem Fq (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (preCut0:ℕ) (pre post:List E) :
  z8 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post =
   (q6 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any
    (fun s=>next0 s.ls s.pz s.ws):=by
 unfold z8 T5 T4 q6
 simp only [k7,h6,N0,e9]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases q9 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases j2 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,B8,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem Fp (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut0,
   D2 cell m60 guard maxNext sz ls pz next0 ws rem pre preCut0 =
    (q3 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool)
   (D2 cell m60 guard maxNext sz ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (z8 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post)=_
  rw [h6,ih,Fq]
  simp only [q3,List.any_append]
  cases (q6 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
lemma Dc {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut0:ℕ) (post:List E) (c:m1),
   c ∈ q6 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut0 (a8 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ q3 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut0:=by
 intro l0;induction l0 with
 | nil=>intro acc accCut0 post c hc;simp only [List.nil_append,List.reverse_nil,q7,d8,Nat.or_zero] at hc ⊢;exact List.mem_append_left _ hc
 | cons x l0 ih =>
  intro acc accCut0 post c hc
  simp only [List.cons_append,q3,List.mem_append];right
  apply ih (x::acc) (Nat.lor accCut0 x.s0) post c
  simpa [List.reverse_cons,List.append_assoc,i0,d0,d8,Nat.or_assoc] using hc
structure J where
 nb:Bool
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
def C7 (cell target m60 guard:ℕ) (nk:ℕ) (next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d4 (u9 ws) fun sz =>
  c3 (i4 target ws) (w8 cell m60 guard false (Nat.succ nk) sz ls pz next0 ws ws [] 0)
def D0 (cell target m60 guard:ℕ) (nk:ℕ)
  (next1 next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d4 (u9 ws) fun sz =>
  d4 (Nat.succ nk) fun maxNext =>
   c3 (i4 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (c3 (w8 cell m60 guard true maxNext sz ls pz next1 ws ws [] 0)
        (D2 cell m60 guard maxNext sz ls pz next0 ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false (w8 cell m60 guard false maxNext sz ls pz next1 ws ws [] 0)
      (Nat.beq (a8 false ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def t9 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool) :=
 Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
  (fun _ _ ws=>i4 target ws,fun _ _ ws=>i4 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
    (fun _ _ ws=>k4 target ngoal ws,fun _ _ ws=>k6 target ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
      (fun _ _ ws=>q8 cell target ngoal ws,fun _ _ ws=>w2 target ws)
      (fun k2 _ =>
       Prod.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
        (fun ih1 ih0 =>
         (D0 cell target m60 guard (Nat.succ (Nat.succ k2)) ih1 ih0,
          C7 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0))
        ih)
      k1)
    k)
def U (cell target ngoal m60 guard:ℕ) (nb:Bool) (k ls pz:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
  (t9 cell target ngoal m60 guard k).2
  (t9 cell target ngoal m60 guard k).1
  nb ls pz ws
def j4 (cell m60 guard:ℕ) (nk:ℕ) (st0:J):List J :=
 let sz:=u9 st0.ws
 let maxNext:=Nat.succ nk
 if st0.nb then
  if Nat.beq sz (Nat.succ maxNext) then
   if Nat.beq (a8 false st0.ws) m60 then
    (i8 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩)
   else []
  else
   (i8 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩) ++
   (q3 cell m60 guard maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
 else
  (i8 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
theorem I1 (cell target ngoal m60 guard:ℕ) (k:ℕ) (st0:J) :
  U cell target ngoal m60 guard st0.nb (k+3) st0.ls st0.pz st0.ws =
   (i4 target st0.ws||(j4 cell m60 guard (k+2) st0).any
    (fun s=>U cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)):=by
 cases hnb:st0.nb
 . unfold U j4
   simp only [hnb,Bool.false_eq_true,↓reduceIte]
   change C7 cell target m60 guard (k+2) (t9 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold C7
   simp only [k7,e9,H8,List.any_map,Function.comp_def]
 . unfold U j4
   simp only [hnb,↓reduceIte]
   change D0 cell target m60 guard (k+2)
    (t9 cell target ngoal m60 guard (k+2)).1
    (t9 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold D0
   simp only [k7,e9,h6,H8,Fp]
   congr 1
   cases Nat.beq (u9 st0.ws) (Nat.succ (Nat.succ (k+2)))
   . simp [List.any_append,List.any_map,Function.comp_def]
   . cases Nat.beq (a8 false st0.ws) m60 <;> simp [List.any_map,Function.comp_def]
theorem B3 (cell target ngoal m60 guard k:ℕ) (L:List J)
  (h1:L.all (fun s=>!i4 target s.ws)=true)
  (h2:(L.flatMap (j4 cell m60 guard (k+2))).all
   (fun s=>!U cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!U cell target ngoal m60 guard s.nb (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true];intro s hs
 rw [I1]
 have hng:i4 target s.ws=false:=by simpa using List.all_eq_true.mp h1 s hs
 rw [hng,Bool.false_or,Bool.not_eq_true']
 cases h:(j4 cell m60 guard (k+2) s).any (fun c=>U cell target ngoal m60 guard c.nb (k+2) c.ls c.pz c.ws)
 . rfl
 . exfalso
   obtain ⟨c,hc,hnc⟩:=List.any_eq_true.mp h
   have hm:c ∈ L.flatMap (j4 cell m60 guard (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=List.all_eq_true.mp h2 c hm
   simp [hnc] at this
def i9 (nb:Bool) (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a7 pz l<=62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   e2 (a9 M_l) (d1 M_l) (!nb) u (avM_fn M_l) av /\
   (∀ w ∈ ws,d9 M_l av (w.tt&&&M_l)) /\
   a7 pz l+lb_l+d5 ws l=32+u+k
lemma v5 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e0 (a9 p.1) (d1 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (hinv:i9 nb avM_fn lanes k pz ws)
  (htr:e1 (a9 M) (d1 M) target nb zs (ws.map E.tt).toFinset) (hle:zs.length<=k) :
  pz&&&g1 lanes.length=g1 lanes.length:=by
 rw [r7 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map E.tt).toFinset,d9 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Bo hsub_l ht0_l ht1_l nb zs (ws.map E.tt).toFinset av htr hav_fs
 have hb_all:=F6 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact hno (G8 hb_all (by omega))
 have hfc:=Ch hnd hwf hl
 omega
lemma Bu {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {nb:Bool} {k pz:ℕ} {ws r:List E} {a b nw:E} (isOr:Bool)
  (hwf_a:b9 M pairs lanes a) (hwf_b:b9 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ a9 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:i9 nb avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a7 pz l)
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
  i9 nb avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a7 pz0 l<=62 /\
   a7 pz0 l+a7 nw.c l=a7 pz l+a7 (a.c&&&b.c) l):=by
 have hac_bl:=l4 hwf_a
 have hbc_bl:=l4 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=v2 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact q5 (q5 hwf_a.ha.1 hwf_b.ha.1) (v2 hwf_a.hb.1)
  . exact q5 (v2 hwf_a.ha.1) (q5 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a7 nw.c l<=1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m3,v9]
  . exact De h1 h2 h3 h4
  . exact Dg h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a7 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [m3]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (C2 h1 h2).1
 have hadd:=F1 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=g6 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Cd hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,a7 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=a7 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a7 ((pz+(a.c&&&b.c)) - nw.c) l+a7 nw.c l=a7 pz l+a7 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hcz:=hzc_le1 l hl
  have hle_cz:a7 (a.c&&&b.c) l<=a7 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e2 (a9 M_l) (d1 M_l) (!nb) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),d9 M_l av' (w.tt&&&M_l)) /\
    a7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d5 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d5 ws l=a7 a.c l+a7 b.c l+d5 r l:=by
   rw [G6 hperm l];simp only [d5,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d5 (nw::r) l=a7 nw.c l+d5 r l:=by
   simp only [d5,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:a7 a.c l=0/\a7 b.c l=0
  . rcases F7 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,E9 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:a7 (a.c&&&b.c) l=0:=by rw [m3,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,F2 hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:a7 (a.c&&&b.c) l=0:=by rw [m3,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a7 a.c l=1\/a7 b.c l=1:=by omega
    have hz_in:d9 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (i5 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g9,h0];left;simp
         . rw [h9,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g9,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [h9,h1,Nat.or_comm,m4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (i5 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g9,h0];left;simp
         . rw [h9,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g9,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [h9,h1,m4 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Dd hca1 hcb1).2 hone
      rw [m3] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=g6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d5 (nw::b::r) l=a7 b.c l+d5 (nw::r) l:=by
    simp only [d5,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d5 (nw::a::r) l=a7 a.c l+d5 (nw::r) l:=by
    simp only [d5,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=g6 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d5 (nw::a::b::r) l=a7 a.c l+a7 b.c l+d5 (nw::r) l:=by
    simp only [d5,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Bx {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (hwf_a:b9 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d1 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:i9 true avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a7 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  i9 false avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a7 pz0 l<=62/\a7 pz0 l=a7 pz l - a7 a.c l):=by
 have hac_bl:=l4 hwf_a
 have hsub0:=g6 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e2 (a9 M_l) (d1 M_l) true u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),d9 M_l av' (w.tt&&&M_l)) /\
    a7 (pz - a.c) l+lb_l+d5 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d5 ws l=a7 a.c l+d5 r l:=by
   rw [G6 hperm l];simp only [d5,List.map_cons,List.sum_cons]
  have hsum_nwr:d5 (nw::r) l=a7 a.c l+d5 r l:=by
   simp only [d5,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:a7 a.c l=0
  . rcases F8 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,F0 (E9 hr_av),?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,F3 hr_av ha' hz',?_,by omega⟩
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
  . have hca1':a7 a.c l=1:=by omega
    have hz_in:d9 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,v8 (hL_sub _ hmem)]
     rcases (i5 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,av,F0 hr_av,?_,by omega⟩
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
 . have hsa:=g6 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d5 (nw::a::r) l=a7 a.c l+d5 (nw::r) l:=by
    simp only [d5,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Dn {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e0 (a9 p.1) (d1 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k ls pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (hinv:i9 nb avM_fn lanes (k+3) pz ws)
  (hpor:g4 (a9 M) (d1 M) target nb ls zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k+3) (hng:ws.map E.tt≠[target]) :
  ∃ c ∈ j4 M (2^pairs.length - 1) (g1 lanes.length) (k+2) ⟨nb,ls,pz,ws⟩,
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b9 M pairs lanes w) /\
    i9 c.nb avM_fn lanes (k+2) c.pz c.ws /\
    g4 (a9 M) (d1 M) target c.nb c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=k9 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=v3 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  have hge32:∀ l < lanes.length,32<=a7 pz l :=
   (r7 lanes.length pz hinv.1).mp (v5 hL_ok hnd hwf hinv htr hle)
  let m60:=2^pairs.length - 1
  let gd:=g1 lanes.length
  rcases hpor with ⟨s',⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
           ⟨hnb,s',⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩
  . have htl_tr:=k9 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=l3 (h8 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
      (cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
      (cws.map E.tt).toFinset=insert z rest ->
      (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
      ⟨cls,cpz,cws⟩ ∈ p0 m60 chkT chkS cls cpz cws:=by
     intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
     unfold p0;cases chkT
     . simp only [Bool.false_eq_true,↓reduceIte]
       cases chkS
       . simp
       . have hd:=B1 hp hnc hwfc (hfc ▸ h8 htl_tr) hle' (hS rfl)
         simp [hd,m60]
     . have h0:=t0 hp hnc hwfc (hfc ▸ h8 htl_tr) hle' (hT rfl)
       simp [h0,m60]
    have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have hb_mem:b_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
    obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
    have hwab:wa≠wb:=fun he=>hab_tt (congrArg E.tt he)
    have go:∀ {d:Bool} {a b:E} {l0 l1 post:List E},
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map E.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ a9 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->a8 d cws=m60) ->
      ∃ c ∈ i8 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b9 M pairs lanes w) /\
        i9 nb avM_fn lanes (k+2) c.pz c.ws /\
        g4 (a9 M) (d1 M) target nb c.ls zs' (c.ws.map E.tt).toFinset:=by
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
     have hwf_a:b9 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:b9 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,b9 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:j2 M z ws=true :=
      G5 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:q4 ls a.tt b.tt z=true:=Fh ls a.tt b.tt z hpor_ab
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
     have hwf_nw:b9 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact Gm hwf_a hwf_b
      . subst hz_eq;exact Nd hwf_a hwf_b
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
     have hli:=Bu (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,b9 M pairs lanes w) /\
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
     have hstep_inv':i9 nb avM_fn lanes (k+2) cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=v5 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [r7 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(r7 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hac_bl:=l4 hwf_a;have hbc_bl:=l4 hwf_b
      have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
      have h31_all:∀ j < lanes.length,31<=a7 pz0 j:=by
       intro j hj
       have hrel:a7 pz0 j+a7 nw.c j=a7 pz j+a7 (a.c&&&b.c) j:=(hli.2.2 j hj).2
       have h32:=hge32 j hj
       have hzc1:a7 nw.c j<=1:=((l4 hwf_nw).2 j hj).1
       omega
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcpz_eq <;> rw [hcpz_eq] at h32c
      . exact h32c
      . have hsb:=g6 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsb.2 l hl] at h32c;omega
      . have hsa:=g6 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
      . have hsa:=g6 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        have hsab:=g6 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
         rw [hsa.2 j hj];have:=h31_all j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsab.2 l hl,hsa.2 l hl] at h32c;omega
     have hcut:a8 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) (a8 d post)=a8 d r:=by
      simp [r,H1,Nat.or_assoc]
     have hmem_one:⟨z,cpz,cws⟩ ∈ j3 M m60 gd d (k+3) ws.length ls pz ws a b (d0 d a) (d0 d b)
       (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) (j5 (l0.reverse++[]) l1.reverse post) post isOr:=by
      have hr_of:j5 (l0.reverse++[]) l1.reverse post=r:=by simp [j5,r,List.append_assoc]
      rw [hr_of]
      unfold j3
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
      have hbz_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a8 d l0)) (a8 d l1)) (a8 d post))
        (if d=true then
         Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else
         Nat.land (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
           (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        d0 d nw|||a8 d r:=by
       rw [hbase_cut,d8,Nat.or_comm];cases d <;> cases isOr <;> rfl
      simp only [List.mem_append,hnw_eq,hbz_eq]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq <;> subst hcws_eq hcpz_eq
      . left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (d0 d nw|||a8 d r) m60=true:=by simpa [Nat.beq_eq,i0] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc
         (fun h=>Bool.noConfusion h)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d0 d nw|||a8 d r) (d0 d b)) m60=true:=by
         rw [Nat.beq_eq];rw [i0,i0] at hcut
         rw [d8,Nat.or_assoc,Nat.or_comm (a8 d r) (d0 d b)];exact hcut
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d0 d nw|||a8 d r) (d0 d a)) m60=true:=by
         rw [Nat.beq_eq];rw [i0,i0] at hcut
         rw [d8,Nat.or_assoc,Nat.or_comm (a8 d r) (d0 d a)];exact hcut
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
     have hmem_out:⟨z,cpz,cws⟩ ∈ i8 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ i8 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Cg l0 [] 0 l1 post ⟨z,cpz,cws⟩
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
    unfold j4;simp only [M6]
    cases hnb:nb
    . simp only [Bool.false_eq_true,↓reduceIte]
      have hcut_m:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->a8 false cws=m60 :=
       fun _ _ hwfc hfc=>G3 hp hwfc (hfc ▸ (hnb ▸ htl_tr))
      obtain ⟨l0,l1,post,hws | hws⟩:=C5 hwa_in hwb_in hwab
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (y9 M wa.tt wb.tt ▸ hz) (by tauto) hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
    . simp only [↓reduceIte]
      split_ifs with htight hcut0
      . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
        have hcut_child:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
          (cws.map E.tt).toFinset=insert z rest->a8 false cws=m60:=by
         intro cws hnc hwfc hfc
         have hwr:ws.length<=rest.card+2:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
          have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
          have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have hclen:cws.length=k+3:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr];omega
         exact t0 hp hnc hwfc (hfc ▸ h8 htl_tr) hle' hclen
        obtain ⟨l0,l1,post,hws | hws⟩:=C5 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (y9 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . exfalso
        have h0:=t0 hp hnd hwf (h8 htr) hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      . obtain ⟨l0,l1,post,hws | hws⟩:=C5 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair
           (fun _ _ hwfc hfc=>t1 hp hwfc (hfc ▸ h8 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (y9 M wa.tt wb.tt ▸ hz) (by tauto)
           (fun _ _ hwfc hfc=>t1 hp hwfc (hfc ▸ h8 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
  . subst hnb
    have htl_tr:=k9 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=l3 (h8 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
    have hz_props:=Finset.mem_filter.mp hz
    have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
    have hws_le:ws.length<=k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
     have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
    have hfr:j2 M z ws=true :=
     G5 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
    have hpor_u:q9 ls a.tt z=true:=En ls a.tt z (by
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
    have hwf_a:b9 M pairs lanes a:=hwf a ha_in
    have hwf_r:∀ w ∈ r,b9 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
    let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
    have hwf_nw:b9 M pairs lanes nw:=by
     subst hzeq
     exact Gn (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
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
    have hli:=Bx (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
    have hwfc:∀ w ∈ cws,b9 M pairs lanes w:=by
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
    have hcpz_gd:cpz&&&gd=gd:=v5 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
    have hpz0_gd:(pz - a.c)&&&gd=gd:=by
     rw [r7 lanes.length (pz - a.c) hpz0_lt]
     intro l hl
     have h32c:=(r7 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
     cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
     . exact h32c
     . have hac_bl:=l4 hwf_a
       have hsa:=g6 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
        (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
       rw [hsa.2 l hl] at h32c;omega
    have hcut0:a8 false cws=m60:=G3 hp hwfc (hfc ▸ htl_tr)
    have hbase_cut0:Nat.lor (Nat.lor 0 (a8 false l0)) (a8 false post)=a8 false r:=by
     simp [r,H1]
    have hun:⟨z,cpz,cws⟩ ∈ q6 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (a8 false l0)) r post:=by
     unfold q6
     have hpor':q9 ls a.tt (Nat.xor M a.tt)=true:=by simpa [u7,← hzeq] using hpor_u
     have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
     have hfr':j2 M (Nat.xor M a.tt) ws=true:=by simpa [u7,← hzeq] using hfr
     simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
     have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩:E)=nw:=by
      simp [nw,hzeq]
     have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (a8 false l0)) (a8 false post)) (Nat.land a.hi a.s1)=d0 false nw|||a8 false r:=by
      rw [hbase_cut0,d8,Nat.or_comm];rfl
     rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
     cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
     . left
       have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
       have hcut_b:Nat.beq (d0 false nw|||a8 false r) m60=true:=by simpa [Nat.beq_eq,i0] using hcut0
       simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     . right
       have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
       have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
       have hcut_b:Nat.beq (Nat.lor (d0 false nw|||a8 false r) a.s0) m60=true:=by
        rw [Nat.beq_eq];rw [i0,i0] at hcut0;simp only [d0] at hcut0
        change (nw.s0|||a8 false r)|||a.s0=m60
        rw [Nat.or_assoc,Nat.or_comm (a8 false r) a.s0];exact hcut0
       simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
    have hmem_un:⟨z,cpz,cws⟩ ∈ q3 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
     have htmp:⟨z,cpz,cws⟩ ∈ q3 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
      apply Dc l0 [] 0 post ⟨z,cpz,cws⟩
      simpa [r] using hun
     rwa [← hws] at htmp
    unfold j4;simp only [M6,↓reduceIte]
    have hne_cap:Nat.beq ws.length (k+4)=false:=by
     cases hb:Nat.beq ws.length (k+4)
     . rfl
     . have:=Nat.beq_eq.mp hb;omega
    simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
    exact ⟨⟨false,z,cpz,cws⟩,List.mem_append_right _ (List.mem_map.mpr ⟨⟨z,cpz,cws⟩,hmem_un,rfl⟩),
     zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem Cw {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e0 (a9 p.1) (d1 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,b9 M pairs lanes w) ->
   i9 nb avM_fn lanes k pz ws ->
   g4 (a9 M) (d1 M) target nb ls zs (ws.map E.tt).toFinset ->
   zs.length<=k ->
   U M target (M^^^target) (2^pairs.length - 1) (g1 lanes.length) nb k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=v3 hnd hpor
  cases nb <;> simp [U,t9,H5,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . exact F5 hnd (k9 hpor) hle
   . exact G1 hnd (h8 (k9 hpor)) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . exact Cl hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (k9 hpor) hle
    . exact G2 hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (h8 (k9 hpor)) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    have hst:=I1 M target (M^^^target) (2^pairs.length - 1) (g1 lanes.length) k ⟨nb,ls,pz,ws⟩
    rw [hst,Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [H5,hg]
    . right;rw [List.any_eq_true]
      obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Dn hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c,hc,ih c.nb c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
end NB1Kernel
section CircP
def d6:ℕ:=36
def d3:ℕ:=68719476735
def e4:ℕ:=13462634227
lemma Em:d3=2^d6 - 1:=by decide +kernel
lemma m6 (r:ℕ):d3.testBit r=decide (r < d6):=by
 rw [Em,Nat.testBit_two_pow_sub_one]
def I3:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Tc (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def l8:List (List Bool):=I3.map Tc
def F:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def E2 (M:ℕ):Finset ℕ:=(F.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def u6 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (f1 pairs w.tt)&&Nat.beq w.hi (f5 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (i2 w.tt lanes)&&Nat.beq w.b (i3 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def v0 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=f1 pairs w
 let hi:=f5 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=i2 w lanes
 let b:=i3 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def j1:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then j1 xs acc else j1 xs (x::acc)
lemma H4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:u6 M pairs lanes w=true):b9 M pairs lanes w:=by
 unfold u6 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e7,d8,u7] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Ci w.tt lanes
 . rw [hb];exact Cj w.tt lanes
def g0 (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def c1 (E:List (List Bool)) (i:ℕ):ℕ:=l9 (E.map fun w=>w.getD i false)
theorem Dh (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem j9 (E:List (List Bool)) (i r:ℕ) :
  (c1 E i).testBit r=(E.getD r []).getD i false:=by
 rw [c1,B9,Dh]
theorem C4 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem C3 {E:List (List Bool)} {r:ℕ} (h:E.length<=r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Dj {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (g0 w g).getD i false=w.getD i false:=by
 simp only [g0,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Di {w:List Bool} {g:Gate} :
  (g0 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [g0,List.getD_eq_getElem?_getD]
theorem H2 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>g0 w g)).getD r []=if r < E.length then g0 (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem C8 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):c1 (E.map (fun w=>g0 w g)) i=c1 E i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j9,j9,H2]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Dj (by rw [hl _ (C4 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [C3 (Nat.le_of_not_lt h)]
theorem Do {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L<=i):c1 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j9,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (C4 h)];exact hi)
 . rw [C3 (Nat.le_of_not_lt h)];rfl
theorem Ep {E:List (List Bool)} (hN:E.length=d6) (i r:ℕ) (hr:d6<=r) :
  (c1 E i).testBit r=false:=by
 rw [j9,C3 (by omega)];rfl
lemma H9 {x:ℕ} (hx:∀ r,d6<=r->x.testBit r=false):x&&&d3=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,m6]
 by_cases h:r < d6 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma I7 {x:ℕ} (hx:∀ r,d6<=r->x.testBit r=false):x|||d3=d3:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,m6]
 by_cases h:r < d6 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def C9 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem l7 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d6) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < d6->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (d6<=r->z.testBit r=false)) :
  c1 (E.map (fun w=>g0 w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j9,H2]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Di (w:=E.getD r []) (g:=g)
   rw [hl _ (C4 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def w7 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>g0 w g)) E
theorem Ef (gs:List Gate) :
  ∀ E,w7 gs E=E.map (fun w=>gs.foldl g0 w):=by
 induction gs with
 | nil=>intro E;simp [w7]
 | cons g gs ih=>intro E;show w7 gs (E.map (fun w=>g0 w g))=_;rw [ih,List.map_map];rfl
lemma Qo:l8.length=d6:=by decide +kernel
lemma M5:∀ w ∈ l8,w.length=12:=by decide +kernel
lemma B5:e4≠0/\e4≠d3/\e4&&&d3=e4:=by decide +kernel
lemma Ev:(List.range 12).all (fun i =>
  let x:=c1 l8 i
  Nat.beq x 0||Nat.beq x d3||(F.map (fun u=>Nat.land u d3)).contains x)=true:=by decide +kernel
lemma Eu:l9 (I3.map (fun p=>(13462634227:ℕ).testBit (6*p.1.val+p.2.val)))=e4:=by decide +kernel
def m5 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Ct (i j w k:Nat) :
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
def e5:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>m5 i j (e5 xs w)
def B7:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (B7 xs)
theorem v4 (xs:List (Nat×Nat)) (w k:Nat) :
  (e5 xs w).testBit k=w.testBit (B7 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Ct i j _ k).trans (ih _)
theorem Cr (xs:List (Nat×Nat)):Function.Injective (e5 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(B7 xs).surjective k
 simpa only [v4] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Cq (xs:List (Nat×Nat)) (a b:Nat) :
  e5 xs (a&&&b)=e5 xs a&&&e5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v4,Nat.testBit_land]
theorem Cx (xs:List (Nat×Nat)) (a b:Nat) :
  e5 xs (a|||b)=e5 xs a|||e5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v4,Nat.testBit_lor]
theorem Cs (xs:List (Nat×Nat)) (a b:Nat) :
  e5 xs (a^^^b)=e5 xs a^^^e5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v4,Nat.testBit_xor]
theorem Ck (xs:List (Nat×Nat)):e5 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [v4]
def e8 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def t8:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::t8 xs (am/2) else t8 xs (am/2)
def B (am:ℕ):List ℕ:=t8 F am
theorem Ei {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):e8 M A ⊆ e8 M A':=by
 intro x hx
 simp only [e8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem H0 (L:List ℕ):∀ (am a:ℕ),a ∈ t8 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [t8] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [t8] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
def c7 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def T (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=k3 M target (List.range d6)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (j1 raw []).map (v0 pairs lanes)
def l5 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ):Bool :=
 let pairs:=k3 M target (List.range d6)
 Nat.beq (Nat.land M d3) M &&
 Nat.beq target (Nat.land e4 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g1 lanes.length) &&
 Nat.beq binit (k0 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e4 p.1) 0&&!Nat.beq (Nat.land e4 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K)) &&
 decide (inpw.map E.tt).Nodup &&
 inpw.all (u6 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def Z (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=k3 M target (List.range d6)
 Nat.beq (Nat.land M d3) M &&
 Nat.beq target (Nat.land e4 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g1 lanes.length) &&
 Nat.beq binit (k0 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e4 p.1) 0&&!Nat.beq (Nat.land e4 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
theorem Cy (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ) :
  l5 M target ngoal m60 guard binit K lanes inpw A =
   (Z M target ngoal m60 guard binit K lanes &&
   decide (inpw.map E.tt).Nodup &&
   inpw.all (u6 M (k3 M target (List.range d6)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem G9:∀ (xs acc:List ℕ) (y:ℕ),y ∈ j1 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [j1]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [j1,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [j1,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Da:∀ (xs acc:List ℕ),acc.Nodup->(j1 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [j1];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [j1,if_pos hc];exact ih acc h
  . rw [j1,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Qp (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(v0 pairs lanes w).tt=w:=rfl
theorem Ee (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (v0 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Qp]
theorem H6 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (T M target lanes A).map E.tt =
   j1 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Ee _ _ _
theorem Dq {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  u6 M pairs lanes (v0 pairs lanes y)=true:=by
 have e:u6 M pairs lanes (v0 pairs lanes y) =
   (Nat.beq (Nat.land y M) y&&!Nat.beq y 0&&!Nat.beq y M &&
   Nat.beq (f1 pairs y) (f1 pairs y)&&Nat.beq (f5 pairs y) (f5 pairs y) &&
   Nat.beq (Nat.xor (f1 pairs y) (f5 pairs y)) (Nat.xor (f1 pairs y) (f5 pairs y)) &&
   Nat.beq (Nat.land (f1 pairs y) (Nat.xor (f1 pairs y) (f5 pairs y)))
    (Nat.land (f1 pairs y) (Nat.xor (f1 pairs y) (f5 pairs y))) &&
   Nat.beq (i2 y lanes) (i2 y lanes)&&Nat.beq (i3 y lanes) (i3 y lanes) &&
   Nat.beq (Nat.lor (i2 y lanes) (i3 y lanes))
    (Nat.lor (i2 y lanes) (i3 y lanes))):=rfl
 rw [e,hy,h0,h1]
 simp [Nat.beq_refl]
theorem H3 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ T M target lanes A) :
  ∃ x ∈ A,w=v0 (k3 M target (List.range d6)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [T,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(G9 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem B6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:Z M target ngoal m60 guard binit K lanes=true) :
  l5 M target ngoal m60 guard binit K lanes (T M target lanes A) A=true:=by
 rw [Cy,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [H6];exact Da _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=H3 hw
   exact Dq (by rw [e7,e7,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((T M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [H6]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (G9 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=H3 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem G {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=Ek ha hl
theorem a3 {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem a5 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem b5 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=a3 (a3 h)
theorem b6 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=a5 (a3 h)
theorem b4 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=a3 (a5 h)
theorem b7 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=a5 (a5 h)
def z6 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
def X (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (e5 xs M) M' &&
 Nat.beq (e5 xs (Nat.land e4 M)) (Nat.land e4 M') &&
 let L1:=(z6 M A).map (e5 xs)
 let y1:=z6 M' A'
 L1.all (fun x=>y1.contains x)&&y1.all (fun x=>L1.contains x)
theorem Bp {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ z6 M A<->x ∈ e8 M A:=by
 simp only [z6,e8,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',e7]
 have hne:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (Nat.beq_eq.mp hb) h
 simp only [hne]
theorem Bw {l inpw:List E}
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
def i1 (g:Gate):Bool :=
 match g.op with
 | .not=>true
 | _=>false
theorem Bv (C:Circuit) :
  PEqualNP.NotBracket.notCount C=(C.gates.filter i1).length:=by
 unfold PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 rcases g with ⟨op,ins⟩
 cases op <;> rfl
theorem Df {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d6) (av:Finset ℕ) (hinv:∀ i,d9 d3 av (c1 E i))
  (g:Gate) (hg:C9 g) :
  ∃ z,(d9 d3 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ a9 d3 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ d1 d3 a)) /\
   c1 (E.map (fun w=>g0 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Ep hN
 have hmk:∀ r,d6<=r->d3.testBit r=false:=fun r hr=>by rw [m6];simp;omega
 have hmk':∀ r,r < d6->d3.testBit r=true:=fun r hr=>by rw [m6];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d3,Or.inl (Or.inr (Or.inl rfl)),l7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),l7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨d3,Or.inl (Or.inr (Or.inl rfl)),l7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c1 E i,Or.inl (hinv i),l7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j9,GateOp.eval],hi i r⟩
  . refine ⟨c1 E i,Or.inl (hinv i),l7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j9,GateOp.eval],hi i r⟩
  . refine ⟨d3^^^c1 E i,?_,l7 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d3^^^c1 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d3^^^c1 E i=d3
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,c1 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j9,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c1 E i&&&c1 E j,?_,l7 hl hN _ _ ?_⟩
    . by_cases hz0:c1 E i&&&c1 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c1 E i&&&c1 E j=d3
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,H9 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,H9 (hi i)];exact hinv i
            . by_cases he:c1 E i=c1 E j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j9,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨c1 E i|||c1 E j,?_,l7 hl hN _ _ ?_⟩
    . by_cases hz0:c1 E i|||c1 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c1 E i|||c1 E j=d3
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,I7 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,I7 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:c1 E i=c1 E j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j9,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨d3^^^c1 E i,?_,l7 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d3^^^c1 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d3^^^c1 E i=d3
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,c1 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j9,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
theorem Eg (gs:List Gate) (hg:∀ g ∈ gs,C9 g)
  (ht0:e4≠0) (ht1:e4≠d3) :
  ∀ (nb:Bool) (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),
   (gs.filter i1).length<=(if nb then 1 else 0) ->
   (∀ w ∈ E,w.length=L)->E.length=d6 ->
   (∀ i,d9 d3 av (c1 E i))->∀ o,c1 (w7 gs E) o=e4 ->
   e0 (a9 d3) (d1 d3) e4 nb gs.length av:=by
 induction gs with
 | nil =>
  intro nb L E av _ _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro nb L E av hnot hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Df hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>g0 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [g0,hl w0 hw0]
  have hN':(E.map (fun w=>g0 w g)).length=d6:=by simp [hN]
  have hnot_tail:(gs.filter i1).length<=(if nb then 1 else 0):=by
   have hfc:((g::gs).filter i1).length =
     (if i1 g then 1 else 0)+(gs.filter i1).length:=by
    cases h:i1 g <;> simp [h,Nat.add_comm]
   omega
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hgnot,a,ha,hz⟩
  . have hinv':∀ i,d9 d3 av (c1 (E.map (fun w=>g0 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [C8 hl g hi];exact hinv i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ av hnot_tail hl' hN' hinv' o ho)
  . have hinv':∀ i,d9 d3 (insert z av) (c1 (E.map (fun w=>g0 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [C8 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ (insert z av) hnot_tail hl' hN' hinv' o ho⟩)
  . have hfc:((g::gs).filter i1).length=1+(gs.filter i1).length:=by
     have hng:i1 g=true:=by simp [i1,hgnot]
     simp [hng,Nat.add_comm]
    have hnb_true:nb=true:=by
     cases nb
     . simp only [Bool.false_eq_true,↓reduceIte] at hnot;omega
     . rfl
    subst hnb_true
    have hnot0:(gs.filter i1).length<=0:=by
     simp only [↓reduceIte] at hnot;omega
    have hinv':∀ i,d9 d3 (insert z av) (c1 (E.map (fun w=>g0 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [C8 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨rfl,a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) false (L+1) _ (insert z av) hnot0 hl' hN' hinv' o ho⟩)
theorem By (xs:List (Nat×Nat)) (m g:Nat) (nb:Bool) (k:Nat) (s:Finset Nat) :
  e0 (a9 m) (d1 m) g nb k s ->
  e0 (a9 (e5 xs m)) (d1 (e5 xs m))
   (e5 xs g) nb k (s.image (e5 xs)):=by
 let f:=e5 xs
 have fi:Function.Injective f:=Cr xs
 have z0:f 0=0:=Ck xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Cq xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Cx xs a b)))
    . simpa only [Finset.image_insert] using ih nb _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hnb,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Cs xs m a)
    . simpa only [Finset.image_insert] using ih false _ next
def y6 (M:ℕ) (k:ℕ):Prop :=
 ¬ e0 (a9 M) (d1 M) (e4&&&M) true k (E2 M)
def H (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ e0 (a9 M) (d1 M) (e4&&&M) true k (e8 M A)
theorem a2 {M k:ℕ} (h:H M F k):y6 M k:=h
theorem E7 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':H M A' k):H M A k :=
 fun hb=>h' (y4 hb (Ei h))
theorem d2 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':H M A' k):H M A k :=
 E7 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem a4 (am:ℕ) {M k:ℕ} (h:y6 M k):H M (B am) k :=
 E7 (H0 F am) h
def N (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ e8 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ g4 (a9 M) (d1 M) (e4&&&M) true 0 zs S
theorem r5 {M K:ℕ} {A:List ℕ} (h:N M A K []) :
  H M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Cp hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem e3 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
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
   simp only [e8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
theorem G0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:l5 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (fun l=>c7 M req l&&V m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (O l),l⟩:J))).all
   (fun s=>!U M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  N M A K req:=by
 unfold l5 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e7,u7,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=k3 M target (List.range d6)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=G7 M target (List.range d6)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e0 (a9 p.1) (d1 p.1) (target&&&p.1) true (p.2 - 1) (e8 p.1 A):=by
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
 have hwf_l:∀ w ∈ l,b9 M pairs lanes w:=fun w hw =>
  H4 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [e8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':g4 (a9 M) (d1 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=k9 hpor'
 have htr_u:=h8 htr'
 have hcard_l:l.length<=K+1:=by
  have:=l3 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=F4 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=H7 hwf_l (by omega)
 have hsub_bi:=g6 lanes.length (k0 K lanes) (O l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i9 true (fun M'=>e8 M' A) lanes K (binit - O l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,e8 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
  exact v5 (avM_fn:=fun M'=>e8 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=t1 hpairs hwf_l htr_u
    rw [hl,q7] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d6,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d6
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m6] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d6,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d6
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
      simp only [pairs,k3,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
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
    . simp only [Bool.not_false];exact t1 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact t0 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact B1 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:c7 M req l=true:=by
  simp only [c7,List.all_eq_true,e7,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>c7 M req l&&V m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=Cw (avM_fn:=fun M'=>e8 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - O l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨true,0,Nat.sub binit (O l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
 change !U M target ngoal m60 guard true K 0 (binit - O l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
def w1:List E->ℕ->List E
 | [],_=>[]
 | w::ws,m=>if m % 2==1 then w::w1 ws (m/2) else w1 ws (m/2)
theorem C1 {α:Type} {l1 l2:List α} {p:α->Bool}
  (heq:l1=l2) (h:l2.all p=true):l1.all p=true:=heq ▸ h
def a6 (M:ℕ) (req:List ℕ):List E->List (List E)
 | []=>[[]]
 | w::ws =>
  let rest:=a6 M req ws
  if req.any (fun r=>Nat.land r M==w.tt) then
   rest.map (w::·)
  else
   rest++rest.map (w::·)
theorem Cb {M:ℕ} {req:List ℕ} {I l:List E}
  (hsub:List.Sublist l I) (hnd:(I.map E.tt).Nodup)
  (hreq:∀ r ∈ req,Nat.land r M ∈ I.map E.tt->Nat.land r M ∈ l.map E.tt) :
  l ∈ a6 M req I:=by
 induction hsub with
 | slnil=>simp [a6]
 | @cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hfalse:req.any (fun r=>Nat.land r M==w.tt)=false:=by
   rw [List.any_eq_false]
   intro r hr hbeq
   have heq:Nat.land r M=w.tt:=beq_iff_eq.mp hbeq
   have hmem:w.tt ∈ l.map E.tt:=heq ▸ hreq r hr (by rw [heq];exact List.mem_cons_self)
   exact hnd.1 ((hsub'.map E.tt).subset hmem)
  simp only [a6,hfalse,Bool.false_eq_true,↓reduceIte]
  exact List.mem_append_left _ (ih hnd.2 (fun r hr hws=>hreq r hr (List.mem_cons_of_mem _ hws)))
 | @cons_cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hih:l ∈ a6 M req ws:=ih hnd.2 (fun r hr hws=>by
   have hne:Nat.land r M≠w.tt:=fun h=>hnd.1 (h ▸ hws)
   have hmem:=hreq r hr (List.mem_cons_of_mem _ hws)
   simp only [List.map_cons,List.mem_cons] at hmem
   exact hmem.resolve_left hne)
  simp only [a6]
  split
  . exact List.mem_map_of_mem hih
  . exact List.mem_append_right _ (List.mem_map_of_mem hih)
theorem d7 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a6 M req (T M target lanes A)).filter
   (fun l=>c7 M req l&&V m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (O l),l⟩:J))).all
   (fun s=>!U M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  N M A K req:=by
 have hchkA:=B6 (A:=A) hchk
 apply G0 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((T M target lanes A).map E.tt).Nodup:=by
  unfold l5 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hreq':∀ r ∈ req,Nat.land r M ∈ (T M target lanes A).map E.tt->Nat.land r M ∈ l.map E.tt:=by
  simp only [c7,List.all_eq_true,List.contains_iff_mem] at hreq
  exact fun r hr _=>hreq r hr
 have hmem:l ∈ a6 M req (T M target lanes A):=Cb hsub hnd hreq'
 rw [List.all_eq_true] at hRoots
 exact hRoots _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hmem,(Bool.and_eq_true _ _).mpr ⟨hreq,hok⟩⟩))
theorem b2 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a6 M [] (T M target lanes A)).filter
   (V m60 guard binit K)).map
   (fun l=>(⟨true,0,Nat.sub binit (O l),l⟩:J))).all
   (fun s=>!U M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  H M A K:=by
 refine r5 (d7 (req:=[]) hchk hL ?_)
 simpa [c7] using hRoots
theorem b3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hOne:(let inpw:=T M target lanes A
       if V m60 guard binit K inpw then
        !U M target ngoal m60 guard true K 0 (Nat.sub binit (O inpw)) inpw
       else true)=true) :
  N M A K A:=by
 have hchkA:=B6 (A:=A) hchk
 apply G0 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((T M target lanes A).map E.tt).Nodup:=by
  unfold l5 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ T M target lanes A,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold l5 at hchkA
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA
  exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map E.tt:=by
  simp only [c7,List.all_eq_true,List.contains_iff_mem] at hreq
  exact hreq
 have hcov:∀ w ∈ T M target lanes A,w.tt ∈ l.map E.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw)
  exact heq ▸ hreq' r hr
 have hleq:l=T M target lanes A:=Bw hsub hnd hcov
 subst hleq
 simpa [hok] using hOne
theorem Dl (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hM:e5 xs M=M')
  (hT:e5 xs (e4&&&M)=e4&&&M')
  (hA:(e8 M A).image (e5 xs)=e8 M' A')
  (h:H M' A' k):H M A k:=by
 intro hb
 have hb':=By xs M (e4&&&M) true k (e8 M A) hb
 rw [hM,hT,hA] at hb'
 exact h hb'
theorem Y (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hchk:X xs M M' A A'=true)
  (h:H M' A' k):H M A k:=by
 unfold X at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e7,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12,h21⟩:=hchk
 apply Dl xs hM hT ?_ h
 ext y
 simp only [Finset.mem_image,← Bp]
 constructor
 . rintro ⟨x,hx,rfl⟩
   exact h12 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
 . intro hy
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (h21 y hy)
   exact ⟨x,hx,rfl⟩
theorem Cz {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:l5 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>c7 M req l&&V m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ g4 (a9 M) (d1 M) target true 0 zs (l.map E.tt).toFinset) :
  N M A K req:=by
 unfold l5 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e7,u7,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=k3 M target (List.range d6)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=G7 M target (List.range d6)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e0 (a9 p.1) (d1 p.1) (target&&&p.1) true (p.2 - 1) (e8 p.1 A):=by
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
 have hwf_l:∀ w ∈ l,b9 M pairs lanes w:=fun w hw=>H4 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [e8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':g4 (a9 M) (d1 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=k9 hpor'
 have htr_u:=h8 htr'
 have hcard_l:l.length<=K+1:=by
  have:=l3 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=F4 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=H7 hwf_l (by omega)
 have hsub_bi:=g6 lanes.length (k0 K lanes) (O l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i9 true (fun M'=>e8 M' A) lanes K (binit - O l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,e8 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
  exact v5 (avM_fn:=fun M'=>e8 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=t1 hpairs hwf_l htr_u
    rw [hl,q7] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d6,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d6
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m6] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d6,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d6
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
      simp only [pairs,k3,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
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
    . simp only [Bool.not_false];exact t1 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact t0 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact B1 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:c7 M req l=true:=by
  simp only [c7,List.all_eq_true,e7,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>c7 M req l&&V m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
end CircPNB
abbrev Be:List (ℕ×ℕ):=[]
abbrev mI:List E:=T 54080 21056 Be F
abbrev mU (k:ℕ) (s:J):Bool:=!U 54080 21056 33024 0xff 0 s.nb k s.ls s.pz s.ws
abbrev b8:List J:=((a6 54080 [] mI).filter (V 0xff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (O l),l⟩)
abbrev y1:List (ℕ×ℕ):=[(562434048,4)]
abbrev mJ:List E:=T 630607872 537284608 y1 (B 3775)
abbrev mV (k:ℕ) (s:J):Bool:=!U 630607872 537284608 93323264 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev j7:List J:=((a6 630607872 [] mJ).filter (V 0xfffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (O l),l⟩)
abbrev Bf:List (ℕ×ℕ):=[(13962051584,4)]
abbrev mK:List E:=T 13962104832 12887281664 Bf (B 3003)
abbrev mW (k:ℕ) (s:J):Bool:=!U 13962104832 12887281664 1074823168 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev nG:List J:=((a6 13962104832 [] mK).filter (V 0x3ffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (O l),l⟩)
abbrev Bg:List (ℕ×ℕ):=[]
abbrev mL:List E:=T 40358903808 4832100352 Bg (B 2975)
abbrev mX (k:ℕ) (s:J):Bool:=!U 40358903808 4832100352 35526803456 0x3ffff 0 s.nb k s.ls s.pz s.ws
abbrev nH:List J:=((a6 40358903808 [] mL).filter (V 0x3ffff 0 0 7)).map (fun l=>⟨true,0,Nat.sub 0 (O l),l⟩)
abbrev Bh:List (ℕ×ℕ):=[]
abbrev mM:List E:=T 11714560 2244608 Bh F
abbrev mY (k:ℕ) (s:J):Bool:=!U 11714560 2244608 9469952 0x1ff 0 s.nb k s.ls s.pz s.ws
abbrev nI:List J:=((a6 11714560 [] mM).filter (V 0x1ff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (O l),l⟩)
abbrev Bi:List (ℕ×ℕ):=[(11714560,4)]
abbrev mN:List E:=T 11714604 2244640 Bi F
abbrev mZ (k:ℕ) (s:J):Bool:=!U 11714604 2244640 9469964 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev nJ:List J:=((a6 11714604 [] mN).filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev Z7:List (ℕ×ℕ):=[(11714560,4)]
abbrev fZ:List E:=T 11717376 2247168 Z7 F
abbrev hY (k:ℕ) (s:J):Bool:=!U 11717376 2247168 9470208 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev jM:List J:=((a6 11717376 [] fZ).filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev Z8:List (ℕ×ℕ):=[(47256174636,6),(13962051597,6),(39738146853,6),(44034162729,6)]
abbrev gA:List E:=T 48330178605 12887261217 Z8 F
abbrev hZ (k:ℕ) (s:J):Bool:=!U 48330178605 12887261217 35442917388 0xfffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev jN:List J:=((a6 48330178605 [] gA).filter (V 0xfffffffff 8521760 8788065 7)).map (fun l=>⟨true,0,Nat.sub 8788065 (O l),l⟩)
abbrev Z9:List (ℕ×ℕ):=[(54080,4)]
abbrev gB:List E:=T 13958697792 12884922944 Z9 F
abbrev iA (k:ℕ) (s:J):Bool:=!U 13958697792 12884922944 1073774848 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev jO:List J:=((a6 13958697792 [] gB).filter (V 0x3ffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev Aa:List (ℕ×ℕ):=[(54080,4)]
abbrev gC:List E:=T 54093 21057 Aa (B 4093)
abbrev iB (k:ℕ) (s:J):Bool:=!U 54093 21057 33036 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev jP:List J:=((a6 54093 [] gC).filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev Ab:List (ℕ×ℕ):=[(10488360,4)]
abbrev gD:List E:=T 11537196 2099744 Ab F
abbrev iC (k:ℕ) (s:J):Bool:=!U 11537196 2099744 9437452 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev jQ:List J:=((a6 11537196 [] gD).filter (V 0xfffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev Ac:List (ℕ×ℕ):=[(13958697792,6),(14176800768,5),(14176748352,5),(218157888,5)]
abbrev gE:List E:=T 14176801600 12884922944 Ac F
abbrev iD (k:ℕ) (s:J):Bool:=!U 14176801600 12884922944 1291878656 0xfffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev jR:List J:=((a6 14176801600 [] gE).filter (V 0xfffffffff 8521760 8788064 6)).map (fun l=>⟨true,0,Nat.sub 8788064 (O l),l⟩)
abbrev Ad:List (ℕ×ℕ):=[]
abbrev gF:List E:=T 56720621568 4836032512 Ad (B 3069)
abbrev iE (k:ℕ) (s:J):Bool:=!U 56720621568 4836032512 51884589056 0x3ffff 0 s.nb k s.ls s.pz s.ws
abbrev jS:List J:=((a6 56720621568 [] gF).filter (V 0x3ffff 0 0 5)).map (fun l=>⟨true,0,Nat.sub 0 (O l),l⟩)
abbrev Ae:List (ℕ×ℕ):=[(42960158760,4)]
abbrev gG:List E:=T 47256174636 12886999072 Ae (B 2045)
abbrev iF (k:ℕ) (s:J):Bool:=!U 47256174636 12886999072 34369175564 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev jT:List J:=((a6 47256174636 [] gG).filter (V 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev Af:List (ℕ×ℕ):=[(47994372096,7),(44722028544,7),(40358903808,6)]
abbrev gH:List E:=T 49085153280 13424132096 Af (B 2045)
abbrev iG (k:ℕ) (s:J):Bool:=!U 49085153280 13424132096 35661021184 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev jU:List J:=((a6 49085153280 [] gH).filter (V 0x7ffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (O l),l⟩)
abbrev Ag:List (ℕ×ℕ):=[(6442451334,4)]
abbrev gI:List E:=T 15032386446 12884902530 Ag (B 3967)
abbrev iH (k:ℕ) (s:J):Bool:=!U 15032386446 12884902530 2147483916 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev jV:List J:=((a6 15032386446 [] gI).filter (V 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev Ah:List (ℕ×ℕ):=[(47256354816,6),(44034330624,6)]
abbrev gJ:List E:=T 48330362880 12887412736 Ah (B 2045)
abbrev iI (k:ℕ) (s:J):Bool:=!U 48330362880 12887412736 35442950144 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev jW:List J:=((a6 48330362880 [] gJ).filter (V 0x7ffffffff 2080 2145 7)).map (fun l=>⟨true,0,Nat.sub 2145 (O l),l⟩)
abbrev Ai:List (ℕ×ℕ):=[(47256354816,7),(44034330624,7),(13962104832,6)]
abbrev gK:List E:=T 48330362880 12887412736 Ai (B 3583)
abbrev iJ (k:ℕ) (s:J):Bool:=!U 48330362880 12887412736 35442950144 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev jX:List J:=((a6 48330362880 [] gK).filter (V 0x7ffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (O l),l⟩)
abbrev Aj:List (ℕ×ℕ):=[(41449684992,6),(7635468288,6)]
abbrev gL:List E:=T 42540466176 4866179072 Aj F
abbrev iK (k:ℕ) (s:J):Bool:=!U 42540466176 4866179072 37674287104 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev jY:List J:=((a6 42540466176 [] gL).filter (V 0x7ffffffff 2080 2080 6)).map (fun l=>⟨true,0,Nat.sub 2080 (O l),l⟩)
abbrev Ak:List (ℕ×ℕ):=[(54080,4)]
abbrev gM:List E:=T 218157888 21056 Ak (B 4093)
abbrev iL (k:ℕ) (s:J):Bool:=!U 218157888 21056 218136832 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev jZ:List J:=((a6 218157888 [] gM).filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev Al:List (ℕ×ℕ):=[(47994372096,7),(44722028544,7),(40358903808,6)]
abbrev gN:List E:=T 49085153280 13424132096 Al (B 4079)
abbrev iM (k:ℕ) (s:J):Bool:=!U 49085153280 13424132096 35661021184 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev kA:List J:=((a6 49085153280 [] gN).filter (V 0x7ffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (O l),l⟩)
abbrev Am:List (ℕ×ℕ):=[(10905191040,4)]
abbrev gO:List E:=T 11995710144 8623489728 Am (B 4093)
abbrev iN (k:ℕ) (s:J):Bool:=!U 11995710144 8623489728 3372220416 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev kB:List J:=((a6 11995710144 [] gO).filter (V 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev An:List (ℕ×ℕ):=[(11714560,4)]
abbrev gP:List E:=T 11980800 2510848 An F
abbrev iO (k:ℕ) (s:J):Bool:=!U 11980800 2510848 9469952 0x7fff 32 s.nb k s.ls s.pz s.ws
abbrev kC:List J:=((a6 11980800 [] gP).filter (V 0x7fff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev Ao:List (ℕ×ℕ):=[(15032386446,7),(15032442894,7),(58254,6),(15032443776,6),(6442475910,5),(10737459850,5)]
abbrev gQ:List E:=T 15032443790 12884927106 Ao (B 3967)
abbrev iP (k:ℕ) (s:J):Bool:=!U 15032443790 12884927106 2147516684 0x7ffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev kD:List J:=((a6 15032443790 [] gQ).filter (V 0x7ffffffff 34905131040 38177220705 8)).map (fun l=>⟨true,0,Nat.sub 38177220705 (O l),l⟩)
abbrev S7:List (ℕ×ℕ):=[(630607872,8)]
abbrev Mw:List E:=T 49085337600 13424283648 S7 (B 3775)
abbrev Qh (k:ℕ) (s:J):Bool:=!U 49085337600 13424283648 35661053952 0xffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Td:List J:=((a6 49085337600 [] Mw).filter (fun l=>c7 49085337600 [] l&&V 0xffffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev S8:List (ℕ×ℕ):=[(13962104832,8)]
abbrev Mx:List E:=T 49085337600 13424283648 S8 (B 3807)
abbrev Qi (k:ℕ) (s:J):Bool:=!U 49085337600 13424283648 35661053952 0xffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Te:List J:=((a6 49085337600 [1090785345] Mx).filter (fun l=>c7 49085337600 [1090785345] l&&V 0xffffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev S9:List (ℕ×ℕ):=[(40358903808,8)]
abbrev My:List E:=T 49085337600 13424283648 S9 (B 3823)
abbrev Qj (k:ℕ) (s:J):Bool:=!U 49085337600 13424283648 35661053952 0xffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Tf:List J:=((a6 49085337600 [67645734912,1090785345] My).filter (fun l=>c7 49085337600 [67645734912,1090785345] l&&V 0xffffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev T0:List (ℕ×ℕ):=[(47994552320,8),(47256354816,6),(749912064,6),(47994372096,6),(13962104832,6),(39738298368,6),(14180208640,7),(40349356032,6),(40358903808,6)]
abbrev Mz:List E:=T 49085337600 13424283648 T0 (B 3839)
abbrev Qk (k:ℕ) (s:J):Bool:=!U 49085337600 13424283648 35661053952 0xffffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev Tg:List J:=((a6 49085337600 [1056964608,67645734912,1090785345] Mz).filter (fun l=>c7 49085337600 [1056964608,67645734912,1090785345] l&&V 0xffffffffffffffff 9150170671482912 10007930452457697 9 l)).map (fun l=>⟨true,0,Nat.sub 10007930452457697 (O l),l⟩)
abbrev T1:List (ℕ×ℕ):=[(40358903808,8)]
abbrev Na:List E:=T 49085337600 13424283648 T1 (B 3999)
abbrev Ql (k:ℕ) (s:J):Bool:=!U 49085337600 13424283648 35661053952 0xffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Th:List J:=((a6 49085337600 [4363141380] Na).filter (fun l=>c7 49085337600 [4363141380] l&&V 0xffffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev T2:List (ℕ×ℕ):=[(40358903808,8)]
abbrev Nb:List E:=T 49085337600 13424283648 T2 (B 4015)
abbrev Qm (k:ℕ) (s:J):Bool:=!U 49085337600 13424283648 35661053952 0xffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ti:List J:=((a6 49085337600 [67645734912,4363141380] Nb).filter (fun l=>c7 49085337600 [67645734912,4363141380] l&&V 0xffffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev T3:List (ℕ×ℕ):=[(44722196480,8),(44034330624,6),(44711448576,6),(630607872,6),(13962104832,6),(44722028544,6),(39738298368,6),(14180208640,7),(40358903808,6)]
abbrev Nc:List E:=T 49085337600 13424283648 T3 (B 4031)
abbrev Qn (k:ℕ) (s:J):Bool:=!U 49085337600 13424283648 35661053952 0xffffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev Tj:List J:=((a6 49085337600 [1056964608,67645734912,4363141380] Nc).filter (fun l=>c7 49085337600 [1056964608,67645734912,4363141380] l&&V 0xffffffffffffffff 9150170671482912 10003601125423329 9 l)).map (fun l=>⟨true,0,Nat.sub 10003601125423329 (O l),l⟩)
abbrev L3:List (ℕ×ℕ):=[(49085153280,9),(47983017984,7),(698781696,7),(48330362880,8),(630607872,6)]
abbrev Gg:List E:=T 49085337600 13424283648 L3 (B 2047)
abbrev Hc (k:ℕ) (s:J):Bool:=!U 49085337600 13424283648 35661053952 0xffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Iz:List J:=((a6 49085337600 [1090785345,4363141380] Gg).filter (fun l=>c7 49085337600 [1090785345,4363141380] l&&V 0xffffffffffffffff 545392672 595994784 9 l)).map (fun l=>⟨true,0,Nat.sub 595994784 (O l),l⟩)
abbrev L5:List (ℕ×ℕ):=[(48330362880,9),(749912064,7),(44711448576,7),(14180208640,7),(49085153280,7)]
abbrev Gh:List E:=T 49085337600 13424283648 L5 (B 3583)
abbrev Hd (k:ℕ) (s:J):Bool:=!U 49085337600 13424283648 35661053952 0xffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Ja:List J:=((a6 49085337600 [34905131040,1090785345,4363141380] Gh).filter (fun l=>c7 49085337600 [34905131040,1090785345,4363141380] l&&V 0xffffffffffffffff 545392672 579479712 9 l)).map (fun l=>⟨true,0,Nat.sub 579479712 (O l),l⟩)
abbrev L7:List (ℕ×ℕ):=[(44711448576,7),(47256354816,6),(47983017984,7),(44722028544,6),(14176800768,6)]
abbrev Gi:List E:=T 49085337600 13424283648 L7 (B 4063)
abbrev He (k:ℕ) (s:J):Bool:=!U 49085337600 13424283648 35661053952 0xffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Jb:List J:=((a6 49085337600 [8726282760,34905131040,1090785345,4363141380] Gi).filter (fun l=>c7 49085337600 [8726282760,34905131040,1090785345,4363141380] l&&V 0xffffffffffffffff 545392672 596519138 9 l)).map (fun l=>⟨true,0,Nat.sub 596519138 (O l),l⟩)
abbrev M0:List (ℕ×ℕ):=[(49085153280,9)]
abbrev Gj:List E:=T 49085337600 13424283648 M0 (B 4079)
abbrev Hf (k:ℕ) (s:J):Bool:=!U 49085337600 13424283648 35661053952 0xffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Jc:List J:=((a6 49085337600 [67645734912,8726282760,34905131040,1090785345,4363141380] Gj).filter (fun l=>c7 49085337600 [67645734912,8726282760,34905131040,1090785345,4363141380] l&&V 0xffffffffffffffff 32 32 9 l)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev M1:List (ℕ×ℕ):=[(698781696,7),(749912064,7),(221564928,6),(44034330624,6),(47994372096,6)]
abbrev Gk:List E:=T 49085337600 13424283648 M1 (B 4087)
abbrev Hg (k:ℕ) (s:J):Bool:=!U 49085337600 13424283648 35661053952 0xffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Jd:List J:=((a6 49085337600 [1056964608,67645734912,8726282760,34905131040,1090785345,4363141380] Gk).filter (fun l=>c7 49085337600 [1056964608,67645734912,8726282760,34905131040,1090785345,4363141380] l&&V 0xffffffffffffffff 545392672 596523170 9 l)).map (fun l=>⟨true,0,Nat.sub 596523170 (O l),l⟩)
abbrev M2:List (ℕ×ℕ):=[(48330362880,9)]
abbrev Gl:List E:=T 49085337600 13424283648 M2 (B 4091)
abbrev Hh (k:ℕ) (s:J):Bool:=!U 49085337600 13424283648 35661053952 0xffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Je:List J:=((a6 49085337600 [16515072,1056964608,67645734912,8726282760,34905131040,1090785345,4363141380] Gl).filter (fun l=>c7 49085337600 [16515072,1056964608,67645734912,8726282760,34905131040,1090785345,4363141380] l&&V 0xffffffffffffffff 32 32 9 l)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev M3:List (ℕ×ℕ):=[(44722196480,8),(47994552320,8),(749912064,6),(44711448576,6),(13962104832,6),(44722028544,6),(44034330624,6),(47256354816,6),(14180208640,7)]
abbrev J3:List E:=T 49085337600 13424283648 M3 F
abbrev u4 (k:ℕ) (s:J):Bool:=!U 49085337600 13424283648 35661053952 0xffffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev M9:List J:=((a6 49085337600 [258048,16515072,1056964608,67645734912,8726282760,34905131040,1090785345,4363141380] J3).filter (fun l=>c7 49085337600 [258048,16515072,1056964608,67645734912,8726282760,34905131040,1090785345,4363141380] l&&V 0xffffffffffffffff 9150170671482912 9726524195223649 9 l)).map (fun l=>⟨true,0,Nat.sub 9726524195223649 (O l),l⟩)
abbrev w6:List J:=[255].map (fun m=>let l:=w1 J3 m;⟨true,0,Nat.sub 9726524195223649 (O l),l⟩)
abbrev z5:List J:=w6.flatMap (j4 49085337600 0xffffffffffffffff 9150170671482912 8)
abbrev Ap:List (ℕ×ℕ):=[(11714604,6)]
abbrev gR:List E:=T 11980845 2510881 Ap F
abbrev iQ (k:ℕ) (s:J):Bool:=!U 11980845 2510881 9469964 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev kE:List J:=((a6 11980845 [] gR).filter (V 0x7ffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev Aq:List (ℕ×ℕ):=[(10649640,4)]
abbrev gS:List E:=T 10915881 2494497 Aq F
abbrev iR (k:ℕ) (s:J):Bool:=!U 10915881 2494497 8421384 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev kF:List J:=((a6 10915881 [] gS).filter (V 0x3ffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev T8:List (ℕ×ℕ):=[(15032386446,6),(13958644557,6),(11811160779,5),(7516192775,4),(7516193216,4)]
abbrev Wj:List E:=T 16106128335 12884902595 T8 F
abbrev Yz (k:ℕ) (s:J):Bool:=!U 16106128335 12884902595 3221225740 0x7ffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev bP:List J:=((a6 16106128335 [] Wj).filter (V 0x7ffffffff 545392672 579475488 6)).map (fun l=>⟨true,0,Nat.sub 579475488 (O l),l⟩)
abbrev T9:List (ℕ×ℕ):=[(11995709451,6),(7633633287,6),(15267266560,4),(13958643725,4),(15032385550,4)]
abbrev Wk:List E:=T 16357785615 12918456323 T9 F
abbrev Za (k:ℕ) (s:J):Bool:=!U 16357785615 12918456323 3439329292 0x7ffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev bQ:List J:=((a6 16357785615 [] Wk).filter (V 0x7ffffffff 545392672 579479584 6)).map (fun l=>⟨true,0,Nat.sub 579479584 (O l),l⟩)
abbrev U0:List (ℕ×ℕ):=[(698613801,6),(630456357,5)]
abbrev Wl:List E:=T 766771245 539230241 U0 F
abbrev Zb (k:ℕ) (s:J):Bool:=!U 766771245 539230241 227541004 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev bR:List J:=((a6 766771245 [] Wl).filter (V 0x7ffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (O l),l⟩)
abbrev U1:List (ℕ×ℕ):=[(11995710155,7),(16106128335,7),(16357785615,7),(14176748365,7),(7633633728,6),(15267267456,6),(11995709451,6),(15032386446,6),(7633633287,6)]
abbrev Wm:List E:=T 16357786575 12918457027 U1 F
abbrev Zc (k:ℕ) (s:J):Bool:=!U 16357786575 12918457027 3439329548 0xffffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev bS:List J:=((a6 16357786575 [] Wm).filter (V 0xffffffffffffffff 9150170671482912 9722056338184289 8)).map (fun l=>⟨true,0,Nat.sub 9722056338184289 (O l),l⟩)
abbrev U2:List (ℕ×ℕ):=[(40349206848,6),(39738149184,6),(630458688,5)]
abbrev Wn:List E:=T 40358906176 4832102464 U2 (B 4093)
abbrev Zd (k:ℕ) (s:J):Bool:=!U 40358906176 4832102464 35526803712 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev bT:List J:=((a6 40358906176 [] Wn).filter (V 0x7ffffffff 133152 141409 7)).map (fun l=>⟨true,0,Nat.sub 141409 (O l),l⟩)
abbrev J4:List (ℕ×ℕ):=[(49085337600,10),(13962104845,9)]
abbrev Fs:List E:=T 49085337645 13424283681 J4 (B 4031)
abbrev Go (k:ℕ) (s:J):Bool:=!U 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Il:List J:=((a6 49085337645 [] Fs).filter (fun l=>c7 49085337645 [] l&&V 0xfffffffffffffffffffffffff 2080 2144 10 l)).map (fun l=>⟨true,0,Nat.sub 2144 (O l),l⟩)
abbrev J5:List (ℕ×ℕ):=[(11714604,7),(13962104845,8),(44034162729,7),(44711280681,7)]
abbrev Ft:List E:=T 49085337645 13424283681 J5 (B 3582)
abbrev Gp (k:ℕ) (s:J):Bool:=!U 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Im:List J:=((a6 49085337645 [1090785345] Ft).filter (fun l=>c7 49085337645 [1090785345] l&&V 0xfffffffffffffffffffffffff 8521760 9320611 10 l)).map (fun l=>⟨true,0,Nat.sub 9320611 (O l),l⟩)
abbrev J6:List (ℕ×ℕ):=[(49073541165,9),(40358903845,8),(13962104845,8),(47256174636,7),(39738298405,7),(44034162729,7),(11980845,7),(14180155405,7),(766771245,7)]
abbrev Fu:List E:=T 49085337645 13424283681 J6 (B 4094)
abbrev Gq (k:ℕ) (s:J):Bool:=!U 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev In:List J:=((a6 49085337645 [8726282760,1090785345] Fu).filter (fun l=>c7 49085337645 [8726282760,1090785345] l&&V 0xfffffffffffffffffffffffff 9150170671482912 10007999171930273 10 l)).map (fun l=>⟨true,0,Nat.sub 10007999171930273 (O l),l⟩)
abbrev J7:List (ℕ×ℕ):=[(49085337600,10)]
abbrev Fv:List E:=T 49085337645 13424283681 J7 F
abbrev Gr (k:ℕ) (s:J):Bool:=!U 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Io:List J:=((a6 49085337645 [63,1090785345] Fv).filter (fun l=>c7 49085337645 [63,1090785345] l&&V 0xfffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev U3:List (ℕ×ℕ):=[(21474837780,4)]
abbrev Wo:List E:=T 30064772892 12884903440 U3 (B 3069)
abbrev Ze (k:ℕ) (s:J):Bool:=!U 30064772892 12884903440 17179869452 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev bU:List J:=((a6 30064772892 [] Wo).filter (V 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev U4:List (ℕ×ℕ):=[(30064885760,4)]
abbrev Wp:List E:=T 30064887552 12884985344 U4 (B 3069)
abbrev Zf (k:ℕ) (s:J):Bool:=!U 30064887552 12884985344 17179902208 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev bV:List J:=((a6 30064887552 [] Wp).filter (V 0x3ffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev U5:List (ℕ×ℕ):=[(30064772892,7),(30064887552,7),(116508,6)]
abbrev Wq:List E:=T 30064887580 12884985360 U5 (B 3069)
abbrev Zg (k:ℕ) (s:J):Bool:=!U 30064887580 12884985360 17179902220 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev bW:List J:=((a6 30064887580 [] Wq).filter (V 0x7ffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (O l),l⟩)
abbrev U6:List (ℕ×ℕ):=[]
abbrev Wr:List E:=T 39738146853 4295229473 U6 (B 959)
abbrev Zh (k:ℕ) (s:J):Bool:=!U 39738146853 4295229473 35442917380 0xfffff 0 s.nb k s.ls s.pz s.ws
abbrev bX:List J:=((a6 39738146853 [] Wr).filter (V 0xfffff 0 0 8)).map (fun l=>⟨true,0,Nat.sub 0 (O l),l⟩)
abbrev U7:List (ℕ×ℕ):=[(39728447525,4)]
abbrev Ws:List E:=T 40349204517 4831838241 U7 (B 2975)
abbrev Zi (k:ℕ) (s:J):Bool:=!U 40349204517 4831838241 35517366276 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev bY:List J:=((a6 40349204517 [] Ws).filter (V 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev U8:List (ℕ×ℕ):=[(44711448576,7),(44722028544,6),(44034330624,6)]
abbrev Wt:List E:=T 44722196480 9129299968 U8 (B 2975)
abbrev Zj (k:ℕ) (s:J):Bool:=!U 44722196480 9129299968 35592896512 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev bZ:List J:=((a6 44722196480 [] Wt).filter (V 0xfffffffff 133152 141473 8)).map (fun l=>⟨true,0,Nat.sub 141473 (O l),l⟩)
abbrev U9:List (ℕ×ℕ):=[(13958644557,7)]
abbrev Wu:List E:=T 14176748365 12884902465 U9 (B 3007)
abbrev Zk (k:ℕ) (s:J):Bool:=!U 14176748365 12884902465 1291845900 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev cA:List J:=((a6 14176748365 [] Wu).filter (V 0x7ffffffff 32 32 7)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev V0:List (ℕ×ℕ):=[(44722028585,9),(14180155405,8),(49073356845,7),(766771245,7),(40358903808,8)]
abbrev Wv:List E:=T 49085153325 13424132129 V0 (B 2991)
abbrev Zl (k:ℕ) (s:J):Bool:=!U 49085153325 13424132129 35661021196 0x7fffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev cB:List J:=((a6 49085153325 [] Wv).filter (V 0x7fffffffffffffff 545392672 579745953 10)).map (fun l=>⟨true,0,Nat.sub 579745953 (O l),l⟩)
abbrev V1:List (ℕ×ℕ):=[(13962104832,8),(44034330624,7),(39738298368,6)]
abbrev Ww:List E:=T 48330362880 12887412736 V1 (B 3003)
abbrev Zm (k:ℕ) (s:J):Bool:=!U 48330362880 12887412736 35442950144 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev cC:List J:=((a6 48330362880 [] Ww).filter (V 0x7ffffffff 133152 145569 9)).map (fun l=>⟨true,0,Nat.sub 145569 (O l),l⟩)
abbrev V2:List (ℕ×ℕ):=[(183040,4)]
abbrev Wx:List E:=T 11717376 2247168 V2 (B 2045)
abbrev Zn (k:ℕ) (s:J):Bool:=!U 11717376 2247168 9470208 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev cD:List J:=((a6 11717376 [] Wx).filter (V 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev V3:List (ℕ×ℕ):=[(698613801,7),(44034162729,7),(44711280681,6)]
abbrev Wy:List E:=T 44722028585 9129164833 V3 (B 3006)
abbrev Zo (k:ℕ) (s:J):Bool:=!U 44722028585 9129164833 35592863752 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev cE:List J:=((a6 44722028585 [] Wy).filter (V 0xfffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (O l),l⟩)
abbrev V4:List (ℕ×ℕ):=[(11995710144,6),(11811160779,5)]
abbrev Wz:List E:=T 11995710155 8623489731 V4 (B 4093)
abbrev Zp (k:ℕ) (s:J):Bool:=!U 11995710155 8623489731 3372220424 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev cF:List J:=((a6 11995710155 [] Wz).filter (V 0x7ffffffff 2080 2209 7)).map (fun l=>⟨true,0,Nat.sub 2209 (O l),l⟩)
abbrev V5:List (ℕ×ℕ):=[(11980845,8),(698613801,7),(3461133,6),(630456357,6)]
abbrev Xa:List E:=T 766955565 539381793 V5 (B 3006)
abbrev Zq (k:ℕ) (s:J):Bool:=!U 766955565 539381793 227573772 0xffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev cG:List J:=((a6 766955565 [] Xa).filter (V 0xffffffffffffffff 8521760 9320609 9)).map (fun l=>⟨true,0,Nat.sub 9320609 (O l),l⟩)
abbrev V6:List (ℕ×ℕ):=[(39738146853,6),(40349204517,6),(630456357,6)]
abbrev Xb:List E:=T 40358903845 4832100385 V6 (B 3006)
abbrev Zr (k:ℕ) (s:J):Bool:=!U 40358903845 4832100385 35526803460 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev cH:List J:=((a6 40358903845 [] Xb).filter (V 0x7ffffffff 133152 137313 7)).map (fun l=>⟨true,0,Nat.sub 137313 (O l),l⟩)
abbrev V7:List (ℕ×ℕ):=[]
abbrev Xc:List E:=T 13958696973 12884922369 V7 (B 2495)
abbrev Zs (k:ℕ) (s:J):Bool:=!U 13958696973 12884922369 1073774604 0xfffff 0 s.nb k s.ls s.pz s.ws
abbrev cI:List J:=((a6 13958696973 [] Xc).filter (V 0xfffff 0 0 8)).map (fun l=>⟨true,0,Nat.sub 0 (O l),l⟩)
abbrev V8:List (ℕ×ℕ):=[]
abbrev Xd:List E:=T 13958696973 12884922369 V8 (B 2751)
abbrev Zt (k:ℕ) (s:J):Bool:=!U 13958696973 12884922369 1073774604 0xfffff 0 s.nb k s.ls s.pz s.ws
abbrev cJ:List J:=((a6 13958696973 [] Xd).filter (V 0xfffff 0 0 8)).map (fun l=>⟨true,0,Nat.sub 0 (O l),l⟩)
abbrev V9:List (ℕ×ℕ):=[(14180155405,8),(44722028585,8),(13962051597,7),(40358903808,6),(44034162729,6),(39738146853,6),(630456357,6),(40349204517,6)]
abbrev Xe:List E:=T 49085153325 13424132129 V9 (B 3007)
abbrev Zu (k:ℕ) (s:J):Bool:=!U 49085153325 13424132129 35661021196 0x7fffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev cK:List J:=((a6 49085153325 [] Xe).filter (V 0x7fffffffffffffff 142971416741920 156374987057249 9)).map (fun l=>⟨true,0,Nat.sub 156374987057249 (O l),l⟩)
abbrev W0:List (ℕ×ℕ):=[(40349356069,7),(40358903845,7)]
abbrev Xf:List E:=T 40359055397 4832251937 W0 F
abbrev Zv (k:ℕ) (s:J):Bool:=!U 40359055397 4832251937 35526803460 0xffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev cL:List J:=((a6 40359055397 [] Xf).filter (V 0xffffffffffffff 2080 2080 7)).map (fun l=>⟨true,0,Nat.sub 2080 (O l),l⟩)
abbrev W1:List (ℕ×ℕ):=[(13962051584,4)]
abbrev Xg:List E:=T 13962051597 12887261185 W1 (B 2975)
abbrev Zw (k:ℕ) (s:J):Bool:=!U 13962051597 12887261185 1074790412 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev cM:List J:=((a6 13962051597 [] Xg).filter (V 0xfffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (O l),l⟩)
abbrev W2:List (ℕ×ℕ):=[(44722028585,9),(13962051597,8),(40358903808,8),(44711280681,7)]
abbrev Xh:List E:=T 49085153325 13424132129 W2 (B 2975)
abbrev Zx (k:ℕ) (s:J):Bool:=!U 49085153325 13424132129 35661021196 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev cN:List J:=((a6 49085153325 [] Xh).filter (V 0x7fffffffffffffff 8521760 9316513 10)).map (fun l=>⟨true,0,Nat.sub 9316513 (O l),l⟩)
abbrev J8:List (ℕ×ℕ):=[(39738146853,9)]
abbrev Fw:List E:=T 49085337645 13424283681 J8 (B 959)
abbrev Gs (k:ℕ) (s:J):Bool:=!U 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ip:List J:=((a6 49085337645 [] Fw).filter (fun l=>c7 49085337645 [] l&&V 0xfffffffffffffffffffffffff 32 34 11 l)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev J9:List (ℕ×ℕ):=[(49085153325,11)]
abbrev Fx:List E:=T 49085337645 13424283681 J9 (B 2991)
abbrev Gt (k:ℕ) (s:J):Bool:=!U 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Iq:List J:=((a6 49085337645 [34905131040] Fx).filter (fun l=>c7 49085337645 [34905131040] l&&V 0xfffffffffffffffffffffffff 32 32 11 l)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev K0:List (ℕ×ℕ):=[(48330362880,10)]
abbrev Fy:List E:=T 49085337645 13424283681 K0 (B 3003)
abbrev Gu (k:ℕ) (s:J):Bool:=!U 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ir:List J:=((a6 49085337645 [1056964608,34905131040] Fy).filter (fun l=>c7 49085337645 [1056964608,34905131040] l&&V 0xfffffffffffffffffffffffff 32 33 11 l)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev K1:List (ℕ×ℕ):=[(13962104845,9),(44722028585,9),(766955565,10),(13958696973,7),(40358903845,8),(13962051597,7),(44034162729,7)]
abbrev J1:List E:=T 49085337645 13424283681 K1 (B 3006)
abbrev u3 (k:ℕ) (s:J):Bool:=!U 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev M7:List J:=((a6 49085337645 [258048,1056964608,34905131040] J1).filter (fun l=>c7 49085337645 [258048,1056964608,34905131040] l&&V 0xfffffffffffffffffffffffff 2233928386592 2513152645282 11 l)).map (fun l=>⟨true,0,Nat.sub 2513152645282 (O l),l⟩)
abbrev w4:List J:=[127].map (fun m=>let l:=w1 J1 m;⟨true,0,Nat.sub 2513152645282 (O l),l⟩)
abbrev z4:List J:=w4.flatMap (j4 49085337645 0xfffffffffffffffffffffffff 2233928386592 10)
abbrev K2:List (ℕ×ℕ):=[(13958696973,9)]
abbrev Fz:List E:=T 49085337645 13424283681 K2 (B 2495)
abbrev Gv (k:ℕ) (s:J):Bool:=!U 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Is:List J:=((a6 49085337645 [63,258048,1056964608,34905131040] Fz).filter (fun l=>c7 49085337645 [63,258048,1056964608,34905131040] l&&V 0xfffffffffffffffffffffffff 32 34 11 l)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev K3:List (ℕ×ℕ):=[(13958696973,9)]
abbrev Ga:List E:=T 49085337645 13424283681 K3 (B 2751)
abbrev Gw (k:ℕ) (s:J):Bool:=!U 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev It:List J:=((a6 49085337645 [8726282760,63,258048,1056964608,34905131040] Ga).filter (fun l=>c7 49085337645 [8726282760,63,258048,1056964608,34905131040] l&&V 0xfffffffffffffffffffffffff 32 34 11 l)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev K4:List (ℕ×ℕ):=[(13962104832,8),(49085153325,10),(698613801,7),(40359055397,8),(44034330624,7),(698781696,7),(11980845,8)]
abbrev Gb:List E:=T 49085337645 13424283681 K4 (B 2999)
abbrev Gx (k:ℕ) (s:J):Bool:=!U 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev Iu:List J:=((a6 49085337645 [4363141380,8726282760,63,258048,1056964608,34905131040] Gb).filter (fun l=>c7 49085337645 [4363141380,8726282760,63,258048,1056964608,34905131040] l&&V 0xfffffffffffffffffffffffff 2233928386592 2444449695843 11 l)).map (fun l=>⟨true,0,Nat.sub 2444449695843 (O l),l⟩)
abbrev K5:List (ℕ×ℕ):=[(49085153325,11)]
abbrev Gc:List E:=T 49085337645 13424283681 K5 (B 2975)
abbrev Gy (k:ℕ) (s:J):Bool:=!U 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Iv:List J:=((a6 49085337645 [16515072,4363141380,8726282760,63,258048,1056964608,34905131040] Gc).filter (fun l=>c7 49085337645 [16515072,4363141380,8726282760,63,258048,1056964608,34905131040] l&&V 0xfffffffffffffffffffffffff 32 32 11 l)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev K6:List (ℕ×ℕ):=[(13962104845,9),(49085337600,10),(49085153325,10),(13958696973,7),(44722028585,8),(11980845,8),(40359055397,8),(13962051597,7),(44722196480,8)]
abbrev J2:List E:=T 49085337645 13424283681 K6 (B 3007)
abbrev f7 (k:ℕ) (s:J):Bool:=!U 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev M8:List J:=((a6 49085337645 [67645734912,16515072,4363141380,8726282760,63,258048,1056964608,34905131040] J2).filter (fun l=>c7 49085337645 [67645734912,16515072,4363141380,8726282760,63,258048,1056964608,34905131040] l&&V 0xfffffffffffffffffffffffff 9150170671482912 10012397218699362 11 l)).map (fun l=>⟨true,0,Nat.sub 10012397218699362 (O l),l⟩)
abbrev w5:List J:=[255].map (fun m=>let l:=w1 J2 m;⟨true,0,Nat.sub 10012397218699362 (O l),l⟩)
abbrev g2:List J:=w5.flatMap (j4 49085337645 0xfffffffffffffffffffffffff 9150170671482912 10)
abbrev W3:List (ℕ×ℕ):=[(49085337645,12)]
abbrev Xi:List E:=T 51266908207 13458370595 W3 (B 3007)
abbrev Zy (k:ℕ) (s:J):Bool:=!U 51266908207 13458370595 37808537612 0x3ffffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev cO:List J:=((a6 51266908207 [] Xi).filter (V 0x3ffffffffffffffffffffffffffffffffffffff 32 32 12)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev W4:List (ℕ×ℕ):=[(30064887552,7),(26843649600,5),(22548579648,4)]
abbrev Xj:List E:=T 31138633536 12884989504 W4 (B 3069)
abbrev Zz (k:ℕ) (s:J):Bool:=!U 31138633536 12884989504 18253644032 0xffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev cP:List J:=((a6 31138633536 [] Xj).filter (V 0xffffffff 133152 145568 7)).map (fun l=>⟨true,0,Nat.sub 145568 (O l),l⟩)
abbrev W5:List (ℕ×ℕ):=[(31138633536,8),(30064772892,7),(54093,6)]
abbrev Xk:List E:=T 31138633565 12884989521 W5 (B 3005)
abbrev aA (k:ℕ) (s:J):Bool:=!U 31138633565 12884989521 18253644044 0xfffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev cQ:List J:=((a6 31138633565 [] Xk).filter (V 0xfffffffffffffff 133152 145569 9)).map (fun l=>⟨true,0,Nat.sub 145569 (O l),l⟩)
abbrev W6:List (ℕ×ℕ):=[(39728447525,4)]
abbrev Xl:List E:=T 39738146853 4295229473 W6 (B 2975)
abbrev aB (k:ℕ) (s:J):Bool:=!U 39738146853 4295229473 35442917380 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev cR:List J:=((a6 39738146853 [] Xl).filter (V 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev W7:List (ℕ×ℕ):=[(7633633728,7),(14176748352,6),(15267267456,6)]
abbrev Xm:List E:=T 16357786560 12918457024 W7 (B 3837)
abbrev aC (k:ℕ) (s:J):Bool:=!U 16357786560 12918457024 3439329536 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev cS:List J:=((a6 16357786560 [] Xm).filter (V 0xfffffffff 133152 141473 8)).map (fun l=>⟨true,0,Nat.sub 141473 (O l),l⟩)
abbrev W8:List (ℕ×ℕ):=[(13958697792,6),(15032443776,6),(16106128320,5),(11811205824,5),(7516221888,5)]
abbrev Xn:List E:=T 16106189760 12884931264 W8 (B 4093)
abbrev aD (k:ℕ) (s:J):Bool:=!U 16106189760 12884931264 3221258496 0xffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev cT:List J:=((a6 16106189760 [] Xn).filter (V 0xffffffff 545392672 562436128 6)).map (fun l=>⟨true,0,Nat.sub 562436128 (O l),l⟩)
abbrev K7:List (ℕ×ℕ):=[(16357786560,9)]
abbrev Gd:List E:=T 16357848000 12918485696 K7 (B 3837)
abbrev Gz (k:ℕ) (s:J):Bool:=!U 16357848000 12918485696 3439362304 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Iw:List J:=((a6 16357848000 [] Gd).filter (fun l=>c7 16357848000 [] l&&V 0x7fffffffffffffff 32 32 9 l)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev K8:List (ℕ×ℕ):=[(13958697792,8)]
abbrev Ge:List E:=T 16357848000 12918485696 K8 (B 4029)
abbrev Ha (k:ℕ) (s:J):Bool:=!U 16357848000 12918485696 3439362304 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ix:List J:=((a6 16357848000 [4363141380] Ge).filter (fun l=>c7 16357848000 [4363141380] l&&V 0x7fffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev K9:List (ℕ×ℕ):=[(11995755200,8),(234939264,6),(15032443776,6),(15267267456,6),(11995710144,6),(16106189760,7),(218157888,6),(14176748352,6),(13958697792,6),(7633633728,6)]
abbrev Gf:List E:=T 16357848000 12918485696 K9 (B 4093)
abbrev Hb (k:ℕ) (s:J):Bool:=!U 16357848000 12918485696 3439362304 0x7fffffffffffffff 585610922974906400 s.nb k s.ls s.pz s.ws
abbrev Iy:List J:=((a6 16357848000 [1090785345,4363141380] Gf).filter (fun l=>c7 16357848000 [1090785345,4363141380] l&&V 0x7fffffffffffffff 585610922974906400 640511945930062049 9 l)).map (fun l=>⟨true,0,Nat.sub 640511945930062049 (O l),l⟩)
abbrev W9:List (ℕ×ℕ):=[(11717376,6),(3461952,5)]
abbrev Xo:List E:=T 11983680 2513472 W9 F
abbrev aE (k:ℕ) (s:J):Bool:=!U 11983680 2513472 9470208 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev cU:List J:=((a6 11983680 [] Xo).filter (V 0xffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (O l),l⟩)
abbrev X0:List (ℕ×ℕ):=[(48330178605,8),(44034165353,7),(48330181440,7),(48318385005,7),(39738149184,6),(13958644557,6),(47244643116,6)]
abbrev Xp:List E:=T 48330181485 12887263841 X0 F
abbrev aF (k:ℕ) (s:J):Bool:=!U 48330181485 12887263841 35442917644 0x7fffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev cV:List J:=((a6 48330181485 [] Xp).filter (V 0x7fffffffffffffff 2233928386592 2373548644448 8)).map (fun l=>⟨true,0,Nat.sub 2373548644448 (O l),l⟩)
abbrev X1:List (ℕ×ℕ):=[(234939264,6)]
abbrev Xq:List E:=T 251720640 33583808 X1 (B 3967)
abbrev aG (k:ℕ) (s:J):Bool:=!U 251720640 33583808 218136832 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev cW:List J:=((a6 251720640 [] Xq).filter (V 0x7ffffffff 32 33 7)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev N1:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Ks:List E:=T 68719476735 13462634227 N1 (B 2015)
abbrev N2:List (ℕ×ℕ):=[(49085337600,10)]
abbrev Kt:List E:=T 68719476735 13462634227 N2 (B 2031)
abbrev N3:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Ku:List E:=T 68719476735 13462634227 N3 (B 2039)
abbrev N4:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Kv:List E:=T 68719476735 13462634227 N4 (B 2043)
abbrev N5:List (ℕ×ℕ):=[(47244823340,9)]
abbrev Kw:List E:=T 68719476735 13462634227 N5 (B 2045)
abbrev N6:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Kx:List E:=T 68719476735 13462634227 N6 (B 2046)
abbrev N7:List (ℕ×ℕ):=[(65447116860,11)]
abbrev Ky:List E:=T 68719476735 13462634227 N7 (B 2047)
abbrev N8:List (ℕ×ℕ):=[(65447116860,12)]
abbrev Kz:List E:=T 68719476735 13462634227 N8 (B 2975)
abbrev N9:List (ℕ×ℕ):=[(65447116860,12)]
abbrev La:List E:=T 68719476735 13462634227 N9 (B 2991)
abbrev O0:List (ℕ×ℕ):=[(51266908207,13)]
abbrev Lb:List E:=T 68719476735 13462634227 O0 (B 2999)
abbrev O1:List (ℕ×ℕ):=[(65447116860,12)]
abbrev Lc:List E:=T 68719476735 13462634227 O1 (B 3003)
abbrev O2:List (ℕ×ℕ):=[(31138633565,10)]
abbrev Ld:List E:=T 68719476735 13462634227 O2 (B 3005)
abbrev O3:List (ℕ×ℕ):=[(67628687422,13)]
abbrev Le:List E:=T 68719476735 13462634227 O3 (B 3006)
abbrev O4:List (ℕ×ℕ):=[(51266908207,13)]
abbrev Lf:List E:=T 68719476735 13462634227 O4 (B 3007)
abbrev O5:List (ℕ×ℕ):=[(65447116860,11)]
abbrev Lg:List E:=T 68719476735 13462634227 O5 (B 3039)
abbrev O6:List (ℕ×ℕ):=[(65447116860,11)]
abbrev Lh:List E:=T 68719476735 13462634227 O6 (B 3055)
abbrev O7:List (ℕ×ℕ):=[(65447116860,11)]
abbrev Li:List E:=T 68719476735 13462634227 O7 (B 3063)
abbrev O8:List (ℕ×ℕ):=[(65447116860,11)]
abbrev Lj:List E:=T 68719476735 13462634227 O8 (B 3067)
abbrev O9:List (ℕ×ℕ):=[(30064887580,9)]
abbrev Lk:List E:=T 68719476735 13462634227 O9 (B 3069)
abbrev P0:List (ℕ×ℕ):=[(65447116860,11)]
abbrev Ll:List E:=T 68719476735 13462634227 P0 (B 3070)
abbrev P1:List (ℕ×ℕ):=[(65447116860,11)]
abbrev Lm:List E:=T 68719476735 13462634227 P1 (B 3071)
abbrev P2:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Ln:List E:=T 68719476735 13462634227 P2 (B 3551)
abbrev P3:List (ℕ×ℕ):=[(65447116860,11)]
abbrev Lo:List E:=T 68719476735 13462634227 P3 (B 3567)
abbrev P4:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Lp:List E:=T 68719476735 13462634227 P4 (B 3575)
abbrev P5:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Lq:List E:=T 68719476735 13462634227 P5 (B 3579)
abbrev P6:List (ℕ×ℕ):=[(16357848000,10)]
abbrev Lr:List E:=T 68719476735 13462634227 P6 (B 3581)
abbrev P7:List (ℕ×ℕ):=[(65447116860,11)]
abbrev Ls:List E:=T 68719476735 13462634227 P7 (B 3582)
abbrev P8:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Lt:List E:=T 68719476735 13462634227 P8 (B 3583)
abbrev P9:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Lu:List E:=T 68719476735 13462634227 P9 (B 3807)
abbrev Q0:List (ℕ×ℕ):=[(65447116860,11)]
abbrev Lv:List E:=T 68719476735 13462634227 Q0 (B 3823)
abbrev Q1:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Lw:List E:=T 68719476735 13462634227 Q1 (B 3831)
abbrev Q2:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Lx:List E:=T 68719476735 13462634227 Q2 (B 3835)
abbrev Q3:List (ℕ×ℕ):=[(16357848000,10)]
abbrev Ly:List E:=T 68719476735 13462634227 Q3 (B 3837)
abbrev Q4:List (ℕ×ℕ):=[(65447116860,11)]
abbrev Lz:List E:=T 68719476735 13462634227 Q4 (B 3838)
abbrev Q5:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Ma:List E:=T 68719476735 13462634227 Q5 (B 3839)
abbrev Q6:List (ℕ×ℕ):=[(15032443790,9)]
abbrev Mb:List E:=T 68719476735 13462634227 Q6 (B 3935)
abbrev Q7:List (ℕ×ℕ):=[(15267323904,7),(42540466176,8),(15270936576,7),(783998976,8),(46903767040,9)]
abbrev Mc:List E:=T 68719476735 13462634227 Q7 (B 3951)
abbrev Q8:List (ℕ×ℕ):=[(15270936576,7),(15036055566,7),(58902183936,8),(255651840,8),(63265308730,9)]
abbrev Md:List E:=T 68719476735 13462634227 Q8 (B 3959)
abbrev Q9:List (ℕ×ℕ):=[(15032443790,9)]
abbrev Me:List E:=T 68719476735 13462634227 Q9 (B 3963)
abbrev R0:List (ℕ×ℕ):=[(16357848000,10)]
abbrev Mf:List E:=T 68719476735 13462634227 R0 (B 3965)
abbrev R1:List (ℕ×ℕ):=[(15032443790,9)]
abbrev Mg:List E:=T 68719476735 13462634227 R1 (B 3966)
abbrev R2:List (ℕ×ℕ):=[(15032443790,9)]
abbrev Mh:List E:=T 68719476735 13462634227 R2 (B 3967)
abbrev R3:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Mi:List E:=T 68719476735 13462634227 R3 (B 3999)
abbrev R4:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Mj:List E:=T 68719476735 13462634227 R4 (B 4015)
abbrev R5:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Mk:List E:=T 68719476735 13462634227 R5 (B 4023)
abbrev R6:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Ml:List E:=T 68719476735 13462634227 R6 (B 4027)
abbrev R7:List (ℕ×ℕ):=[(16357848000,10)]
abbrev Mm:List E:=T 68719476735 13462634227 R7 (B 4029)
abbrev R8:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Mn:List E:=T 68719476735 13462634227 R8 (B 4030)
abbrev R9:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Mo:List E:=T 68719476735 13462634227 R9 (B 4031)
abbrev S0:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Mp:List E:=T 68719476735 13462634227 S0 (B 4063)
abbrev S1:List (ℕ×ℕ):=[(65447116860,11)]
abbrev Mq:List E:=T 68719476735 13462634227 S1 (B 4079)
abbrev S2:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Mr:List E:=T 68719476735 13462634227 S2 (B 4087)
abbrev S3:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Ms:List E:=T 68719476735 13462634227 S3 (B 4091)
abbrev S4:List (ℕ×ℕ):=[(16357848000,10)]
abbrev Mt:List E:=T 68719476735 13462634227 S4 (B 4093)
abbrev S5:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Mu:List E:=T 68719476735 13462634227 S5 (B 4094)
abbrev S6:List (ℕ×ℕ):=[(49085337645,11)]
abbrev Mv:List E:=T 68719476735 13462634227 S6 (B 4095)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mO:Z 54080 21056 33024 0xff 0 0 3 Be=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mP:Z 630607872 537284608 93323264 0xfffff 32 35 7 y1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mQ:Z 13962104832 12887281664 1074823168 0x3ffff 32 35 7 Bf=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mR:Z 40358903808 4832100352 35526803456 0x3ffff 0 0 7 Bg=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mS:Z 11714560 2244608 9469952 0x1ff 0 0 3 Bh=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mT:Z 11714604 2244640 9469964 0xfffff 32 33 5 Bi=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gT:Z 11717376 2247168 9470208 0xfffff 32 33 5 Z7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gU:Z 48330178605 12887261217 35442917388 0xfffffffff 8521760 8788065 7 Z8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gV:Z 13958697792 12884922944 1073774848 0x3ffff 32 33 5 Z9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gW:Z 54093 21057 33036 0xfffff 32 33 5 Aa=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gX:Z 11537196 2099744 9437452 0xfffff 32 32 4 Ab=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gY:Z 14176801600 12884922944 1291878656 0xfffffffff 8521760 8788064 6 Ac=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gZ:Z 56720621568 4836032512 51884589056 0x3ffff 0 0 5 Ad=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hB:Z 47256174636 12886999072 34369175564 0xfffff 32 34 6 Ae=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC:Z 49085153280 13424132096 35661021184 0x7ffffffff 133152 141409 8 Af=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hE:Z 15032386446 12884902530 2147483916 0xfffff 32 34 6 Ag=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hG:Z 48330362880 12887412736 35442950144 0x7ffffffff 2080 2145 7 Ah=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hH:Z 48330362880 12887412736 35442950144 0x7ffffffff 133152 141409 8 Ai=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI:Z 42540466176 4866179072 37674287104 0x7ffffffff 2080 2080 6 Aj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hJ:Z 218157888 21056 218136832 0xfffff 32 33 5 Ak=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hO:Z 49085153280 13424132096 35661021184 0x7ffffffff 133152 141409 8 Al=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hQ:Z 11995710144 8623489728 3372220416 0xfffff 32 33 5 Am=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hU:Z 11980800 2510848 9469952 0x7fff 32 32 4 An=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hV:Z 15032443790 12884927106 2147516684 0x7ffffffff 34905131040 38177220705 8 Ao=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wb:Z 49085337600 13424283648 35661053952 0xffffffffffffffff 32 33 9 S7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wc:Z 49085337600 13424283648 35661053952 0xffffffffffffffff 32 33 9 S8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wd:Z 49085337600 13424283648 35661053952 0xffffffffffffffff 32 33 9 S9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma We:Z 49085337600 13424283648 35661053952 0xffffffffffffffff 9150170671482912 10007930452457697 9 T0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wf:Z 49085337600 13424283648 35661053952 0xffffffffffffffff 32 33 9 T1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wg:Z 49085337600 13424283648 35661053952 0xffffffffffffffff 32 33 9 T2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wh:Z 49085337600 13424283648 35661053952 0xffffffffffffffff 9150170671482912 10003601125423329 9 T3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qa:Z 49085337600 13424283648 35661053952 0xffffffffffffffff 545392672 595994784 9 L3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qb:Z 49085337600 13424283648 35661053952 0xffffffffffffffff 545392672 579479712 9 L5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qc:Z 49085337600 13424283648 35661053952 0xffffffffffffffff 545392672 596519138 9 L7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qd:Z 49085337600 13424283648 35661053952 0xffffffffffffffff 32 32 9 M0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qe:Z 49085337600 13424283648 35661053952 0xffffffffffffffff 545392672 596523170 9 M1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qf:Z 49085337600 13424283648 35661053952 0xffffffffffffffff 32 32 9 M2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qg:Z 49085337600 13424283648 35661053952 0xffffffffffffffff 9150170671482912 9726524195223649 9 M3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hW:Z 11980845 2510881 9469964 0x7ffffffff 32 32 6 Ap=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hX:Z 10915881 2494497 8421384 0x3ffff 32 32 4 Aq=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xr:Z 16106128335 12884902595 3221225740 0x7ffffffff 545392672 579475488 6 T8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xs:Z 16357785615 12918456323 3439329292 0x7ffffffff 545392672 579479584 6 T9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xt:Z 766771245 539230241 227541004 0x7ffffffff 2080 2144 6 U0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xu:Z 16357786575 12918457027 3439329548 0xffffffffffffffff 9150170671482912 9722056338184289 8 U1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xv:Z 40358906176 4832102464 35526803712 0x7ffffffff 133152 141409 7 U2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pk:Z 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 2080 2144 10 J4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pl:Z 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 8521760 9320611 10 J5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pm:Z 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 9150170671482912 10007999171930273 10 J6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pn:Z 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 32 32 10 J7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xw:Z 30064772892 12884903440 17179869452 0xfffff 32 34 6 U3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xx:Z 30064887552 12884985344 17179902208 0x3ffff 32 34 6 U4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xy:Z 30064887580 12884985360 17179902220 0x7ffffffff 133152 141409 8 U5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xz:Z 39738146853 4295229473 35442917380 0xfffff 0 0 8 U6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ya:Z 40349204517 4831838241 35517366276 0xfffff 32 34 6 U7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yb:Z 44722196480 9129299968 35592896512 0xfffffffff 133152 141473 8 U8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yc:Z 14176748365 12884902465 1291845900 0x7ffffffff 32 32 7 U9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yd:Z 49085153325 13424132129 35661021196 0x7fffffffffffffff 545392672 579745953 10 V0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ye:Z 48330362880 12887412736 35442950144 0x7ffffffff 133152 145569 9 V1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yf:Z 11717376 2247168 9470208 0xfffff 32 34 6 V2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yg:Z 44722028585 9129164833 35592863752 0xfffffffff 133152 141409 8 V3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yh:Z 11995710155 8623489731 3372220424 0x7ffffffff 2080 2209 7 V4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yi:Z 766955565 539381793 227573772 0xffffffffffffffff 8521760 9320609 9 V5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yj:Z 40358903845 4832100385 35526803460 0x7ffffffff 133152 137313 7 V6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yk:Z 13958696973 12884922369 1073774604 0xfffff 0 0 8 V7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yl:Z 13958696973 12884922369 1073774604 0xfffff 0 0 8 V8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ym:Z 49085153325 13424132129 35661021196 0x7fffffffffffffff 142971416741920 156374987057249 9 V9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yn:Z 40359055397 4832251937 35526803460 0xffffffffffffff 2080 2080 7 W0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yo:Z 13962051597 12887261185 1074790412 0xfffff 32 35 7 W1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yp:Z 49085153325 13424132129 35661021196 0x7fffffffffffffff 8521760 9316513 10 W2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Po:Z 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 32 34 11 J8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pp:Z 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 32 32 11 J9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pq:Z 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 32 33 11 K0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pr:Z 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 2233928386592 2513152645282 11 K1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ps:Z 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 32 34 11 K2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pt:Z 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 32 34 11 K3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pu:Z 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 2233928386592 2444449695843 11 K4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pv:Z 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 32 32 11 K5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pw:Z 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 9150170671482912 10012397218699362 11 K6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yq:Z 51266908207 13458370595 37808537612 0x3ffffffffffffffffffffffffffffffffffffff 32 32 12 W3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yr:Z 31138633536 12884989504 18253644032 0xffffffff 133152 145568 7 W4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ys:Z 31138633565 12884989521 18253644044 0xfffffffffffffff 133152 145569 9 W5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yt:Z 39738146853 4295229473 35442917380 0xfffff 32 34 6 W6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yu:Z 16357786560 12918457024 3439329536 0xfffffffff 133152 141473 8 W7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yv:Z 16106189760 12884931264 3221258496 0xffffffff 545392672 562436128 6 W8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Px:Z 16357848000 12918485696 3439362304 0x7fffffffffffffff 32 32 9 K7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Py:Z 16357848000 12918485696 3439362304 0x7fffffffffffffff 32 33 9 K8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pz:Z 16357848000 12918485696 3439362304 0x7fffffffffffffff 585610922974906400 640511945930062049 9 K9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yw:Z 11983680 2513472 9470208 0xffffffff 2080 2144 6 W9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yx:Z 48330181485 12887263841 35442917644 0x7fffffffffffffff 2233928386592 2373548644448 8 X0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yy:Z 251720640 33583808 218136832 0x7ffffffff 32 33 7 X1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nf:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ng:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 N2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nh:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ni:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nj:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 N5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nk:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nl:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nm:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nn:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 N9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma No:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 O0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Np:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nq:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 O2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nr:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 O3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ns:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 O4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nt:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nu:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nv:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nw:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nx:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 O9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ny:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nz:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oa:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ob:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oc:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Od:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oe:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 P6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Of:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Og:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oh:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oi:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oj:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ok:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ol:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 Q3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Om:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma On:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oo:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Q6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Op:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613837158 13 Q7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oq:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613833126 13 Q8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Os:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Q9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ot:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 R0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ou:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ov:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ow:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 R3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ox:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 R4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oy:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 R5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oz:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 R6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pa:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 R7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pb:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 R8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pc:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 R9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pd:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 S0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pe:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 S1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pf:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 S2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pg:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 S3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ph:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 S4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pi:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 S5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pj:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 S6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p3:(((X [(14,8),(8,15),(8,9),(15,29),(14,24),(12,6),(9,23),(8,18),(6,17)] 562434048 54080 F F&&X [(12,15),(6,9),(15,33),(14,32),(12,30),(9,21),(8,20),(6,18)] 13962051584 54080 F F)&&(X [(12,32),(15,30),(14,33),(15,20),(14,18),(12,21)] 13962104832 13962104832 (B 3807) (B 3003)&&X [(18,32),(23,30),(20,35),(23,26),(20,24),(18,29)] 40358903808 40358903808 (B 3823) (B 2975)))&&((X [(15,17),(17,35),(15,33),(14,32),(5,21),(3,23),(2,20)] 47256174636 11714604 F F&&X [(17,14),(14,33),(14,11),(14,8),(14,9),(17,32),(15,30),(14,18),(11,3),(9,2),(8,0),(3,23),(2,20),(0,21)] 13962051597 11717376 F F)&&(X [(20,21),(23,2),(21,35),(20,3),(3,32),(2,30),(5,18),(5,14),(3,0),(2,15),(0,17)] 39738146853 11714604 F F&&X [(21,23),(23,8),(21,9),(20,35),(8,33),(9,30),(11,18),(11,5),(9,3),(8,0),(5,14),(3,15),(0,17)] 44034162729 11717376 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4:(((X [(30,0),(30,18),(30,29),(29,32),(18,2),(0,20),(20,35),(0,5),(20,23),(18,27),(2,33),(2,3),(0,21),(5,26),(3,17),(2,15),(0,14)] 47994552320 48330178605 F F&&X [(8,11),(20,23),(14,17),(11,35),(9,33),(8,32)] 47256354816 11717376 F F)&&(X [(5,29),(3,27),(2,26)] 749912064 11714604 F F&&X [(15,17),(23,3),(21,5),(20,2),(17,35),(15,33),(14,32),(5,29),(3,27),(2,26)] 47994372096 11714604 F F))&&((X [(32,33),(15,8),(14,9),(12,6),(9,21),(8,20),(6,18)] 13962104832 13958697792 F F&&X [(3,15),(3,8),(2,14),(15,35),(14,6),(9,32),(8,30),(6,23),(3,20),(2,18),(0,17)] 39738298368 54093 (B 3839) (B 4093))&&(X [(15,23),(9,21),(11,12),(9,6),(6,5),(6,3),(5,14),(3,8)] 10488360 54080 F F&&X [(5,23),(11,2),(5,8),(8,20),(23,33),(2,32),(20,30),(5,3),(3,9),(2,21),(11,27),(9,26),(8,24),(5,15),(3,14),(2,12)] 14176800768 11537196 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p5:(((X [(11,23),(11,8),(5,2),(8,20),(23,33),(2,32),(20,30),(11,27),(8,3),(2,21),(5,26),(3,24),(2,6)] 14176748352 11537196 F F&&X [(20,8),(8,27),(2,26),(20,24),(8,23),(8,11),(11,15),(2,21),(8,3),(2,9),(5,14),(3,12),(2,6)] 218157888 11537196 F F)&&(X [(9,21),(8,20),(6,18)] 14180208640 14176801600 F F&&X [(3,8),(15,35),(14,6),(12,0),(9,32),(8,30),(6,29),(3,26),(2,24),(0,17)] 40349356032 54093 (B 3839) (B 4093)))&&((X [(30,23),(22,32),(20,24),(23,34),(24,35),(23,26),(22,18),(20,28),(18,29)] 40358903808 56720621568 (B 3839) (B 3069)&&X [] 40358903808 40358903808 (B 3999) (B 2975))&&(X [(29,32),(26,35),(24,30),(20,23)] 40358903808 40358903808 (B 4015) (B 2975)&&X [(29,32),(5,2),(5,20),(23,30),(20,27),(2,33),(2,3),(0,21),(5,24),(3,17),(2,15),(0,12)] 44722196480 48330178605 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p6:(((X [(21,23),(23,8),(21,9),(20,35),(9,11),(8,14),(14,33),(8,17),(11,30),(9,18),(8,12)] 44034330624 11717376 F F&&X [(5,3),(3,2),(23,35),(21,33),(20,30),(2,29),(2,14),(5,27),(3,24),(2,12)] 44711448576 11714604 F F)&&(X [(14,15),(2,9),(14,12),(15,29),(14,0),(12,6),(9,26),(8,24),(6,23),(3,20),(2,18),(0,17)] 630607872 54093 (B 4031) (B 4093)&&X [(5,2),(2,21),(5,23),(3,20),(23,15),(21,17),(20,35),(2,14),(17,33),(15,30),(14,29),(5,27),(3,24),(2,18)] 44722028544 11714604 F F))&&((X [(2,14),(14,3),(3,15),(2,9),(15,35),(14,12),(12,6),(9,32),(8,30),(6,23),(3,20),(2,18),(0,17)] 39738298368 54093 (B 4031) (B 4093)&&X [(30,34),(24,28),(18,22)] 40358903808 56720621568 (B 4031) (B 3069))&&(X [(23,20),(20,35),(17,33),(14,5),(14,3),(5,21),(3,15)] 42960158760 11714560 F F&&X [(5,29),(3,27),(2,26)] 47994372096 47256174636 (B 2045) (B 2045))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p7:(((X [(30,20),(20,5),(5,3),(3,2),(23,35),(21,33),(20,29),(2,32),(5,27),(3,24),(2,18)] 44722028544 47256174636 (B 2045) (B 2045)&&X [(34,30),(30,35),(24,23),(23,28),(22,18),(20,26),(18,29)] 40358903808 56720621568 (B 2045) (B 3069))&&(X [] 49085153280 49085153280 (B 2047) (B 2045)&&X [(21,15),(15,32),(21,31),(15,8),(15,2),(8,23),(7,17),(2,20),(1,14)] 6442451334 11714560 F F))&&((X [(32,33),(31,35),(3,7),(2,8),(1,9),(9,29),(8,27),(7,26),(3,17),(2,15),(1,14)] 47983017984 15032386446 (B 2047) (B 3967)&&X [(29,24),(29,1),(27,2),(24,3),(1,31),(2,32),(3,33),(3,7),(2,8),(1,9),(9,23),(8,21),(7,18),(3,17),(2,15),(1,12)] 698781696 15032386446 (B 2047) (B 3967))&&(X [] 48330362880 48330362880 (B 2047) (B 2045)&&X [(9,3),(3,15),(3,8),(3,2),(2,14),(14,6),(15,29),(14,0),(9,26),(8,24),(6,23),(3,20),(2,18),(0,17)] 630607872 54093 (B 2047) (B 4093))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p8:(((X [(8,7),(7,9),(9,35),(9,2),(8,1),(7,3),(3,32),(2,31),(1,33),(9,23),(8,21),(7,20),(3,17),(2,15),(1,14)] 47256354816 15032386446 (B 3583) (B 3967)&&X [(2,35),(2,30),(30,3),(8,7),(7,9),(3,32),(2,31),(1,33),(9,23),(8,21),(7,18),(3,17),(2,15),(1,12)] 44034330624 15032386446 (B 3583) (B 3967))&&(X [(29,27),(29,21),(27,23),(26,20),(23,3),(21,5),(20,2),(5,33),(3,35),(2,32),(5,17),(3,15),(2,14)] 749912064 47256174636 (B 3583) (B 2045)&&X [(30,2),(21,23),(23,29),(21,27),(20,24),(5,33),(3,35),(2,32),(5,17),(3,15),(2,12)] 44711448576 47256174636 (B 3583) (B 2045)))&&((X [(20,21),(23,15),(20,17),(23,2),(21,35),(20,3),(2,5),(17,32),(15,31),(14,29),(5,26),(3,25),(2,19)] 41449684992 11714604 F F&&X [(21,23),(20,3),(5,2),(23,32),(21,31),(20,15),(3,17),(2,14),(17,30),(15,26),(14,25),(5,24),(3,19),(2,18)] 7635468288 11714604 F F)&&(X [(25,33),(29,32),(25,31),(26,35),(25,27),(24,30),(20,23),(19,21)] 49085153280 42540466176 F F&&X [(30,23),(23,32),(23,29),(2,27),(20,24),(5,33),(2,21),(5,17),(3,15),(2,12)] 44711448576 47256174636 (B 4063) (B 2045))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p9:(((X [(1,7),(31,35),(1,32),(7,2),(7,8),(2,33),(2,3),(1,9),(9,29),(8,27),(7,26),(3,17),(2,15),(1,14)] 47983017984 15032386446 (B 4063) (B 3967)&&X [(6,8),(24,26),(12,14),(9,33),(8,32),(6,30)] 14176800768 218157888 (B 4063) (B 4093))&&(X [(3,35),(23,2),(21,32),(5,29),(3,27),(2,26)] 47994372096 47256174636 (B 4079) (B 2045)&&X [(2,32),(32,30),(30,20),(20,5),(5,35),(23,3),(2,33),(20,29),(2,21),(5,27),(3,24),(2,18)] 44722028544 47256174636 (B 4079) (B 2045)))&&((X [(30,26),(26,34),(24,28),(22,18),(20,35),(18,29)] 40358903808 56720621568 (B 4079) (B 3069)&&X [(29,27),(29,32),(27,2),(24,8),(8,31),(8,1),(2,33),(2,3),(1,9),(9,23),(8,21),(7,18),(3,17),(2,15),(1,12)] 698781696 15032386446 (B 4087) (B 3967))&&(X [(29,26),(29,32),(27,2),(26,20),(20,35),(2,5),(20,23),(5,33),(2,21),(5,17),(3,15),(2,14)] 749912064 47256174636 (B 4087) (B 2045)&&X [(9,21),(8,20),(6,18)] 221564928 218157888 (B 4087) (B 4093))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q0:(((X [(32,33),(8,9),(9,15),(8,14),(7,13),(2,3)] 15032442894 15032386446 (B 3967) (B 3967)&&X [(14,8),(8,15),(8,9),(15,33),(14,31),(9,27),(9,12),(8,25),(6,7)] 10905191040 54080 F F)&&(X [(15,14),(15,8),(13,3),(3,2),(15,27),(14,33),(13,9),(9,25),(8,31),(3,24),(2,30),(1,6)] 58254 11995710144 (B 3967) (B 4093)&&X [(30,31),(12,13),(6,7)] 15032443776 13958697792 F F))&&((X [(21,15),(15,32),(21,31),(15,13),(13,8),(15,2),(13,18),(13,12),(12,1),(8,23),(7,17),(2,20),(1,14)] 6442475910 11980800 F F&&X [(21,15),(15,33),(21,31),(13,7),(15,23),(7,3),(13,17),(7,1),(9,18),(7,12),(3,20),(1,14)] 10737459850 11980800 F F)&&(X [(3,9),(9,35),(9,15),(9,2),(3,32),(3,8),(3,14),(2,1),(15,31),(14,7),(1,30),(1,13),(9,23),(8,21),(7,20),(3,18),(2,17),(1,12)] 48330362880 15032443790 (B 4091) (B 3967)&&((B 3839)).all (fun a=>a==1056964608||((B 3823)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1:(((((B 3839)).all (fun a=>a==67645734912||((B 3807)).contains a)&&((B 3839)).all (fun a=>a==1090785345||((B 3775)).contains a))&&(((B 4031)).all (fun a=>a==1056964608||((B 4015)).contains a)&&((B 4031)).all (fun a=>a==67645734912||((B 3999)).contains a)))&&(((F).all (fun a=>a==258048||((B 4091)).contains a)&&(F).all (fun a=>a==16515072||((B 4087)).contains a))&&((F).all (fun a=>a==1056964608||((B 4079)).contains a)&&(F).all (fun a=>a==67645734912||((B 4063)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2:((((F).all (fun a=>a==8726282760||((B 3583)).contains a)&&(F).all (fun a=>a==34905131040||((B 2047)).contains a))&&((F).all (fun a=>a==1090785345||((B 4031)).contains a)&&(F).all (fun a=>a==4363141380||((B 3839)).contains a)))&&((X [(30,31),(9,8),(8,7),(7,21),(7,13),(9,20),(8,18),(7,12),(0,1)] 13962104845 15032443790 (B 4031) (B 3967)&&X [(17,15),(17,33),(15,35),(14,32),(5,21),(3,23),(2,20)] 11714604 47256174636 (B 3583) (B 2045))&&(X [(21,32),(15,30),(14,18),(3,35),(2,23),(0,17)] 13962104845 48330362880 (B 4094) (B 2045)&&X [(2,32),(32,35),(2,30),(30,8),(2,3),(8,33),(2,9),(9,23),(8,21),(2,18),(2,1),(3,31),(2,5),(1,0),(0,7)] 44034162729 15032386446 (B 4094) (B 3967))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m8:(((X [(30,2),(21,23),(23,29),(21,27),(20,24),(5,33),(3,35),(2,0),(0,32)] 44711280681 47256174636 (B 3583) (B 2045)&&X [(21,15),(15,3),(15,20),(15,14),(15,2),(3,33),(21,31),(20,30),(14,27),(2,25),(15,24),(14,9),(9,18),(7,12),(0,6),(3,23),(2,1),(1,17),(0,5)] 11995710155 11980845 F F)&&(X [(17,14),(14,15),(15,33),(17,32),(14,31),(17,7),(15,3),(14,2),(7,1),(7,11),(7,9),(3,23),(2,20),(1,21)] 15032386446 11717376 F F&&X [(17,14),(14,15),(15,33),(17,32),(14,30),(17,6),(15,3),(14,2),(6,0),(6,11),(6,9),(3,23),(2,20),(0,21)] 13958644557 11717376 F F))&&((X [(15,23),(5,3),(5,14),(3,20)] 10649640 11714560 F F&&X [(21,15),(15,3),(3,33),(21,31),(15,30),(15,9),(15,7),(7,6),(9,18),(7,12),(6,0),(0,1),(3,23),(1,17),(0,5)] 11811160779 10915881 F F)&&(X [(21,23),(23,32),(21,31),(20,30),(2,1),(2,15),(1,17),(0,14)] 7516192775 11714560 F F&&X [(21,23),(23,32),(21,31),(20,30),(8,7),(8,15),(7,17),(6,14)] 7516193216 11714560 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m9:(((X [(21,23),(3,5),(23,33),(21,31),(20,30),(5,27),(3,25),(2,24),(5,1),(3,15),(2,0),(1,17),(0,14)] 11995709451 11714604 F F&&X [(21,23),(3,5),(3,2),(23,32),(21,31),(20,30),(5,26),(2,25),(3,24),(5,1),(3,0),(2,15),(1,17),(0,14)] 7633633287 11714604 F F)&&(X [(17,23),(15,20),(14,21),(23,33),(21,32),(20,31),(17,27),(15,26),(14,25)] 15267266560 11714560 F F&&X [(17,33),(14,32),(15,30),(17,3),(15,2),(14,0),(3,23),(2,20),(0,21)] 13958643725 11714560 F F))&&((X [(17,33),(14,32),(15,31),(17,3),(15,2),(14,1),(3,23),(2,20),(1,21)] 15032385550 11714560 F F&&X [(21,20),(23,15),(21,14),(20,29),(14,17),(17,27),(15,24),(14,18),(5,3),(3,0),(5,9),(3,8),(0,11)] 698613801 11717376 F F)&&(X [(5,2),(2,29),(2,21),(5,26),(3,24),(2,18),(5,11),(3,0),(2,8),(0,9)] 630456357 11537196 F F&&X [(5,29),(5,23),(29,33),(5,20),(23,32),(20,30),(20,9),(5,8),(9,0),(8,24),(5,18),(5,6),(2,27),(0,21)] 14176748365 766771245 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n0:(((X [(21,23),(23,32),(21,31),(20,30),(3,26),(5,25),(2,24),(5,15),(3,17),(2,14),(5,8),(3,7),(2,6)] 7633633728 11714604 F F&&X [(17,23),(15,20),(14,21),(23,33),(21,32),(20,31),(17,27),(15,26),(14,25),(7,11),(7,9)] 15267267456 11717376 F F)&&(X [(32,33),(31,35),(26,27),(25,29),(7,9),(9,17),(8,15),(7,14),(6,12),(2,3),(1,5)] 49073541165 16357786575 F F&&X [(23,35),(21,32),(20,30),(5,29),(3,26),(2,24),(5,17),(3,15),(2,14),(5,11),(3,8),(2,6)] 40349206848 11714604 F F))&&((X [(20,21),(20,23),(23,2),(21,35),(20,3),(2,32),(3,30),(5,18),(5,14),(3,15),(2,17),(5,11),(3,8),(2,6)] 39738149184 11714604 F F&&X [(5,3),(3,29),(3,21),(2,26),(2,9),(5,24),(3,18),(2,6)] 630458688 11537196 F F)&&(X [(5,11),(2,8),(0,6)] 40358903845 40358906176 (B 4094) (B 4093)&&X [(21,32),(3,35),(2,23)] 47256174636 47256174636 (B 4094) (B 2045))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n1:(((X [(3,21),(3,15),(21,35),(15,32),(14,18),(3,30),(2,23),(0,17)] 39738298405 11980845 F F&&X [(5,29),(5,23),(29,33),(23,32),(20,24),(5,30),(2,27),(0,21)] 14180155405 766771245 F F)&&(((B 3582)).all (fun a=>((B 3583)).contains a)&&((B 3582)).all (fun a=>((B 4094)).contains a)))&&((((B 3582)).all (fun a=>((B 4094)).contains a)&&((B 3582)).all (fun a=>((B 3583)).contains a))&&(((B 4094)).all (fun a=>a==8726282760||((B 3582)).contains a)&&(F).all (fun a=>a==63||((B 4094)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n2:((((F).all (fun a=>a==1090785345||((B 4031)).contains a)&&X [(15,34),(21,32),(15,10),(10,8),(15,4),(4,2),(10,17),(8,23),(4,14),(2,20)] 21474837780 11714560 F F)&&(X [(15,12),(14,9),(15,8),(14,6),(12,34),(9,33),(8,32),(6,16)] 30064885760 54080 F F&&X [(12,16),(6,10),(0,4)] 116508 54093 (B 4093) (B 4093)))&&((((B 3069)).all (fun a=>((B 4093)).contains a)&&X [(34,35),(16,17),(10,11),(4,5)] 47244823340 30064887580 (B 2045) (B 3069))&&(X [(30,34),(24,28),(18,22),(12,16),(0,4)] 65447116860 49085337645 F F&&X [(23,35),(21,32),(20,30),(5,17),(2,15),(0,14)] 39728447525 11714560 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n3:(((X [(32,33),(26,27),(5,17),(2,15),(0,12)] 44711448576 40349204517 (B 2975) (B 2975)&&X [(29,33),(27,35),(24,30),(17,5),(15,3),(12,0),(5,21),(3,23),(0,18)] 44722028585 44722196480 (B 2991) (B 2975))&&(X [(30,31),(6,7),(0,1)] 13958644557 15032386446 (B 3007) (B 3967)&&X [(9,21),(8,20),(6,18)] 14180155405 14176748365 (B 3007) (B 3007)))&&((X [(31,35),(25,29),(1,5)] 49073356845 16357785615 F F&&X [(29,32),(26,35),(24,30),(20,23)] 40358903808 40358903808 (B 2991) (B 2975))&&(((B 2991)).all (fun a=>((B 3007)).contains a)&&X [(2,35),(32,30),(30,8),(2,3),(8,33),(8,9),(3,34),(2,10),(10,23),(9,21),(8,18),(4,17),(3,15),(2,12)] 44034330624 30064772892 (B 3003) (B 3069))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n4:(((X [(2,14),(14,3),(3,15),(2,9),(15,35),(14,12),(12,6),(9,32),(8,30),(6,23),(3,20),(2,18),(0,17)] 39738298368 54093 (B 3007) (B 4093)&&((B 3003)).all (fun a=>((B 3007)).contains a))&&(X [(30,31),(9,8),(8,7),(7,21),(7,13),(9,20),(8,18),(7,12),(0,1)] 13962104845 15032443790 (B 3007) (B 3967)&&X [(12,17),(6,11)] 183040 54080 F F))&&((X [(21,20),(23,15),(21,14),(20,29),(14,17),(17,27),(15,24),(14,18),(5,3),(3,0),(5,9),(3,8),(0,11)] 698613801 11717376 (B 3006) (B 2045)&&X [(2,35),(32,30),(30,8),(2,3),(8,33),(8,9),(2,23),(9,21),(8,18),(4,5),(3,34),(2,0),(0,10)] 44034162729 30064772892 (B 3006) (B 3069))&&(X [(23,35),(21,33),(20,30),(5,29),(3,27),(2,24),(5,17),(3,15),(2,0),(0,14)] 44711280681 11714604 F F&&X [(23,21),(23,20),(20,18),(18,17),(17,15),(23,3),(21,33),(20,27),(18,9),(17,1),(15,31),(9,25),(9,14),(7,12),(5,0),(3,30),(1,24),(1,2),(0,6)] 11980845 11995710155 (B 3007) (B 4093))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l6:(((X [(20,15),(21,33),(20,27),(18,9),(15,31),(14,25),(12,7),(9,3),(7,2),(3,30),(2,24),(0,6)] 3461133 11995710144 (B 3007) (B 4093)&&X [(14,29),(14,27),(15,23),(14,20),(9,18),(9,5),(8,2),(5,12),(2,24),(0,6)] 630456357 218157888 (B 3007) (B 4093))&&(((B 3006)).all (fun a=>((B 3007)).contains a)&&((B 3006)).all (fun a=>((B 3007)).contains a)))&&((((B 3006)).all (fun a=>((B 3007)).contains a)&&X [(32,33),(30,31),(8,9),(9,15),(8,14),(7,12),(2,3),(0,1)] 13958696973 15032386446 (B 3007) (B 3967))&&(X [(3,2),(23,35),(21,32),(20,30),(5,29),(2,26),(3,24),(5,17),(3,0),(2,15),(0,14)] 40349204517 11714604 F F&&X [(30,31),(9,21),(8,20),(7,18),(0,1)] 13962051597 15032386446 (B 3007) (B 3967))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n5:(((X [(32,33),(15,20),(14,21),(12,18)] 13962104832 13962104832 (B 2999) (B 3003)&&X [(29,32),(2,20),(23,30),(20,27),(5,33),(2,24),(0,21)] 44722028585 48330178605 F F)&&(X [(30,34),(24,28),(18,22)] 40358903808 56720621568 (B 3007) (B 3069)&&X [(29,24),(29,32),(27,2),(24,8),(8,34),(2,4),(8,10),(10,23),(2,21),(8,18),(4,33),(4,5),(2,0),(0,9)] 698613801 30064772892 (B 2999) (B 3069)))&&((X [(15,3),(15,20),(3,2),(2,35),(21,32),(20,30),(14,29),(15,26),(14,18),(12,0),(0,17),(3,24),(2,23),(0,5)] 40349356069 11980845 F F&&X [(26,35),(5,2),(23,24),(20,30),(5,25),(2,31),(0,19)] 40358903845 42540466176 F F)&&(X [(21,23),(23,8),(21,9),(20,35),(9,11),(8,14),(14,33),(8,17),(11,30),(9,18),(8,12)] 44034330624 11717376 (B 2999) (B 2045)&&X [(5,17),(3,15),(0,12)] 44722028585 44722196480 (B 2975) (B 2975))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n6:(((X [(32,33),(26,27),(2,3)] 44711280681 40349204517 (B 2975) (B 2975)&&((B 3006)).all (fun a=>((B 3007)).contains a))&&(((B 3006)).all (fun a=>((B 3007)).contains a)&&((B 3006)).all (fun a=>((B 3007)).contains a)))&&((((B 2999)).all (fun a=>((B 3007)).contains a)&&((B 2999)).all (fun a=>((B 4087)).contains a))&&(((B 2999)).all (fun a=>((B 3007)).contains a)&&((B 3007)).all (fun a=>a==67645734912||((B 2975)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n7:(((((B 3007)).all (fun a=>a==16515072||((B 2999)).contains a)&&((B 3007)).all (fun a=>a==4363141380||((B 2751)).contains a))&&(((B 3007)).all (fun a=>a==8726282760||((B 2495)).contains a)&&((B 3007)).all (fun a=>a==63||((B 3006)).contains a)))&&((((B 3007)).all (fun a=>a==258048||((B 3003)).contains a)&&((B 3007)).all (fun a=>a==1056964608||((B 2991)).contains a))&&(((B 3007)).all (fun a=>a==34905131040||((B 959)).contains a)&&X [(30,34),(24,28),(18,22),(12,16),(0,4)] 65447116860 49085337645 (B 3007) (B 3007))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n8:(((X [(15,34),(21,33),(3,30),(16,17),(15,23),(5,12),(3,18),(5,10),(3,9),(0,6)] 26843649600 10915881 F F&&X [(23,34),(21,32),(20,30),(10,17),(8,15),(6,14)] 22548579648 11714560 F F)&&(((B 3005)).all (fun a=>((B 3069)).contains a)&&((B 3005)).all (fun a=>((B 3069)).contains a)))&&((((B 3005)).all (fun a=>((B 4093)).contains a)&&X [(30,34),(24,28),(18,22),(12,16),(0,4)] 67628687422 51266908207 (B 3007) (B 3007))&&(X [(31,2),(2,35),(20,5),(2,23),(23,26),(20,25),(2,24),(5,30),(2,0),(0,18),(5,8),(2,7),(0,6)] 7633633728 39738146853 (B 3837) (B 2975)&&X [(12,15),(24,27),(15,33),(14,32),(12,30),(6,9)] 14176748352 218157888 (B 4093) (B 4093))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n9:(((((B 3837)).all (fun a=>((B 4093)).contains a)&&X [(32,33),(8,20),(9,21),(6,18),(9,14),(8,15),(6,12)] 13958697792 13962104832 (B 4029) (B 3003))&&(X [(3,15),(1,13),(0,12)] 11995755200 11995710155 (B 4093) (B 4093)&&X [(3,2),(3,0),(2,12),(12,27),(0,6),(6,26),(3,25),(2,13),(0,7)] 234939264 54093 (B 4093) (B 4093)))&&((X [(18,23),(18,20),(23,33),(21,32),(20,31),(18,30),(9,7),(9,6),(9,12),(8,15),(7,17),(6,14)] 16106128320 11980800 F F&&X [(21,15),(15,33),(21,31),(3,30),(15,23),(13,17),(3,5),(5,18),(3,12),(5,9),(3,7),(0,6)] 11811205824 10915881 F F)&&(X [(21,15),(15,32),(21,31),(3,30),(3,14),(15,13),(14,18),(13,12),(12,0),(0,23),(3,17),(0,5),(5,8),(3,7),(0,6)] 7516221888 10915881 F F&&((B 4093)).all (fun a=>a==1090785345||((B 4029)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1:(((((B 4093)).all (fun a=>a==4363141380||((B 3837)).contains a)&&X [(32,33),(3,8),(2,9),(1,7),(9,27),(8,26),(7,25),(3,15),(2,14),(1,13)] 15267323904 15032386446 (B 3967) (B 3967))&&(X [(26,35),(8,11),(23,24),(20,30),(11,31),(8,25),(6,19)] 42540466176 40358906176 (B 3967) (B 4093)&&X [(3,9),(2,8),(1,7),(9,27),(8,26),(7,25),(3,21),(2,20),(1,19)] 15270936576 15032386446 (B 3967) (B 3967)))&&((X [(29,26),(29,23),(29,0),(0,30),(26,24),(24,21),(23,3),(21,33),(0,27),(0,9),(6,1),(3,31),(1,25),(0,7),(9,20),(7,19),(6,17),(3,15),(1,14),(0,13)] 783998976 11995710155 (B 3967) (B 4093)&&X [(20,15),(17,14),(15,23),(14,21),(12,18),(5,9),(3,8),(0,6)] 3461952 10915881 F F)&&(X [(14,17),(20,35),(17,33),(8,30),(14,5),(8,3),(11,18),(8,12),(8,0),(5,21),(3,15),(0,9)] 44034165353 11983680 F F&&X [(20,18),(18,21),(20,23),(23,2),(21,0),(20,3),(18,5),(0,35),(2,33),(5,32),(3,30),(5,14),(3,12),(2,15),(0,17),(5,11),(3,9),(2,8),(0,6)] 48330181440 11980845 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o3:(((X [(31,35),(7,11),(1,5)] 48318385005 16106128335 F F&&X [(15,35),(17,33),(14,32),(17,5),(15,3),(14,2),(9,11),(5,21),(3,23),(2,20)] 47244643116 11717376 F F)&&(X [(32,31),(31,8),(8,20),(20,5),(2,35),(2,11),(8,23),(23,3),(5,33),(20,29),(2,9),(5,21),(5,0),(3,30),(2,6),(0,18),(11,27),(9,25),(8,24),(6,19),(5,17),(3,15),(2,13),(0,12)] 46903767040 48330181485 F F&&X [(9,21),(8,20),(7,19)] 15036055566 15032386446 (B 3967) (B 3967)))&&((X [(20,34),(8,23),(26,35),(23,31),(23,24),(8,18),(20,30),(18,28),(11,25),(8,22),(6,19)] 58902183936 40358906176 (B 3967) (B 4093)&&X [(26,14),(15,24),(26,30),(24,6),(24,13),(15,27),(14,33),(13,9),(9,25),(6,31),(6,8)] 234939264 11995710144 (B 3967) (B 4093))&&(X [(26,27),(15,8),(14,9),(13,7),(12,6),(9,21),(8,20),(7,19),(6,18)] 255651840 251720640 (B 3967) (B 3967)&&X [(2,20),(2,32),(32,34),(2,8),(2,31),(20,5),(2,23),(5,35),(5,11),(23,3),(8,21),(21,33),(20,29),(5,9),(2,28),(11,27),(9,25),(8,22),(5,19),(5,0),(2,18),(3,30),(2,4),(0,6),(0,1)] 63265308730 48330181485 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o5:(((((B 2975)).all (fun a=>((B 3007)).contains a)&&((B 2991)).all (fun a=>((B 3007)).contains a))&&(((B 2999)).all (fun a=>((B 3007)).contains a)&&((B 3003)).all (fun a=>((B 3007)).contains a)))&&((((B 3006)).all (fun a=>((B 3007)).contains a)&&((B 3581)).all (fun a=>((B 4093)).contains a))&&(((B 3837)).all (fun a=>((B 4093)).contains a)&&((B 3935)).all (fun a=>((B 3967)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o7:(((((B 3951)).all (fun a=>((B 3967)).contains a)&&((B 3951)).all (fun a=>((B 3967)).contains a))&&(((B 3951)).all (fun a=>((B 3967)).contains a)&&((B 3951)).all (fun a=>((B 3967)).contains a)))&&((((B 3959)).all (fun a=>((B 3967)).contains a)&&((B 3959)).all (fun a=>((B 3967)).contains a))&&(((B 3959)).all (fun a=>((B 3967)).contains a)&&((B 3959)).all (fun a=>((B 3967)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z3:((((B 3963)).all (fun a=>((B 3967)).contains a)&&((B 3965)).all (fun a=>((B 4093)).contains a))&&(((B 3966)).all (fun a=>((B 3967)).contains a)&&((B 4029)).all (fun a=>((B 4093)).contains a)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nA:b8.all (mU 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nB:j7.all (mV 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nC:nG.all (mW 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nD:nH.all (mX 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nE:nI.all (mY 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nF:nJ.all (mZ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iS:jM.all (hY 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iT:jN.all (hZ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iU:jO.all (iA 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iV:jP.all (iB 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iW:jQ.all (iC 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iX:jR.all (iD 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iY:jS.all (iE 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iZ:jT.all (iF 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jA:jU.all (iG 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jB:jV.all (iH 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jC:jW.all (iI 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jD:jX.all (iJ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jE:jY.all (iK 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jF:jZ.all (iL 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jG:kA.all (iM 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jH:kB.all (iN 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jI:kC.all (iO 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jJ:kD.all (iP 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sv:Td.all (Qh 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sw:Te.all (Qi 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sx:Tf.all (Qj 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sy:Tg.all (Qk 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sz:Th.all (Ql 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ta:Ti.all (Qm 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tb:Tj.all (Qn 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ie:Iz.all (Hc 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma If:Ja.all (Hd 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ig:Jb.all (He 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ih:Jc.all (Hf 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ii:Jd.all (Hg 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ij:Je.all (Hh 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Et:M9=w6:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hk:w6.all (fun s=>!i4 13424283648 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ec:(z5.take 44).all (u4 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ed:(z5.drop 44).all (u4 8)=true:=by decide +kernel
lemma Fd:z5.all (u4 8)=true:=C0 z5 (u4 8) 44 Ec Ed
lemma Fg:w6.all (u4 9)=true:=B3 49085337600 13424283648 35661053952 0xffffffffffffffff 9150170671482912 6 w6 Hk Fd
lemma Ik:M9.all (u4 9)=true:=C1 Et Fg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK:kE.all (iQ 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jL:kF.all (iR 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aH:bP.all (Yz 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aI:bQ.all (Za 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aJ:bR.all (Zb 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aK:bS.all (Zc 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aL:bT.all (Zd 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ho:Il.all (Go 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hp:Im.all (Gp 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hq:In.all (Gq 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hr:Io.all (Gr 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aM:bU.all (Ze 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aN:bV.all (Zf 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aO:bW.all (Zg 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aP:bX.all (Zh 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aQ:bY.all (Zi 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aR:bZ.all (Zj 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aS:cA.all (Zk 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aT:cB.all (Zl 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aU:cC.all (Zm 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aV:cD.all (Zn 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aW:cE.all (Zo 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aX:cF.all (Zp 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aY:cG.all (Zq 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aZ:cH.all (Zr 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bA:cI.all (Zs 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bB:cJ.all (Zt 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bC:cK.all (Zu 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bD:cL.all (Zv 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bE:cM.all (Zw 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bF:cN.all (Zx 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hs:Ip.all (Gs 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ht:Iq.all (Gt 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hu:Ir.all (Gu 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Er:M7=w4:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hi:w4.all (fun s=>!i4 13424283681 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ds:(z4.take 11).all (u3 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dt:(z4.drop 11).all (u3 10)=true:=by decide +kernel
lemma Fb:z4.all (u3 10)=true:=C0 z4 (u3 10) 11 Ds Dt
lemma Fe:w4.all (u3 11)=true:=B3 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 2233928386592 8 w4 Hi Fb
lemma Hv:M7.all (u3 11)=true:=C1 Er Fe
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hw:Is.all (Gv 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hx:It.all (Gw 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hy:Iu.all (Gx 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hz:Iv.all (Gy 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Es:M8=w5:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hj:w5.all (fun s=>!i4 13424283681 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Du:(g2.take 3).all (f7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dv:((g2.drop 3).take 4).all (f7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dw:((g2.drop 7).take 3).all (f7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dx:((g2.drop 10).take 8).all (f7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dy:((g2.drop 18).take 5).all (f7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dz:((g2.drop 23).take 1).all (f7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ea:((g2.drop 24).take 5).all (f7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eb:(g2.drop 29).all (f7 10)=true:=by decide +kernel
lemma Fc:g2.all (f7 10)=true:=C0 g2 (f7 10) 3 Du (t5 g2 (f7 10) 3 4 Dv (t5 g2 (f7 10) 7 3 Dw (t5 g2 (f7 10) 10 8 Dx (t5 g2 (f7 10) 18 5 Dy (t5 g2 (f7 10) 23 1 Dz (t5 g2 (f7 10) 24 5 Ea Eb))))))
lemma Ff:w5.all (f7 11)=true:=B3 49085337645 13424283681 35661053964 0xfffffffffffffffffffffffff 9150170671482912 8 w5 Hj Fc
lemma Ia:M8.all (f7 11)=true:=C1 Es Ff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bG:cO.all (Zy 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bH:cP.all (Zz 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bI:cQ.all (aA 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bJ:cR.all (aB 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bK:cS.all (aC 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL:cT.all (aD 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ib:Iw.all (Gz 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ic:Ix.all (Ha 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Id:Iy.all (Hb 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bM:cU.all (aE 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bN:cV.all (aF 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bO:cW.all (aG 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qq:(let inpw:=Ks;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qr:(let inpw:=Kt;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qs:(let inpw:=Ku;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qt:(let inpw:=Kv;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qu:(let inpw:=Kw;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qv:(let inpw:=Kx;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qw:(let inpw:=Ky;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qx:(let inpw:=Kz;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qy:(let inpw:=La;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qz:(let inpw:=Lb;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ra:(let inpw:=Lc;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rb:(let inpw:=Ld;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rc:(let inpw:=Le;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rd:(let inpw:=Lf;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Re:(let inpw:=Lg;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rf:(let inpw:=Lh;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rg:(let inpw:=Li;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rh:(let inpw:=Lj;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ri:(let inpw:=Lk;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rj:(let inpw:=Ll;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rk:(let inpw:=Lm;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rl:(let inpw:=Ln;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rm:(let inpw:=Lo;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rn:(let inpw:=Lp;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ro:(let inpw:=Lq;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rp:(let inpw:=Lr;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rq:(let inpw:=Ls;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rr:(let inpw:=Lt;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rs:(let inpw:=Lu;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rt:(let inpw:=Lv;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ru:(let inpw:=Lw;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rv:(let inpw:=Lx;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rw:(let inpw:=Ly;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rx:(let inpw:=Lz;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ry:(let inpw:=Ma;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rz:(let inpw:=Mb;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sa:(let inpw:=Mc;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613837158 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 true 13 0 (Nat.sub 613837158 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sb:(let inpw:=Md;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613833126 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 true 13 0 (Nat.sub 613833126 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sc:(let inpw:=Me;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sd:(let inpw:=Mf;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Se:(let inpw:=Mg;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sf:(let inpw:=Mh;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sg:(let inpw:=Mi;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sh:(let inpw:=Mj;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Si:(let inpw:=Mk;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sj:(let inpw:=Ml;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sk:(let inpw:=Mm;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sl:(let inpw:=Mn;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sm:(let inpw:=Mo;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sn:(let inpw:=Mp;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma So:(let inpw:=Mq;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sp:(let inpw:=Mr;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sq:(let inpw:=Ms;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sr:(let inpw:=Mt;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ss:(let inpw:=Mu;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Su:(let inpw:=Mv;if V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !U 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
lemma s0:H 54080 F 3:=b2 mO a1 nA
lemma s1:H 562434048 F 3:=Y (M':=54080) (A':=F) [(14,8),(8,15),(8,9),(15,29),(14,24),(12,6),(9,23),(8,18),(6,17)] (a3 (b5 p3)) s0
lemma f3:H 630607872 (B 3775) 7:=b2 mP (G (a4 3775 (a2 s1)) a1) nB
lemma Bj:H 13962051584 F 3:=Y (M':=54080) (A':=F) [(12,15),(6,9),(15,33),(14,32),(12,30),(9,21),(8,20),(6,18)] (a5 (b5 p3)) s0
lemma A8:H 13962104832 (B 3003) 7:=b2 mQ (G (a4 3003 (a2 Bj)) a1) nC
lemma nK:H 13962104832 (B 3807) 7:=Y (M':=13962104832) (A':=(B 3003)) [(12,32),(15,30),(14,33),(15,20),(14,18),(12,21)] (a3 (b6 p3)) A8
lemma y2:H 40358903808 (B 2975) 7:=b2 mR a1 nD
lemma nL:H 40358903808 (B 3823) 7:=Y (M':=40358903808) (A':=(B 2975)) [(18,32),(23,30),(20,35),(23,26),(20,24),(18,29)] (a5 (b6 p3)) y2
lemma h7:H 11714560 F 3:=b2 mS a1 nE
lemma g3:H 11714604 F 5:=b2 mT (G h7 a1) nF
lemma kG:H 47256174636 F 5:=Y (M':=11714604) (A':=F) [(15,17),(17,35),(15,33),(14,32),(5,21),(3,23),(2,20)] (a3 (b4 p3)) g3
lemma k8:H 11717376 F 5:=b2 gT (G h7 a1) iS
lemma kH:H 13962051597 F 5:=Y (M':=11717376) (A':=F) [(17,14),(14,33),(14,11),(14,8),(14,9),(17,32),(15,30),(14,18),(11,3),(9,2),(8,0),(3,23),(2,20),(0,21)] (a5 (b4 p3)) k8
lemma E3:H 39738146853 F 5:=Y (M':=11714604) (A':=F) [(20,21),(23,2),(21,35),(20,3),(3,32),(2,30),(5,18),(5,14),(3,0),(2,15),(0,17)] (a3 (b7 p3)) g3
lemma Ar:H 44034162729 F 5:=Y (M':=11717376) (A':=F) [(21,23),(23,8),(21,9),(20,35),(8,33),(9,30),(11,18),(11,5),(9,3),(8,0),(5,14),(3,15),(0,17)] (a5 (b7 p3)) k8
lemma A0:H 48330178605 F 7:=b2 gU (G kG (G kH (G E3 (G Ar a1)))) iT
lemma As:H 47994552320 F 7:=Y (M':=48330178605) (A':=F) [(30,0),(30,18),(30,29),(29,32),(18,2),(0,20),(20,35),(0,5),(20,23),(18,27),(2,33),(2,3),(0,21),(5,26),(3,17),(2,15),(0,14)] (a3 (b5 p4)) A0
lemma A3:H 47256354816 F 5:=Y (M':=11717376) (A':=F) [(8,11),(20,23),(14,17),(11,35),(9,33),(8,32)] (a5 (b5 p4)) k8
lemma At:H 749912064 F 5:=Y (M':=11714604) (A':=F) [(5,29),(3,27),(2,26)] (a3 (b6 p4)) g3
lemma Au:H 47994372096 F 5:=Y (M':=11714604) (A':=F) [(15,17),(23,3),(21,5),(20,2),(17,35),(15,33),(14,32),(5,29),(3,27),(2,26)] (a5 (b6 p4)) g3
lemma x2:H 13958697792 F 5:=b2 gV (G s0 a1) iU
lemma A4:H 13962104832 F 5:=Y (M':=13958697792) (A':=F) [(32,33),(15,8),(14,9),(12,6),(9,21),(8,20),(6,18)] (a3 (b4 p4)) x2
lemma m0:H 54093 (B 4093) 5:=b2 gW (G (a4 4093 (a2 s0)) a1) iV
lemma kI:H 39738298368 (B 3839) 5:=Y (M':=54093) (A':=(B 4093)) [(3,15),(3,8),(2,14),(15,35),(14,6),(9,32),(8,30),(6,23),(3,20),(2,18),(0,17)] (a5 (b4 p4)) m0
lemma kJ:H 10488360 F 3:=Y (M':=54080) (A':=F) [(15,23),(9,21),(11,12),(9,6),(6,5),(6,3),(5,14),(3,8)] (a3 (b7 p4)) s0
lemma x3:H 11537196 F 4:=b2 gX (G kJ a1) iW
lemma kK:H 14176800768 F 4:=Y (M':=11537196) (A':=F) [(5,23),(11,2),(5,8),(8,20),(23,33),(2,32),(20,30),(5,3),(3,9),(2,21),(11,27),(9,26),(8,24),(5,15),(3,14),(2,12)] (a5 (b7 p4)) x3
lemma kL:H 14176748352 F 4:=Y (M':=11537196) (A':=F) [(11,23),(11,8),(5,2),(8,20),(23,33),(2,32),(20,30),(11,27),(8,3),(2,21),(5,26),(3,24),(2,6)] (a3 (b5 p5)) x3
lemma kM:H 218157888 F 4:=Y (M':=11537196) (A':=F) [(20,8),(8,27),(2,26),(20,24),(8,23),(8,11),(11,15),(2,21),(8,3),(2,9),(5,14),(3,12),(2,6)] (a5 (b5 p5)) x3
lemma kN:H 14176801600 F 6:=b2 gY (G x2 (G kK (G kL (G kM a1)))) iX
lemma A5:H 14180208640 F 6:=Y (M':=14176801600) (A':=F) [(9,21),(8,20),(6,18)] (a3 (b6 p5)) kN
lemma kO:H 40349356032 (B 3839) 5:=Y (M':=54093) (A':=(B 4093)) [(3,8),(15,35),(14,6),(12,0),(9,32),(8,30),(6,29),(3,26),(2,24),(0,17)] (a5 (b6 p5)) m0
lemma x4:H 56720621568 (B 3069) 5:=b2 gZ a1 iY
lemma kP:H 40358903808 (B 3839) 5:=Y (M':=56720621568) (A':=(B 3069)) [(30,23),(22,32),(20,24),(23,34),(24,35),(23,26),(22,18),(20,28),(18,29)] (a3 (b4 p5)) x4
lemma kQ:H 40358903808 (B 3999) 7:=Y (M':=40358903808) (A':=(B 2975)) [] (a5 (b4 p5)) y2
lemma kR:H 40358903808 (B 4015) 7:=Y (M':=40358903808) (A':=(B 2975)) [(29,32),(26,35),(24,30),(20,23)] (a3 (b7 p5)) y2
lemma E4:H 44722196480 F 7:=Y (M':=48330178605) (A':=F) [(29,32),(5,2),(5,20),(23,30),(20,27),(2,33),(2,3),(0,21),(5,24),(3,17),(2,15),(0,12)] (a5 (b7 p5)) A0
lemma x5:H 44034330624 F 5:=Y (M':=11717376) (A':=F) [(21,23),(23,8),(21,9),(20,35),(9,11),(8,14),(14,33),(8,17),(11,30),(9,18),(8,12)] (a3 (b5 p6)) k8
lemma Av:H 44711448576 F 5:=Y (M':=11714604) (A':=F) [(5,3),(3,2),(23,35),(21,33),(20,30),(2,29),(2,14),(5,27),(3,24),(2,12)] (a5 (b5 p6)) g3
lemma kS:H 630607872 (B 4031) 5:=Y (M':=54093) (A':=(B 4093)) [(14,15),(2,9),(14,12),(15,29),(14,0),(12,6),(9,26),(8,24),(6,23),(3,20),(2,18),(0,17)] (a3 (b6 p6)) m0
lemma A6:H 44722028544 F 5:=Y (M':=11714604) (A':=F) [(5,2),(2,21),(5,23),(3,20),(23,15),(21,17),(20,35),(2,14),(17,33),(15,30),(14,29),(5,27),(3,24),(2,18)] (a5 (b6 p6)) g3
lemma kT:H 39738298368 (B 4031) 5:=Y (M':=54093) (A':=(B 4093)) [(2,14),(14,3),(3,15),(2,9),(15,35),(14,12),(12,6),(9,32),(8,30),(6,23),(3,20),(2,18),(0,17)] (a3 (b4 p6)) m0
lemma kU:H 40358903808 (B 4031) 5:=Y (M':=56720621568) (A':=(B 3069)) [(30,34),(24,28),(18,22)] (a5 (b4 p6)) x4
lemma kV:H 42960158760 F 3:=Y (M':=11714560) (A':=F) [(23,20),(20,35),(17,33),(14,5),(14,3),(5,21),(3,15)] (a3 (b7 p6)) h7
lemma k5:H 47256174636 (B 2045) 6:=b2 hB (G (a4 2045 (a2 kV)) a1) iZ
lemma kW:H 47994372096 (B 2045) 6:=Y (M':=47256174636) (A':=(B 2045)) [(5,29),(3,27),(2,26)] (a5 (b7 p6)) k5
lemma kX:H 44722028544 (B 2045) 6:=Y (M':=47256174636) (A':=(B 2045)) [(30,20),(20,5),(5,3),(3,2),(23,35),(21,33),(20,29),(2,32),(5,27),(3,24),(2,18)] (a3 (b5 p7)) k5
lemma kY:H 40358903808 (B 2045) 5:=Y (M':=56720621568) (A':=(B 3069)) [(34,30),(30,35),(24,23),(23,28),(22,18),(20,26),(18,29)] (a5 (b5 p7)) x4
lemma kZ:H 49085153280 (B 2045) 8:=b2 hC (G kW (G kX (G kY a1))) jA
lemma lA:H 49085153280 (B 2047) 8:=Y (M':=49085153280) (A':=(B 2045)) [] (a3 (b6 p7)) kZ
lemma lB:H 6442451334 F 3:=Y (M':=11714560) (A':=F) [(21,15),(15,32),(21,31),(15,8),(15,2),(8,23),(7,17),(2,20),(1,14)] (a5 (b6 p7)) h7
lemma g5:H 15032386446 (B 3967) 6:=b2 hE (G (a4 3967 (a2 lB)) a1) jB
lemma lC:H 47983017984 (B 2047) 6:=Y (M':=15032386446) (A':=(B 3967)) [(32,33),(31,35),(3,7),(2,8),(1,9),(9,29),(8,27),(7,26),(3,17),(2,15),(1,14)] (a3 (b4 p7)) g5
lemma lD:H 698781696 (B 2047) 6:=Y (M':=15032386446) (A':=(B 3967)) [(29,24),(29,1),(27,2),(24,3),(1,31),(2,32),(3,33),(3,7),(2,8),(1,9),(9,23),(8,21),(7,18),(3,17),(2,15),(1,12)] (a5 (b4 p7)) g5
lemma Aw:H 48330362880 (B 2045) 7:=b2 hG (G (a4 2045 (a2 A3)) (G (a4 2045 (a2 x5)) a1)) jC
lemma lE:H 48330362880 (B 2047) 7:=Y (M':=48330362880) (A':=(B 2045)) [] (a3 (b7 p7)) Aw
lemma lF:H 630607872 (B 2047) 5:=Y (M':=54093) (A':=(B 4093)) [(9,3),(3,15),(3,8),(3,2),(2,14),(14,6),(15,29),(14,0),(9,26),(8,24),(6,23),(3,20),(2,18),(0,17)] (a5 (b7 p7)) m0
lemma lG:H 47256354816 (B 3583) 6:=Y (M':=15032386446) (A':=(B 3967)) [(8,7),(7,9),(9,35),(9,2),(8,1),(7,3),(3,32),(2,31),(1,33),(9,23),(8,21),(7,20),(3,17),(2,15),(1,14)] (a3 (b5 p8)) g5
lemma lH:H 44034330624 (B 3583) 6:=Y (M':=15032386446) (A':=(B 3967)) [(2,35),(2,30),(30,3),(8,7),(7,9),(3,32),(2,31),(1,33),(9,23),(8,21),(7,18),(3,17),(2,15),(1,12)] (a5 (b5 p8)) g5
lemma lI:H 48330362880 (B 3583) 8:=b2 hH (G lG (G lH (G (a4 3583 (a2 A4)) a1))) jD
lemma lJ:H 749912064 (B 3583) 6:=Y (M':=47256174636) (A':=(B 2045)) [(29,27),(29,21),(27,23),(26,20),(23,3),(21,5),(20,2),(5,33),(3,35),(2,32),(5,17),(3,15),(2,14)] (a3 (b6 p8)) k5
lemma lK:H 44711448576 (B 3583) 6:=Y (M':=47256174636) (A':=(B 2045)) [(30,2),(21,23),(23,29),(21,27),(20,24),(5,33),(3,35),(2,32),(5,17),(3,15),(2,12)] (a5 (b6 p8)) k5
lemma lL:H 41449684992 F 5:=Y (M':=11714604) (A':=F) [(20,21),(23,15),(20,17),(23,2),(21,35),(20,3),(2,5),(17,32),(15,31),(14,29),(5,26),(3,25),(2,19)] (a3 (b4 p8)) g3
lemma lM:H 7635468288 F 5:=Y (M':=11714604) (A':=F) [(21,23),(20,3),(5,2),(23,32),(21,31),(20,15),(3,17),(2,14),(17,30),(15,26),(14,25),(5,24),(3,19),(2,18)] (a5 (b4 p8)) g3
lemma Ax:H 42540466176 F 6:=b2 hI (G lL (G lM a1)) jE
lemma lN:H 49085153280 F 6:=Y (M':=42540466176) (A':=F) [(25,33),(29,32),(25,31),(26,35),(25,27),(24,30),(20,23),(19,21)] (a3 (b7 p8)) Ax
lemma lO:H 44711448576 (B 4063) 6:=Y (M':=47256174636) (A':=(B 2045)) [(30,23),(23,32),(23,29),(2,27),(20,24),(5,33),(2,21),(5,17),(3,15),(2,12)] (a5 (b7 p8)) k5
lemma lP:H 47983017984 (B 4063) 6:=Y (M':=15032386446) (A':=(B 3967)) [(1,7),(31,35),(1,32),(7,2),(7,8),(2,33),(2,3),(1,9),(9,29),(8,27),(7,26),(3,17),(2,15),(1,14)] (a3 (b5 p9)) g5
lemma x6:H 218157888 (B 4093) 5:=b2 hJ (G (a4 4093 (a2 s0)) a1) jF
lemma lQ:H 14176800768 (B 4063) 5:=Y (M':=218157888) (A':=(B 4093)) [(6,8),(24,26),(12,14),(9,33),(8,32),(6,30)] (a5 (b5 p9)) x6
lemma lR:H 47994372096 (B 4079) 6:=Y (M':=47256174636) (A':=(B 2045)) [(3,35),(23,2),(21,32),(5,29),(3,27),(2,26)] (a3 (b6 p9)) k5
lemma lS:H 44722028544 (B 4079) 6:=Y (M':=47256174636) (A':=(B 2045)) [(2,32),(32,30),(30,20),(20,5),(5,35),(23,3),(2,33),(20,29),(2,21),(5,27),(3,24),(2,18)] (a5 (b6 p9)) k5
lemma lT:H 40358903808 (B 4079) 5:=Y (M':=56720621568) (A':=(B 3069)) [(30,26),(26,34),(24,28),(22,18),(20,35),(18,29)] (a3 (b4 p9)) x4
lemma lU:H 49085153280 (B 4079) 8:=b2 hO (G lR (G lS (G lT a1))) jG
lemma Ay:H 698781696 (B 4087) 6:=Y (M':=15032386446) (A':=(B 3967)) [(29,27),(29,32),(27,2),(24,8),(8,31),(8,1),(2,33),(2,3),(1,9),(9,23),(8,21),(7,18),(3,17),(2,15),(1,12)] (a5 (b4 p9)) g5
lemma lV:H 749912064 (B 4087) 6:=Y (M':=47256174636) (A':=(B 2045)) [(29,26),(29,32),(27,2),(26,20),(20,35),(2,5),(20,23),(5,33),(2,21),(5,17),(3,15),(2,14)] (a3 (b7 p9)) k5
lemma lW:H 221564928 (B 4087) 5:=Y (M':=218157888) (A':=(B 4093)) [(9,21),(8,20),(6,18)] (a5 (b7 p9)) x6
lemma lX:H 15032442894 (B 3967) 6:=Y (M':=15032386446) (A':=(B 3967)) [(32,33),(8,9),(9,15),(8,14),(7,13),(2,3)] (a3 (b5 q0)) g5
lemma lY:H 10905191040 F 3:=Y (M':=54080) (A':=F) [(14,8),(8,15),(8,9),(15,33),(14,31),(9,27),(9,12),(8,25),(6,7)] (a5 (b5 q0)) s0
lemma x7:H 11995710144 (B 4093) 5:=b2 hQ (G (a4 4093 (a2 lY)) a1) jH
lemma lZ:H 58254 (B 3967) 5:=Y (M':=11995710144) (A':=(B 4093)) [(15,14),(15,8),(13,3),(3,2),(15,27),(14,33),(13,9),(9,25),(8,31),(3,24),(2,30),(1,6)] (a3 (b6 q0)) x7
lemma E5:H 15032443776 F 5:=Y (M':=13958697792) (A':=F) [(30,31),(12,13),(6,7)] (a5 (b6 q0)) x2
lemma E6:H 11980800 F 4:=b2 hU (G h7 a1) jI
lemma mA:H 6442475910 F 4:=Y (M':=11980800) (A':=F) [(21,15),(15,32),(21,31),(15,13),(13,8),(15,2),(13,18),(13,12),(12,1),(8,23),(7,17),(2,20),(1,14)] (a3 (b4 q0)) E6
lemma mB:H 10737459850 F 4:=Y (M':=11980800) (A':=F) [(21,15),(15,33),(21,31),(13,7),(15,23),(7,3),(13,17),(7,1),(9,18),(7,12),(3,20),(1,14)] (a5 (b4 q0)) E6
lemma r3:H 15032443790 (B 3967) 8:=b2 hV (G g5 (G lX (G lZ (G (a4 3967 (a2 E5)) (G (a4 3967 (a2 mA)) (G (a4 3967 (a2 mB)) a1)))))) jJ
lemma mC:H 48330362880 (B 4091) 8:=Y (M':=15032443790) (A':=(B 3967)) [(3,9),(9,35),(9,15),(9,2),(3,32),(3,8),(3,14),(2,1),(15,31),(14,7),(1,30),(1,13),(9,23),(8,21),(7,20),(3,18),(2,17),(1,12)] (a3 (b7 q0)) r3
lemma Vq:N 49085337600 (B 3775) 9 []:=d7 Wb (G f3 a1) Sv
lemma Vr:N 49085337600 (B 3807) 9 [1090785345]:=d7 Wc (G nK a1) Sw
lemma Vs:N 49085337600 (B 3823) 9 [67645734912,1090785345]:=d7 Wd (G nL a1) Sx
lemma Vt:N 49085337600 (B 3839) 9 [1056964608,67645734912,1090785345]:=d7 We (G (a4 3839 (a2 As)) (G (a4 3839 (a2 A3)) (G (a4 3839 (a2 At)) (G (a4 3839 (a2 Au)) (G (a4 3839 (a2 A4)) (G kI (G (a4 3839 (a2 A5)) (G kO (G kP a1))))))))) Sy
lemma Vu:N 49085337600 (B 3839) 9 [67645734912,1090785345]:=e3 1056964608 (a5 (b7 q0)) Vs Vt
lemma Vv:N 49085337600 (B 3839) 9 [1090785345]:=e3 67645734912 (a3 (b5 q1)) Vr Vu
lemma Vw:N 49085337600 (B 3839) 9 []:=e3 1090785345 (a5 (b5 q1)) Vq Vv
lemma Vx:N 49085337600 (B 3999) 9 [4363141380]:=d7 Wf (G kQ a1) Sz
lemma Vy:N 49085337600 (B 4015) 9 [67645734912,4363141380]:=d7 Wg (G kR a1) Ta
lemma Vz:N 49085337600 (B 4031) 9 [1056964608,67645734912,4363141380]:=d7 Wh (G (a4 4031 (a2 E4)) (G (a4 4031 (a2 x5)) (G (a4 4031 (a2 Av)) (G kS (G (a4 4031 (a2 A4)) (G (a4 4031 (a2 A6)) (G kT (G (a4 4031 (a2 A5)) (G kU a1))))))))) Tb
lemma Kb:N 49085337600 (B 4031) 9 [67645734912,4363141380]:=e3 1056964608 (a3 (b6 q1)) Vy Vz
lemma Kc:N 49085337600 (B 4031) 9 [4363141380]:=e3 67645734912 (a5 (b6 q1)) Vx Kb
lemma Kd:N 49085337600 (B 2047) 9 [1090785345,4363141380]:=d7 Qa (G lA (G lC (G lD (G lE (G lF a1))))) Ie
lemma Ke:N 49085337600 (B 3583) 9 [34905131040,1090785345,4363141380]:=d7 Qb (G lI (G lJ (G lK (G (a4 3583 (a2 A5)) (G (a4 3583 (a2 lN)) a1))))) If
lemma Kf:N 49085337600 (B 4063) 9 [8726282760,34905131040,1090785345,4363141380]:=d7 Qc (G lO (G (a4 4063 (a2 A3)) (G lP (G (a4 4063 (a2 A6)) (G lQ a1))))) Ig
lemma Kg:N 49085337600 (B 4079) 9 [67645734912,8726282760,34905131040,1090785345,4363141380]:=d7 Qd (G lU a1) Ih
lemma Kh:N 49085337600 (B 4087) 9 [1056964608,67645734912,8726282760,34905131040,1090785345,4363141380]:=d7 Qe (G Ay (G lV (G lW (G (a4 4087 (a2 x5)) (G (a4 4087 (a2 Au)) a1))))) Ii
lemma Ki:N 49085337600 (B 4091) 9 [16515072,1056964608,67645734912,8726282760,34905131040,1090785345,4363141380]:=d7 Qf (G mC a1) Ij
lemma Kj:N 49085337600 F 9 [258048,16515072,1056964608,67645734912,8726282760,34905131040,1090785345,4363141380]:=d7 Qg (G E4 (G As (G At (G Av (G A4 (G A6 (G x5 (G A3 (G A5 a1))))))))) Ik
lemma Kk:N 49085337600 F 9 [16515072,1056964608,67645734912,8726282760,34905131040,1090785345,4363141380]:=e3 258048 (a3 (b4 q1)) Ki Kj
lemma Kl:N 49085337600 F 9 [1056964608,67645734912,8726282760,34905131040,1090785345,4363141380]:=e3 16515072 (a5 (b4 q1)) Kh Kk
lemma Km:N 49085337600 F 9 [67645734912,8726282760,34905131040,1090785345,4363141380]:=e3 1056964608 (a3 (b7 q1)) Kg Kl
lemma Kn:N 49085337600 F 9 [8726282760,34905131040,1090785345,4363141380]:=e3 67645734912 (a5 (b7 q1)) Kf Km
lemma Ko:N 49085337600 F 9 [34905131040,1090785345,4363141380]:=e3 8726282760 (a3 (b5 q2)) Ke Kn
lemma Kp:N 49085337600 F 9 [1090785345,4363141380]:=e3 34905131040 (a5 (b5 q2)) Kd Ko
lemma Kq:N 49085337600 F 9 [4363141380]:=e3 1090785345 (a3 (b6 q2)) Kc Kp
lemma Kr:N 49085337600 F 9 []:=e3 4363141380 (a5 (b6 q2)) Vw Kq
lemma A7:H 49085337600 F 9:=r5 Kr
lemma mD:H 13962104845 (B 4031) 8:=Y (M':=15032443790) (A':=(B 3967)) [(30,31),(9,8),(8,7),(7,21),(7,13),(9,20),(8,18),(7,12),(0,1)] (a3 (b4 q2)) r3
lemma mE:H 11714604 (B 3583) 6:=Y (M':=47256174636) (A':=(B 2045)) [(17,15),(17,33),(15,35),(14,32),(5,21),(3,23),(2,20)] (a5 (b4 q2)) k5
lemma Az:H 13962104845 (B 4094) 7:=Y (M':=48330362880) (A':=(B 2045)) [(21,32),(15,30),(14,18),(3,35),(2,23),(0,17)] (a3 (b7 q2)) Aw
lemma Ba:H 44034162729 (B 4094) 6:=Y (M':=15032386446) (A':=(B 3967)) [(2,32),(32,35),(2,30),(30,8),(2,3),(8,33),(2,9),(9,23),(8,21),(2,18),(2,1),(3,31),(2,5),(1,0),(0,7)] (a5 (b7 q2)) g5
lemma mF:H 44711280681 (B 3583) 6:=Y (M':=47256174636) (A':=(B 2045)) [(30,2),(21,23),(23,29),(21,27),(20,24),(5,33),(3,35),(2,0),(0,32)] (a3 (b5 m8)) k5
lemma x8:H 11980845 F 6:=b2 hW (G g3 a1) jK
lemma mG:H 11995710155 F 6:=Y (M':=11980845) (A':=F) [(21,15),(15,3),(15,20),(15,14),(15,2),(3,33),(21,31),(20,30),(14,27),(2,25),(15,24),(14,9),(9,18),(7,12),(0,6),(3,23),(2,1),(1,17),(0,5)] (a5 (b5 m8)) x8
lemma Bb:H 15032386446 F 5:=Y (M':=11717376) (A':=F) [(17,14),(14,15),(15,33),(17,32),(14,31),(17,7),(15,3),(14,2),(7,1),(7,11),(7,9),(3,23),(2,20),(1,21)] (a3 (b6 m8)) k8
lemma Bc:H 13958644557 F 5:=Y (M':=11717376) (A':=F) [(17,14),(14,15),(15,33),(17,32),(14,30),(17,6),(15,3),(14,2),(6,0),(6,11),(6,9),(3,23),(2,20),(0,21)] (a5 (b6 m8)) k8
lemma mH:H 10649640 F 3:=Y (M':=11714560) (A':=F) [(15,23),(5,3),(5,14),(3,20)] (a3 (b4 m8)) h7
lemma x9:H 10915881 F 4:=b2 hX (G mH a1) jL
lemma Bd:H 11811160779 F 4:=Y (M':=10915881) (A':=F) [(21,15),(15,3),(3,33),(21,31),(15,30),(15,9),(15,7),(7,6),(9,18),(7,12),(6,0),(0,1),(3,23),(1,17),(0,5)] (a5 (b4 m8)) x9
lemma cX:H 7516192775 F 3:=Y (M':=11714560) (A':=F) [(21,23),(23,32),(21,31),(20,30),(2,1),(2,15),(1,17),(0,14)] (a3 (b7 m8)) h7
lemma cY:H 7516193216 F 3:=Y (M':=11714560) (A':=F) [(21,23),(23,32),(21,31),(20,30),(8,7),(8,15),(7,17),(6,14)] (a5 (b7 m8)) h7
lemma X2:H 16106128335 F 6:=b2 Xr (G Bb (G Bc (G Bd (G cX (G cY a1))))) aH
lemma X3:H 11995709451 F 5:=Y (M':=11714604) (A':=F) [(21,23),(3,5),(23,33),(21,31),(20,30),(5,27),(3,25),(2,24),(5,1),(3,15),(2,0),(1,17),(0,14)] (a3 (b5 m9)) g3
lemma X4:H 7633633287 F 5:=Y (M':=11714604) (A':=F) [(21,23),(3,5),(3,2),(23,32),(21,31),(20,30),(5,26),(2,25),(3,24),(5,1),(3,0),(2,15),(1,17),(0,14)] (a5 (b5 m9)) g3
lemma cZ:H 15267266560 F 3:=Y (M':=11714560) (A':=F) [(17,23),(15,20),(14,21),(23,33),(21,32),(20,31),(17,27),(15,26),(14,25)] (a3 (b6 m9)) h7
lemma dA:H 13958643725 F 3:=Y (M':=11714560) (A':=F) [(17,33),(14,32),(15,30),(17,3),(15,2),(14,0),(3,23),(2,20),(0,21)] (a5 (b6 m9)) h7
lemma dB:H 15032385550 F 3:=Y (M':=11714560) (A':=F) [(17,33),(14,32),(15,31),(17,3),(15,2),(14,1),(3,23),(2,20),(1,21)] (a3 (b4 m9)) h7
lemma X5:H 16357785615 F 6:=b2 Xs (G X3 (G X4 (G cZ (G dA (G dB a1))))) aI
lemma dC:H 698613801 F 5:=Y (M':=11717376) (A':=F) [(21,20),(23,15),(21,14),(20,29),(14,17),(17,27),(15,24),(14,18),(5,3),(3,0),(5,9),(3,8),(0,11)] (a5 (b4 m9)) k8
lemma dD:H 630456357 F 4:=Y (M':=11537196) (A':=F) [(5,2),(2,29),(2,21),(5,26),(3,24),(2,18),(5,11),(3,0),(2,8),(0,9)] (a3 (b7 m9)) x3
lemma z9:H 766771245 F 6:=b2 Xt (G dC (G dD a1)) aJ
lemma dE:H 14176748365 F 6:=Y (M':=766771245) (A':=F) [(5,29),(5,23),(29,33),(5,20),(23,32),(20,30),(20,9),(5,8),(9,0),(8,24),(5,18),(5,6),(2,27),(0,21)] (a5 (b7 m9)) z9
lemma X6:H 7633633728 F 5:=Y (M':=11714604) (A':=F) [(21,23),(23,32),(21,31),(20,30),(3,26),(5,25),(2,24),(5,15),(3,17),(2,14),(5,8),(3,7),(2,6)] (a3 (b5 n0)) g3
lemma D4:H 15267267456 F 5:=Y (M':=11717376) (A':=F) [(17,23),(15,20),(14,21),(23,33),(21,32),(20,31),(17,27),(15,26),(14,25),(7,11),(7,9)] (a5 (b5 n0)) k8
lemma dF:H 16357786575 F 8:=b2 Xu (G mG (G X2 (G X5 (G dE (G X6 (G D4 (G X3 (G Bb (G X4 a1))))))))) aK
lemma dG:H 49073541165 F 8:=Y (M':=16357786575) (A':=F) [(32,33),(31,35),(26,27),(25,29),(7,9),(9,17),(8,15),(7,14),(6,12),(2,3),(1,5)] (a3 (b6 n0)) dF
lemma dH:H 40349206848 F 5:=Y (M':=11714604) (A':=F) [(23,35),(21,32),(20,30),(5,29),(3,26),(2,24),(5,17),(3,15),(2,14),(5,11),(3,8),(2,6)] (a5 (b6 n0)) g3
lemma X7:H 39738149184 F 5:=Y (M':=11714604) (A':=F) [(20,21),(20,23),(23,2),(21,35),(20,3),(2,32),(3,30),(5,18),(5,14),(3,15),(2,17),(5,11),(3,8),(2,6)] (a3 (b4 n0)) g3
lemma dI:H 630458688 F 4:=Y (M':=11537196) (A':=F) [(5,3),(3,29),(3,21),(2,26),(2,9),(5,24),(3,18),(2,6)] (a5 (b4 n0)) x3
lemma D5:H 40358906176 (B 4093) 7:=b2 Xv (G (a4 4093 (a2 dH)) (G (a4 4093 (a2 X7)) (G (a4 4093 (a2 dI)) a1))) aL
lemma dJ:H 40358903845 (B 4094) 7:=Y (M':=40358906176) (A':=(B 4093)) [(5,11),(2,8),(0,6)] (a3 (b7 n0)) D5
lemma dK:H 47256174636 (B 4094) 6:=Y (M':=47256174636) (A':=(B 2045)) [(21,32),(3,35),(2,23)] (a5 (b7 n0)) k5
lemma dL:H 39738298405 F 6:=Y (M':=11980845) (A':=F) [(3,21),(3,15),(21,35),(15,32),(14,18),(3,30),(2,23),(0,17)] (a3 (b5 n1)) x8
lemma dM:H 14180155405 F 6:=Y (M':=766771245) (A':=F) [(5,29),(5,23),(29,33),(23,32),(20,24),(5,30),(2,27),(0,21)] (a5 (b5 n1)) z9
lemma Jf:N 49085337645 (B 4031) 10 []:=d7 Pk (G (a4 4031 (a2 A7)) (G mD a1)) Ho
lemma Jg:N 49085337645 (B 3582) 10 [1090785345]:=d7 Pl (G (d2 (a3 (b6 n1)) mE) (G (d2 (a5 (b6 n1)) Az) (G (d2 (a3 (b4 n1)) Ba) (G (d2 (a5 (b4 n1)) mF) a1)))) Hp
lemma Jh:N 49085337645 (B 4094) 10 [8726282760,1090785345]:=d7 Pm (G (a4 4094 (a2 dG)) (G dJ (G Az (G dK (G (a4 4094 (a2 dL)) (G Ba (G (a4 4094 (a2 x8)) (G (a4 4094 (a2 dM)) (G (a4 4094 (a2 z9)) a1))))))))) Hq
lemma Ji:N 49085337645 (B 4094) 10 [1090785345]:=e3 8726282760 (a3 (b7 n1)) Jg Jh
lemma Jj:N 49085337645 F 10 [63,1090785345]:=d7 Pn (G A7 a1) Hr
lemma Jk:N 49085337645 F 10 [1090785345]:=e3 63 (a5 (b7 n1)) Ji Jj
lemma Jl:N 49085337645 F 10 []:=e3 1090785345 (a3 (b5 n2)) Jf Jk
lemma e6:H 49085337645 F 10:=r5 Jl
lemma dN:H 21474837780 F 3:=Y (M':=11714560) (A':=F) [(15,34),(21,32),(15,10),(10,8),(15,4),(4,2),(10,17),(8,23),(4,14),(2,20)] (a5 (b5 n2)) h7
lemma x0:H 30064772892 (B 3069) 6:=b2 Xw (G (a4 3069 (a2 dN)) a1) aM
lemma dO:H 30064885760 F 3:=Y (M':=54080) (A':=F) [(15,12),(14,9),(15,8),(14,6),(12,34),(9,33),(8,32),(6,16)] (a3 (b6 n2)) s0
lemma X8:H 30064887552 (B 3069) 6:=b2 Xx (G (a4 3069 (a2 dO)) a1) aN
lemma dP:H 116508 (B 4093) 5:=Y (M':=54093) (A':=(B 4093)) [(12,16),(6,10),(0,4)] (a5 (b6 n2)) m0
lemma X9:H 30064887580 (B 3069) 8:=b2 Xy (G x0 (G X8 (G (d2 (a3 (b4 n2)) dP) a1))) aO
lemma dQ:H 47244823340 (B 2045) 8:=Y (M':=30064887580) (A':=(B 3069)) [(34,35),(16,17),(10,11),(4,5)] (a5 (b4 n2)) X9
lemma j6:H 65447116860 F 10:=Y (M':=49085337645) (A':=F) [(30,34),(24,28),(18,22),(12,16),(0,4)] (a3 (b7 n2)) e6
lemma dR:H 39738146853 (B 959) 8:=b2 Xz a1 aP
lemma Y0:H 39728447525 F 3:=Y (M':=11714560) (A':=F) [(23,35),(21,32),(20,30),(5,17),(2,15),(0,14)] (a5 (b7 n2)) h7
lemma Y1:H 40349204517 (B 2975) 6:=b2 Ya (G (a4 2975 (a2 Y0)) a1) aQ
lemma dS:H 44711448576 (B 2975) 6:=Y (M':=40349204517) (A':=(B 2975)) [(32,33),(26,27),(5,17),(2,15),(0,12)] (a3 (b5 n3)) Y1
lemma Y2:H 44722196480 (B 2975) 8:=b2 Yb (G dS (G (a4 2975 (a2 A6)) (G (a4 2975 (a2 x5)) a1))) aR
lemma dT:H 44722028585 (B 2991) 8:=Y (M':=44722196480) (A':=(B 2975)) [(29,33),(27,35),(24,30),(17,5),(15,3),(12,0),(5,21),(3,23),(0,18)] (a5 (b5 n3)) Y2
lemma dU:H 13958644557 (B 3007) 6:=Y (M':=15032386446) (A':=(B 3967)) [(30,31),(6,7),(0,1)] (a3 (b6 n3)) g5
lemma dV:H 14176748365 (B 3007) 7:=b2 Yc (G dU a1) aS
lemma Y3:H 14180155405 (B 3007) 7:=Y (M':=14176748365) (A':=(B 3007)) [(9,21),(8,20),(6,18)] (a5 (b6 n3)) dV
lemma dW:H 49073356845 F 6:=Y (M':=16357785615) (A':=F) [(31,35),(25,29),(1,5)] (a3 (b4 n3)) X5
lemma dX:H 40358903808 (B 2991) 7:=Y (M':=40358903808) (A':=(B 2975)) [(29,32),(26,35),(24,30),(20,23)] (a5 (b4 n3)) y2
lemma dY:H 49085153325 (B 2991) 10:=b2 Yd (G dT (G (d2 (a3 (b7 n3)) Y3) (G (a4 2991 (a2 dW)) (G (a4 2991 (a2 z9)) (G dX a1))))) aT
lemma dZ:H 44034330624 (B 3003) 6:=Y (M':=30064772892) (A':=(B 3069)) [(2,35),(32,30),(30,8),(2,3),(8,33),(8,9),(3,34),(2,10),(10,23),(9,21),(8,18),(4,17),(3,15),(2,12)] (a5 (b7 n3)) x0
lemma eA:H 39738298368 (B 3007) 5:=Y (M':=54093) (A':=(B 4093)) [(2,14),(14,3),(3,15),(2,9),(15,35),(14,12),(12,6),(9,32),(8,30),(6,23),(3,20),(2,18),(0,17)] (a3 (b5 n4)) m0
lemma eB:H 48330362880 (B 3003) 9:=b2 Ye (G A8 (G dZ (G (d2 (a5 (b5 n4)) eA) a1))) aU
lemma Y4:H 13962104845 (B 3007) 8:=Y (M':=15032443790) (A':=(B 3967)) [(30,31),(9,8),(8,7),(7,21),(7,13),(9,20),(8,18),(7,12),(0,1)] (a3 (b6 n4)) r3
lemma eC:H 183040 F 3:=Y (M':=54080) (A':=F) [(12,17),(6,11)] (a5 (b6 n4)) s0
lemma Y5:H 11717376 (B 2045) 6:=b2 Yf (G (a4 2045 (a2 eC)) a1) aV
lemma Y6:H 698613801 (B 3006) 6:=Y (M':=11717376) (A':=(B 2045)) [(21,20),(23,15),(21,14),(20,29),(14,17),(17,27),(15,24),(14,18),(5,3),(3,0),(5,9),(3,8),(0,11)] (a3 (b4 n4)) Y5
lemma Y7:H 44034162729 (B 3006) 6:=Y (M':=30064772892) (A':=(B 3069)) [(2,35),(32,30),(30,8),(2,3),(8,33),(8,9),(2,23),(9,21),(8,18),(4,5),(3,34),(2,0),(0,10)] (a5 (b4 n4)) x0
lemma eD:H 44711280681 F 5:=Y (M':=11714604) (A':=F) [(23,35),(21,33),(20,30),(5,29),(3,27),(2,24),(5,17),(3,15),(2,0),(0,14)] (a3 (b7 n4)) g3
lemma eE:H 44722028585 (B 3006) 8:=b2 Yg (G Y6 (G Y7 (G (a4 3006 (a2 eD)) a1))) aW
lemma D6:H 11995710155 (B 4093) 7:=b2 Yh (G x7 (G (a4 4093 (a2 Bd)) a1)) aX
lemma D7:H 11980845 (B 3007) 7:=Y (M':=11995710155) (A':=(B 4093)) [(23,21),(23,20),(20,18),(18,17),(17,15),(23,3),(21,33),(20,27),(18,9),(17,1),(15,31),(9,25),(9,14),(7,12),(5,0),(3,30),(1,24),(1,2),(0,6)] (a5 (b7 n4)) D6
lemma eF:H 3461133 (B 3007) 5:=Y (M':=11995710144) (A':=(B 4093)) [(20,15),(21,33),(20,27),(18,9),(15,31),(14,25),(12,7),(9,3),(7,2),(3,30),(2,24),(0,6)] (a3 (b5 l6)) x7
lemma D8:H 630456357 (B 3007) 5:=Y (M':=218157888) (A':=(B 4093)) [(14,29),(14,27),(15,23),(14,20),(9,18),(9,5),(8,2),(5,12),(2,24),(0,6)] (a5 (b5 l6)) x6
lemma eG:H 766955565 (B 3006) 9:=b2 Yi (G (d2 (a3 (b6 l6)) D7) (G Y6 (G (d2 (a5 (b6 l6)) eF) (G (d2 (a3 (b4 l6)) D8) a1)))) aY
lemma Y8:H 13958696973 (B 3007) 6:=Y (M':=15032386446) (A':=(B 3967)) [(32,33),(30,31),(8,9),(9,15),(8,14),(7,12),(2,3),(0,1)] (a5 (b4 l6)) g5
lemma Y9:H 40349204517 F 5:=Y (M':=11714604) (A':=F) [(3,2),(23,35),(21,32),(20,30),(5,29),(2,26),(3,24),(5,17),(3,0),(2,15),(0,14)] (a3 (b7 l6)) g3
lemma eH:H 40358903845 (B 3006) 7:=b2 Yj (G (a4 3006 (a2 E3)) (G (a4 3006 (a2 Y9)) (G (d2 (a3 (b4 l6)) D8) a1))) aZ
lemma D9:H 13962051597 (B 3007) 6:=Y (M':=15032386446) (A':=(B 3967)) [(30,31),(9,21),(8,20),(7,18),(0,1)] (a5 (b7 l6)) g5
lemma eI:H 13958696973 (B 2495) 8:=b2 Yk a1 bA
lemma eJ:H 13958696973 (B 2751) 8:=b2 Yl a1 bB
lemma eK:H 13962104832 (B 2999) 7:=Y (M':=13962104832) (A':=(B 3003)) [(32,33),(15,20),(14,21),(12,18)] (a3 (b5 n5)) A8
lemma Z0:H 44722028585 F 7:=Y (M':=48330178605) (A':=F) [(29,32),(2,20),(23,30),(20,27),(5,33),(2,24),(0,21)] (a5 (b5 n5)) A0
lemma eL:H 40358903808 (B 3007) 5:=Y (M':=56720621568) (A':=(B 3069)) [(30,34),(24,28),(18,22)] (a3 (b6 n5)) x4
lemma Z1:H 49085153325 (B 3007) 9:=b2 Ym (G Y3 (G (a4 3007 (a2 Z0)) (G D9 (G eL (G (a4 3007 (a2 Ar)) (G (a4 3007 (a2 E3)) (G D8 (G (a4 3007 (a2 Y9)) a1)))))))) bC
lemma eM:H 698613801 (B 2999) 6:=Y (M':=30064772892) (A':=(B 3069)) [(29,24),(29,32),(27,2),(24,8),(8,34),(2,4),(8,10),(10,23),(2,21),(8,18),(4,33),(4,5),(2,0),(0,9)] (a5 (b6 n5)) x0
lemma eN:H 40349356069 F 6:=Y (M':=11980845) (A':=F) [(15,3),(15,20),(3,2),(2,35),(21,32),(20,30),(14,29),(15,26),(14,18),(12,0),(0,17),(3,24),(2,23),(0,5)] (a3 (b4 n5)) x8
lemma eO:H 40358903845 F 6:=Y (M':=42540466176) (A':=F) [(26,35),(5,2),(23,24),(20,30),(5,25),(2,31),(0,19)] (a5 (b4 n5)) Ax
lemma Z2:H 40359055397 F 7:=b2 Yn (G eN (G eO a1)) bD
lemma eP:H 44034330624 (B 2999) 6:=Y (M':=11717376) (A':=(B 2045)) [(21,23),(23,8),(21,9),(20,35),(9,11),(8,14),(14,33),(8,17),(11,30),(9,18),(8,12)] (a3 (b7 n5)) Y5
lemma eQ:H 44722028585 (B 2975) 8:=Y (M':=44722196480) (A':=(B 2975)) [(5,17),(3,15),(0,12)] (a5 (b7 n5)) Y2
lemma eR:H 13962051597 (B 2975) 7:=b2 Yo (G (a4 2975 (a2 Bj)) a1) bE
lemma eS:H 44711280681 (B 2975) 6:=Y (M':=40349204517) (A':=(B 2975)) [(32,33),(26,27),(2,3)] (a3 (b5 n6)) Y1
lemma eT:H 49085153325 (B 2975) 10:=b2 Yp (G eQ (G eR (G y2 (G eS a1)))) bF
lemma Jm:N 49085337645 (B 959) 11 []:=d7 Po (G dR a1) Hs
lemma Jn:N 49085337645 (B 2991) 11 [34905131040]:=d7 Pp (G dY a1) Ht
lemma Jo:N 49085337645 (B 3003) 11 [1056964608,34905131040]:=d7 Pq (G eB a1) Hu
lemma Jp:N 49085337645 (B 3006) 11 [258048,1056964608,34905131040]:=d7 Pr (G (d2 (a5 (b5 n6)) Y4) (G eE (G eG (G (d2 (a3 (b6 n6)) Y8) (G eH (G (d2 (a5 (b6 n6)) D9) (G Y7 a1))))))) Hv
lemma Jq:N 49085337645 (B 2495) 11 [63,258048,1056964608,34905131040]:=d7 Ps (G eI a1) Hw
lemma Jr:N 49085337645 (B 2751) 11 [8726282760,63,258048,1056964608,34905131040]:=d7 Pt (G eJ a1) Hx
lemma Js:N 49085337645 (B 2999) 11 [4363141380,8726282760,63,258048,1056964608,34905131040]:=d7 Pu (G eK (G (d2 (a3 (b4 n6)) Z1) (G eM (G (a4 2999 (a2 Z2)) (G eP (G (d2 (a5 (b4 n6)) Ay) (G (d2 (a3 (b7 n6)) D7) a1))))))) Hy
lemma Jt:N 49085337645 (B 2975) 11 [16515072,4363141380,8726282760,63,258048,1056964608,34905131040]:=d7 Pv (G eT a1) Hz
lemma Ju:N 49085337645 (B 3007) 11 [67645734912,16515072,4363141380,8726282760,63,258048,1056964608,34905131040]:=d7 Pw (G Y4 (G (a4 3007 (a2 A7)) (G Z1 (G Y8 (G (a4 3007 (a2 Z0)) (G D7 (G (a4 3007 (a2 Z2)) (G D9 (G (a4 3007 (a2 E4)) a1))))))))) Ia
lemma Jv:N 49085337645 (B 3007) 11 [16515072,4363141380,8726282760,63,258048,1056964608,34905131040]:=e3 67645734912 (a5 (b7 n6)) Jt Ju
lemma Fi:N 49085337645 (B 3007) 11 [4363141380,8726282760,63,258048,1056964608,34905131040]:=e3 16515072 (a3 (b5 n7)) Js Jv
lemma Fj:N 49085337645 (B 3007) 11 [8726282760,63,258048,1056964608,34905131040]:=e3 4363141380 (a5 (b5 n7)) Jr Fi
lemma Fk:N 49085337645 (B 3007) 11 [63,258048,1056964608,34905131040]:=e3 8726282760 (a3 (b6 n7)) Jq Fj
lemma Fl:N 49085337645 (B 3007) 11 [258048,1056964608,34905131040]:=e3 63 (a5 (b6 n7)) Jp Fk
lemma Fm:N 49085337645 (B 3007) 11 [1056964608,34905131040]:=e3 258048 (a3 (b4 n7)) Jo Fl
lemma Fn:N 49085337645 (B 3007) 11 [34905131040]:=e3 1056964608 (a5 (b4 n7)) Jn Fm
lemma Fo:N 49085337645 (B 3007) 11 []:=e3 34905131040 (a3 (b7 n7)) Jm Fn
lemma Z3:H 49085337645 (B 3007) 11:=r5 Fo
lemma E0:H 65447116860 (B 3007) 11:=Y (M':=49085337645) (A':=(B 3007)) [(30,34),(24,28),(18,22),(12,16),(0,4)] (a5 (b7 n7)) Z3
lemma E1:H 51266908207 (B 3007) 12:=b2 Yq (G Z3 a1) bG
lemma eU:H 26843649600 F 4:=Y (M':=10915881) (A':=F) [(15,34),(21,33),(3,30),(16,17),(15,23),(5,12),(3,18),(5,10),(3,9),(0,6)] (a3 (b5 n8)) x9
lemma eV:H 22548579648 F 3:=Y (M':=11714560) (A':=F) [(23,34),(21,32),(20,30),(10,17),(8,15),(6,14)] (a5 (b5 n8)) h7
lemma eW:H 31138633536 (B 3069) 7:=b2 Yr (G X8 (G (a4 3069 (a2 eU)) (G (a4 3069 (a2 eV)) a1))) bH
lemma eX:H 31138633565 (B 3005) 9:=b2 Ys (G (d2 (a3 (b6 n8)) eW) (G (d2 (a5 (b6 n8)) x0) (G (d2 (a3 (b4 n8)) m0) a1))) bI
lemma eY:H 67628687422 (B 3007) 12:=Y (M':=51266908207) (A':=(B 3007)) [(30,34),(24,28),(18,22),(12,16),(0,4)] (a5 (b4 n8)) E1
lemma eZ:H 39738146853 (B 2975) 6:=b2 Yt (G (a4 2975 (a2 Y0)) a1) bJ
lemma fA:H 7633633728 (B 3837) 6:=Y (M':=39738146853) (A':=(B 2975)) [(31,2),(2,35),(20,5),(2,23),(23,26),(20,25),(2,24),(5,30),(2,0),(0,18),(5,8),(2,7),(0,6)] (a3 (b7 n8)) eZ
lemma Z4:H 14176748352 (B 4093) 5:=Y (M':=218157888) (A':=(B 4093)) [(12,15),(24,27),(15,33),(14,32),(12,30),(6,9)] (a5 (b7 n8)) x6
lemma fB:H 16357786560 (B 3837) 8:=b2 Yu (G fA (G (d2 (a3 (b5 n9)) Z4) (G (a4 3837 (a2 D4)) a1))) bK
lemma fC:H 13958697792 (B 4029) 7:=Y (M':=13962104832) (A':=(B 3003)) [(32,33),(8,20),(9,21),(6,18),(9,14),(8,15),(6,12)] (a5 (b5 n9)) A8
lemma fD:H 11995755200 (B 4093) 7:=Y (M':=11995710155) (A':=(B 4093)) [(3,15),(1,13),(0,12)] (a3 (b6 n9)) D6
lemma fE:H 234939264 (B 4093) 5:=Y (M':=54093) (A':=(B 4093)) [(3,2),(3,0),(2,12),(12,27),(0,6),(6,26),(3,25),(2,13),(0,7)] (a5 (b6 n9)) m0
lemma fF:H 16106128320 F 4:=Y (M':=11980800) (A':=F) [(18,23),(18,20),(23,33),(21,32),(20,31),(18,30),(9,7),(9,6),(9,12),(8,15),(7,17),(6,14)] (a3 (b4 n9)) E6
lemma fG:H 11811205824 F 4:=Y (M':=10915881) (A':=F) [(21,15),(15,33),(21,31),(3,30),(15,23),(13,17),(3,5),(5,18),(3,12),(5,9),(3,7),(0,6)] (a5 (b4 n9)) x9
lemma fH:H 7516221888 F 4:=Y (M':=10915881) (A':=F) [(21,15),(15,32),(21,31),(3,30),(3,14),(15,13),(14,18),(13,12),(12,0),(0,23),(3,17),(0,5),(5,8),(3,7),(0,6)] (a3 (b7 n9)) x9
lemma fI:H 16106189760 (B 4093) 6:=b2 Yv (G (a4 4093 (a2 x2)) (G (a4 4093 (a2 E5)) (G (a4 4093 (a2 fF)) (G (a4 4093 (a2 fG)) (G (a4 4093 (a2 fH)) a1))))) bL
lemma Jw:N 16357848000 (B 3837) 9 []:=d7 Px (G fB a1) Ib
lemma Jx:N 16357848000 (B 4029) 9 [4363141380]:=d7 Py (G fC a1) Ic
lemma Jy:N 16357848000 (B 4093) 9 [1090785345,4363141380]:=d7 Pz (G fD (G fE (G (a4 4093 (a2 E5)) (G (a4 4093 (a2 D4)) (G x7 (G fI (G x6 (G Z4 (G (a4 4093 (a2 x2)) (G (a4 4093 (a2 X6)) a1)))))))))) Id
lemma Jz:N 16357848000 (B 4093) 9 [4363141380]:=e3 1090785345 (a5 (b7 n9)) Jx Jy
lemma Ka:N 16357848000 (B 4093) 9 []:=e3 4363141380 (a3 (b5 o1)) Jw Jz
lemma x1:H 16357848000 (B 4093) 9:=r5 Ka
lemma fJ:H 15267323904 (B 3967) 6:=Y (M':=15032386446) (A':=(B 3967)) [(32,33),(3,8),(2,9),(1,7),(9,27),(8,26),(7,25),(3,15),(2,14),(1,13)] (a5 (b5 o1)) g5
lemma fK:H 42540466176 (B 3967) 7:=Y (M':=40358906176) (A':=(B 4093)) [(26,35),(8,11),(23,24),(20,30),(11,31),(8,25),(6,19)] (a3 (b6 o1)) D5
lemma Z5:H 15270936576 (B 3967) 6:=Y (M':=15032386446) (A':=(B 3967)) [(3,9),(2,8),(1,7),(9,27),(8,26),(7,25),(3,21),(2,20),(1,19)] (a5 (b6 o1)) g5
lemma fL:H 783998976 (B 3967) 7:=Y (M':=11995710155) (A':=(B 4093)) [(29,26),(29,23),(29,0),(0,30),(26,24),(24,21),(23,3),(21,33),(0,27),(0,9),(6,1),(3,31),(1,25),(0,7),(9,20),(7,19),(6,17),(3,15),(1,14),(0,13)] (a3 (b4 o1)) D6
lemma fM:H 3461952 F 4:=Y (M':=10915881) (A':=F) [(20,15),(17,14),(15,23),(14,21),(12,18),(5,9),(3,8),(0,6)] (a5 (b4 o1)) x9
lemma fN:H 11983680 F 6:=b2 Yw (G k8 (G fM a1)) bM
lemma fO:H 44034165353 F 6:=Y (M':=11983680) (A':=F) [(14,17),(20,35),(17,33),(8,30),(14,5),(8,3),(11,18),(8,12),(8,0),(5,21),(3,15),(0,9)] (a3 (b7 o1)) fN
lemma fP:H 48330181440 F 6:=Y (M':=11980845) (A':=F) [(20,18),(18,21),(20,23),(23,2),(21,0),(20,3),(18,5),(0,35),(2,33),(5,32),(3,30),(5,14),(3,12),(2,15),(0,17),(5,11),(3,9),(2,8),(0,6)] (a5 (b7 o1)) x8
lemma fQ:H 48318385005 F 6:=Y (M':=16106128335) (A':=F) [(31,35),(7,11),(1,5)] (a3 (b5 o3)) X2
lemma fR:H 47244643116 F 5:=Y (M':=11717376) (A':=F) [(15,35),(17,33),(14,32),(17,5),(15,3),(14,2),(9,11),(5,21),(3,23),(2,20)] (a5 (b5 o3)) k8
lemma Z6:H 48330181485 F 8:=b2 Yx (G A0 (G fO (G fP (G fQ (G X7 (G Bc (G fR a1))))))) bN
lemma fS:H 46903767040 F 8:=Y (M':=48330181485) (A':=F) [(32,31),(31,8),(8,20),(20,5),(2,35),(2,11),(8,23),(23,3),(5,33),(20,29),(2,9),(5,21),(5,0),(3,30),(2,6),(0,18),(11,27),(9,25),(8,24),(6,19),(5,17),(3,15),(2,13),(0,12)] (a3 (b6 o3)) Z6
lemma fT:H 15036055566 (B 3967) 6:=Y (M':=15032386446) (A':=(B 3967)) [(9,21),(8,20),(7,19)] (a5 (b6 o3)) g5
lemma fU:H 58902183936 (B 3967) 7:=Y (M':=40358906176) (A':=(B 4093)) [(20,34),(8,23),(26,35),(23,31),(23,24),(8,18),(20,30),(18,28),(11,25),(8,22),(6,19)] (a3 (b4 o3)) D5
lemma fV:H 234939264 (B 3967) 5:=Y (M':=11995710144) (A':=(B 4093)) [(26,14),(15,24),(26,30),(24,6),(24,13),(15,27),(14,33),(13,9),(9,25),(6,31),(6,8)] (a5 (b4 o3)) x7
lemma fW:H 251720640 (B 3967) 7:=b2 Yy (G fV a1) bO
lemma fX:H 255651840 (B 3967) 7:=Y (M':=251720640) (A':=(B 3967)) [(26,27),(15,8),(14,9),(13,7),(12,6),(9,21),(8,20),(7,19),(6,18)] (a3 (b7 o3)) fW
lemma fY:H 63265308730 F 8:=Y (M':=48330181485) (A':=F) [(2,20),(2,32),(32,34),(2,8),(2,31),(20,5),(2,23),(5,35),(5,11),(23,3),(8,21),(21,33),(20,29),(5,9),(2,28),(11,27),(9,25),(8,22),(5,19),(5,0),(2,18),(3,30),(2,4),(0,6),(0,1)] (a5 (b7 o3)) Z6
lemma Tm:N 68719476735 (B 2015) 13 (B 2015):=b3 Nf (G (a4 2015 (a2 e6)) a1) Qq
lemma Tn:N 68719476735 (B 2031) 13 (B 2031):=b3 Ng (G (a4 2031 (a2 A7)) a1) Qr
lemma To:N 68719476735 (B 2039) 13 (B 2039):=b3 Nh (G (a4 2039 (a2 e6)) a1) Qs
lemma Tp:N 68719476735 (B 2043) 13 (B 2043):=b3 Ni (G (a4 2043 (a2 e6)) a1) Qt
lemma Tq:N 68719476735 (B 2045) 13 (B 2045):=b3 Nj (G dQ a1) Qu
lemma Tr:N 68719476735 (B 2046) 13 (B 2046):=b3 Nk (G (a4 2046 (a2 e6)) a1) Qv
lemma Ts:N 68719476735 (B 2047) 13 (B 2047):=b3 Nl (G (a4 2047 (a2 j6)) a1) Qw
lemma Tt:N 68719476735 (B 2975) 13 (B 2975):=b3 Nm (G (d2 (a3 (b5 o5)) E0) a1) Qx
lemma Tu:N 68719476735 (B 2991) 13 (B 2991):=b3 Nn (G (d2 (a5 (b5 o5)) E0) a1) Qy
lemma Tv:N 68719476735 (B 2999) 13 (B 2999):=b3 No (G (d2 (a3 (b6 o5)) E1) a1) Qz
lemma Tw:N 68719476735 (B 3003) 13 (B 3003):=b3 Np (G (d2 (a5 (b6 o5)) E0) a1) Ra
lemma Tx:N 68719476735 (B 3005) 13 (B 3005):=b3 Nq (G eX a1) Rb
lemma Ty:N 68719476735 (B 3006) 13 (B 3006):=b3 Nr (G (d2 (a3 (b4 o5)) eY) a1) Rc
lemma Tz:N 68719476735 (B 3007) 13 (B 3007):=b3 Ns (G E1 a1) Rd
lemma Ua:N 68719476735 (B 3039) 13 (B 3039):=b3 Nt (G (a4 3039 (a2 j6)) a1) Re
lemma Ub:N 68719476735 (B 3055) 13 (B 3055):=b3 Nu (G (a4 3055 (a2 j6)) a1) Rf
lemma Uc:N 68719476735 (B 3063) 13 (B 3063):=b3 Nv (G (a4 3063 (a2 j6)) a1) Rg
lemma Ud:N 68719476735 (B 3067) 13 (B 3067):=b3 Nw (G (a4 3067 (a2 j6)) a1) Rh
lemma Ue:N 68719476735 (B 3069) 13 (B 3069):=b3 Nx (G X9 a1) Ri
lemma Uf:N 68719476735 (B 3070) 13 (B 3070):=b3 Ny (G (a4 3070 (a2 j6)) a1) Rj
lemma Ug:N 68719476735 (B 3071) 13 (B 3071):=b3 Nz (G (a4 3071 (a2 j6)) a1) Rk
lemma Uh:N 68719476735 (B 3551) 13 (B 3551):=b3 Oa (G (a4 3551 (a2 e6)) a1) Rl
lemma Ui:N 68719476735 (B 3567) 13 (B 3567):=b3 Ob (G (a4 3567 (a2 j6)) a1) Rm
lemma Uj:N 68719476735 (B 3575) 13 (B 3575):=b3 Oc (G (a4 3575 (a2 e6)) a1) Rn
lemma Uk:N 68719476735 (B 3579) 13 (B 3579):=b3 Od (G (a4 3579 (a2 e6)) a1) Ro
lemma Ul:N 68719476735 (B 3581) 13 (B 3581):=b3 Oe (G (d2 (a5 (b4 o5)) x1) a1) Rp
lemma Um:N 68719476735 (B 3582) 13 (B 3582):=b3 Of (G (a4 3582 (a2 j6)) a1) Rq
lemma Un:N 68719476735 (B 3583) 13 (B 3583):=b3 Og (G (a4 3583 (a2 e6)) a1) Rr
lemma Uo:N 68719476735 (B 3807) 13 (B 3807):=b3 Oh (G (a4 3807 (a2 e6)) a1) Rs
lemma Up:N 68719476735 (B 3823) 13 (B 3823):=b3 Oi (G (a4 3823 (a2 j6)) a1) Rt
lemma Uq:N 68719476735 (B 3831) 13 (B 3831):=b3 Oj (G (a4 3831 (a2 e6)) a1) Ru
lemma Ur:N 68719476735 (B 3835) 13 (B 3835):=b3 Ok (G (a4 3835 (a2 e6)) a1) Rv
lemma Us:N 68719476735 (B 3837) 13 (B 3837):=b3 Ol (G (d2 (a3 (b7 o5)) x1) a1) Rw
lemma Ut:N 68719476735 (B 3838) 13 (B 3838):=b3 Om (G (a4 3838 (a2 j6)) a1) Rx
lemma Uu:N 68719476735 (B 3839) 13 (B 3839):=b3 On (G (a4 3839 (a2 e6)) a1) Ry
lemma Uv:N 68719476735 (B 3935) 13 (B 3935):=b3 Oo (G (d2 (a5 (b7 o5)) r3) a1) Rz
lemma Uw:N 68719476735 (B 3951) 13 (B 3951):=b3 Op (G (d2 (a3 (b5 o7)) fJ) (G (d2 (a5 (b5 o7)) fK) (G (d2 (a3 (b6 o7)) Z5) (G (d2 (a5 (b6 o7)) fL) (G (a4 3951 (a2 fS)) a1))))) Sa
lemma Ux:N 68719476735 (B 3959) 13 (B 3959):=b3 Oq (G (d2 (a3 (b4 o7)) Z5) (G (d2 (a5 (b4 o7)) fT) (G (d2 (a3 (b7 o7)) fU) (G (d2 (a5 (b7 o7)) fX) (G (a4 3959 (a2 fY)) a1))))) Sb
lemma Uy:N 68719476735 (B 3963) 13 (B 3963):=b3 Os (G (d2 (b5 z3) r3) a1) Sc
lemma Uz:N 68719476735 (B 3965) 13 (B 3965):=b3 Ot (G (d2 (b6 z3) x1) a1) Sd
lemma Va:N 68719476735 (B 3966) 13 (B 3966):=b3 Ou (G (d2 (b4 z3) r3) a1) Se
lemma Vb:N 68719476735 (B 3967) 13 (B 3967):=b3 Ov (G r3 a1) Sf
lemma Vc:N 68719476735 (B 3999) 13 (B 3999):=b3 Ow (G (a4 3999 (a2 e6)) a1) Sg
lemma Vd:N 68719476735 (B 4015) 13 (B 4015):=b3 Ox (G (a4 4015 (a2 e6)) a1) Sh
lemma Ve:N 68719476735 (B 4023) 13 (B 4023):=b3 Oy (G (a4 4023 (a2 e6)) a1) Si
lemma Vf:N 68719476735 (B 4027) 13 (B 4027):=b3 Oz (G (a4 4027 (a2 e6)) a1) Sj
lemma Vg:N 68719476735 (B 4029) 13 (B 4029):=b3 Pa (G (d2 (b7 z3) x1) a1) Sk
lemma Vh:N 68719476735 (B 4030) 13 (B 4030):=b3 Pb (G (a4 4030 (a2 e6)) a1) Sl
lemma Vi:N 68719476735 (B 4031) 13 (B 4031):=b3 Pc (G (a4 4031 (a2 e6)) a1) Sm
lemma Vj:N 68719476735 (B 4063) 13 (B 4063):=b3 Pd (G (a4 4063 (a2 e6)) a1) Sn
lemma Vk:N 68719476735 (B 4079) 13 (B 4079):=b3 Pe (G (a4 4079 (a2 j6)) a1) So
lemma Vl:N 68719476735 (B 4087) 13 (B 4087):=b3 Pf (G (a4 4087 (a2 e6)) a1) Sp
lemma Vm:N 68719476735 (B 4091) 13 (B 4091):=b3 Pg (G (a4 4091 (a2 e6)) a1) Sq
lemma Vn:N 68719476735 (B 4093) 13 (B 4093):=b3 Ph (G x1 a1) Sr
lemma Vo:N 68719476735 (B 4094) 13 (B 4094):=b3 Pi (G (a4 4094 (a2 e6)) a1) Ss
lemma Vp:N 68719476735 (B 4095) 13 (B 4095):=b3 Pj (G e6 a1) Su
abbrev I5:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,2975,2991,2999,3003,3005,3006,3007,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev Eo:List E:=T 68719476735 13462634227 [] F
abbrev Eh:List (List E):=Eo.sublists.filter (fun l=>c7 68719476735 [] l&&V 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dk:Eh.all (fun l=>I5.any (fun m=>l.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cv:F.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=by decide +kernel
theorem Ce {m:ℕ} (h:N 68719476735 (B m) 13 (B m)) (zs:List ℕ)
  (hk:zs.length<=13) :
  ¬g4 (a9 68719476735) (d1 68719476735) 13462634227 true 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp Cv x (H0 F m x hx)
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
theorem Dr
  (every:∀ m ∈ I5,N 68719476735 (B m) 13 (B m)):y6 68719476735 13:=by
 apply a2
 apply r5
 have chk:Z 68719476735 13462634227 55256842508 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 []=true:=by decide +kernel
 apply Cz (B6 (A:=F) chk) a1
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Dk l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Ce (every m hm) zs hz hp
lemma Dm:y6 68719476735 13:=Dr (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tm (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tn (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) To (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tp (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tq (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tr (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Ts (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tt (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tu (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tv (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tw (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tx (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Ty (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Tz (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Ua (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Ub (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Uc (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Ud (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Ue (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Uf (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Ug (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Uh (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Ui (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Uj (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Uk (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Ul (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Um (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Un (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Uo (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Up (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Uq (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Ur (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Us (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Ut (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Uu (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Uv (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Uw (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Ux (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Uy (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Uz (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Va (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Vb (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Vc (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Vd (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Ve (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Vf (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Vg (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Vh (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Vi (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Vj (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Vk (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Vl (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Vm (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Vn (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Vo (G (P:=fun m:ℕ=>N 68719476735 (B m) 13 (B m)) Vp a1))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,C9 g)
  (hnc:PEqualNP.NotBracket.notCount C<=1) (hs:C.size<=13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(13462634227:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,d9 d3 (E2 d3) (c1 l8 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Ev i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:c1 l8 i=0
      . exact Or.inl hx0
      . by_cases hx1:c1 l8 i=d3
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Do M5 (Nat.le_of_not_lt h))
 have hfin:c1 (w7 C.gates l8) C.output=e4:=by
  rw [← Eu,c1,Ef,List.map_map]
  congr 1;unfold l8;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hnc':(C.gates.filter i1).length<=(if true then 1 else 0):=by
  rw [← Bv C]
  exact hnc
 have hb:=G8 (Eg C.gates hF B5.1 B5.2.1 true 12 l8 (E2 d3) hnc' M5 Qo hinv C.output hfin) hs
 rw [← B5.2.2] at hb
 exact Dm hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Wi (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hnc:PEqualNP.NotBracket.notCount C<=1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (13462634227:ℕ).testBit (6*u.val+v.val)) C):14<=C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125005__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hnc (by omega) hr
def D1:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[2,11]⟩,⟨.or,[5,7]⟩,⟨.or,[3,9]⟩,⟨.or,[4,8]⟩,⟨.and,[12,15]⟩,⟨.or,[14,15]⟩,⟨.or,[0,12]⟩,⟨.and,[13,17]⟩,⟨.or,[5,15]⟩,⟨.and,[14,18]⟩,⟨.or,[20,21]⟩,⟨.not,[22]⟩,⟨.or,[19,23]⟩,⟨.or,[16,24]⟩],25⟩
theorem Wa:PEqualNP.MetaComplexity.FanInTwo D1:=by
 intro g hg
 simp only [D1,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125005__k14_aux
open PEqualNP.Outside.V_meta_125005__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125005__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13462634227 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13462634227 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨D1, Wa, ?_, ?_, ?_, ?_⟩, fun C hb hrb hnc hr => Wi C hb hrb hnc hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
