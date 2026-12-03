import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_124840__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def Rf (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def Fw (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Rf bop uop A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i7:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',Fw bop uop s z s'/\i7 zs s'
variable {bop uop goal}
theorem k4 {zs:List α} {s:Finset α} (h:i7 bop uop goal zs s) :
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
  {zs:List α} {s:Finset α} (h:i7 bop uop goal zs s):∃ w ∈ s,D w:=by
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
theorem B2 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i7 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=k4 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
lemma Cr (pfx:List ℕ) {xs ys:List ℕ} (h:u6 xs ys) :
  u6 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Ds:∀ (t:ℕ) (P:List ℕ->Prop),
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
theorem j8 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem a1 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Et {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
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
lemma e5 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma d6 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma u8 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem g9 {α:Type} (f t:α) (c:Bool) :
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
lemma g5 (x:ℕ):a7 x 0=x % 64:=by rw [y7];simp
lemma g4 (x l:ℕ):a7 x (l+1)=a7 (x/64) l:=by
 rw [y7,y7,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma m0 (x y l:ℕ):a7 (x&&&y) l=a7 x l&&&a7 y l:=by
 unfold a7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma w2 (x y l:ℕ):a7 (x|||y) l=a7 x l|||a7 y l:=by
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
  have h0:x % 64+y % 64 < 64:=by simpa [g5] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a7 (x/64) l+a7 (y/64) l < 64:=fun l hl=>by
   simpa [g4] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [g5,g5,g5,hmod]
    | succ l=>rw [g4,g4,g4,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma g3:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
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
  have h0:y % 64<=x % 64:=by simpa [g5] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a7 (y/64) l<=a7 (x/64) l:=fun l hl=>by
   simpa [g4] using hle (l+1) (Nat.succ_lt_succ hl)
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
     have hhd:b % 64<=a % 64:=by simpa [g5] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [g4] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [g5,g5,g5,hmod]
  | succ l=>rw [g4,g4,g4,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def f9:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f9 L
def j5 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j5 K rest
lemma t5:∀ (L x:ℕ),x < 64^L ->
  (x&&&f9 L=f9 L<->∀ l < L,32<=a7 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [f9]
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
  unfold f9
  have hm:(32+64*f9 L) % 64=32:=by omega
  have hd:(32+64*f9 L)/64=f9 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [g5];exact h0
    | succ l=>rw [g4];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [g5] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [g4] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma F4 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (hLb:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  j5 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a7 (j5 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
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
    | zero=>rw [g5];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [g4]
     have hdiv:((32+K - p.2)+64*j5 K rest)/64=j5 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma v4 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma C3 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma B9 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Du {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Df {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Dl {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Dv {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Dx {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma q7 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def b2 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d0 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d7 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma z3 (M a b:ℕ):b2 M a b=b2 M b a:=by
 simp [b2,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma g6 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma h7 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma w1 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma m1 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma F7 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:d7 M' av (a&&&M')) (hb:d7 M' av (b&&&M'))
  (hz:z ∈ b2 M a b) :
  d7 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ b2 M' a' b'):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [g6] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,g6];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [h7] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,m1 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,m1 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma F8 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:d7 M' av (a&&&M')) (hz:z ∈ d0 M a) :
  d7 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d0 M' a'):=by
 simp only [d0,Finset.mem_filter,Finset.mem_singleton] at hz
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
def c6 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma i2 (M' w:ℕ):c6 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold c6;simp
end MaskOps
section Encoding
def l4:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*l4 l
theorem B7 (l:List Bool) (i:ℕ):(l4 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [l4]
 | cons b l ih =>
  cases i with
  | zero=>simp only [l4,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [l4];cases b
   . simp
   . simp;omega
def f1 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=l4 (pairs.map fun pq=>w.testBit pq.1)
def f3 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=l4 (pairs.map fun pq=>w.testBit pq.2)
lemma G4 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma i4 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (f1 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [f1,B7,G4]
lemma i3 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (f3 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [f3,B7,G4]
lemma Fx (pairs:List (ℕ×ℕ)) (a b:ℕ):f1 pairs (a&&&b)=f1 pairs a&&&f1 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i4,i4,i4]
 split_ifs <;> simp
lemma Gy (pairs:List (ℕ×ℕ)) (a b:ℕ):f1 pairs (a|||b)=f1 pairs a|||f1 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i4,i4,i4]
 split_ifs <;> simp
lemma Fh (pairs:List (ℕ×ℕ)) (a b:ℕ):f3 pairs (a&&&b)=f3 pairs a&&&f3 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i3,i3,i3]
 split_ifs <;> simp
lemma Gv (pairs:List (ℕ×ℕ)) (a b:ℕ):f3 pairs (a|||b)=f3 pairs a|||f3 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i3,i3,i3]
 split_ifs <;> simp
lemma Fy {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  f1 pairs (M^^^a)=(2^pairs.length - 1)^^^f1 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i4,i4]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Fi {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  f3 pairs (M^^^a)=(2^pairs.length - 1)^^^f3 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i3,i3]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def j6 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
lemma G7 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ j6 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 simp only [j6,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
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
structure l6 where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
section FastEval
def d2 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def y0 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem k0 (n:ℕ) (f:ℕ->Bool):d2 n f=f n:=by cases n <;> rfl
theorem Re {α:Type} (n:ℕ) (f:ℕ->α):y0 n f=f n:=by cases n <;> rfl
def c4 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem e9 (x y:Bool):c4 x y=(x||y):=by cases x <;> rfl
def q3 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def r6 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Ga (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):q3 ls a b s=true:=by
 unfold q3;simp only [g9]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Fa (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):r6 ls a s=true:=by
 unfold r6;simp only [g9]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def c9 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a9 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (c9 d w) ih) ws
theorem q9 (d:Bool):a9 d []=0:=rfl
theorem h8 (d:Bool) (w:E) (ws:List E):a9 d (w::ws)=(c9 d w)|||a9 d ws:=rfl
theorem H1 (d:Bool) (l1 l2:List E):a9 d (l1++l2)=a9 d l1|||a9 d l2:=by
 induction l1 with
 | nil=>simp [q9]
 | cons x xs ih=>simp [h8,ih,Nat.or_assoc]
theorem y5 (d:Bool) (ws:List E) (r:ℕ) :
  (a9 d ws).testBit r=ws.any (fun w=>(c9 d w).testBit r):=by
 induction ws with
 | nil=>simp [q9]
 | cons w ws ih=>simp [h8,ih]
def t8 (m60:ℕ) (ws:List E):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun b8 sA=>Nat.beq (Nat.lor b8 sA) m60)
  (fun w tl ih =>
   y0 (Nat.land w.hi w.s1) (fun wA =>
   y0 (a9 true tl) (fun suf =>
   fun b8 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (d2 (Nat.lor b8 w.s0) (fun r1 =>
      d2 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (c4
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih b8 s1) (Nat.beq (Nat.lor (Nat.lor b8 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih b8 s1) (Nat.beq (Nat.lor (Nat.lor b8 s1) suf) m60))
        (Nat.beq r1 b8))))
     true (Nat.beq (Nat.lor b8 sA) m60))))
  ws
def u0 (m60:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool) (t8 m60 ws 0 0) true (Nat.beq (a9 false ws) m60)
def D1 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Gz (z:ℕ) (ws:List E):D1 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (D1 z xs) true (Nat.beq z x.tt)=_
  rw [g9,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def i9 (cell z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (D1 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem G5 {cell z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map E.tt) :
  i9 cell z ws=true:=by
 unfold i9;simp only [g9,Gz]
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
def x1 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem K3 (xs:List E):∀ acc k,x1 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change x1 xs (x::acc) k=_;rw [ih];simp
def g2 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem H5 (target:ℕ) (ws:List E):g2 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [g2];rfl
  | cons _ _=>simp [g2]
def j7 (target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c4 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c4 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def r3 (cell target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c4 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (d2 (Nat.land a.tt b.tt) fun ab =>
     d2 (Nat.lor a.tt b.tt) fun aob =>
      c4 (Nat.beq a.tt target)
      (c4 (Nat.beq b.tt target)
      (c4 (Nat.beq ab target)
      (c4 (Nat.beq aob target)
      (c4 (Nat.beq ab ngoal)
      (c4 (Nat.beq aob ngoal)
       (d2 (Nat.xor cell a.tt) fun na =>
       d2 (Nat.xor cell b.tt) fun nb =>
        c4 (Nat.beq (Nat.land na b.tt) target)
        (c4 (Nat.beq (Nat.lor na b.tt) target)
        (c4 (Nat.beq (Nat.land a.tt nb) target)
           (Nat.beq (Nat.lor a.tt nb) target))))))))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d2 (Nat.land a.tt b.tt) fun ab =>
      d2 (Nat.lor a.tt b.tt) fun aob =>
       c4 (Nat.beq a.tt target)
       (c4 (Nat.beq b.tt target)
       (c4 (Nat.beq c.tt target)
       (c4 (Nat.beq (Nat.land ab c.tt) target)
       (c4 (Nat.beq (Nat.lor aob c.tt) target)
       (c4 (Nat.beq (Nat.lor ab c.tt) target)
       (c4 (Nat.beq (Nat.land aob c.tt) target)
       (c4 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (c4 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (c4 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def v2 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem K1 (ws:List E):v2 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change v2 _+1=_+1;rw [ih]
def u5 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls z:ℕ) (c:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (u0 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (a9 false c) m60))
  chkT
def S4 (m60 guard:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 (d2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
  d2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
  d2 (Nat.xor zlo zhi) fun zs1 =>
  d2 (Nat.land zlo zs1) fun zs0 =>
  d2 (Nat.lor (Nat.lor pmCut (a9 d post)) (Bool.rec (motive:=fun _=>ℕ) zs0 zs1 d)) fun baseZ =>
  x1 mid post fun m=>x1 pre m fun r =>
   c4
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (u5 m60 false (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
      (Nat.beq baseZ m60))
     (Nat.ble (Nat.sub sz 1) maxNext))
   (c4
    (Bool.rec (motive:=fun _=>Bool) false
     (d2 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (u5 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
        (Nat.beq (Nat.lor baseZ sa) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble sz maxNext))
   (c4
    (Bool.rec (motive:=fun _=>Bool) false
     (d2 (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (u5 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
        (Nat.beq (Nat.lor baseZ sb) m60))
       (Nat.beq (Nat.land pzb guard) guard))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (d2 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
      Bool.rec (motive:=fun _=>Bool) false
       (u5 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
       (Nat.beq (Nat.land pzab guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))))
def S5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 d2 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 d2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 d2 (Nat.lor x y) fun zc =>
 d2 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (S4 m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
    (i9 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def u9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 d2 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (S5 cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
   (q3 ls a.tt b.tt tt)
def z5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (sa:ℕ) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   d2 (c9 d b) fun sb =>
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
   d2 (c9 d a) fun sa =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut sa)) true
     (z5 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
  rem pre preCut
def j1 (pre mid post:List E):List E:=pre.reverse++(mid.reverse++post)
def o6 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List l6 :=
 if chkT then (if Nat.beq (a9 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if u0 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem Ej (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (c:List E) :
  u5 m60 chkT chkS next ls pz c=(o6 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold u5 o6;simp only [g9]
 cases chkT <;> cases chkS <;> cases Nat.beq (a9 false c) m60 <;> cases u0 m60 c <;> simp
def j0 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r post:List E) (isOr:Bool):List l6 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !q3 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !i9 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (a9 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then o6 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then o6 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then o6 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then o6 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def m4 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  List E->List E->ℕ->List l6
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=c9 d b
  let r:=j1 pre mid post
  j0 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  j0 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  m4 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def i5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List l6
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=c9 d a
  m4 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  i5 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma B6 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem J9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  u9 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
   (j0 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (j1 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold u9 S5 S4 j0 j1
 simp only [k0,g9,K3,e9,Ej]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases q3 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases i9 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          B6,hd,Bool.and_assoc]
 . cases q3 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases i9 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          B6,hd,Bool.and_assoc]
theorem Es (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  ∀ rem mid pmCut,
   z5 cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
    (m4 cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change d2 (c9 d b) (fun sb =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (z5 cell m60 guard d maxNext sz ls pz next ws a sa pre post (b::mid) (Nat.lor pmCut sb)) true
     (u9 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
    true
    (u9 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))=_
  rw [k0,g9,g9,ih,J9,J9]
  simp only [m4,List.any_append]
  cases (j0 cell m60 guard d maxNext sz ls pz ws a b sa (c9 d b) pmCut (j1 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (j0 cell m60 guard d maxNext sz ls pz ws a b sa (c9 d b) pmCut (j1 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem H8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   w9 cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
    (i5 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change d2 (c9 d a) (fun sa =>
   Bool.rec (motive:=fun _=>Bool)
    (w9 cell m60 guard d maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut sa)) true
    (z5 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))=_
  rw [k0,g9,ih,Es]
  simp only [i5,List.any_append]
  cases (m4 cell m60 guard d maxNext sz ls pz ws a (c9 d a) pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
def O (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def X (m60 guard binit k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (O l)) guard) guard &&
 Nat.beq (a9 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then u0 m60 l else true)
end FastEval
section Soundness
def w7 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a7 x l<=1/\(a7 x l=1->P l)
structure b9 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=f1 pairs w.tt
 hhi:w.hi=f3 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:w7 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:w7 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma k5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) :
  w7 w.c lanes.length (fun l=>c6 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q7 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,w2]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=C3 ha1 hb1
 refine ⟨h1,fun he=>(i2 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma l9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i4,i3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma y3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i4,i3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma v8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,i4,i3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Gl {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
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
 . rw [g6,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Fx]
 . rw [ha.hhi,hb.hhi,Fh]
 . refine ⟨q7 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [w2]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=C3 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g6]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨v4 ha.hb.1,fun l hl=>?_⟩
   rw [m0]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=B9 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g6,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Ku {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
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
 . rw [h7,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Gy]
 . rw [ha.hhi,hb.hhi,Gv]
 . refine ⟨v4 ha.ha.1,fun l hl=>?_⟩
   rw [m0]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=B9 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h7,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q7 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [w2]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=C3 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h7]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,m1 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,m1 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Gm {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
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
 . rw [ha.hlo,Fy (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Fi (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i4,i3]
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
lemma Cu {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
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
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m0,w2]
 . exact Df h1 h2 h3 h4
 . exact Dl h1 h2 h3 h4
lemma Fd (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Gd (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d0 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d0,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma t9 (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Eu (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma t7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:i7 (b2 M) (d0 M) target zs (ws.map E.tt).toFinset) :
  a9 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [y5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=E8 (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Fd M pairs[r].1 pairs[r].2) (Gd M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [v8 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c9 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [v8 (hwf w hw)] at hwr;simp [hr] at hwr
lemma t6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:i7 (b2 M) (d0 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  a9 false ws=2^pairs.length - 1:=by
 have hcard_le:=k4 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [y5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=B2 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (t9 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [l9 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c9 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [l9 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Cj {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),i7 (b2 M) (d0 M) target zs s->s.card=zs.length ->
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
  have htcard:=k4 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w,hw,hd⟩:=B2 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (t9 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases t9 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases t9 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Eu M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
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
    obtain ⟨w,hw,hd⟩:=B2 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (t9 M pairs[r].1 pairs[r].2) htl ht_eq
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
  Nat.beq (Nat.lor (Nat.lor b8 sA) (a9 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,d6,d6]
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
     change w.s1.testBit r=true;rw [v8 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [v8 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(c9 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(c9 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [v8 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Cq {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List E),(ws.map E.tt).Nodup->(∀ w ∈ ws,b9 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (b8 sA:ℕ),
   R ⊆ (ws.map E.tt).toFinset->S ⊆ (ws.map E.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),b8.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length<=r->b8.testBit r=false/\sA.testBit r=false) ->
   t8 (2^pairs.length - 1) ws b8 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S b8 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor b8 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,d6];apply Nat.eq_of_testBit_eq;intro r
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
  change (y0 (Nat.land w.hi w.s1) (fun wA=>y0 (a9 true rest) (fun suf =>
   fun b8 sA=>Bool.rec (d2 (Nat.lor b8 w.s0) (fun r1=>d2 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (c4
     (Bool.rec false (t8 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (t8 (2^pairs.length - 1) rest b8 s1) (Nat.beq (Nat.lor (Nat.lor b8 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (t8 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (t8 (2^pairs.length - 1) rest b8 s1) (Nat.beq (Nat.lor (Nat.lor b8 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 b8))))
    true (Nat.beq (Nat.lor b8 sA) (2^pairs.length - 1))))) b8 sA=true
  simp only [Re,k0,g9]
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
     rw [d6,Nat.testBit_lor,l9 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length<=r->b8.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d6,Nat.testBit_lor,e5,y3 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor b8 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [d6,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [d6,Nat.testBit_lor,l9 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),b8.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [d6,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [d6,Nat.testBit_lor,e5,y3 hwf_w];simp [hr,hu1,hu2]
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
       . right;left;rw [d6,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,d6,Nat.testBit_lor,l9 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [d6,Nat.testBit_lor,e5,y3 hwf_w];simp [hr,hu1,hu2]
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
         . left;rw [d6,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [d6,Nat.testBit_lor,l9 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,d6,Nat.testBit_lor,e5,y3 hwf_w];simp [hr,hu1,hu2]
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
lemma A9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:i7 (b2 M) (d0 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  u0 (2^pairs.length - 1) ws=true:=by
 unfold u0;rw [g9]
 by_cases h0:Nat.beq (a9 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=k4 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=t6 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Cj hp zs (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Cq ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma G1 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:i7 (b2 M) (d0 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  j7 target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=v5 hnd h
  simp [j7,e9,ha]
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
     . rcases hz.1 with he | he <;> simp [j7,e9,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [j7,e9,Bool.or_eq_true,Nat.beq_eq,e5];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [j7,e9,Bool.or_eq_true,Nat.beq_eq,d6];right;rw [h1,h2,Nat.or_comm,← he]
  . have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=v5 hnd hs'
    simp only [d0,Finset.mem_filter,Finset.mem_singleton] at hz
    have hae:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
    simp [j7,e9,hx,hae]
lemma G2 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:i7 (b2 M) (d0 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  r3 M target (M^^^target) ws=true:=by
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
   | nil=>simp [j7] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [r3,j7] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [j7,e9,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [r3,k0,e9,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [j7] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=k4 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨e6,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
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
         simp [r3,e9,hxt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [r3,k0,e9,Bool.or_eq_true,Nat.beq_eq,e5,d6,u8]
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
         simp only [r3,k0,e9,Bool.or_eq_true,Nat.beq_eq,e5,d6]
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
def d3 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a7 w.c l).sum
lemma Cy {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d3 ws l<=((ws.map E.tt).toFinset.filter (fun t=>c6 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d3]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(k5 hwf_w).2 l hl
  simp only [d3,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>c6 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:c6 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d3 at iht;omega
  . have hc0:a7 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
lemma Cw {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (post:List E) (c:l6),
   (c ∈ j0 cell m60 guard d maxNext sz ls pz ws a b (c9 d a) (c9 d b)
      (Nat.lor accCut (a9 d l1)) (j1 pre (l1.reverse++acc) post) post false \/
    c ∈ j0 cell m60 guard d maxNext sz ls pz ws a b (c9 d a) (c9 d b)
      (Nat.lor accCut (a9 d l1)) (j1 pre (l1.reverse++acc) post) post true) ->
   c ∈ m4 cell m60 guard d maxNext sz ls pz ws a (c9 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,m4,List.mem_append,List.reverse_nil,q9,d6,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,m4,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c9 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,h8,d6,Nat.or_assoc] using hc
lemma Cx {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 post:List E) (c:l6),
   (c ∈ j0 cell m60 guard d maxNext sz ls pz ws a b (c9 d a) (c9 d b)
      (Nat.lor (Nat.lor accCut (a9 d l0)) (a9 d l1)) (j1 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ j0 cell m60 guard d maxNext sz ls pz ws a b (c9 d a) (c9 d b)
      (Nat.lor (Nat.lor accCut (a9 d l0)) (a9 d l1)) (j1 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ i5 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,i5,List.mem_append,List.reverse_nil,q9,d6,Nat.or_zero] at hc ⊢
  left;exact Cw l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,i5,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c9 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,h8,d6,Nat.or_assoc] using hc
lemma G6 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):d3 l1 l=d3 l2 l :=
 (hp.map _).sum_eq
def i0 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*i0 tt rest
def i1 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*i1 tt rest
lemma Cz (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  w7 (i0 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [i0],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold i0
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [g5];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*i0 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e5] using he
    | succ l =>
     rw [g4]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*i0 tt rest)/64 =
       i0 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Da (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  w7 (i1 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [i1],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold i1
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [g5];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*i1 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e5] using he
    | succ l =>
     rw [g4]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*i1 tt rest)/64 =
       i1 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma H7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,b9 M pairs lanes w) (hlen:ws.length<=63) :
  O ws < 64^lanes.length /\
  ∀ l < lanes.length,a7 (O ws) l=d3 ws l/\d3 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [O,d3,y7],by simp [d3]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=k5 hwf_w
  have hadd:=F1 lanes.length w.c (O rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a7 (w.c+O rest) l=a7 w.c l+d3 rest l /\
   a7 w.c l+d3 rest l<=rest.length+1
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
def I9:Bool->Finset α->α->Prop
 | false,A,z=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true,A,z=>∃ a,A={a}/\z ∈ uop a
def g7 (u:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,I9 bop uop u A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def d9:Bool->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nb,z::zs,s =>
   (∃ s',g7 bop uop false s z s'/\d9 nb zs s') \/
   (nb=true/\∃ s',g7 bop uop true s z s'/\d9 false zs s')
variable {bop uop goal}
theorem G8 {nb:Bool} {k n:ℕ} {av:Finset α} (h:d8 bop uop goal nb k av) (hle:k<=n) :
  d8 bop uop goal nb n av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact Or.inl ih
theorem B0 {k:ℕ} {av:Finset α} (h:d8 bop uop goal false k av) :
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
theorem A7 {used:Bool} {u:ℕ} {av0 av1 av2:Finset α}
  (h:e0 bop uop used u av0 av1) (hsub:av2 ⊆ av1):e0 bop uop used u av0 av2:=by
 induction u generalizing used av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hu,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hu,a,ha,z,hz,ih tail⟩)
theorem F0 {u:ℕ} {av0 av:Finset α} (h:e0 bop uop false u av0 av) :
  e0 bop uop true u av0 av:=by
 induction u generalizing av0 with
 | zero=>exact h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem F6 {nb:Bool} {u m:ℕ} {av0 av:Finset α}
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
   . exact B0 hsub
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
theorem E9 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:e0 bop uop used u av0 av) :
  e0 bop uop used (u+1) av0 av:=Or.inl h
theorem F2 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:e0 bop uop used u av0 av)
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
theorem F3 {u:ℕ} {av0 av:Finset α} (h:e0 bop uop false u av0 av)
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
theorem Cd {used:Bool} {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e0 bop uop used u av0 s) (hs:g7 bop uop false s z s') :
  e0 bop uop used (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact A7 (F2 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
theorem Ce {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e0 bop uop false u av0 s) (hs:g7 bop uop true s z s') :
  e0 bop uop true (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact A7 (F3 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem A8 {zs:List α} {s:Finset α} (h:d9 bop uop goal false zs s) :
  d9 bop uop goal true zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',hs,htl⟩ | ⟨hfl,_⟩
  . exact Or.inl ⟨s',hs,ih htl⟩
  . exact Bool.noConfusion hfl
theorem h6 {nb:Bool} {zs:List α} {s:Finset α}
  (h:d9 bop uop goal nb zs s):i7 bop uop goal zs s:=by
 induction zs generalizing nb s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨_,s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inr hok,hout,hs,rfl⟩,ih htl⟩
theorem Cc {zs:List α} {s:Finset α}
  (h:d9 bop uop goal false zs s):i7 bop (fun _=>∅) goal zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨hfl,_⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact Bool.noConfusion hfl
theorem F9 {nb:Bool} {k:ℕ} {av:Finset α} (h:d8 bop uop goal nb k av) :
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
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,A8 htr⟩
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
theorem Ci {nb:Bool} {zs:List α} {s:Finset α} (h:d9 bop uop goal nb zs s) :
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
def v9 (u:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,I9 bop uop u A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def g1:Bool->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nb,ls,z::zs,s =>
   (∃ s',v9 bop uop false ls s z s'/\g1 nb z zs s') \/
   (nb=true/\∃ s',v9 bop uop true ls s z s'/\g1 false z zs s')
def j3:Bool->List ℕ->Finset ℕ->Finset ℕ->Prop
 | used,[],s0,s=>used=false/\s=s0
 | used,z::zs,s0,s =>
   (∃ sm,g7 bop uop false s0 z sm/\j3 used zs sm s) \/
   (used=true/\∃ sm,g7 bop uop true s0 z sm/\j3 false zs sm s)
variable {bop uop goal}
theorem k3 {nb:Bool} {ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:g1 bop uop goal nb ls zs s):d9 bop uop goal nb zs s:=by
 induction zs generalizing nb ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hnb,s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
  . exact Or.inl ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
  . exact Or.inr ⟨hnb,s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma Dd {u1 u2:Bool} {s0 s1 e6:Finset ℕ} {z1 z2:ℕ}
  (h1:g7 bop uop u1 s0 z1 s1) (h2:g7 bop uop u2 s1 z2 e6)
  (hnot:¬ v9 bop uop u2 z1 s1 z2 e6) :
  (∃ s' ⊆ s0,g7 bop uop u1 s' z1 e6) \/
  (z2 < z1/\∃ sm,g7 bop uop u2 s0 z2 sm/\g7 bop uop u1 sm z1 e6):=by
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
lemma De {u1 u2:Bool} {p:List ℕ} {s0 s1 e6:Finset ℕ} {z:ℕ}
  (hdisj:u1=true->u2=false)
  (h1:j3 bop uop u1 p s0 s1) (h2:g7 bop uop u2 s1 z e6) :
  j3 bop uop (u1||u2) (p++[z]) s0 e6:=by
 induction p generalizing u1 s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases u2
  . exact Or.inl ⟨e6,h2,rfl,rfl⟩
  . exact Or.inr ⟨rfl,e6,h2,rfl,rfl⟩
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu1,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu1
    have hu2:u2=false:=hdisj rfl
    subst hu2
    exact Or.inr ⟨rfl,sm,hs,ih (fun h=>Bool.noConfusion h) htr⟩
lemma Ca {used nb:Bool} {p q:List ℕ} {s0 s1:Finset ℕ}
  (hdisj:used=true->nb=false)
  (h1:j3 bop uop used p s0 s1) (h2:d9 bop uop goal nb q s1) :
  d9 bop uop goal true (p++q) s0:=by
 induction p generalizing used s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases nb
  . exact A8 h2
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
lemma Ck {used:Bool} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:j3 bop uop used p s0 s) :
  e0 bop uop used p.length av0 s:=by
 have go:∀ (p:List ℕ) (u:ℕ) (u_pre u_rem:Bool) (s1 e6:Finset ℕ),
   (u_pre=true->u_rem=false) ->
   e0 bop uop u_pre u av0 s1->j3 bop uop u_rem p s1 e6 ->
   e0 bop uop (u_pre||u_rem) (u+p.length) av0 e6:=by
  intro p;induction p with
  | nil =>
   intro u u_pre u_rem s1 e6 _ hr htr
   rcases htr with ⟨rfl,rfl⟩
   simpa using hr
  | cons z p ih =>
   intro u u_pre u_rem s1 e6 hdisj hr htr
   rcases htr with ⟨sm,hst,htl⟩ | ⟨hu,sm,hst,htl⟩
   . have hr':=Cd hr hst
     have res:=ih (u+1) u_pre u_rem sm e6 hdisj hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . subst hu
     have hup:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj rfl))
     subst hup
     have hr':=Ce hr hst
     have res:=ih (u+1) true false sm e6 (fun _=>rfl) hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 have hres:=go p 0 false used s0 s (fun h=>Bool.noConfusion h) hsub h
 simpa using hres
lemma Ch {used:Bool} {L:List ℕ} {z1:ℕ} {s0 s:Finset ℕ}
  (h:j3 bop uop used (L++[z1]) s0 s) :
  ∃ u_pre u1 s_prev,(u_pre=true->u1=false)/\(u_pre||u1)=used /\
   j3 bop uop u_pre L s0 s_prev/\g7 bop uop u1 s_prev z1 s:=by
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
lemma Ct {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ d9 bop uop goal true zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,d9 bop uop goal true ys s')->¬ u6 ys full_zs) :
  ∀ (sfx pfx:List ℕ) (used:Bool) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   j3 bop uop used pfx s0 s ->
   d9 bop uop goal (!used) sfx s ->
   g1 bop uop goal (!used) (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx used s _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx used s heq_full hlen hreach htr
  have step_case:∀ (u2:Bool) (s_next:Finset ℕ),
    (used=true->u2=false) ->
    g7 bop uop u2 s z2 s_next ->
    d9 bop uop goal (!(used||u2)) sfx s_next ->
    v9 bop uop u2 (pfx.getLastD 0) s z2 s_next /\
    g1 bop uop goal (!(used||u2)) z2 sfx s_next:=by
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
     obtain ⟨u_pre,u1,s_prev,hdisj1,hor1,hr_prev,hst1⟩:=Ch hreach
     rcases Dd hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:e0 bop uop u_pre prev_rev.reverse.length av0 s' :=
        A7 (Ck hs0 hr_prev) hs'sub
       have htr_short:d9 bop uop goal (!u_pre) (z1::sfx) s':=by
        subst hor1
        cases u1
        . refine Or.inl ⟨s_next,hst_short,?_⟩
          cases u_pre <;> cases u2 <;> simp at hdisj2 htr_tl ⊢
          . exact htr_tl
          . exact A8 htr_tl
          . exact htr_tl
        . have hup0:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj1 rfl))
          subst hup0
          simp at hdisj2 htr_tl
          subst hdisj2
          exact Or.inr ⟨rfl,s_next,hst_short,by simpa using htr_tl⟩
       have hb_tl:d8 bop uop goal (!u_pre) (1+sfx.length) s':=by
        simpa [Nat.add_comm] using Ci htr_short
       have hinv_u:e0 bop uop (!(!u_pre)) prev_rev.reverse.length av0 s':=by simpa using hr_av
       have hb_all:d8 bop uop goal true (prev_rev.reverse.length+(1+sfx.length)) av0 :=
        F6 hinv_u hb_tl
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=F9 hb_all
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
        Ca (by cases u_pre <;> simp) hr_prev htr_pair
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:u6 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Cr prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':j3 bop uop (used||u2) (pfx++[z2]) s0 s_next :=
    De hdisj2 hreach hst2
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
theorem Dg {k:ℕ} {av0:Finset ℕ} (h:d8 bop uop goal true k av0) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ av0,g1 bop uop goal true 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=F9 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,d9 bop uop goal true zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t<=k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,d9 bop uop goal true zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ d9 bop uop goal true zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Ds t (fun xs=>∃ s ⊆ av0,d9 bop uop goal true xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Ct hs hmin_len hlex_min zs [] false s rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end PorNB
section NB1Kernel
theorem Cf {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (nb:Bool) (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   d9 (b2 M) (d0 M) target nb zs s ->
   (∀ w ∈ s,d7 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>c6 M' w=true)).card<=zs.length /\
    d8 (b2 M') (d0 M') (target&&&M') nb m av:=by
 intro nb zs;induction zs generalizing nb with
 | nil =>
  intro s av htr hinv
  change s={target} at htr;subst htr
  have hnf:c6 M' target=false:=by
   cases h:c6 M' target
   . rfl
   . rcases (i2 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>c6 M' w=true)=∅:=by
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
    have hcard_s:(s.filter (fun w=>c6 M' w=true)).card <=
      (rest.filter (fun w=>c6 M' w=true)).card +
      (if c6 M' a=true then 1 else 0)+(if c6 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>c6 M' w=true))
      (rest.filter (fun w=>c6 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>c6 M' w=true)).card <=
       (if c6 M' a=true then 1 else 0)+(if c6 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>c6 M' w=true)).card =
      (rest.filter (fun w=>c6 M' w=true)).card+(if c6 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:c6 M' a=true->c6 M' b=true->c6 M' z=true:=by
     intro hfa hfb
     rw [i2] at hfa hfb ⊢
     simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [g6]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [h7]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:c6 M' a=true\/c6 M' b=true\/c6 M' z=true
    . have hz_in:d7 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (i2 M' a).mp hfa with h0 | h1
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g6,h0];left;simp
           . rw [h7,h0,Nat.zero_or];exact hb_inv
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [h7,h1,Nat.or_comm,m1 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i2 M' b).mp hfb with h0 | h1
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g6,h0];left;simp
           . rw [h7,h0,Nat.or_zero];exact ha_inv
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g6,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [h7,h1,m1 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i2 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d7 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih nb (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:c6 M' a <;> cases hfb:c6 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':c6 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':c6 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':c6 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases F7 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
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
    have hflat_eq:c6 M' z=c6 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,i2,i2,w1 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>c6 M' w=true)).card <=
      (rest.filter (fun w=>c6 M' w=true)).card+(if c6 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if c6 M' a=true then {a} else ∅)
      (rest.filter (fun w=>c6 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>c6 M' w=true)).card =
      (rest.filter (fun w=>c6 M' w=true)).card+(if c6 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:c6 M' a=true
    . have hz_in:d7 M' av (z&&&M'):=by
       rcases (i2 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d7 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,B0 hb'⟩
    . rcases F8 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,d7 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,B0 hb'⟩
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
lemma G3 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:d9 (b2 M) (d0 M) target false zs (ws.map E.tt).toFinset) :
  a9 false ws=2^pairs.length - 1:=by
 have hm:=Cc h
 apply Nat.eq_of_testBit_eq;intro r
 rw [y5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=E8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (t9 M pairs[r].1 pairs[r].2) (fun _ _ hz=>False.elim (Finset.notMem_empty _ hz)) hm
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [l9 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c9 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [l9 (hwf w hw)] at hwr;simp [hr] at hwr
def j9 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c4 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def w6 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c4 (Nat.beq a.tt target)
    (c4 (Nat.beq b.tt target)
    (c4 (Nat.beq (Nat.land a.tt b.tt) target)
       (Nat.beq (Nat.lor a.tt b.tt) target))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d2 (Nat.land a.tt b.tt) fun ab =>
      d2 (Nat.lor a.tt b.tt) fun aob =>
       c4 (Nat.beq a.tt target)
       (c4 (Nat.beq b.tt target)
       (c4 (Nat.beq c.tt target)
       (c4 (Nat.beq (Nat.land ab c.tt) target)
       (c4 (Nat.beq (Nat.lor aob c.tt) target)
       (c4 (Nat.beq (Nat.lor ab c.tt) target)
       (c4 (Nat.beq (Nat.land aob c.tt) target)
       (c4 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (c4 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (c4 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
lemma F5 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:d9 (b2 M) (d0 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  j9 target ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=v5 hnd h
  simp [j9,ha]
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
     . rcases hz.1 with he | he <;> simp [j9,e9,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [j9,e9,Bool.or_eq_true,Nat.beq_eq,e5];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [j9,e9,Bool.or_eq_true,Nat.beq_eq,d6];right;rw [h1,h2,Nat.or_comm,← he]
  . exact Bool.noConfusion hfl
lemma Dc {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:d9 (b2 M) (d0 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  w6 target ws=true:=by
 by_cases h1:zs.length<=1
 . have hr1:=F5 hnd h h1
   cases ws with
   | nil=>simp [j9] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [j9,w6] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [j9,e9,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [w6,e9,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h' | h'
      . exact Or.inr (Or.inr (Or.inl h'))
      . exact Or.inr (Or.inr (Or.inr h'))
     | cons _ _=>simp [j9] at hr1
 . have hlen2:zs.length=2:=by omega
   match zs,hlen2,h with
   | [z1,z2],_,h =>
    rcases h with ⟨s1,⟨A1,r1,⟨a,b,hab,rfl,hz1⟩,hout1,hs0,rfl⟩,htl1⟩ | ⟨hfl,_⟩
    . rcases htl1 with ⟨e6,⟨A2,j2,⟨u,v,huv,rfl,hz2⟩,hout2,hs1,rfl⟩,htl2⟩ | ⟨hfl,_⟩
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
        have hz2_zc:z2 ∈ b2 M z1 c:=by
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
          simp only [w6,e9,Bool.or_eq_true,Nat.beq_eq,e5,d6]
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
         have h3:=G2 hnd hsub ht0 ht1 (h6 h) (by omega)
         match ws,hlen3,h3 with
         | [x,y,w],_,h3=>exact h3
      . exact Bool.noConfusion hfl
    . exact Bool.noConfusion hfl
def S2 (m60 guard:ℕ) (maxNext sz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt pz0:ℕ):Bool :=
 (d2 (Nat.xor m60 a.lo) fun zlo =>
  d2 (Nat.xor m60 a.hi) fun zhi =>
  d2 (Nat.land a.hi a.s1) fun zs0 =>
  d2 (Nat.lor (Nat.lor preCut0 (a9 false post)) zs0) fun baseZ0 =>
  x1 pre post fun r =>
   c4
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (next0 tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
      (Nat.beq baseZ0 m60))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (d2 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (next0 tt pza (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::a::r))
        (Nat.beq (Nat.lor baseZ0 a.s0) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))
def S3 (cell m60 guard:ℕ) (maxNext sz pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt:ℕ):Bool :=
 d2 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (S2 m60 guard maxNext sz next0 a preCut0 pre post tt pz0)
    (i9 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def z6 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E):Bool :=
 d2 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (S3 cell m60 guard maxNext sz pz next0 ws a preCut0 pre post tt)
   (r6 ls a.tt tt)
def D0 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (z6 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post))
  rem pre preCut0
def q8 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (preCut0:ℕ) (r post:List E):List l6 :=
 let tt:=Nat.xor cell a.tt
 if !r6 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !i9 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:E:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (a9 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def q2 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List l6
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  q8 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  q2 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
theorem Gc (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (preCut0:ℕ) (pre post:List E) :
  z6 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post =
   (q8 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any
    (fun s=>next0 s.ls s.pz s.ws):=by
 unfold z6 S3 S2 q8
 simp only [k0,g9,K3,e9]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases r6 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases i9 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,B6,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem Gb (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut0,
   D0 cell m60 guard maxNext sz ls pz next0 ws rem pre preCut0 =
    (q2 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool)
   (D0 cell m60 guard maxNext sz ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (z6 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post)=_
  rw [g9,ih,Gc]
  simp only [q2,List.any_append]
  cases (q8 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
lemma Dt {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut0:ℕ) (post:List E) (c:l6),
   c ∈ q8 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut0 (a9 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ q2 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut0:=by
 intro l0;induction l0 with
 | nil=>intro acc accCut0 post c hc;simp only [List.nil_append,List.reverse_nil,q9,d6,Nat.or_zero] at hc ⊢;exact List.mem_append_left _ hc
 | cons x l0 ih =>
  intro acc accCut0 post c hc
  simp only [List.cons_append,q2,List.mem_append];right
  apply ih (x::acc) (Nat.lor accCut0 x.s0) post c
  simpa [List.reverse_cons,List.append_assoc,h8,c9,d6,Nat.or_assoc] using hc
structure J where
 nb:Bool
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
def C4 (cell target m60 guard:ℕ) (nk:ℕ) (next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d2 (v2 ws) fun sz =>
  c4 (g2 target ws) (w9 cell m60 guard false (Nat.succ nk) sz ls pz next0 ws ws [] 0)
def C7 (cell target m60 guard:ℕ) (nk:ℕ)
  (next1 next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d2 (v2 ws) fun sz =>
  d2 (Nat.succ nk) fun maxNext =>
   c4 (g2 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (c4 (w9 cell m60 guard true maxNext sz ls pz next1 ws ws [] 0)
        (D0 cell m60 guard maxNext sz ls pz next0 ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false (w9 cell m60 guard false maxNext sz ls pz next1 ws ws [] 0)
      (Nat.beq (a9 false ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def u4 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool) :=
 Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
  (fun _ _ ws=>g2 target ws,fun _ _ ws=>g2 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
    (fun _ _ ws=>j7 target ngoal ws,fun _ _ ws=>j9 target ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
      (fun _ _ ws=>r3 cell target ngoal ws,fun _ _ ws=>w6 target ws)
      (fun k2 _ =>
       Prod.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
        (fun ih1 ih0 =>
         (C7 cell target m60 guard (Nat.succ (Nat.succ k2)) ih1 ih0,
          C4 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0))
        ih)
      k1)
    k)
def N (cell target ngoal m60 guard:ℕ) (nb:Bool) (k ls pz:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
  (u4 cell target ngoal m60 guard k).2
  (u4 cell target ngoal m60 guard k).1
  nb ls pz ws
def g8 (cell m60 guard:ℕ) (nk:ℕ) (st0:J):List J :=
 let sz:=v2 st0.ws
 let maxNext:=Nat.succ nk
 if st0.nb then
  if Nat.beq sz (Nat.succ maxNext) then
   if Nat.beq (a9 false st0.ws) m60 then
    (i5 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩)
   else []
  else
   (i5 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩) ++
   (q2 cell m60 guard maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
 else
  (i5 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
theorem I1 (cell target ngoal m60 guard:ℕ) (k:ℕ) (st0:J) :
  N cell target ngoal m60 guard st0.nb (k+3) st0.ls st0.pz st0.ws =
   (g2 target st0.ws||(g8 cell m60 guard (k+2) st0).any
    (fun s=>N cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)):=by
 cases hnb:st0.nb
 . unfold N g8
   simp only [hnb,Bool.false_eq_true,↓reduceIte]
   change C4 cell target m60 guard (k+2) (u4 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold C4
   simp only [k0,e9,H8,List.any_map,Function.comp_def]
 . unfold N g8
   simp only [hnb,↓reduceIte]
   change C7 cell target m60 guard (k+2)
    (u4 cell target ngoal m60 guard (k+2)).1
    (u4 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold C7
   simp only [k0,e9,g9,H8,Gb]
   congr 1
   cases Nat.beq (v2 st0.ws) (Nat.succ (Nat.succ (k+2)))
   . simp [List.any_append,List.any_map,Function.comp_def]
   . cases Nat.beq (a9 false st0.ws) m60 <;> simp [List.any_map,Function.comp_def]
theorem B1 (cell target ngoal m60 guard k:ℕ) (L:List J)
  (h1:L.all (fun s=>!g2 target s.ws)=true)
  (h2:(L.flatMap (g8 cell m60 guard (k+2))).all
   (fun s=>!N cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!N cell target ngoal m60 guard s.nb (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true];intro s hs
 rw [I1]
 have hng:g2 target s.ws=false:=by simpa using List.all_eq_true.mp h1 s hs
 rw [hng,Bool.false_or,Bool.not_eq_true']
 cases h:(g8 cell m60 guard (k+2) s).any (fun c=>N cell target ngoal m60 guard c.nb (k+2) c.ls c.pz c.ws)
 . rfl
 . exfalso
   obtain ⟨c,hc,hnc⟩:=List.any_eq_true.mp h
   have hm:c ∈ L.flatMap (g8 cell m60 guard (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=List.all_eq_true.mp h2 c hm
   simp [hnc] at this
theorem Ed (cell target ngoal m60 guard k:ℕ) (st0:J)
  (h1:!g2 target st0.ws=true)
  (h2:(g8 cell m60 guard (k+2) st0).all
   (fun s=>!N cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  !N cell target ngoal m60 guard st0.nb (k+3) st0.ls st0.pz st0.ws=true:=by
 have h:=B1 cell target ngoal m60 guard k [st0] (by simpa using h1) (by simpa using h2)
 simpa using h
def i6 (nb:Bool) (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a7 pz l<=62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   e0 (b2 M_l) (d0 M_l) (!nb) u (avM_fn M_l) av /\
   (∀ w ∈ ws,d7 M_l av (w.tt&&&M_l)) /\
   a7 pz l+lb_l+d3 ws l=32+u+k
lemma v7 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d8 (b2 p.1) (d0 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (hinv:i6 nb avM_fn lanes k pz ws)
  (htr:d9 (b2 M) (d0 M) target nb zs (ws.map E.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f9 lanes.length=f9 lanes.length:=by
 rw [t5 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map E.tt).toFinset,d7 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Cf hsub_l ht0_l ht1_l nb zs (ws.map E.tt).toFinset av htr hav_fs
 have hb_all:=F6 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact hno (G8 hb_all (by omega))
 have hfc:=Cy hnd hwf hl
 omega
lemma Cl {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {nb:Bool} {k pz:ℕ} {ws r:List E} {a b nw:E} (isOr:Bool)
  (hwf_a:b9 M pairs lanes a) (hwf_b:b9 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ b2 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:i6 nb avM_fn lanes (k+1) pz ws)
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
  i6 nb avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a7 pz0 l<=62 /\
   a7 pz0 l+a7 nw.c l=a7 pz l+a7 (a.c&&&b.c) l):=by
 have hac_bl:=k5 hwf_a
 have hbc_bl:=k5 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=v4 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact q7 (q7 hwf_a.ha.1 hwf_b.ha.1) (v4 hwf_a.hb.1)
  . exact q7 (v4 hwf_a.ha.1) (q7 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a7 nw.c l<=1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m0,w2]
  . exact Dv h1 h2 h3 h4
  . exact Dx h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a7 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [m0]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (B9 h1 h2).1
 have hadd:=F1 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=g3 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Cu hwf_a hwf_b isOr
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
    e0 (b2 M_l) (d0 M_l) (!nb) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),d7 M_l av' (w.tt&&&M_l)) /\
    a7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d3 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d3 ws l=a7 a.c l+a7 b.c l+d3 r l:=by
   rw [G6 hperm l];simp only [d3,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d3 (nw::r) l=a7 nw.c l+d3 r l:=by
   simp only [d3,List.map_cons,List.sum_cons]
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
      . have hab0:a7 (a.c&&&b.c) l=0:=by rw [m0,hboth0.1,hboth0.2];rfl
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
      . have hab0:a7 (a.c&&&b.c) l=0:=by rw [m0,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a7 a.c l=1\/a7 b.c l=1:=by omega
    have hz_in:d7 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (i2 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g6,h0];left;simp
         . rw [h7,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [h7,h1,Nat.or_comm,m1 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (i2 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g6,h0];left;simp
         . rw [h7,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g6,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [h7,h1,m1 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Du hca1 hcb1).2 hone
      rw [m0] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=g3 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d3 (nw::b::r) l=a7 b.c l+d3 (nw::r) l:=by
    simp only [d3,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g3 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d3 (nw::a::r) l=a7 a.c l+d3 (nw::r) l:=by
    simp only [d3,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g3 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=g3 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d3 (nw::a::b::r) l=a7 a.c l+a7 b.c l+d3 (nw::r) l:=by
    simp only [d3,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Co {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (hwf_a:b9 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d0 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:i6 true avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a7 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  i6 false avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a7 pz0 l<=62/\a7 pz0 l=a7 pz l - a7 a.c l):=by
 have hac_bl:=k5 hwf_a
 have hsub0:=g3 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e0 (b2 M_l) (d0 M_l) true u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),d7 M_l av' (w.tt&&&M_l)) /\
    a7 (pz - a.c) l+lb_l+d3 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d3 ws l=a7 a.c l+d3 r l:=by
   rw [G6 hperm l];simp only [d3,List.map_cons,List.sum_cons]
  have hsum_nwr:d3 (nw::r) l=a7 a.c l+d3 r l:=by
   simp only [d3,List.map_cons,List.sum_cons,hnw_c]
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
    have hz_in:d7 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,w1 (hL_sub _ hmem)]
     rcases (i2 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
 . have hsa:=g3 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d3 (nw::a::r) l=a7 a.c l+d3 (nw::r) l:=by
    simp only [d3,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Eh {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d8 (b2 p.1) (d0 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k ls pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (hinv:i6 nb avM_fn lanes (k+3) pz ws)
  (hpor:g1 (b2 M) (d0 M) target nb ls zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k+3) (hng:ws.map E.tt≠[target]) :
  ∃ c ∈ g8 M (2^pairs.length - 1) (f9 lanes.length) (k+2) ⟨nb,ls,pz,ws⟩,
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b9 M pairs lanes w) /\
    i6 c.nb avM_fn lanes (k+2) c.pz c.ws /\
    g1 (b2 M) (d0 M) target c.nb c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=k3 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=v5 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  have hge32:∀ l < lanes.length,32<=a7 pz l :=
   (t5 lanes.length pz hinv.1).mp (v7 hL_ok hnd hwf hinv htr hle)
  let m60:=2^pairs.length - 1
  let gd:=f9 lanes.length
  rcases hpor with ⟨s',⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
           ⟨hnb,s',⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩
  . have htl_tr:=k3 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=k4 (h6 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
      (cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
      (cws.map E.tt).toFinset=insert z rest ->
      (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
      ⟨cls,cpz,cws⟩ ∈ o6 m60 chkT chkS cls cpz cws:=by
     intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
     unfold o6;cases chkT
     . simp only [Bool.false_eq_true,↓reduceIte]
       cases chkS
       . simp
       . have hd:=A9 hp hnc hwfc (hfc ▸ h6 htl_tr) hle' (hS rfl)
         simp [hd,m60]
     . have h0:=t6 hp hnc hwfc (hfc ▸ h6 htl_tr) hle' (hT rfl)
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
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->a9 d cws=m60) ->
      ∃ c ∈ i5 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b9 M pairs lanes w) /\
        i6 nb avM_fn lanes (k+2) c.pz c.ws /\
        g1 (b2 M) (d0 M) target nb c.ls zs' (c.ws.map E.tt).toFinset:=by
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
     have hfr:i9 M z ws=true :=
      G5 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:q3 ls a.tt b.tt z=true:=Ga ls a.tt b.tt z hpor_ab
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
      . subst hz_eq;exact Gl hwf_a hwf_b
      . subst hz_eq;exact Ku hwf_a hwf_b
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
     have hli:=Cl (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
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
     have hstep_inv':i6 nb avM_fn lanes (k+2) cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=v7 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [t5 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(t5 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hac_bl:=k5 hwf_a;have hbc_bl:=k5 hwf_b
      have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
      have h31_all:∀ j < lanes.length,31<=a7 pz0 j:=by
       intro j hj
       have hrel:a7 pz0 j+a7 nw.c j=a7 pz j+a7 (a.c&&&b.c) j:=(hli.2.2 j hj).2
       have h32:=hge32 j hj
       have hzc1:a7 nw.c j<=1:=((k5 hwf_nw).2 j hj).1
       omega
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcpz_eq <;> rw [hcpz_eq] at h32c
      . exact h32c
      . have hsb:=g3 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsb.2 l hl] at h32c;omega
      . have hsa:=g3 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
      . have hsa:=g3 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        have hsab:=g3 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
         rw [hsa.2 j hj];have:=h31_all j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsab.2 l hl,hsa.2 l hl] at h32c;omega
     have hcut:a9 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (a9 d l0)) (a9 d l1)) (a9 d post)=a9 d r:=by
      simp [r,H1,Nat.or_assoc]
     have hmem_one:⟨z,cpz,cws⟩ ∈ j0 M m60 gd d (k+3) ws.length ls pz ws a b (c9 d a) (c9 d b)
       (Nat.lor (Nat.lor 0 (a9 d l0)) (a9 d l1)) (j1 (l0.reverse++[]) l1.reverse post) post isOr:=by
      have hr_of:j1 (l0.reverse++[]) l1.reverse post=r:=by simp [j1,r,List.append_assoc]
      rw [hr_of]
      unfold j0
      have htt_eq:(if isOr=true then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       rw [hz_eq];cases isOr <;> rfl
      have hpor':q3 ls a.tt b.tt z=true:=hpor_b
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
        c9 d nw|||a9 d r:=by
       rw [hbase_cut,d6,Nat.or_comm];cases d <;> cases isOr <;> rfl
      simp only [List.mem_append,hnw_eq,hbz_eq]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq <;> subst hcws_eq hcpz_eq
      . left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (c9 d nw|||a9 d r) m60=true:=by simpa [Nat.beq_eq,h8] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc
         (fun h=>Bool.noConfusion h)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c9 d nw|||a9 d r) (c9 d b)) m60=true:=by
         rw [Nat.beq_eq];rw [h8,h8] at hcut
         rw [d6,Nat.or_assoc,Nat.or_comm (a9 d r) (c9 d b)];exact hcut
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c9 d nw|||a9 d r) (c9 d a)) m60=true:=by
         rw [Nat.beq_eq];rw [h8,h8] at hcut
         rw [d6,Nat.or_assoc,Nat.or_comm (a9 d r) (c9 d a)];exact hcut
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
     have hmem_out:⟨z,cpz,cws⟩ ∈ i5 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ i5 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Cx l0 [] 0 l1 post ⟨z,cpz,cws⟩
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
    unfold g8;simp only [K1]
    cases hnb:nb
    . simp only [Bool.false_eq_true,↓reduceIte]
      have hcut_m:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->a9 false cws=m60 :=
       fun _ _ hwfc hfc=>G3 hp hwfc (hfc ▸ (hnb ▸ htl_tr))
      obtain ⟨l0,l1,post,hws | hws⟩:=C2 hwa_in hwb_in hwab
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (z3 M wa.tt wb.tt ▸ hz) (by tauto) hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
    . simp only [↓reduceIte]
      split_ifs with htight hcut0
      . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
        have hcut_child:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
          (cws.map E.tt).toFinset=insert z rest->a9 false cws=m60:=by
         intro cws hnc hwfc hfc
         have hwr:ws.length<=rest.card+2:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
          have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
          have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have hclen:cws.length=k+3:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr];omega
         exact t6 hp hnc hwfc (hfc ▸ h6 htl_tr) hle' hclen
        obtain ⟨l0,l1,post,hws | hws⟩:=C2 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (z3 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . exfalso
        have h0:=t6 hp hnd hwf (h6 htr) hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      . obtain ⟨l0,l1,post,hws | hws⟩:=C2 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair
           (fun _ _ hwfc hfc=>t7 hp hwfc (hfc ▸ h6 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (z3 M wa.tt wb.tt ▸ hz) (by tauto)
           (fun _ _ hwfc hfc=>t7 hp hwfc (hfc ▸ h6 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
  . subst hnb
    have htl_tr:=k3 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=k4 (h6 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
    have hz_props:=Finset.mem_filter.mp hz
    have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
    have hws_le:ws.length<=k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
     have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
    have hfr:i9 M z ws=true :=
     G5 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
    have hpor_u:r6 ls a.tt z=true:=Fa ls a.tt z (by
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
     exact Gm (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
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
    have hli:=Co (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
    have hcpz_gd:cpz&&&gd=gd:=v7 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
    have hpz0_gd:(pz - a.c)&&&gd=gd:=by
     rw [t5 lanes.length (pz - a.c) hpz0_lt]
     intro l hl
     have h32c:=(t5 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
     cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
     . exact h32c
     . have hac_bl:=k5 hwf_a
       have hsa:=g3 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
        (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
       rw [hsa.2 l hl] at h32c;omega
    have hcut0:a9 false cws=m60:=G3 hp hwfc (hfc ▸ htl_tr)
    have hbase_cut0:Nat.lor (Nat.lor 0 (a9 false l0)) (a9 false post)=a9 false r:=by
     simp [r,H1]
    have hun:⟨z,cpz,cws⟩ ∈ q8 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (a9 false l0)) r post:=by
     unfold q8
     have hpor':r6 ls a.tt (Nat.xor M a.tt)=true:=by simpa [u8,← hzeq] using hpor_u
     have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
     have hfr':i9 M (Nat.xor M a.tt) ws=true:=by simpa [u8,← hzeq] using hfr
     simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
     have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩:E)=nw:=by
      simp [nw,hzeq]
     have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (a9 false l0)) (a9 false post)) (Nat.land a.hi a.s1)=c9 false nw|||a9 false r:=by
      rw [hbase_cut0,d6,Nat.or_comm];rfl
     rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
     cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
     . left
       have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
       have hcut_b:Nat.beq (c9 false nw|||a9 false r) m60=true:=by simpa [Nat.beq_eq,h8] using hcut0
       simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     . right
       have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
       have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
       have hcut_b:Nat.beq (Nat.lor (c9 false nw|||a9 false r) a.s0) m60=true:=by
        rw [Nat.beq_eq];rw [h8,h8] at hcut0;simp only [c9] at hcut0
        change (nw.s0|||a9 false r)|||a.s0=m60
        rw [Nat.or_assoc,Nat.or_comm (a9 false r) a.s0];exact hcut0
       simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
    have hmem_un:⟨z,cpz,cws⟩ ∈ q2 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
     have htmp:⟨z,cpz,cws⟩ ∈ q2 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
      apply Dt l0 [] 0 post ⟨z,cpz,cws⟩
      simpa [r] using hun
     rwa [← hws] at htmp
    unfold g8;simp only [K1,↓reduceIte]
    have hne_cap:Nat.beq ws.length (k+4)=false:=by
     cases hb:Nat.beq ws.length (k+4)
     . rfl
     . have:=Nat.beq_eq.mp hb;omega
    simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
    exact ⟨⟨false,z,cpz,cws⟩,List.mem_append_right _ (List.mem_map.mpr ⟨⟨z,cpz,cws⟩,hmem_un,rfl⟩),
     zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem Dn {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d8 (b2 p.1) (d0 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,b9 M pairs lanes w) ->
   i6 nb avM_fn lanes k pz ws ->
   g1 (b2 M) (d0 M) target nb ls zs (ws.map E.tt).toFinset ->
   zs.length<=k ->
   N M target (M^^^target) (2^pairs.length - 1) (f9 lanes.length) nb k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=v5 hnd hpor
  cases nb <;> simp [N,u4,H5,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . exact F5 hnd (k3 hpor) hle
   . exact G1 hnd (h6 (k3 hpor)) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . exact Dc hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (k3 hpor) hle
    . exact G2 hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (h6 (k3 hpor)) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    have hst:=I1 M target (M^^^target) (2^pairs.length - 1) (f9 lanes.length) k ⟨nb,ls,pz,ws⟩
    rw [hst,Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [H5,hg]
    . right;rw [List.any_eq_true]
      obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Eh hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c,hc,ih c.nb c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
end NB1Kernel
section CircP
def d5:ℕ:=36
def d1:ℕ:=68719476735
def e1:ℕ:=7524235174
lemma Ew:d1=2^d5 - 1:=by decide +kernel
lemma m3 (r:ℕ):d1.testBit r=decide (r < d5):=by
 rw [Ew,Nat.testBit_two_pow_sub_one]
def I3:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Qq (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def k9:List (List Bool):=I3.map Qq
def F:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def D9 (M:ℕ):Finset ℕ:=(F.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def u7 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (f1 pairs w.tt)&&Nat.beq w.hi (f3 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (i0 w.tt lanes)&&Nat.beq w.b (i1 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def v3 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=f1 pairs w
 let hi:=f3 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=i0 w lanes
 let b:=i1 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def i8:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then i8 xs acc else i8 xs (x::acc)
lemma H4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:u7 M pairs lanes w=true):b9 M pairs lanes w:=by
 unfold u7 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e5,d6,u8] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Cz w.tt lanes
 . rw [hb];exact Da w.tt lanes
def f4 (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def c3 (E:List (List Bool)) (i:ℕ):ℕ:=l4 (E.map fun w=>w.getD i false)
theorem Dy (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem j4 (E:List (List Bool)) (i r:ℕ) :
  (c3 E i).testBit r=(E.getD r []).getD i false:=by
 rw [c3,B7,Dy]
theorem C1 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem C0 {E:List (List Bool)} {r:ℕ} (h:E.length<=r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Ea {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (f4 w g).getD i false=w.getD i false:=by
 simp only [f4,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Dz {w:List Bool} {g:Gate} :
  (f4 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [f4,List.getD_eq_getElem?_getD]
theorem H2 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>f4 w g)).getD r []=if r < E.length then f4 (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem C5 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):c3 (E.map (fun w=>f4 w g)) i=c3 E i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j4,j4,H2]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Ea (by rw [hl _ (C1 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [C0 (Nat.le_of_not_lt h)]
theorem Ei {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L<=i):c3 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j4,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (C1 h)];exact hi)
 . rw [C0 (Nat.le_of_not_lt h)];rfl
theorem Fc {E:List (List Bool)} (hN:E.length=d5) (i r:ℕ) (hr:d5<=r) :
  (c3 E i).testBit r=false:=by
 rw [j4,C0 (by omega)];rfl
lemma H9 {x:ℕ} (hx:∀ r,d5<=r->x.testBit r=false):x&&&d1=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,m3]
 by_cases h:r < d5 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma I6 {x:ℕ} (hx:∀ r,d5<=r->x.testBit r=false):x|||d1=d1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,m3]
 by_cases h:r < d5 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def C6 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem k7 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d5) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < d5->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (d5<=r->z.testBit r=false)) :
  c3 (E.map (fun w=>f4 w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j4,H2]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Dz (w:=E.getD r []) (g:=g)
   rw [hl _ (C1 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def w8 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>f4 w g)) E
theorem Eo (gs:List Gate) :
  ∀ E,w8 gs E=E.map (fun w=>gs.foldl f4 w):=by
 induction gs with
 | nil=>intro E;simp [w8]
 | cons g gs ih=>intro E;show w8 gs (E.map (fun w=>f4 w g))=_;rw [ih,List.map_map];rfl
lemma Nv:k9.length=d5:=by decide +kernel
lemma K0:∀ w ∈ k9,w.length=12:=by decide +kernel
lemma B3:e1≠0/\e1≠d1/\e1&&&d1=e1:=by decide +kernel
lemma Fg:(List.range 12).all (fun i =>
  let x:=c3 k9 i
  Nat.beq x 0||Nat.beq x d1||(F.map (fun u=>Nat.land u d1)).contains x)=true:=by decide +kernel
lemma Ff:l4 (I3.map (fun p=>(7524235174:ℕ).testBit (6*p.1.val+p.2.val)))=e1:=by decide +kernel
def m2 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Dk (i j w k:Nat) :
  (m2 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [m2]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m2,if_pos h] using h
   . simp only [m2,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m2,if_pos h] using h.symm
   . simp only [m2,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold m2
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def e3:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>m2 i j (e3 xs w)
def B5:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (B5 xs)
theorem v6 (xs:List (Nat×Nat)) (w k:Nat) :
  (e3 xs w).testBit k=w.testBit (B5 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Dk i j _ k).trans (ih _)
theorem Di (xs:List (Nat×Nat)):Function.Injective (e3 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(B5 xs).surjective k
 simpa only [v6] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Dh (xs:List (Nat×Nat)) (a b:Nat) :
  e3 xs (a&&&b)=e3 xs a&&&e3 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v6,Nat.testBit_land]
theorem Do (xs:List (Nat×Nat)) (a b:Nat) :
  e3 xs (a|||b)=e3 xs a|||e3 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v6,Nat.testBit_lor]
theorem Dj (xs:List (Nat×Nat)) (a b:Nat) :
  e3 xs (a^^^b)=e3 xs a^^^e3 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [v6,Nat.testBit_xor]
theorem Db (xs:List (Nat×Nat)):e3 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [v6]
def e8 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def u3:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::u3 xs (am/2) else u3 xs (am/2)
def B (am:ℕ):List ℕ:=u3 F am
theorem Er {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):e8 M A ⊆ e8 M A':=by
 intro x hx
 simp only [e8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem H0 (L:List ℕ):∀ (am a:ℕ),a ∈ u3 L am->a ∈ L:=by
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
def d4 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def T (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=j6 M target (List.range d5)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (i8 raw []).map (v3 pairs lanes)
def k6 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ):Bool :=
 let pairs:=j6 M target (List.range d5)
 Nat.beq (Nat.land M d1) M &&
 Nat.beq target (Nat.land e1 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f9 lanes.length) &&
 Nat.beq binit (j5 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e1 p.1) 0&&!Nat.beq (Nat.land e1 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K)) &&
 decide (inpw.map E.tt).Nodup &&
 inpw.all (u7 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def Z (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=j6 M target (List.range d5)
 Nat.beq (Nat.land M d1) M &&
 Nat.beq target (Nat.land e1 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f9 lanes.length) &&
 Nat.beq binit (j5 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e1 p.1) 0&&!Nat.beq (Nat.land e1 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
theorem Dp (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ) :
  k6 M target ngoal m60 guard binit K lanes inpw A =
   (Z M target ngoal m60 guard binit K lanes &&
   decide (inpw.map E.tt).Nodup &&
   inpw.all (u7 M (j6 M target (List.range d5)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem G9:∀ (xs acc:List ℕ) (y:ℕ),y ∈ i8 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [i8]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [i8,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [i8,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Dr:∀ (xs acc:List ℕ),acc.Nodup->(i8 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [i8];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [i8,if_pos hc];exact ih acc h
  . rw [i8,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Nw (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(v3 pairs lanes w).tt=w:=rfl
theorem Em (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (v3 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Nw]
theorem H6 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (T M target lanes A).map E.tt =
   i8 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Em _ _ _
theorem Ek {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  u7 M pairs lanes (v3 pairs lanes y)=true:=by
 have e:u7 M pairs lanes (v3 pairs lanes y) =
   (Nat.beq (Nat.land y M) y&&!Nat.beq y 0&&!Nat.beq y M &&
   Nat.beq (f1 pairs y) (f1 pairs y)&&Nat.beq (f3 pairs y) (f3 pairs y) &&
   Nat.beq (Nat.xor (f1 pairs y) (f3 pairs y)) (Nat.xor (f1 pairs y) (f3 pairs y)) &&
   Nat.beq (Nat.land (f1 pairs y) (Nat.xor (f1 pairs y) (f3 pairs y)))
    (Nat.land (f1 pairs y) (Nat.xor (f1 pairs y) (f3 pairs y))) &&
   Nat.beq (i0 y lanes) (i0 y lanes)&&Nat.beq (i1 y lanes) (i1 y lanes) &&
   Nat.beq (Nat.lor (i0 y lanes) (i1 y lanes))
    (Nat.lor (i0 y lanes) (i1 y lanes))):=rfl
 rw [e,hy,h0,h1]
 simp [Nat.beq_refl]
theorem H3 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ T M target lanes A) :
  ∃ x ∈ A,w=v3 (j6 M target (List.range d5)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [T,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(G9 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem B4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:Z M target ngoal m60 guard binit K lanes=true) :
  k6 M target ngoal m60 guard binit K lanes (T M target lanes A) A=true:=by
 rw [Dp,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [H6];exact Dr _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=H3 hw
   exact Ek (by rw [e5,e5,Nat.and_assoc,Nat.and_self]) h0 h1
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
  ∀ x ∈ a::l,P x:=Et ha hl
theorem a2 {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem a3 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem b4 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=a2 (a2 h)
theorem b5 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=a3 (a2 h)
theorem b6 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=a2 (a3 h)
theorem b3 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=a3 (a3 h)
def z4 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
def U (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (e3 xs M) M' &&
 Nat.beq (e3 xs (Nat.land e1 M)) (Nat.land e1 M') &&
 let L1:=(z4 M A).map (e3 xs)
 let y1:=z4 M' A'
 L1.all (fun x=>y1.contains x)&&y1.all (fun x=>L1.contains x)
theorem Cg {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ z4 M A<->x ∈ e8 M A:=by
 simp only [z4,e8,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',e5]
 have hne:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (Nat.beq_eq.mp hb) h
 simp only [hne]
theorem Cn {l inpw:List E}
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
def h9 (g:Gate):Bool :=
 match g.op with
 | .not=>true
 | _=>false
theorem Cm (C:Circuit) :
  PEqualNP.NotBracket.notCount C=(C.gates.filter h9).length:=by
 unfold PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 rcases g with ⟨op,ins⟩
 cases op <;> rfl
theorem Dw {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d5) (av:Finset ℕ) (hinv:∀ i,d7 d1 av (c3 E i))
  (g:Gate) (hg:C6 g) :
  ∃ z,(d7 d1 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ b2 d1 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ d0 d1 a)) /\
   c3 (E.map (fun w=>f4 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Fc hN
 have hmk:∀ r,d5<=r->d1.testBit r=false:=fun r hr=>by rw [m3];simp;omega
 have hmk':∀ r,r < d5->d1.testBit r=true:=fun r hr=>by rw [m3];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d1,Or.inl (Or.inr (Or.inl rfl)),k7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),k7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨d1,Or.inl (Or.inr (Or.inl rfl)),k7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c3 E i,Or.inl (hinv i),k7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j4,GateOp.eval],hi i r⟩
  . refine ⟨c3 E i,Or.inl (hinv i),k7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j4,GateOp.eval],hi i r⟩
  . refine ⟨d1^^^c3 E i,?_,k7 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d1^^^c3 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d1^^^c3 E i=d1
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,c3 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j4,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c3 E i&&&c3 E j,?_,k7 hl hN _ _ ?_⟩
    . by_cases hz0:c3 E i&&&c3 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c3 E i&&&c3 E j=d1
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,H9 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,H9 (hi i)];exact hinv i
            . by_cases he:c3 E i=c3 E j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j4,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨c3 E i|||c3 E j,?_,k7 hl hN _ _ ?_⟩
    . by_cases hz0:c3 E i|||c3 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c3 E i|||c3 E j=d1
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,I6 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,I6 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:c3 E i=c3 E j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j4,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨d1^^^c3 E i,?_,k7 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d1^^^c3 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d1^^^c3 E i=d1
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,c3 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j4,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
theorem Ep (gs:List Gate) (hg:∀ g ∈ gs,C6 g)
  (ht0:e1≠0) (ht1:e1≠d1) :
  ∀ (nb:Bool) (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),
   (gs.filter h9).length<=(if nb then 1 else 0) ->
   (∀ w ∈ E,w.length=L)->E.length=d5 ->
   (∀ i,d7 d1 av (c3 E i))->∀ o,c3 (w8 gs E) o=e1 ->
   d8 (b2 d1) (d0 d1) e1 nb gs.length av:=by
 induction gs with
 | nil =>
  intro nb L E av _ _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro nb L E av hnot hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Dw hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>f4 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [f4,hl w0 hw0]
  have hN':(E.map (fun w=>f4 w g)).length=d5:=by simp [hN]
  have hnot_tail:(gs.filter h9).length<=(if nb then 1 else 0):=by
   have hfc:((g::gs).filter h9).length =
     (if h9 g then 1 else 0)+(gs.filter h9).length:=by
    cases h:h9 g <;> simp [h,Nat.add_comm]
   omega
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hgnot,a,ha,hz⟩
  . have hinv':∀ i,d7 d1 av (c3 (E.map (fun w=>f4 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [C5 hl g hi];exact hinv i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ av hnot_tail hl' hN' hinv' o ho)
  . have hinv':∀ i,d7 d1 (insert z av) (c3 (E.map (fun w=>f4 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [C5 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ (insert z av) hnot_tail hl' hN' hinv' o ho⟩)
  . have hfc:((g::gs).filter h9).length=1+(gs.filter h9).length:=by
     have hng:h9 g=true:=by simp [h9,hgnot]
     simp [hng,Nat.add_comm]
    have hnb_true:nb=true:=by
     cases nb
     . simp only [Bool.false_eq_true,↓reduceIte] at hnot;omega
     . rfl
    subst hnb_true
    have hnot0:(gs.filter h9).length<=0:=by
     simp only [↓reduceIte] at hnot;omega
    have hinv':∀ i,d7 d1 (insert z av) (c3 (E.map (fun w=>f4 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [C5 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨rfl,a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) false (L+1) _ (insert z av) hnot0 hl' hN' hinv' o ho⟩)
theorem Cp (xs:List (Nat×Nat)) (m g:Nat) (nb:Bool) (k:Nat) (s:Finset Nat) :
  d8 (b2 m) (d0 m) g nb k s ->
  d8 (b2 (e3 xs m)) (d0 (e3 xs m))
   (e3 xs g) nb k (s.image (e3 xs)):=by
 let f:=e3 xs
 have fi:Function.Injective f:=Di xs
 have z0:f 0=0:=Db xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Dh xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Do xs a b)))
    . simpa only [Finset.image_insert] using ih nb _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hnb,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Dj xs m a)
    . simpa only [Finset.image_insert] using ih false _ next
def y6 (M:ℕ) (k:ℕ):Prop :=
 ¬ d8 (b2 M) (d0 M) (e1&&&M) true k (D9 M)
def H (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ d8 (b2 M) (d0 M) (e1&&&M) true k (e8 M A)
theorem a5 {M k:ℕ} (h:H M F k):y6 M k:=h
theorem E7 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':H M A' k):H M A k :=
 fun hb=>h' (y4 hb (Er h))
theorem c1 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':H M A' k):H M A k :=
 E7 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem a6 (am:ℕ) {M k:ℕ} (h:y6 M k):H M (B am) k :=
 E7 (H0 F am) h
def Y (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ e8 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ g1 (b2 M) (d0 M) (e1&&&M) true 0 zs S
theorem l8 {M K:ℕ} {A:List ℕ} (h:Y M A K []) :
  H M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Dg hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem f6 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:Y M A' K req) (h2:Y M A K (w::req)):Y M A K req:=by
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
  (hchk:k6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (fun l=>d4 M req l&&X m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (O l),l⟩:J))).all
   (fun s=>!N M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  Y M A K req:=by
 unfold k6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e5,u8,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=j6 M target (List.range d5)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=G7 M target (List.range d5)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d8 (b2 p.1) (d0 p.1) (target&&&p.1) true (p.2 - 1) (e8 p.1 A):=by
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
 have hpor':g1 (b2 M) (d0 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=k3 hpor'
 have htr_u:=h6 htr'
 have hcard_l:l.length<=K+1:=by
  have:=k4 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=F4 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=H7 hwf_l (by omega)
 have hsub_bi:=g3 lanes.length (j5 K lanes) (O l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i6 true (fun M'=>e8 M' A) lanes K (binit - O l) l:=by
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
  exact v7 (avM_fn:=fun M'=>e8 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=t7 hpairs hwf_l htr_u
    rw [hl,q9] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d5,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d5
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m3] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d5,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d5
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
         rw [Nat.testBit_land,m3] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,j6,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:X m60 guard binit K l=true:=by
  unfold X
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e5]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact t7 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact t6 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact A9 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:d4 M req l=true:=by
  simp only [d4,List.all_eq_true,e5,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d4 M req l&&X m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=Dn (avM_fn:=fun M'=>e8 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - O l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨true,0,Nat.sub binit (O l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
 change !N M target ngoal m60 guard true K 0 (binit - O l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
def w5:List E->ℕ->List E
 | [],_=>[]
 | w::ws,m=>if m % 2==1 then w::w5 ws (m/2) else w5 ws (m/2)
theorem B8 {α:Type} {l1 l2:List α} {p:α->Bool}
  (heq:l1=l2) (h:l2.all p=true):l1.all p=true:=heq ▸ h
def a4 (M:ℕ) (req:List ℕ):List E->List (List E)
 | []=>[[]]
 | w::ws =>
  let rest:=a4 M req ws
  if req.any (fun r=>Nat.land r M==w.tt) then
   rest.map (w::·)
  else
   rest++rest.map (w::·)
theorem Cs {M:ℕ} {req:List ℕ} {I l:List E}
  (hsub:List.Sublist l I) (hnd:(I.map E.tt).Nodup)
  (hreq:∀ r ∈ req,Nat.land r M ∈ I.map E.tt->Nat.land r M ∈ l.map E.tt) :
  l ∈ a4 M req I:=by
 induction hsub with
 | slnil=>simp [a4]
 | @cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hfalse:req.any (fun r=>Nat.land r M==w.tt)=false:=by
   rw [List.any_eq_false]
   intro r hr hbeq
   have heq:Nat.land r M=w.tt:=beq_iff_eq.mp hbeq
   have hmem:w.tt ∈ l.map E.tt:=heq ▸ hreq r hr (by rw [heq];exact List.mem_cons_self)
   exact hnd.1 ((hsub'.map E.tt).subset hmem)
  simp only [a4,hfalse,Bool.false_eq_true,↓reduceIte]
  exact List.mem_append_left _ (ih hnd.2 (fun r hr hws=>hreq r hr (List.mem_cons_of_mem _ hws)))
 | @cons_cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hih:l ∈ a4 M req ws:=ih hnd.2 (fun r hr hws=>by
   have hne:Nat.land r M≠w.tt:=fun h=>hnd.1 (h ▸ hws)
   have hmem:=hreq r hr (List.mem_cons_of_mem _ hws)
   simp only [List.map_cons,List.mem_cons] at hmem
   exact hmem.resolve_left hne)
  simp only [a4]
  split
  . exact List.mem_map_of_mem hih
  . exact List.mem_append_right _ (List.mem_map_of_mem hih)
theorem e4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a4 M req (T M target lanes A)).filter
   (fun l=>d4 M req l&&X m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (O l),l⟩:J))).all
   (fun s=>!N M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  Y M A K req:=by
 have hchkA:=B4 (A:=A) hchk
 apply G0 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((T M target lanes A).map E.tt).Nodup:=by
  unfold k6 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hreq':∀ r ∈ req,Nat.land r M ∈ (T M target lanes A).map E.tt->Nat.land r M ∈ l.map E.tt:=by
  simp only [d4,List.all_eq_true,List.contains_iff_mem] at hreq
  exact fun r hr _=>hreq r hr
 have hmem:l ∈ a4 M req (T M target lanes A):=Cs hsub hnd hreq'
 rw [List.all_eq_true] at hRoots
 exact hRoots _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hmem,(Bool.and_eq_true _ _).mpr ⟨hreq,hok⟩⟩))
theorem a8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a4 M [] (T M target lanes A)).filter
   (X m60 guard binit K)).map
   (fun l=>(⟨true,0,Nat.sub binit (O l),l⟩:J))).all
   (fun s=>!N M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  H M A K:=by
 refine l8 (e4 (req:=[]) hchk hL ?_)
 simpa [d4] using hRoots
theorem b7 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hOne:(let inpw:=T M target lanes A
       if X m60 guard binit K inpw then
        !N M target ngoal m60 guard true K 0 (Nat.sub binit (O inpw)) inpw
       else true)=true) :
  Y M A K A:=by
 have hchkA:=B4 (A:=A) hchk
 apply G0 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((T M target lanes A).map E.tt).Nodup:=by
  unfold k6 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ T M target lanes A,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold k6 at hchkA
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA
  exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map E.tt:=by
  simp only [d4,List.all_eq_true,List.contains_iff_mem] at hreq
  exact hreq
 have hcov:∀ w ∈ T M target lanes A,w.tt ∈ l.map E.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw)
  exact heq ▸ hreq' r hr
 have hleq:l=T M target lanes A:=Cn hsub hnd hcov
 subst hleq
 simpa [hok] using hOne
theorem Cb {M target ngoal m60 guard binit k:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Z M target ngoal m60 guard binit (k+3) lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (h1:!g2 target (T M target lanes A)=true)
  (h2:(g8 M m60 guard (k+2) ⟨true,0,Nat.sub binit (O (T M target lanes A)),T M target lanes A⟩).all
   (fun s=>!N M target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  Y M A (k+3) A:=by
 apply b7 hchk hL
 dsimp only
 split_ifs
 . exact Ed M target ngoal m60 guard k _ h1 h2
 . rfl
theorem Ef (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hM:e3 xs M=M')
  (hT:e3 xs (e1&&&M)=e1&&&M')
  (hA:(e8 M A).image (e3 xs)=e8 M' A')
  (h:H M' A' k):H M A k:=by
 intro hb
 have hb':=Cp xs M (e1&&&M) true k (e8 M A) hb
 rw [hM,hT,hA] at hb'
 exact h hb'
theorem V (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hchk:U xs M M' A A'=true)
  (h:H M' A' k):H M A k:=by
 unfold U at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e5,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12,h21⟩:=hchk
 apply Ef xs hM hT ?_ h
 ext y
 simp only [Finset.mem_image,← Cg]
 constructor
 . rintro ⟨x,hx,rfl⟩
   exact h12 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
 . intro hy
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (h21 y hy)
   exact ⟨x,hx,rfl⟩
theorem Dq {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:k6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>d4 M req l&&X m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ g1 (b2 M) (d0 M) target true 0 zs (l.map E.tt).toFinset) :
  Y M A K req:=by
 unfold k6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e5,u8,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=j6 M target (List.range d5)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=G7 M target (List.range d5)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ d8 (b2 p.1) (d0 p.1) (target&&&p.1) true (p.2 - 1) (e8 p.1 A):=by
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
 have hpor':g1 (b2 M) (d0 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=k3 hpor'
 have htr_u:=h6 htr'
 have hcard_l:l.length<=K+1:=by
  have:=k4 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=F4 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=H7 hwf_l (by omega)
 have hsub_bi:=g3 lanes.length (j5 K lanes) (O l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i6 true (fun M'=>e8 M' A) lanes K (binit - O l) l:=by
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
  exact v7 (avM_fn:=fun M'=>e8 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=t7 hpairs hwf_l htr_u
    rw [hl,q9] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d5,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d5
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m3] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d5,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d5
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
         rw [Nat.testBit_land,m3] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,j6,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:X m60 guard binit K l=true:=by
  unfold X
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e5]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact t7 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact t6 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact A9 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:d4 M req l=true:=by
  simp only [d4,List.all_eq_true,e5,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d4 M req l&&X m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
end CircPNB
abbrev Bu:List (ℕ×ℕ):=[]
abbrev oJ:List E:=T 3640 1568 Bu F
abbrev oT (k:ℕ) (s:J):Bool:=!N 3640 1568 2072 0x1ff 0 s.nb k s.ls s.pz s.ws
abbrev b8:List J:=((a4 3640 [] oJ).filter (X 0x1ff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (O l),l⟩)
abbrev y1:List (ℕ×ℕ):=[(203840,4)]
abbrev oK:List E:=T 203889 136224 y1 (B 4085)
abbrev oU (k:ℕ) (s:J):Bool:=!N 203889 136224 67665 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev j2:List J:=((a4 203889 [] oK).filter (X 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev Bv:List (ℕ×ℕ):=[]
abbrev oL:List E:=T 44023417449 1073742368 Bv (B 4085)
abbrev oV (k:ℕ) (s:J):Bool:=!N 44023417449 1073742368 42949675081 0x3ffff 0 s.nb k s.ls s.pz s.ws
abbrev pD:List J:=((a4 44023417449 [] oL).filter (X 0x3ffff 0 0 5)).map (fun l=>⟨true,0,Nat.sub 0 (O l),l⟩)
abbrev Bw:List (ℕ×ℕ):=[(52613553216,7),(203889,7),(52613352561,6)]
abbrev oM:List E:=T 52613553265 1073878048 Bw (B 3071)
abbrev oW (k:ℕ) (s:J):Bool:=!N 52613553265 1073878048 51539675217 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev pE:List J:=((a4 52613553265 [] oM).filter (X 0x7ffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (O l),l⟩)
abbrev Bx:List (ℕ×ℕ):=[]
abbrev oN:List E:=T 2730 674 Bx F
abbrev oX (k:ℕ) (s:J):Bool:=!N 2730 674 2056 0xff 0 s.nb k s.ls s.pz s.ws
abbrev pF:List J:=((a4 2730 [] oN).filter (X 0xff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (O l),l⟩)
abbrev Aa:List (ℕ×ℕ):=[(13958696960,4)]
abbrev hX:List E:=T 13958697792 5368746752 Aa (B 3573)
abbrev jV (k:ℕ) (s:J):Bool:=!N 13958697792 5368746752 8589951040 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev lT:List J:=((a4 13958697792 [] hX).filter (X 0x3ffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (O l),l⟩)
abbrev Ab:List (ℕ×ℕ):=[]
abbrev hY:List E:=T 44023417449 1073742368 Ab (B 2015)
abbrev jW (k:ℕ) (s:J):Bool:=!N 44023417449 1073742368 42949675081 0x3ffff 0 s.nb k s.ls s.pz s.ws
abbrev lU:List J:=((a4 44023417449 [] hY).filter (X 0x3ffff 0 0 7)).map (fun l=>⟨true,0,Nat.sub 0 (O l),l⟩)
abbrev Ac:List (ℕ×ℕ):=[(53261,4)]
abbrev hZ:List E:=T 54093 37636 Ac F
abbrev jX (k:ℕ) (s:J):Bool:=!N 54093 37636 16457 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev lV:List J:=((a4 54093 [] hZ).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev Ad:List (ℕ×ℕ):=[(39728601408,6),(153957,6)]
abbrev iA:List E:=T 39728601445 5368844580 Ad (B 4085)
abbrev jY (k:ℕ) (s:J):Bool:=!N 39728601445 5368844580 34359756865 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev lW:List J:=((a4 39728601445 [] iA).filter (X 0x7ffffffff 2080 2145 7)).map (fun l=>⟨true,0,Nat.sub 2145 (O l),l⟩)
abbrev Ae:List (ℕ×ℕ):=[(79040,4)]
abbrev iB:List E:=T 79059 13442 Ae (B 4085)
abbrev jZ (k:ℕ) (s:J):Bool:=!N 79059 13442 65617 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev lX:List J:=((a4 79059 [] iB).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev Af:List (ℕ×ℕ):=[(2860,4)]
abbrev iC:List E:=T 183084 164644 Af F
abbrev kA (k:ℕ) (s:J):Bool:=!N 183084 164644 18440 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev lY:List J:=((a4 183084 [] iC).filter (X 0x3ffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev Q7:List (ℕ×ℕ):=[(13958697792,8)]
abbrev Kh:List E:=T 48318569325 5368877860 Q7 (B 3573)
abbrev Ni (k:ℕ) (s:J):Bool:=!N 48318569325 5368877860 42949691465 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Qr:List J:=((a4 48318569325 [] Kh).filter (fun l=>d4 48318569325 [] l&&X 0x7fffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev Q8:List (ℕ×ℕ):=[(44023417449,8)]
abbrev Ki:List E:=T 48318569325 5368877860 Q8 (B 2037)
abbrev Nj (k:ℕ) (s:J):Bool:=!N 48318569325 5368877860 42949691465 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Qs:List J:=((a4 48318569325 [8726282760] Ki).filter (fun l=>d4 48318569325 [8726282760] l&&X 0x7fffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev Q9:List (ℕ×ℕ):=[(39728601445,8),(13958644557,6),(13958697792,6),(54093,6),(39728601408,6),(44023417449,6),(183084,6),(47244643116,6),(47244823296,6)]
abbrev Kj:List E:=T 48318569325 5368877860 Q9 (B 4085)
abbrev Nk (k:ℕ) (s:J):Bool:=!N 48318569325 5368877860 42949691465 0x7fffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev Qt:List J:=((a4 48318569325 [34905131040,8726282760] Kj).filter (fun l=>d4 48318569325 [34905131040,8726282760] l&&X 0x7fffffffffffffff 9150170671482912 10007999171934433 9 l)).map (fun l=>⟨true,0,Nat.sub 10007999171934433 (O l),l⟩)
abbrev Ag:List (ℕ×ℕ):=[(87360,4)]
abbrev iD:List E:=T 87381 5380 Ag F
abbrev kB (k:ℕ) (s:J):Bool:=!N 87381 5380 82001 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev lZ:List J:=((a4 87381 [] iD).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev Ah:List (ℕ×ℕ):=[(216372,6),(203889,6),(87381,6),(153957,6)]
abbrev iE:List E:=T 220533 136484 Ah F
abbrev kC (k:ℕ) (s:J):Bool:=!N 220533 136484 84049 0xfffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev mA:List J:=((a4 220533 [] iE).filter (X 0xfffffffff 8521760 8788065 7)).map (fun l=>⟨true,0,Nat.sub 8788065 (O l),l⟩)
abbrev Ai:List (ℕ×ℕ):=[(153957,6),(54093,6)]
abbrev iF:List E:=T 187245 168740 Ai F
abbrev kD (k:ℕ) (s:J):Bool:=!N 187245 168740 18505 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev mB:List J:=((a4 187245 [] iF).filter (X 0x7ffffffff 2080 2080 6)).map (fun l=>⟨true,0,Nat.sub 2080 (O l),l⟩)
abbrev Aj:List (ℕ×ℕ):=[(47244823340,7),(187245,7),(13958697805,7),(39728601445,7),(48318569280,7),(13958696973,6),(47244820524,6)]
abbrev iG:List E:=T 48318569325 5368877860 Aj F
abbrev kE (k:ℕ) (s:J):Bool:=!N 48318569325 5368877860 42949691465 0x7fffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev mC:List J:=((a4 48318569325 [] iG).filter (X 0x7fffffffffffffff 2233928386592 2373531867233 8)).map (fun l=>⟨true,0,Nat.sub 2373531867233 (O l),l⟩)
abbrev Ak:List (ℕ×ℕ):=[(216320,4)]
abbrev iH:List E:=T 216372 132388 Ak (B 4085)
abbrev kF (k:ℕ) (s:J):Bool:=!N 216372 132388 83984 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev mD:List J:=((a4 216372 [] iH).filter (X 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev Al:List (ℕ×ℕ):=[(104000,4)]
abbrev iI:List E:=T 104025 38400 Al F
abbrev kG (k:ℕ) (s:J):Bool:=!N 104025 38400 65625 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev mE:List J:=((a4 104025 [] iI).filter (X 0xfffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev Am:List (ℕ×ℕ):=[(13958696973,6),(22548664341,5)]
abbrev iJ:List E:=T 31138631709 5368745988 Am F
abbrev kH (k:ℕ) (s:J):Bool:=!N 31138631709 5368745988 25769885721 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev mF:List J:=((a4 31138631709 [] iJ).filter (X 0x7ffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (O l),l⟩)
abbrev R0:List (ℕ×ℕ):=[(26843649600,7),(44023582761,6),(44023417449,6),(203889,6)]
abbrev Kk:List E:=T 61203521145 1073911328 R0 (B 4031)
abbrev Nl (k:ℕ) (s:J):Bool:=!N 61203521145 1073911328 60129609817 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Qu:List J:=((a4 61203521145 [] Kk).filter (fun l=>d4 61203521145 [] l&&X 0x7fffffffffffffff 8521760 9054369 8 l)).map (fun l=>⟨true,0,Nat.sub 9054369 (O l),l⟩)
abbrev R1:List (ℕ×ℕ):=[(233016,7),(52613352561,6),(44023582761,6),(52613553216,6)]
abbrev Kl:List E:=T 61203521145 1073911328 R1 (B 2047)
abbrev Nm (k:ℕ) (s:J):Bool:=!N 61203521145 1073911328 60129609817 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Qv:List J:=((a4 61203521145 [1090785345] Kl).filter (fun l=>d4 61203521145 [1090785345] l&&X 0x7fffffffffffffff 8521760 9054369 8 l)).map (fun l=>⟨true,0,Nat.sub 9054369 (O l),l⟩)
abbrev R2:List (ℕ×ℕ):=[(60129775160,7),(26843649625,7),(26843649600,6),(233016,6),(52613553216,6),(203889,6),(26843547200,4),(3640,4),(52613550129,5)]
abbrev Km:List E:=T 61203521145 1073911328 R2 F
abbrev Nn (k:ℕ) (s:J):Bool:=!N 61203521145 1073911328 60129609817 0x7fffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev Qw:List J:=((a4 61203521145 [34905131040,1090785345] Km).filter (fun l=>d4 61203521145 [34905131040,1090785345] l&&X 0x7fffffffffffffff 9150170671482912 10012464847136865 8 l)).map (fun l=>⟨true,0,Nat.sub 10012464847136865 (O l),l⟩)
abbrev R3:List (ℕ×ℕ):=[(52613553265,9)]
abbrev Kn:List E:=T 65498505085 5368878884 R3 (B 3071)
abbrev No (k:ℕ) (s:J):Bool:=!N 65498505085 5368878884 60129626201 0xfffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Qx:List J:=((a4 65498505085 [] Kn).filter (fun l=>d4 65498505085 [] l&&X 0xfffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev R4:List (ℕ×ℕ):=[(48318569325,10)]
abbrev Ko:List E:=T 65498505085 5368878884 R4 (B 3583)
abbrev Np (k:ℕ) (s:J):Bool:=!N 65498505085 5368878884 60129626201 0xfffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Qy:List J:=((a4 65498505085 [17452565520] Ko).filter (fun l=>d4 65498505085 [17452565520] l&&X 0xfffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev R5:List (ℕ×ℕ):=[(48318569325,10)]
abbrev Kp:List E:=T 65498505085 5368878884 R5 (B 4063)
abbrev Nq (k:ℕ) (s:J):Bool:=!N 65498505085 5368878884 60129626201 0xfffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Qz:List J:=((a4 65498505085 [8726282760,17452565520] Kp).filter (fun l=>d4 65498505085 [8726282760,17452565520] l&&X 0xfffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev R6:List (ℕ×ℕ):=[(48318569325,10)]
abbrev Kq:List E:=T 65498505085 5368878884 R6 (B 4094)
abbrev Nr (k:ℕ) (s:J):Bool:=!N 65498505085 5368878884 60129626201 0xfffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ra:List J:=((a4 65498505085 [67645734912,8726282760,17452565520] Kq).filter (fun l=>d4 65498505085 [67645734912,8726282760,17452565520] l&&X 0xfffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev R7:List (ℕ×ℕ):=[(220533,8),(56908537152,8),(48318569325,9),(61203521145,9),(54093,6),(183084,6),(39728599077,6),(203889,6),(216372,6),(13958697792,6),(47244823296,6),(52613553216,6),(22548665664,6)]
abbrev K4:List E:=T 65498505085 5368878884 R7 F
abbrev r4 (k:ℕ) (s:J):Bool:=!N 65498505085 5368878884 60129626201 0xfffffffffffffffffffffffff 153514389792333863454752 s.nb k s.ls s.pz s.ws
abbrev S1:List J:=((a4 65498505085 [63,67645734912,8726282760,17452565520] K4).filter (fun l=>d4 65498505085 [63,67645734912,8726282760,17452565520] l&&X 0xfffffffffffffffffffffffff 153514389792333863454752 172703688516375595587746 10 l)).map (fun l=>⟨true,0,Nat.sub 172703688516375595587746 (O l),l⟩)
abbrev r9:List J:=[493,477,253,509,491,475,251,507,495,479,255,511].map (fun m=>let l:=w5 K4 m;⟨true,0,Nat.sub 172703688516375595587746 (O l),l⟩)
abbrev An:List (ℕ×ℕ):=[(54080,4)]
abbrev iK:List E:=T 218157888 37632 An (B 3567)
abbrev kI (k:ℕ) (s:J):Bool:=!N 218157888 37632 218120256 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev mG:List J:=((a4 218157888 [] iK).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev Ao:List (ℕ×ℕ):=[(738380544,6)]
abbrev iL:List E:=T 738380588 164644 Ao (B 3567)
abbrev kJ (k:ℕ) (s:J):Bool:=!N 738380588 164644 738215944 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev mH:List J:=((a4 738380588 [] iL).filter (X 0xfffffffff 32 34 8)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev Ap:List (ℕ×ℕ):=[(41439879168,6),(117469632,6)]
abbrev iM:List E:=T 42530404800 7516336512 Ap (B 3951)
abbrev kK (k:ℕ) (s:J):Bool:=!N 42530404800 7516336512 35014068288 0xffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev mI:List J:=((a4 42530404800 [] iM).filter (X 0xffffffffffffffff 2080 2210 8)).map (fun l=>⟨true,0,Nat.sub 2210 (O l),l⟩)
abbrev Aq:List (ℕ×ℕ):=[(218157888,6)]
abbrev iN:List E:=T 218157901 37636 Aq (B 3567)
abbrev kL (k:ℕ) (s:J):Bool:=!N 218157901 37636 218120265 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev mJ:List J:=((a4 218157901 [] iN).filter (X 0x7ffffffff 32 33 7)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev Ar:List (ℕ×ℕ):=[(318846144,5)]
abbrev iO:List E:=T 318846163 13442 Ar (B 4079)
abbrev kM (k:ℕ) (s:J):Bool:=!N 318846163 13442 318832721 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev mK:List J:=((a4 318846163 [] iO).filter (X 0x7ffffffff 32 33 6)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev As:List (ℕ×ℕ):=[(117469191,5),(22548664341,5)]
abbrev iP:List E:=T 25082032151 7516205062 As (B 4079)
abbrev kN (k:ℕ) (s:J):Bool:=!N 25082032151 7516205062 17565827089 0x7fffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev mL:List J:=((a4 25082032151 [] iP).filter (X 0x7fffffffffffffff 2080 2145 6)).map (fun l=>⟨true,0,Nat.sub 2145 (O l),l⟩)
abbrev R8:List (ℕ×ℕ):=[(25082033600,9)]
abbrev Kr:List E:=T 25082033623 7516206470 R8 (B 3951)
abbrev Ns (k:ℕ) (s:J):Bool:=!N 25082033623 7516206470 17565827153 0xfffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Rb:List J:=((a4 25082033623 [] Kr).filter (fun l=>d4 25082033623 [] l&&X 0xfffffffffffffffffffffffff 32 32 9 l)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev R9:List (ℕ×ℕ):=[(22900987200,8)]
abbrev Ks:List E:=T 25082033623 7516206470 R9 (B 3823)
abbrev Nt (k:ℕ) (s:J):Bool:=!N 25082033623 7516206470 17565827153 0xfffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Rc:List J:=((a4 25082033623 [2181570690] Ks).filter (fun l=>d4 25082033623 [2181570690] l&&X 0xfffffffffffffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev S0:List (ℕ×ℕ):=[(318846163,7),(22900987200,7),(25082032151,7),(20719862995,7),(117469632,5),(117469191,5)]
abbrev Kt:List E:=T 25082033623 7516206470 S0 (B 4079)
abbrev Nu (k:ℕ) (s:J):Bool:=!N 25082033623 7516206470 17565827153 0xfffffffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Rd:List J:=((a4 25082033623 [4363141380,2181570690] Kt).filter (fun l=>d4 25082033623 [4363141380,2181570690] l&&X 0xfffffffffffffffffffffffff 34905131040 39267739810 9 l)).map (fun l=>⟨true,0,Nat.sub 39267739810 (O l),l⟩)
abbrev At:List (ℕ×ℕ):=[(20805,4)]
abbrev iQ:List E:=T 29127 12678 At F
abbrev kO (k:ℕ) (s:J):Bool:=!N 29127 12678 16449 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev mM:List J:=((a4 29127 [] iQ).filter (X 0x3ffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev Au:List (ℕ×ℕ):=[(54093,6),(29127,5)]
abbrev iR:List E:=T 62415 45958 Au F
abbrev kP (k:ℕ) (s:J):Bool:=!N 62415 45958 16457 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev mN:List J:=((a4 62415 [] iR).filter (X 0xffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (O l),l⟩)
abbrev Av:List (ℕ×ℕ):=[(62415,7),(218157901,7),(234938382,5),(117469632,5)]
abbrev iS:List E:=T 251720655 45958 Av F
abbrev kQ (k:ℕ) (s:J):Bool:=!N 251720655 45958 251674697 0xffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev mO:List J:=((a4 251720655 [] iS).filter (X 0xffffffffffffffff 8521760 9054240 7)).map (fun l=>⟨true,0,Nat.sub 9054240 (O l),l⟩)
abbrev Aw:List (ℕ×ℕ):=[(87381,6)]
abbrev iT:List E:=T 95703 13702 Aw F
abbrev kR (k:ℕ) (s:J):Bool:=!N 95703 13702 82001 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev mP:List J:=((a4 95703 [] iT).filter (X 0x7ffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev Ax:List (ℕ×ℕ):=[(87381,6)]
abbrev iU:List E:=T 352408917 5380 Ax F
abbrev kS (k:ℕ) (s:J):Bool:=!N 352408917 5380 352403537 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev mQ:List J:=((a4 352408917 [] iU).filter (X 0xffffffff 32 31 5)).map (fun l=>⟨true,0,Nat.sub 31 (O l),l⟩)
abbrev Ay:List (ℕ×ℕ):=[(95703,7),(117469191,5),(352408917,6),(318846144,5)]
abbrev iV:List E:=T 385971671 13702 Ay F
abbrev kT (k:ℕ) (s:J):Bool:=!N 385971671 13702 385957969 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev mR:List J:=((a4 385971671 [] iV).filter (X 0x7fffffffffffffff 8521760 9050272 7)).map (fun l=>⟨true,0,Nat.sub 9050272 (O l),l⟩)
abbrev S7:List (ℕ×ℕ):=[(220533,8),(162279,7),(224694,7),(95703,7),(212211,7)]
abbrev Vc:List E:=T 228855 144806 S7 F
abbrev Yl (k:ℕ) (s:J):Bool:=!N 228855 144806 84049 0x3fffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev bV:List J:=((a4 228855 [] Vc).filter (X 0x3fffffffffffff 545392672 562436192 8)).map (fun l=>⟨true,0,Nat.sub 562436192 (O l),l⟩)
abbrev S8:List (ℕ×ℕ):=[(654473703,8),(906194358,8),(855850227,8),(385971671,8),(228855,9),(838864050,5),(117469191,5),(620910949,7),(872631604,7),(637692288,5)]
abbrev Vd:List E:=T 922975735 144806 S8 F
abbrev Ym (k:ℕ) (s:J):Bool:=!N 922975735 144806 922830929 0x7ffffffffffffffffffffffff 585610922974906400 s.nb k s.ls s.pz s.ws
abbrev bW:List J:=((a4 922975735 [] Vd).filter (X 0x7ffffffffffffffffffffffff 585610922974906400 658240542232418401 9)).map (fun l=>⟨true,0,Nat.sub 658240542232418401 (O l),l⟩)
abbrev S9:List (ℕ×ℕ):=[(39728599077,6),(22548664341,5),(52613550129,5),(55834787892,5)]
abbrev Ve:List E:=T 56908533813 5368844324 S9 F
abbrev Yn (k:ℕ) (s:J):Bool:=!N 56908533813 5368844324 51539689489 0xfffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev bX:List J:=((a4 56908533813 [] Ve).filter (X 0xfffffffff 8521760 8788064 6)).map (fun l=>⟨true,0,Nat.sub 8788064 (O l),l⟩)
abbrev T0:List (ℕ×ℕ):=[(738380588,7),(738380544,5),(738377772,5),(637692288,5),(738200364,5),(704645802,5),(234938382,5)]
abbrev Vf:List E:=T 771943342 172966 T0 (B 4079)
abbrev Yo (k:ℕ) (s:J):Bool:=!N 771943342 172966 771770376 0x7fffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev bY:List J:=((a4 771943342 [] Vf).filter (X 0x7fffffffffffffff 2233928386592 2443359172833 8)).map (fun l=>⟨true,0,Nat.sub 2443359172833 (O l),l⟩)
abbrev T1:List (ℕ×ℕ):=[(52613352561,6)]
abbrev Vg:List E:=T 53435436145 1073742880 T1 (B 3055)
abbrev Yp (k:ℕ) (s:J):Bool:=!N 53435436145 1073742880 52361693265 0x7ffffff 32 s.nb k s.ls s.pz s.ws
abbrev bZ:List J:=((a4 53435436145 [] Vg).filter (X 0x7ffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev T2:List (ℕ×ℕ):=[(53435436145,7),(56706993460,7),(22900901205,7)]
abbrev Vh:List E:=T 57797512565 5368710436 T2 (B 3055)
abbrev Yq (k:ℕ) (s:J):Bool:=!N 57797512565 5368710436 52428802129 0xfffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev cA:List J:=((a4 57797512565 [] Vh).filter (X 0xfffffffffffffff 133152 137313 8)).map (fun l=>⟨true,0,Nat.sub 137313 (O l),l⟩)
abbrev T3:List (ℕ×ℕ):=[(220533,8),(56908537152,8)]
abbrev Vi:List E:=T 56908537205 5368845604 T3 F
abbrev Yr (k:ℕ) (s:J):Bool:=!N 56908537205 5368845604 51539691601 0xffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev cB:List J:=((a4 56908537205 [] Vi).filter (X 0xffffffffffffffff 2080 2080 8)).map (fun l=>⟨true,0,Nat.sub 2080 (O l),l⟩)
abbrev T4:List (ℕ×ℕ):=[(11995710144,5),(38168166435,5),(704645802,5)]
abbrev Vj:List E:=T 46892321515 3221226146 T4 F
abbrev Ys (k:ℕ) (s:J):Bool:=!N 46892321515 3221226146 43671095369 0xfffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev cC:List J:=((a4 46892321515 [] Vj).filter (X 0xfffffffffffffff 133152 141474 7)).map (fun l=>⟨true,0,Nat.sub 141474 (O l),l⟩)
abbrev T5:List (ℕ×ℕ):=[(56908537205,9),(57797512565,8),(40349356069,7),(40349358400,7),(22900987200,7),(620910949,7),(872631604,7),(55834791168,6),(87381,6),(52613553216,6)]
abbrev Vk:List E:=T 57797729653 5368845604 T5 F
abbrev Yt (k:ℕ) (s:J):Bool:=!N 57797729653 5368845604 52428884049 0xffffffffffffffffffffffff 585610922974906400 s.nb k s.ls s.pz s.ws
abbrev cD:List J:=((a4 57797729653 [] Vk).filter (X 0xffffffffffffffffffffffff 585610922974906400 640511877193541728 9)).map (fun l=>⟨true,0,Nat.sub 640511877193541728 (O l),l⟩)
abbrev T6:List (ℕ×ℕ):=[(855850227,8),(55616683200,8),(54526160000,7),(38168168675,7),(38168166435,5),(318846163,7),(54525955250,7),(822287473,6)]
abbrev Vl:List E:=T 55616683251 3221370018 T6 (B 4079)
abbrev Yu (k:ℕ) (s:J):Bool:=!N 55616683251 3221370018 52395313233 0x7ffffffffffffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev cE:List J:=((a4 55616683251 [] Vl).filter (X 0x7ffffffffffffffffffffffff 142971416741920 156305210353761 9)).map (fun l=>⟨true,0,Nat.sub 156305210353761 (O l),l⟩)
abbrev T7:List (ℕ×ℕ):=[(56706993460,7),(54525955250,7),(872418612,5)]
abbrev Vm:List E:=T 58888031670 6442452390 T7 (B 4079)
abbrev Yv (k:ℕ) (s:J):Bool:=!N 58888031670 6442452390 52445579280 0xffffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev cF:List J:=((a4 58888031670 [] Vm).filter (X 0xffffffffffffffff 133152 141344 7)).map (fun l=>⟨true,0,Nat.sub 141344 (O l),l⟩)
abbrev T8:List (ℕ×ℕ):=[(42530245095,8),(54525955250,7)]
abbrev Vn:List E:=T 59978550775 7516194214 T8 (B 4079)
abbrev Yw (k:ℕ) (s:J):Bool:=!N 59978550775 7516194214 52462356561 0x7ffffffffffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev cG:List J:=((a4 59978550775 [] Vn).filter (X 0x7ffffffffffffffffffffffff 2080 2144 8)).map (fun l=>⟨true,0,Nat.sub 2144 (O l),l⟩)
abbrev J1:List (ℕ×ℕ):=[(40349356069,9)]
abbrev Ge:List E:=T 59978776055 7516337574 J1 (B 2031)
abbrev Go (k:ℕ) (s:J):Bool:=!N 59978776055 7516337574 52462438481 0xfffffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hj:List J:=((a4 59978776055 [] Ge).filter (fun l=>d4 59978776055 [] l&&X 0xfffffffffffffffffffffffffffffffffffffff 32 34 11 l)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev J2:List (ℕ×ℕ):=[(25082033623,10),(59978776000,10),(922975735,10),(58888252854,10),(42530402343,9),(52613553265,9),(55616474355,9)]
abbrev Gf:List E:=T 59978776055 7516337574 J2 (B 3055)
abbrev Gp (k:ℕ) (s:J):Bool:=!N 59978776055 7516337574 52462438481 0xfffffffffffffffffffffffffffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev Hk:List J:=((a4 59978776055 [34905131040] Gf).filter (fun l=>d4 59978776055 [34905131040] l&&X 0xfffffffffffffffffffffffffffffffffffffff 2233928386592 2373548644449 11 l)).map (fun l=>⟨true,0,Nat.sub 2373548644449 (O l),l⟩)
abbrev J3:List (ℕ×ℕ):=[(40349356069,9)]
abbrev Gg:List E:=T 59978776055 7516337574 J3 (B 4015)
abbrev Gq (k:ℕ) (s:J):Bool:=!N 59978776055 7516337574 52462438481 0xfffffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hl:List J:=((a4 59978776055 [17452565520,34905131040] Gg).filter (fun l=>d4 59978776055 [17452565520,34905131040] l&&X 0xfffffffffffffffffffffffffffffffffffffff 32 34 11 l)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev J4:List (ℕ×ℕ):=[(25082033623,10),(58888252854,10),(42530402343,9),(59978776000,10),(57797729653,10),(922975735,10),(55616683251,10),(59978550775,9)]
abbrev J0:List E:=T 59978776055 7516337574 J4 (B 4079)
abbrev k8 (k:ℕ) (s:J):Bool:=!N 59978776055 7516337574 52462438481 0xfffffffffffffffffffffffffffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev K2:List J:=((a4 59978776055 [1090785345,17452565520,34905131040] J0).filter (fun l=>d4 59978776055 [1090785345,17452565520,34905131040] l&&X 0xfffffffffffffffffffffffffffffffffffffff 142971416741920 151837320030305 11 l)).map (fun l=>⟨true,0,Nat.sub 151837320030305 (O l),l⟩)
abbrev q1:List J:=[479,447,511].map (fun m=>let l:=w5 J0 m;⟨true,0,Nat.sub 151837320030305 (O l),l⟩)
abbrev y9:List J:=(q1.drop 2).flatMap (g8 59978776055 0xfffffffffffffffffffffffffffffffffffffff 142971416741920 10)
abbrev T9:List (ℕ×ℕ):=[(59978776055,12)]
abbrev Vo:List E:=T 59993193975 7522104742 T9 (B 4079)
abbrev Yx (k:ℕ) (s:J):Bool:=!N 59993193975 7522104742 52471089233 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev cH:List J:=((a4 59993193975 [] Vo).filter (X 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 12)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev U0:List (ℕ×ℕ):=[(9666036288,4)]
abbrev Vp:List E:=T 44034165353 1075839520 U0 (B 4021)
abbrev Yy (k:ℕ) (s:J):Bool:=!N 44034165353 1075839520 42958325833 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev cI:List J:=((a4 44034165353 [] Vp).filter (X 0xffffffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (O l),l⟩)
abbrev U1:List (ℕ×ℕ):=[(20805,4)]
abbrev Vq:List E:=T 87381 5380 U1 (B 4021)
abbrev Yz (k:ℕ) (s:J):Bool:=!N 87381 5380 82001 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev cJ:List J:=((a4 87381 [] Vq).filter (X 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev U2:List (ℕ×ℕ):=[(104000,4)]
abbrev Vr:List E:=T 104025 38400 U2 (B 4085)
abbrev Za (k:ℕ) (s:J):Bool:=!N 104025 38400 65625 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev cK:List J:=((a4 104025 [] Vr).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev U3:List (ℕ×ℕ):=[(87381,7),(104025,6),(54093,6)]
abbrev Vs:List E:=T 120669 38660 U3 (B 4021)
abbrev Zb (k:ℕ) (s:J):Bool:=!N 120669 38660 82009 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev cL:List J:=((a4 120669 [] Vs).filter (X 0xfffffffff 133152 141473 8)).map (fun l=>⟨true,0,Nat.sub 141473 (O l),l⟩)
abbrev U4:List (ℕ×ℕ):=[(79040,4)]
abbrev Vt:List E:=T 79059 13442 U4 (B 3967)
abbrev Zc (k:ℕ) (s:J):Bool:=!N 79059 13442 65617 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev cM:List J:=((a4 79059 [] Vt).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev U5:List (ℕ×ℕ):=[(3640,4)]
abbrev Vu:List E:=T 3770 1698 U5 F
abbrev Zd (k:ℕ) (s:J):Bool:=!N 3770 1698 2072 0x7fff 32 s.nb k s.ls s.pz s.ws
abbrev cN:List J:=((a4 3770 [] Vu).filter (X 0x7fff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev U6:List (ℕ×ℕ):=[(233016,7),(216372,7),(183084,6),(116508,6),(3900,5),(249600,5)]
abbrev Vv:List E:=T 249660 165668 U6 (B 4085)
abbrev Ze (k:ℕ) (s:J):Bool:=!N 249660 165668 83992 0x7ffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev cO:List J:=((a4 249660 [] Vv).filter (X 0x7ffffffff 34905131040 38177220705 8)).map (fun l=>⟨true,0,Nat.sub 38177220705 (O l),l⟩)
abbrev U7:List (ℕ×ℕ):=[(203840,4)]
abbrev Vw:List E:=T 203889 136224 U7 (B 3061)
abbrev Zf (k:ℕ) (s:J):Bool:=!N 203889 136224 67665 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev cP:List J:=((a4 203889 [] Vw).filter (X 0xfffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (O l),l⟩)
abbrev U8:List (ℕ×ℕ):=[(11811160779,6),(11995710144,6)]
abbrev Vx:List E:=T 11995710155 3221226114 U8 (B 3573)
abbrev Zg (k:ℕ) (s:J):Bool:=!N 11995710155 3221226114 8774484041 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev cQ:List J:=((a4 11995710155 [] Vx).filter (X 0x7ffffffff 2080 2145 7)).map (fun l=>⟨true,0,Nat.sub 2145 (O l),l⟩)
abbrev U9:List (ℕ×ℕ):=[(203889,8),(52613553216,8),(54525955250,8),(54526160000,8),(318846163,8),(20719862995,8)]
abbrev Vy:List E:=T 55616683251 3221370018 U9 (B 3061)
abbrev Zh (k:ℕ) (s:J):Bool:=!N 55616683251 3221370018 52395313233 0x7ffffffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev cR:List J:=((a4 55616683251 [] Vy).filter (X 0x7ffffffffffffffffffffffff 34905131040 38177487075 11)).map (fun l=>⟨true,0,Nat.sub 38177487075 (O l),l⟩)
abbrev V0:List (ℕ×ℕ):=[(11537196,5),(9586944,4)]
abbrev Vz:List E:=T 11717420 3310372 V0 (B 3829)
abbrev Zi (k:ℕ) (s:J):Bool:=!N 11717420 3310372 8407048 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev cS:List J:=((a4 11717420 [] Vz).filter (X 0xffffffff 2080 2274 7)).map (fun l=>⟨true,0,Nat.sub 2274 (O l),l⟩)
abbrev V1:List (ℕ×ℕ):=[(54080,4)]
abbrev Wa:List E:=T 54093 37636 V1 (B 3573)
abbrev Zj (k:ℕ) (s:J):Bool:=!N 54093 37636 16457 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev cT:List J:=((a4 54093 [] Wa).filter (X 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (O l),l⟩)
abbrev V2:List (ℕ×ℕ):=[(3461133,7)]
abbrev Wb:List E:=T 3461965 3183364 V2 (B 3573)
abbrev Zk (k:ℕ) (s:J):Bool:=!N 3461965 3183364 278601 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev cU:List J:=((a4 3461965 [] Wb).filter (X 0x7ffffffff 32 31 6)).map (fun l=>⟨true,0,Nat.sub 31 (O l),l⟩)
abbrev V3:List (ℕ×ℕ):=[(13962105664,8),(3461965,7),(13958644557,6)]
abbrev S6:List E:=T 13962105677 5371892484 V3 (B 3573)
abbrev v0 (k:ℕ) (s:J):Bool:=!N 13962105677 5371892484 8590213193 0x3fffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev X1:List J:=((a4 13962105677 [] S6).filter (X 0x3fffffffffffff 133152 145569 9)).map (fun l=>⟨true,0,Nat.sub 145569 (O l),l⟩)
abbrev x0:List J:=[31].map (fun m=>let l:=w5 S6 m;⟨true,0,Nat.sub 145569 (O l),l⟩)
abbrev z7:List J:=x0.flatMap (g8 13962105677 0x3fffffffffffff 133152 8)
abbrev V4:List (ℕ×ℕ):=[(39728447525,4)]
abbrev Wc:List E:=T 39728449893 5368709412 V4 (B 3829)
abbrev Zl (k:ℕ) (s:J):Bool:=!N 39728449893 5368709412 34359740481 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev cV:List J:=((a4 39728449893 [] Wc).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev V5:List (ℕ×ℕ):=[(39728449893,6),(47244643116,6),(13958644557,6)]
abbrev Wd:List E:=T 48318385005 5368709924 V5 (B 3829)
abbrev Zm (k:ℕ) (s:J):Bool:=!N 48318385005 5368709924 42949675081 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev cW:List J:=((a4 48318385005 [] Wd).filter (X 0xfffffffff 133152 141474 8)).map (fun l=>⟨true,0,Nat.sub 141474 (O l),l⟩)
abbrev V6:List (ℕ×ℕ):=[(57358,4)]
abbrev We:List E:=T 58254 41862 V6 (B 3829)
abbrev Zn (k:ℕ) (s:J):Bool:=!N 58254 41862 16392 0x3fff 32 s.nb k s.ls s.pz s.ws
abbrev cX:List J:=((a4 58254 [] We).filter (X 0x3fff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev V7:List (ℕ×ℕ):=[(158080,4)]
abbrev Wf:List E:=T 40802347392 6442590592 V7 (B 3963)
abbrev Zo (k:ℕ) (s:J):Bool:=!N 40802347392 6442590592 34359756800 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev cY:List J:=((a4 40802347392 [] Wf).filter (X 0x3ffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev V8:List (ℕ×ℕ):=[(7516221888,6),(40802347392,6)]
abbrev Wg:List E:=T 41876093376 7516336512 V8 (B 3963)
abbrev Zp (k:ℕ) (s:J):Bool:=!N 41876093376 7516336512 34359756864 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev cZ:List J:=((a4 41876093376 [] Wg).filter (X 0xffffffff 2080 2145 7)).map (fun l=>⟨true,0,Nat.sub 2145 (O l),l⟩)
abbrev V9:List (ℕ×ℕ):=[(7516221888,6),(20401173696,5)]
abbrev Wh:List E:=T 24696157632 7516206464 V9 (B 3963)
abbrev Zq (k:ℕ) (s:J):Bool:=!N 24696157632 7516206464 17179951168 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev dA:List J:=((a4 24696157632 [] Wh).filter (X 0xffffffff 2080 2209 7)).map (fun l=>⟨true,0,Nat.sub 2209 (O l),l⟩)
abbrev W0:List (ℕ×ℕ):=[(79059,6),(29127,5)]
abbrev Wi:List E:=T 95703 13702 W0 (B 3967)
abbrev Zr (k:ℕ) (s:J):Bool:=!N 95703 13702 82001 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev dB:List J:=((a4 95703 [] Wi).filter (X 0x7ffffffff 2080 2209 7)).map (fun l=>⟨true,0,Nat.sub 2209 (O l),l⟩)
abbrev W1:List (ℕ×ℕ):=[(162279,8),(224694,8),(212211,8),(95703,8)]
abbrev Wj:List E:=T 228855 144806 W1 (B 3963)
abbrev Zs (k:ℕ) (s:J):Bool:=!N 228855 144806 84049 0x3fffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev dC:List J:=((a4 228855 [] Wj).filter (X 0x3fffffffffffff 8521760 8788065 9)).map (fun l=>⟨true,0,Nat.sub 8788065 (O l),l⟩)
abbrev W2:List (ℕ×ℕ):=[(45097159338,6),(11811160779,6),(37580966115,6)]
abbrev Wk:List E:=T 46170901227 3221226146 W2 (B 3967)
abbrev Zt (k:ℕ) (s:J):Bool:=!N 46170901227 3221226146 42949675081 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev dD:List J:=((a4 46170901227 [] Wk).filter (X 0xfffffffff 133152 137313 7)).map (fun l=>⟨true,0,Nat.sub 137313 (O l),l⟩)
abbrev J5:List (ℕ×ℕ):=[(54760836339,9)]
abbrev Gh:List E:=T 59056029175 7516337574 J5 (B 3935)
abbrev Gr (k:ℕ) (s:J):Bool:=!N 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hm:List J:=((a4 59056029175 [] Gh).filter (fun l=>d4 59056029175 [] l&&X 0xffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev J6:List (ℕ×ℕ):=[(228855,10)]
abbrev Gi:List E:=T 59056029175 7516337574 J6 (B 3963)
abbrev Gs (k:ℕ) (s:J):Bool:=!N 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Hn:List J:=((a4 59056029175 [67645734912] Gi).filter (fun l=>d4 59056029175 [67645734912] l&&X 0xffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨true,0,Nat.sub 32 (O l),l⟩)
abbrev J7:List (ℕ×ℕ):=[(54760836339,9)]
abbrev Gj:List E:=T 59056029175 7516337574 J7 (B 3966)
abbrev Gt (k:ℕ) (s:J):Bool:=!N 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ho:List J:=((a4 59056029175 [258048,67645734912] Gj).filter (fun l=>d4 59056029175 [258048,67645734912] l&&X 0xffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev J8:List (ℕ×ℕ):=[(212211,8),(54760836339,8),(57982283136,8),(95703,8),(162279,7),(54761045184,8),(24696157632,7),(41876093376,7),(224694,7),(37580966115,6),(20401095891,6),(53687094450,6)]
abbrev Gk:List E:=T 59056029175 7516337574 J8 (B 3967)
abbrev Gu (k:ℕ) (s:J):Bool:=!N 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 2398662340505216616480 s.nb k s.ls s.pz s.ws
abbrev Hp:List J:=((a4 59056029175 [63,258048,67645734912] Gk).filter (fun l=>d4 59056029175 [63,258048,67645734912] l&&X 0xffffffffffffffffffffffff 2398662340505216616480 2698494847124461201570 10 l)).map (fun l=>⟨true,0,Nat.sub 2698494847124461201570 (O l),l⟩)
abbrev W3:List (ℕ×ℕ):=[(46182170667,8),(46170901227,8),(37590138915,6),(11012778,5),(11814044352,5)]
abbrev Wl:List E:=T 46182173419 3223847586 W3 (B 3967)
abbrev Zu (k:ℕ) (s:J):Bool:=!N 46182173419 3223847586 42958325833 0xffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev dE:List J:=((a4 46182173419 [] Wl).filter (X 0xffffffffffffffff 545392672 596518944 8)).map (fun l=>⟨true,0,Nat.sub 596518944 (O l),l⟩)
abbrev W4:List (ℕ×ℕ):=[(158080,4)]
abbrev Wm:List E:=T 158118 139686 W4 (B 4085)
abbrev Zv (k:ℕ) (s:J):Bool:=!N 158118 139686 18432 0x3fff 32 s.nb k s.ls s.pz s.ws
abbrev dF:List J:=((a4 158118 [] Wm).filter (X 0x3fff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev W5:List (ℕ×ℕ):=[(3250,4)]
abbrev Wn:List E:=T 208050 140450 W5 (B 4085)
abbrev Zw (k:ℕ) (s:J):Bool:=!N 208050 140450 67600 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev dG:List J:=((a4 208050 [] Wn).filter (X 0x3ffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (O l),l⟩)
abbrev W6:List (ℕ×ℕ):=[(216372,7),(158118,6),(208050,6)]
abbrev Wo:List E:=T 224694 140710 W6 (B 4085)
abbrev Zx (k:ℕ) (s:J):Bool:=!N 224694 140710 83984 0xffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev dH:List J:=((a4 224694 [] Wo).filter (X 0xffffffff 133152 137312 7)).map (fun l=>⟨true,0,Nat.sub 137312 (O l),l⟩)
abbrev W7:List (ℕ×ℕ):=[(249660,9),(224694,8),(241338,8),(174762,6),(158118,6)]
abbrev Wp:List E:=T 257982 173990 W7 (B 4085)
abbrev Zy (k:ℕ) (s:J):Bool:=!N 257982 173990 83992 0x3ffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev dI:List J:=((a4 257982 [] Wp).filter (X 0x3ffffffffffff 545392672 596514912 9)).map (fun l=>⟨true,0,Nat.sub 596514912 (O l),l⟩)
abbrev W8:List (ℕ×ℕ):=[(13578291,8),(212211,8),(13110450,5),(5059776,5),(13315200,5)]
abbrev Wq:List E:=T 13581555 4863138 W8 (B 3967)
abbrev Zz (k:ℕ) (s:J):Bool:=!N 13581555 4863138 8718417 0x7fffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev dJ:List J:=((a4 13581555 [] Wq).filter (X 0x7fffffffffffffff 545392672 596523040 8)).map (fun l=>⟨true,0,Nat.sub 596523040 (O l),l⟩)
abbrev W9:List (ℕ×ℕ):=[(257982,10)]
abbrev Wr:List E:=T 16510910 8038310 W9 (B 4085)
abbrev aA (k:ℕ) (s:J):Bool:=!N 16510910 8038310 8472600 0xfffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev dK:List J:=((a4 16510910 [] Wr).filter (X 0xfffffffffffffffffffff 32 31 9)).map (fun l=>⟨true,0,Nat.sub 31 (O l),l⟩)
abbrev X0:List (ℕ×ℕ):=[(52613553216,7),(203889,7),(52613352561,6)]
abbrev Ws:List E:=T 52613553265 1073878048 X0 (B 4085)
abbrev aB (k:ℕ) (s:J):Bool:=!N 52613553265 1073878048 51539675217 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev dL:List J:=((a4 52613553265 [] Ws).filter (X 0x7ffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (O l),l⟩)
abbrev K5:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Ie:List E:=T 68719476735 7524235174 K5 (B 2015)
abbrev K6:List (ℕ×ℕ):=[(59993193975,13)]
abbrev If:List E:=T 68719476735 7524235174 K6 (B 2031)
abbrev K7:List (ℕ×ℕ):=[(52626197617,8),(64424759040,9),(44034165353,8),(249660,9)]
abbrev Ig:List E:=T 68719476735 7524235174 K7 (B 2037)
abbrev K8:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Ih:List E:=T 68719476735 7524235174 K8 (B 2039)
abbrev K9:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Ii:List E:=T 68719476735 7524235174 K9 (B 2043)
abbrev L3:List (ℕ×ℕ):=[(249660,9)]
abbrev Ij:List E:=T 68719476735 7524235174 L3 (B 2045)
abbrev L4:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Ik:List E:=T 68719476735 7524235174 L4 (B 2046)
abbrev L6:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Il:List E:=T 68719476735 7524235174 L6 (B 2047)
abbrev L9:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Im:List E:=T 68719476735 7524235174 L9 (B 3039)
abbrev M0:List (ℕ×ℕ):=[(59993193975,13)]
abbrev In:List E:=T 68719476735 7524235174 M0 (B 3055)
abbrev M1:List (ℕ×ℕ):=[(55616683251,12)]
abbrev Io:List E:=T 68719476735 7524235174 M1 (B 3061)
abbrev M2:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Ip:List E:=T 68719476735 7524235174 M2 (B 3063)
abbrev M3:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Iq:List E:=T 68719476735 7524235174 M3 (B 3067)
abbrev M4:List (ℕ×ℕ):=[(249660,9)]
abbrev Ir:List E:=T 68719476735 7524235174 M4 (B 3069)
abbrev M5:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Is:List E:=T 68719476735 7524235174 M5 (B 3070)
abbrev M6:List (ℕ×ℕ):=[(65514491965,11)]
abbrev It:List E:=T 68719476735 7524235174 M6 (B 3071)
abbrev M7:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Iu:List E:=T 68719476735 7524235174 M7 (B 3551)
abbrev M8:List (ℕ×ℕ):=[(738380588,9)]
abbrev Iv:List E:=T 68719476735 7524235174 M8 (B 3567)
abbrev M9:List (ℕ×ℕ):=[(13962105677,10)]
abbrev Iw:List E:=T 68719476735 7524235174 M9 (B 3573)
abbrev N0:List (ℕ×ℕ):=[(15974460,9)]
abbrev Ix:List E:=T 68719476735 7524235174 N0 (B 3575)
abbrev N1:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Iy:List E:=T 68719476735 7524235174 N1 (B 3579)
abbrev N2:List (ℕ×ℕ):=[(65498505085,11)]
abbrev Iz:List E:=T 68719476735 7524235174 N2 (B 3581)
abbrev N3:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Ja:List E:=T 68719476735 7524235174 N3 (B 3582)
abbrev N4:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Jb:List E:=T 68719476735 7524235174 N4 (B 3583)
abbrev N5:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Jc:List E:=T 68719476735 7524235174 N5 (B 3807)
abbrev N6:List (ℕ×ℕ):=[(59993193975,13)]
abbrev Jd:List E:=T 68719476735 7524235174 N6 (B 3823)
abbrev N7:List (ℕ×ℕ):=[(31146233856,9),(48330362925,10),(56908320117,9),(15974460,9)]
abbrev Je:List E:=T 68719476735 7524235174 N7 (B 3829)
abbrev N8:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Jf:List E:=T 68719476735 7524235174 N8 (B 3831)
abbrev N9:List (ℕ×ℕ):=[(65498505085,11)]
abbrev Jg:List E:=T 68719476735 7524235174 N9 (B 3835)
abbrev O0:List (ℕ×ℕ):=[(249660,9)]
abbrev Jh:List E:=T 68719476735 7524235174 O0 (B 3837)
abbrev O1:List (ℕ×ℕ):=[(65498505085,11)]
abbrev Ji:List E:=T 68719476735 7524235174 O1 (B 3838)
abbrev O2:List (ℕ×ℕ):=[(65498505085,11)]
abbrev Jj:List E:=T 68719476735 7524235174 O2 (B 3839)
abbrev O3:List (ℕ×ℕ):=[(59056029175,11)]
abbrev Jk:List E:=T 68719476735 7524235174 O3 (B 3935)
abbrev O4:List (ℕ×ℕ):=[(59978776055,12)]
abbrev Jl:List E:=T 68719476735 7524235174 O4 (B 3951)
abbrev O5:List (ℕ×ℕ):=[(46182173419,9),(33294249984,10),(54774205683,9),(13581555,9),(54774414528,9),(16510910,10)]
abbrev Jm:List E:=T 68719476735 7524235174 O5 (B 3957)
abbrev O6:List (ℕ×ℕ):=[(6123543,8),(46182170667,8),(54774411264,8),(54774202419,8),(57996435456,8),(13578291,8)]
abbrev Jn:List E:=T 68719476735 7524235174 O6 (B 3959)
abbrev O7:List (ℕ×ℕ):=[(59056029175,11)]
abbrev Jo:List E:=T 68719476735 7524235174 O7 (B 3963)
abbrev O8:List (ℕ×ℕ):=[(59056029175,11)]
abbrev Jp:List E:=T 68719476735 7524235174 O8 (B 3965)
abbrev O9:List (ℕ×ℕ):=[(59056029175,11)]
abbrev Jq:List E:=T 68719476735 7524235174 O9 (B 3966)
abbrev P0:List (ℕ×ℕ):=[(59056029175,11)]
abbrev Jr:List E:=T 68719476735 7524235174 P0 (B 3967)
abbrev P1:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Js:List E:=T 68719476735 7524235174 P1 (B 3999)
abbrev P2:List (ℕ×ℕ):=[(59993193975,13)]
abbrev Jt:List E:=T 68719476735 7524235174 P2 (B 4015)
abbrev P3:List (ℕ×ℕ):=[(48318569325,10),(52626197617,8),(120669,9),(31138633536,9)]
abbrev Ju:List E:=T 68719476735 7524235174 P3 (B 4021)
abbrev P4:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Jv:List E:=T 68719476735 7524235174 P4 (B 4023)
abbrev P5:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Jw:List E:=T 68719476735 7524235174 P5 (B 4027)
abbrev P6:List (ℕ×ℕ):=[(65498505085,11)]
abbrev Jx:List E:=T 68719476735 7524235174 P6 (B 4029)
abbrev P7:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Jy:List E:=T 68719476735 7524235174 P7 (B 4030)
abbrev P8:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Jz:List E:=T 68719476735 7524235174 P8 (B 4031)
abbrev P9:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Ka:List E:=T 68719476735 7524235174 P9 (B 4063)
abbrev Q0:List (ℕ×ℕ):=[(59993193975,13)]
abbrev Kb:List E:=T 68719476735 7524235174 Q0 (B 4079)
abbrev Q1:List (ℕ×ℕ):=[(52626395185,9),(15974460,9),(31138633536,9),(48330362925,10)]
abbrev C9:List E:=T 68719476735 7524235174 Q1 (B 4085)
abbrev e7:List J:=g8 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 12 ⟨true,0,Nat.sub 9324836 (O C9),C9⟩
abbrev Q2:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Kc:List E:=T 68719476735 7524235174 Q2 (B 4087)
abbrev Q3:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Kd:List E:=T 68719476735 7524235174 Q3 (B 4091)
abbrev Q4:List (ℕ×ℕ):=[(65498505085,11)]
abbrev Ke:List E:=T 68719476735 7524235174 Q4 (B 4093)
abbrev Q5:List (ℕ×ℕ):=[(65514491965,11)]
abbrev Kf:List E:=T 68719476735 7524235174 Q5 (B 4094)
abbrev Q6:List (ℕ×ℕ):=[(65498505085,11)]
abbrev Kg:List E:=T 68719476735 7524235174 Q6 (B 4095)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oO:Z 3640 1568 2072 0x1ff 0 0 3 Bu=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oP:Z 203889 136224 67665 0xfffff 32 34 6 y1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oQ:Z 44023417449 1073742368 42949675081 0x3ffff 0 0 5 Bv=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR:Z 52613553265 1073878048 51539675217 0x7ffffffff 133152 141409 8 Bw=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oS:Z 2730 674 2056 0xff 0 0 3 Bx=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iW:Z 13958697792 5368746752 8589951040 0x3ffff 32 35 7 Aa=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iX:Z 44023417449 1073742368 42949675081 0x3ffff 0 0 7 Ab=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iY:Z 54093 37636 16457 0xfffff 32 33 5 Ac=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iZ:Z 39728601445 5368844580 34359756865 0x7ffffffff 2080 2145 7 Ad=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jA:Z 79059 13442 65617 0xfffff 32 33 5 Ae=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jB:Z 183084 164644 18440 0x3ffff 32 33 5 Af=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uk:Z 48318569325 5368877860 42949691465 0x7fffffffffffffff 32 33 9 Q7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ul:Z 48318569325 5368877860 42949691465 0x7fffffffffffffff 32 33 9 Q8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Um:Z 48318569325 5368877860 42949691465 0x7fffffffffffffff 9150170671482912 10007999171934433 9 Q9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jC:Z 87381 5380 82001 0xfffff 32 33 5 Ag=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jD:Z 220533 136484 84049 0xfffffffff 8521760 8788065 7 Ah=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jE:Z 187245 168740 18505 0x7ffffffff 2080 2080 6 Ai=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jF:Z 48318569325 5368877860 42949691465 0x7fffffffffffffff 2233928386592 2373531867233 8 Aj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jG:Z 216372 132388 83984 0xfffff 32 34 6 Ak=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jH:Z 104025 38400 65625 0xfffff 32 32 4 Al=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jI:Z 31138631709 5368745988 25769885721 0x7ffffffff 2080 2144 6 Am=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un:Z 61203521145 1073911328 60129609817 0x7fffffffffffffff 8521760 9054369 8 R0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uo:Z 61203521145 1073911328 60129609817 0x7fffffffffffffff 8521760 9054369 8 R1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Up:Z 61203521145 1073911328 60129609817 0x7fffffffffffffff 9150170671482912 10012464847136865 8 R2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uq:Z 65498505085 5368878884 60129626201 0xfffffffffffffffffffffffff 32 33 10 R3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ur:Z 65498505085 5368878884 60129626201 0xfffffffffffffffffffffffff 32 32 10 R4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Us:Z 65498505085 5368878884 60129626201 0xfffffffffffffffffffffffff 32 32 10 R5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ut:Z 65498505085 5368878884 60129626201 0xfffffffffffffffffffffffff 32 32 10 R6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uu:Z 65498505085 5368878884 60129626201 0xfffffffffffffffffffffffff 153514389792333863454752 172703688516375595587746 10 R7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jJ:Z 218157888 37632 218120256 0xfffff 32 33 5 An=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK:Z 738380588 164644 738215944 0xfffffffff 32 34 8 Ao=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jL:Z 42530404800 7516336512 35014068288 0xffffffffffffffff 2080 2210 8 Ap=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM:Z 218157901 37636 218120265 0x7ffffffff 32 33 7 Aq=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jN:Z 318846163 13442 318832721 0x7ffffffff 32 33 6 Ar=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jO:Z 25082032151 7516205062 17565827089 0x7fffffffffffffff 2080 2145 6 As=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uv:Z 25082033623 7516206470 17565827153 0xfffffffffffffffffffffffff 32 32 9 R8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uw:Z 25082033623 7516206470 17565827153 0xfffffffffffffffffffffffff 32 33 9 R9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ux:Z 25082033623 7516206470 17565827153 0xfffffffffffffffffffffffff 34905131040 39267739810 9 S0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jP:Z 29127 12678 16449 0x3ffff 32 32 4 At=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jQ:Z 62415 45958 16457 0xffffffff 2080 2144 6 Au=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jR:Z 251720655 45958 251674697 0xffffffffffffffff 8521760 9054240 7 Av=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jS:Z 95703 13702 82001 0x7ffffffff 32 32 6 Aw=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jT:Z 352408917 5380 352403537 0xffffffff 32 31 5 Ax=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jU:Z 385971671 13702 385957969 0x7fffffffffffffff 8521760 9050272 7 Ay=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wt:Z 228855 144806 84049 0x3fffffffffffff 545392672 562436192 8 S7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wu:Z 922975735 144806 922830929 0x7ffffffffffffffffffffffff 585610922974906400 658240542232418401 9 S8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wv:Z 56908533813 5368844324 51539689489 0xfffffffff 8521760 8788064 6 S9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ww:Z 771943342 172966 771770376 0x7fffffffffffffff 2233928386592 2443359172833 8 T0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wx:Z 53435436145 1073742880 52361693265 0x7ffffff 32 32 6 T1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wy:Z 57797512565 5368710436 52428802129 0xfffffffffffffff 133152 137313 8 T2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wz:Z 56908537205 5368845604 51539691601 0xffffffffffffffff 2080 2080 8 T3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xa:Z 46892321515 3221226146 43671095369 0xfffffffffffffff 133152 141474 7 T4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xb:Z 57797729653 5368845604 52428884049 0xffffffffffffffffffffffff 585610922974906400 640511877193541728 9 T5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xc:Z 55616683251 3221370018 52395313233 0x7ffffffffffffffffffffffff 142971416741920 156305210353761 9 T6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xd:Z 58888031670 6442452390 52445579280 0xffffffffffffffff 133152 141344 7 T7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xe:Z 59978550775 7516194214 52462356561 0x7ffffffffffffffffffffffff 2080 2144 8 T8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mz:Z 59978776055 7516337574 52462438481 0xfffffffffffffffffffffffffffffffffffffff 32 34 11 J1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Na:Z 59978776055 7516337574 52462438481 0xfffffffffffffffffffffffffffffffffffffff 2233928386592 2373548644449 11 J2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nb:Z 59978776055 7516337574 52462438481 0xfffffffffffffffffffffffffffffffffffffff 32 34 11 J3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nc:Z 59978776055 7516337574 52462438481 0xfffffffffffffffffffffffffffffffffffffff 142971416741920 151837320030305 11 J4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xf:Z 59993193975 7522104742 52471089233 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 12 T9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xg:Z 44034165353 1075839520 42958325833 0xffffffff 32 35 7 U0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xh:Z 87381 5380 82001 0xfffff 32 34 6 U1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xi:Z 104025 38400 65625 0xfffff 32 33 5 U2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xj:Z 120669 38660 82009 0xfffffffff 133152 141473 8 U3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xk:Z 79059 13442 65617 0xfffff 32 33 5 U4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xl:Z 3770 1698 2072 0x7fff 32 32 4 U5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xm:Z 249660 165668 83992 0x7ffffffff 34905131040 38177220705 8 U6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xn:Z 203889 136224 67665 0xfffff 32 35 7 U7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xo:Z 11995710155 3221226114 8774484041 0x7ffffffff 2080 2145 7 U8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xp:Z 55616683251 3221370018 52395313233 0x7ffffffffffffffffffffffff 34905131040 38177487075 11 U9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xq:Z 11717420 3310372 8407048 0xffffffff 2080 2274 7 V0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xr:Z 54093 37636 16457 0xfffff 32 34 6 V1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xs:Z 3461965 3183364 278601 0x7ffffffff 32 31 6 V2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xt:Z 13962105677 5371892484 8590213193 0x3fffffffffffff 133152 145569 9 V3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xu:Z 39728449893 5368709412 34359740481 0xfffff 32 33 5 V4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xv:Z 48318385005 5368709924 42949675081 0xfffffffff 133152 141474 8 V5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xw:Z 58254 41862 16392 0x3fff 32 33 5 V6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xx:Z 40802347392 6442590592 34359756800 0x3ffff 32 33 5 V7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xy:Z 41876093376 7516336512 34359756864 0xffffffff 2080 2145 7 V8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xz:Z 24696157632 7516206464 17179951168 0xffffffff 2080 2209 7 V9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ya:Z 95703 13702 82001 0x7ffffffff 2080 2209 7 W0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yb:Z 228855 144806 84049 0x3fffffffffffff 8521760 8788065 9 W1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yc:Z 46170901227 3221226146 42949675081 0xfffffffff 133152 137313 7 W2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nd:Z 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 32 33 10 J5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nf:Z 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 32 32 10 J6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ng:Z 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 32 33 10 J7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nh:Z 59056029175 7516337574 51539691601 0xffffffffffffffffffffffff 2398662340505216616480 2698494847124461201570 10 J8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yd:Z 46182173419 3223847586 42958325833 0xffffffffffffffff 545392672 596518944 8 W3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ye:Z 158118 139686 18432 0x3fff 32 33 5 W4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yf:Z 208050 140450 67600 0x3ffff 32 33 5 W5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yg:Z 224694 140710 83984 0xffffffff 133152 137312 7 W6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yh:Z 257982 173990 83992 0x3ffffffffffff 545392672 596514912 9 W7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yi:Z 13581555 4863138 8718417 0x7fffffffffffffff 545392672 596523040 8 W8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yj:Z 16510910 8038310 8472600 0xfffffffffffffffffffff 32 31 9 W9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yk:Z 52613553265 1073878048 51539675217 0x7ffffffff 133152 141409 8 X0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kv:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 K5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kw:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 K6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kx:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9591077 13 K7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ky:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 K8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kz:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 K9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma La:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 L3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lb:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 L4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lc:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 L6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ld:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 L9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Le:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 M0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lf:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 M1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lg:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 M2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lh:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 M3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Li:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 M4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lj:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 M5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lk:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 M6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ll:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 M7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lm:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 M8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ln:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 M9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lo:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 N0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lp:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lq:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lr:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ls:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lt:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lu:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 N6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lv:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9586916 13 N7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lw:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lx:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 N9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ly:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 O0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lz:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ma:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mb:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mc:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 O4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Md:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 38194530532 13 O5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Me:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 40359057765 13 O6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mf:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mg:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mh:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 O9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mi:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mj:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mk:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 P2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ml:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9587043 13 P3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mm:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mn:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mo:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mp:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mq:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mr:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ms:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 Q0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mt:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9324836 13 Q1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mu:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mv:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mw:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mx:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma My:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 Q6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o9:(((U [(10,11),(11,9),(11,4),(10,5),(9,17),(5,16),(4,12),(3,6)] 203840 3640 F F&&U [(0,12),(12,5),(6,11),(12,17),(11,4),(6,16),(5,35),(4,34),(0,30)] 52613553216 203889 (B 3071) (B 4085))&&(U [(11,16),(5,12),(4,6)] 203889 203889 (B 3071) (B 4085)&&U [(11,34),(11,33),(9,10),(5,30),(3,6),(3,4)] 52613352561 44023417449 (B 3071) (B 4085)))&&((U [(11,33),(9,32),(7,30),(5,15),(3,14),(1,12)] 13958696960 2730 F F&&U [(11,35),(9,30),(6,33),(0,3)] 44023417449 44023417449 (B 2037) (B 2015))&&(U [(10,11),(11,15),(10,14),(9,12),(0,4),(2,5),(0,3)] 53261 3640 F F&&U [(6,8),(6,9),(8,12),(12,35),(12,15),(9,32),(8,2),(6,3),(3,30),(2,17),(0,11)] 39728601408 54093 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p0:(((U [(15,17),(3,11),(3,9),(3,5),(2,8),(0,6)] 153957 54093 F F&&U [(7,9),(11,16),(7,5),(9,13),(7,1),(1,3),(5,12),(3,10),(1,6)] 79040 2730 F F)&&(U [(16,33),(13,32),(12,30),(9,10),(7,8),(3,4),(1,2)] 13958644557 79059 (B 4085) (B 4085)&&U [(7,8),(1,2)] 2860 2730 F F))&&((U [(14,17),(17,33),(15,8),(14,11),(11,32),(9,2),(8,5),(2,3),(5,30),(3,12),(2,6)] 13958697792 183084 F F&&U [(0,4),(4,1),(1,35),(0,33),(4,32),(6,11),(6,10),(6,7),(7,9),(6,8),(4,12),(4,5),(1,16),(0,13),(1,3),(0,2)] 47244643116 79059 (B 4085) (B 4085))&&(U [(0,3),(3,2),(2,12),(12,35),(0,6),(6,33),(3,32),(2,17),(0,11)] 47244823296 54093 F F&&((B 4085)).all (fun a=>a==34905131040||((B 2037)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p3:(((((B 4085)).all (fun a=>a==8726282760||((B 3573)).contains a)&&U [(17,32),(11,33),(8,15),(5,30),(3,6),(2,12)] 48318569325 48318569325 (B 3583) (B 4085))&&(U [(12,15),(11,35),(9,30),(8,32),(6,33),(0,3)] 48318569325 48318569325 (B 4063) (B 4085)&&U [(33,35),(15,17),(5,9),(3,11),(2,8),(0,6)] 48318569325 48318569325 (B 4094) (B 4085)))&&((U [(2,17),(2,3),(0,16),(2,14),(0,12),(2,11),(3,15),(0,10),(3,8),(0,6),(3,5),(2,9),(0,4)] 216372 54093 F F&&U [(4,3),(3,16),(4,14),(4,9),(3,11),(5,12),(4,8),(3,6)] 87360 3640 F F)&&(U [(8,17),(8,14),(10,12),(8,11),(6,16),(2,5),(0,4)] 203889 87381 F F&&U [(0,5),(12,17),(6,11),(5,35),(4,34),(2,32),(0,30)] 56908537152 220533 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4:(((U [(6,0),(0,12),(12,35),(8,17),(6,33),(5,9),(2,15),(0,32)] 47244823340 187245 F F&&U [(11,17),(17,33),(11,32),(8,15),(5,30),(3,6),(2,12)] 13958697805 187245 F F)&&(U [(11,17),(11,5),(17,8),(8,35),(8,2),(11,6),(5,32),(8,12),(6,0),(5,9),(0,30),(2,15),(0,3)] 39728601445 187245 F F&&U [(6,11),(11,9),(12,17),(12,15),(11,0),(9,5),(8,2),(6,3),(5,35),(3,33),(2,32),(0,30)] 48318569280 187245 F F))&&((U [(6,9),(12,15),(9,33),(8,32),(6,30),(0,3)] 13958696973 54093 F F&&U [(3,15),(15,12),(12,35),(0,33),(2,32),(3,17),(0,9),(3,6),(2,8),(0,5)] 47244820524 54093 F F)&&(U [(5,4),(4,3),(3,17),(3,9),(5,16),(4,14),(3,8)] 216320 3640 F F&&U [(16,4),(4,10),(10,34),(16,14),(4,2),(14,33),(4,8),(2,30),(10,17),(4,5),(8,15),(2,11),(5,12),(4,9),(2,6)] 26843649600 216372 (B 4031) (B 4085))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p5:(((U [(4,13),(16,35),(13,33),(4,7),(10,30),(7,17),(1,15),(4,12),(4,5),(1,0),(1,3),(0,6)] 44023582761 79059 (B 4031) (B 4085)&&U [(33,3),(3,35),(9,5),(3,11),(5,30),(3,0),(0,6)] 44023417449 44023417449 (B 4031) (B 4085))&&(U [(14,2),(14,15),(8,17),(8,5),(8,9),(5,10),(2,16),(2,4),(2,3)] 233016 216372 (B 2047) (B 4085)&&U [(11,35),(11,34),(11,6),(5,30),(5,10),(6,0),(5,9),(0,33),(0,4),(0,3)] 52613352561 44023417449 (B 2047) (B 4085)))&&((U [(6,0),(6,12),(0,35),(6,1),(12,33),(12,13),(1,30),(7,17),(6,15),(1,10),(1,5),(1,4),(1,3),(0,16)] 44023582761 79059 (B 2047) (B 4085)&&U [(4,0),(4,2),(2,10),(0,6),(6,35),(10,8),(0,16),(10,12),(8,34),(6,14),(4,30),(2,17),(0,11)] 52613553216 87381 F F)&&(U [(11,16),(9,5),(9,1),(7,15),(1,3),(5,12),(3,10),(1,6)] 104000 2730 F F&&U [(3,15),(15,34),(4,16),(3,10),(10,32),(9,30),(4,14),(4,0),(3,2),(2,12),(0,6)] 22548664341 104025 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p6:(((U [(4,34),(16,35),(16,17),(17,12),(16,0),(0,30),(12,10),(11,14),(10,2),(2,32),(0,15),(4,3),(3,33),(2,9),(0,5)] 60129775160 31138631709 F F&&U [(15,30),(10,9),(10,2),(9,32),(2,14),(3,34),(2,6),(0,16)] 26843649625 31138631709 F F)&&(U [(0,3),(3,2),(2,6),(6,34),(0,8),(0,12),(9,15),(8,33),(6,14),(3,30),(2,16),(0,10)] 26843649600 54093 F F&&U [(8,17),(6,16),(8,14),(6,12),(9,15),(8,11),(6,10),(2,5),(0,4)] 233016 54093 F F))&&((U [(4,3),(4,5),(3,34),(3,11),(5,33),(4,30),(3,6)] 26843547200 3640 F F&&U [(16,4),(16,10),(4,15),(16,3),(15,35),(3,9),(10,34),(9,30),(4,17),(3,12),(4,0),(3,5),(0,6)] 52613550129 104025 F F)&&((F).all (fun a=>a==34905131040||((B 2047)).contains a)&&(F).all (fun a=>a==1090785345||((B 4031)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p7:(((U [(14,17),(17,15),(17,8),(15,35),(14,11),(8,9),(11,32),(9,30),(8,12),(2,5),(0,3)] 39728599077 183084 F F&&U [(6,8),(8,34),(6,3),(0,2),(0,12),(9,32),(8,15),(6,14),(3,30),(2,16),(0,10)] 22548665664 54093 F F)&&((F).all (fun a=>a==63||((B 4094)).contains a)&&(F).all (fun a=>a==67645734912||((B 4063)).contains a)))&&(((F).all (fun a=>a==8726282760||((B 3583)).contains a)&&(F).all (fun a=>a==17452565520||((B 3071)).contains a))&&(U [(11,23),(10,22),(9,21),(8,20),(6,18)] 65514491965 65498505085 F F&&U [(7,11),(11,15),(9,1),(1,5),(7,14),(1,3),(5,12),(3,8),(1,6)] 54080 2730 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p8:(((U [(24,29),(12,17),(6,11)] 738380544 218157888 (B 3567) (B 3567)&&U [(3,2),(2,27),(27,35),(2,29),(2,26),(2,9),(5,32),(3,11),(11,30),(9,24),(8,12),(5,15),(3,0),(2,17),(0,14)] 40349356069 738380588 (B 2031) (B 3567))&&(U [(12,26),(14,35),(26,24),(14,27),(24,32),(15,31),(14,6),(6,9),(12,29),(9,25),(8,17),(6,13)] 41439879168 218157888 (B 3951) (B 3567)&&U [(25,27),(13,15),(7,9)] 117469632 218157888 (B 3951) (B 3567)))&&((U [(34,35),(30,32),(28,29),(24,26),(16,11),(11,10),(10,17),(8,12),(7,13),(6,14)] 25082033600 42530404800 (B 3951) (B 3951)&&U [(9,8),(6,24),(24,34),(24,27),(24,26),(8,32),(6,3),(0,2),(0,12),(9,30),(8,15),(6,14),(3,28),(2,16),(0,10)] 22900987200 218157901 (B 3823) (B 3567))&&(U [(4,3),(4,0),(3,28),(3,15),(0,25),(0,9),(4,24),(3,13),(0,7)] 318846144 104025 F F&&U [(0,28),(28,30),(30,12),(28,4),(12,34),(4,16),(16,3),(12,26),(0,33),(12,15),(3,2),(2,32),(0,14),(4,24),(3,10),(2,8),(0,6)] 22900987200 31138631709 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p9:(((U [(4,3),(4,0),(3,26),(0,25),(3,16),(0,15),(4,24),(3,14),(0,13),(4,2),(3,1),(2,10),(1,9),(0,6)] 117469191 104025 F F&&U [(16,34),(13,31),(12,30)] 20719862995 318846163 (B 4079) (B 4079))&&(U [(4,3),(3,0),(0,26),(4,25),(0,16),(4,15),(3,24),(0,14),(3,10),(0,9),(4,13),(3,8),(0,7)] 117469632 104025 F F&&((B 4079)).all (fun a=>a==4363141380||((B 3823)).contains a)))&&((((B 4079)).all (fun a=>a==2181570690||((B 3951)).contains a)&&U [(11,14),(5,12),(5,8),(8,10),(5,4),(5,6),(4,2),(2,9),(0,3)] 20805 3640 F F)&&(U [(26,24),(27,34),(26,16),(24,4),(16,8),(8,32),(8,2),(9,30),(8,12),(4,0),(4,6),(0,33),(2,15),(0,3)] 218157901 31138631709 F F&&U [(4,3),(0,27),(3,12),(0,16),(3,15),(12,26),(4,25),(0,14),(3,13),(4,2),(3,6),(2,10),(0,9),(0,1)] 234938382 104025 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q0:(((U [(27,29),(15,17),(3,11),(3,9),(3,5),(2,8),(1,7),(0,6)] 654473703 251720655 F F&&U [(26,29),(26,27),(24,28),(2,17),(2,3),(0,16),(2,14),(0,12),(2,11),(3,15),(1,13),(0,10),(3,8),(0,6),(3,5),(2,9),(1,7),(0,4)] 906194358 251720655 F F)&&(U [(26,29),(24,28),(8,17),(8,14),(10,12),(8,11),(7,13),(6,16),(2,5),(0,4)] 855850227 385971671 F F&&U [(15,17),(3,11),(3,9),(3,5),(2,8),(1,7),(0,6)] 162279 62415 F F))&&((U [(2,17),(2,3),(0,16),(2,14),(0,12),(2,11),(3,15),(1,13),(0,10),(3,8),(0,6),(3,5),(2,9),(1,7),(0,4)] 224694 62415 F F&&U [(8,17),(8,14),(10,12),(8,11),(7,13),(6,16),(2,5),(0,4)] 212211 95703 F F)&&(U [(4,0),(0,29),(4,28),(3,25),(0,16),(3,12),(0,11),(4,15),(4,7),(3,10),(4,6),(3,5),(0,9),(0,1)] 838864050 104025 F F&&U [(24,17),(29,34),(26,16),(24,4),(17,32),(16,11),(11,33),(8,15),(4,3),(3,30),(4,6),(3,5),(2,12)] 620910949 31138631709 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m5:(((U [(29,26),(28,17),(29,16),(28,4),(26,34),(17,15),(16,3),(15,11),(11,33),(4,10),(11,14),(10,2),(3,32),(4,12),(4,0),(3,8),(2,30),(0,5)] 872631604 31138631709 F F&&U [(3,12),(0,29),(4,26),(0,16),(4,15),(12,25),(4,6),(3,17),(0,14),(3,10),(0,9),(6,13),(4,11),(3,8),(0,7)] 637692288 104025 F F)&&(U [(0,5),(24,29),(12,17),(6,11),(5,35),(4,34),(2,32),(1,31),(0,30)] 59978776000 922975735 F F&&U [(0,35),(24,29),(12,17),(6,11),(0,30),(4,34),(2,32),(1,31),(0,5)] 58888252854 25082033623 (B 4079) (B 4079)))&&((U [(16,4),(16,12),(16,0),(4,35),(12,34),(10,32),(0,17),(6,14),(4,15),(4,3),(3,5),(0,9),(0,2)] 55834787892 104025 F F&&U [(29,27),(29,34),(27,16),(26,4),(15,30),(16,11),(15,12),(12,9),(11,35),(9,17),(4,5),(5,32),(4,8),(0,14),(0,3)] 738380588 56908533813 F F)&&(U [(0,4),(3,12),(4,29),(4,16),(12,27),(3,6),(0,26),(0,10),(6,17),(4,14),(3,11),(0,8)] 738380544 104025 F F&&U [(0,4),(4,15),(3,29),(15,12),(3,16),(12,27),(0,26),(4,17),(3,14),(4,9),(4,5),(3,6),(0,10),(0,2)] 738377772 104025 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m6:(((U [(0,3),(4,29),(3,27),(0,26),(4,16),(4,11),(0,12),(3,15),(3,8),(4,10),(4,5),(3,6),(0,9),(0,2)] 738200364 104025 F F&&U [(0,3),(4,29),(3,27),(0,25),(4,16),(4,11),(0,12),(3,15),(3,7),(4,10),(4,5),(3,6),(0,9),(0,1)] 704645802 104025 F F)&&(U [(11,9),(11,7),(9,8),(8,35),(8,27),(8,26),(7,32),(7,2),(11,31),(9,30),(8,24),(7,12),(5,17),(3,0),(2,15),(1,13),(0,14)] 42530402343 771943342 (B 4079) (B 4079)&&((B 3055)).all (fun a=>((B 3071)).contains a)))&&((U [(4,0),(0,1),(4,28),(28,24),(1,25),(25,35),(24,34),(0,32),(4,29),(1,26),(0,16),(1,12),(4,13),(0,11),(4,8),(1,10),(4,6),(0,7),(1,5),(0,2)] 56706993460 318846163 (B 4079) (B 4079)&&U [(16,13),(13,12),(12,25),(25,34),(16,32),(13,30),(12,26),(7,8),(1,2)] 22900901205 318846163 (B 4079) (B 4079))&&(((B 3055)).all (fun a=>((B 4079)).contains a)&&((B 3055)).all (fun a=>((B 4079)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m7:(((U [(31,32),(25,26),(7,8),(1,2)] 55616474355 57797512565 (B 3055) (B 3055)&&U [(11,9),(9,35),(9,27),(8,32),(8,15),(11,30),(9,24),(8,12),(0,3)] 40349356069 738380588 (B 4015) (B 3567))&&(U [(4,3),(3,0),(16,33),(15,31),(12,30),(0,27),(0,10),(0,9),(4,25),(3,24),(0,7)] 11995710144 104025 F F&&U [(16,35),(15,31),(12,30),(4,29),(3,25),(0,24),(4,10),(4,5),(3,1),(1,9),(0,6)] 38168166435 104025 F F))&&((U [(33,34),(31,32),(27,28),(25,26),(9,10),(7,8),(3,4),(1,2)] 57797512565 46892321515 F F&&U [(29,34),(17,32),(16,26),(5,30),(4,24),(2,12)] 40349356069 56908533813 F F)&&(U [(0,35),(0,29),(29,4),(4,34),(4,2),(16,26),(2,24),(12,32),(2,15),(0,33),(4,17),(3,11),(2,8),(0,6)] 40349358400 31138631709 F F&&U [(0,4),(4,2),(2,12),(12,35),(0,6),(6,34),(4,32),(2,17),(0,11)] 55834791168 87381 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m8:(((U [(4,2),(2,28),(28,24),(24,35),(24,26),(1,10),(0,6),(6,34),(10,8),(0,16),(10,12),(8,31),(7,13),(6,14),(4,30),(2,29),(1,17),(0,11)] 55616683200 385971671 F F&&U [(0,1),(4,28),(28,24),(24,35),(1,10),(0,6),(10,34),(0,16),(10,12),(7,13),(6,31),(4,29),(1,17),(0,11)] 54526160000 318846163 (B 4079) (B 4079))&&(U [(16,13),(13,12),(12,28),(28,35),(16,31),(13,30),(12,29),(4,11),(4,10),(4,5),(1,7),(0,6)] 38168168675 318846163 (B 4079) (B 4079)&&U [(4,0),(0,28),(28,24),(24,35),(4,34),(1,31),(0,29),(4,16),(0,12),(1,13),(4,11),(0,10),(4,6),(1,7),(0,5)] 54525955250 318846163 (B 4079) (B 4079)))&&((U [(26,29),(24,28),(8,17),(8,14),(10,12),(8,11),(6,16),(2,5),(0,4)] 822287473 352408917 F F&&U [(4,0),(0,29),(4,28),(3,26),(0,16),(3,12),(0,11),(4,15),(4,8),(3,10),(4,6),(3,5),(0,9),(0,2)] 872418612 104025 F F)&&(U [(30,10),(24,28),(11,35),(10,6),(8,32),(7,31),(6,34),(0,4)] 42530245095 58888031670 (B 4079) (B 4079)&&((B 3055)).all (fun a=>((B 4079)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m9:(((((B 3055)).all (fun a=>((B 4079)).contains a)&&((B 3055)).all (fun a=>((B 4079)).contains a))&&(((B 3055)).all (fun a=>((B 3071)).contains a)&&((B 4079)).all (fun a=>a==1090785345||((B 4015)).contains a)))&&((((B 4079)).all (fun a=>a==17452565520||((B 3055)).contains a)&&((B 4079)).all (fun a=>a==34905131040||((B 2031)).contains a))&&(U [(5,10),(11,33),(10,30),(5,21),(4,18),(3,6)] 9666036288 3640 F F&&U [(3,34),(21,22),(18,23),(9,10),(6,11),(5,30),(3,33),(3,4),(0,35)] 52626197617 44034165353 (B 2037) (B 4021))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n0:(((((B 4021)).all (fun a=>((B 4085)).contains a)&&U [(0,4),(4,3),(3,2),(2,12),(12,35),(0,6),(6,34),(4,33),(3,32),(2,17),(0,11)] 64424759040 120669 (B 2037) (B 4021))&&(U [(18,23),(6,11),(5,30),(3,33),(0,35)] 44034165353 44034165353 (B 2037) (B 4021)&&U [(2,15),(8,9),(5,17),(4,16),(2,14),(2,3)] 233016 216372 (B 4085) (B 4085)))&&((U [(12,6),(6,15),(12,14),(0,1),(6,13),(6,7),(7,9),(6,8),(1,16),(0,10),(1,3),(0,2)] 116508 79059 (B 4085) (B 3967)&&U [(7,8),(1,2)] 3900 3770 F F)&&(U [(5,4),(4,1),(1,7),(1,9),(7,17),(5,16),(4,15),(3,14),(1,8)] 249600 3770 F F&&U [] 249660 249660 (B 4093) (B 4085))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n1:(((U [(0,5),(12,17),(6,11),(5,35),(4,34),(0,30)] 52613553216 203889 (B 3061) (B 3061)&&U [(16,33),(13,31),(12,30),(9,10),(3,4)] 11811160779 79059 (B 4085) (B 4085))&&(U [(4,3),(3,0),(16,33),(15,31),(12,30),(0,27),(0,10),(0,9),(4,25),(3,24),(0,7)] 11995710144 104025 (B 4085) (B 4085)&&((B 3573)).all (fun a=>((B 4085)).contains a)))&&((((B 3573)).all (fun a=>((B 4085)).contains a)&&U [(0,35),(3,34),(24,27),(27,29),(24,28),(6,9),(9,11),(6,10),(3,30),(0,33),(3,5),(1,31),(0,4)] 54525955250 11995710155 (B 3061) (B 3573))&&(U [(0,3),(3,35),(3,1),(0,34),(24,27),(27,29),(24,28),(0,30),(1,33),(3,31),(1,6),(0,9),(9,17),(6,16),(3,13),(1,11),(0,10)] 54526160000 11995710155 (B 3061) (B 3573)&&U [(28,16),(28,13),(28,27),(27,12),(16,33),(13,31),(12,30),(9,10),(3,4)] 318846163 11995710155 (B 3061) (B 3573))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n2:(((U [(33,34),(27,28),(9,10),(3,4)] 20719862995 11995710155 (B 3061) (B 3573)&&U [(6,8),(8,7),(7,23),(6,21),(8,20),(7,0),(6,2),(8,1),(7,11),(6,9),(1,12),(0,14),(2,13),(1,5),(0,3)] 11537196 29127 F F)&&(U [(4,10),(4,11),(11,3),(10,23),(3,20),(3,9),(5,17),(4,14),(3,8)] 9586944 3640 F F&&U [(15,17),(14,33),(20,21),(14,23),(17,32),(15,2),(14,3),(3,5),(2,30),(8,9),(2,11),(5,18),(3,12),(2,6)] 13962105664 11717420 (B 3573) (B 3829)))&&((U [(9,21),(8,20),(6,18)] 3461133 54093 (B 3573) (B 3573)&&((B 3573)).all (fun a=>((B 4085)).contains a))&&(U [(11,23),(10,22),(9,21),(8,20)] 15974460 249660 (B 4087) (B 4085)&&U [(16,17),(15,10),(15,8),(16,9),(14,11),(17,34),(16,4),(15,2),(14,3),(2,5),(11,33),(10,32),(9,30),(8,22),(5,21),(4,20),(3,18),(2,12)] 31146233856 249660 (B 4085) (B 4085))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n3:(((U [(11,23),(9,21),(8,20),(6,18)] 48330362925 48318569325 (B 4085) (B 4085)&&U [(7,9),(11,35),(9,32),(7,30),(2,1),(1,0),(0,3)] 39728447525 2730 F F)&&(((B 3829)).all (fun a=>((B 4085)).contains a)&&((B 3829)).all (fun a=>((B 4085)).contains a)))&&((U [(33,34),(9,10),(3,4)] 56908320117 48318385005 (B 3829) (B 3829)&&U [(11,23),(10,22),(9,21),(8,20)] 15974460 249660 (B 4085) (B 4085))&&(U [(6,34),(31,8),(11,35),(9,30),(9,10),(8,7),(7,32),(6,33),(0,4),(1,2),(0,3)] 54760836339 48318385005 (B 3935) (B 3829)&&U [(9,11),(11,15),(9,14),(7,13),(2,5)] 57358 2730 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n4:(((U [(13,32),(13,8),(7,31),(8,15),(7,9),(1,3),(3,30),(2,12),(1,6)] 7516221888 58254 (B 3963) (B 3829)&&U [(11,7),(11,3),(9,17),(7,5),(7,1),(5,14),(3,13),(1,8)] 158080 2730 F F)&&(U [(5,0),(12,17),(6,11),(5,30),(2,32),(1,31),(0,35)] 162279 41876093376 (B 3963) (B 3963)&&U [(7,8),(7,0),(6,34),(7,1),(0,2),(0,12),(8,31),(7,13),(6,14),(2,30),(1,16),(0,10)] 20401173696 29127 F F))&&((U [(17,11),(11,5),(5,4),(17,12),(12,2),(11,6),(6,1),(5,30),(4,34),(2,32),(1,31)] 224694 24696157632 (B 3963) (B 3963)&&U [(8,17),(8,14),(10,12),(8,11),(7,13),(6,16),(2,5),(0,4)] 212211 95703 (B 3967) (B 3967))&&(((B 3963)).all (fun a=>((B 3967)).contains a)&&((B 3963)).all (fun a=>((B 3967)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n5:(((U [(33,35),(33,34),(31,32),(5,10),(7,2),(5,9),(3,11),(3,4),(2,1),(1,8),(0,6)] 54760836339 48318385005 (B 3966) (B 3829)&&U [(0,1),(4,35),(1,33),(0,31),(4,16),(4,11),(0,12),(1,13),(0,9),(4,10),(4,5),(0,6),(1,7),(0,3)] 45097159338 79059 (B 3967) (B 3967))&&(U [(16,33),(13,31),(12,30),(9,10),(3,4)] 11811160779 79059 (B 3967) (B 3967)&&U [(16,35),(13,31),(12,30),(4,11),(4,10),(4,5),(1,7),(0,6)] 37580966115 79059 (B 3967) (B 3967)))&&((U [(33,34),(9,10),(3,4)] 54760836339 46170901227 (B 3967) (B 3967)&&U [(0,4),(4,2),(2,1),(1,12),(12,35),(0,6),(6,34),(4,32),(2,31),(1,17),(0,11)] 57982283136 95703 (B 3967) (B 3967))&&(U [(4,0),(4,1),(1,10),(0,6),(6,35),(10,8),(0,16),(10,12),(8,34),(7,13),(6,14),(4,31),(2,30),(1,17),(0,11)] 54761045184 95703 (B 3967) (B 3967)&&U [(6,7),(7,8),(7,0),(8,34),(6,3),(7,1),(0,2),(0,12),(9,32),(8,15),(7,13),(6,14),(3,31),(2,30),(1,16),(0,10)] 24696157632 62415 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n6:(((U [(6,7),(8,9),(7,12),(12,35),(12,15),(9,32),(8,2),(7,1),(6,3),(3,31),(2,30),(1,17),(0,11)] 41876093376 62415 F F&&U [(16,34),(13,31),(12,30)] 20401095891 79059 (B 3967) (B 3967))&&(U [(0,1),(4,35),(1,34),(0,31),(4,16),(0,12),(1,13),(4,11),(0,10),(4,6),(1,7),(0,5)] 53687094450 79059 (B 3967) (B 3967)&&((B 3967)).all (fun a=>a==63||((B 3966)).contains a)))&&((((B 3967)).all (fun a=>a==258048||((B 3963)).contains a)&&((B 3967)).all (fun a=>a==67645734912||((B 3935)).contains a))&&(U [(11,23),(9,21),(7,19),(6,18)] 46182170667 46170901227 (B 3967) (B 3967)&&U [(16,35),(13,31),(12,30),(4,23),(1,19),(0,18),(4,10),(4,5),(1,7),(0,6)] 37590138915 79059 (B 3967) (B 3967))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n7:(((U [(6,8),(6,7),(8,23),(7,21),(6,19),(8,0),(6,2),(8,11),(7,1),(6,9),(2,12),(0,14),(2,5),(1,13),(0,3)] 11012778 29127 F F&&U [(7,6),(14,33),(13,31),(12,30),(6,2),(8,21),(7,1),(6,0),(2,19),(1,18),(0,9)] 11814044352 29127 F F)&&(U [(9,10),(3,4)] 3250 2730 F F&&U [(2,15),(8,9),(5,17),(4,16),(2,14),(2,3),(1,13)] 241338 224694 (B 4085) (B 4085)))&&((U [(2,15),(8,9),(5,17),(2,14),(2,3),(1,13)] 174762 158118 (B 4085) (B 4085)&&U [(14,15),(16,13),(13,17),(14,10),(13,8),(16,9),(14,7),(15,11),(17,34),(16,4),(15,2),(14,3),(13,1),(1,5),(11,33),(10,32),(9,31),(8,30),(7,22),(5,21),(4,20),(3,19),(2,18),(1,12)] 33294249984 257982 (B 4085) (B 4085))&&(U [(33,34),(21,22),(9,10),(3,4)] 54774205683 46182173419 (B 3967) (B 3967)&&U [(13,16),(16,8),(16,6),(14,23),(13,7),(12,10),(10,22),(8,19),(7,18),(6,17),(2,5),(0,4)] 13578291 95703 (B 3967) (B 3967))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n8:(((U [(6,8),(6,7),(8,23),(7,22),(6,19),(8,0),(6,2),(8,11),(7,1),(6,10),(2,12),(0,14),(2,5),(1,13),(0,4)] 13110450 29127 F F&&U [(8,7),(7,14),(14,22),(6,2),(8,19),(7,1),(6,0),(2,18),(1,16),(0,10)] 5059776 29127 F F)&&(U [(6,8),(8,7),(6,12),(7,14),(14,23),(12,22),(7,0),(0,2),(8,19),(7,1),(6,17),(2,16),(1,11),(0,10)] 13315200 29127 F F&&U [(0,5),(18,23),(12,17),(6,11),(5,35),(4,34),(1,31),(0,30)] 54774414528 13581555 (B 3967) (B 3967)))&&((U [(10,22),(8,20),(7,19),(6,18)] 6123543 95703 (B 3967) (B 3967)&&U [(4,1),(4,12),(2,13),(1,14),(0,10),(16,6),(14,35),(13,7),(12,8),(10,34),(8,31),(7,30),(6,23),(4,22),(2,19),(1,18),(0,17)] 54774411264 95703 (B 3967) (B 3967))&&(U [(33,34),(11,23),(9,22),(7,19),(6,18),(3,4)] 54774202419 46170901227 (B 3967) (B 3967)&&U [(4,10),(2,8),(1,7),(0,12),(12,35),(10,34),(8,32),(7,31),(6,23),(4,22),(2,20),(1,19),(0,17)] 57996435456 95703 (B 3967) (B 3967))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n9:(((U [(33,34),(21,22),(9,10),(3,4)] 52626197617 44034165353 (B 4021) (B 4021)&&U [(14,15),(16,17),(17,34),(16,4),(15,2),(14,3),(3,5),(2,33),(8,9),(2,11),(5,32),(4,30),(3,12),(2,6)] 31138633536 249660 (B 4085) (B 4085))&&(U [(0,5),(12,17),(6,11),(5,35),(4,34),(0,30)] 52613553216 203889 (B 4085) (B 4085)&&U [(33,34),(9,10),(3,4)] 52613352561 44023417449 (B 4085) (B 4085)))&&((U [(11,23),(10,22),(6,18)] 52626395185 52613553265 (B 4085) (B 4085)&&((B 2031)).all (fun a=>((B 4079)).contains a))&&(((B 2037)).all (fun a=>((B 4085)).contains a)&&((B 2045)).all (fun a=>((B 4093)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1:(((((B 3055)).all (fun a=>((B 4079)).contains a)&&((B 3069)).all (fun a=>((B 4093)).contains a))&&(((B 3575)).all (fun a=>((B 4087)).contains a)&&((B 3823)).all (fun a=>((B 4079)).contains a)))&&((((B 3829)).all (fun a=>((B 4085)).contains a)&&((B 3829)).all (fun a=>((B 4085)).contains a))&&(((B 3829)).all (fun a=>((B 4085)).contains a)&&((B 3837)).all (fun a=>((B 4093)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o3:(((((B 3935)).all (fun a=>((B 3967)).contains a)&&((B 3951)).all (fun a=>((B 4079)).contains a))&&(((B 3957)).all (fun a=>((B 3967)).contains a)&&((B 3957)).all (fun a=>((B 4085)).contains a)))&&((((B 3957)).all (fun a=>((B 3967)).contains a)&&((B 3957)).all (fun a=>((B 3967)).contains a))&&(((B 3957)).all (fun a=>((B 3967)).contains a)&&((B 3957)).all (fun a=>((B 4085)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o4:(((((B 3959)).all (fun a=>((B 3967)).contains a)&&((B 3959)).all (fun a=>((B 3967)).contains a))&&(((B 3959)).all (fun a=>((B 3967)).contains a)&&((B 3959)).all (fun a=>((B 3967)).contains a)))&&((((B 3959)).all (fun a=>((B 3967)).contains a)&&((B 3959)).all (fun a=>((B 3967)).contains a))&&(((B 3963)).all (fun a=>((B 3967)).contains a)&&((B 3965)).all (fun a=>((B 3967)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma w4:((((B 3966)).all (fun a=>((B 3967)).contains a)&&((B 4015)).all (fun a=>((B 4079)).contains a))&&(((B 4021)).all (fun a=>((B 4085)).contains a)&&(((B 4021)).all (fun a=>((B 4085)).contains a)&&!g2 7524235174 C9)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oY:b8.all (oT 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oZ:j2.all (oU 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pA:pD.all (oV 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pB:pE.all (oW 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pC:pF.all (oX 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kU:lT.all (jV 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kV:lU.all (jW 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kW:lV.all (jX 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kX:lW.all (jY 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kY:lX.all (jZ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kZ:lY.all (kA 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qc:Qr.all (Ni 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qd:Qs.all (Nj 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qe:Qt.all (Nk 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lA:lZ.all (kB 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lB:mA.all (kC 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lC:mB.all (kD 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lD:mC.all (kE 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lE:mD.all (kF 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lF:mE.all (kG 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lG:mF.all (kH 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qf:Qu.all (Nl 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qg:Qv.all (Nm 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qh:Qw.all (Nn 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qi:Qx.all (No 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qj:Qy.all (Np 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qk:Qz.all (Nq 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ql:Ra.all (Nr 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gn:S1=r9:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ft:(r9.take 7).all (r4 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fu:((r9.drop 7).take 4).all (r4 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fv:(r9.drop 11).all (r4 10)=true:=by decide +kernel
lemma Hi:r9.all (r4 10)=true:=w3 r9 (r4 10) 7 Ft (j8 r9 (r4 10) 7 4 Fu Fv)
lemma Qm:S1.all (r4 10)=true:=B8 Gn Hi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lH:mG.all (kI 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lI:mH.all (kJ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lJ:mI.all (kK 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lK:mJ.all (kL 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lL:mK.all (kM 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lM:mL.all (kN 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qn:Rb.all (Ns 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qo:Rc.all (Nt 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qp:Rd.all (Nu 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lN:mM.all (kO 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lO:mN.all (kP 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lP:mO.all (kQ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lQ:mP.all (kR 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lR:mQ.all (kS 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lS:mR.all (kT 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aD:bV.all (Yl 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aE:bW.all (Ym 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aF:bX.all (Yn 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aG:bY.all (Yo 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aH:bZ.all (Yp 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aI:cA.all (Yq 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aJ:cB.all (Yr 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aK:cC.all (Ys 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aL:cD.all (Yt 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aM:cE.all (Yu 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aN:cF.all (Yv 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aO:cG.all (Yw 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ha:Hj.all (Go 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hb:Hk.all (Gp 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hc:Hl.all (Gq 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fe:K2=q1:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ey:(q1.take 2).all (k8 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ev:(q1.drop 2).all (fun s=>!g2 7516337574 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eb:(y9.take 9).all (k8 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ec:(y9.drop 9).all (k8 10)=true:=by decide +kernel
lemma En:y9.all (k8 10)=true:=w3 y9 (k8 10) 9 Eb Ec
lemma Ez:(q1.drop 2).all (k8 11)=true:=B1 59978776055 7516337574 52462438481 0xfffffffffffffffffffffffffffffffffffffff 142971416741920 8 (q1.drop 2) Ev En
lemma Fz:q1.all (k8 11)=true:=w3 q1 (k8 11) 2 Ey Ez
lemma Hd:K2.all (k8 11)=true:=B8 Fe Fz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aP:cH.all (Yx 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aQ:cI.all (Yy 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aR:cJ.all (Yz 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aS:cK.all (Za 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aT:cL.all (Zb 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aU:cM.all (Zc 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aV:cN.all (Zd 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aW:cO.all (Ze 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aX:cP.all (Zf 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aY:cQ.all (Zg 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aZ:cR.all (Zh 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bA:cS.all (Zi 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bB:cT.all (Zj 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bC:cU.all (Zk 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uy:X1=x0:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aC:x0.all (fun s=>!g2 5371892484 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gw:(z7.take 10).all (v0 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gx:(z7.drop 10).all (v0 8)=true:=by decide +kernel
lemma Va:z7.all (v0 8)=true:=w3 z7 (v0 8) 10 Gw Gx
lemma Vb:x0.all (v0 9)=true:=B1 13962105677 5371892484 8590213193 0x3fffffffffffff 133152 6 x0 aC Va
lemma bD:X1.all (v0 9)=true:=B8 Uy Vb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bE:cV.all (Zl 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bF:cW.all (Zm 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bG:cX.all (Zn 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bH:cY.all (Zo 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bI:cZ.all (Zp 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bJ:dA.all (Zq 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bK:dB.all (Zr 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL:dC.all (Zs 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bM:dD.all (Zt 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma He:Hm.all (Gr 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hf:Hn.all (Gs 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hg:Ho.all (Gt 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hh:Hp.all (Gu 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bN:dE.all (Zu 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bO:dF.all (Zv 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bP:dG.all (Zw 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bQ:dH.all (Zx 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bR:dI.all (Zy 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bS:dJ.all (Zz 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bT:dK.all (aA 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bU:dL.all (aB 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nx:(let inpw:=Ie;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ny:(let inpw:=If;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nz:(let inpw:=Ig;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9591077 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 true 13 0 (Nat.sub 9591077 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oa:(let inpw:=Ih;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ob:(let inpw:=Ii;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oc:(let inpw:=Ij;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Od:(let inpw:=Ik;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oe:(let inpw:=Il;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Of:(let inpw:=Im;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Og:(let inpw:=In;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oh:(let inpw:=Io;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oi:(let inpw:=Ip;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oj:(let inpw:=Iq;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ok:(let inpw:=Ir;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ol:(let inpw:=Is;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Om:(let inpw:=It;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma On:(let inpw:=Iu;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oo:(let inpw:=Iv;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Op:(let inpw:=Iw;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oq:(let inpw:=Ix;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Os:(let inpw:=Iy;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ot:(let inpw:=Iz;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ou:(let inpw:=Ja;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ov:(let inpw:=Jb;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ow:(let inpw:=Jc;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ox:(let inpw:=Jd;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oy:(let inpw:=Je;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9586916 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 true 13 0 (Nat.sub 9586916 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oz:(let inpw:=Jf;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pa:(let inpw:=Jg;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pb:(let inpw:=Jh;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pc:(let inpw:=Ji;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pd:(let inpw:=Jj;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pe:(let inpw:=Jk;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pf:(let inpw:=Jl;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pg:(let inpw:=Jm;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 38194530532 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 true 13 0 (Nat.sub 38194530532 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ph:(let inpw:=Jn;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 40359057765 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 true 13 0 (Nat.sub 40359057765 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pi:(let inpw:=Jo;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pj:(let inpw:=Jp;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pk:(let inpw:=Jq;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pl:(let inpw:=Jr;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pm:(let inpw:=Js;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pn:(let inpw:=Jt;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Po:(let inpw:=Ju;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9587043 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 true 13 0 (Nat.sub 9587043 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pp:(let inpw:=Jv;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pq:(let inpw:=Jw;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pr:(let inpw:=Jx;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ps:(let inpw:=Jy;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pt:(let inpw:=Jz;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pu:(let inpw:=Ka;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pv:(let inpw:=Kb;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fj:(e7.take 1).all (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fk:((e7.drop 1).take 1).all (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fl:((e7.drop 2).take 1).all (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fm:((e7.drop 3).take 1).all (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fn:((e7.drop 4).take 1).all (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fo:((e7.drop 5).take 1).all (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fp:((e7.drop 6).take 1).all (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fq:((e7.drop 7).take 1).all (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fr:((e7.drop 8).take 2).all (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fs:((e7.drop 10).take 4).all (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ex:(e7.drop 14).all (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Pw:e7.all (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws)=true:=w3 e7 (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws) 1 Fj (j8 e7 (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws) 1 1 Fk (j8 e7 (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws) 2 1 Fl (j8 e7 (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws) 3 1 Fm (j8 e7 (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws) 4 1 Fn (j8 e7 (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws) 5 1 Fo (j8 e7 (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws) 6 1 Fp (j8 e7 (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws) 7 1 Fq (j8 e7 (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws) 8 2 Fr (j8 e7 (fun s=>!N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 s.nb 12 s.ls s.pz s.ws) 10 4 Fs Ex)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Px:(let inpw:=Kc;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Py:(let inpw:=Kd;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pz:(let inpw:=Ke;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qa:(let inpw:=Kf;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qb:(let inpw:=Kg;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (O inpw)) inpw else true)=true:=by decide +kernel
lemma s0:H 3640 F 3:=a8 oO a1 oY
lemma s1:H 203840 F 3:=V (M':=3640) (A':=F) [(10,11),(11,9),(11,4),(10,5),(9,17),(5,16),(4,12),(3,6)] (a2 (b4 o9)) s0
lemma e6:H 203889 (B 4085) 6:=a8 oP (G (a6 4085 (a5 s1)) a1) oZ
lemma pG:H 52613553216 (B 3071) 6:=V (M':=203889) (A':=(B 4085)) [(0,12),(12,5),(6,11),(12,17),(11,4),(6,16),(5,35),(4,34),(0,30)] (a3 (b4 o9)) e6
lemma pH:H 203889 (B 3071) 6:=V (M':=203889) (A':=(B 4085)) [(11,16),(5,12),(4,6)] (a2 (b5 o9)) e6
lemma y2:H 44023417449 (B 4085) 5:=a8 oQ a1 pA
lemma By:H 52613352561 (B 3071) 5:=V (M':=44023417449) (A':=(B 4085)) [(11,34),(11,33),(9,10),(5,30),(3,6),(3,4)] (a3 (b5 o9)) y2
lemma Bz:H 52613553265 (B 3071) 8:=a8 oR (G pG (G pH (G By a1))) pB
lemma l7:H 2730 F 3:=a8 oS a1 pC
lemma pI:H 13958696960 F 3:=V (M':=2730) (A':=F) [(11,33),(9,32),(7,30),(5,15),(3,14),(1,12)] (a2 (b6 o9)) l7
lemma mS:H 13958697792 (B 3573) 7:=a8 iW (G (a6 3573 (a5 pI)) a1) kU
lemma mT:H 44023417449 (B 2015) 7:=a8 iX a1 kV
lemma mU:H 44023417449 (B 2037) 7:=V (M':=44023417449) (A':=(B 2015)) [(11,35),(9,30),(6,33),(0,3)] (a3 (b6 o9)) mT
lemma mV:H 53261 F 3:=V (M':=3640) (A':=F) [(10,11),(11,15),(10,14),(9,12),(0,4),(2,5),(0,3)] (a2 (b3 o9)) s0
lemma h5:H 54093 F 5:=a8 iY (G mV a1) kW
lemma Az:H 39728601408 F 5:=V (M':=54093) (A':=F) [(6,8),(6,9),(8,12),(12,35),(12,15),(9,32),(8,2),(6,3),(3,30),(2,17),(0,11)] (a3 (b3 o9)) h5
lemma E0:H 153957 F 5:=V (M':=54093) (A':=F) [(15,17),(3,11),(3,9),(3,5),(2,8),(0,6)] (a2 (b4 p0)) h5
lemma mW:H 39728601445 (B 4085) 7:=a8 iZ (G (a6 4085 (a5 Az)) (G (a6 4085 (a5 E0)) a1)) kX
lemma Ba:H 79040 F 3:=V (M':=2730) (A':=F) [(7,9),(11,16),(7,5),(9,13),(7,1),(1,3),(5,12),(3,10),(1,6)] (a3 (b4 p0)) l7
lemma x4:H 79059 (B 4085) 5:=a8 jA (G (a6 4085 (a5 Ba)) a1) kY
lemma E1:H 13958644557 (B 4085) 5:=V (M':=79059) (A':=(B 4085)) [(16,33),(13,32),(12,30),(9,10),(7,8),(3,4),(1,2)] (a2 (b5 p0)) x4
lemma mX:H 2860 F 3:=V (M':=2730) (A':=F) [(7,8),(1,2)] (a3 (b5 p0)) l7
lemma x5:H 183084 F 5:=a8 jB (G mX a1) kZ
lemma Bb:H 13958697792 F 5:=V (M':=183084) (A':=F) [(14,17),(17,33),(15,8),(14,11),(11,32),(9,2),(8,5),(2,3),(5,30),(3,12),(2,6)] (a2 (b6 p0)) x5
lemma Bc:H 47244643116 (B 4085) 5:=V (M':=79059) (A':=(B 4085)) [(0,4),(4,1),(1,35),(0,33),(4,32),(6,11),(6,10),(6,7),(7,9),(6,8),(4,12),(4,5),(1,16),(0,13),(1,3),(0,2)] (a3 (b6 p0)) x4
lemma Bd:H 47244823296 F 5:=V (M':=54093) (A':=F) [(0,3),(3,2),(2,12),(12,35),(0,6),(6,33),(3,32),(2,17),(0,11)] (a2 (b3 p0)) h5
lemma Tl:Y 48318569325 (B 3573) 9 []:=e4 Uk (G mS a1) Qc
lemma Tm:Y 48318569325 (B 2037) 9 [8726282760]:=e4 Ul (G mU a1) Qd
lemma Tn:Y 48318569325 (B 4085) 9 [34905131040,8726282760]:=e4 Um (G mW (G E1 (G (a6 4085 (a5 Bb)) (G (a6 4085 (a5 h5)) (G (a6 4085 (a5 Az)) (G y2 (G (a6 4085 (a5 x5)) (G Bc (G (a6 4085 (a5 Bd)) a1))))))))) Qe
lemma To:Y 48318569325 (B 4085) 9 [8726282760]:=f6 34905131040 (a3 (b3 p0)) Tm Tn
lemma Tp:Y 48318569325 (B 4085) 9 []:=f6 8726282760 (a2 (b4 p3)) Tl To
lemma x6:H 48318569325 (B 4085) 9:=l8 Tp
lemma mY:H 48318569325 (B 3583) 9:=V (M':=48318569325) (A':=(B 4085)) [(17,32),(11,33),(8,15),(5,30),(3,6),(2,12)] (a3 (b4 p3)) x6
lemma mZ:H 48318569325 (B 4063) 9:=V (M':=48318569325) (A':=(B 4085)) [(12,15),(11,35),(9,30),(8,32),(6,33),(0,3)] (a2 (b5 p3)) x6
lemma nA:H 48318569325 (B 4094) 9:=V (M':=48318569325) (A':=(B 4085)) [(33,35),(15,17),(5,9),(3,11),(2,8),(0,6)] (a3 (b5 p3)) x6
lemma Be:H 216372 F 5:=V (M':=54093) (A':=F) [(2,17),(2,3),(0,16),(2,14),(0,12),(2,11),(3,15),(0,10),(3,8),(0,6),(3,5),(2,9),(0,4)] (a2 (b6 p3)) h5
lemma nB:H 87360 F 3:=V (M':=3640) (A':=F) [(4,3),(3,16),(4,14),(4,9),(3,11),(5,12),(4,8),(3,6)] (a3 (b6 p3)) s0
lemma t1:H 87381 F 5:=a8 jC (G nB a1) lA
lemma A0:H 203889 F 5:=V (M':=87381) (A':=F) [(8,17),(8,14),(10,12),(8,11),(6,16),(2,5),(0,4)] (a2 (b3 p3)) t1
lemma A3:H 220533 F 7:=a8 jD (G Be (G A0 (G t1 (G E0 a1)))) lB
lemma Bf:H 56908537152 F 7:=V (M':=220533) (A':=F) [(0,5),(12,17),(6,11),(5,35),(4,34),(2,32),(0,30)] (a3 (b3 p3)) A3
lemma x7:H 187245 F 6:=a8 jE (G E0 (G h5 a1)) lC
lemma nC:H 47244823340 F 6:=V (M':=187245) (A':=F) [(6,0),(0,12),(12,35),(8,17),(6,33),(5,9),(2,15),(0,32)] (a2 (b4 p4)) x7
lemma nD:H 13958697805 F 6:=V (M':=187245) (A':=F) [(11,17),(17,33),(11,32),(8,15),(5,30),(3,6),(2,12)] (a3 (b4 p4)) x7
lemma nE:H 39728601445 F 6:=V (M':=187245) (A':=F) [(11,17),(11,5),(17,8),(8,35),(8,2),(11,6),(5,32),(8,12),(6,0),(5,9),(0,30),(2,15),(0,3)] (a2 (b5 p4)) x7
lemma nF:H 48318569280 F 6:=V (M':=187245) (A':=F) [(6,11),(11,9),(12,17),(12,15),(11,0),(9,5),(8,2),(6,3),(5,35),(3,33),(2,32),(0,30)] (a3 (b5 p4)) x7
lemma Bg:H 13958696973 F 5:=V (M':=54093) (A':=F) [(6,9),(12,15),(9,33),(8,32),(6,30),(0,3)] (a2 (b6 p4)) h5
lemma nG:H 47244820524 F 5:=V (M':=54093) (A':=F) [(3,15),(15,12),(12,35),(0,33),(2,32),(3,17),(0,9),(3,6),(2,8),(0,5)] (a3 (b6 p4)) h5
lemma nH:H 48318569325 F 8:=a8 jF (G nC (G x7 (G nD (G nE (G nF (G Bg (G nG a1))))))) lD
lemma nI:H 216320 F 3:=V (M':=3640) (A':=F) [(5,4),(4,3),(3,17),(3,9),(5,16),(4,14),(3,8)] (a2 (b3 p4)) s0
lemma x8:H 216372 (B 4085) 6:=a8 jG (G (a6 4085 (a5 nI)) a1) lE
lemma nJ:H 26843649600 (B 4031) 6:=V (M':=216372) (A':=(B 4085)) [(16,4),(4,10),(10,34),(16,14),(4,2),(14,33),(4,8),(2,30),(10,17),(4,5),(8,15),(2,11),(5,12),(4,9),(2,6)] (a3 (b3 p4)) x8
lemma nK:H 44023582761 (B 4031) 5:=V (M':=79059) (A':=(B 4085)) [(4,13),(16,35),(13,33),(4,7),(10,30),(7,17),(1,15),(4,12),(4,5),(1,0),(1,3),(0,6)] (a2 (b4 p5)) x4
lemma nL:H 44023417449 (B 4031) 5:=V (M':=44023417449) (A':=(B 4085)) [(33,3),(3,35),(9,5),(3,11),(5,30),(3,0),(0,6)] (a3 (b4 p5)) y2
lemma nM:H 233016 (B 2047) 6:=V (M':=216372) (A':=(B 4085)) [(14,2),(14,15),(8,17),(8,5),(8,9),(5,10),(2,16),(2,4),(2,3)] (a2 (b5 p5)) x8
lemma nN:H 52613352561 (B 2047) 5:=V (M':=44023417449) (A':=(B 4085)) [(11,35),(11,34),(11,6),(5,30),(5,10),(6,0),(5,9),(0,33),(0,4),(0,3)] (a3 (b5 p5)) y2
lemma nO:H 44023582761 (B 2047) 5:=V (M':=79059) (A':=(B 4085)) [(6,0),(6,12),(0,35),(6,1),(12,33),(12,13),(1,30),(7,17),(6,15),(1,10),(1,5),(1,4),(1,3),(0,16)] (a2 (b6 p5)) x4
lemma A4:H 52613553216 F 5:=V (M':=87381) (A':=F) [(4,0),(4,2),(2,10),(0,6),(6,35),(10,8),(0,16),(10,12),(8,34),(6,14),(4,30),(2,17),(0,11)] (a3 (b6 p5)) t1
lemma Bh:H 104000 F 3:=V (M':=2730) (A':=F) [(11,16),(9,5),(9,1),(7,15),(1,3),(5,12),(3,10),(1,6)] (a2 (b3 p5)) l7
lemma g0:H 104025 F 4:=a8 jH (G Bh a1) lF
lemma E2:H 22548664341 F 4:=V (M':=104025) (A':=F) [(3,15),(15,34),(4,16),(3,10),(10,32),(9,30),(4,14),(4,0),(3,2),(2,12),(0,6)] (a3 (b3 p5)) g0
lemma t4:H 31138631709 F 6:=a8 jI (G Bg (G E2 a1)) lG
lemma nP:H 60129775160 F 6:=V (M':=31138631709) (A':=F) [(4,34),(16,35),(16,17),(17,12),(16,0),(0,30),(12,10),(11,14),(10,2),(2,32),(0,15),(4,3),(3,33),(2,9),(0,5)] (a2 (b4 p6)) t4
lemma nQ:H 26843649625 F 6:=V (M':=31138631709) (A':=F) [(15,30),(10,9),(10,2),(9,32),(2,14),(3,34),(2,6),(0,16)] (a3 (b4 p6)) t4
lemma nR:H 26843649600 F 5:=V (M':=54093) (A':=F) [(0,3),(3,2),(2,6),(6,34),(0,8),(0,12),(9,15),(8,33),(6,14),(3,30),(2,16),(0,10)] (a2 (b5 p6)) h5
lemma nS:H 233016 F 5:=V (M':=54093) (A':=F) [(8,17),(6,16),(8,14),(6,12),(9,15),(8,11),(6,10),(2,5),(0,4)] (a3 (b5 p6)) h5
lemma nT:H 26843547200 F 3:=V (M':=3640) (A':=F) [(4,3),(4,5),(3,34),(3,11),(5,33),(4,30),(3,6)] (a2 (b6 p6)) s0
lemma Bi:H 52613550129 F 4:=V (M':=104025) (A':=F) [(16,4),(16,10),(4,15),(16,3),(15,35),(3,9),(10,34),(9,30),(4,17),(3,12),(4,0),(3,5),(0,6)] (a3 (b6 p6)) g0
lemma Tq:Y 61203521145 (B 4031) 8 []:=e4 Un (G nJ (G nK (G nL (G (a6 4031 (a5 A0)) a1)))) Qf
lemma Tr:Y 61203521145 (B 2047) 8 [1090785345]:=e4 Uo (G nM (G nN (G nO (G (a6 2047 (a5 A4)) a1)))) Qg
lemma Ts:Y 61203521145 F 8 [34905131040,1090785345]:=e4 Up (G nP (G nQ (G nR (G nS (G A4 (G A0 (G nT (G s0 (G Bi a1))))))))) Qh
lemma Tt:Y 61203521145 F 8 [1090785345]:=f6 34905131040 (a2 (b3 p6)) Tr Ts
lemma Tu:Y 61203521145 F 8 []:=f6 1090785345 (a3 (b3 p6)) Tq Tt
lemma nU:H 61203521145 F 8:=l8 Tu
lemma Bj:H 39728599077 F 5:=V (M':=183084) (A':=F) [(14,17),(17,15),(17,8),(15,35),(14,11),(8,9),(11,32),(9,30),(8,12),(2,5),(0,3)] (a2 (b4 p7)) x5
lemma nV:H 22548665664 F 5:=V (M':=54093) (A':=F) [(6,8),(8,34),(6,3),(0,2),(0,12),(9,32),(8,15),(6,14),(3,30),(2,16),(0,10)] (a3 (b4 p7)) h5
lemma Tv:Y 65498505085 (B 3071) 10 []:=e4 Uq (G Bz a1) Qi
lemma Tw:Y 65498505085 (B 3583) 10 [17452565520]:=e4 Ur (G mY a1) Qj
lemma Tx:Y 65498505085 (B 4063) 10 [8726282760,17452565520]:=e4 Us (G mZ a1) Qk
lemma Ty:Y 65498505085 (B 4094) 10 [67645734912,8726282760,17452565520]:=e4 Ut (G nA a1) Ql
lemma Tz:Y 65498505085 F 10 [63,67645734912,8726282760,17452565520]:=e4 Uu (G A3 (G Bf (G nH (G nU (G h5 (G x5 (G Bj (G A0 (G Be (G Bb (G Bd (G A4 (G nV a1))))))))))))) Qm
lemma Ua:Y 65498505085 F 10 [67645734912,8726282760,17452565520]:=f6 63 (a2 (b5 p7)) Ty Tz
lemma Ub:Y 65498505085 F 10 [8726282760,17452565520]:=f6 67645734912 (a3 (b5 p7)) Tx Ua
lemma Uc:Y 65498505085 F 10 [17452565520]:=f6 8726282760 (a2 (b6 p7)) Tw Ub
lemma Ud:Y 65498505085 F 10 []:=f6 17452565520 (a3 (b6 p7)) Tv Uc
lemma q5:H 65498505085 F 10:=l8 Ud
lemma e2:H 65514491965 F 10:=V (M':=65498505085) (A':=F) [(11,23),(10,22),(9,21),(8,20),(6,18)] (a2 (b3 p7)) q5
lemma Bk:H 54080 F 3:=V (M':=2730) (A':=F) [(7,11),(11,15),(9,1),(1,5),(7,14),(1,3),(5,12),(3,8),(1,6)] (a3 (b3 p7)) l7
lemma A5:H 218157888 (B 3567) 5:=a8 jJ (G (a6 3567 (a5 Bk)) a1) lH
lemma nW:H 738380544 (B 3567) 5:=V (M':=218157888) (A':=(B 3567)) [(24,29),(12,17),(6,11)] (a2 (b4 p8)) A5
lemma E3:H 738380588 (B 3567) 8:=a8 jK (G nW a1) lI
lemma nX:H 40349356069 (B 2031) 8:=V (M':=738380588) (A':=(B 3567)) [(3,2),(2,27),(27,35),(2,29),(2,26),(2,9),(5,32),(3,11),(11,30),(9,24),(8,12),(5,15),(3,0),(2,17),(0,14)] (a3 (b4 p8)) E3
lemma nY:H 41439879168 (B 3951) 5:=V (M':=218157888) (A':=(B 3567)) [(12,26),(14,35),(26,24),(14,27),(24,32),(15,31),(14,6),(6,9),(12,29),(9,25),(8,17),(6,13)] (a2 (b5 p8)) A5
lemma nZ:H 117469632 (B 3951) 5:=V (M':=218157888) (A':=(B 3567)) [(25,27),(13,15),(7,9)] (a3 (b5 p8)) A5
lemma oA:H 42530404800 (B 3951) 8:=a8 jL (G nY (G nZ a1)) lJ
lemma oB:H 25082033600 (B 3951) 8:=V (M':=42530404800) (A':=(B 3951)) [(34,35),(30,32),(28,29),(24,26),(16,11),(11,10),(10,17),(8,12),(7,13),(6,14)] (a2 (b6 p8)) oA
lemma oC:H 218157901 (B 3567) 7:=a8 jM (G A5 a1) lK
lemma oD:H 22900987200 (B 3823) 7:=V (M':=218157901) (A':=(B 3567)) [(9,8),(6,24),(24,34),(24,27),(24,26),(8,32),(6,3),(0,2),(0,12),(9,30),(8,15),(6,14),(3,28),(2,16),(0,10)] (a3 (b6 p8)) oC
lemma Bl:H 318846144 F 4:=V (M':=104025) (A':=F) [(4,3),(4,0),(3,28),(3,15),(0,25),(0,9),(4,24),(3,13),(0,7)] (a2 (b3 p8)) g0
lemma q6:H 318846163 (B 4079) 6:=a8 jN (G (a6 4079 (a5 Bl)) a1) lL
lemma Bm:H 22900987200 F 6:=V (M':=31138631709) (A':=F) [(0,28),(28,30),(30,12),(28,4),(12,34),(4,16),(16,3),(12,26),(0,33),(12,15),(3,2),(2,32),(0,14),(4,24),(3,10),(2,8),(0,6)] (a3 (b3 p8)) t4
lemma A6:H 117469191 F 4:=V (M':=104025) (A':=F) [(4,3),(4,0),(3,26),(0,25),(3,16),(0,15),(4,24),(3,14),(0,13),(4,2),(3,1),(2,10),(1,9),(0,6)] (a2 (b4 p9)) g0
lemma oE:H 25082032151 (B 4079) 6:=a8 jO (G (a6 4079 (a5 A6)) (G (a6 4079 (a5 E2)) a1)) lM
lemma oF:H 20719862995 (B 4079) 6:=V (M':=318846163) (A':=(B 4079)) [(16,34),(13,31),(12,30)] (a3 (b4 p9)) q6
lemma Bn:H 117469632 F 4:=V (M':=104025) (A':=F) [(4,3),(3,0),(0,26),(4,25),(0,16),(4,15),(3,24),(0,14),(3,10),(0,9),(4,13),(3,8),(0,7)] (a2 (b5 p9)) g0
lemma Ue:Y 25082033623 (B 3951) 9 []:=e4 Uv (G oB a1) Qn
lemma Uf:Y 25082033623 (B 3823) 9 [2181570690]:=e4 Uw (G oD a1) Qo
lemma Ug:Y 25082033623 (B 4079) 9 [4363141380,2181570690]:=e4 Ux (G q6 (G (a6 4079 (a5 Bm)) (G oE (G oF (G (a6 4079 (a5 Bn)) (G (a6 4079 (a5 A6)) a1)))))) Qp
lemma Uh:Y 25082033623 (B 4079) 9 [2181570690]:=f6 4363141380 (a3 (b5 p9)) Uf Ug
lemma Ui:Y 25082033623 (B 4079) 9 []:=f6 2181570690 (a2 (b6 p9)) Ue Uh
lemma E4:H 25082033623 (B 4079) 9:=l8 Ui
lemma Bo:H 20805 F 3:=V (M':=3640) (A':=F) [(11,14),(5,12),(5,8),(8,10),(5,4),(5,6),(4,2),(2,9),(0,3)] (a3 (b6 p9)) s0
lemma l5:H 29127 F 4:=a8 jP (G Bo a1) lN
lemma x9:H 62415 F 6:=a8 jQ (G h5 (G l5 a1)) lO
lemma oG:H 218157901 F 6:=V (M':=31138631709) (A':=F) [(26,24),(27,34),(26,16),(24,4),(16,8),(8,32),(8,2),(9,30),(8,12),(4,0),(4,6),(0,33),(2,15),(0,3)] (a2 (b3 p9)) t4
lemma Bp:H 234938382 F 4:=V (M':=104025) (A':=F) [(4,3),(0,27),(3,12),(0,16),(3,15),(12,26),(4,25),(0,14),(3,13),(4,2),(3,6),(2,10),(0,9),(0,1)] (a3 (b3 p9)) g0
lemma Bq:H 251720655 F 7:=a8 jR (G x9 (G oG (G Bp (G Bn a1)))) lP
lemma oH:H 654473703 F 7:=V (M':=251720655) (A':=F) [(27,29),(15,17),(3,11),(3,9),(3,5),(2,8),(1,7),(0,6)] (a2 (b4 q0)) Bq
lemma oI:H 906194358 F 7:=V (M':=251720655) (A':=F) [(26,29),(26,27),(24,28),(2,17),(2,3),(0,16),(2,14),(0,12),(2,11),(3,15),(1,13),(0,10),(3,8),(0,6),(3,5),(2,9),(1,7),(0,4)] (a3 (b4 q0)) Bq
lemma E5:H 95703 F 6:=a8 jS (G t1 a1) lQ
lemma Br:H 352408917 F 5:=a8 jT (G t1 a1) lR
lemma E6:H 385971671 F 7:=a8 jU (G E5 (G A6 (G Br (G Bl a1)))) lS
lemma Bs:H 855850227 F 7:=V (M':=385971671) (A':=F) [(26,29),(24,28),(8,17),(8,14),(10,12),(8,11),(7,13),(6,16),(2,5),(0,4)] (a2 (b5 q0)) E6
lemma Bt:H 162279 F 6:=V (M':=62415) (A':=F) [(15,17),(3,11),(3,9),(3,5),(2,8),(1,7),(0,6)] (a3 (b5 q0)) x9
lemma X2:H 224694 F 6:=V (M':=62415) (A':=F) [(2,17),(2,3),(0,16),(2,14),(0,12),(2,11),(3,15),(1,13),(0,10),(3,8),(0,6),(3,5),(2,9),(1,7),(0,4)] (a2 (b6 q0)) x9
lemma dM:H 212211 F 6:=V (M':=95703) (A':=F) [(8,17),(8,14),(10,12),(8,11),(7,13),(6,16),(2,5),(0,4)] (a3 (b6 q0)) E5
lemma dN:H 228855 F 8:=a8 Wt (G A3 (G Bt (G X2 (G E5 (G dM a1))))) aD
lemma dO:H 838864050 F 4:=V (M':=104025) (A':=F) [(4,0),(0,29),(4,28),(3,25),(0,16),(3,12),(0,11),(4,15),(4,7),(3,10),(4,6),(3,5),(0,9),(0,1)] (a2 (b3 q0)) g0
lemma X3:H 620910949 F 6:=V (M':=31138631709) (A':=F) [(24,17),(29,34),(26,16),(24,4),(17,32),(16,11),(11,33),(8,15),(4,3),(3,30),(4,6),(3,5),(2,12)] (a3 (b3 q0)) t4
lemma X4:H 872631604 F 6:=V (M':=31138631709) (A':=F) [(29,26),(28,17),(29,16),(28,4),(26,34),(17,15),(16,3),(15,11),(11,33),(4,10),(11,14),(10,2),(3,32),(4,12),(4,0),(3,8),(2,30),(0,5)] (a2 (b4 m5)) t4
lemma X5:H 637692288 F 4:=V (M':=104025) (A':=F) [(3,12),(0,29),(4,26),(0,16),(4,15),(12,25),(4,6),(3,17),(0,14),(3,10),(0,9),(6,13),(4,11),(3,8),(0,7)] (a3 (b4 m5)) g0
lemma D2:H 922975735 F 9:=a8 Wu (G oH (G oI (G Bs (G E6 (G dN (G dO (G A6 (G X3 (G X4 (G X5 a1)))))))))) aE
lemma X6:H 59978776000 F 9:=V (M':=922975735) (A':=F) [(0,5),(24,29),(12,17),(6,11),(5,35),(4,34),(2,32),(1,31),(0,30)] (a2 (b5 m5)) D2
lemma X7:H 58888252854 (B 4079) 9:=V (M':=25082033623) (A':=(B 4079)) [(0,35),(24,29),(12,17),(6,11),(0,30),(4,34),(2,32),(1,31),(0,5)] (a3 (b5 m5)) E4
lemma dP:H 55834787892 F 4:=V (M':=104025) (A':=F) [(16,4),(16,12),(16,0),(4,35),(12,34),(10,32),(0,17),(6,14),(4,15),(4,3),(3,5),(0,9),(0,2)] (a2 (b6 m5)) g0
lemma X8:H 56908533813 F 6:=a8 Wv (G Bj (G E2 (G Bi (G dP a1)))) aF
lemma dQ:H 738380588 F 6:=V (M':=56908533813) (A':=F) [(29,27),(29,34),(27,16),(26,4),(15,30),(16,11),(15,12),(12,9),(11,35),(9,17),(4,5),(5,32),(4,8),(0,14),(0,3)] (a3 (b6 m5)) X8
lemma dR:H 738380544 F 4:=V (M':=104025) (A':=F) [(0,4),(3,12),(4,29),(4,16),(12,27),(3,6),(0,26),(0,10),(6,17),(4,14),(3,11),(0,8)] (a2 (b3 m5)) g0
lemma dS:H 738377772 F 4:=V (M':=104025) (A':=F) [(0,4),(4,15),(3,29),(15,12),(3,16),(12,27),(0,26),(4,17),(3,14),(4,9),(4,5),(3,6),(0,10),(0,2)] (a3 (b3 m5)) g0
lemma dT:H 738200364 F 4:=V (M':=104025) (A':=F) [(0,3),(4,29),(3,27),(0,26),(4,16),(4,11),(0,12),(3,15),(3,8),(4,10),(4,5),(3,6),(0,9),(0,2)] (a2 (b4 m6)) g0
lemma X9:H 704645802 F 4:=V (M':=104025) (A':=F) [(0,3),(4,29),(3,27),(0,25),(4,16),(4,11),(0,12),(3,15),(3,7),(4,10),(4,5),(3,6),(0,9),(0,1)] (a3 (b4 m6)) g0
lemma dU:H 771943342 (B 4079) 8:=a8 Ww (G (a6 4079 (a5 dQ)) (G (a6 4079 (a5 dR)) (G (a6 4079 (a5 dS)) (G (a6 4079 (a5 X5)) (G (a6 4079 (a5 dT)) (G (a6 4079 (a5 X9)) (G (a6 4079 (a5 Bp)) a1))))))) aG
lemma Y0:H 42530402343 (B 4079) 8:=V (M':=771943342) (A':=(B 4079)) [(11,9),(11,7),(9,8),(8,35),(8,27),(8,26),(7,32),(7,2),(11,31),(9,30),(8,24),(7,12),(5,17),(3,0),(2,15),(1,13),(0,14)] (a2 (b5 m6)) dU
lemma dV:H 53435436145 (B 3055) 6:=a8 Wx (G (c1 (a3 (b5 m6)) By) a1) aH
lemma Y1:H 56706993460 (B 4079) 6:=V (M':=318846163) (A':=(B 4079)) [(4,0),(0,1),(4,28),(28,24),(1,25),(25,35),(24,34),(0,32),(4,29),(1,26),(0,16),(1,12),(4,13),(0,11),(4,8),(1,10),(4,6),(0,7),(1,5),(0,2)] (a2 (b6 m6)) q6
lemma dW:H 22900901205 (B 4079) 6:=V (M':=318846163) (A':=(B 4079)) [(16,13),(13,12),(12,25),(25,34),(16,32),(13,30),(12,26),(7,8),(1,2)] (a3 (b6 m6)) q6
lemma dX:H 57797512565 (B 3055) 8:=a8 Wy (G dV (G (c1 (a2 (b3 m6)) Y1) (G (c1 (a3 (b3 m6)) dW) a1))) aI
lemma dY:H 55616474355 (B 3055) 8:=V (M':=57797512565) (A':=(B 3055)) [(31,32),(25,26),(7,8),(1,2)] (a2 (b4 m7)) dX
lemma dZ:H 40349356069 (B 4015) 8:=V (M':=738380588) (A':=(B 3567)) [(11,9),(9,35),(9,27),(8,32),(8,15),(11,30),(9,24),(8,12),(0,3)] (a3 (b4 m7)) E3
lemma eA:H 56908537205 F 8:=a8 Wz (G A3 (G Bf a1)) aJ
lemma eB:H 11995710144 F 4:=V (M':=104025) (A':=F) [(4,3),(3,0),(16,33),(15,31),(12,30),(0,27),(0,10),(0,9),(4,25),(3,24),(0,7)] (a2 (b5 m7)) g0
lemma Y2:H 38168166435 F 4:=V (M':=104025) (A':=F) [(16,35),(15,31),(12,30),(4,29),(3,25),(0,24),(4,10),(4,5),(3,1),(1,9),(0,6)] (a3 (b5 m7)) g0
lemma eC:H 46892321515 F 7:=a8 Xa (G eB (G Y2 (G X9 a1))) aK
lemma eD:H 57797512565 F 7:=V (M':=46892321515) (A':=F) [(33,34),(31,32),(27,28),(25,26),(9,10),(7,8),(3,4),(1,2)] (a2 (b6 m7)) eC
lemma eE:H 40349356069 F 6:=V (M':=56908533813) (A':=F) [(29,34),(17,32),(16,26),(5,30),(4,24),(2,12)] (a3 (b6 m7)) X8
lemma eF:H 40349358400 F 6:=V (M':=31138631709) (A':=F) [(0,35),(0,29),(29,4),(4,34),(4,2),(16,26),(2,24),(12,32),(2,15),(0,33),(4,17),(3,11),(2,8),(0,6)] (a2 (b3 m7)) t4
lemma eG:H 55834791168 F 5:=V (M':=87381) (A':=F) [(0,4),(4,2),(2,12),(12,35),(0,6),(6,34),(4,32),(2,17),(0,11)] (a3 (b3 m7)) t1
lemma eH:H 57797729653 F 9:=a8 Xb (G eA (G eD (G eE (G eF (G Bm (G X3 (G X4 (G eG (G t1 (G A4 a1)))))))))) aL
lemma eI:H 55616683200 F 7:=V (M':=385971671) (A':=F) [(4,2),(2,28),(28,24),(24,35),(24,26),(1,10),(0,6),(6,34),(10,8),(0,16),(10,12),(8,31),(7,13),(6,14),(4,30),(2,29),(1,17),(0,11)] (a2 (b4 m8)) E6
lemma eJ:H 54526160000 (B 4079) 6:=V (M':=318846163) (A':=(B 4079)) [(0,1),(4,28),(28,24),(24,35),(1,10),(0,6),(10,34),(0,16),(10,12),(7,13),(6,31),(4,29),(1,17),(0,11)] (a3 (b4 m8)) q6
lemma eK:H 38168168675 (B 4079) 6:=V (M':=318846163) (A':=(B 4079)) [(16,13),(13,12),(12,28),(28,35),(16,31),(13,30),(12,29),(4,11),(4,10),(4,5),(1,7),(0,6)] (a2 (b5 m8)) q6
lemma D3:H 54525955250 (B 4079) 6:=V (M':=318846163) (A':=(B 4079)) [(4,0),(0,28),(28,24),(24,35),(4,34),(1,31),(0,29),(4,16),(0,12),(1,13),(4,11),(0,10),(4,6),(1,7),(0,5)] (a3 (b5 m8)) q6
lemma eL:H 822287473 F 5:=V (M':=352408917) (A':=F) [(26,29),(24,28),(8,17),(8,14),(10,12),(8,11),(6,16),(2,5),(0,4)] (a2 (b6 m8)) Br
lemma eM:H 55616683251 (B 4079) 9:=a8 Xc (G (a6 4079 (a5 Bs)) (G (a6 4079 (a5 eI)) (G eJ (G eK (G (a6 4079 (a5 Y2)) (G q6 (G D3 (G (a6 4079 (a5 eL)) a1)))))))) aM
lemma eN:H 872418612 F 4:=V (M':=104025) (A':=F) [(4,0),(0,29),(4,28),(3,26),(0,16),(3,12),(0,11),(4,15),(4,8),(3,10),(4,6),(3,5),(0,9),(0,2)] (a3 (b6 m8)) g0
lemma eO:H 58888031670 (B 4079) 7:=a8 Xd (G Y1 (G D3 (G (a6 4079 (a5 eN)) a1))) aN
lemma eP:H 42530245095 (B 4079) 7:=V (M':=58888031670) (A':=(B 4079)) [(30,10),(24,28),(11,35),(10,6),(8,32),(7,31),(6,34),(0,4)] (a2 (b3 m8)) eO
lemma eQ:H 59978550775 (B 4079) 8:=a8 Xe (G eP (G D3 a1)) aO
lemma Hq:Y 59978776055 (B 2031) 11 []:=e4 Mz (G nX a1) Ha
lemma Hr:Y 59978776055 (B 3055) 11 [34905131040]:=e4 Na (G (c1 (a3 (b3 m8)) E4) (G (a6 3055 (a5 X6)) (G (a6 3055 (a5 D2)) (G (c1 (a2 (b4 m9)) X7) (G (c1 (a3 (b4 m9)) Y0) (G (c1 (a2 (b5 m9)) Bz) (G dY a1))))))) Hb
lemma Hs:Y 59978776055 (B 4015) 11 [17452565520,34905131040]:=e4 Nb (G dZ a1) Hc
lemma Ht:Y 59978776055 (B 4079) 11 [1090785345,17452565520,34905131040]:=e4 Nc (G E4 (G X7 (G Y0 (G (a6 4079 (a5 X6)) (G (a6 4079 (a5 eH)) (G (a6 4079 (a5 D2)) (G eM (G eQ a1)))))))) Hd
lemma Hu:Y 59978776055 (B 4079) 11 [17452565520,34905131040]:=f6 1090785345 (a3 (b5 m9)) Hs Ht
lemma Hv:Y 59978776055 (B 4079) 11 [34905131040]:=f6 17452565520 (a2 (b6 m9)) Hr Hu
lemma Hw:Y 59978776055 (B 4079) 11 []:=f6 34905131040 (a3 (b6 m9)) Hq Hv
lemma Y3:H 59978776055 (B 4079) 11:=l8 Hw
lemma x2:H 59993193975 (B 4079) 12:=a8 Xf (G Y3 a1) aP
lemma eR:H 9666036288 F 3:=V (M':=3640) (A':=F) [(5,10),(11,33),(10,30),(5,21),(4,18),(3,6)] (a2 (b3 m9)) s0
lemma D4:H 44034165353 (B 4021) 7:=a8 Xg (G (a6 4021 (a5 eR)) a1) aQ
lemma eS:H 52626197617 (B 2037) 7:=V (M':=44034165353) (A':=(B 4021)) [(3,34),(21,22),(18,23),(9,10),(6,11),(5,30),(3,33),(3,4),(0,35)] (a3 (b3 m9)) D4
lemma eT:H 87381 (B 4021) 6:=a8 Xh (G (a6 4021 (a5 Bo)) a1) aR
lemma Y4:H 104025 (B 4085) 5:=a8 Xi (G (a6 4085 (a5 Bh)) a1) aS
lemma Y5:H 120669 (B 4021) 8:=a8 Xj (G eT (G (c1 (a2 (b4 n0)) Y4) (G (a6 4021 (a5 h5)) a1))) aT
lemma eU:H 64424759040 (B 2037) 8:=V (M':=120669) (A':=(B 4021)) [(0,4),(4,3),(3,2),(2,12),(12,35),(0,6),(6,34),(4,33),(3,32),(2,17),(0,11)] (a3 (b4 n0)) Y5
lemma eV:H 44034165353 (B 2037) 7:=V (M':=44034165353) (A':=(B 4021)) [(18,23),(6,11),(5,30),(3,33),(0,35)] (a2 (b5 n0)) D4
lemma eW:H 233016 (B 4085) 6:=V (M':=216372) (A':=(B 4085)) [(2,15),(8,9),(5,17),(4,16),(2,14),(2,3)] (a3 (b5 n0)) x8
lemma q4:H 79059 (B 3967) 5:=a8 Xk (G (a6 3967 (a5 Ba)) a1) aU
lemma eX:H 116508 (B 4085) 5:=V (M':=79059) (A':=(B 3967)) [(12,6),(6,15),(12,14),(0,1),(6,13),(6,7),(7,9),(6,8),(1,16),(0,10),(1,3),(0,2)] (a2 (b6 n0)) q4
lemma Y6:H 3770 F 4:=a8 Xl (G s0 a1) aV
lemma eY:H 3900 F 4:=V (M':=3770) (A':=F) [(7,8),(1,2)] (a3 (b6 n0)) Y6
lemma eZ:H 249600 F 4:=V (M':=3770) (A':=F) [(5,4),(4,1),(1,7),(1,9),(7,17),(5,16),(4,15),(3,14),(1,8)] (a2 (b3 n0)) Y6
lemma t0:H 249660 (B 4085) 8:=a8 Xm (G eW (G x8 (G (a6 4085 (a5 x5)) (G eX (G (a6 4085 (a5 eY)) (G (a6 4085 (a5 eZ)) a1)))))) aW
lemma D5:H 249660 (B 4093) 8:=V (M':=249660) (A':=(B 4085)) [] (a3 (b3 n0)) t0
lemma Y7:H 203889 (B 3061) 7:=a8 Xn (G (a6 3061 (a5 s1)) a1) aX
lemma fA:H 52613553216 (B 3061) 7:=V (M':=203889) (A':=(B 3061)) [(0,5),(12,17),(6,11),(5,35),(4,34),(0,30)] (a2 (b4 n1)) Y7
lemma fB:H 11811160779 (B 4085) 5:=V (M':=79059) (A':=(B 4085)) [(16,33),(13,31),(12,30),(9,10),(3,4)] (a3 (b4 n1)) x4
lemma fC:H 11995710144 (B 4085) 5:=V (M':=104025) (A':=(B 4085)) [(4,3),(3,0),(16,33),(15,31),(12,30),(0,27),(0,10),(0,9),(4,25),(3,24),(0,7)] (a2 (b5 n1)) Y4
lemma z8:H 11995710155 (B 3573) 7:=a8 Xo (G (c1 (a3 (b5 n1)) fB) (G (c1 (a2 (b6 n1)) fC) a1)) aY
lemma fD:H 54525955250 (B 3061) 7:=V (M':=11995710155) (A':=(B 3573)) [(0,35),(3,34),(24,27),(27,29),(24,28),(6,9),(9,11),(6,10),(3,30),(0,33),(3,5),(1,31),(0,4)] (a3 (b6 n1)) z8
lemma fE:H 54526160000 (B 3061) 7:=V (M':=11995710155) (A':=(B 3573)) [(0,3),(3,35),(3,1),(0,34),(24,27),(27,29),(24,28),(0,30),(1,33),(3,31),(1,6),(0,9),(9,17),(6,16),(3,13),(1,11),(0,10)] (a2 (b3 n1)) z8
lemma fF:H 318846163 (B 3061) 7:=V (M':=11995710155) (A':=(B 3573)) [(28,16),(28,13),(28,27),(27,12),(16,33),(13,31),(12,30),(9,10),(3,4)] (a3 (b3 n1)) z8
lemma fG:H 20719862995 (B 3061) 7:=V (M':=11995710155) (A':=(B 3573)) [(33,34),(27,28),(9,10),(3,4)] (a2 (b4 n2)) z8
lemma fH:H 55616683251 (B 3061) 11:=a8 Xp (G Y7 (G fA (G fD (G fE (G fF (G fG a1)))))) aZ
lemma fI:H 11537196 F 4:=V (M':=29127) (A':=F) [(6,8),(8,7),(7,23),(6,21),(8,20),(7,0),(6,2),(8,1),(7,11),(6,9),(1,12),(0,14),(2,13),(1,5),(0,3)] (a3 (b4 n2)) l5
lemma fJ:H 9586944 F 3:=V (M':=3640) (A':=F) [(4,10),(4,11),(11,3),(10,23),(3,20),(3,9),(5,17),(4,14),(3,8)] (a2 (b5 n2)) s0
lemma fK:H 11717420 (B 3829) 7:=a8 Xq (G (a6 3829 (a5 fI)) (G (a6 3829 (a5 fJ)) a1)) bA
lemma fL:H 13962105664 (B 3573) 7:=V (M':=11717420) (A':=(B 3829)) [(15,17),(14,33),(20,21),(14,23),(17,32),(15,2),(14,3),(3,5),(2,30),(8,9),(2,11),(5,18),(3,12),(2,6)] (a3 (b5 n2)) fK
lemma fM:H 54093 (B 3573) 6:=a8 Xr (G (a6 3573 (a5 Bk)) a1) bB
lemma fN:H 3461133 (B 3573) 6:=V (M':=54093) (A':=(B 3573)) [(9,21),(8,20),(6,18)] (a2 (b6 n2)) fM
lemma fO:H 3461965 (B 3573) 6:=a8 Xs (G fN a1) bC
lemma fP:H 13962105677 (B 3573) 9:=a8 Xt (G fL (G fO (G (c1 (a3 (b6 n2)) E1) a1))) bD
lemma fQ:H 15974460 (B 4087) 8:=V (M':=249660) (A':=(B 4085)) [(11,23),(10,22),(9,21),(8,20)] (a2 (b3 n2)) t0
lemma fR:H 31146233856 (B 4085) 8:=V (M':=249660) (A':=(B 4085)) [(16,17),(15,10),(15,8),(16,9),(14,11),(17,34),(16,4),(15,2),(14,3),(2,5),(11,33),(10,32),(9,30),(8,22),(5,21),(4,20),(3,18),(2,12)] (a3 (b3 n2)) t0
lemma Y8:H 48330362925 (B 4085) 9:=V (M':=48318569325) (A':=(B 4085)) [(11,23),(9,21),(8,20),(6,18)] (a2 (b4 n3)) x6
lemma fS:H 39728447525 F 3:=V (M':=2730) (A':=F) [(7,9),(11,35),(9,32),(7,30),(2,1),(1,0),(0,3)] (a3 (b4 n3)) l7
lemma fT:H 39728449893 (B 3829) 5:=a8 Xu (G (a6 3829 (a5 fS)) a1) bE
lemma D6:H 48318385005 (B 3829) 8:=a8 Xv (G fT (G (c1 (a2 (b5 n3)) Bc) (G (c1 (a3 (b5 n3)) E1) a1))) bF
lemma fU:H 56908320117 (B 3829) 8:=V (M':=48318385005) (A':=(B 3829)) [(33,34),(9,10),(3,4)] (a2 (b6 n3)) D6
lemma Y9:H 15974460 (B 4085) 8:=V (M':=249660) (A':=(B 4085)) [(11,23),(10,22),(9,21),(8,20)] (a3 (b6 n3)) t0
lemma fV:H 54760836339 (B 3935) 8:=V (M':=48318385005) (A':=(B 3829)) [(6,34),(31,8),(11,35),(9,30),(9,10),(8,7),(7,32),(6,33),(0,4),(1,2),(0,3)] (a2 (b3 n3)) D6
lemma fW:H 57358 F 3:=V (M':=2730) (A':=F) [(9,11),(11,15),(9,14),(7,13),(2,5)] (a3 (b3 n3)) l7
lemma fX:H 58254 (B 3829) 5:=a8 Xw (G (a6 3829 (a5 fW)) a1) bG
lemma Z0:H 7516221888 (B 3963) 5:=V (M':=58254) (A':=(B 3829)) [(13,32),(13,8),(7,31),(8,15),(7,9),(1,3),(3,30),(2,12),(1,6)] (a2 (b4 n4)) fX
lemma Z1:H 158080 F 3:=V (M':=2730) (A':=F) [(11,7),(11,3),(9,17),(7,5),(7,1),(5,14),(3,13),(1,8)] (a3 (b4 n4)) l7
lemma fY:H 40802347392 (B 3963) 5:=a8 Xx (G (a6 3963 (a5 Z1)) a1) bH
lemma fZ:H 41876093376 (B 3963) 7:=a8 Xy (G Z0 (G fY a1)) bI
lemma gA:H 162279 (B 3963) 7:=V (M':=41876093376) (A':=(B 3963)) [(5,0),(12,17),(6,11),(5,30),(2,32),(1,31),(0,35)] (a2 (b5 n4)) fZ
lemma gB:H 20401173696 F 4:=V (M':=29127) (A':=F) [(7,8),(7,0),(6,34),(7,1),(0,2),(0,12),(8,31),(7,13),(6,14),(2,30),(1,16),(0,10)] (a3 (b5 n4)) l5
lemma gC:H 24696157632 (B 3963) 7:=a8 Xz (G Z0 (G (a6 3963 (a5 gB)) a1)) bJ
lemma gD:H 224694 (B 3963) 7:=V (M':=24696157632) (A':=(B 3963)) [(17,11),(11,5),(5,4),(17,12),(12,2),(11,6),(6,1),(5,30),(4,34),(2,32),(1,31)] (a2 (b6 n4)) gC
lemma l3:H 95703 (B 3967) 7:=a8 Ya (G q4 (G (a6 3967 (a5 l5)) a1)) bK
lemma D7:H 212211 (B 3967) 7:=V (M':=95703) (A':=(B 3967)) [(8,17),(8,14),(10,12),(8,11),(7,13),(6,16),(2,5),(0,4)] (a3 (b6 n4)) l3
lemma gE:H 228855 (B 3963) 9:=a8 Yb (G gA (G gD (G (c1 (a2 (b3 n4)) D7) (G (c1 (a3 (b3 n4)) l3) a1)))) bL
lemma gF:H 54760836339 (B 3966) 8:=V (M':=48318385005) (A':=(B 3829)) [(33,35),(33,34),(31,32),(5,10),(7,2),(5,9),(3,11),(3,4),(2,1),(1,8),(0,6)] (a2 (b4 n5)) D6
lemma gG:H 45097159338 (B 3967) 5:=V (M':=79059) (A':=(B 3967)) [(0,1),(4,35),(1,33),(0,31),(4,16),(4,11),(0,12),(1,13),(0,9),(4,10),(4,5),(0,6),(1,7),(0,3)] (a3 (b4 n5)) q4
lemma gH:H 11811160779 (B 3967) 5:=V (M':=79059) (A':=(B 3967)) [(16,33),(13,31),(12,30),(9,10),(3,4)] (a2 (b5 n5)) q4
lemma Z2:H 37580966115 (B 3967) 5:=V (M':=79059) (A':=(B 3967)) [(16,35),(13,31),(12,30),(4,11),(4,10),(4,5),(1,7),(0,6)] (a3 (b5 n5)) q4
lemma z9:H 46170901227 (B 3967) 7:=a8 Yc (G gG (G gH (G Z2 a1))) bM
lemma gI:H 54760836339 (B 3967) 7:=V (M':=46170901227) (A':=(B 3967)) [(33,34),(9,10),(3,4)] (a2 (b6 n5)) z9
lemma gJ:H 57982283136 (B 3967) 7:=V (M':=95703) (A':=(B 3967)) [(0,4),(4,2),(2,1),(1,12),(12,35),(0,6),(6,34),(4,32),(2,31),(1,17),(0,11)] (a3 (b6 n5)) l3
lemma gK:H 54761045184 (B 3967) 7:=V (M':=95703) (A':=(B 3967)) [(4,0),(4,1),(1,10),(0,6),(6,35),(10,8),(0,16),(10,12),(8,34),(7,13),(6,14),(4,31),(2,30),(1,17),(0,11)] (a2 (b3 n5)) l3
lemma gL:H 24696157632 F 6:=V (M':=62415) (A':=F) [(6,7),(7,8),(7,0),(8,34),(6,3),(7,1),(0,2),(0,12),(9,32),(8,15),(7,13),(6,14),(3,31),(2,30),(1,16),(0,10)] (a3 (b3 n5)) x9
lemma gM:H 41876093376 F 6:=V (M':=62415) (A':=F) [(6,7),(8,9),(7,12),(12,35),(12,15),(9,32),(8,2),(7,1),(6,3),(3,31),(2,30),(1,17),(0,11)] (a2 (b4 n6)) x9
lemma gN:H 20401095891 (B 3967) 5:=V (M':=79059) (A':=(B 3967)) [(16,34),(13,31),(12,30)] (a3 (b4 n6)) q4
lemma gO:H 53687094450 (B 3967) 5:=V (M':=79059) (A':=(B 3967)) [(0,1),(4,35),(1,34),(0,31),(4,16),(0,12),(1,13),(4,11),(0,10),(4,6),(1,7),(0,5)] (a2 (b5 n6)) q4
lemma Hx:Y 59056029175 (B 3935) 10 []:=e4 Nd (G fV a1) He
lemma Hy:Y 59056029175 (B 3963) 10 [67645734912]:=e4 Nf (G gE a1) Hf
lemma Hz:Y 59056029175 (B 3966) 10 [258048,67645734912]:=e4 Ng (G gF a1) Hg
lemma Ia:Y 59056029175 (B 3967) 10 [63,258048,67645734912]:=e4 Nh (G D7 (G gI (G gJ (G l3 (G (a6 3967 (a5 Bt)) (G gK (G (a6 3967 (a5 gL)) (G (a6 3967 (a5 gM)) (G (a6 3967 (a5 X2)) (G Z2 (G gN (G gO a1)))))))))))) Hh
lemma Ib:Y 59056029175 (B 3967) 10 [258048,67645734912]:=f6 63 (a3 (b5 n6)) Hz Ia
lemma Ic:Y 59056029175 (B 3967) 10 [67645734912]:=f6 258048 (a2 (b6 n6)) Hy Ib
lemma Id:Y 59056029175 (B 3967) 10 []:=f6 67645734912 (a3 (b6 n6)) Hx Ic
lemma x3:H 59056029175 (B 3967) 10:=l8 Id
lemma Z3:H 46182170667 (B 3967) 7:=V (M':=46170901227) (A':=(B 3967)) [(11,23),(9,21),(7,19),(6,18)] (a2 (b3 n6)) z9
lemma gP:H 37590138915 (B 3967) 5:=V (M':=79059) (A':=(B 3967)) [(16,35),(13,31),(12,30),(4,23),(1,19),(0,18),(4,10),(4,5),(1,7),(0,6)] (a3 (b3 n6)) q4
lemma gQ:H 11012778 F 4:=V (M':=29127) (A':=F) [(6,8),(6,7),(8,23),(7,21),(6,19),(8,0),(6,2),(8,11),(7,1),(6,9),(2,12),(0,14),(2,5),(1,13),(0,3)] (a2 (b4 n7)) l5
lemma gR:H 11814044352 F 4:=V (M':=29127) (A':=F) [(7,6),(14,33),(13,31),(12,30),(6,2),(8,21),(7,1),(6,0),(2,19),(1,18),(0,9)] (a3 (b4 n7)) l5
lemma Z4:H 46182173419 (B 3967) 8:=a8 Yd (G Z3 (G z9 (G gP (G (a6 3967 (a5 gQ)) (G (a6 3967 (a5 gR)) a1))))) bN
lemma D8:H 158118 (B 4085) 5:=a8 Ye (G (a6 4085 (a5 Z1)) a1) bO
lemma gS:H 3250 F 3:=V (M':=2730) (A':=F) [(9,10),(3,4)] (a2 (b5 n7)) l7
lemma gT:H 208050 (B 4085) 5:=a8 Yf (G (a6 4085 (a5 gS)) a1) bP
lemma Z5:H 224694 (B 4085) 7:=a8 Yg (G x8 (G D8 (G gT a1))) bQ
lemma gU:H 241338 (B 4085) 7:=V (M':=224694) (A':=(B 4085)) [(2,15),(8,9),(5,17),(4,16),(2,14),(2,3),(1,13)] (a3 (b5 n7)) Z5
lemma gV:H 174762 (B 4085) 5:=V (M':=158118) (A':=(B 4085)) [(2,15),(8,9),(5,17),(2,14),(2,3),(1,13)] (a2 (b6 n7)) D8
lemma Z6:H 257982 (B 4085) 9:=a8 Yh (G t0 (G Z5 (G gU (G gV (G D8 a1))))) bR
lemma gW:H 33294249984 (B 4085) 9:=V (M':=257982) (A':=(B 4085)) [(14,15),(16,13),(13,17),(14,10),(13,8),(16,9),(14,7),(15,11),(17,34),(16,4),(15,2),(14,3),(13,1),(1,5),(11,33),(10,32),(9,31),(8,30),(7,22),(5,21),(4,20),(3,19),(2,18),(1,12)] (a3 (b6 n7)) Z6
lemma gX:H 54774205683 (B 3967) 8:=V (M':=46182173419) (A':=(B 3967)) [(33,34),(21,22),(9,10),(3,4)] (a2 (b3 n7)) Z4
lemma Z7:H 13578291 (B 3967) 7:=V (M':=95703) (A':=(B 3967)) [(13,16),(16,8),(16,6),(14,23),(13,7),(12,10),(10,22),(8,19),(7,18),(6,17),(2,5),(0,4)] (a3 (b3 n7)) l3
lemma gY:H 13110450 F 4:=V (M':=29127) (A':=F) [(6,8),(6,7),(8,23),(7,22),(6,19),(8,0),(6,2),(8,11),(7,1),(6,10),(2,12),(0,14),(2,5),(1,13),(0,4)] (a2 (b4 n8)) l5
lemma gZ:H 5059776 F 4:=V (M':=29127) (A':=F) [(8,7),(7,14),(14,22),(6,2),(8,19),(7,1),(6,0),(2,18),(1,16),(0,10)] (a3 (b4 n8)) l5
lemma hB:H 13315200 F 4:=V (M':=29127) (A':=F) [(6,8),(8,7),(6,12),(7,14),(14,23),(12,22),(7,0),(0,2),(8,19),(7,1),(6,17),(2,16),(1,11),(0,10)] (a2 (b5 n8)) l5
lemma Z8:H 13581555 (B 3967) 8:=a8 Yi (G Z7 (G D7 (G (a6 3967 (a5 gY)) (G (a6 3967 (a5 gZ)) (G (a6 3967 (a5 hB)) a1))))) bS
lemma hC:H 54774414528 (B 3967) 8:=V (M':=13581555) (A':=(B 3967)) [(0,5),(18,23),(12,17),(6,11),(5,35),(4,34),(1,31),(0,30)] (a3 (b5 n8)) Z8
lemma hE:H 16510910 (B 4085) 9:=a8 Yj (G Z6 a1) bT
lemma hG:H 6123543 (B 3967) 7:=V (M':=95703) (A':=(B 3967)) [(10,22),(8,20),(7,19),(6,18)] (a2 (b6 n8)) l3
lemma hH:H 54774411264 (B 3967) 7:=V (M':=95703) (A':=(B 3967)) [(4,1),(4,12),(2,13),(1,14),(0,10),(16,6),(14,35),(13,7),(12,8),(10,34),(8,31),(7,30),(6,23),(4,22),(2,19),(1,18),(0,17)] (a3 (b6 n8)) l3
lemma hI:H 54774202419 (B 3967) 7:=V (M':=46170901227) (A':=(B 3967)) [(33,34),(11,23),(9,22),(7,19),(6,18),(3,4)] (a2 (b3 n8)) z9
lemma hJ:H 57996435456 (B 3967) 7:=V (M':=95703) (A':=(B 3967)) [(4,10),(2,8),(1,7),(0,12),(12,35),(10,34),(8,32),(7,31),(6,23),(4,22),(2,20),(1,19),(0,17)] (a3 (b3 n8)) l3
lemma hO:H 52626197617 (B 4021) 7:=V (M':=44034165353) (A':=(B 4021)) [(33,34),(21,22),(9,10),(3,4)] (a2 (b4 n9)) D4
lemma Z9:H 31138633536 (B 4085) 8:=V (M':=249660) (A':=(B 4085)) [(14,15),(16,17),(17,34),(16,4),(15,2),(14,3),(3,5),(2,33),(8,9),(2,11),(5,32),(4,30),(3,12),(2,6)] (a3 (b4 n9)) t0
lemma hQ:H 52613553216 (B 4085) 6:=V (M':=203889) (A':=(B 4085)) [(0,5),(12,17),(6,11),(5,35),(4,34),(0,30)] (a2 (b5 n9)) e6
lemma hU:H 52613352561 (B 4085) 5:=V (M':=44023417449) (A':=(B 4085)) [(33,34),(9,10),(3,4)] (a3 (b5 n9)) y2
lemma hV:H 52613553265 (B 4085) 8:=a8 Yk (G hQ (G e6 (G hU a1))) bU
lemma hW:H 52626395185 (B 4085) 8:=V (M':=52613553265) (A':=(B 4085)) [(11,23),(10,22),(6,18)] (a2 (b6 n9)) hV
lemma Rg:Y 68719476735 (B 2015) 13 (B 2015):=b7 Kv (G (a6 2015 (a5 e2)) a1) Nx
lemma Rh:Y 68719476735 (B 2031) 13 (B 2031):=b7 Kw (G (c1 (a3 (b6 n9)) x2) a1) Ny
lemma Ri:Y 68719476735 (B 2037) 13 (B 2037):=b7 Kx (G eS (G eU (G eV (G (c1 (a2 (b3 n9)) t0) a1)))) Nz
lemma Rj:Y 68719476735 (B 2039) 13 (B 2039):=b7 Ky (G (a6 2039 (a5 e2)) a1) Oa
lemma Rk:Y 68719476735 (B 2043) 13 (B 2043):=b7 Kz (G (a6 2043 (a5 e2)) a1) Ob
lemma Rl:Y 68719476735 (B 2045) 13 (B 2045):=b7 La (G (c1 (a3 (b3 n9)) D5) a1) Oc
lemma Rm:Y 68719476735 (B 2046) 13 (B 2046):=b7 Lb (G (a6 2046 (a5 e2)) a1) Od
lemma Rn:Y 68719476735 (B 2047) 13 (B 2047):=b7 Lc (G (a6 2047 (a5 e2)) a1) Oe
lemma Ro:Y 68719476735 (B 3039) 13 (B 3039):=b7 Ld (G (a6 3039 (a5 e2)) a1) Of
lemma Rp:Y 68719476735 (B 3055) 13 (B 3055):=b7 Le (G (c1 (a2 (b4 o1)) x2) a1) Og
lemma Rq:Y 68719476735 (B 3061) 13 (B 3061):=b7 Lf (G fH a1) Oh
lemma Rr:Y 68719476735 (B 3063) 13 (B 3063):=b7 Lg (G (a6 3063 (a5 e2)) a1) Oi
lemma Rs:Y 68719476735 (B 3067) 13 (B 3067):=b7 Lh (G (a6 3067 (a5 e2)) a1) Oj
lemma Rt:Y 68719476735 (B 3069) 13 (B 3069):=b7 Li (G (c1 (a3 (b4 o1)) D5) a1) Ok
lemma Ru:Y 68719476735 (B 3070) 13 (B 3070):=b7 Lj (G (a6 3070 (a5 e2)) a1) Ol
lemma Rv:Y 68719476735 (B 3071) 13 (B 3071):=b7 Lk (G (a6 3071 (a5 e2)) a1) Om
lemma Rw:Y 68719476735 (B 3551) 13 (B 3551):=b7 Ll (G (a6 3551 (a5 e2)) a1) On
lemma Rx:Y 68719476735 (B 3567) 13 (B 3567):=b7 Lm (G E3 a1) Oo
lemma Ry:Y 68719476735 (B 3573) 13 (B 3573):=b7 Ln (G fP a1) Op
lemma Rz:Y 68719476735 (B 3575) 13 (B 3575):=b7 Lo (G (c1 (a2 (b5 o1)) fQ) a1) Oq
lemma Sa:Y 68719476735 (B 3579) 13 (B 3579):=b7 Lp (G (a6 3579 (a5 e2)) a1) Os
lemma Sb:Y 68719476735 (B 3581) 13 (B 3581):=b7 Lq (G (a6 3581 (a5 q5)) a1) Ot
lemma Sc:Y 68719476735 (B 3582) 13 (B 3582):=b7 Lr (G (a6 3582 (a5 e2)) a1) Ou
lemma Sd:Y 68719476735 (B 3583) 13 (B 3583):=b7 Ls (G (a6 3583 (a5 e2)) a1) Ov
lemma Se:Y 68719476735 (B 3807) 13 (B 3807):=b7 Lt (G (a6 3807 (a5 e2)) a1) Ow
lemma Sf:Y 68719476735 (B 3823) 13 (B 3823):=b7 Lu (G (c1 (a3 (b5 o1)) x2) a1) Ox
lemma Sg:Y 68719476735 (B 3829) 13 (B 3829):=b7 Lv (G (c1 (a2 (b6 o1)) fR) (G (c1 (a3 (b6 o1)) Y8) (G fU (G (c1 (a2 (b3 o1)) Y9) a1)))) Oy
lemma Sh:Y 68719476735 (B 3831) 13 (B 3831):=b7 Lw (G (a6 3831 (a5 e2)) a1) Oz
lemma Si:Y 68719476735 (B 3835) 13 (B 3835):=b7 Lx (G (a6 3835 (a5 q5)) a1) Pa
lemma Sj:Y 68719476735 (B 3837) 13 (B 3837):=b7 Ly (G (c1 (a3 (b3 o1)) D5) a1) Pb
lemma Sk:Y 68719476735 (B 3838) 13 (B 3838):=b7 Lz (G (a6 3838 (a5 q5)) a1) Pc
lemma Sl:Y 68719476735 (B 3839) 13 (B 3839):=b7 Ma (G (a6 3839 (a5 q5)) a1) Pd
lemma Sm:Y 68719476735 (B 3935) 13 (B 3935):=b7 Mb (G (c1 (a2 (b4 o3)) x3) a1) Pe
lemma Sn:Y 68719476735 (B 3951) 13 (B 3951):=b7 Mc (G (c1 (a3 (b4 o3)) Y3) a1) Pf
lemma So:Y 68719476735 (B 3957) 13 (B 3957):=b7 Md (G (c1 (a2 (b5 o3)) Z4) (G (c1 (a3 (b5 o3)) gW) (G (c1 (a2 (b6 o3)) gX) (G (c1 (a3 (b6 o3)) Z8) (G (c1 (a2 (b3 o3)) hC) (G (c1 (a3 (b3 o3)) hE) a1)))))) Pg
lemma Sp:Y 68719476735 (B 3959) 13 (B 3959):=b7 Me (G (c1 (a2 (b4 o4)) hG) (G (c1 (a3 (b4 o4)) Z3) (G (c1 (a2 (b5 o4)) hH) (G (c1 (a3 (b5 o4)) hI) (G (c1 (a2 (b6 o4)) hJ) (G (c1 (a3 (b6 o4)) Z7) a1)))))) Ph
lemma Sq:Y 68719476735 (B 3963) 13 (B 3963):=b7 Mf (G (c1 (a2 (b3 o4)) x3) a1) Pi
lemma Sr:Y 68719476735 (B 3965) 13 (B 3965):=b7 Mg (G (c1 (a3 (b3 o4)) x3) a1) Pj
lemma Ss:Y 68719476735 (B 3966) 13 (B 3966):=b7 Mh (G (c1 (b4 w4) x3) a1) Pk
lemma Su:Y 68719476735 (B 3967) 13 (B 3967):=b7 Mi (G x3 a1) Pl
lemma Sv:Y 68719476735 (B 3999) 13 (B 3999):=b7 Mj (G (a6 3999 (a5 e2)) a1) Pm
lemma Sw:Y 68719476735 (B 4015) 13 (B 4015):=b7 Mk (G (c1 (b5 w4) x2) a1) Pn
lemma Sx:Y 68719476735 (B 4021) 13 (B 4021):=b7 Ml (G (c1 (b6 w4) x6) (G hO (G Y5 (G (c1 (a2 (b3 w4)) Z9) a1)))) Po
lemma Sy:Y 68719476735 (B 4023) 13 (B 4023):=b7 Mm (G (a6 4023 (a5 e2)) a1) Pp
lemma Sz:Y 68719476735 (B 4027) 13 (B 4027):=b7 Mn (G (a6 4027 (a5 e2)) a1) Pq
lemma Ta:Y 68719476735 (B 4029) 13 (B 4029):=b7 Mo (G (a6 4029 (a5 q5)) a1) Pr
lemma Tb:Y 68719476735 (B 4030) 13 (B 4030):=b7 Mp (G (a6 4030 (a5 e2)) a1) Ps
lemma Tc:Y 68719476735 (B 4031) 13 (B 4031):=b7 Mq (G (a6 4031 (a5 e2)) a1) Pt
lemma Td:Y 68719476735 (B 4063) 13 (B 4063):=b7 Mr (G (a6 4063 (a5 e2)) a1) Pu
lemma Te:Y 68719476735 (B 4079) 13 (B 4079):=b7 Ms (G x2 a1) Pv
lemma Tf:Y 68719476735 (B 4085) 13 (B 4085):=Cb (k:=10) Mt (G hW (G Y9 (G Z9 (G Y8 a1)))) (a3 (b3 w4)) Pw
lemma Tg:Y 68719476735 (B 4087) 13 (B 4087):=b7 Mu (G (a6 4087 (a5 e2)) a1) Px
lemma Th:Y 68719476735 (B 4091) 13 (B 4091):=b7 Mv (G (a6 4091 (a5 e2)) a1) Py
lemma Ti:Y 68719476735 (B 4093) 13 (B 4093):=b7 Mw (G (a6 4093 (a5 q5)) a1) Pz
lemma Tj:Y 68719476735 (B 4094) 13 (B 4094):=b7 Mx (G (a6 4094 (a5 e2)) a1) Qa
lemma Tk:Y 68719476735 (B 4095) 13 (B 4095):=b7 My (G q5 a1) Qb
abbrev I4:List ℕ:=[2015,2031,2037,2039,2043,2045,2046,2047,3039,3055,3061,3063,3067,3069,3070,3071,3551,3567,3573,3575,3579,3581,3582,3583,3807,3823,3829,3831,3835,3837,3838,3839,3935,3951,3957,3959,3963,3965,3966,3967,3999,4015,4021,4023,4027,4029,4030,4031,4063,4079,4085,4087,4091,4093,4094,4095]
abbrev Fb:List E:=T 68719476735 7524235174 [] F
abbrev Eq:List (List E):=Fb.sublists.filter (fun l=>d4 68719476735 [] l&&X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ee:Eq.all (fun l=>I4.any (fun m=>l.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dm:F.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=by decide +kernel
theorem Cv {m:ℕ} (h:Y 68719476735 (B m) 13 (B m)) (zs:List ℕ)
  (hk:zs.length<=13) :
  ¬g1 (b2 68719476735) (d0 68719476735) 7524235174 true 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp Dm x (H0 F m x hx)
  simpa [Bool.and_eq_true,e5,and_assoc] using hp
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
theorem El
  (every:∀ m ∈ I4,Y 68719476735 (B m) 13 (B m)):y6 68719476735 13:=by
 apply a5
 apply l8
 have chk:Z 68719476735 7524235174 61195241561 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 []=true:=by decide +kernel
 apply Dq (B4 (A:=F) chk) a1
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Ee l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Cv (every m hm) zs hz hp
lemma Eg:y6 68719476735 13:=El (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rg (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rh (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Ri (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rj (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rk (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rl (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rm (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rn (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Ro (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rp (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rq (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rr (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rs (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rt (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Ru (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rv (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rw (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rx (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Ry (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Rz (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sa (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sb (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sc (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sd (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Se (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sf (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sg (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sh (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Si (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sj (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sk (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sl (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sm (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sn (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) So (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sp (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sq (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sr (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Ss (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Su (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sv (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sw (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sx (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sy (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Sz (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Ta (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Tb (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Tc (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Td (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Te (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Tf (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Tg (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Th (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Ti (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Tj (G (P:=fun m:ℕ=>Y 68719476735 (B m) 13 (B m)) Tk a1))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,C6 g)
  (hnc:PEqualNP.NotBracket.notCount C<=1) (hs:C.size<=13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(7524235174:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,d7 d1 (D9 d1) (c3 k9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Fg i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:c3 k9 i=0
      . exact Or.inl hx0
      . by_cases hx1:c3 k9 i=d1
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Ei K0 (Nat.le_of_not_lt h))
 have hfin:c3 (w8 C.gates k9) C.output=e1:=by
  rw [← Ff,c3,Eo,List.map_map]
  congr 1;unfold k9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hnc':(C.gates.filter h9).length<=(if true then 1 else 0):=by
  rw [← Cm C]
  exact hnc
 have hb:=G8 (Ep C.gates hF B3.1 B3.2.1 true 12 k9 (D9 d1) hnc' K0 Nv hinv C.output hfin) hs
 rw [← B3.2.2] at hb
 exact Eg hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Uz (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hnc:PEqualNP.NotBracket.notCount C<=1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (7524235174:ℕ).testBit (6*u.val+v.val)) C):14<=C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124840__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hnc (by omega) hr
def C8:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[8,10]⟩,⟨.or,[3,10]⟩,⟨.or,[1,9]⟩,⟨.or,[13,14]⟩,⟨.and,[2,12]⟩,⟨.or,[5,6]⟩,⟨.or,[4,16]⟩,⟨.and,[15,17]⟩,⟨.or,[0,11]⟩,⟨.or,[19,20]⟩,⟨.or,[15,17]⟩,⟨.and,[21,22]⟩,⟨.or,[18,23]⟩,⟨.not,[24]⟩],25⟩
theorem Uj:PEqualNP.MetaComplexity.FanInTwo C8:=by
 intro g hg
 simp only [C8,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124840__k14_aux
open PEqualNP.Outside.V_meta_124840__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124840__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7524235174 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7524235174 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨C8, Uj, ?_, ?_, ?_, ?_⟩, fun C hb hrb hnc hr => Uz C hb hrb hnc hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
