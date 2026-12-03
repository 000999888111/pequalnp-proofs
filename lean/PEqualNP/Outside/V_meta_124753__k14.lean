import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_124753__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def Si (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def Hd (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Si bop uop A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i7:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',Hd bop uop s z s'/\i7 zs s'
variable {bop uop goal}
theorem k9 {zs:List α} {s:Finset α} (h:i7 bop uop goal zs s) :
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
theorem H8 (D:α->Prop) (hd:D goal)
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
theorem C8 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i7 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=k9 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
def w1:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\w1 xs ys)
 | _,_=>False
lemma Eg (pfx:List ℕ) {xs ys:List ℕ} (h:w1 xs ys) :
  w1 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Fh:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ w1 ys xs:=by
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
theorem A9 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem v4 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem Z {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Gg {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem x4 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma D7 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma e6 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma d7 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma w3 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem h5 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a6 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma A7 (x l:ℕ):a6 x l=(x/64^l) % 64:=by
 unfold a6
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma g7 (x:ℕ):a6 x 0=x % 64:=by rw [A7];simp
lemma g6 (x l:ℕ):a6 x (l+1)=a6 (x/64) l:=by
 rw [A7,A7,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma m4 (x y l:ℕ):a6 (x&&&y) l=a6 x l&&&a6 y l:=by
 unfold a6
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma y0 (x y l:ℕ):a6 (x|||y) l=a6 x l|||a6 y l:=by
 unfold a6
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma I5:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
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
  have h0:x % 64+y % 64 < 64:=by simpa [g7] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a6 (x/64) l+a6 (y/64) l < 64:=fun l hl=>by
   simpa [g6] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [g7,g7,g7,hmod]
    | succ l=>rw [g6,g6,g6,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma g4:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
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
  have h0:y % 64<=x % 64:=by simpa [g7] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a6 (y/64) l<=a6 (x/64) l:=fun l hl=>by
   simpa [g6] using hle (l+1) (Nat.succ_lt_succ hl)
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
     have hhd:b % 64<=a % 64:=by simpa [g7] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [g6] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [g7,g7,g7,hmod]
  | succ l=>rw [g6,g6,g6,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def f8:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f8 L
def j5 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j5 K rest
lemma u9:∀ (L x:ℕ),x < 64^L ->
  (x&&&f8 L=f8 L<->∀ l < L,32<=a6 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [f8]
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
  unfold f8
  have hm:(32+64*f8 L) % 64=32:=by omega
  have hd:(32+64*f8 L)/64=f8 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [g7];exact h0
    | succ l=>rw [g6];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [g7] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [g6] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma J0 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (hLb:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  j5 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a6 (j5 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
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
    | zero=>rw [g7];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [g6]
     have hdiv:((32+K - p.2)+64*j5 K rest)/64=j5 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma x3 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma D8 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma D4 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Fj {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Eu {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Fa {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Fk {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Fm {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma t6 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def b7 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d1 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d9 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma B0 (M a b:ℕ):b7 M a b=b7 M b a:=by
 simp [b7,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma g8 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma h7 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma x9 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma m5 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma J3 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:d9 M' av (a&&&M')) (hb:d9 M' av (b&&&M'))
  (hz:z ∈ b7 M a b) :
  d9 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ b7 M' a' b'):=by
 simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [g8] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,g8];simpa [Nat.and_self] using hb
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
       . rw [ha1,Nat.or_comm,m5 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,m5 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma J4 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:d9 M' av (a&&&M')) (hz:z ∈ d1 M a) :
  d9 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d1 M' a'):=by
 simp only [d1,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [x9 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def c8 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma i2 (M' w:ℕ):c8 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold c8;simp
end MaskOps
section Encoding
def l8:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*l8 l
theorem D3 (l:List Bool) (i:ℕ):(l8 l).testBit i=l.getD i false:=by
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
def f1 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=l8 (pairs.map fun pq=>w.testBit pq.1)
def f5 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=l8 (pairs.map fun pq=>w.testBit pq.2)
lemma K1 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma i4 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (f1 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [f1,D3,K1]
lemma i3 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (f5 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [f5,D3,K1]
lemma He (pairs:List (ℕ×ℕ)) (a b:ℕ):f1 pairs (a&&&b)=f1 pairs a&&&f1 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i4,i4,i4]
 split_ifs <;> simp
lemma Iv (pairs:List (ℕ×ℕ)) (a b:ℕ):f1 pairs (a|||b)=f1 pairs a|||f1 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i4,i4,i4]
 split_ifs <;> simp
lemma Gp (pairs:List (ℕ×ℕ)) (a b:ℕ):f5 pairs (a&&&b)=f5 pairs a&&&f5 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i3,i3,i3]
 split_ifs <;> simp
lemma Iu (pairs:List (ℕ×ℕ)) (a b:ℕ):f5 pairs (a|||b)=f5 pairs a|||f5 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i3,i3,i3]
 split_ifs <;> simp
lemma Hf {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  f1 pairs (M^^^a)=(2^pairs.length - 1)^^^f1 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i4,i4]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Gq {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  f5 pairs (M^^^a)=(2^pairs.length - 1)^^^f5 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i3,i3]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def j6 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
lemma K4 (M target:ℕ) (cells:List ℕ) :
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
structure m0 where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
section FastEval
def d3 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def z9 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem k5 (n:ℕ) (f:ℕ->Bool):d3 n f=f n:=by cases n <;> rfl
theorem Sh {α:Type} (n:ℕ) (f:ℕ->α):z9 n f=f n:=by cases n <;> rfl
def c7 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem e9 (x y:Bool):c7 x y=(x||y):=by cases x <;> rfl
def t1 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def u3 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Hg (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):t1 ls a b s=true:=by
 unfold t1;simp only [h5]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Gj (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):u3 ls a s=true:=by
 unfold u3;simp only [h5]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def d0 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b6 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (d0 d w) ih) ws
theorem t8 (d:Bool):b6 d []=0:=rfl
theorem h8 (d:Bool) (w:E) (ws:List E):b6 d (w::ws)=(d0 d w)|||b6 d ws:=rfl
theorem K8 (d:Bool) (l1 l2:List E):b6 d (l1++l2)=b6 d l1|||b6 d l2:=by
 induction l1 with
 | nil=>simp [t8]
 | cons x xs ih=>simp [h8,ih,Nat.or_assoc]
theorem A5 (d:Bool) (ws:List E) (r:ℕ) :
  (b6 d ws).testBit r=ws.any (fun w=>(d0 d w).testBit r):=by
 induction ws with
 | nil=>simp [t8]
 | cons w ws ih=>simp [h8,ih]
def v3 (m60:ℕ) (ws:List E):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun b8 sA=>Nat.beq (Nat.lor b8 sA) m60)
  (fun w tl ih =>
   z9 (Nat.land w.hi w.s1) (fun wA =>
   z9 (b6 true tl) (fun suf =>
   fun b8 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (d3 (Nat.lor b8 w.s0) (fun r1 =>
      d3 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (c7
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih b8 s1) (Nat.beq (Nat.lor (Nat.lor b8 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih b8 s1) (Nat.beq (Nat.lor (Nat.lor b8 s1) suf) m60))
        (Nat.beq r1 b8))))
     true (Nat.beq (Nat.lor b8 sA) m60))))
  ws
def v6 (m60:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool) (v3 m60 ws 0 0) true (Nat.beq (b6 false ws) m60)
def E9 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Iw (z:ℕ) (ws:List E):E9 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (E9 z xs) true (Nat.beq z x.tt)=_
  rw [h5,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def i9 (cell z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (E9 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem K2 {cell z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map E.tt) :
  i9 cell z ws=true:=by
 unfold i9;simp only [h5,Iw]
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
def y5 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem O9 (xs:List E):∀ acc k,y5 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change y5 xs (x::acc) k=_;rw [ih];simp
def g0 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem L8 (target:ℕ) (ws:List E):g0 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [g0];rfl
  | cons _ _=>simp [g0]
def j7 (target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c7 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c7 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def u0 (cell target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c7 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (d3 (Nat.land a.tt b.tt) fun ab =>
     d3 (Nat.lor a.tt b.tt) fun aob =>
      c7 (Nat.beq a.tt target)
      (c7 (Nat.beq b.tt target)
      (c7 (Nat.beq ab target)
      (c7 (Nat.beq aob target)
      (c7 (Nat.beq ab ngoal)
      (c7 (Nat.beq aob ngoal)
       (d3 (Nat.xor cell a.tt) fun na =>
       d3 (Nat.xor cell b.tt) fun nb =>
        c7 (Nat.beq (Nat.land na b.tt) target)
        (c7 (Nat.beq (Nat.lor na b.tt) target)
        (c7 (Nat.beq (Nat.land a.tt nb) target)
           (Nat.beq (Nat.lor a.tt nb) target))))))))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d3 (Nat.land a.tt b.tt) fun ab =>
      d3 (Nat.lor a.tt b.tt) fun aob =>
       c7 (Nat.beq a.tt target)
       (c7 (Nat.beq b.tt target)
       (c7 (Nat.beq c.tt target)
       (c7 (Nat.beq (Nat.land ab c.tt) target)
       (c7 (Nat.beq (Nat.lor aob c.tt) target)
       (c7 (Nat.beq (Nat.lor ab c.tt) target)
       (c7 (Nat.beq (Nat.land aob c.tt) target)
       (c7 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (c7 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (c7 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def w5 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem O8 (ws:List E):w5 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change w5 _+1=_+1;rw [ih]
def v9 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls z:ℕ) (c:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (v6 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (b6 false c) m60))
  chkT
def U4 (m60 guard:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 (d3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
  d3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
  d3 (Nat.xor zlo zhi) fun zs1 =>
  d3 (Nat.land zlo zs1) fun zs0 =>
  d3 (Nat.lor (Nat.lor pmCut (b6 d post)) (Bool.rec (motive:=fun _=>ℕ) zs0 zs1 d)) fun baseZ =>
  y5 mid post fun m=>y5 pre m fun r =>
   c7
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (v9 m60 false (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
      (Nat.beq baseZ m60))
     (Nat.ble (Nat.sub sz 1) maxNext))
   (c7
    (Bool.rec (motive:=fun _=>Bool) false
     (d3 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (v9 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
        (Nat.beq (Nat.lor baseZ sa) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble sz maxNext))
   (c7
    (Bool.rec (motive:=fun _=>Bool) false
     (d3 (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (v9 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
        (Nat.beq (Nat.lor baseZ sb) m60))
       (Nat.beq (Nat.land pzb guard) guard))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (d3 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
      Bool.rec (motive:=fun _=>Bool) false
       (v9 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
       (Nat.beq (Nat.land pzab guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))))
def U5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 d3 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 d3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 d3 (Nat.lor x y) fun zc =>
 d3 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (U4 m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
    (i9 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def w4 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 d3 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (U5 cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
   (t1 ls a.tt b.tt tt)
def B3 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (sa:ℕ) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   d3 (d0 d b) fun sb =>
    Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut sb)) true
      (w4 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
     true
     (w4 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
  rem mid pmCut
def y4 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   d3 (d0 d a) fun sa =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut sa)) true
     (B3 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
  rem pre preCut
def j1 (pre mid post:List E):List E:=pre.reverse++(mid.reverse++post)
def q3 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List m0 :=
 if chkT then (if Nat.beq (b6 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if v6 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem Fw (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (c:List E) :
  v9 m60 chkT chkS next ls pz c=(q3 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold v9 q3;simp only [h5]
 cases chkT <;> cases chkS <;> cases Nat.beq (b6 false c) m60 <;> cases v6 m60 c <;> simp
def j0 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r post:List E) (isOr:Bool):List m0 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !t1 ls a.tt b.tt tt then [] else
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
 let baseZ:=Nat.lor (Nat.lor pmCut (b6 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then q3 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then q3 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then q3 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then q3 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def m8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  List E->List E->ℕ->List m0
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=d0 d b
  let r:=j1 pre mid post
  j0 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  j0 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  m8 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def i5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List m0
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=d0 d a
  m8 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  i5 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma D2 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem O6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  w4 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
   (j0 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (j1 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold w4 U5 U4 j0 j1
 simp only [k5,h5,O9,e9,Fw]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases t1 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases i9 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          D2,hd,Bool.and_assoc]
 . cases t1 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases i9 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          D2,hd,Bool.and_assoc]
theorem Gf (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  ∀ rem mid pmCut,
   B3 cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
    (m8 cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change d3 (d0 d b) (fun sb =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (B3 cell m60 guard d maxNext sz ls pz next ws a sa pre post (b::mid) (Nat.lor pmCut sb)) true
     (w4 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
    true
    (w4 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))=_
  rw [k5,h5,h5,ih,O6,O6]
  simp only [m8,List.any_append]
  cases (j0 cell m60 guard d maxNext sz ls pz ws a b sa (d0 d b) pmCut (j1 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (j0 cell m60 guard d maxNext sz ls pz ws a b sa (d0 d b) pmCut (j1 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem M2 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   y4 cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
    (i5 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change d3 (d0 d a) (fun sa =>
   Bool.rec (motive:=fun _=>Bool)
    (y4 cell m60 guard d maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut sa)) true
    (B3 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))=_
  rw [k5,h5,ih,Gf]
  simp only [i5,List.any_append]
  cases (m8 cell m60 guard d maxNext sz ls pz ws a (d0 d a) pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
def U (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def X (m60 guard binit k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (U l)) guard) guard &&
 Nat.beq (b6 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then v6 m60 l else true)
end FastEval
section Soundness
def y2 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a6 x l<=1/\(a6 x l=1->P l)
structure b9 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=f1 pairs w.tt
 hhi:w.hi=f5 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:y2 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:y2 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma l3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) :
  y2 w.c lanes.length (fun l=>c8 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ t6 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,y0]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=D8 ha1 hb1
 refine ⟨h1,fun he=>(i2 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma m3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i4,i3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma A3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i4,i3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma x7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,i4,i3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Ib {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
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
 . rw [g8,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,He]
 . rw [ha.hhi,hb.hhi,Gp]
 . refine ⟨t6 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [y0]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=D8 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g8]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨x3 ha.hb.1,fun l hl=>?_⟩
   rw [m4]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=D4 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [g8,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Ng {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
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
 . rw [ha.hlo,hb.hlo,Iv]
 . rw [ha.hhi,hb.hhi,Iu]
 . refine ⟨x3 ha.ha.1,fun l hl=>?_⟩
   rw [m4]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=D4 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h7,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨t6 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [y0]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=D8 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h7]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,m5 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,m5 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Ic {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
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
 . rw [ha.hlo,Hf (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Gq (fun pq h=>(hM_p pq h).2)]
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
   dsimp only;rw [x9 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [x9 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Ej {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a6 (a.c&&&b.c) l<=a6 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m4,y0]
 . exact Eu h1 h2 h3 h4
 . exact Fa h1 h2 h3 h4
lemma Gm (M p q a b z:ℕ) (hz:z ∈ b7 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Hj (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d1 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d1,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma v5 (M p q a b z:ℕ) (hz:z ∈ b7 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Gh (M p q a b z:ℕ) (hz:z ∈ b7 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma v2 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:i7 (b7 M) (d1 M) target zs (ws.map E.tt).toFinset) :
  b6 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [A5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=H8 (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Gm M pairs[r].1 pairs[r].2) (Hj M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [x7 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d0 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [x7 (hwf w hw)] at hwr;simp [hr] at hwr
lemma v0 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:i7 (b7 M) (d1 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  b6 false ws=2^pairs.length - 1:=by
 have hcard_le:=k9 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [A5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=C8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (v5 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [m3 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d0 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [m3 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Dy {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),i7 (b7 M) (d1 M) target zs s->s.card=zs.length ->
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
  have htcard:=k9 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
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
      obtain ⟨w,hw,hd⟩:=C8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (v5 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases v5 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases v5 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Gh M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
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
    obtain ⟨w,hw,hd⟩:=C8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (v5 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma A8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List E) (hwf:∀ w ∈ rest,b9 M pairs lanes w)
  (R S:Finset ℕ) (b8 sA:ℕ)
  (hR:R ⊆ (rest.map E.tt).toFinset) (hS:S ⊆ (rest.map E.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),b8.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length<=r->b8.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor b8 sA) (b6 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,d7,d7]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,A5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [x7 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [x7 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(d0 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(d0 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [x7 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Ef {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List E),(ws.map E.tt).Nodup->(∀ w ∈ ws,b9 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (b8 sA:ℕ),
   R ⊆ (ws.map E.tt).toFinset->S ⊆ (ws.map E.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),b8.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length<=r->b8.testBit r=false/\sA.testBit r=false) ->
   v3 (2^pairs.length - 1) ws b8 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S b8 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor b8 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,d7];apply Nat.eq_of_testBit_eq;intro r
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
  change (z9 (Nat.land w.hi w.s1) (fun wA=>z9 (b6 true rest) (fun suf =>
   fun b8 sA=>Bool.rec (d3 (Nat.lor b8 w.s0) (fun r1=>d3 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (c7
     (Bool.rec false (v3 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (v3 (2^pairs.length - 1) rest b8 s1) (Nat.beq (Nat.lor (Nat.lor b8 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (v3 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (v3 (2^pairs.length - 1) rest b8 s1) (Nat.beq (Nat.lor (Nat.lor b8 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 b8))))
    true (Nat.beq (Nat.lor b8 sA) (2^pairs.length - 1))))) b8 sA=true
  simp only [Sh,k5,h5]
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
     rw [d7,Nat.testBit_lor,m3 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length<=r->b8.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d7,Nat.testBit_lor,e6,A3 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor b8 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [d7,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [d7,Nat.testBit_lor,m3 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),b8.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [d7,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [d7,Nat.testBit_lor,e6,A3 hwf_w];simp [hr,hu1,hu2]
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
       . right;left;rw [d7,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,d7,Nat.testBit_lor,m3 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [d7,Nat.testBit_lor,e6,A3 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=A8 rest hwf_r (R.erase w.tt) (S.erase w.tt) b8 (Nat.lor sA (Nat.land w.hi w.s1))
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
         . left;rw [d7,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [d7,Nat.testBit_lor,m3 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,d7,Nat.testBit_lor,e6,A3 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=A8 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b8 w.s0) sA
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
          have hsuf:=A8 rest hwf_r R (S.erase w.tt) b8 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) b8 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=A8 rest hwf_r (R.erase w.tt) S (Nat.lor b8 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor b8 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma C6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:i7 (b7 M) (d1 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  v6 (2^pairs.length - 1) ws=true:=by
 unfold v6;rw [h5]
 by_cases h0:Nat.beq (b6 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=k9 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=v0 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Dy hp zs (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Ef ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma J7 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:i7 (b7 M) (d1 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  j7 target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=x4 hnd h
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
     simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [j7,e9,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [j7,e9,Bool.or_eq_true,Nat.beq_eq,e6];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [j7,e9,Bool.or_eq_true,Nat.beq_eq,d7];right;rw [h1,h2,Nat.or_comm,← he]
  . have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=x4 hnd hs'
    simp only [d1,Finset.mem_filter,Finset.mem_singleton] at hz
    have hae:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
    simp [j7,e9,hx,hae]
lemma J8 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:i7 (b7 M) (d1 M) target zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  u0 M target (M^^^target) ws=true:=by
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
 . have hr1:=J7 hnd h h1
   cases ws with
   | nil=>simp [j7] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [u0,j7] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [j7,e9,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [u0,k5,e9,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [j7] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=k9 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨e4,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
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
         simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp [u0,e9,hxt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [u0,k5,e9,Bool.or_eq_true,Nat.beq_eq,e6,d7,w3]
     have hmem_xy:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [← hxyfs] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . have hab_xy:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
        have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
        have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
         first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hz1_op:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
        simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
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
         simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
         have htz:target=z1&&&c\/target=z1|||c:=by
          rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         simp only [u0,k5,e9,Bool.or_eq_true,Nat.beq_eq,e6,d7]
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
def d4 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a6 w.c l).sum
lemma En {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d4 ws l<=((ws.map E.tt).toFinset.filter (fun t=>c8 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d4]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(l3 hwf_w).2 l hl
  simp only [d4,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>c8 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:c8 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d4 at iht;omega
  . have hc0:a6 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
lemma El {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (post:List E) (c:m0),
   (c ∈ j0 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor accCut (b6 d l1)) (j1 pre (l1.reverse++acc) post) post false \/
    c ∈ j0 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor accCut (b6 d l1)) (j1 pre (l1.reverse++acc) post) post true) ->
   c ∈ m8 cell m60 guard d maxNext sz ls pz ws a (d0 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,m8,List.mem_append,List.reverse_nil,t8,d7,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,m8,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d0 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,h8,d7,Nat.or_assoc] using hc
lemma Em {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 post:List E) (c:m0),
   (c ∈ j0 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor (Nat.lor accCut (b6 d l0)) (b6 d l1)) (j1 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ j0 cell m60 guard d maxNext sz ls pz ws a b (d0 d a) (d0 d b)
      (Nat.lor (Nat.lor accCut (b6 d l0)) (b6 d l1)) (j1 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ i5 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,i5,List.mem_append,List.reverse_nil,t8,d7,Nat.or_zero] at hc ⊢
  left;exact El l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,i5,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d0 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,h8,d7,Nat.or_assoc] using hc
lemma K3 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):d4 l1 l=d4 l2 l :=
 (hp.map _).sum_eq
def i0 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*i0 tt rest
def i1 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*i1 tt rest
lemma Eo (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  y2 (i0 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [i0],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold i0
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [g7];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*i0 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e6] using he
    | succ l =>
     rw [g6]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*i0 tt rest)/64 =
       i0 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Ep (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  y2 (i1 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [i1],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold i1
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [g7];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*i1 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e6] using he
    | succ l =>
     rw [g6]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*i1 tt rest)/64 =
       i1 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma M1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,b9 M pairs lanes w) (hlen:ws.length<=63) :
  U ws < 64^lanes.length /\
  ∀ l < lanes.length,a6 (U ws) l=d4 ws l/\d4 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [U,d4,A7],by simp [d4]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=l3 hwf_w
  have hadd:=I5 lanes.length w.c (U rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a6 (w.c+U rest) l=a6 w.c l+d4 rest l /\
   a6 w.c l+d4 rest l<=rest.length+1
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
def M8:Bool->Finset α->α->Prop
 | false,A,z=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true,A,z=>∃ a,A={a}/\z ∈ uop a
def g9 (u:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,M8 bop uop u A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def e1:Bool->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nb,z::zs,s =>
   (∃ s',g9 bop uop false s z s'/\e1 nb zs s') \/
   (nb=true/\∃ s',g9 bop uop true s z s'/\e1 false zs s')
variable {bop uop goal}
theorem K5 {nb:Bool} {k n:ℕ} {av:Finset α} (h:e0 bop uop goal nb k av) (hle:k<=n) :
  e0 bop uop goal nb n av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact Or.inl ih
theorem C7 {k:ℕ} {av:Finset α} (h:e0 bop uop goal false k av) :
  e0 bop uop goal true k av:=by
 induction k generalizing av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem A4 {nb:Bool} {k:ℕ} {av1 av2:Finset α} (h:e0 bop uop goal nb k av1) (hsub:av1 ⊆ av2) :
  e0 bop uop goal nb k av2:=by
 induction k generalizing nb av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hnb,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hnb,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem C4 {used:Bool} {u:ℕ} {av0 av1 av2:Finset α}
  (h:e2 bop uop used u av0 av1) (hsub:av2 ⊆ av1):e2 bop uop used u av0 av2:=by
 induction u generalizing used av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hu,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hu,a,ha,z,hz,ih tail⟩)
theorem I1 {u:ℕ} {av0 av:Finset α} (h:e2 bop uop false u av0 av) :
  e2 bop uop true u av0 av:=by
 induction u generalizing av0 with
 | zero=>exact h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem J2 {nb:Bool} {u m:ℕ} {av0 av:Finset α}
  (hr:e2 bop uop (!nb) u av0 av) (hb:e0 bop uop goal nb m av) :
  e0 bop uop goal true (u+m) av0:=by
 have go:∀ (used nb':Bool) (u:ℕ) (av0:Finset α),
   (used=true->nb'=false) ->
   e2 bop uop used u av0 av->e0 bop uop goal nb' m av ->
   e0 bop uop goal (used||nb') (u+m) av0:=by
  intro used nb' u;induction u generalizing used with
  | zero =>
   intro av0 _ hr hb
   have hsub:=A4 hb hr
   rw [Nat.zero_add]
   cases used <;> cases nb' <;> simp only [Bool.false_or,Bool.true_or] at *
   . exact hsub
   . exact hsub
   . exact C7 hsub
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
theorem H9 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:e2 bop uop used u av0 av) :
  e2 bop uop used (u+1) av0 av:=Or.inl h
theorem I7 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:e2 bop uop used u av0 av)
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
theorem I8 {u:ℕ} {av0 av:Finset α} (h:e2 bop uop false u av0 av)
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
theorem Ds {used:Bool} {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e2 bop uop used u av0 s) (hs:g9 bop uop false s z s') :
  e2 bop uop used (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact C4 (I7 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
theorem Dt {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e2 bop uop false u av0 s) (hs:g9 bop uop true s z s') :
  e2 bop uop true (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact C4 (I8 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem C5 {zs:List α} {s:Finset α} (h:e1 bop uop goal false zs s) :
  e1 bop uop goal true zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',hs,htl⟩ | ⟨hfl,_⟩
  . exact Or.inl ⟨s',hs,ih htl⟩
  . exact Bool.noConfusion hfl
theorem h6 {nb:Bool} {zs:List α} {s:Finset α}
  (h:e1 bop uop goal nb zs s):i7 bop uop goal zs s:=by
 induction zs generalizing nb s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨_,s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inr hok,hout,hs,rfl⟩,ih htl⟩
theorem Dr {zs:List α} {s:Finset α}
  (h:e1 bop uop goal false zs s):i7 bop (fun _=>∅) goal zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨hfl,_⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact Bool.noConfusion hfl
theorem J5 {nb:Bool} {k:ℕ} {av:Finset α} (h:e0 bop uop goal nb k av) :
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
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,C5 htr⟩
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
theorem Dx {nb:Bool} {zs:List α} {s:Finset α} (h:e1 bop uop goal nb zs s) :
  e0 bop uop goal nb zs.length s:=by
 induction zs generalizing nb s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩,htl⟩ |
         ⟨hnb,s',⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩,htl⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,A4 hb hsub⟩)
  . subst hnb
    have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    exact Or.inr (Or.inr ⟨rfl,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,A4 hb hsub⟩)
end LiveNB
section PorNB
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def x8 (u:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,M8 bop uop u A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def g2:Bool->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nb,ls,z::zs,s =>
   (∃ s',x8 bop uop false ls s z s'/\g2 nb z zs s') \/
   (nb=true/\∃ s',x8 bop uop true ls s z s'/\g2 false z zs s')
def j3:Bool->List ℕ->Finset ℕ->Finset ℕ->Prop
 | used,[],s0,s=>used=false/\s=s0
 | used,z::zs,s0,s =>
   (∃ sm,g9 bop uop false s0 z sm/\j3 used zs sm s) \/
   (used=true/\∃ sm,g9 bop uop true s0 z sm/\j3 false zs sm s)
variable {bop uop goal}
theorem k8 {nb:Bool} {ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:g2 bop uop goal nb ls zs s):e1 bop uop goal nb zs s:=by
 induction zs generalizing nb ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hnb,s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
  . exact Or.inl ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
  . exact Or.inr ⟨hnb,s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma Es {u1 u2:Bool} {s0 s1 e4:Finset ℕ} {z1 z2:ℕ}
  (h1:g9 bop uop u1 s0 z1 s1) (h2:g9 bop uop u2 s1 z2 e4)
  (hnot:¬ x8 bop uop u2 z1 s1 z2 e4) :
  (∃ s' ⊆ s0,g9 bop uop u1 s' z1 e4) \/
  (z2 < z1/\∃ sm,g9 bop uop u2 s0 z2 sm/\g9 bop uop u1 sm z1 e4):=by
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
lemma Et {u1 u2:Bool} {p:List ℕ} {s0 s1 e4:Finset ℕ} {z:ℕ}
  (hdisj:u1=true->u2=false)
  (h1:j3 bop uop u1 p s0 s1) (h2:g9 bop uop u2 s1 z e4) :
  j3 bop uop (u1||u2) (p++[z]) s0 e4:=by
 induction p generalizing u1 s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases u2
  . exact Or.inl ⟨e4,h2,rfl,rfl⟩
  . exact Or.inr ⟨rfl,e4,h2,rfl,rfl⟩
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu1,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu1
    have hu2:u2=false:=hdisj rfl
    subst hu2
    exact Or.inr ⟨rfl,sm,hs,ih (fun h=>Bool.noConfusion h) htr⟩
lemma Dq {used nb:Bool} {p q:List ℕ} {s0 s1:Finset ℕ}
  (hdisj:used=true->nb=false)
  (h1:j3 bop uop used p s0 s1) (h2:e1 bop uop goal nb q s1) :
  e1 bop uop goal true (p++q) s0:=by
 induction p generalizing used s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases nb
  . exact C5 h2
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
lemma Dz {used:Bool} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:j3 bop uop used p s0 s) :
  e2 bop uop used p.length av0 s:=by
 have go:∀ (p:List ℕ) (u:ℕ) (u_pre u_rem:Bool) (s1 e4:Finset ℕ),
   (u_pre=true->u_rem=false) ->
   e2 bop uop u_pre u av0 s1->j3 bop uop u_rem p s1 e4 ->
   e2 bop uop (u_pre||u_rem) (u+p.length) av0 e4:=by
  intro p;induction p with
  | nil =>
   intro u u_pre u_rem s1 e4 _ hr htr
   rcases htr with ⟨rfl,rfl⟩
   simpa using hr
  | cons z p ih =>
   intro u u_pre u_rem s1 e4 hdisj hr htr
   rcases htr with ⟨sm,hst,htl⟩ | ⟨hu,sm,hst,htl⟩
   . have hr':=Ds hr hst
     have res:=ih (u+1) u_pre u_rem sm e4 hdisj hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . subst hu
     have hup:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj rfl))
     subst hup
     have hr':=Dt hr hst
     have res:=ih (u+1) true false sm e4 (fun _=>rfl) hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 have hres:=go p 0 false used s0 s (fun h=>Bool.noConfusion h) hsub h
 simpa using hres
lemma Dw {used:Bool} {L:List ℕ} {z1:ℕ} {s0 s:Finset ℕ}
  (h:j3 bop uop used (L++[z1]) s0 s) :
  ∃ u_pre u1 s_prev,(u_pre=true->u1=false)/\(u_pre||u1)=used /\
   j3 bop uop u_pre L s0 s_prev/\g9 bop uop u1 s_prev z1 s:=by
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
lemma Ei {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e1 bop uop goal true zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,e1 bop uop goal true ys s')->¬ w1 ys full_zs) :
  ∀ (sfx pfx:List ℕ) (used:Bool) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   j3 bop uop used pfx s0 s ->
   e1 bop uop goal (!used) sfx s ->
   g2 bop uop goal (!used) (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx used s _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx used s heq_full hlen hreach htr
  have step_case:∀ (u2:Bool) (s_next:Finset ℕ),
    (used=true->u2=false) ->
    g9 bop uop u2 s z2 s_next ->
    e1 bop uop goal (!(used||u2)) sfx s_next ->
    x8 bop uop u2 (pfx.getLastD 0) s z2 s_next /\
    g2 bop uop goal (!(used||u2)) z2 sfx s_next:=by
   intro u2 s_next hdisj2 hst2 htr_tl
   have hpor2:x8 bop uop u2 (pfx.getLastD 0) s z2 s_next:=by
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
     obtain ⟨u_pre,u1,s_prev,hdisj1,hor1,hr_prev,hst1⟩:=Dw hreach
     rcases Es hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:e2 bop uop u_pre prev_rev.reverse.length av0 s' :=
        C4 (Dz hs0 hr_prev) hs'sub
       have htr_short:e1 bop uop goal (!u_pre) (z1::sfx) s':=by
        subst hor1
        cases u1
        . refine Or.inl ⟨s_next,hst_short,?_⟩
          cases u_pre <;> cases u2 <;> simp at hdisj2 htr_tl ⊢
          . exact htr_tl
          . exact C5 htr_tl
          . exact htr_tl
        . have hup0:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj1 rfl))
          subst hup0
          simp at hdisj2 htr_tl
          subst hdisj2
          exact Or.inr ⟨rfl,s_next,hst_short,by simpa using htr_tl⟩
       have hb_tl:e0 bop uop goal (!u_pre) (1+sfx.length) s':=by
        simpa [Nat.add_comm] using Dx htr_short
       have hinv_u:e2 bop uop (!(!u_pre)) prev_rev.reverse.length av0 s':=by simpa using hr_av
       have hb_all:e0 bop uop goal true (prev_rev.reverse.length+(1+sfx.length)) av0 :=
        J2 hinv_u hb_tl
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=J5 hb_all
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
        Dq (by cases u_pre <;> simp) hr_prev htr_pair
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:w1 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Eg prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':j3 bop uop (used||u2) (pfx++[z2]) s0 s_next :=
    Et hdisj2 hreach hst2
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
theorem Ev {k:ℕ} {av0:Finset ℕ} (h:e0 bop uop goal true k av0) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ av0,g2 bop uop goal true 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=J5 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e1 bop uop goal true zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t<=k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e1 bop uop goal true zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e1 bop uop goal true zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Fh t (fun xs=>∃ s ⊆ av0,e1 bop uop goal true xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Ei hs hmin_len hlex_min zs [] false s rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end PorNB
section NB1Kernel
theorem Du {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (nb:Bool) (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   e1 (b7 M) (d1 M) target nb zs s ->
   (∀ w ∈ s,d9 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>c8 M' w=true)).card<=zs.length /\
    e0 (b7 M') (d1 M') (target&&&M') nb m av:=by
 intro nb zs;induction zs generalizing nb with
 | nil =>
  intro s av htr hinv
  change s={target} at htr;subst htr
  have hnf:c8 M' target=false:=by
   cases h:c8 M' target
   . rfl
   . rcases (i2 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>c8 M' w=true)=∅:=by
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
    have hcard_s:(s.filter (fun w=>c8 M' w=true)).card <=
      (rest.filter (fun w=>c8 M' w=true)).card +
      (if c8 M' a=true then 1 else 0)+(if c8 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>c8 M' w=true))
      (rest.filter (fun w=>c8 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>c8 M' w=true)).card <=
       (if c8 M' a=true then 1 else 0)+(if c8 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>c8 M' w=true)).card =
      (rest.filter (fun w=>c8 M' w=true)).card+(if c8 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:c8 M' a=true->c8 M' b=true->c8 M' z=true:=by
     intro hfa hfb
     rw [i2] at hfa hfb ⊢
     simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [g8]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [h7]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:c8 M' a=true\/c8 M' b=true\/c8 M' z=true
    . have hz_in:d9 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (i2 M' a).mp hfa with h0 | h1
         . simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g8,h0];left;simp
           . rw [h7,h0,Nat.zero_or];exact hb_inv
         . simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g8,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [h7,h1,Nat.or_comm,m5 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i2 M' b).mp hfb with h0 | h1
         . simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g8,h0];left;simp
           . rw [h7,h0,Nat.or_zero];exact ha_inv
         . simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [g8,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [h7,h1,m5 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i2 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d9 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih nb (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:c8 M' a <;> cases hfb:c8 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':c8 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':c8 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':c8 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases J3 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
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
    have hflat_eq:c8 M' z=c8 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,i2,i2,x9 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>c8 M' w=true)).card <=
      (rest.filter (fun w=>c8 M' w=true)).card+(if c8 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if c8 M' a=true then {a} else ∅)
      (rest.filter (fun w=>c8 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>c8 M' w=true)).card =
      (rest.filter (fun w=>c8 M' w=true)).card+(if c8 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:c8 M' a=true
    . have hz_in:d9 M' av (z&&&M'):=by
       rcases (i2 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d9 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,C7 hb'⟩
    . rcases J4 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,d9 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,C7 hb'⟩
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
lemma K0 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:e1 (b7 M) (d1 M) target false zs (ws.map E.tt).toFinset) :
  b6 false ws=2^pairs.length - 1:=by
 have hm:=Dr h
 apply Nat.eq_of_testBit_eq;intro r
 rw [A5,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=H8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (v5 M pairs[r].1 pairs[r].2) (fun _ _ hz=>False.elim (Finset.notMem_empty _ hz)) hm
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [m3 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d0 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [m3 (hwf w hw)] at hwr;simp [hr] at hwr
def k0 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c7 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def y1 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c7 (Nat.beq a.tt target)
    (c7 (Nat.beq b.tt target)
    (c7 (Nat.beq (Nat.land a.tt b.tt) target)
       (Nat.beq (Nat.lor a.tt b.tt) target))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d3 (Nat.land a.tt b.tt) fun ab =>
      d3 (Nat.lor a.tt b.tt) fun aob =>
       c7 (Nat.beq a.tt target)
       (c7 (Nat.beq b.tt target)
       (c7 (Nat.beq c.tt target)
       (c7 (Nat.beq (Nat.land ab c.tt) target)
       (c7 (Nat.beq (Nat.lor aob c.tt) target)
       (c7 (Nat.beq (Nat.lor ab c.tt) target)
       (c7 (Nat.beq (Nat.land aob c.tt) target)
       (c7 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (c7 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (c7 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
lemma J1 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:e1 (b7 M) (d1 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length<=1) :
  k0 target ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=x4 hnd h
  simp [k0,ha]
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
     simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [k0,e9,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [k0,e9,Bool.or_eq_true,Nat.beq_eq,e6];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [k0,e9,Bool.or_eq_true,Nat.beq_eq,d7];right;rw [h1,h2,Nat.or_comm,← he]
  . exact Bool.noConfusion hfl
lemma Er {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:e1 (b7 M) (d1 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  y1 target ws=true:=by
 by_cases h1:zs.length<=1
 . have hr1:=J1 hnd h h1
   cases ws with
   | nil=>simp [k0] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [k0,y1] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [k0,e9,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [y1,e9,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h' | h'
      . exact Or.inr (Or.inr (Or.inl h'))
      . exact Or.inr (Or.inr (Or.inr h'))
     | cons _ _=>simp [k0] at hr1
 . have hlen2:zs.length=2:=by omega
   match zs,hlen2,h with
   | [z1,z2],_,h =>
    rcases h with ⟨s1,⟨A1,r1,⟨a,b,hab,rfl,hz1⟩,hout1,hs0,rfl⟩,htl1⟩ | ⟨hfl,_⟩
    . rcases htl1 with ⟨e4,⟨A2,j2,⟨u,v,huv,rfl,hz2⟩,hout2,hs1,rfl⟩,htl2⟩ | ⟨hfl,_⟩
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
        have hz2_zc:z2 ∈ b7 M z1 c:=by
         have hu:u ∈ ({z1,c}:Finset ℕ):=huv_eq ▸ by simp
         have hv:v ∈ ({z1,c}:Finset ℕ):=huv_eq ▸ by simp
         simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
         rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
         . exact absurd rfl huv
         . exact hz2
         . exact B0 M u v ▸ hz2
         . exact absurd rfl huv
        have hcard_s:(ws.map E.tt).toFinset.card=ws.length:=by
         rw [List.toFinset_card_of_nodup hnd,List.length_map]
        by_cases hc_ab:c=a\/c=b
        ·
         have hs0':(ws.map E.tt).toFinset={a,b}:=by
          rw [hs0];ext x;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];rcases hc_ab with rfl | rfl <;> tauto
         have hlen:ws.length=2:=by rw [← hcard_s,hs0',Finset.card_pair hab]
         have hz2_simpl:z2=a\/z2=b\/z2=(a&&&b)\/z2=(a|||b):=by
          simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2_zc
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
          simp only [y1,e9,Bool.or_eq_true,Nat.beq_eq,e6,d7]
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
         have h3:=J8 hnd hsub ht0 ht1 (h6 h) (by omega)
         match ws,hlen3,h3 with
         | [x,y,w],_,h3=>exact h3
      . exact Bool.noConfusion hfl
    . exact Bool.noConfusion hfl
def U2 (m60 guard:ℕ) (maxNext sz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt pz0:ℕ):Bool :=
 (d3 (Nat.xor m60 a.lo) fun zlo =>
  d3 (Nat.xor m60 a.hi) fun zhi =>
  d3 (Nat.land a.hi a.s1) fun zs0 =>
  d3 (Nat.lor (Nat.lor preCut0 (b6 false post)) zs0) fun baseZ0 =>
  y5 pre post fun r =>
   c7
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (next0 tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
      (Nat.beq baseZ0 m60))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (d3 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (next0 tt pza (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::a::r))
        (Nat.beq (Nat.lor baseZ0 a.s0) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))
def U3 (cell m60 guard:ℕ) (maxNext sz pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt:ℕ):Bool :=
 d3 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (U2 m60 guard maxNext sz next0 a preCut0 pre post tt pz0)
    (i9 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def B4 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E):Bool :=
 d3 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (U3 cell m60 guard maxNext sz pz next0 ws a preCut0 pre post tt)
   (u3 ls a.tt tt)
def E8 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (B4 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post))
  rem pre preCut0
def t7 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (preCut0:ℕ) (r post:List E):List m0 :=
 let tt:=Nat.xor cell a.tt
 if !u3 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !i9 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:E:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (b6 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def t0 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List m0
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  t7 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  t0 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
theorem Hi (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (preCut0:ℕ) (pre post:List E) :
  B4 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post =
   (t7 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any
    (fun s=>next0 s.ls s.pz s.ws):=by
 unfold B4 U3 U2 t7
 simp only [k5,h5,O9,e9]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases u3 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases i9 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,D2,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem Hh (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut0,
   E8 cell m60 guard maxNext sz ls pz next0 ws rem pre preCut0 =
    (t0 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool)
   (E8 cell m60 guard maxNext sz ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (B4 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post)=_
  rw [h5,ih,Hi]
  simp only [t0,List.any_append]
  cases (t7 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
lemma Fi {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut0:ℕ) (post:List E) (c:m0),
   c ∈ t7 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut0 (b6 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ t0 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut0:=by
 intro l0;induction l0 with
 | nil=>intro acc accCut0 post c hc;simp only [List.nil_append,List.reverse_nil,t8,d7,Nat.or_zero] at hc ⊢;exact List.mem_append_left _ hc
 | cons x l0 ih =>
  intro acc accCut0 post c hc
  simp only [List.cons_append,t0,List.mem_append];right
  apply ih (x::acc) (Nat.lor accCut0 x.s0) post c
  simpa [List.reverse_cons,List.append_assoc,h8,d0,d7,Nat.or_assoc] using hc
structure J where
 nb:Bool
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
def E0 (cell target m60 guard:ℕ) (nk:ℕ) (next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d3 (w5 ws) fun sz =>
  c7 (g0 target ws) (y4 cell m60 guard false (Nat.succ nk) sz ls pz next0 ws ws [] 0)
def E3 (cell target m60 guard:ℕ) (nk:ℕ)
  (next1 next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d3 (w5 ws) fun sz =>
  d3 (Nat.succ nk) fun maxNext =>
   c7 (g0 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (c7 (y4 cell m60 guard true maxNext sz ls pz next1 ws ws [] 0)
        (E8 cell m60 guard maxNext sz ls pz next0 ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false (y4 cell m60 guard false maxNext sz ls pz next1 ws ws [] 0)
      (Nat.beq (b6 false ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def v8 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool) :=
 Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
  (fun _ _ ws=>g0 target ws,fun _ _ ws=>g0 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
    (fun _ _ ws=>j7 target ngoal ws,fun _ _ ws=>k0 target ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
      (fun _ _ ws=>u0 cell target ngoal ws,fun _ _ ws=>y1 target ws)
      (fun k2 _ =>
       Prod.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
        (fun ih1 ih0 =>
         (E3 cell target m60 guard (Nat.succ (Nat.succ k2)) ih1 ih0,
          E0 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0))
        ih)
      k1)
    k)
def T (cell target ngoal m60 guard:ℕ) (nb:Bool) (k ls pz:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
  (v8 cell target ngoal m60 guard k).2
  (v8 cell target ngoal m60 guard k).1
  nb ls pz ws
def g3 (cell m60 guard:ℕ) (nk:ℕ) (st0:J):List J :=
 let sz:=w5 st0.ws
 let maxNext:=Nat.succ nk
 if st0.nb then
  if Nat.beq sz (Nat.succ maxNext) then
   if Nat.beq (b6 false st0.ws) m60 then
    (i5 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩)
   else []
  else
   (i5 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩) ++
   (t0 cell m60 guard maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
 else
  (i5 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
theorem M4 (cell target ngoal m60 guard:ℕ) (k:ℕ) (st0:J) :
  T cell target ngoal m60 guard st0.nb (k+3) st0.ls st0.pz st0.ws =
   (g0 target st0.ws||(g3 cell m60 guard (k+2) st0).any
    (fun s=>T cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)):=by
 cases hnb:st0.nb
 . unfold T g3
   simp only [hnb,Bool.false_eq_true,↓reduceIte]
   change E0 cell target m60 guard (k+2) (v8 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold E0
   simp only [k5,e9,M2,List.any_map,Function.comp_def]
 . unfold T g3
   simp only [hnb,↓reduceIte]
   change E3 cell target m60 guard (k+2)
    (v8 cell target ngoal m60 guard (k+2)).1
    (v8 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold E3
   simp only [k5,e9,h5,M2,Hh]
   congr 1
   cases Nat.beq (w5 st0.ws) (Nat.succ (Nat.succ (k+2)))
   . simp [List.any_append,List.any_map,Function.comp_def]
   . cases Nat.beq (b6 false st0.ws) m60 <;> simp [List.any_map,Function.comp_def]
theorem J9 (cell target ngoal m60 guard k:ℕ) (L:List J)
  (h1:L.all (fun s=>!g0 target s.ws)=true)
  (h2:(L.flatMap (g3 cell m60 guard (k+2))).all
   (fun s=>!T cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!T cell target ngoal m60 guard s.nb (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true];intro s hs
 rw [M4]
 have hng:g0 target s.ws=false:=by simpa using List.all_eq_true.mp h1 s hs
 rw [hng,Bool.false_or,Bool.not_eq_true']
 cases h:(g3 cell m60 guard (k+2) s).any (fun c=>T cell target ngoal m60 guard c.nb (k+2) c.ls c.pz c.ws)
 . rfl
 . exfalso
   obtain ⟨c,hc,hnc⟩:=List.any_eq_true.mp h
   have hm:c ∈ L.flatMap (g3 cell m60 guard (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=List.all_eq_true.mp h2 c hm
   simp [hnc] at this
theorem Fq (cell target ngoal m60 guard k:ℕ) (st0:J)
  (h1:!g0 target st0.ws=true)
  (h2:(g3 cell m60 guard (k+2) st0).all
   (fun s=>!T cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  !T cell target ngoal m60 guard st0.nb (k+3) st0.ls st0.pz st0.ws=true:=by
 have h:=J9 cell target ngoal m60 guard k [st0] (by simpa using h1) (by simpa using h2)
 simpa using h
def i6 (nb:Bool) (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a6 pz l<=62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   e2 (b7 M_l) (d1 M_l) (!nb) u (avM_fn M_l) av /\
   (∀ w ∈ ws,d9 M_l av (w.tt&&&M_l)) /\
   a6 pz l+lb_l+d4 ws l=32+u+k
lemma x6 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e0 (b7 p.1) (d1 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (hinv:i6 nb avM_fn lanes k pz ws)
  (htr:e1 (b7 M) (d1 M) target nb zs (ws.map E.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f8 lanes.length=f8 lanes.length:=by
 rw [u9 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map E.tt).toFinset,d9 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Du hsub_l ht0_l ht1_l nb zs (ws.map E.tt).toFinset av htr hav_fs
 have hb_all:=J2 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact hno (K5 hb_all (by omega))
 have hfc:=En hnd hwf hl
 omega
lemma Ea {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {nb:Bool} {k pz:ℕ} {ws r:List E} {a b nw:E} (isOr:Bool)
  (hwf_a:b9 M pairs lanes a) (hwf_b:b9 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ b7 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:i6 nb avM_fn lanes (k+1) pz ws)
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
  i6 nb avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a6 pz0 l<=62 /\
   a6 pz0 l+a6 nw.c l=a6 pz l+a6 (a.c&&&b.c) l):=by
 have hac_bl:=l3 hwf_a
 have hbc_bl:=l3 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=x3 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact t6 (t6 hwf_a.ha.1 hwf_b.ha.1) (x3 hwf_a.hb.1)
  . exact t6 (x3 hwf_a.ha.1) (t6 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a6 nw.c l<=1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m4,y0]
  . exact Fk h1 h2 h3 h4
  . exact Fm h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a6 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [m4]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (D4 h1 h2).1
 have hadd:=I5 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=g4 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Ej hwf_a hwf_b isOr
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
    e2 (b7 M_l) (d1 M_l) (!nb) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),d9 M_l av' (w.tt&&&M_l)) /\
    a6 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d4 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d4 ws l=a6 a.c l+a6 b.c l+d4 r l:=by
   rw [K3 hperm l];simp only [d4,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d4 (nw::r) l=a6 nw.c l+d4 r l:=by
   simp only [d4,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:a6 a.c l=0/\a6 b.c l=0
  . rcases J3 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,H9 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:a6 (a.c&&&b.c) l=0:=by rw [m4,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,I7 hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:a6 (a.c&&&b.c) l=0:=by rw [m4,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a6 a.c l=1\/a6 b.c l=1:=by omega
    have hz_in:d9 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (i2 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g8,h0];left;simp
         . rw [h7,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g8,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [h7,h1,Nat.or_comm,m5 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (i2 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g8,h0];left;simp
         . rw [h7,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [g8,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [h7,h1,m5 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Fj hca1 hcb1).2 hone
      rw [m4] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=g4 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d4 (nw::b::r) l=a6 b.c l+d4 (nw::r) l:=by
    simp only [d4,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g4 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d4 (nw::a::r) l=a6 a.c l+d4 (nw::r) l:=by
    simp only [d4,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g4 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=g4 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d4 (nw::a::b::r) l=a6 a.c l+a6 b.c l+d4 (nw::r) l:=by
    simp only [d4,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Ed {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (hwf_a:b9 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d1 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:i6 true avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32<=a6 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  i6 false avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a6 pz0 l<=62/\a6 pz0 l=a6 pz l - a6 a.c l):=by
 have hac_bl:=l3 hwf_a
 have hsub0:=g4 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e2 (b7 M_l) (d1 M_l) true u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),d9 M_l av' (w.tt&&&M_l)) /\
    a6 (pz - a.c) l+lb_l+d4 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d4 ws l=a6 a.c l+d4 r l:=by
   rw [K3 hperm l];simp only [d4,List.map_cons,List.sum_cons]
  have hsum_nwr:d4 (nw::r) l=a6 a.c l+d4 r l:=by
   simp only [d4,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:a6 a.c l=0
  . rcases J4 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,I1 (H9 hr_av),?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,I8 hr_av ha' hz',?_,by omega⟩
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
    have hz_in:d9 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,x9 (hL_sub _ hmem)]
     rcases (i2 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,av,I1 hr_av,?_,by omega⟩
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
 . have hsa:=g4 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d4 (nw::a::r) l=a6 a.c l+d4 (nw::r) l:=by
    simp only [d4,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Fu {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e0 (b7 p.1) (d1 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k ls pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (hinv:i6 nb avM_fn lanes (k+3) pz ws)
  (hpor:g2 (b7 M) (d1 M) target nb ls zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k+3) (hng:ws.map E.tt≠[target]) :
  ∃ c ∈ g3 M (2^pairs.length - 1) (f8 lanes.length) (k+2) ⟨nb,ls,pz,ws⟩,
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b9 M pairs lanes w) /\
    i6 c.nb avM_fn lanes (k+2) c.pz c.ws /\
    g2 (b7 M) (d1 M) target c.nb c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=k8 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=x4 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  have hge32:∀ l < lanes.length,32<=a6 pz l :=
   (u9 lanes.length pz hinv.1).mp (x6 hL_ok hnd hwf hinv htr hle)
  let m60:=2^pairs.length - 1
  let gd:=f8 lanes.length
  rcases hpor with ⟨s',⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
           ⟨hnb,s',⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩
  . have htl_tr:=k8 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=k9 (h6 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
      (cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
      (cws.map E.tt).toFinset=insert z rest ->
      (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
      ⟨cls,cpz,cws⟩ ∈ q3 m60 chkT chkS cls cpz cws:=by
     intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
     unfold q3;cases chkT
     . simp only [Bool.false_eq_true,↓reduceIte]
       cases chkS
       . simp
       . have hd:=C6 hp hnc hwfc (hfc ▸ h6 htl_tr) hle' (hS rfl)
         simp [hd,m60]
     . have h0:=v0 hp hnc hwfc (hfc ▸ h6 htl_tr) hle' (hT rfl)
       simp [h0,m60]
    have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have hb_mem:b_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
    obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
    have hwab:wa≠wb:=fun he=>hab_tt (congrArg E.tt he)
    have go:∀ {d:Bool} {a b:E} {l0 l1 post:List E},
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map E.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ b7 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->b6 d cws=m60) ->
      ∃ c ∈ i5 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b9 M pairs lanes w) /\
        i6 nb avM_fn lanes (k+2) c.pz c.ws /\
        g2 (b7 M) (d1 M) target nb c.ls zs' (c.ws.map E.tt).toFinset:=by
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
      K2 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:t1 ls a.tt b.tt z=true:=Hg ls a.tt b.tt z hpor_ab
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
      . subst hz_eq;exact Ib hwf_a hwf_b
      . subst hz_eq;exact Ng hwf_a hwf_b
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
     have hli:=Ea (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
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
     have hcpz_gd:cpz&&&gd=gd:=x6 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [u9 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(u9 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hac_bl:=l3 hwf_a;have hbc_bl:=l3 hwf_b
      have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
      have h31_all:∀ j < lanes.length,31<=a6 pz0 j:=by
       intro j hj
       have hrel:a6 pz0 j+a6 nw.c j=a6 pz j+a6 (a.c&&&b.c) j:=(hli.2.2 j hj).2
       have h32:=hge32 j hj
       have hzc1:a6 nw.c j<=1:=((l3 hwf_nw).2 j hj).1
       omega
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcpz_eq <;> rw [hcpz_eq] at h32c
      . exact h32c
      . have hsb:=g4 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsb.2 l hl] at h32c;omega
      . have hsa:=g4 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
      . have hsa:=g4 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        have hsab:=g4 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
         rw [hsa.2 j hj];have:=h31_all j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsab.2 l hl,hsa.2 l hl] at h32c;omega
     have hcut:b6 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (b6 d l0)) (b6 d l1)) (b6 d post)=b6 d r:=by
      simp [r,K8,Nat.or_assoc]
     have hmem_one:⟨z,cpz,cws⟩ ∈ j0 M m60 gd d (k+3) ws.length ls pz ws a b (d0 d a) (d0 d b)
       (Nat.lor (Nat.lor 0 (b6 d l0)) (b6 d l1)) (j1 (l0.reverse++[]) l1.reverse post) post isOr:=by
      have hr_of:j1 (l0.reverse++[]) l1.reverse post=r:=by simp [j1,r,List.append_assoc]
      rw [hr_of]
      unfold j0
      have htt_eq:(if isOr=true then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       rw [hz_eq];cases isOr <;> rfl
      have hpor':t1 ls a.tt b.tt z=true:=hpor_b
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
      have hbz_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b6 d l0)) (b6 d l1)) (b6 d post))
        (if d=true then
         Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else
         Nat.land (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
           (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        d0 d nw|||b6 d r:=by
       rw [hbase_cut,d7,Nat.or_comm];cases d <;> cases isOr <;> rfl
      simp only [List.mem_append,hnw_eq,hbz_eq]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq <;> subst hcws_eq hcpz_eq
      . left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (d0 d nw|||b6 d r) m60=true:=by simpa [Nat.beq_eq,h8] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc
         (fun h=>Bool.noConfusion h)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d0 d nw|||b6 d r) (d0 d b)) m60=true:=by
         rw [Nat.beq_eq];rw [h8,h8] at hcut
         rw [d7,Nat.or_assoc,Nat.or_comm (b6 d r) (d0 d b)];exact hcut
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d0 d nw|||b6 d r) (d0 d a)) m60=true:=by
         rw [Nat.beq_eq];rw [h8,h8] at hcut
         rw [d7,Nat.or_assoc,Nat.or_comm (b6 d r) (d0 d a)];exact hcut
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
       apply Em l0 [] 0 l1 post ⟨z,cpz,cws⟩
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
    unfold g3;simp only [O8]
    cases hnb:nb
    . simp only [Bool.false_eq_true,↓reduceIte]
      have hcut_m:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->b6 false cws=m60 :=
       fun _ _ hwfc hfc=>K0 hp hwfc (hfc ▸ (hnb ▸ htl_tr))
      obtain ⟨l0,l1,post,hws | hws⟩:=D7 hwa_in hwb_in hwab
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (B0 M wa.tt wb.tt ▸ hz) (by tauto) hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
    . simp only [↓reduceIte]
      split_ifs with htight hcut0
      . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
        have hcut_child:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
          (cws.map E.tt).toFinset=insert z rest->b6 false cws=m60:=by
         intro cws hnc hwfc hfc
         have hwr:ws.length<=rest.card+2:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
          have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
          have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have hclen:cws.length=k+3:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr];omega
         exact v0 hp hnc hwfc (hfc ▸ h6 htl_tr) hle' hclen
        obtain ⟨l0,l1,post,hws | hws⟩:=D7 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (B0 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . exfalso
        have h0:=v0 hp hnd hwf (h6 htr) hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      . obtain ⟨l0,l1,post,hws | hws⟩:=D7 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair
           (fun _ _ hwfc hfc=>v2 hp hwfc (hfc ▸ h6 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (B0 M wa.tt wb.tt ▸ hz) (by tauto)
           (fun _ _ hwfc hfc=>v2 hp hwfc (hfc ▸ h6 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
  . subst hnb
    have htl_tr:=k8 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length<=k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=k9 (h6 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
    have hz_props:=Finset.mem_filter.mp hz
    have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
    have hws_le:ws.length<=k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
     have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
    have hfr:i9 M z ws=true :=
     K2 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
    have hpor_u:u3 ls a.tt z=true:=Gj ls a.tt z (by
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
     exact Ic (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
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
    have hli:=Ed (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
    have hcpz_gd:cpz&&&gd=gd:=x6 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
    have hpz0_gd:(pz - a.c)&&&gd=gd:=by
     rw [u9 lanes.length (pz - a.c) hpz0_lt]
     intro l hl
     have h32c:=(u9 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
     cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
     . exact h32c
     . have hac_bl:=l3 hwf_a
       have hsa:=g4 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
        (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
       rw [hsa.2 l hl] at h32c;omega
    have hcut0:b6 false cws=m60:=K0 hp hwfc (hfc ▸ htl_tr)
    have hbase_cut0:Nat.lor (Nat.lor 0 (b6 false l0)) (b6 false post)=b6 false r:=by
     simp [r,K8]
    have hun:⟨z,cpz,cws⟩ ∈ t7 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (b6 false l0)) r post:=by
     unfold t7
     have hpor':u3 ls a.tt (Nat.xor M a.tt)=true:=by simpa [w3,← hzeq] using hpor_u
     have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
     have hfr':i9 M (Nat.xor M a.tt) ws=true:=by simpa [w3,← hzeq] using hfr
     simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
     have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩:E)=nw:=by
      simp [nw,hzeq]
     have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (b6 false l0)) (b6 false post)) (Nat.land a.hi a.s1)=d0 false nw|||b6 false r:=by
      rw [hbase_cut0,d7,Nat.or_comm];rfl
     rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
     cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
     . left
       have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
       have hcut_b:Nat.beq (d0 false nw|||b6 false r) m60=true:=by simpa [Nat.beq_eq,h8] using hcut0
       simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     . right
       have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
       have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
       have hcut_b:Nat.beq (Nat.lor (d0 false nw|||b6 false r) a.s0) m60=true:=by
        rw [Nat.beq_eq];rw [h8,h8] at hcut0;simp only [d0] at hcut0
        change (nw.s0|||b6 false r)|||a.s0=m60
        rw [Nat.or_assoc,Nat.or_comm (b6 false r) a.s0];exact hcut0
       simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
    have hmem_un:⟨z,cpz,cws⟩ ∈ t0 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
     have htmp:⟨z,cpz,cws⟩ ∈ t0 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
      apply Fi l0 [] 0 post ⟨z,cpz,cws⟩
      simpa [r] using hun
     rwa [← hws] at htmp
    unfold g3;simp only [O8,↓reduceIte]
    have hne_cap:Nat.beq ws.length (k+4)=false:=by
     cases hb:Nat.beq ws.length (k+4)
     . rfl
     . have:=Nat.beq_eq.mp hb;omega
    simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
    exact ⟨⟨false,z,cpz,cws⟩,List.mem_append_right _ (List.mem_map.mpr ⟨⟨z,cpz,cws⟩,hmem_un,rfl⟩),
     zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem Fc {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e0 (b7 p.1) (d1 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,b9 M pairs lanes w) ->
   i6 nb avM_fn lanes k pz ws ->
   g2 (b7 M) (d1 M) target nb ls zs (ws.map E.tt).toFinset ->
   zs.length<=k ->
   T M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) nb k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=x4 hnd hpor
  cases nb <;> simp [T,v8,L8,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . exact J1 hnd (k8 hpor) hle
   . exact J7 hnd (h6 (k8 hpor)) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . exact Er hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (k8 hpor) hle
    . exact J8 hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (h6 (k8 hpor)) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    have hst:=M4 M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) k ⟨nb,ls,pz,ws⟩
    rw [hst,Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [L8,hg]
    . right;rw [List.any_eq_true]
      obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Fu hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c,hc,ih c.nb c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
end NB1Kernel
section CircP
def d5:ℕ:=36
def d2:ℕ:=68719476735
def e3:ℕ:=4635266451
lemma Gi:d2=2^d5 - 1:=by decide +kernel
lemma m7 (r:ℕ):d2.testBit r=decide (r < d5):=by
 rw [Gi,Nat.testBit_two_pow_sub_one]
def M5:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Sd (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def l7:List (List Bool):=M5.map Sd
def F:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def G4 (M:ℕ):Finset ℕ:=(F.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def w2 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (f1 pairs w.tt)&&Nat.beq w.hi (f5 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (i0 w.tt lanes)&&Nat.beq w.b (i1 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def w9 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=f1 pairs w
 let hi:=f5 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=i0 w lanes
 let b:=i1 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def i8:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then i8 xs acc else i8 xs (x::acc)
lemma L7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:w2 M pairs lanes w=true):b9 M pairs lanes w:=by
 unfold w2 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e6,d7,w3] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Eo w.tt lanes
 . rw [hb];exact Ep w.tt lanes
def f7 (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def c5 (E:List (List Bool)) (i:ℕ):ℕ:=l8 (E.map fun w=>w.getD i false)
theorem Fn (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem j4 (E:List (List Bool)) (i r:ℕ) :
  (c5 E i).testBit r=(E.getD r []).getD i false:=by
 rw [c5,D3,Fn]
theorem D6 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem D5 {E:List (List Bool)} {r:ℕ} (h:E.length<=r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Fp {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (f7 w g).getD i false=w.getD i false:=by
 simp only [f7,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Fo {w:List Bool} {g:Gate} :
  (f7 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [f7,List.getD_eq_getElem?_getD]
theorem K9 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>f7 w g)).getD r []=if r < E.length then f7 (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem E1 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):c5 (E.map (fun w=>f7 w g)) i=c5 E i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j4,j4,K9]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Fp (by rw [hl _ (D6 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [D5 (Nat.le_of_not_lt h)]
theorem Fv {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L<=i):c5 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j4,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (D6 h)];exact hi)
 . rw [D5 (Nat.le_of_not_lt h)];rfl
theorem Gl {E:List (List Bool)} (hN:E.length=d5) (i r:ℕ) (hr:d5<=r) :
  (c5 E i).testBit r=false:=by
 rw [j4,D5 (by omega)];rfl
lemma M3 {x:ℕ} (hx:∀ r,d5<=r->x.testBit r=false):x&&&d2=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,m7]
 by_cases h:r < d5 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma M7 {x:ℕ} (hx:∀ r,d5<=r->x.testBit r=false):x|||d2=d2:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,m7]
 by_cases h:r < d5 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def E2 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem l5 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d5) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < d5->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (d5<=r->z.testBit r=false)) :
  c5 (E.map (fun w=>f7 w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j4,K9]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Fo (w:=E.getD r []) (g:=g)
   rw [hl _ (D6 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def y3 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>f7 w g)) E
theorem Ga (gs:List Gate) :
  ∀ E,y3 gs E=E.map (fun w=>gs.foldl f7 w):=by
 induction gs with
 | nil=>intro E;simp [y3]
 | cons g gs ih=>intro E;show y3 gs (E.map (fun w=>f7 w g))=_;rw [ih,List.map_map];rfl
lemma Pz:l7.length=d5:=by decide +kernel
lemma O7:∀ w ∈ l7,w.length=12:=by decide +kernel
lemma C9:e3≠0/\e3≠d2/\e3&&&d2=e3:=by decide +kernel
lemma Go:(List.range 12).all (fun i =>
  let x:=c5 l7 i
  Nat.beq x 0||Nat.beq x d2||(F.map (fun u=>Nat.land u d2)).contains x)=true:=by decide +kernel
lemma Gn:l8 (M5.map (fun p=>(4635266451:ℕ).testBit (6*p.1.val+p.2.val)))=e3:=by decide +kernel
def m6 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Ez (i j w k:Nat) :
  (m6 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [m6]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m6,if_pos h] using h
   . simp only [m6,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m6,if_pos h] using h.symm
   . simp only [m6,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold m6
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def e5:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>m6 i j (e5 xs w)
def D1:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (D1 xs)
theorem x5 (xs:List (Nat×Nat)) (w k:Nat) :
  (e5 xs w).testBit k=w.testBit (D1 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Ez i j _ k).trans (ih _)
theorem Ex (xs:List (Nat×Nat)):Function.Injective (e5 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(D1 xs).surjective k
 simpa only [x5] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Ew (xs:List (Nat×Nat)) (a b:Nat) :
  e5 xs (a&&&b)=e5 xs a&&&e5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [x5,Nat.testBit_land]
theorem Fd (xs:List (Nat×Nat)) (a b:Nat) :
  e5 xs (a|||b)=e5 xs a|||e5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [x5,Nat.testBit_lor]
theorem Ey (xs:List (Nat×Nat)) (a b:Nat) :
  e5 xs (a^^^b)=e5 xs a^^^e5 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [x5,Nat.testBit_xor]
theorem Eq (xs:List (Nat×Nat)):e5 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [x5]
def e7 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def v7:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::v7 xs (am/2) else v7 xs (am/2)
def B (am:ℕ):List ℕ:=v7 F am
theorem Ge {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):e7 M A ⊆ e7 M A':=by
 intro x hx
 simp only [e7,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem K7 (L:List ℕ):∀ (am a:ℕ),a ∈ v7 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [v7] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [v7] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
def d6 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def V (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=j6 M target (List.range d5)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (i8 raw []).map (w9 pairs lanes)
def l4 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ):Bool :=
 let pairs:=j6 M target (List.range d5)
 Nat.beq (Nat.land M d2) M &&
 Nat.beq target (Nat.land e3 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f8 lanes.length) &&
 Nat.beq binit (j5 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e3 p.1) 0&&!Nat.beq (Nat.land e3 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K)) &&
 decide (inpw.map E.tt).Nodup &&
 inpw.all (w2 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def Y (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=j6 M target (List.range d5)
 Nat.beq (Nat.land M d2) M &&
 Nat.beq target (Nat.land e3 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f8 lanes.length) &&
 Nat.beq binit (j5 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e3 p.1) 0&&!Nat.beq (Nat.land e3 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
theorem Fe (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ) :
  l4 M target ngoal m60 guard binit K lanes inpw A =
   (Y M target ngoal m60 guard binit K lanes &&
   decide (inpw.map E.tt).Nodup &&
   inpw.all (w2 M (j6 M target (List.range d5)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem K6:∀ (xs acc:List ℕ) (y:ℕ),y ∈ i8 xs acc<->y ∈ xs\/y ∈ acc:=by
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
theorem Fg:∀ (xs acc:List ℕ),acc.Nodup->(i8 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [i8];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [i8,if_pos hc];exact ih acc h
  . rw [i8,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Qc (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(w9 pairs lanes w).tt=w:=rfl
theorem Fz (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (w9 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Qc]
theorem M0 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (V M target lanes A).map E.tt =
   i8 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Fz _ _ _
theorem Fx {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  w2 M pairs lanes (w9 pairs lanes y)=true:=by
 have e:w2 M pairs lanes (w9 pairs lanes y) =
   (Nat.beq (Nat.land y M) y&&!Nat.beq y 0&&!Nat.beq y M &&
   Nat.beq (f1 pairs y) (f1 pairs y)&&Nat.beq (f5 pairs y) (f5 pairs y) &&
   Nat.beq (Nat.xor (f1 pairs y) (f5 pairs y)) (Nat.xor (f1 pairs y) (f5 pairs y)) &&
   Nat.beq (Nat.land (f1 pairs y) (Nat.xor (f1 pairs y) (f5 pairs y)))
    (Nat.land (f1 pairs y) (Nat.xor (f1 pairs y) (f5 pairs y))) &&
   Nat.beq (i0 y lanes) (i0 y lanes)&&Nat.beq (i1 y lanes) (i1 y lanes) &&
   Nat.beq (Nat.lor (i0 y lanes) (i1 y lanes))
    (Nat.lor (i0 y lanes) (i1 y lanes))):=rfl
 rw [e,hy,h0,h1]
 simp [Nat.beq_refl]
theorem L5 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ V M target lanes A) :
  ∃ x ∈ A,w=w9 (j6 M target (List.range d5)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [V,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(K6 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem D0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:Y M target ngoal m60 guard binit K lanes=true) :
  l4 M target ngoal m60 guard binit K lanes (V M target lanes A) A=true:=by
 rw [Fe,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [M0];exact Fg _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=L5 hw
   exact Fx (by rw [e6,e6,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((V M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [M0]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (K6 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=L5 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem G {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=Gg ha hl
theorem a2 {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem a1 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem b2 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=a2 (a2 h)
theorem b3 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=a1 (a2 h)
theorem b4 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=a2 (a1 h)
theorem b5 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=a1 (a1 h)
def B2 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
def N (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (e5 xs M) M' &&
 Nat.beq (e5 xs (Nat.land e3 M)) (Nat.land e3 M') &&
 let L1:=(B2 M A).map (e5 xs)
 let A0:=B2 M' A'
 L1.all (fun x=>A0.contains x)&&A0.all (fun x=>L1.contains x)
theorem Dv {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ B2 M A<->x ∈ e7 M A:=by
 simp only [B2,e7,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',e6]
 have hne:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (Nat.beq_eq.mp hb) h
 simp only [hne]
theorem Ec {l inpw:List E}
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
theorem Eb (C:Circuit) :
  PEqualNP.NotBracket.notCount C=(C.gates.filter h9).length:=by
 unfold PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 rcases g with ⟨op,ins⟩
 cases op <;> rfl
theorem Fl {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d5) (av:Finset ℕ) (hinv:∀ i,d9 d2 av (c5 E i))
  (g:Gate) (hg:E2 g) :
  ∃ z,(d9 d2 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ b7 d2 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ d1 d2 a)) /\
   c5 (E.map (fun w=>f7 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Gl hN
 have hmk:∀ r,d5<=r->d2.testBit r=false:=fun r hr=>by rw [m7];simp;omega
 have hmk':∀ r,r < d5->d2.testBit r=true:=fun r hr=>by rw [m7];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d2,Or.inl (Or.inr (Or.inl rfl)),l5 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),l5 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨d2,Or.inl (Or.inr (Or.inl rfl)),l5 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c5 E i,Or.inl (hinv i),l5 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j4,GateOp.eval],hi i r⟩
  . refine ⟨c5 E i,Or.inl (hinv i),l5 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j4,GateOp.eval],hi i r⟩
  . refine ⟨d2^^^c5 E i,?_,l5 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d2^^^c5 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d2^^^c5 E i=d2
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,c5 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j4,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c5 E i&&&c5 E j,?_,l5 hl hN _ _ ?_⟩
    . by_cases hz0:c5 E i&&&c5 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c5 E i&&&c5 E j=d2
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,M3 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,M3 (hi i)];exact hinv i
            . by_cases he:c5 E i=c5 E j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j4,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨c5 E i|||c5 E j,?_,l5 hl hN _ _ ?_⟩
    . by_cases hz0:c5 E i|||c5 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c5 E i|||c5 E j=d2
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,M7 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,M7 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:c5 E i=c5 E j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j4,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨d2^^^c5 E i,?_,l5 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d2^^^c5 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d2^^^c5 E i=d2
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,c5 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j4,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
theorem Gb (gs:List Gate) (hg:∀ g ∈ gs,E2 g)
  (ht0:e3≠0) (ht1:e3≠d2) :
  ∀ (nb:Bool) (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),
   (gs.filter h9).length<=(if nb then 1 else 0) ->
   (∀ w ∈ E,w.length=L)->E.length=d5 ->
   (∀ i,d9 d2 av (c5 E i))->∀ o,c5 (y3 gs E) o=e3 ->
   e0 (b7 d2) (d1 d2) e3 nb gs.length av:=by
 induction gs with
 | nil =>
  intro nb L E av _ _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro nb L E av hnot hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Fl hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>f7 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [f7,hl w0 hw0]
  have hN':(E.map (fun w=>f7 w g)).length=d5:=by simp [hN]
  have hnot_tail:(gs.filter h9).length<=(if nb then 1 else 0):=by
   have hfc:((g::gs).filter h9).length =
     (if h9 g then 1 else 0)+(gs.filter h9).length:=by
    cases h:h9 g <;> simp [h,Nat.add_comm]
   omega
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hgnot,a,ha,hz⟩
  . have hinv':∀ i,d9 d2 av (c5 (E.map (fun w=>f7 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [E1 hl g hi];exact hinv i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ av hnot_tail hl' hN' hinv' o ho)
  . have hinv':∀ i,d9 d2 (insert z av) (c5 (E.map (fun w=>f7 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [E1 hl g hi]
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
    have hinv':∀ i,d9 d2 (insert z av) (c5 (E.map (fun w=>f7 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [E1 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨rfl,a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) false (L+1) _ (insert z av) hnot0 hl' hN' hinv' o ho⟩)
theorem Ee (xs:List (Nat×Nat)) (m g:Nat) (nb:Bool) (k:Nat) (s:Finset Nat) :
  e0 (b7 m) (d1 m) g nb k s ->
  e0 (b7 (e5 xs m)) (d1 (e5 xs m))
   (e5 xs g) nb k (s.image (e5 xs)):=by
 let f:=e5 xs
 have fi:Function.Injective f:=Ex xs
 have z0:f 0=0:=Eq xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Ew xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fd xs a b)))
    . simpa only [Finset.image_insert] using ih nb _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hnb,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Ey xs m a)
    . simpa only [Finset.image_insert] using ih false _ next
def A6 (M:ℕ) (k:ℕ):Prop :=
 ¬ e0 (b7 M) (d1 M) (e3&&&M) true k (G4 M)
def H (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ e0 (b7 M) (d1 M) (e3&&&M) true k (e7 M A)
theorem a7 {M k:ℕ} (h:H M F k):A6 M k:=h
theorem H7 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':H M A' k):H M A k :=
 fun hb=>h' (A4 hb (Ge h))
theorem a9 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':H M A' k):H M A k :=
 H7 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem a8 (am:ℕ) {M k:ℕ} (h:A6 M k):H M (B am) k :=
 H7 (K7 F am) h
def a3 (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ e7 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ g2 (b7 M) (d1 M) (e3&&&M) true 0 zs S
theorem m2 {M K:ℕ} {A:List ℕ} (h:a3 M A K []) :
  H M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Ev hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem g5 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:a3 M A' K req) (h2:a3 M A K (w::req)):a3 M A K req:=by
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
   simp only [e7,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
theorem J6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:l4 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (fun l=>d6 M req l&&X m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (U l),l⟩:J))).all
   (fun s=>!T M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  a3 M A K req:=by
 unfold l4 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e6,w3,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=j6 M target (List.range d5)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=K4 M target (List.range d5)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e0 (b7 p.1) (d1 p.1) (target&&&p.1) true (p.2 - 1) (e7 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e3&&&p.1:=by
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
  L7 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [e7,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':g2 (b7 M) (d1 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=k8 hpor'
 have htr_u:=h6 htr'
 have hcard_l:l.length<=K+1:=by
  have:=k9 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=J0 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=M1 hwf_l (by omega)
 have hsub_bi:=g4 lanes.length (j5 K lanes) (U l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i6 true (fun M'=>e7 M' A) lanes K (binit - U l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,e7 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - U l)&&&guard=guard:=by
  rw [hguard]
  exact x6 (avM_fn:=fun M'=>e7 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=v2 hpairs hwf_l htr_u
    rw [hl,t8] at h1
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
         rw [Nat.testBit_land,m7] at this;simp [hb'] at this;exact this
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
         rw [Nat.testBit_land,m7] at this;simp [hb'] at this;exact this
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
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e6]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact v2 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact v0 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact C6 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:d6 M req l=true:=by
  simp only [d6,List.all_eq_true,e6,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d6 M req l&&X m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=Fc (avM_fn:=fun M'=>e7 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - U l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨true,0,Nat.sub binit (U l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
 change !T M target ngoal m60 guard true K 0 (binit - U l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
def D9:List E->ℕ->List E
 | [],_=>[]
 | w::ws,m=>if m % 2==1 then w::D9 ws (m/2) else D9 ws (m/2)
theorem Gd {α:Type} {l1 l2:List α} {p:α->Bool}
  (heq:l1=l2) (h:l2.all p=true):l1.all p=true:=heq ▸ h
def a4 (M:ℕ) (req:List ℕ):List E->List (List E)
 | []=>[[]]
 | w::ws =>
  let rest:=a4 M req ws
  if req.any (fun r=>Nat.land r M==w.tt) then
   rest.map (w::·)
  else
   rest++rest.map (w::·)
theorem Eh {M:ℕ} {req:List ℕ} {I l:List E}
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
theorem e8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:Y M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a4 M req (V M target lanes A)).filter
   (fun l=>d6 M req l&&X m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (U l),l⟩:J))).all
   (fun s=>!T M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  a3 M A K req:=by
 have hchkA:=D0 (A:=A) hchk
 apply J6 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((V M target lanes A).map E.tt).Nodup:=by
  unfold l4 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hreq':∀ r ∈ req,Nat.land r M ∈ (V M target lanes A).map E.tt->Nat.land r M ∈ l.map E.tt:=by
  simp only [d6,List.all_eq_true,List.contains_iff_mem] at hreq
  exact fun r hr _=>hreq r hr
 have hmem:l ∈ a4 M req (V M target lanes A):=Eh hsub hnd hreq'
 rw [List.all_eq_true] at hRoots
 exact hRoots _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hmem,(Bool.and_eq_true _ _).mpr ⟨hreq,hok⟩⟩))
theorem a5 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Y M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a4 M [] (V M target lanes A)).filter
   (X m60 guard binit K)).map
   (fun l=>(⟨true,0,Nat.sub binit (U l),l⟩:J))).all
   (fun s=>!T M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  H M A K:=by
 refine m2 (e8 (req:=[]) hchk hL ?_)
 simpa [d6] using hRoots
theorem c1 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Y M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hOne:(let inpw:=V M target lanes A
       if X m60 guard binit K inpw then
        !T M target ngoal m60 guard true K 0 (Nat.sub binit (U inpw)) inpw
       else true)=true) :
  a3 M A K A:=by
 have hchkA:=D0 (A:=A) hchk
 apply J6 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((V M target lanes A).map E.tt).Nodup:=by
  unfold l4 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ V M target lanes A,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold l4 at hchkA
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA
  exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map E.tt:=by
  simp only [d6,List.all_eq_true,List.contains_iff_mem] at hreq
  exact hreq
 have hcov:∀ w ∈ V M target lanes A,w.tt ∈ l.map E.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw)
  exact heq ▸ hreq' r hr
 have hleq:l=V M target lanes A:=Ec hsub hnd hcov
 subst hleq
 simpa [hok] using hOne
theorem C3 {M target ngoal m60 guard binit k:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Y M target ngoal m60 guard binit (k+3) lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (h1:!g0 target (V M target lanes A)=true)
  (h2:(g3 M m60 guard (k+2) ⟨true,0,Nat.sub binit (U (V M target lanes A)),V M target lanes A⟩).all
   (fun s=>!T M target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  a3 M A (k+3) A:=by
 apply c1 hchk hL
 dsimp only
 split_ifs
 . exact Fq M target ngoal m60 guard k _ h1 h2
 . rfl
theorem Fs (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hM:e5 xs M=M')
  (hT:e5 xs (e3&&&M)=e3&&&M')
  (hA:(e7 M A).image (e5 xs)=e7 M' A')
  (h:H M' A' k):H M A k:=by
 intro hb
 have hb':=Ee xs M (e3&&&M) true k (e7 M A) hb
 rw [hM,hT,hA] at hb'
 exact h hb'
theorem O (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hchk:N xs M M' A A'=true)
  (h:H M' A' k):H M A k:=by
 unfold N at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e6,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12,h21⟩:=hchk
 apply Fs xs hM hT ?_ h
 ext y
 simp only [Finset.mem_image,← Dv]
 constructor
 . rintro ⟨x,hx,rfl⟩
   exact h12 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
 . intro hy
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (h21 y hy)
   exact ⟨x,hx,rfl⟩
theorem Ff {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:l4 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>d6 M req l&&X m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ g2 (b7 M) (d1 M) target true 0 zs (l.map E.tt).toFinset) :
  a3 M A K req:=by
 unfold l4 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e6,w3,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=j6 M target (List.range d5)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=K4 M target (List.range d5)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ e0 (b7 p.1) (d1 p.1) (target&&&p.1) true (p.2 - 1) (e7 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e3&&&p.1:=by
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
 have hwf_l:∀ w ∈ l,b9 M pairs lanes w:=fun w hw=>L7 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [e7,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':g2 (b7 M) (d1 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=k8 hpor'
 have htr_u:=h6 htr'
 have hcard_l:l.length<=K+1:=by
  have:=k9 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=J0 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=M1 hwf_l (by omega)
 have hsub_bi:=g4 lanes.length (j5 K lanes) (U l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i6 true (fun M'=>e7 M' A) lanes K (binit - U l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,e7 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
 have hgd_l:(binit - U l)&&&guard=guard:=by
  rw [hguard]
  exact x6 (avM_fn:=fun M'=>e7 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=v2 hpairs hwf_l htr_u
    rw [hl,t8] at h1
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
         rw [Nat.testBit_land,m7] at this;simp [hb'] at this;exact this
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
         rw [Nat.testBit_land,m7] at this;simp [hb'] at this;exact this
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
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e6]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact v2 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact v0 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact C6 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:d6 M req l=true:=by
  simp only [d6,List.all_eq_true,e6,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>d6 M req l&&X m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
end CircPNB
abbrev Dk:List (ℕ×ℕ):=[]
abbrev tV:List E:=V 2405 2305 Dk F
abbrev uH (k:ℕ) (s:J):Bool:=!T 2405 2305 100 0x1ff 0 s.nb k s.ls s.pz s.ws
abbrev b8:List J:=((a4 2405 [] tV).filter (X 0x1ff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (U l),l⟩)
abbrev A0:List (ℕ×ℕ):=[(83886405,4)]
abbrev tW:List E:=V 117440967 67109251 A0 F
abbrev uI (k:ℕ) (s:J):Bool:=!T 117440967 67109251 50331716 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev j2:List J:=((a4 117440967 [] tW).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev Dl:List (ℕ×ℕ):=[]
abbrev tX:List E:=V 455 387 Dl F
abbrev uJ (k:ℕ) (s:J):Bool:=!T 455 387 68 0xff 0 s.nb k s.ls s.pz s.ws
abbrev uU:List J:=((a4 455 [] tX).filter (X 0xff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (U l),l⟩)
abbrev Dm:List (ℕ×ℕ):=[(455,4)]
abbrev tY:List E:=V 29127 387 Dm F
abbrev uK (k:ℕ) (s:J):Bool:=!T 29127 387 28740 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev uV:List J:=((a4 29127 [] tY).filter (X 0xfffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev Dn:List (ℕ×ℕ):=[(117440967,6),(234881934,5)]
abbrev tZ:List E:=V 251659215 67109251 Dn F
abbrev uL (k:ℕ) (s:J):Bool:=!T 251659215 67109251 184549964 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev uW:List J:=((a4 251659215 [] tZ).filter (X 0x7ffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (U l),l⟩)
abbrev Do:List (ℕ×ℕ):=[(2405,4)]
abbrev uA:List E:=V 620759397 67111169 Do (B 4094)
abbrev uM (k:ℕ) (s:J):Bool:=!T 620759397 67111169 553648228 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev uX:List J:=((a4 620759397 [] uA).filter (X 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (U l),l⟩)
abbrev Bj:List (ℕ×ℕ):=[(620759397,7)]
abbrev lL:List E:=V 754977645 67111169 Bj (B 4094)
abbrev oC (k:ℕ) (s:J):Bool:=!T 754977645 67111169 687866476 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev qU:List J:=((a4 754977645 [] lL).filter (X 0xffffffff 32 31 6)).map (fun l=>⟨true,0,Nat.sub 31 (U l),l⟩)
abbrev Bk:List (ℕ×ℕ):=[(58902183936,7),(58888028214,7),(56922210357,7),(41886154791,7)]
abbrev lM:List E:=V 59992965175 4635230227 Bk (B 2015)
abbrev oD (k:ℕ) (s:J):Bool:=!T 59992965175 4635230227 55357734948 0xffffffffffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev qV:List J:=((a4 59992965175 [] lM).filter (X 0xffffffffffffffffffffffff 8521760 9054370 9)).map (fun l=>⟨true,0,Nat.sub 9054370 (U l),l⟩)
abbrev Bl:List (ℕ×ℕ):=[(587204835,5)]
abbrev lN:List E:=V 596379875 526467 Bl (B 4079)
abbrev oE (k:ℕ) (s:J):Bool:=!T 596379875 526467 595853408 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev qW:List J:=((a4 596379875 [] lN).filter (X 0x7ffffffff 32 33 6)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev Bm:List (ℕ×ℕ):=[]
abbrev lO:List E:=V 869216307 273154067 Bm (B 2047)
abbrev oF (k:ℕ) (s:J):Bool:=!T 869216307 273154067 596062240 0xfffffffffffffff 0 s.nb k s.ls s.pz s.ws
abbrev qX:List J:=((a4 869216307 [] lO).filter (X 0xfffffffffffffff 0 0 6)).map (fun l=>⟨true,0,Nat.sub 0 (U l),l⟩)
abbrev Bn:List (ℕ×ℕ):=[]
abbrev lP:List E:=V 869216307 273154067 Bn (B 2031)
abbrev oG (k:ℕ) (s:J):Bool:=!T 869216307 273154067 596062240 0xfffffffffffffff 0 s.nb k s.ls s.pz s.ws
abbrev qY:List J:=((a4 869216307 [] lP).filter (X 0xfffffffffffffff 0 0 6)).map (fun l=>⟨true,0,Nat.sub 0 (U l),l⟩)
abbrev Bo:List (ℕ×ℕ):=[(37590141155,7),(55629840435,7),(55629843648,7),(52626197617,7),(53435436145,7)]
abbrev lQ:List E:=V 55629843699 273157267 Bo (B 2015)
abbrev oH (k:ℕ) (s:J):Bool:=!T 55629843699 273157267 55356686432 0x7ffffffffffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev qZ:List J:=((a4 55629843699 [] lQ).filter (X 0x7ffffffffffffffffffffffff 545392672 579479714 9)).map (fun l=>⟨true,0,Nat.sub 579479714 (U l),l⟩)
abbrev Bp:List (ℕ×ℕ):=[(45067,4)]
abbrev lR:List E:=V 45771 32899 Bp F
abbrev oI (k:ℕ) (s:J):Bool:=!T 45771 32899 12872 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev rA:List J:=((a4 45771 [] lR).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev Bq:List (ℕ×ℕ):=[(119275527,7),(596379875,7),(620759397,6)]
abbrev lS:List E:=V 664537575 67635587 Bq (B 4079)
abbrev oJ (k:ℕ) (s:J):Bool:=!T 664537575 67635587 596901988 0x7fffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev rB:List J:=((a4 664537575 [] lS).filter (X 0x7fffffffffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (U l),l⟩)
abbrev Br:List (ℕ×ℕ):=[(57797509173,7),(53435436145,7),(39728449893,6)]
abbrev lT:List E:=V 57797512565 4630514961 Br (B 2015)
abbrev oK (k:ℕ) (s:J):Bool:=!T 57797512565 4630514961 53166997604 0xffffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev rC:List J:=((a4 57797512565 [] lT).filter (X 0xffffffffffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (U l),l⟩)
abbrev Bs:List (ℕ×ℕ):=[(59992965175,10),(55629843699,10),(41886157287,9),(56922213749,9),(57797512565,9)]
abbrev Bi:List E:=V 59992968695 4635233683 Bs (B 2015)
abbrev w8 (k:ℕ) (s:J):Bool:=!T 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Cs:List J:=((a4 59992968695 [] Bi).filter (X 0xfffffffffffffffffffffffffffffffffffffff 545392672 579479649 11)).map (fun l=>⟨true,0,Nat.sub 579479649 (U l),l⟩)
abbrev z3:List J:=[255].map (fun m=>let l:=D9 Bi m;⟨true,0,Nat.sub 579479649 (U l),l⟩)
abbrev B9:List J:=z3.flatMap (g3 59992968695 0xfffffffffffffffffffffffffffffffffffffff 545392672 10)
abbrev Bt:List (ℕ×ℕ):=[(59992968695,12)]
abbrev lU:List E:=V 68719218687 4635233683 Bt (B 2015)
abbrev oL (k:ℕ) (s:J):Bool:=!T 68719218687 4635233683 64083985004 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev rD:List J:=((a4 68719218687 [] lU).filter (X 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 12)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev Bu:List (ℕ×ℕ):=[(455,4)]
abbrev lV:List E:=V 29127 387 Bu (B 4094)
abbrev oM (k:ℕ) (s:J):Bool:=!T 29127 387 28740 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev rE:List J:=((a4 29127 [] lV).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev Bv:List (ℕ×ℕ):=[(587204835,6)]
abbrev lW:List E:=V 721423083 2179 Bv (B 4094)
abbrev oN (k:ℕ) (s:J):Bool:=!T 721423083 2179 721420904 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev rF:List J:=((a4 721423083 [] lW).filter (X 0xffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev Bw:List (ℕ×ℕ):=[]
abbrev lX:List E:=V 54093 33025 Bw (B 4094)
abbrev oO (k:ℕ) (s:J):Bool:=!T 54093 33025 21068 0x3ffff 0 s.nb k s.ls s.pz s.ws
abbrev rG:List J:=((a4 54093 [] lX).filter (X 0x3ffff 0 0 5)).map (fun l=>⟨true,0,Nat.sub 0 (U l),l⟩)
abbrev Bx:List (ℕ×ℕ):=[(218157069,6)]
abbrev lY:List E:=V 755159085 67141633 Bx (B 4094)
abbrev oP (k:ℕ) (s:J):Bool:=!T 755159085 67141633 688017452 0x7ffffff 32 s.nb k s.ls s.pz s.ws
abbrev rH:List J:=((a4 755159085 [] lY).filter (X 0x7ffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev By:List (ℕ×ℕ):=[(2928651,6)]
abbrev lZ:List E:=V 3993615 557059 By (B 4094)
abbrev oQ (k:ℕ) (s:J):Bool:=!T 3993615 557059 3436556 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev rI:List J:=((a4 3993615 [] lZ).filter (X 0xffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev Bz:List (ℕ×ℕ):=[(391999488,7),(255651840,7),(460173312,7)]
abbrev mA:List E:=V 528347136 340295680 Bz (B 4023)
abbrev oR (k:ℕ) (s:J):Bool:=!T 528347136 340295680 188051456 0x3ffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev rJ:List J:=((a4 528347136 [] mA).filter (X 0x3ffffffffffff 133152 137313 8)).map (fun l=>⟨true,0,Nat.sub 137313 (U l),l⟩)
abbrev Ca:List (ℕ×ℕ):=[]
abbrev mB:List E:=V 170601 34817 Ca (B 2046)
abbrev oS (k:ℕ) (s:J):Bool:=!T 170601 34817 135784 0x3ffff 0 s.nb k s.ls s.pz s.ws
abbrev rK:List J:=((a4 170601 [] mB).filter (X 0x3ffff 0 0 7)).map (fun l=>⟨true,0,Nat.sub 0 (U l),l⟩)
abbrev Cb:List (ℕ×ℕ):=[(2405,4)]
abbrev mC:List E:=V 620759397 67111169 Cb (B 4030)
abbrev oT (k:ℕ) (s:J):Bool:=!T 620759397 67111169 553648228 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev rL:List J:=((a4 620759397 [] mC).filter (X 0xfffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (U l),l⟩)
abbrev Cc:List (ℕ×ℕ):=[(170601,6),(54093,6),(2405,4)]
abbrev mD:List E:=V 187245 35073 Cc (B 4094)
abbrev oU (k:ℕ) (s:J):Bool:=!T 187245 35073 152172 0xffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev rM:List J:=((a4 187245 [] mD).filter (X 0xffffffff 133152 141344 6)).map (fun l=>⟨true,0,Nat.sub 141344 (U l),l⟩)
abbrev T9:List (ℕ×ℕ):=[(54093,8)]
abbrev Nc:List E:=V 755161965 67143937 T9 (B 3582)
abbrev Pw (k:ℕ) (s:J):Bool:=!T 755161965 67143937 688018028 0x7fffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Se:List J:=((a4 755161965 [] Nc).filter (fun l=>d6 755161965 [] l&&X 0x7fffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev U0:List (ℕ×ℕ):=[(620759397,8)]
abbrev Nd:List E:=V 755161965 67143937 U0 (B 4030)
abbrev Px (k:ℕ) (s:J):Bool:=!T 755161965 67143937 688018028 0x7fffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Sf:List J:=((a4 755161965 [8726282760] Nd).filter (fun l=>d6 755161965 [8726282760] l&&X 0x7fffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev U1:List (ℕ×ℕ):=[(620759397,7),(755159085,7),(187245,7),(170601,6),(54093,6),(218157069,6)]
abbrev Nf:List E:=V 755161965 67143937 U1 (B 4094)
abbrev Py (k:ℕ) (s:J):Bool:=!T 755161965 67143937 688018028 0x7fffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Sg:List J:=((a4 755161965 [1090785345,8726282760] Nf).filter (fun l=>d6 755161965 [1090785345,8726282760] l&&X 0x7fffffffffffff 34905131040 38177482914 9 l)).map (fun l=>⟨true,0,Nat.sub 38177482914 (U l),l⟩)
abbrev Cd:List (ℕ×ℕ):=[(455,4)]
abbrev mE:List E:=V 1835463 524675 Cd (B 4094)
abbrev oV (k:ℕ) (s:J):Bool:=!T 1835463 524675 1310788 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev rN:List J:=((a4 1835463 [] mE).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev Ce:List (ℕ×ℕ):=[(3993615,7),(1835463,6),(58254,6),(29127,6),(45771,6),(54093,6)]
abbrev mF:List E:=V 3994575 557443 Ce (B 4094)
abbrev oW (k:ℕ) (s:J):Bool:=!T 3994575 557443 3437132 0xfffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev rO:List J:=((a4 3994575 [] mF).filter (X 0xfffffffffffffff 34905131040 37086701729 8)).map (fun l=>⟨true,0,Nat.sub 37086701729 (U l),l⟩)
abbrev Cf:List (ℕ×ℕ):=[(2928651,6)]
abbrev mG:List E:=V 3993615 557059 Cf F
abbrev oX (k:ℕ) (s:J):Bool:=!T 3993615 557059 3436556 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev rP:List J:=((a4 3993615 [] mG).filter (X 0xffffffff 32 31 5)).map (fun l=>⟨true,0,Nat.sub 31 (U l),l⟩)
abbrev Cg:List (ℕ×ℕ):=[(6391296,4),(2663040,4),(453097152,6)]
abbrev mH:List E:=V 460175040 273187968 Cg F
abbrev oY (k:ℕ) (s:J):Bool:=!T 460175040 273187968 186987072 0xfffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev rQ:List J:=((a4 460175040 [] mH).filter (X 0xfffffffffffffff 133152 133282 6)).map (fun l=>⟨true,0,Nat.sub 133282 (U l),l⟩)
abbrev Ch:List (ℕ×ℕ):=[(460175040,7),(14913024,6),(11184768,6),(436315776,6),(939757056,6),(460173312,6)]
abbrev mI:List E:=V 1005567680 273190016 Ch F
abbrev oZ (k:ℕ) (s:J):Bool:=!T 1005567680 273190016 732377664 0x7ffffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev rR:List J:=((a4 1005567680 [] mI).filter (X 0x7ffffffffffffffffffffff 34905131040 37086701729 8)).map (fun l=>⟨true,0,Nat.sub 37086701729 (U l),l⟩)
abbrev Ci:List (ℕ×ℕ):=[(234881934,5)]
abbrev mJ:List E:=V 771754926 67111298 Ci F
abbrev pA (k:ℕ) (s:J):Bool:=!T 771754926 67111298 704643628 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev rS:List J:=((a4 771754926 [] mJ).filter (X 0x7ffffffff 32 32 5)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev Cj:List (ℕ×ℕ):=[(9320675,6),(587204835,5)]
abbrev mK:List E:=V 596523235 526467 Cj F
abbrev pB (k:ℕ) (s:J):Bool:=!T 596523235 526467 595996768 0x3ffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev rT:List J:=((a4 596523235 [] mK).filter (X 0x3ffffffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (U l),l⟩)
abbrev Ck:List (ℕ×ℕ):=[(596523235,7),(11184768,6),(2928651,6),(45771,6),(174762,6),(587204835,5)]
abbrev mL:List E:=V 732871403 559235 Ck F
abbrev pC (k:ℕ) (s:J):Bool:=!T 732871403 559235 732312168 0xfffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev rU:List J:=((a4 732871403 [] mL).filter (X 0xfffffffffffffffffffff 34905131040 38160443553 8)).map (fun l=>⟨true,0,Nat.sub 38160443553 (U l),l⟩)
abbrev Cl:List (ℕ×ℕ):=[(587204835,5)]
abbrev mM:List E:=V 855641331 268438675 Cl F
abbrev pD (k:ℕ) (s:J):Bool:=!T 855641331 268438675 587202656 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev rV:List J:=((a4 855641331 [] mM).filter (X 0x7ffffffff 32 32 5)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev Cm:List (ℕ×ℕ):=[(596379875,7),(855641331,6)]
abbrev mN:List E:=V 869010675 273157267 Cm (B 4079)
abbrev pE (k:ℕ) (s:J):Bool:=!T 869010675 273157267 595853408 0x7fffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev rW:List J:=((a4 869010675 [] mN).filter (X 0x7fffffffffffffff 2080 2144 7)).map (fun l=>⟨true,0,Nat.sub 2144 (U l),l⟩)
abbrev Cn:List (ℕ×ℕ):=[(104025,6),(106522,4),(108160,4),(58254,6),(87381,5)]
abbrev mO:List E:=V 128991 34195 Cn F
abbrev pF (k:ℕ) (s:J):Bool:=!T 128991 34195 94796 0xffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev rX:List J:=((a4 128991 [] mO).filter (X 0xffffffffffffff 545392672 579221729 7)).map (fun l=>⟨true,0,Nat.sub 579221729 (U l),l⟩)
abbrev Co:List (ℕ×ℕ):=[(13048945,6),(9320675,6),(145635,5)]
abbrev mP:List E:=V 13581555 4721811 Co F
abbrev pG (k:ℕ) (s:J):Bool:=!T 13581555 4721811 8859744 0xffffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev rY:List J:=((a4 13581555 [] mP).filter (X 0xffffffffffffffff 133152 137248 6)).map (fun l=>⟨true,0,Nat.sub 137248 (U l),l⟩)
abbrev Cp:List (ℕ×ℕ):=[(245499,8),(13581555,7),(2928651,6),(14913024,6)]
abbrev mQ:List E:=V 15711995 4754579 Cp F
abbrev pH (k:ℕ) (s:J):Bool:=!T 15711995 4754579 10957416 0x7ffffffffffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev rZ:List J:=((a4 15711995 [] mQ).filter (X 0x7ffffffffffffffffffffffff 8521760 9054304 8)).map (fun l=>⟨true,0,Nat.sub 9054304 (U l),l⟩)
abbrev Cq:List (ℕ×ℕ):=[(855641331,6),(596379875,6)]
abbrev mR:List E:=V 869010675 273157267 Cq F
abbrev pI (k:ℕ) (s:J):Bool:=!T 869010675 273157267 595853408 0x7fffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev sB:List J:=((a4 869010675 [] mR).filter (X 0x7fffffffffffffff 2080 2080 6)).map (fun l=>⟨true,0,Nat.sub 2080 (U l),l⟩)
abbrev Cr:List (ℕ×ℕ):=[(869010675,7),(13581555,7),(822287473,6),(9320675,6),(13048945,6),(587204835,5),(145635,5)]
abbrev mS:List E:=V 869219571 273157267 Cr F
abbrev pJ (k:ℕ) (s:J):Bool:=!T 869219571 273157267 596062304 0x7ffffffffffffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev sC:List J:=((a4 869219571 [] mS).filter (X 0x7ffffffffffffffffffffffff 2233928386592 2443342129249 8)).map (fun l=>⟨true,0,Nat.sub 2443342129249 (U l),l⟩)
abbrev M9:List (ℕ×ℕ):=[(15179385,9),(11451115,9)]
abbrev Hk:List E:=V 1005567739 273190035 M9 (B 4093)
abbrev Id (k:ℕ) (s:J):Bool:=!T 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Jo:List J:=((a4 1005567739 [] Hk).filter (fun l=>d6 1005567739 [] l&&X 0x3fffffffffffffffffffffffffffffffffffff 2080 2145 10 l)).map (fun l=>⟨true,0,Nat.sub 2145 (U l),l⟩)
abbrev N0:List (ℕ×ℕ):=[(11451115,9),(15179385,9)]
abbrev Hl:List E:=V 1005567739 273190035 N0 (B 4094)
abbrev Ie (k:ℕ) (s:J):Bool:=!T 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Jp:List J:=((a4 1005567739 [4032] Hl).filter (fun l=>d6 1005567739 [4032] l&&X 0x3fffffffffffffffffffffffffffffffffffff 2080 2145 10 l)).map (fun l=>⟨true,0,Nat.sub 2145 (U l),l⟩)
abbrev N1:List (ℕ×ℕ):=[(1005563963,9),(1005567680,9),(732871403,9),(869010675,8),(939757056,6),(436315776,6),(419532825,6),(436314138,6)]
abbrev Hm:List E:=V 1005567739 273190035 N1 (B 4079)
abbrev If (k:ℕ) (s:J):Bool:=!T 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev Jq:List J:=((a4 1005567739 [63,4032] Hm).filter (fun l=>d6 1005567739 [63,4032] l&&X 0x3fffffffffffffffffffffffffffffffffffff 142971416741920 160842843297889 10 l)).map (fun l=>⟨true,0,Nat.sub 160842843297889 (U l),l⟩)
abbrev N2:List (ℕ×ℕ):=[(15711995,9),(1005563963,9),(1005567680,9),(869219571,9),(443129856,6),(11184768,6),(2928651,6),(6656025,6),(14913024,6),(939757056,6),(45771,6)]
abbrev Hn:List E:=V 1005567739 273190035 N2 F
abbrev Ig (k:ℕ) (s:J):Bool:=!T 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb k s.ls s.pz s.ws
abbrev Jr:List J:=((a4 1005567739 [1056964608,63,4032] Hn).filter (fun l=>d6 1005567739 [1056964608,63,4032] l&&X 0x3fffffffffffffffffffffffffffffffffffff 37479099070394009632 42163986454192461921 10 l)).map (fun l=>⟨true,0,Nat.sub 42163986454192461921 (U l),l⟩)
abbrev U6:List (ℕ×ℕ):=[(3185,4)]
abbrev Ur:List E:=V 52613352561 3089 U6 (B 3039)
abbrev Yy (k:ℕ) (s:J):Bool:=!T 52613352561 3089 52613349472 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev dG:List J:=((a4 52613352561 [] Ur).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev U7:List (ℕ×ℕ):=[(56706990132,6)]
abbrev Us:List E:=V 57797509173 4630511633 U7 (B 2031)
abbrev Yz (k:ℕ) (s:J):Bool:=!T 57797509173 4630511633 53166997540 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev dH:List J:=((a4 57797509173 [] Us).filter (X 0x7ffffffff 32 33 7)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev U8:List (ℕ×ℕ):=[(58888028214,8)]
abbrev Ut:List E:=V 58888031670 4630515090 U8 (B 2031)
abbrev Za (k:ℕ) (s:J):Bool:=!T 58888031670 4630515090 54257516580 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev dI:List J:=((a4 58888031670 [] Ut).filter (X 0x7fffffffffffffff 32 32 8)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev U9:List (ℕ×ℕ):=[(57797509173,8)]
abbrev Uu:List E:=V 57797726261 4630511633 U9 (B 2031)
abbrev Zb (k:ℕ) (s:J):Bool:=!T 57797726261 4630511633 53167214628 0x7fffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev dJ:List J:=((a4 57797726261 [] Uu).filter (X 0x7fffffffffffff 32 32 8)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev V0:List (ℕ×ℕ):=[(57797509173,8)]
abbrev Uv:List E:=V 57811402805 4634705937 V0 (B 2031)
abbrev Zc (k:ℕ) (s:J):Bool:=!T 57811402805 4634705937 53176696868 0xfffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev dK:List J:=((a4 57811402805 [] Uv).filter (X 0xfffffffffffffff 32 32 8)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev V1:List (ℕ×ℕ):=[(117440519,4)]
abbrev Uw:List E:=V 117440967 67109251 V1 (B 4094)
abbrev Zd (k:ℕ) (s:J):Bool:=!T 117440967 67109251 50331716 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev dL:List J:=((a4 117440967 [] Uw).filter (X 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (U l),l⟩)
abbrev V2:List (ℕ×ℕ):=[(117440967,7)]
abbrev Ux:List E:=V 251659215 67109251 V2 (B 4094)
abbrev Ze (k:ℕ) (s:J):Bool:=!T 251659215 67109251 184549964 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev dM:List J:=((a4 251659215 [] Ux).filter (X 0x7ffffffff 32 32 7)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev V3:List (ℕ×ℕ):=[(1056694272,9),(58902183936,8),(49404370944,7),(988520448,7),(64440483840,7),(920346624,7)]
abbrev Uy:List E:=V 67628687360 4635262976 V3 (B 2039)
abbrev Zf (k:ℕ) (s:J):Bool:=!T 67628687360 4635262976 62993424384 0xfffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev dN:List J:=((a4 67628687360 [] Uy).filter (X 0xfffffffffffffffffffff 34905131040 38177487009 10)).map (fun l=>⟨true,0,Nat.sub 38177487009 (U l),l⟩)
abbrev V4:List (ℕ×ℕ):=[]
abbrev Uz:List E:=V 30064885788 4295000080 V4 (B 3039)
abbrev Zg (k:ℕ) (s:J):Bool:=!T 30064885788 4295000080 25769885708 0x3ffff 0 s.nb k s.ls s.pz s.ws
abbrev dO:List J:=((a4 30064885788 [] Uz).filter (X 0x3ffff 0 0 6)).map (fun l=>⟨true,0,Nat.sub 0 (U l),l⟩)
abbrev V5:List (ℕ×ℕ):=[(174762,7),(170601,7)]
abbrev Va:List E:=V 178923 34947 V5 (B 2043)
abbrev Zh (k:ℕ) (s:J):Bool:=!T 178923 34947 143976 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev dP:List J:=((a4 178923 [] Va).filter (X 0x7ffffffff 2080 2145 8)).map (fun l=>⟨true,0,Nat.sub 2145 (U l),l⟩)
abbrev V6:List (ℕ×ℕ):=[(100663686,4)]
abbrev Vb:List E:=V 637536678 67111298 V6 (B 4093)
abbrev Zi (k:ℕ) (s:J):Bool:=!T 637536678 67111298 570425380 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev dQ:List J:=((a4 637536678 [] Vb).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev V7:List (ℕ×ℕ):=[(55834578228,6)]
abbrev Vc:List E:=V 56706993460 4630514960 V7 (B 4093)
abbrev Zj (k:ℕ) (s:J):Bool:=!T 56706993460 4630514960 52076478500 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev dR:List J:=((a4 56706993460 [] Vc).filter (X 0x7ffffffff 32 33 7)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev V8:List (ℕ×ℕ):=[(637536678,6),(234881934,5)]
abbrev Vd:List E:=V 771754926 67111298 V8 (B 4093)
abbrev Zk (k:ℕ) (s:J):Bool:=!T 771754926 67111298 704643628 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev dS:List J:=((a4 771754926 [] Vd).filter (X 0x7ffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (U l),l⟩)
abbrev V9:List (ℕ×ℕ):=[(664537536,7),(1835463,6),(637536678,6),(9177315,6),(620759397,6)]
abbrev Ve:List E:=V 664537575 67635587 V9 (B 4093)
abbrev Zl (k:ℕ) (s:J):Bool:=!T 664537575 67635587 596901988 0x7fffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev dT:List J:=((a4 664537575 [] Ve).filter (X 0x7fffffffffffffff 545392672 579479713 8)).map (fun l=>⟨true,0,Nat.sub 579479713 (U l),l⟩)
abbrev W0:List (ℕ×ℕ):=[(3728256,6),(2928651,6),(58254,6),(45771,6)]
abbrev Vf:List E:=V 3994575 557443 W0 F
abbrev Zm (k:ℕ) (s:J):Bool:=!T 3994575 557443 3437132 0xfffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev dU:List J:=((a4 3994575 [] Vf).filter (X 0xfffffffffffffff 8521760 8788065 7)).map (fun l=>⟨true,0,Nat.sub 8788065 (U l),l⟩)
abbrev W1:List (ℕ×ℕ):=[(664537536,6)]
abbrev Vg:List E:=V 937168320 340266368 W1 F
abbrev Zn (k:ℕ) (s:J):Bool:=!T 937168320 340266368 596901952 0xffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev dV:List J:=((a4 937168320 [] Vg).filter (X 0xffffffffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev N3:List (ℕ×ℕ):=[(771943342,9)]
abbrev Ho:List E:=V 1040445374 335580562 N3 (B 3839)
abbrev Ih (k:ℕ) (s:J):Bool:=!T 1040445374 335580562 704864812 0x7ffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Js:List J:=((a4 1040445374 [] Ho).filter (fun l=>d6 1040445374 [] l&&X 0x7ffffffffffffffffffffffff 32 32 9 l)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev N4:List (ℕ×ℕ):=[(771943342,9)]
abbrev Hp:List E:=V 1040445374 335580562 N4 (B 3967)
abbrev Ii (k:ℕ) (s:J):Bool:=!T 1040445374 335580562 704864812 0x7ffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Jt:List J:=((a4 1040445374 [4363141380] Hp).filter (fun l=>d6 1040445374 [4363141380] l&&X 0x7ffffffffffffffffffffffff 32 32 9 l)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev N5:List (ℕ×ℕ):=[(939757056,6),(233016,6),(771943342,8),(436314138,6),(1040191422,7),(369188886,5),(436315776,6),(469876764,6),(116508,6)]
abbrev Hq:List E:=V 1040445374 335580562 N5 F
abbrev Ij (k:ℕ) (s:J):Bool:=!T 1040445374 335580562 704864812 0x7ffffffffffffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev Ju:List J:=((a4 1040445374 [2181570690,4363141380] Hq).filter (fun l=>d6 1040445374 [2181570690,4363141380] l&&X 0x7ffffffffffffffffffffffff 9150170671482912 10008000228890851 9 l)).map (fun l=>⟨true,0,Nat.sub 10008000228890851 (U l),l⟩)
abbrev W2:List (ℕ×ℕ):=[(234939264,6),(58254,6),(234881934,5)]
abbrev Vh:List E:=V 234939278 67142018 W2 (B 4093)
abbrev Zo (k:ℕ) (s:J):Bool:=!T 234939278 67142018 167797260 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev dW:List J:=((a4 234939278 [] Vh).filter (X 0x7ffffffff 133152 141409 7)).map (fun l=>⟨true,0,Nat.sub 141409 (U l),l⟩)
abbrev W3:List (ℕ×ℕ):=[(234939278,8),(738380544,6),(174762,6),(637536678,6)]
abbrev Vi:List E:=V 771943342 67144066 W3 (B 4093)
abbrev Zp (k:ℕ) (s:J):Bool:=!T 771943342 67144066 704799276 0xfffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev dX:List J:=((a4 771943342 [] Vi).filter (X 0xfffffffffffffff 8521760 9054368 8)).map (fun l=>⟨true,0,Nat.sub 9054368 (U l),l⟩)
abbrev W4:List (ℕ×ℕ):=[(620759397,6)]
abbrev Vj:List E:=V 889195893 335547665 W4 F
abbrev Zq (k:ℕ) (s:J):Bool:=!T 889195893 335547665 553648228 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev dY:List J:=((a4 889195893 [] Vj).filter (X 0x7ffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev W5:List (ℕ×ℕ):=[(889195893,7),(352407573,5),(620910949,6),(203889,5)]
abbrev Vk:List E:=V 889412981 335547665 W5 F
abbrev Zr (k:ℕ) (s:J):Bool:=!T 889412981 335547665 553865316 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev dZ:List J:=((a4 889412981 [] Vk).filter (X 0x7fffffffffffffff 8521760 9050272 7)).map (fun l=>⟨true,0,Nat.sub 9050272 (U l),l⟩)
abbrev W6:List (ℕ×ℕ):=[(889412981,8),(233016,6),(170601,6),(620759397,6),(939757056,6)]
abbrev Vl:List E:=V 1023663997 335580433 W6 (B 2047)
abbrev Zs (k:ℕ) (s:J):Bool:=!T 1023663997 335580433 688083564 0xffffffffffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev eA:List J:=((a4 1023663997 [] Vl).filter (X 0xffffffffffffffffffffffff 545392672 596523233 9)).map (fun l=>⟨true,0,Nat.sub 596523233 (U l),l⟩)
abbrev W7:List (ℕ×ℕ):=[(7518027783,6),(119275527,6),(6544687104,4),(5452595205,4),(6543114246,4)]
abbrev Vm:List E:=V 7635468295 4362600451 W7 F
abbrev Zt (k:ℕ) (s:J):Bool:=!T 7635468295 4362600451 3272867844 0x7ffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev eB:List J:=((a4 7635468295 [] Vm).filter (X 0x7ffffffff 545392672 579479584 6)).map (fun l=>⟨true,0,Nat.sub 579479584 (U l),l⟩)
abbrev W8:List (ℕ×ℕ):=[(83886405,4)]
abbrev Vn:List E:=V 352322901 335545617 W8 F
abbrev Zu (k:ℕ) (s:J):Bool:=!T 352322901 335545617 16777284 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev eC:List J:=((a4 352322901 [] Vn).filter (X 0x3ffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev W9:List (ℕ×ℕ):=[(23997186048,6),(23991418902,6),(374865942,5),(21480079380,4),(6444023814,4)]
abbrev Vo:List E:=V 23997186070 4635230226 W9 F
abbrev Zv (k:ℕ) (s:J):Bool:=!T 23997186070 4635230226 19361955844 0x7ffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev eD:List J:=((a4 23997186070 [] Vo).filter (X 0x7ffffffff 545392672 579475488 6)).map (fun l=>⟨true,0,Nat.sub 579475488 (U l),l⟩)
abbrev X0:List (ℕ×ℕ):=[(7635468295,7),(391905303,7),(23997186070,7),(25087967232,7),(22900899861,6),(22554083349,6),(23991418902,6),(7518027783,6),(119275527,6)]
abbrev Vp:List E:=V 25087967255 4635230227 X0 F
abbrev Zw (k:ℕ) (s:J):Bool:=!T 25087967255 4635230227 20452737028 0xffffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev eE:List J:=((a4 25087967255 [] Vp).filter (X 0xffffffffffffffff 9150170671482912 9722056338184289 8)).map (fun l=>⟨true,0,Nat.sub 9722056338184289 (U l),l⟩)
abbrev X1:List (ℕ×ℕ):=[(117440967,6),(352322901,5)]
abbrev Vq:List E:=V 385877463 335545747 X1 F
abbrev Zx (k:ℕ) (s:J):Bool:=!T 385877463 335545747 50331716 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev eF:List J:=((a4 385877463 [] Vq).filter (X 0xffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (U l),l⟩)
abbrev X2:List (ℕ×ℕ):=[(385877463,7),(117469639,7),(369188886,5),(87381,5)]
abbrev Vr:List E:=V 385971671 335545747 X2 F
abbrev Zy (k:ℕ) (s:J):Bool:=!T 385971671 335545747 50425924 0xffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev eG:List J:=((a4 385971671 [] Vr).filter (X 0xffffffffffffffff 8521760 9054240 7)).map (fun l=>⟨true,0,Nat.sub 9054240 (U l),l⟩)
abbrev X3:List (ℕ×ℕ):=[(25087967255,9),(25087968704,8),(385877463,7),(23991420310,7),(22548579669,6),(7516193223,6)]
abbrev Vs:List E:=V 25087968727 4635231635 X3 F
abbrev Zz (k:ℕ) (s:J):Bool:=!T 25087968727 4635231635 20452737092 0x7ffffffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev eH:List J:=((a4 25087968727 [] Vs).filter (X 0x7ffffffffffffffffffffffff 34905131040 38177220704 9)).map (fun l=>⟨true,0,Nat.sub 38177220704 (U l),l⟩)
abbrev X4:List (ℕ×ℕ):=[(23991420310,7),(58888028214,7),(56706993460,6)]
abbrev Vt:List E:=V 58888031670 4630515090 X4 F
abbrev aA (k:ℕ) (s:J):Bool:=!T 58888031670 4630515090 54257516580 0x7fffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev eI:List J:=((a4 58888031670 [] Vt).filter (X 0x7fffffffffffffff 133152 137248 7)).map (fun l=>⟨true,0,Nat.sub 137248 (U l),l⟩)
abbrev N6:List (ℕ×ℕ):=[(56922213749,9),(7518027783,7)]
abbrev Hr:List E:=V 59992968695 4635233683 N6 (B 4063)
abbrev Ik (k:ℕ) (s:J):Bool:=!T 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Jv:List J:=((a4 59992968695 [] Hr).filter (fun l=>d6 59992968695 [] l&&X 0xfffffffffffffffffffffffffffffffffffffff 2080 2273 10 l)).map (fun l=>⟨true,0,Nat.sub 2273 (U l),l⟩)
abbrev N7:List (ℕ×ℕ):=[(664537575,9),(25087967255,9)]
abbrev Hs:List E:=V 59992968695 4635233683 N7 (B 4079)
abbrev Il (k:ℕ) (s:J):Bool:=!T 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Jw:List J:=((a4 59992968695 [67645734912] Hs).filter (fun l=>d6 59992968695 [67645734912] l&&X 0xfffffffffffffffffffffffffffffffffffffff 2080 2145 10 l)).map (fun l=>⟨true,0,Nat.sub 2145 (U l),l⟩)
abbrev N8:List (ℕ×ℕ):=[(25087967232,8),(58902183936,8)]
abbrev Ht:List E:=V 59992968695 4635233683 N8 (B 4087)
abbrev Im (k:ℕ) (s:J):Bool:=!T 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Jx:List J:=((a4 59992968695 [1056964608,67645734912] Ht).filter (fun l=>d6 59992968695 [1056964608,67645734912] l&&X 0xfffffffffffffffffffffffffffffffffffffff 2080 2210 10 l)).map (fun l=>⟨true,0,Nat.sub 2210 (U l),l⟩)
abbrev N9:List (ℕ×ℕ):=[(25087968727,10),(58888031670,8),(39728449893,6),(620759397,6),(57797509173,7),(58902187392,8)]
abbrev Hu:List E:=V 59992968695 4635233683 N9 F
abbrev In (k:ℕ) (s:J):Bool:=!T 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Jy:List J:=((a4 59992968695 [16515072,1056964608,67645734912] Hu).filter (fun l=>d6 59992968695 [16515072,1056964608,67645734912] l&&X 0xfffffffffffffffffffffffffffffffffffffff 34905131040 37104011424 10 l)).map (fun l=>⟨true,0,Nat.sub 37104011424 (U l),l⟩)
abbrev X5:List (ℕ×ℕ):=[(183040,4),(2405,4)]
abbrev Vu:List E:=V 187245 35073 X5 F
abbrev aB (k:ℕ) (s:J):Bool:=!T 187245 35073 152172 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev eJ:List J:=((a4 187245 [] Vu).filter (X 0xffffffff 2080 2145 5)).map (fun l=>⟨true,0,Nat.sub 2145 (U l),l⟩)
abbrev X6:List (ℕ×ℕ):=[(117469639,7),(251659215,7),(45771,6),(234939264,6),(218157901,6),(251719695,6),(58254,6),(117440519,4)]
abbrev Vv:List E:=V 251720655 67142019 X6 F
abbrev aC (k:ℕ) (s:J):Bool:=!T 251720655 67142019 184578636 0xfffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev eK:List J:=((a4 251720655 [] Vv).filter (X 0xfffffffffffffff 142971416741920 160703223310433 8)).map (fun l=>⟨true,0,Nat.sub 160703223310433 (U l),l⟩)
abbrev O0:List (ℕ×ℕ):=[(3728256,7)]
abbrev Hv:List E:=V 801045487 67668355 O0 (B 3575)
abbrev Io (k:ℕ) (s:J):Bool:=!T 801045487 67668355 733377132 0xffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Jz:List J:=((a4 801045487 [] Hv).filter (fun l=>d6 801045487 [] l&&X 0xffffffffffffffffffffffffffffffffff 32 35 10 l)).map (fun l=>⟨true,0,Nat.sub 35 (U l),l⟩)
abbrev O1:List (ℕ×ℕ):=[(732871403,9),(3994575,8),(783998976,7),(255651840,7),(119275527,6),(11184768,6)]
abbrev Hw:List E:=V 801045487 67668355 O1 (B 4087)
abbrev Ip (k:ℕ) (s:J):Bool:=!T 801045487 67668355 733377132 0xffffffffffffffffffffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Ka:List J:=((a4 801045487 [8726282760] Hw).filter (fun l=>d6 801045487 [8726282760] l&&X 0xffffffffffffffffffffffffffffffffff 34905131040 39268006049 10 l)).map (fun l=>⟨true,0,Nat.sub 39268006049 (U l),l⟩)
abbrev O2:List (ℕ×ℕ):=[(738380544,7),(2928651,7)]
abbrev Hx:List E:=V 801045487 67668355 O2 (B 4091)
abbrev Iq (k:ℕ) (s:J):Bool:=!T 801045487 67668355 733377132 0xffffffffffffffffffffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev Kb:List J:=((a4 801045487 [16515072] Hx).filter (fun l=>d6 801045487 [16515072] l&&X 0xffffffffffffffffffffffffffffffffff 2080 2275 10 l)).map (fun l=>⟨true,0,Nat.sub 2275 (U l),l⟩)
abbrev O3:List (ℕ×ℕ):=[(251720655,9),(732871403,9),(620759397,6),(738380544,6),(174762,6)]
abbrev Hy:List E:=V 801045487 67668355 O3 F
abbrev Ir (k:ℕ) (s:J):Bool:=!T 801045487 67668355 733377132 0xffffffffffffffffffffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev Kc:List J:=((a4 801045487 [258048,16515072] Hy).filter (fun l=>d6 801045487 [258048,16515072] l&&X 0xffffffffffffffffffffffffffffffffff 545392672 613566561 10 l)).map (fun l=>⟨true,0,Nat.sub 613566561 (U l),l⟩)
abbrev X7:List (ℕ×ℕ):=[]
abbrev Vw:List E:=V 55834787892 4294967312 X7 (B 3039)
abbrev aD (k:ℕ) (s:J):Bool:=!T 55834787892 4294967312 51539820580 0x3fff 0 s.nb k s.ls s.pz s.ws
abbrev eL:List J:=((a4 55834787892 [] Vw).filter (X 0x3fff 0 0 5)).map (fun l=>⟨true,0,Nat.sub 0 (U l),l⟩)
abbrev X8:List (ℕ×ℕ):=[(30064885788,7),(55834787892,6)]
abbrev Vx:List E:=V 64424755260 4295000080 X8 (B 3039)
abbrev aE (k:ℕ) (s:J):Bool:=!T 64424755260 4295000080 60129755180 0x7ffffff 2080 s.nb k s.ls s.pz s.ws
abbrev eM:List J:=((a4 64424755260 [] Vx).filter (X 0x7ffffff 2080 2209 8)).map (fun l=>⟨true,0,Nat.sub 2209 (U l),l⟩)
abbrev X9:List (ℕ×ℕ):=[(1365,4)]
abbrev Vy:List E:=V 352322901 335545617 X9 (B 4094)
abbrev aF (k:ℕ) (s:J):Bool:=!T 352322901 335545617 16777284 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev eN:List J:=((a4 352322901 [] Vy).filter (X 0x3ffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev Y0:List (ℕ×ℕ):=[(357826581,6),(374865942,6)]
abbrev Vz:List E:=V 391905303 340262931 Y0 (B 3055)
abbrev aG (k:ℕ) (s:J):Bool:=!T 391905303 340262931 51642372 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev eO:List J:=((a4 391905303 [] Vz).filter (X 0x7ffffffff 2080 2210 8)).map (fun l=>⟨true,0,Nat.sub 2210 (U l),l⟩)
abbrev Y1:List (ℕ×ℕ):=[(647498112,6),(119275968,6)]
abbrev Wa:List E:=V 664537536 67635584 Y1 (B 3959)
abbrev aH (k:ℕ) (s:J):Bool:=!T 664537536 67635584 596901952 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev eP:List J:=((a4 664537536 [] Wa).filter (X 0x7ffffffff 2080 2145 7)).map (fun l=>⟨true,0,Nat.sub 2145 (U l),l⟩)
abbrev Y2:List (ℕ×ℕ):=[(822086769,6),(352322901,5)]
abbrev Wb:List E:=V 889195893 335547665 Y2 (B 3071)
abbrev aI (k:ℕ) (s:J):Bool:=!T 889195893 335547665 553648228 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev eQ:List J:=((a4 889195893 [] Wb).filter (X 0x7ffffffff 2080 2209 7)).map (fun l=>⟨true,0,Nat.sub 2209 (U l),l⟩)
abbrev Y3:List (ℕ×ℕ):=[(889195893,8),(822287473,7),(352407573,5),(203889,5),(87381,5)]
abbrev Wc:List E:=V 889412981 335547665 Y3 (B 3071)
abbrev aJ (k:ℕ) (s:J):Bool:=!T 889412981 335547665 553865316 0x7fffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev eR:List J:=((a4 889412981 [] Wc).filter (X 0x7fffffffffffffff 545392672 596523104 8)).map (fun l=>⟨true,0,Nat.sub 596523104 (U l),l⟩)
abbrev Y4:List (ℕ×ℕ):=[(58254,7),(45771,7),(54093,6)]
abbrev Wd:List E:=V 62415 33155 Y4 (B 4091)
abbrev aK (k:ℕ) (s:J):Bool:=!T 62415 33155 29260 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev eS:List J:=((a4 62415 [] Wd).filter (X 0x7ffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (U l),l⟩)
abbrev Y5:List (ℕ×ℕ):=[(58254,7),(45771,7),(54093,6)]
abbrev We:List E:=V 62415 33155 Y5 (B 3583)
abbrev aL (k:ℕ) (s:J):Bool:=!T 62415 33155 29260 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev eT:List J:=((a4 62415 [] We).filter (X 0x7ffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (U l),l⟩)
abbrev Y6:List (ℕ×ℕ):=[(369098774,4)]
abbrev Wf:List E:=V 369100182 335545746 Y6 (B 4094)
abbrev aM (k:ℕ) (s:J):Bool:=!T 369100182 335545746 33554436 0x3fff 32 s.nb k s.ls s.pz s.ws
abbrev eU:List J:=((a4 369100182 [] Wf).filter (X 0x3fff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev Y7:List (ℕ×ℕ):=[(6543114246,4)]
abbrev Wg:List E:=V 15267266574 4362076162 Y7 (B 3966)
abbrev aN (k:ℕ) (s:J):Bool:=!T 15267266574 4362076162 10905190412 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev eV:List J:=((a4 15267266574 [] Wg).filter (X 0x3ffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (U l),l⟩)
abbrev Y8:List (ℕ×ℕ):=[(41886157248,8),(664537536,8),(23997186048,7),(40812153216,6),(374867328,6),(7635468288,6),(647498112,6),(119275968,6),(7518028224,6)]
abbrev Wh:List E:=V 59992968640 4635233664 Y8 (B 3959)
abbrev aO (k:ℕ) (s:J):Bool:=!T 59992968640 4635233664 55357734976 0x7ffffffffffffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev eW:List J:=((a4 59992968640 [] Wh).filter (X 0x7ffffffffffffffffffffffff 9150170671482912 10293942005414050 10)).map (fun l=>⟨true,0,Nat.sub 10293942005414050 (U l),l⟩)
abbrev Y9:List (ℕ×ℕ):=[(352321557,4)]
abbrev Wi:List E:=V 22900899861 4630511633 Y9 (B 3055)
abbrev aP (k:ℕ) (s:J):Bool:=!T 22900899861 4630511633 18270388228 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev eX:List J:=((a4 22900899861 [] Wi).filter (X 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (U l),l⟩)
abbrev Z0:List (ℕ×ℕ):=[]
abbrev Wj:List E:=V 637689894 67108866 Z0 (B 3966)
abbrev aQ (k:ℕ) (s:J):Bool:=!T 637689894 67108866 570581028 0x3fff 0 s.nb k s.ls s.pz s.ws
abbrev eY:List J:=((a4 637689894 [] Wj).filter (X 0x3fff 0 0 5)).map (fun l=>⟨true,0,Nat.sub 0 (U l),l⟩)
abbrev Z1:List (ℕ×ℕ):=[(234939278,8),(62415,8),(117440967,7),(184595136,6),(234939264,6),(29127,6),(58254,6),(234881934,6),(45771,6)]
abbrev Wk:List E:=V 251720655 67142019 Z1 (B 3965)
abbrev aR (k:ℕ) (s:J):Bool:=!T 251720655 67142019 184578636 0xfffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev eZ:List J:=((a4 251720655 [] Wk).filter (X 0xfffffffffffffff 9150170671482912 10007999171930209 9)).map (fun l=>⟨true,0,Nat.sub 10007999171930209 (U l),l⟩)
abbrev Z2:List (ℕ×ℕ):=[(117440967,7),(587204835,6),(637536678,6)]
abbrev Wl:List E:=V 654313959 67111299 Z2 (B 3966)
abbrev aS (k:ℕ) (s:J):Bool:=!T 654313959 67111299 587202660 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev fA:List J:=((a4 654313959 [] Wl).filter (X 0xfffffffff 133152 141473 8)).map (fun l=>⟨true,0,Nat.sub 141473 (U l),l⟩)
abbrev Z3:List (ℕ×ℕ):=[(25087967232,8),(7518027783,6),(119275527,6),(22554083349,6)]
abbrev Wm:List E:=V 25087967255 4635230227 Z3 (B 4023)
abbrev aT (k:ℕ) (s:J):Bool:=!T 25087967255 4635230227 20452737028 0xffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev fB:List J:=((a4 25087967255 [] Wm).filter (X 0xffffffffffffffff 8521760 9320673 9)).map (fun l=>⟨true,0,Nat.sub 9320673 (U l),l⟩)
abbrev Z4:List (ℕ×ℕ):=[(23991418902,7)]
abbrev Wn:List E:=V 23991420310 4630513042 Z4 (B 4094)
abbrev aU (k:ℕ) (s:J):Bool:=!T 23991420310 4630513042 19360907268 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev fC:List J:=((a4 23991420310 [] Wn).filter (X 0xffffffff 32 32 7)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev Z5:List (ℕ×ℕ):=[(25087967232,8)]
abbrev Wo:List E:=V 25087968704 4635231616 Z5 (B 4087)
abbrev aV (k:ℕ) (s:J):Bool:=!T 25087968704 4635231616 20452737088 0xffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev fD:List J:=((a4 25087968704 [] Wo).filter (X 0xffffffffffffffff 32 32 8)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev Z6:List (ℕ×ℕ):=[(391905303,7),(6656025,6),(255651840,7),(477216768,6),(443129856,6),(374956032,6),(2928651,6)]
abbrev Wp:List E:=V 528347167 340295699 Z6 (B 4087)
abbrev aW (k:ℕ) (s:J):Bool:=!T 528347167 340295699 188051468 0xffffffffffffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev fE:List J:=((a4 528347167 [] Wp).filter (X 0xffffffffffffffffffffffff 2233928386592 2443359168738 9)).map (fun l=>⟨true,0,Nat.sub 2443359168738 (U l),l⟩)
abbrev Z7:List (ℕ×ℕ):=[(56706993460,8)]
abbrev Wq:List E:=V 56707206452 4630514960 Z7 (B 4093)
abbrev aX (k:ℕ) (s:J):Bool:=!T 56707206452 4630514960 52076691492 0xffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev fF:List J:=((a4 56707206452 [] Wq).filter (X 0xffffffffffffff 32 32 8)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev Z8:List (ℕ×ℕ):=[(23622321558,5),(15032386446,5)]
abbrev Wr:List E:=V 32212256670 4294968722 Z8 F
abbrev aY (k:ℕ) (s:J):Bool:=!T 32212256670 4294968722 27917287948 0xfffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev fG:List J:=((a4 32212256670 [] Wr).filter (X 0xfffffffff 2080 2080 5)).map (fun l=>⟨true,0,Nat.sub 2080 (U l),l⟩)
abbrev Z9:List (ℕ×ℕ):=[(374956032,5)]
abbrev Ws:List E:=V 374957440 340264320 Z9 (B 4091)
abbrev aZ (k:ℕ) (s:J):Bool:=!T 374957440 340264320 34693120 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev fH:List J:=((a4 374957440 [] Ws).filter (X 0x7ffffffff 32 32 5)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev Aa:List (ℕ×ℕ):=[(385971671,8),(23991509014,7),(25082033600,7),(22900985877,7),(22548665685,7),(117469639,7),(7516221895,7),(352408917,6),(369190294,6)]
abbrev Wt:List E:=V 25082033623 4630513043 Aa (B 4091)
abbrev bA (k:ℕ) (s:J):Bool:=!T 25082033623 4630513043 20451520580 0x7ffffffffffffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev fI:List J:=((a4 25082033623 [] Wt).filter (X 0x7ffffffffffffffffffffffff 9150170671482912 10007929361672353 9)).map (fun l=>⟨true,0,Nat.sub 10007929361672353 (U l),l⟩)
abbrev O4:List (ℕ×ℕ):=[(25082033623,10)]
abbrev Hz:List E:=V 25088062935 4635231635 O4 (B 4091)
abbrev Is (k:ℕ) (s:J):Bool:=!T 25088062935 4635231635 20452831300 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Kd:List J:=((a4 25088062935 [] Hz).filter (fun l=>d6 25088062935 [] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev O5:List (ℕ×ℕ):=[(25087968727,10)]
abbrev Ia:List E:=V 25088062935 4635231635 O5 F
abbrev It (k:ℕ) (s:J):Bool:=!T 25088062935 4635231635 20452831300 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ke:List J:=((a4 25088062935 [258048] Ia).filter (fun l=>d6 25088062935 [258048] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨true,0,Nat.sub 32 (U l),l⟩)
abbrev P0:List (ℕ×ℕ):=[(68719218687,13)]
abbrev Li:List E:=V 68719476735 4635266451 P0 (B 2015)
abbrev P1:List (ℕ×ℕ):=[(1023660093,9),(1040441406,9),(255651855,10),(1005567739,11),(58902187392,9),(58888249398,9),(57811402805,9),(664537575,9)]
abbrev Lj:List E:=V 68719476735 4635266451 P1 (B 2031)
abbrev P2:List (ℕ×ℕ):=[(67628687360,11)]
abbrev Lk:List E:=V 68719476735 4635266451 P2 (B 2039)
abbrev P3:List (ℕ×ℕ):=[(178923,9)]
abbrev Ll:List E:=V 68719476735 4635266451 P3 (B 2043)
abbrev P4:List (ℕ×ℕ):=[(56706993460,8),(56720624896,8),(11451115,9),(664537575,9),(41886157287,9),(1040445374,10),(49404373888,9)]
abbrev Lm:List E:=V 68719476735 4635266451 P4 (B 2045)
abbrev P5:List (ℕ×ℕ):=[(755161965,10)]
abbrev Ln:List E:=V 68719476735 4635266451 P5 (B 2046)
abbrev P6:List (ℕ×ℕ):=[(1056698240,10),(1040445374,10),(1023663997,10),(1005567739,11),(59992968695,11),(801045487,11),(65514495869,11)]
abbrev E5:List E:=V 68719476735 4635266451 P6 (B 2047)
abbrev k3:List J:=g3 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 12 ⟨true,0,Nat.sub 2373548914915 (U E5),E5⟩
abbrev P7:List (ℕ×ℕ):=[(64424755260,9)]
abbrev Lo:List E:=V 68719476735 4635266451 P7 (B 3039)
abbrev P8:List (ℕ×ℕ):=[(391905303,9)]
abbrev Lp:List E:=V 68719476735 4635266451 P8 (B 3055)
abbrev P9:List (ℕ×ℕ):=[(511303680,8),(64440241920,8),(1005567739,11),(391905303,8)]
abbrev Lq:List E:=V 68719476735 4635266451 P9 (B 3063)
abbrev Q0:List (ℕ×ℕ):=[(7456512,7),(436314138,7),(889412981,9)]
abbrev Lr:List E:=V 68719476735 4635266451 Q0 (B 3067)
abbrev Q1:List (ℕ×ℕ):=[(30072227584,8),(855641331,8),(237177,8),(56720624896,8),(1056698240,10)]
abbrev Ls:List E:=V 68719476735 4635266451 Q1 (B 3069)
abbrev Q2:List (ℕ×ℕ):=[(22548579669,7),(23991418902,7),(486658077,8),(855641331,8)]
abbrev Lt:List E:=V 68719476735 4635266451 Q2 (B 3070)
abbrev Q3:List (ℕ×ℕ):=[(503439390,8),(855641331,8),(486658077,8),(237177,8),(64440487680,9),(25087967255,9),(56922213749,9)]
abbrev Lu:List E:=V 68719476735 4635266451 Q3 (B 3071)
abbrev Q4:List (ℕ×ℕ):=[(16110120975,10)]
abbrev Lv:List E:=V 68719476735 4635266451 Q4 (B 3551)
abbrev Q5:List (ℕ×ℕ):=[(255651855,10)]
abbrev Lw:List E:=V 68719476735 4635266451 Q5 (B 3567)
abbrev Q6:List (ℕ×ℕ):=[(2928651,7),(14913024,7),(32723435520,8)]
abbrev Lx:List E:=V 68719476735 4635266451 Q6 (B 3575)
abbrev Q7:List (ℕ×ℕ):=[(62415,9)]
abbrev Ly:List E:=V 68719476735 4635266451 Q7 (B 3579)
abbrev Q8:List (ℕ×ℕ):=[(62415,9)]
abbrev Lz:List E:=V 68719476735 4635266451 Q8 (B 3581)
abbrev Q9:List (ℕ×ℕ):=[(755161965,10)]
abbrev Ma:List E:=V 68719476735 4635266451 Q9 (B 3582)
abbrev R0:List (ℕ×ℕ):=[(62415,9)]
abbrev Mb:List E:=V 68719476735 4635266451 R0 (B 3583)
abbrev R1:List (ℕ×ℕ):=[(16110120975,10)]
abbrev Mc:List E:=V 68719476735 4635266451 R1 (B 3807)
abbrev R2:List (ℕ×ℕ):=[(255651855,10)]
abbrev Md:List E:=V 68719476735 4635266451 R2 (B 3823)
abbrev R3:List (ℕ×ℕ):=[(255651855,10)]
abbrev Me:List E:=V 68719476735 4635266451 R3 (B 3831)
abbrev R4:List (ℕ×ℕ):=[(255651855,10)]
abbrev Mf:List E:=V 68719476735 4635266451 R4 (B 3835)
abbrev R5:List (ℕ×ℕ):=[(7516193223,7),(117440967,7),(56720624896,8),(30064887580,8)]
abbrev Mg:List E:=V 68719476735 4635266451 R5 (B 3837)
abbrev R6:List (ℕ×ℕ):=[(755161965,10)]
abbrev Mh:List E:=V 68719476735 4635266451 R6 (B 3838)
abbrev R7:List (ℕ×ℕ):=[(255651855,10)]
abbrev Mi:List E:=V 68719476735 4635266451 R7 (B 3839)
abbrev R8:List (ℕ×ℕ):=[(16110120975,10)]
abbrev Mj:List E:=V 68719476735 4635266451 R8 (B 3935)
abbrev R9:List (ℕ×ℕ):=[(255651855,10)]
abbrev Mk:List E:=V 68719476735 4635266451 R9 (B 3951)
abbrev S0:List (ℕ×ℕ):=[(59992968640,11)]
abbrev Ml:List E:=V 68719476735 4635266451 S0 (B 3959)
abbrev S1:List (ℕ×ℕ):=[(62415,9)]
abbrev Mm:List E:=V 68719476735 4635266451 S1 (B 3963)
abbrev S2:List (ℕ×ℕ):=[(251720655,10)]
abbrev Mn:List E:=V 68719476735 4635266451 S2 (B 3965)
abbrev S3:List (ℕ×ℕ):=[(654313959,9)]
abbrev Mo:List E:=V 68719476735 4635266451 S3 (B 3966)
abbrev S4:List (ℕ×ℕ):=[(178923,8),(62415,8),(41886157287,9),(25087967255,9),(49392315310,9),(784001920,9),(664537575,9)]
abbrev Mp:List E:=V 68719476735 4635266451 S4 (B 3967)
abbrev S5:List (ℕ×ℕ):=[(16110120975,10)]
abbrev Mq:List E:=V 68719476735 4635266451 S5 (B 3999)
abbrev S6:List (ℕ×ℕ):=[(255651855,10)]
abbrev Mr:List E:=V 68719476735 4635266451 S6 (B 4015)
abbrev S7:List (ℕ×ℕ):=[(25087967255,10)]
abbrev Ms:List E:=V 68719476735 4635266451 S7 (B 4023)
abbrev S8:List (ℕ×ℕ):=[(755161965,10)]
abbrev Mt:List E:=V 68719476735 4635266451 S8 (B 4027)
abbrev S9:List (ℕ×ℕ):=[(755161965,10)]
abbrev Mu:List E:=V 68719476735 4635266451 S9 (B 4029)
abbrev T0:List (ℕ×ℕ):=[(755161965,10)]
abbrev Mv:List E:=V 68719476735 4635266451 T0 (B 4030)
abbrev T1:List (ℕ×ℕ):=[(755161965,10)]
abbrev Mw:List E:=V 68719476735 4635266451 T1 (B 4031)
abbrev T2:List (ℕ×ℕ):=[(16110120975,10)]
abbrev Mx:List E:=V 68719476735 4635266451 T2 (B 4063)
abbrev T3:List (ℕ×ℕ):=[(255651855,10)]
abbrev My:List E:=V 68719476735 4635266451 T3 (B 4079)
abbrev T4:List (ℕ×ℕ):=[(1056698240,10),(1005567739,11),(50478382063,11),(65514495869,11),(25087967255,9),(32723558400,9),(23997187456,8),(25087968704,9),(528347167,10)]
abbrev E6:List E:=V 68719476735 4635266451 T4 (B 4087)
abbrev B1:List J:=g3 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 12 ⟨true,0,Nat.sub 10012535747651747 (U E6),E6⟩
abbrev T5:List (ℕ×ℕ):=[(62415,9)]
abbrev Mz:List E:=V 68719476735 4635266451 T5 (B 4091)
abbrev T6:List (ℕ×ℕ):=[(16106189775,9),(15036113792,8),(956538489,9),(56720624896,8),(56707206452,9),(1056698240,10),(41886157287,9),(664537575,9)]
abbrev Na:List E:=V 68719476735 4635266451 T6 (B 4093)
abbrev T7:List (ℕ×ℕ):=[(755161965,10)]
abbrev Nb:List E:=V 68719476735 4635266451 T7 (B 4094)
abbrev T8:List (ℕ×ℕ):=[(25087967255,9),(31138633565,9),(32723558400,9),(16106189775,9),(251720655,9),(1005567739,11),(31625170973,9),(32715694110,9),(1056698240,10),(25088062935,11)]
abbrev E7:List E:=V 68719476735 4635266451 T8 (B 4095)
abbrev k4:List J:=g3 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 12 ⟨true,0,Nat.sub 622502014203611428 (U E7),E7⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uB:Y 2405 2305 100 0x1ff 0 0 3 Dk=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uC:Y 117440967 67109251 50331716 0xfffff 32 33 5 A0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uD:Y 455 387 68 0xff 0 0 3 Dl=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uE:Y 29127 387 28740 0xfffff 32 32 4 Dm=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uF:Y 251659215 67109251 184549964 0x7ffffffff 2080 2144 6 Dn=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uG:Y 620759397 67111169 553648228 0xfffff 32 34 6 Do=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mT:Y 754977645 67111169 687866476 0xffffffff 32 31 6 Bj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mU:Y 59992965175 4635230227 55357734948 0xffffffffffffffffffffffff 8521760 9054370 9 Bk=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mV:Y 596379875 526467 595853408 0x7ffffffff 32 33 6 Bl=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mW:Y 869216307 273154067 596062240 0xfffffffffffffff 0 0 6 Bm=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mX:Y 869216307 273154067 596062240 0xfffffffffffffff 0 0 6 Bn=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mY:Y 55629843699 273157267 55356686432 0x7ffffffffffffffffffffffff 545392672 579479714 9 Bo=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mZ:Y 45771 32899 12872 0xfffff 32 33 5 Bp=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nA:Y 664537575 67635587 596901988 0x7fffffffffffffff 133152 141409 8 Bq=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nB:Y 57797512565 4630514961 53166997604 0xffffffffffffffff 133152 141409 8 Br=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nC:Y 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 545392672 579479649 11 Bs=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nD:Y 68719218687 4635233683 64083985004 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 12 Bt=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nE:Y 29127 387 28740 0xfffff 32 33 5 Bu=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nF:Y 721423083 2179 721420904 0xffffffff 32 32 6 Bv=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nG:Y 54093 33025 21068 0x3ffff 0 0 5 Bw=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nH:Y 755159085 67141633 688017452 0x7ffffff 32 32 6 Bx=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nI:Y 3993615 557059 3436556 0xffffffff 32 32 6 By=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nJ:Y 528347136 340295680 188051456 0x3ffffffffffff 133152 137313 8 Bz=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nK:Y 170601 34817 135784 0x3ffff 0 0 7 Ca=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nL:Y 620759397 67111169 553648228 0xfffff 32 35 7 Cb=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nM:Y 187245 35073 152172 0xffffffff 133152 141344 6 Cc=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un:Y 755161965 67143937 688018028 0x7fffffffffffff 32 33 9 T9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uo:Y 755161965 67143937 688018028 0x7fffffffffffff 32 33 9 U0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Up:Y 755161965 67143937 688018028 0x7fffffffffffff 34905131040 38177482914 9 U1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nN:Y 1835463 524675 1310788 0xfffff 32 33 5 Cd=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nO:Y 3994575 557443 3437132 0xfffffffffffffff 34905131040 37086701729 8 Ce=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nP:Y 3993615 557059 3436556 0xffffffff 32 31 5 Cf=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nQ:Y 460175040 273187968 186987072 0xfffffffffffffff 133152 133282 6 Cg=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nR:Y 1005567680 273190016 732377664 0x7ffffffffffffffffffffff 34905131040 37086701729 8 Ch=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nS:Y 771754926 67111298 704643628 0x7ffffffff 32 32 5 Ci=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nT:Y 596523235 526467 595996768 0x3ffffffffffff 2080 2144 6 Cj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nU:Y 732871403 559235 732312168 0xfffffffffffffffffffff 34905131040 38160443553 8 Ck=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nV:Y 855641331 268438675 587202656 0x7ffffffff 32 32 5 Cl=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nW:Y 869010675 273157267 595853408 0x7fffffffffffffff 2080 2144 7 Cm=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nX:Y 128991 34195 94796 0xffffffffffffff 545392672 579221729 7 Cn=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nY:Y 13581555 4721811 8859744 0xffffffffffffffff 133152 137248 6 Co=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nZ:Y 15711995 4754579 10957416 0x7ffffffffffffffffffffffff 8521760 9054304 8 Cp=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oA:Y 869010675 273157267 595853408 0x7fffffffffffffff 2080 2080 6 Cq=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oB:Y 869219571 273157267 596062304 0x7ffffffffffffffffffffffff 2233928386592 2443342129249 8 Cr=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pf:Y 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 2080 2145 10 M9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pg:Y 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 2080 2145 10 N0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ph:Y 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 142971416741920 160842843297889 10 N1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pi:Y 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 37479099070394009632 42163986454192461921 10 N2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wu:Y 52613352561 3089 52613349472 0xfffff 32 33 5 U6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wv:Y 57797509173 4630511633 53166997540 0x7ffffffff 32 33 7 U7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ww:Y 58888031670 4630515090 54257516580 0x7fffffffffffffff 32 32 8 U8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wx:Y 57797726261 4630511633 53167214628 0x7fffffffffffff 32 32 8 U9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wy:Y 57811402805 4634705937 53176696868 0xfffffffffffffff 32 32 8 V0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wz:Y 117440967 67109251 50331716 0xfffff 32 34 6 V1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xa:Y 251659215 67109251 184549964 0x7ffffffff 32 32 7 V2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xb:Y 67628687360 4635262976 62993424384 0xfffffffffffffffffffff 34905131040 38177487009 10 V3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xc:Y 30064885788 4295000080 25769885708 0x3ffff 0 0 6 V4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xd:Y 178923 34947 143976 0x7ffffffff 2080 2145 8 V5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xe:Y 637536678 67111298 570425380 0xfffff 32 33 5 V6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xf:Y 56706993460 4630514960 52076478500 0x7ffffffff 32 33 7 V7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xg:Y 771754926 67111298 704643628 0x7ffffffff 2080 2144 6 V8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xh:Y 664537575 67635587 596901988 0x7fffffffffffffff 545392672 579479713 8 V9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xi:Y 3994575 557443 3437132 0xfffffffffffffff 8521760 8788065 7 W0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xj:Y 937168320 340266368 596901952 0xffffffffffffff 32 32 6 W1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pj:Y 1040445374 335580562 704864812 0x7ffffffffffffffffffffffff 32 32 9 N3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pk:Y 1040445374 335580562 704864812 0x7ffffffffffffffffffffffff 32 32 9 N4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pl:Y 1040445374 335580562 704864812 0x7ffffffffffffffffffffffff 9150170671482912 10008000228890851 9 N5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xk:Y 234939278 67142018 167797260 0x7ffffffff 133152 141409 7 W2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xl:Y 771943342 67144066 704799276 0xfffffffffffffff 8521760 9054368 8 W3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xm:Y 889195893 335547665 553648228 0x7ffffffff 32 32 6 W4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xn:Y 889412981 335547665 553865316 0x7fffffffffffffff 8521760 9050272 7 W5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xo:Y 1023663997 335580433 688083564 0xffffffffffffffffffffffff 545392672 596523233 9 W6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xp:Y 7635468295 4362600451 3272867844 0x7ffffffff 545392672 579479584 6 W7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xq:Y 352322901 335545617 16777284 0x3ffff 32 32 4 W8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xr:Y 23997186070 4635230226 19361955844 0x7ffffffff 545392672 579475488 6 W9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xs:Y 25087967255 4635230227 20452737028 0xffffffffffffffff 9150170671482912 9722056338184289 8 X0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xt:Y 385877463 335545747 50331716 0xffffffff 2080 2144 6 X1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xu:Y 385971671 335545747 50425924 0xffffffffffffffff 8521760 9054240 7 X2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xv:Y 25087968727 4635231635 20452737092 0x7ffffffffffffffffffffffff 34905131040 38177220704 9 X3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xw:Y 58888031670 4630515090 54257516580 0x7fffffffffffffff 133152 137248 7 X4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pm:Y 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 2080 2273 10 N6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pn:Y 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 2080 2145 10 N7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Po:Y 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 2080 2210 10 N8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pp:Y 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 34905131040 37104011424 10 N9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xx:Y 187245 35073 152172 0xffffffff 2080 2145 5 X5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xy:Y 251720655 67142019 184578636 0xfffffffffffffff 142971416741920 160703223310433 8 X6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pq:Y 801045487 67668355 733377132 0xffffffffffffffffffffffffffffffffff 32 35 10 O0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pr:Y 801045487 67668355 733377132 0xffffffffffffffffffffffffffffffffff 34905131040 39268006049 10 O1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ps:Y 801045487 67668355 733377132 0xffffffffffffffffffffffffffffffffff 2080 2275 10 O2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pt:Y 801045487 67668355 733377132 0xffffffffffffffffffffffffffffffffff 545392672 613566561 10 O3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xz:Y 55834787892 4294967312 51539820580 0x3fff 0 0 5 X7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ya:Y 64424755260 4295000080 60129755180 0x7ffffff 2080 2209 8 X8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yb:Y 352322901 335545617 16777284 0x3ffff 32 33 5 X9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yc:Y 391905303 340262931 51642372 0x7ffffffff 2080 2210 8 Y0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yd:Y 664537536 67635584 596901952 0x7ffffffff 2080 2145 7 Y1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ye:Y 889195893 335547665 553648228 0x7ffffffff 2080 2209 7 Y2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yf:Y 889412981 335547665 553865316 0x7fffffffffffffff 545392672 596523104 8 Y3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yg:Y 62415 33155 29260 0x7ffffffff 133152 141409 8 Y4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yh:Y 62415 33155 29260 0x7ffffffff 133152 141409 8 Y5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yi:Y 369100182 335545746 33554436 0x3fff 32 33 5 Y6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yj:Y 15267266574 4362076162 10905190412 0x3ffff 32 33 5 Y7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yk:Y 59992968640 4635233664 55357734976 0x7ffffffffffffffffffffffff 9150170671482912 10293942005414050 10 Y8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yl:Y 22900899861 4630511633 18270388228 0xfffff 32 34 6 Y9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ym:Y 637689894 67108866 570581028 0x3fff 0 0 5 Z0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yn:Y 251720655 67142019 184578636 0xfffffffffffffff 9150170671482912 10007999171930209 9 Z1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yo:Y 654313959 67111299 587202660 0xfffffffff 133152 141473 8 Z2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yp:Y 25087967255 4635230227 20452737028 0xffffffffffffffff 8521760 9320673 9 Z3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yq:Y 23991420310 4630513042 19360907268 0xffffffff 32 32 7 Z4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yr:Y 25087968704 4635231616 20452737088 0xffffffffffffffff 32 32 8 Z5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ys:Y 528347167 340295699 188051468 0xffffffffffffffffffffffff 2233928386592 2443359168738 9 Z6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yt:Y 56707206452 4630514960 52076691492 0xffffffffffffff 32 32 8 Z7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yu:Y 32212256670 4294968722 27917287948 0xfffffffff 2080 2080 5 Z8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yv:Y 374957440 340264320 34693120 0x7ffffffff 32 32 5 Z9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yw:Y 25082033623 4630513043 20451520580 0x7ffffffffffffffffffffffff 9150170671482912 10007929361672353 9 Aa=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pu:Y 25088062935 4635231635 20452831300 0x7fffffffffffffffffffffffffffffffffff 32 32 10 O4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pv:Y 25088062935 4635231635 20452831300 0x7fffffffffffffffffffffffffffffffffff 32 32 10 O5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nh:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 P0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ni:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 160842843306276 13 P1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nj:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nk:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nl:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2512095693157 13 P4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nm:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 P5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nn:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2373548914915 13 P6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma No:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Np:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nq:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9840997 13 P9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nr:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 149926 13 Q0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ns:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 597055845 13 Q1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nt:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9853350 13 Q2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nu:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2513169701221 13 Q3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nv:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 Q4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nw:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 Q5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nx:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 154022 13 Q6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ny:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Q7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nz:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Q8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oa:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 Q9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ob:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oc:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 R1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Od:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 R2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oe:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 R3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Of:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 R4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Og:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9853350 13 R5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oh:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 R6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oi:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 R7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oj:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 R8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ok:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 R9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ol:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 S0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Om:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 S1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma On:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 S2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oo:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 S3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Op:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2513169434981 13 S4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oq:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 S5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Os:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 S6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ot:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 S7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ou:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 S8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ov:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 S9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ow:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 T0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ox:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 T1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oy:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 T2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oz:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 T3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pa:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 10012535747651747 13 T4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pb:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 T5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pc:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 160841770355044 13 T6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pd:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 T7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pe:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 622502014203611428 13 T8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4:(((N [(11,26),(5,24),(2,6)] 83886405 2405 F F&&N [(8,2),(14,27),(2,26),(8,25),(2,13),(8,7),(7,1),(2,9),(1,12),(2,6),(1,0),(0,3)] 234881934 29127 F F)&&(N [(25,26),(26,24),(25,9),(25,7),(27,35),(26,8),(25,6),(24,34),(1,2),(9,32),(8,31),(7,29),(6,28),(3,23),(2,22),(1,20),(0,19)] 58902183936 251659215 F F&&N [(25,26),(26,24),(25,9),(25,7),(27,35),(26,8),(25,6),(24,34),(9,32),(8,31),(7,29),(6,28),(3,5),(1,0),(0,4)] 58888028214 251659215 F F))&&((N [(3,2),(3,0),(3,5),(2,35),(0,34),(5,32),(3,30),(0,27),(5,26),(3,24),(2,29),(0,23),(5,22),(3,20),(2,18),(5,9),(3,8),(3,4),(2,6),(0,11)] 56922210357 754977645 (B 4063) (B 4094)&&N [(3,2),(2,35),(0,32),(3,31),(5,30),(0,27),(5,24),(3,26),(2,29),(0,23),(5,20),(3,19),(2,18),(5,9),(3,1),(2,6),(1,8),(0,11)] 41886154791 754977645 (B 4063) (B 4094))&&(((B 2015)).all (fun a=>((B 4063)).contains a)&&((B 2015)).all (fun a=>((B 4063)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q5:(((N [(14,29),(13,25),(12,24),(8,11),(2,5)] 587204835 29127 F F&&N [(29,35),(25,31),(24,30)] 37590141155 596379875 (B 4063) (B 4079))&&(N [(17,35),(16,34),(13,31),(12,30)] 55629840435 869216307 (B 2047) (B 2047)&&N [(29,17),(29,24),(5,0),(23,18),(24,12),(23,25),(18,13),(17,35),(0,34),(13,31),(12,30),(5,28),(1,22),(0,16),(5,11),(4,10),(1,7),(0,6)] 55629843648 869216307 (B 2015) (B 2031)))&&((N [(29,35),(25,34),(24,30),(19,22),(7,10),(1,4)] 52626197617 596379875 (B 4063) (B 4079)&&N [(29,25),(29,23),(24,19),(25,35),(24,18),(23,34),(19,30),(18,28),(7,10),(1,4)] 53435436145 596379875 (B 4063) (B 4079))&&(((B 2015)).all (fun a=>((B 4063)).contains a)&&((B 2015)).all (fun a=>((B 2047)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l6:(((((B 2015)).all (fun a=>((B 4063)).contains a)&&((B 2015)).all (fun a=>((B 4063)).contains a))&&(N [(25,2),(0,5),(0,24),(5,26),(2,29),(0,20),(5,19),(2,18),(5,1),(2,6),(1,8),(0,11)] 119275527 620759397 (B 4079) (B 4094)&&N [(0,5),(5,2),(2,15),(0,13),(5,12),(5,3),(3,6),(2,1),(1,11),(0,8)] 45067 2405 F F))&&((N [(6,9),(9,29),(7,26),(6,24),(9,0),(9,11),(7,1),(7,8),(6,3),(3,12),(3,5),(1,13),(1,2),(0,15)] 620759397 45771 F F&&N [(29,35),(26,32),(25,31),(24,30)] 41886157287 664537575 (B 4063) (B 4079))&&(N [(25,26),(29,35),(26,34),(25,32),(24,30),(19,22),(7,10),(1,4)] 56922213749 664537575 (B 4063) (B 4079)&&N [(26,24),(24,9),(24,7),(27,35),(26,8),(25,34),(24,6),(9,32),(8,30),(7,29),(6,28),(3,5),(1,4)] 57797509173 251659215 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q6:(((N [(6,9),(9,35),(7,32),(6,30),(9,0),(9,11),(7,1),(7,8),(6,3),(3,12),(3,5),(1,13),(1,2),(0,15)] 39728449893 45771 F F&&((B 2015)).all (fun a=>((B 4063)).contains a))&&(((B 2015)).all (fun a=>((B 4063)).contains a)&&N [(14,29),(13,25),(12,24),(8,11),(2,5)] 587204835 29127 (B 4094) (B 4094)))&&((N [(28,7),(7,26),(26,11),(11,6),(11,9),(11,1),(9,5),(7,0),(6,3),(5,25),(3,29),(1,24),(0,27),(11,22),(9,20),(7,19),(6,18),(5,16),(3,14),(1,13),(0,12)] 391999488 721423083 (B 4087) (B 4094)&&N [(9,27),(8,26),(6,24)] 218157069 54093 (B 4094) (B 4094))&&(N [(25,24),(24,29),(3,0),(2,5),(0,21),(0,12),(12,17),(5,20),(3,19),(2,18),(0,13)] 255651840 755159085 (B 4087) (B 4094)&&N [(9,21),(7,19),(6,18)] 2928651 45771 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7:(((N [(19,21),(21,18),(18,20),(21,3),(20,28),(19,0),(18,2),(0,13),(13,27),(13,12),(12,14),(3,25),(2,24),(1,22),(0,16)] 460173312 3993615 (B 4087) (B 4094)&&((B 4023)).all (fun a=>((B 4087)).contains a))&&(((B 4023)).all (fun a=>((B 4087)).contains a)&&((B 4023)).all (fun a=>((B 4087)).contains a)))&&((N [(22,21),(22,19),(18,29),(21,20),(22,17),(21,5),(20,4),(19,3),(18,2),(17,12),(12,13),(13,0),(12,14),(5,24),(4,28),(3,27),(2,25),(0,26)] 1023660093 528347136 (B 2031) (B 4023)&&N [(18,22),(22,21),(22,19),(18,20),(21,29),(22,17),(21,5),(20,4),(19,3),(18,2),(17,12),(13,14),(12,1),(5,24),(4,28),(3,27),(2,25),(1,26)] 1040441406 528347136 (B 2031) (B 4023))&&(N [(14,9),(11,8),(9,17),(8,15),(6,12),(2,5),(2,3)] 54093 170601 (B 3582) (B 2046)&&N [(9,17),(8,15),(9,14),(8,11),(6,12),(3,2),(2,5)] 170601 54093 (B 4094) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8:(((((B 4094)).all (fun a=>a==1090785345||((B 4030)).contains a)&&((B 4094)).all (fun a=>a==8726282760||((B 3582)).contains a))&&(N [(25,3),(3,0),(25,2),(0,5),(2,27),(0,24),(3,26),(5,29),(2,21),(2,12),(2,14),(12,17),(0,20),(3,19),(5,18),(2,13),(5,1),(3,9),(2,6),(1,8),(0,11)] 255651855 755161965 (B 4079) (B 4094)&&N [(12,14),(0,8),(3,9),(0,6),(1,7),(0,2)] 58254 45771 F F))&&((N [(18,23),(19,22),(18,20),(12,17),(13,16),(12,14),(0,11),(1,10),(2,6),(1,7),(3,9),(2,5),(1,4),(0,8)] 15179385 3994575 (B 4093) (B 4094)&&N [(18,23),(18,20),(12,17),(12,14),(0,11),(2,6),(3,9),(2,5),(1,7),(0,8)] 11451115 3994575 (B 4093) (B 4094))&&(N [(20,23),(14,17),(8,11),(2,5)] 11451115 3994575 (B 4094) (B 4094)&&N [(20,23),(19,22),(14,17),(13,16),(8,11),(7,10),(2,5),(1,4)] 15179385 3994575 (B 4094) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9:(((N [(5,0),(11,22),(0,8),(0,2),(8,21),(6,16),(5,15),(2,10),(0,9)] 6391296 2405 F F&&N [(5,11),(5,0),(5,6),(11,21),(0,19),(0,8),(6,15),(5,13),(2,9),(0,7)] 2663040 2405 F F)&&(N [(19,21),(19,18),(18,20),(21,28),(20,27),(19,25),(18,24),(13,16),(13,12),(12,14),(1,3),(1,0),(0,2),(3,10),(2,9),(1,7),(0,6)] 453097152 3993615 F F&&N [(6,7),(7,9),(6,12),(9,13),(13,23),(12,22),(0,1),(9,3),(7,21),(6,17),(3,16),(1,11),(0,10)] 14913024 45771 F F))&&((N [(6,9),(9,7),(7,12),(12,23),(9,3),(7,1),(6,21),(3,19),(1,17),(0,11)] 11184768 45771 F F&&N [(9,6),(7,13),(13,12),(12,28),(7,1),(9,3),(7,0),(6,27),(3,25),(1,16),(0,10)] 436315776 45771 F F)&&(N [(6,7),(7,9),(6,12),(9,13),(13,29),(12,28),(0,1),(9,3),(7,27),(6,17),(3,16),(1,11),(0,10)] 939757056 45771 F F&&N [(19,21),(21,18),(18,20),(21,3),(20,28),(19,0),(18,2),(0,13),(13,27),(13,12),(12,14),(3,25),(2,24),(1,22),(0,16)] 460173312 3993615 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r5:(((N [(24,29),(18,23),(12,17),(5,0),(5,6),(4,10),(3,9),(1,7),(0,11)] 1005563963 1005567680 F F&&N [(19,18),(18,17),(23,29),(19,11),(18,5),(17,27),(11,26),(9,13),(3,12),(3,8),(3,2),(5,25),(3,6),(2,0),(0,7),(0,1)] 9320675 771754926 F F)&&(N [(12,17),(0,11),(0,6),(3,9),(1,7),(0,5)] 174762 45771 F F&&N [(7,6),(6,13),(13,28),(9,27),(7,24),(6,16),(1,4)] 419532825 45771 F F))&&((N [(7,6),(6,13),(13,12),(12,28),(9,27),(7,25),(6,16),(1,0),(0,4)] 436314138 45771 F F&&N [(13,16),(7,10),(1,4)] 104025 45771 F F)&&(N [(5,16),(0,15),(2,13),(5,4),(4,11),(2,6),(2,3),(0,8),(0,1)] 106522 2405 F F&&N [(5,16),(5,11),(2,6),(0,15),(0,8),(6,13),(5,10),(2,9),(0,7)] 108160 2405 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r7:(((N [(13,16),(7,10),(1,4)] 87381 29127 F F&&N [(14,17),(8,11),(2,5)] 245499 128991 F F)&&(N [(22,18),(18,17),(23,29),(22,11),(18,5),(17,27),(11,26),(3,8),(9,16),(8,12),(3,10),(3,2),(5,25),(2,7),(3,6),(2,4),(0,1)] 13048945 771754926 F F&&N [(14,17),(8,11),(2,5)] 145635 29127 F F))&&((N [(27,24),(24,23),(24,9),(24,3),(23,29),(9,11),(3,5),(11,26),(9,19),(3,18),(3,8),(3,2),(5,25),(3,6),(2,0),(0,7),(0,1)] 596379875 771754926 F F&&N [(11,28),(11,24),(24,17),(24,5),(17,27),(11,26),(3,8),(9,16),(8,12),(3,10),(3,2),(5,25),(2,7),(3,6),(2,4),(0,1)] 822287473 771754926 F F)&&(N [(7,6),(6,1),(1,0),(0,13),(13,12),(12,28),(9,27),(7,25),(6,22),(3,21),(1,19),(0,16)] 443129856 45771 F F&&N [(7,6),(6,13),(13,22),(9,21),(7,18),(6,16),(1,4)] 6656025 45771 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r8:((((F).all (fun a=>a==1056964608||((B 4079)).contains a)&&(F).all (fun a=>a==63||((B 4094)).contains a))&&((F).all (fun a=>a==4032||((B 4093)).contains a)&&N [(8,11),(7,10),(2,5),(1,4)] 3185 455 F F))&&((N [(30,0),(30,32),(6,34),(6,4),(4,29),(10,28),(6,26),(0,35),(4,11),(0,5),(0,2)] 56706990132 52613352561 (B 2031) (B 3039)&&N [(30,31),(24,25),(0,1)] 58888028214 57797509173 (B 2031) (B 2031))&&(N [(5,23),(4,22),(2,20),(1,19)] 58902187392 58888031670 (B 2031) (B 2031)&&N [(30,31),(24,25),(12,13),(0,1)] 58888249398 57797726261 (B 2031) (B 2031))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m9:(((N [(24,29),(18,23),(12,17)] 1056694272 528347136 (B 2039) (B 4023)&&N [(0,5),(5,26),(0,25),(2,24),(5,1),(2,6),(1,11),(0,8)] 117440519 2405 F F)&&(N [(25,26),(26,24),(25,9),(25,7),(27,35),(26,8),(25,6),(24,34),(1,2),(9,32),(8,31),(7,29),(6,28),(3,23),(2,22),(1,20),(0,19)] 58902183936 251659215 (B 4087) (B 4094)&&N [(29,35),(27,33),(26,32),(24,31),(5,3),(3,2),(2,0),(0,12),(12,23),(5,21),(3,20),(2,19),(0,13)] 49404370944 755159085 (B 4087) (B 4094)))&&((N [(19,18),(21,2),(2,1),(21,3),(20,29),(19,0),(18,28),(1,14),(0,13),(14,27),(13,12),(12,25),(3,23),(2,22),(1,17),(0,16)] 988520448 3993615 (B 4087) (B 4094)&&N [(24,27),(24,26),(29,35),(27,34),(26,33),(24,32),(5,0),(0,12),(12,23),(5,22),(3,21),(2,20),(0,16)] 64440483840 755159085 (B 4087) (B 4094))&&(N [(7,28),(11,6),(6,26),(11,3),(9,1),(7,5),(6,0),(5,27),(3,25),(1,29),(0,24),(11,23),(9,22),(7,20),(6,19),(5,17),(3,16),(1,14),(0,13)] 920346624 721423083 (B 4087) (B 4094)&&((B 2039)).all (fun a=>((B 4087)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n0:(((((B 2039)).all (fun a=>((B 4087)).contains a)&&((B 2039)).all (fun a=>((B 4087)).contains a))&&(((B 2039)).all (fun a=>((B 4087)).contains a)&&((B 2039)).all (fun a=>((B 4087)).contains a)))&&((N [(17,5),(15,0),(13,2),(6,9),(6,8),(6,7),(5,29),(2,24),(2,3),(0,26),(0,1)] 174762 620759397 (B 4091) (B 4094)&&N [(17,34),(11,9),(9,32),(12,33),(11,4),(9,2),(6,3),(4,16),(4,5),(3,14),(2,0),(0,15)] 170601 30064885788 (B 2043) (B 3039))&&(((B 2043)).all (fun a=>((B 4091)).contains a)&&N [(8,2),(8,7),(7,1),(2,26),(2,6),(1,0),(0,25)] 100663686 455 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n1:(((N [(2,1),(5,35),(1,34),(2,32),(8,7),(7,10),(5,29),(1,26),(2,25),(1,4)] 55834578228 637536678 (B 4093) (B 4093)&&N [(5,23),(4,22),(2,20)] 56720624896 56706993460 (B 4093) (B 4093))&&(N [(24,27),(5,2),(2,1),(2,3),(1,23),(1,9),(5,20),(3,19),(2,18),(1,6)] 664537536 771754926 (B 4093) (B 4093)&&N [(18,20),(2,6),(1,7),(0,8)] 1835463 1835463 (B 4093) (B 4094)))&&((N [(18,23),(18,20),(0,11),(2,6),(2,5),(1,7),(0,8)] 9177315 1835463 (B 4093) (B 4094)&&N [(29,35),(26,32),(25,31),(24,30)] 41886157287 664537575 (B 4093) (B 4093))&&(N [(18,12),(18,0),(18,6),(12,29),(0,27),(6,26),(18,25),(12,21),(12,17),(6,19),(9,13),(6,11),(0,20),(3,14),(1,8),(0,5)] 771943342 3994575 (B 3839) (B 4094)&&N [(20,14),(8,2),(14,29),(20,27),(2,26),(8,25),(14,21),(14,9),(9,3),(3,17),(2,19),(9,13),(8,7),(7,1),(2,11),(1,18),(3,12),(2,6),(1,0),(0,5)] 771943342 3994575 (B 3967) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n2:(((N [(12,13),(13,17),(12,16),(0,11),(1,10),(1,6),(0,7),(3,9),(1,5),(0,4)] 233016 45771 F F&&N [(9,7),(7,12),(12,21),(9,3),(7,1),(6,20),(3,19),(1,14),(0,8)] 3728256 45771 F F)&&(N [(20,14),(8,2),(14,29),(20,27),(2,26),(8,25),(14,21),(14,9),(9,3),(3,17),(2,19),(9,13),(8,7),(7,1),(2,11),(1,18),(3,12),(2,6),(1,0),(0,5)] 771943342 3994575 F F&&N [(24,27),(5,2),(2,1),(2,3),(1,23),(1,9),(5,20),(3,19),(2,18),(1,6)] 664537536 771754926 F F))&&((N [(24,27),(9,5),(9,4),(9,3),(3,2),(9,6),(6,1),(5,23),(4,22),(3,18),(2,20),(1,19)] 1040191422 937168320 F F&&N [(7,6),(6,13),(13,12),(12,28),(8,26),(7,25),(6,16),(1,0),(0,4)] 369188886 29127 F F)&&(N [(3,0),(1,13),(0,12),(13,28),(12,27),(3,26),(1,16),(0,14),(1,7),(3,9),(0,6),(1,4),(0,2)] 469876764 45771 F F&&N [(13,16),(12,14),(1,10),(0,8),(1,7),(3,9),(0,6),(1,4),(0,2)] 116508 45771 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n3:((((F).all (fun a=>a==2181570690||((B 3967)).contains a)&&(F).all (fun a=>a==4363141380||((B 3839)).contains a))&&(N [(9,7),(9,6),(7,13),(13,12),(12,27),(9,3),(7,1),(7,0),(6,26),(3,25),(1,14),(0,8)] 234939264 45771 F F&&N [(6,9),(6,12),(9,13),(13,29),(12,27),(9,3),(0,1),(7,26),(6,17),(3,14),(1,11),(0,8)] 738380544 45771 F F))&&((N [(29,35),(27,33),(26,32),(25,31),(5,23),(3,21),(2,20),(1,19)] 49404373888 771943342 (B 4093) (B 4093)&&N [(5,23),(4,22),(3,21),(2,20),(1,19)] 1056698240 1040445374 F F)&&(N [(7,6),(6,13),(13,28),(8,26),(7,24),(6,16),(1,4)] 352407573 29127 F F&&N [(18,0),(0,12),(12,29),(18,26),(0,24),(18,17),(17,20),(0,11),(12,2),(2,8),(12,14),(11,19),(8,1),(2,13),(1,21),(2,6),(2,3),(1,5),(0,15)] 620910949 3993615 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n4:(((N [(14,17),(13,16),(8,11),(7,10),(2,5),(1,4)] 203889 29127 F F&&N [(3,17),(9,12),(0,11),(3,14),(2,5),(0,8)] 170601 54093 (B 2047) (B 4094))&&(N [(0,2),(0,5),(2,32),(5,31),(0,30),(0,24),(5,26),(2,29),(0,20),(5,19),(2,18),(5,1),(2,6),(1,8),(0,11)] 7518027783 620759397 (B 4063) (B 4094)&&N [(15,32),(13,31),(12,30),(9,20),(7,19),(6,18),(2,3)] 7518027783 45771 F F))&&((N [(15,26),(13,25),(12,24),(9,20),(7,19),(6,18),(2,3)] 119275527 45771 F F&&N [(5,8),(5,2),(2,6),(11,32),(8,31),(6,26),(5,25),(2,20),(0,19)] 6544687104 2405 F F)&&(N [(5,8),(5,2),(11,32),(8,30),(2,26),(5,24),(2,6)] 5452595205 2405 F F&&N [(5,8),(5,2),(11,32),(8,31),(2,26),(5,25),(2,6),(0,1)] 6543114246 2405 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n5:(((N [(4,0),(25,2),(4,5),(0,28),(4,24),(5,26),(2,29),(0,22),(4,20),(5,19),(2,18),(5,1),(4,10),(2,6),(1,8),(0,11)] 391905303 889195893 F F&&N [(25,24),(25,7),(26,8),(25,6),(24,34),(1,2),(8,32),(7,31),(6,28),(2,22),(1,20),(0,19)] 23997186048 117440967 F F)&&(N [(25,24),(25,7),(26,8),(25,6),(24,34),(8,32),(7,31),(6,28),(1,0),(0,4)] 23991418902 117440967 F F&&N [(0,2),(0,25),(4,28),(0,24),(2,26),(4,22),(0,20),(2,19),(4,10),(2,6),(0,8),(0,1)] 374865942 352322901 F F))&&((N [(6,11),(11,34),(0,32),(6,22),(5,20),(0,8),(0,4)] 21480079380 2405 F F&&N [(0,6),(6,5),(5,11),(11,32),(0,31),(6,20),(5,19),(0,8),(0,1)] 6444023814 2405 F F)&&(N [(26,24),(25,27),(25,7),(27,34),(26,8),(25,6),(24,9),(1,0),(0,3),(9,32),(8,31),(7,30),(6,28),(3,22),(2,20),(1,19),(0,18)] 25087967232 251659215 F F&&N [(24,7),(26,8),(25,34),(24,6),(8,32),(7,30),(6,28),(1,4)] 22900899861 117440967 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n6:(((N [(13,15),(7,9),(15,34),(13,32),(12,30),(9,22),(7,20),(6,18),(1,4),(1,3),(1,2)] 22554083349 45771 F F&&N [(26,24),(25,27),(25,7),(27,34),(26,8),(25,6),(24,9),(1,0),(0,3),(9,32),(8,31),(7,30),(6,28),(3,22),(2,20),(1,19),(0,18)] 25087967232 251659215 (B 4087) (B 4094))&&(N [(14,3),(3,27),(9,13),(6,25),(3,12),(1,8),(0,26)] 117469639 251659215 F F&&N [(24,13),(1,26),(0,14),(6,34),(14,32),(13,31),(12,30),(8,4),(7,28),(6,16),(4,22),(2,20),(1,19),(0,18)] 25087968704 385971671 F F))&&((N [(6,0),(0,24),(24,34),(7,28),(6,32),(4,8),(1,26),(0,31)] 23991420310 385877463 F F&&N [(25,26),(26,34),(25,32),(24,30),(7,10),(1,4)] 22548579669 117440967 F F)&&(N [(26,32),(25,31),(24,30)] 7516193223 117440967 F F&&N [(24,6),(6,0),(0,25),(6,7),(6,1),(25,35),(24,34),(1,28),(1,4),(7,32),(6,26),(0,29),(4,11),(0,5),(1,8),(0,2)] 56706993460 855641331 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n7:(((N [(5,23),(4,22),(2,20),(1,19)] 58902187392 58888031670 F F&&(F).all (fun a=>a==16515072||((B 4087)).contains a))&&((F).all (fun a=>a==1056964608||((B 4079)).contains a)&&(F).all (fun a=>a==67645734912||((B 4063)).contains a)))&&((N [(21,20),(21,19),(21,5),(20,29),(19,11),(11,0),(5,24),(5,6),(11,15),(0,26),(0,8),(6,14),(5,13),(2,9),(0,7)] 3728256 620759397 (B 3583) (B 4094)&&N [(24,25),(5,3),(3,2),(2,0),(0,12),(12,23),(5,21),(3,20),(2,19),(0,13)] 783998976 755159085 (B 4087) (B 4094))&&(N [(24,27),(5,0),(0,6),(6,17),(5,15),(2,14),(0,9)] 738380544 620759397 (B 4091) (B 4094)&&N [(21,18),(21,24),(19,26),(18,29),(0,15),(2,13),(5,12),(5,3),(3,6),(2,1),(1,8),(0,11)] 2928651 620759397 (B 4091) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n8:(((N [(5,0),(0,6),(6,17),(5,15),(2,14),(0,9)] 183040 2405 F F&&N [(17,27),(11,26),(9,14),(5,24),(3,12),(2,6)] 218157901 187245 F F)&&(N [(12,17),(15,14),(17,27),(15,0),(14,3),(3,5),(12,2),(5,26),(2,25),(0,24),(3,13),(5,1),(3,6),(2,9),(1,11),(0,8)] 251719695 187245 F F&&((B 3575)).all (fun a=>((B 3583)).contains a)))&&((((B 4087)).all (fun a=>a==8726282760||((B 3575)).contains a)&&(F).all (fun a=>a==258048||((B 4091)).contains a))&&((F).all (fun a=>a==16515072||((B 4087)).contains a)&&N [(25,27),(25,26),(29,35),(27,34),(26,33),(25,32),(24,30),(19,22),(13,16),(7,10),(1,4)] 65514495869 801045487 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n9:(((N [(1,2),(2,19),(19,28),(18,20),(0,26),(1,24),(2,22),(1,7),(2,6),(1,4),(0,8)] 357826581 1835463 (B 4079) (B 4094)&&N [(7,10),(1,4)] 1365 455 F F)&&(N [(0,2),(0,25),(4,28),(0,24),(2,26),(4,22),(0,20),(2,19),(4,10),(2,6),(0,8),(0,1)] 374865942 352322901 (B 4079) (B 4094)&&((B 3055)).all (fun a=>((B 4079)).contains a)))&&((((B 3055)).all (fun a=>((B 4079)).contains a)&&N [(8,2),(8,7),(7,13),(13,25),(2,1),(1,9),(14,27),(13,3),(9,28),(8,22),(7,21),(3,20),(2,19),(1,16)] 511303680 234939278 (B 3071) (B 4093))&&(N [(20,8),(8,18),(20,6),(18,29),(0,19),(8,7),(7,1),(6,26),(2,25),(1,23),(0,11)] 647498112 1835463 (B 3967) (B 4094)&&N [(8,14),(2,6),(8,0),(0,12),(14,26),(6,25),(12,24),(8,7),(7,1),(6,13),(2,20),(1,19),(0,18)] 119275968 29127 (B 3967) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j9:(((((B 3959)).all (fun a=>((B 3967)).contains a)&&((B 3959)).all (fun a=>((B 3967)).contains a))&&(N [(25,24),(24,26),(29,35),(26,34),(25,33),(24,32),(19,22),(18,21),(7,10),(6,9)] 64440241920 664537536 (B 3063) (B 3959)&&N [(11,28),(24,5),(11,26),(8,10),(6,2),(5,25),(2,7),(2,4),(0,1)] 822086769 637536678 (B 3071) (B 4093)))&&((N [(4,0),(25,2),(4,5),(0,28),(4,24),(5,26),(2,29),(0,22),(4,20),(5,19),(2,18),(5,1),(4,10),(2,6),(1,8),(0,11)] 391905303 889195893 (B 3071) (B 3071)&&N [(22,21),(21,20),(22,26),(21,24),(20,29),(2,16),(2,8),(0,6),(8,11),(6,15),(5,14),(2,10),(0,9)] 7456512 620759397 (B 4091) (B 4094))&&(N [(28,26),(26,24),(26,27),(24,29),(24,25),(2,0),(2,5),(0,16),(5,15),(2,13),(5,4),(4,8),(2,6),(2,3),(0,11),(0,1)] 436314138 620759397 (B 4091) (B 4094)&&N [(11,28),(11,24),(24,17),(24,5),(17,27),(11,26),(3,8),(9,16),(8,12),(3,10),(3,2),(5,25),(2,7),(3,6),(2,4),(0,1)] 822287473 771754926 (B 3071) (B 4093))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1:(((N [(2,3),(3,1),(1,34),(2,33),(3,32),(2,26),(1,27),(3,25),(2,14),(14,13),(13,22),(1,8),(8,7),(7,21),(3,20),(2,16),(1,10)] 30072227584 234939278 (B 4093) (B 4093)&&N [(25,24),(25,7),(25,5),(7,11),(11,6),(25,29),(24,35),(11,4),(4,1),(7,28),(6,34),(5,2),(4,8),(2,0),(1,26),(0,32)] 855641331 56706993460 (B 3071) (B 4093))&&(N [(17,27),(16,9),(9,11),(12,10),(12,3),(11,26),(10,8),(9,14),(8,6),(6,5),(6,2),(5,25),(2,7),(3,13),(2,4),(0,1)] 237177 234939278 (B 3071) (B 4093)&&N [(25,26),(26,34),(25,32),(24,30),(7,10),(1,4)] 22548579669 117440967 (B 4094) (B 4094)))&&((N [(25,24),(25,7),(26,8),(25,6),(24,34),(8,32),(7,31),(6,28),(1,0),(0,4)] 23991418902 117440967 (B 4094) (B 4094)&&N [(8,28),(8,2),(14,27),(8,24),(8,3),(9,16),(8,12),(4,7),(3,13),(2,25),(0,1)] 486658077 234939278 (B 3071) (B 4093))&&(N [(8,9),(14,27),(9,28),(8,16),(4,7),(3,13),(2,25)] 503439390 234939278 (B 3071) (B 4093)&&N [(2,8),(8,18),(20,0),(2,12),(20,6),(0,35),(18,34),(2,21),(2,3),(14,9),(9,33),(12,32),(0,19),(0,1),(9,13),(8,7),(7,23),(6,22),(3,17),(2,16),(1,11),(0,10)] 64440487680 3994575 (B 3071) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o5:(((N [(6,0),(18,35),(0,34),(6,32),(24,30),(11,22),(18,29),(11,19),(7,10),(6,25),(5,20),(1,8),(1,4),(0,26)] 56922213749 664537575 (B 3071) (B 4093)&&N [(3,0),(3,2),(0,5),(5,33),(2,32),(3,31),(0,30),(2,27),(0,24),(3,26),(5,29),(2,21),(2,12),(2,14),(12,17),(0,20),(3,19),(5,18),(2,13),(5,1),(3,9),(2,6),(1,8),(0,11)] 16110120975 755161965 (B 4063) (B 4094))&&(N [(21,18),(21,5),(19,11),(18,29),(11,0),(5,6),(6,24),(11,15),(5,13),(6,12),(5,3),(3,2),(2,1),(1,8),(0,26)] 2928651 620759397 (B 3583) (B 4094)&&N [(23,29),(22,11),(21,5),(5,24),(5,0),(11,26),(0,8),(0,2),(8,17),(6,16),(5,15),(2,10),(0,9)] 14913024 620759397 (B 3583) (B 4094)))&&((N [(25,24),(25,7),(27,9),(26,8),(25,6),(24,34),(1,3),(1,2),(9,33),(8,32),(7,31),(6,28),(3,22),(2,21),(1,20),(0,19)] 32723435520 251659215 (B 4087) (B 4094)&&N [(15,14),(14,13),(15,0),(14,5),(13,2),(9,6),(6,11),(6,8),(6,7),(5,3),(3,24),(2,29),(0,26),(0,1)] 58254 620759397 (B 4091) (B 4094))&&(N [(15,12),(15,0),(13,2),(12,5),(0,9),(9,24),(2,7),(7,26),(5,29),(5,3),(3,6),(2,1),(1,8),(0,11)] 45771 620759397 (B 4091) (B 4094)&&N [(2,12),(0,15),(3,14),(3,6),(2,9),(0,8)] 54093 54093 (B 4091) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o7:(((N [(14,13),(15,0),(14,24),(13,6),(0,9),(9,2),(6,26),(6,8),(6,7),(3,5),(2,29),(0,11),(0,1)] 58254 620759397 (B 3583) (B 4094)&&N [(15,13),(15,0),(13,6),(12,24),(9,5),(5,7),(7,11),(6,29),(5,3),(3,2),(2,1),(1,8),(0,26)] 45771 620759397 (B 3583) (B 4094))&&(N [(12,6),(6,3),(0,15),(6,9),(3,2),(2,14),(0,8)] 54093 54093 (B 3583) (B 4094)&&N [(25,6),(6,5),(6,11),(5,29),(17,21),(6,9),(12,27),(11,20),(9,19),(5,18),(6,13),(5,1),(3,14),(1,8),(0,26)] 255651855 755161965 (B 3839) (B 4094)))&&((N [(0,32),(6,31),(24,30),(6,25),(1,8),(0,26)] 7516193223 117440967 (B 3839) (B 4094)&&N [(6,25),(1,8),(0,26)] 117440967 117440967 (B 3839) (B 4094))&&(N [(2,3),(2,1),(3,34),(1,33),(2,32),(14,13),(13,16),(8,7),(7,10),(1,26),(3,27),(2,25),(1,4)] 30064887580 234939278 (B 4093) (B 4093)&&N [(29,35),(26,32),(25,31),(24,30)] 41886157248 664537536 (B 3959) (B 3959))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o8:(((N [(25,24),(25,7),(26,8),(25,6),(24,34),(1,2),(8,32),(7,31),(6,28),(2,22),(1,20),(0,19)] 23997186048 117440967 (B 4087) (B 4094)&&N [(20,8),(8,18),(20,6),(18,35),(0,19),(8,7),(7,1),(6,32),(2,31),(1,23),(0,11)] 40812153216 1835463 (B 3967) (B 4094))&&(N [(7,8),(8,28),(7,26),(6,25),(1,0),(0,4)] 369098774 455 F F&&N [(4,22),(2,20),(1,19)] 374867328 369100182 (B 4087) (B 4094)))&&((N [(30,33),(24,27),(2,1),(1,3),(3,20),(2,19),(1,18)] 7635468288 15267266574 (B 3959) (B 3966)&&N [(8,14),(2,6),(8,0),(0,12),(14,32),(6,31),(12,30),(8,7),(7,1),(6,13),(2,20),(1,19),(0,18)] 7518028224 29127 (B 3967) (B 4094))&&(((B 3959)).all (fun a=>((B 4087)).contains a)&&((B 3959)).all (fun a=>((B 3967)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p0:(((((B 3959)).all (fun a=>((B 4087)).contains a)&&((B 3959)).all (fun a=>((B 3967)).contains a))&&(N [(6,0),(12,27),(12,9),(12,3),(9,14),(0,26),(0,8),(6,2),(3,13),(2,25),(0,7),(0,1)] 62415 234939278 (B 3967) (B 4093)&&N [(7,8),(8,28),(7,26),(6,24),(1,4)] 352321557 455 F F))&&((N [(7,6),(8,32),(25,34),(6,30),(8,26),(7,28),(6,24),(1,4)] 117440967 22900899861 (B 3965) (B 3055)&&N [(27,14),(24,17),(17,15),(15,26),(14,12),(13,25),(12,29),(2,1),(1,5),(5,9),(2,7),(1,6)] 184595136 637689894 (B 3965) (B 3966))&&(N [(12,14),(2,6),(1,7),(0,8)] 29127 29127 (B 4093) (B 4094)&&N [(8,2),(14,27),(2,26),(8,25),(2,13),(8,7),(7,1),(2,9),(1,12),(2,6),(1,0),(0,3)] 234881934 29127 (B 3967) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p3:(((((B 3965)).all (fun a=>((B 4093)).contains a)&&((B 3965)).all (fun a=>((B 3967)).contains a))&&(((B 3965)).all (fun a=>((B 4093)).contains a)&&((B 3965)).all (fun a=>((B 3967)).contains a)))&&((N [(8,2),(20,29),(2,26),(8,25),(2,19),(8,7),(7,1),(2,11),(1,18),(2,6),(1,0),(0,5)] 637536678 1835463 (B 3967) (B 4094)&&((B 3966)).all (fun a=>((B 4094)).contains a))&&(((B 3966)).all (fun a=>((B 4094)).contains a)&&((B 3966)).all (fun a=>((B 3967)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4:(((N [(12,11),(17,27),(12,6),(12,9),(12,3),(11,26),(9,14),(6,5),(6,8),(6,2),(5,25),(3,13),(2,0),(0,7),(0,1)] 178923 234939278 (B 3967) (B 4093)&&N [(18,35),(0,32),(6,31),(24,30),(18,29),(11,19),(6,25),(5,20),(1,8),(0,26)] 41886157287 664537575 (B 3967) (B 4093))&&(N [(20,14),(8,2),(14,35),(20,33),(2,32),(8,31),(14,21),(14,9),(9,3),(3,17),(2,19),(9,13),(8,7),(7,1),(2,11),(1,18),(3,12),(2,6),(1,0),(0,5)] 49392315310 3994575 (B 3967) (B 4094)&&N [(20,14),(20,8),(14,2),(2,18),(8,12),(20,6),(18,29),(8,21),(14,9),(9,3),(12,27),(0,19),(9,13),(8,7),(7,1),(6,26),(3,25),(2,23),(1,17),(0,11)] 784001920 3994575 (B 3967) (B 4094)))&&((N [(18,29),(11,19),(6,25),(5,20),(1,8),(0,26)] 664537575 664537575 (B 3967) (B 4093)&&((B 4023)).all (fun a=>((B 4087)).contains a))&&(N [(17,27),(11,26),(9,14),(5,24),(3,12),(2,6)] 755161965 755161965 (B 4031) (B 4094)&&N [(29,35),(27,33),(26,32),(25,31),(24,30)] 50478382063 801045487 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p5:(((N [(25,27),(27,26),(26,24),(27,9),(26,8),(25,6),(24,34),(6,1),(1,0),(0,13),(13,12),(12,33),(9,32),(8,31),(7,28),(6,22),(3,21),(2,20),(1,19),(0,16)] 32723558400 251720655 F F&&N [(4,22),(2,20),(1,19)] 23997187456 23991420310 (B 4087) (B 4094))&&(N [(3,0),(3,9),(3,6),(1,13),(0,12),(13,28),(12,27),(9,26),(7,22),(6,21),(3,20),(1,16),(0,14)] 477216768 45771 F F&&N [(7,6),(6,1),(1,0),(0,13),(13,12),(12,28),(8,26),(7,25),(6,22),(2,20),(1,19),(0,16)] 374956032 29127 (B 4087) (B 4094)))&&((N [(27,33),(26,32),(25,31),(24,30)] 16106189775 251720655 F F&&N [(27,33),(26,32),(25,31),(3,21),(2,20),(1,19)] 15036113792 234939278 (B 4093) (B 4093))&&(N [(18,19),(19,21),(18,20),(21,29),(20,28),(19,27),(18,24),(12,17),(13,16),(12,14),(0,11),(1,10),(2,6),(1,7),(3,9),(2,5),(1,4),(0,8)] 956538489 3994575 (B 4093) (B 4094)&&N [(25,27),(25,26),(27,34),(26,33),(25,32),(24,30),(13,16),(7,10),(1,4)] 31138633565 251720655 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p6:(((N [(27,26),(26,24),(27,9),(26,8),(25,34),(24,6),(6,13),(13,33),(9,32),(8,30),(7,28),(6,16),(1,4)] 31625170973 251720655 F F&&N [(25,27),(27,26),(26,24),(27,9),(26,8),(25,6),(24,34),(6,13),(13,12),(12,33),(9,32),(8,31),(7,28),(6,16),(1,0),(0,4)] 32715694110 251720655 F F)&&(N [(0,24),(0,7),(6,34),(24,32),(7,9),(6,3),(3,27),(9,31),(0,28),(7,16),(6,14),(0,8),(3,13),(1,26),(0,4)] 23991509014 251659215 F F&&N [(18,24),(18,12),(24,34),(18,19),(18,1),(24,13),(0,32),(12,31),(19,30),(18,26),(12,14),(0,23),(14,5),(13,29),(12,17),(5,22),(1,28),(0,16),(5,10),(4,8),(1,7),(0,6)] 25082033600 869216307 (B 4091) (B 2047)))&&((N [(0,24),(0,7),(6,34),(0,1),(24,32),(24,25),(7,9),(6,3),(3,27),(9,30),(1,28),(7,16),(6,14),(1,8),(3,12),(1,4),(0,26)] 22900985877 251659215 F F&&N [(6,24),(24,34),(0,32),(6,30),(24,16),(16,9),(9,3),(3,27),(3,7),(9,14),(7,12),(6,25),(1,8),(3,10),(1,4),(0,26)] 22548665685 251659215 F F)&&(N [(0,6),(6,24),(24,32),(0,31),(6,30),(24,14),(14,3),(3,27),(9,13),(6,25),(3,12),(1,8),(0,26)] 7516221895 251659215 F F&&N [(24,6),(6,34),(0,32),(24,31),(6,28),(0,4),(6,10),(6,7),(4,26),(0,8),(0,1)] 23622321558 352322901 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p7:(((N [(8,2),(14,33),(2,32),(8,31),(2,13),(8,7),(7,1),(2,9),(1,12),(2,6),(1,0),(0,3)] 15032386446 29127 F F&&N [(28,26),(26,24),(28,10),(26,4),(24,34),(16,9),(9,3),(10,33),(10,7),(9,14),(4,1),(7,12),(3,31),(4,8),(3,6),(1,0),(0,32)] 352408917 32212256670 F F)&&(N [(7,6),(6,1),(1,0),(0,13),(13,12),(12,28),(8,26),(7,25),(6,22),(2,20),(1,19),(0,16)] 374956032 29127 F F&&N [(4,22),(2,20),(1,19)] 369190294 374957440 (B 4091) (B 4091)))&&(((F).all (fun a=>a==258048||((B 4091)).contains a)&&((B 2031)).all (fun a=>((B 4079)).contains a))&&(((B 2031)).all (fun a=>((B 4079)).contains a)&&((B 2045)).all (fun a=>((B 4093)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p8:(((((B 2045)).all (fun a=>((B 4093)).contains a)&&((B 2045)).all (fun a=>((B 4093)).contains a))&&(((B 2045)).all (fun a=>((B 4093)).contains a)&&((B 2045)).all (fun a=>((B 4093)).contains a)))&&((((B 2045)).all (fun a=>((B 4093)).contains a)&&((B 2046)).all (fun a=>((B 4094)).contains a))&&(!g0 4635266451 E5&&((B 3063)).all (fun a=>((B 3071)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p9:(((((B 3063)).all (fun a=>((B 3071)).contains a)&&((B 3067)).all (fun a=>((B 4091)).contains a))&&(((B 3067)).all (fun a=>((B 4091)).contains a)&&((B 3067)).all (fun a=>((B 3071)).contains a)))&&((((B 3069)).all (fun a=>((B 4093)).contains a)&&((B 3069)).all (fun a=>((B 3071)).contains a))&&(((B 3069)).all (fun a=>((B 3071)).contains a)&&((B 3069)).all (fun a=>((B 4093)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q0:(((((B 3070)).all (fun a=>((B 4094)).contains a)&&((B 3070)).all (fun a=>((B 4094)).contains a))&&(((B 3070)).all (fun a=>((B 3071)).contains a)&&((B 3070)).all (fun a=>((B 3071)).contains a)))&&((((B 3551)).all (fun a=>((B 4063)).contains a)&&((B 3567)).all (fun a=>((B 4079)).contains a))&&(((B 3575)).all (fun a=>((B 3583)).contains a)&&((B 3575)).all (fun a=>((B 3583)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1:(((((B 3575)).all (fun a=>((B 4087)).contains a)&&((B 3579)).all (fun a=>((B 4091)).contains a))&&(((B 3581)).all (fun a=>((B 3583)).contains a)&&((B 3582)).all (fun a=>((B 4094)).contains a)))&&((((B 3807)).all (fun a=>((B 4063)).contains a)&&((B 3823)).all (fun a=>((B 4079)).contains a))&&(((B 3831)).all (fun a=>((B 3839)).contains a)&&((B 3835)).all (fun a=>((B 3839)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2:(((((B 3837)).all (fun a=>((B 3839)).contains a)&&((B 3837)).all (fun a=>((B 3839)).contains a))&&(((B 3837)).all (fun a=>((B 4093)).contains a)&&((B 3837)).all (fun a=>((B 4093)).contains a)))&&((((B 3838)).all (fun a=>((B 4094)).contains a)&&((B 3935)).all (fun a=>((B 4063)).contains a))&&(((B 3951)).all (fun a=>((B 4079)).contains a)&&((B 3963)).all (fun a=>((B 4091)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t9:((((B 3999)).all (fun a=>((B 4063)).contains a)&&(((B 4015)).all (fun a=>((B 4079)).contains a)&&((B 4027)).all (fun a=>((B 4031)).contains a)))&&((((B 4029)).all (fun a=>((B 4031)).contains a)&&((B 4030)).all (fun a=>((B 4094)).contains a))&&(!g0 4635266451 E6&&!g0 4635266451 E7)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uN:b8.all (uH 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uO:j2.all (uI 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uQ:uU.all (uJ 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uR:uV.all (uK 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uS:uW.all (uL 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uT:uX.all (uM 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pL:qU.all (oC 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pM:qV.all (oD 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pN:qW.all (oE 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pO:qX.all (oF 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pP:qY.all (oG 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pQ:qZ.all (oH 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pR:rA.all (oI 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pS:rB.all (oJ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pT:rC.all (oK 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yx:Cs=z3:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pK:z3.all (fun s=>!g0 4635233683 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qa:(B9.take 8).all (w8 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qb:(B9.drop 8).all (w8 10)=true:=by decide +kernel
lemma dE:B9.all (w8 10)=true:=A9 B9 (w8 10) 8 Qa Qb
lemma dF:z3.all (w8 11)=true:=J9 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 545392672 8 z3 pK dE
lemma pU:Cs.all (w8 11)=true:=Gd Yx dF
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pV:rD.all (oL 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pW:rE.all (oM 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pX:rF.all (oN 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pY:rG.all (oO 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pZ:rH.all (oP 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qA:rI.all (oQ 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qB:rJ.all (oR 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qC:rK.all (oS 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qD:rL.all (oT 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qE:rM.all (oU 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sa:Se.all (Pw 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sb:Sf.all (Px 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sc:Sg.all (Py 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qF:rN.all (oV 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qG:rO.all (oW 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qH:rP.all (oX 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qI:rQ.all (oY 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qJ:rR.all (oZ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qK:rS.all (pA 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qL:rT.all (pB 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qM:rU.all (pC 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qN:rV.all (pD 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qO:rW.all (pE 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qP:rX.all (pF 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qQ:rY.all (pG 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qR:rZ.all (pH 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qS:sB.all (pI 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qT:sC.all (pJ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ix:Jo.all (Id 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iy:Jp.all (Ie 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iz:Jq.all (If 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ja:Jr.all (Ig 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bB:dG.all (Yy 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bC:dH.all (Yz 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bD:dI.all (Za 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bE:dJ.all (Zb 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bF:dK.all (Zc 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bG:dL.all (Zd 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bH:dM.all (Ze 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bI:dN.all (Zf 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bJ:dO.all (Zg 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bK:dP.all (Zh 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL:dQ.all (Zi 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bM:dR.all (Zj 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bN:dS.all (Zk 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bO:dT.all (Zl 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bP:dU.all (Zm 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bQ:dV.all (Zn 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jb:Js.all (Ih 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jc:Jt.all (Ii 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jd:Ju.all (Ij 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bR:dW.all (Zo 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bS:dX.all (Zp 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bT:dY.all (Zq 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bU:dZ.all (Zr 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bV:eA.all (Zs 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bW:eB.all (Zt 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bX:eC.all (Zu 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bY:eD.all (Zv 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bZ:eE.all (Zw 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cA:eF.all (Zx 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cB:eG.all (Zy 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cC:eH.all (Zz 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cD:eI.all (aA 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Je:Jv.all (Ik 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jf:Jw.all (Il 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jg:Jx.all (Im 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jh:Jy.all (In 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cE:eJ.all (aB 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cF:eK.all (aC 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ji:Jz.all (Io 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jj:Ka.all (Ip 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jk:Kb.all (Iq 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jl:Kc.all (Ir 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cG:eL.all (aD 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cH:eM.all (aE 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cI:eN.all (aF 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cJ:eO.all (aG 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cK:eP.all (aH 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cL:eQ.all (aI 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM:eR.all (aJ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cN:eS.all (aK 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cO:eT.all (aL 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cP:eU.all (aM 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cQ:eV.all (aN 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cR:eW.all (aO 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cS:eX.all (aP 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cT:eY.all (aQ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cU:eZ.all (aR 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cV:fA.all (aS 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cW:fB.all (aT 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cX:fC.all (aU 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cY:fD.all (aV 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cZ:fE.all (aW 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dA:fF.all (aX 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dB:fG.all (aY 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dC:fH.all (aZ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dD:fI.all (bA 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jm:Kd.all (Is 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jn:Ke.all (It 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qd:(let inpw:=Li;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qe:(let inpw:=Lj;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 160842843306276 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 true 13 0 (Nat.sub 160842843306276 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qf:(let inpw:=Lk;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qg:(let inpw:=Ll;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qh:(let inpw:=Lm;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2512095693157 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 true 13 0 (Nat.sub 2512095693157 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qi:(let inpw:=Ln;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gr:(k3.take 5).all (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gs:((k3.drop 5).take 8).all (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gt:((k3.drop 13).take 4).all (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gu:((k3.drop 17).take 5).all (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gv:(k3.drop 22).all (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Qj:k3.all (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 s.nb 12 s.ls s.pz s.ws)=true:=A9 k3 (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 s.nb 12 s.ls s.pz s.ws) 5 Gr (v4 k3 (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 s.nb 12 s.ls s.pz s.ws) 5 8 Gs (v4 k3 (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 s.nb 12 s.ls s.pz s.ws) 13 4 Gt (v4 k3 (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 s.nb 12 s.ls s.pz s.ws) 17 5 Gu Gv)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qk:(let inpw:=Lo;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ql:(let inpw:=Lp;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qm:(let inpw:=Lq;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9840997 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 true 13 0 (Nat.sub 9840997 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qn:(let inpw:=Lr;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 149926 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 true 13 0 (Nat.sub 149926 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qo:(let inpw:=Ls;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 597055845 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 true 13 0 (Nat.sub 597055845 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qp:(let inpw:=Lt;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9853350 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 true 13 0 (Nat.sub 9853350 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qq:(let inpw:=Lu;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2513169701221 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 true 13 0 (Nat.sub 2513169701221 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qr:(let inpw:=Lv;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qs:(let inpw:=Lw;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qt:(let inpw:=Lx;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 154022 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 true 13 0 (Nat.sub 154022 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qu:(let inpw:=Ly;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qv:(let inpw:=Lz;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qw:(let inpw:=Ma;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qx:(let inpw:=Mb;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qy:(let inpw:=Mc;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qz:(let inpw:=Md;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ra:(let inpw:=Me;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rb:(let inpw:=Mf;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rc:(let inpw:=Mg;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9853350 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 true 13 0 (Nat.sub 9853350 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rd:(let inpw:=Mh;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Re:(let inpw:=Mi;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rf:(let inpw:=Mj;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rg:(let inpw:=Mk;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rh:(let inpw:=Ml;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ri:(let inpw:=Mm;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rj:(let inpw:=Mn;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rk:(let inpw:=Mo;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rl:(let inpw:=Mp;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2513169434981 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 true 13 0 (Nat.sub 2513169434981 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rm:(let inpw:=Mq;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rn:(let inpw:=Mr;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ro:(let inpw:=Ms;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rp:(let inpw:=Mt;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rq:(let inpw:=Mu;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rr:(let inpw:=Mv;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rs:(let inpw:=Mw;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rt:(let inpw:=Mx;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ru:(let inpw:=My;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gw:(B1.take 9).all (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gx:(B1.drop 9).all (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Rv:B1.all (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 s.nb 12 s.ls s.pz s.ws)=true:=A9 B1 (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 s.nb 12 s.ls s.pz s.ws) 9 Gw Gx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rw:(let inpw:=Mz;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rx:(let inpw:=Na;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 160841770355044 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 true 13 0 (Nat.sub 160841770355044 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ry:(let inpw:=Nb;if X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (U inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gy:(k4.take 12).all (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gz:((k4.drop 12).take 2).all (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ha:((k4.drop 14).take 10).all (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hb:((k4.drop 24).take 5).all (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hc:(k4.drop 29).all (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 s.nb 12 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Rz:k4.all (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 s.nb 12 s.ls s.pz s.ws)=true:=A9 k4 (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 s.nb 12 s.ls s.pz s.ws) 12 Gy (v4 k4 (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 s.nb 12 s.ls s.pz s.ws) 12 2 Gz (v4 k4 (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 s.nb 12 s.ls s.pz s.ws) 14 10 Ha (v4 k4 (fun s=>!T 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 s.nb 12 s.ls s.pz s.ws) 24 5 Hb Hc)))
lemma s0:H 2405 F 3:=a5 uB Z uN
lemma s1:H 83886405 F 3:=O (M':=2405) (A':=F) [(11,26),(5,24),(2,6)] (a2 (b2 q4)) s0
lemma e4:H 117440967 F 5:=a5 uC (G s1 Z) uO
lemma t5:H 455 F 3:=a5 uD Z uQ
lemma m1:H 29127 F 4:=a5 uE (G t5 Z) uR
lemma C2:H 234881934 F 4:=O (M':=29127) (A':=F) [(8,2),(14,27),(2,26),(8,25),(2,13),(8,7),(7,1),(2,9),(1,12),(2,6),(1,0),(0,3)] (a1 (b2 q4)) m1
lemma k7:H 251659215 F 6:=a5 uF (G e4 (G C2 Z)) uS
lemma uY:H 58902183936 F 6:=O (M':=251659215) (A':=F) [(25,26),(26,24),(25,9),(25,7),(27,35),(26,8),(25,6),(24,34),(1,2),(9,32),(8,31),(7,29),(6,28),(3,23),(2,22),(1,20),(0,19)] (a2 (b3 q4)) k7
lemma Dp:H 58888028214 F 6:=O (M':=251659215) (A':=F) [(25,26),(26,24),(25,9),(25,7),(27,35),(26,8),(25,6),(24,34),(9,32),(8,31),(7,29),(6,28),(3,5),(1,0),(0,4)] (a1 (b3 q4)) k7
lemma g1:H 620759397 (B 4094) 6:=a5 uG (G (a8 4094 (a7 s0)) Z) uT
lemma Ct:H 754977645 (B 4094) 6:=a5 mT (G g1 Z) pL
lemma sD:H 56922210357 (B 4063) 6:=O (M':=754977645) (A':=(B 4094)) [(3,2),(3,0),(3,5),(2,35),(0,34),(5,32),(3,30),(0,27),(5,26),(3,24),(2,29),(0,23),(5,22),(3,20),(2,18),(5,9),(3,8),(3,4),(2,6),(0,11)] (a2 (b4 q4)) Ct
lemma sE:H 41886154791 (B 4063) 6:=O (M':=754977645) (A':=(B 4094)) [(3,2),(2,35),(0,32),(3,31),(5,30),(0,27),(5,24),(3,26),(2,29),(0,23),(5,20),(3,19),(2,18),(5,9),(3,1),(2,6),(1,8),(0,11)] (a1 (b4 q4)) Ct
lemma sF:H 59992965175 (B 2015) 9:=a5 mU (G (a8 2015 (a7 uY)) (G (a8 2015 (a7 Dp)) (G (a9 (a2 (b5 q4)) sD) (G (a9 (a1 (b5 q4)) sE) Z)))) pM
lemma z4:H 587204835 F 4:=O (M':=29127) (A':=F) [(14,29),(13,25),(12,24),(8,11),(2,5)] (a2 (b2 q5)) m1
lemma z5:H 596379875 (B 4079) 6:=a5 mV (G (a8 4079 (a7 z4)) Z) pN
lemma sG:H 37590141155 (B 4063) 6:=O (M':=596379875) (A':=(B 4079)) [(29,35),(25,31),(24,30)] (a1 (b2 q5)) z5
lemma Cu:H 869216307 (B 2047) 6:=a5 mW Z pO
lemma sH:H 55629840435 (B 2047) 6:=O (M':=869216307) (A':=(B 2047)) [(17,35),(16,34),(13,31),(12,30)] (a2 (b3 q5)) Cu
lemma sI:H 869216307 (B 2031) 6:=a5 mX Z pP
lemma sJ:H 55629843648 (B 2015) 6:=O (M':=869216307) (A':=(B 2031)) [(29,17),(29,24),(5,0),(23,18),(24,12),(23,25),(18,13),(17,35),(0,34),(13,31),(12,30),(5,28),(1,22),(0,16),(5,11),(4,10),(1,7),(0,6)] (a1 (b3 q5)) sI
lemma sK:H 52626197617 (B 4063) 6:=O (M':=596379875) (A':=(B 4079)) [(29,35),(25,34),(24,30),(19,22),(7,10),(1,4)] (a2 (b4 q5)) z5
lemma Cv:H 53435436145 (B 4063) 6:=O (M':=596379875) (A':=(B 4079)) [(29,25),(29,23),(24,19),(25,35),(24,18),(23,34),(19,30),(18,28),(7,10),(1,4)] (a1 (b4 q5)) z5
lemma sL:H 55629843699 (B 2015) 9:=a5 mY (G (a9 (a2 (b5 q5)) sG) (G (a9 (a1 (b5 q5)) sH) (G sJ (G (a9 (a2 (b2 l6)) sK) (G (a9 (a1 (b2 l6)) Cv) Z))))) pQ
lemma sM:H 119275527 (B 4079) 6:=O (M':=620759397) (A':=(B 4094)) [(25,2),(0,5),(0,24),(5,26),(2,29),(0,20),(5,19),(2,18),(5,1),(2,6),(1,8),(0,11)] (a2 (b3 l6)) g1
lemma sN:H 45067 F 3:=O (M':=2405) (A':=F) [(0,5),(5,2),(2,15),(0,13),(5,12),(5,3),(3,6),(2,1),(1,11),(0,8)] (a1 (b3 l6)) s0
lemma d8:H 45771 F 5:=a5 mZ (G sN Z) pR
lemma x0:H 620759397 F 5:=O (M':=45771) (A':=F) [(6,9),(9,29),(7,26),(6,24),(9,0),(9,11),(7,1),(7,8),(6,3),(3,12),(3,5),(1,13),(1,2),(0,15)] (a2 (b4 l6)) d8
lemma C0:H 664537575 (B 4079) 8:=a5 nA (G sM (G z5 (G (a8 4079 (a7 x0)) Z))) pS
lemma sO:H 41886157287 (B 4063) 8:=O (M':=664537575) (A':=(B 4079)) [(29,35),(26,32),(25,31),(24,30)] (a1 (b4 l6)) C0
lemma Cw:H 56922213749 (B 4063) 8:=O (M':=664537575) (A':=(B 4079)) [(25,26),(29,35),(26,34),(25,32),(24,30),(19,22),(7,10),(1,4)] (a2 (b5 l6)) C0
lemma Cx:H 57797509173 F 6:=O (M':=251659215) (A':=F) [(26,24),(24,9),(24,7),(27,35),(26,8),(25,34),(24,6),(9,32),(8,30),(7,29),(6,28),(3,5),(1,4)] (a1 (b5 l6)) k7
lemma Cy:H 39728449893 F 5:=O (M':=45771) (A':=F) [(6,9),(9,35),(7,32),(6,30),(9,0),(9,11),(7,1),(7,8),(6,3),(3,12),(3,5),(1,13),(1,2),(0,15)] (a2 (b2 q6)) d8
lemma sP:H 57797512565 (B 2015) 8:=a5 nB (G (a8 2015 (a7 Cx)) (G (a9 (a1 (b2 l6)) Cv) (G (a8 2015 (a7 Cy)) Z))) pT
lemma sQ:H 59992968695 (B 2015) 11:=a5 nC (G sF (G sL (G (a9 (a1 (b2 q6)) sO) (G (a9 (a2 (b3 q6)) Cw) (G sP Z))))) pU
lemma sR:H 68719218687 (B 2015) 12:=a5 nD (G sQ Z) pV
lemma u6:H 29127 (B 4094) 5:=a5 nE (G (a8 4094 (a7 t5)) Z) pW
lemma Cz:H 587204835 (B 4094) 5:=O (M':=29127) (A':=(B 4094)) [(14,29),(13,25),(12,24),(8,11),(2,5)] (a1 (b3 q6)) u6
lemma Da:H 721423083 (B 4094) 6:=a5 nF (G Cz Z) pX
lemma sS:H 391999488 (B 4087) 6:=O (M':=721423083) (A':=(B 4094)) [(28,7),(7,26),(26,11),(11,6),(11,9),(11,1),(9,5),(7,0),(6,3),(5,25),(3,29),(1,24),(0,27),(11,22),(9,20),(7,19),(6,18),(5,16),(3,14),(1,13),(0,12)] (a2 (b4 q6)) Da
lemma t4:H 54093 (B 4094) 5:=a5 nG Z pY
lemma Db:H 218157069 (B 4094) 5:=O (M':=54093) (A':=(B 4094)) [(9,27),(8,26),(6,24)] (a1 (b4 q6)) t4
lemma z6:H 755159085 (B 4094) 6:=a5 nH (G Db Z) pZ
lemma G5:H 255651840 (B 4087) 6:=O (M':=755159085) (A':=(B 4094)) [(25,24),(24,29),(3,0),(2,5),(0,21),(0,12),(12,17),(5,20),(3,19),(2,18),(0,13)] (a2 (b5 q6)) z6
lemma u7:H 2928651 F 5:=O (M':=45771) (A':=F) [(9,21),(7,19),(6,18)] (a1 (b5 q6)) d8
lemma G6:H 3993615 (B 4094) 6:=a5 nI (G (a8 4094 (a7 u7)) Z) qA
lemma sT:H 460173312 (B 4087) 6:=O (M':=3993615) (A':=(B 4094)) [(19,21),(21,18),(18,20),(21,3),(20,28),(19,0),(18,2),(0,13),(13,27),(13,12),(12,14),(3,25),(2,24),(1,22),(0,16)] (a2 (b2 q7)) G6
lemma G7:H 528347136 (B 4023) 8:=a5 nJ (G (a9 (a1 (b2 q7)) sS) (G (a9 (a2 (b3 q7)) G5) (G (a9 (a1 (b3 q7)) sT) Z))) qB
lemma sU:H 1023660093 (B 2031) 8:=O (M':=528347136) (A':=(B 4023)) [(22,21),(22,19),(18,29),(21,20),(22,17),(21,5),(20,4),(19,3),(18,2),(17,12),(12,13),(13,0),(12,14),(5,24),(4,28),(3,27),(2,25),(0,26)] (a2 (b4 q7)) G7
lemma sV:H 1040441406 (B 2031) 8:=O (M':=528347136) (A':=(B 4023)) [(18,22),(22,21),(22,19),(18,20),(21,29),(22,17),(21,5),(20,4),(19,3),(18,2),(17,12),(13,14),(12,1),(5,24),(4,28),(3,27),(2,25),(1,26)] (a1 (b4 q7)) G7
lemma sW:H 170601 (B 2046) 7:=a5 nK Z qC
lemma sX:H 54093 (B 3582) 7:=O (M':=170601) (A':=(B 2046)) [(14,9),(11,8),(9,17),(8,15),(6,12),(2,5),(2,3)] (a2 (b5 q7)) sW
lemma sY:H 620759397 (B 4030) 7:=a5 nL (G (a8 4030 (a7 s0)) Z) qD
lemma Dc:H 170601 (B 4094) 5:=O (M':=54093) (A':=(B 4094)) [(9,17),(8,15),(9,14),(8,11),(6,12),(3,2),(2,5)] (a1 (b5 q7)) t4
lemma sZ:H 187245 (B 4094) 6:=a5 nM (G Dc (G t4 (G (a8 4094 (a7 s0)) Z))) qE
lemma Uh:a3 755161965 (B 3582) 9 []:=e8 Un (G sX Z) Sa
lemma Ui:a3 755161965 (B 4030) 9 [8726282760]:=e8 Uo (G sY Z) Sb
lemma Uj:a3 755161965 (B 4094) 9 [1090785345,8726282760]:=e8 Up (G g1 (G z6 (G sZ (G Dc (G t4 (G Db Z)))))) Sc
lemma Uk:a3 755161965 (B 4094) 9 [8726282760]:=g5 1090785345 (a2 (b2 q8)) Ui Uj
lemma Ul:a3 755161965 (B 4094) 9 []:=g5 8726282760 (a1 (b2 q8)) Uh Uk
lemma l9:H 755161965 (B 4094) 9:=m2 Ul
lemma x1:H 255651855 (B 4079) 9:=O (M':=755161965) (A':=(B 4094)) [(25,3),(3,0),(25,2),(0,5),(2,27),(0,24),(3,26),(5,29),(2,21),(2,12),(2,14),(12,17),(0,20),(3,19),(5,18),(2,13),(5,1),(3,9),(2,6),(1,8),(0,11)] (a2 (b3 q8)) l9
lemma u8:H 1835463 (B 4094) 5:=a5 nN (G (a8 4094 (a7 t5)) Z) qF
lemma x2:H 58254 F 5:=O (M':=45771) (A':=F) [(12,14),(0,8),(3,9),(0,6),(1,7),(0,2)] (a1 (b3 q8)) d8
lemma k6:H 3994575 (B 4094) 8:=a5 nO (G G6 (G u8 (G (a8 4094 (a7 x2)) (G u6 (G (a8 4094 (a7 d8)) (G t4 Z)))))) qG
lemma tA:H 15179385 (B 4093) 8:=O (M':=3994575) (A':=(B 4094)) [(18,23),(19,22),(18,20),(12,17),(13,16),(12,14),(0,11),(1,10),(2,6),(1,7),(3,9),(2,5),(1,4),(0,8)] (a2 (b4 q8)) k6
lemma Dd:H 11451115 (B 4093) 8:=O (M':=3994575) (A':=(B 4094)) [(18,23),(18,20),(12,17),(12,14),(0,11),(2,6),(3,9),(2,5),(1,7),(0,8)] (a1 (b4 q8)) k6
lemma tB:H 11451115 (B 4094) 8:=O (M':=3994575) (A':=(B 4094)) [(20,23),(14,17),(8,11),(2,5)] (a2 (b5 q8)) k6
lemma tC:H 15179385 (B 4094) 8:=O (M':=3994575) (A':=(B 4094)) [(20,23),(19,22),(14,17),(13,16),(8,11),(7,10),(2,5),(1,4)] (a1 (b5 q8)) k6
lemma tD:H 6391296 F 3:=O (M':=2405) (A':=F) [(5,0),(11,22),(0,8),(0,2),(8,21),(6,16),(5,15),(2,10),(0,9)] (a2 (b2 q9)) s0
lemma tE:H 2663040 F 3:=O (M':=2405) (A':=F) [(5,11),(5,0),(5,6),(11,21),(0,19),(0,8),(6,15),(5,13),(2,9),(0,7)] (a1 (b2 q9)) s0
lemma G8:H 3993615 F 5:=a5 nP (G u7 Z) qH
lemma tF:H 453097152 F 5:=O (M':=3993615) (A':=F) [(19,21),(19,18),(18,20),(21,28),(20,27),(19,25),(18,24),(13,16),(13,12),(12,14),(1,3),(1,0),(0,2),(3,10),(2,9),(1,7),(0,6)] (a2 (b3 q9)) G8
lemma tG:H 460175040 F 6:=a5 nQ (G tD (G tE (G tF Z))) qI
lemma G9:H 14913024 F 5:=O (M':=45771) (A':=F) [(6,7),(7,9),(6,12),(9,13),(13,23),(12,22),(0,1),(9,3),(7,21),(6,17),(3,16),(1,11),(0,10)] (a1 (b3 q9)) d8
lemma C1:H 11184768 F 5:=O (M':=45771) (A':=F) [(6,9),(9,7),(7,12),(12,23),(9,3),(7,1),(6,21),(3,19),(1,17),(0,11)] (a2 (b4 q9)) d8
lemma H0:H 436315776 F 5:=O (M':=45771) (A':=F) [(9,6),(7,13),(13,12),(12,28),(7,1),(9,3),(7,0),(6,27),(3,25),(1,16),(0,10)] (a1 (b4 q9)) d8
lemma z7:H 939757056 F 5:=O (M':=45771) (A':=F) [(6,7),(7,9),(6,12),(9,13),(13,29),(12,28),(0,1),(9,3),(7,27),(6,17),(3,16),(1,11),(0,10)] (a2 (b5 q9)) d8
lemma tH:H 460173312 F 5:=O (M':=3993615) (A':=F) [(19,21),(21,18),(18,20),(21,3),(20,28),(19,0),(18,2),(0,13),(13,27),(13,12),(12,14),(3,25),(2,24),(1,22),(0,16)] (a1 (b5 q9)) G8
lemma H1:H 1005567680 F 8:=a5 nR (G tG (G G9 (G C1 (G H0 (G z7 (G tH Z)))))) qJ
lemma De:H 1005563963 F 8:=O (M':=1005567680) (A':=F) [(24,29),(18,23),(12,17),(5,0),(5,6),(4,10),(3,9),(1,7),(0,11)] (a2 (b2 r5)) H1
lemma z8:H 771754926 F 5:=a5 nS (G C2 Z) qK
lemma H2:H 9320675 F 5:=O (M':=771754926) (A':=F) [(19,18),(18,17),(23,29),(19,11),(18,5),(17,27),(11,26),(9,13),(3,12),(3,8),(3,2),(5,25),(3,6),(2,0),(0,7),(0,1)] (a1 (b2 r5)) z8
lemma tI:H 596523235 F 6:=a5 nT (G H2 (G z4 Z)) qL
lemma H3:H 174762 F 5:=O (M':=45771) (A':=F) [(12,17),(0,11),(0,6),(3,9),(1,7),(0,5)] (a2 (b3 r5)) d8
lemma H4:H 732871403 F 8:=a5 nU (G tI (G C1 (G u7 (G d8 (G H3 (G z4 Z)))))) qM
lemma H5:H 855641331 F 5:=a5 nV (G z4 Z) qN
lemma tJ:H 869010675 (B 4079) 7:=a5 nW (G z5 (G (a8 4079 (a7 H5)) Z)) qO
lemma tK:H 419532825 F 5:=O (M':=45771) (A':=F) [(7,6),(6,13),(13,28),(9,27),(7,24),(6,16),(1,4)] (a1 (b3 r5)) d8
lemma Df:H 436314138 F 5:=O (M':=45771) (A':=F) [(7,6),(6,13),(13,12),(12,28),(9,27),(7,25),(6,16),(1,0),(0,4)] (a2 (b4 r5)) d8
lemma tL:H 104025 F 5:=O (M':=45771) (A':=F) [(13,16),(7,10),(1,4)] (a1 (b4 r5)) d8
lemma tM:H 106522 F 3:=O (M':=2405) (A':=F) [(5,16),(0,15),(2,13),(5,4),(4,11),(2,6),(2,3),(0,8),(0,1)] (a2 (b5 r5)) s0
lemma tN:H 108160 F 3:=O (M':=2405) (A':=F) [(5,16),(5,11),(2,6),(0,15),(0,8),(6,13),(5,10),(2,9),(0,7)] (a1 (b5 r5)) s0
lemma H6:H 87381 F 4:=O (M':=29127) (A':=F) [(13,16),(7,10),(1,4)] (a2 (b2 r7)) m1
lemma tO:H 128991 F 7:=a5 nX (G tL (G tM (G tN (G x2 (G H6 Z))))) qP
lemma tP:H 245499 F 7:=O (M':=128991) (A':=F) [(14,17),(8,11),(2,5)] (a1 (b2 r7)) tO
lemma Dg:H 13048945 F 5:=O (M':=771754926) (A':=F) [(22,18),(18,17),(23,29),(22,11),(18,5),(17,27),(11,26),(3,8),(9,16),(8,12),(3,10),(3,2),(5,25),(2,7),(3,6),(2,4),(0,1)] (a2 (b3 r7)) z8
lemma Dh:H 145635 F 4:=O (M':=29127) (A':=F) [(14,17),(8,11),(2,5)] (a1 (b3 r7)) m1
lemma Di:H 13581555 F 6:=a5 nY (G Dg (G H2 (G Dh Z))) qQ
lemma tQ:H 15711995 F 8:=a5 nZ (G tP (G Di (G u7 (G G9 Z)))) qR
lemma tR:H 596379875 F 5:=O (M':=771754926) (A':=F) [(27,24),(24,23),(24,9),(24,3),(23,29),(9,11),(3,5),(11,26),(9,19),(3,18),(3,8),(3,2),(5,25),(3,6),(2,0),(0,7),(0,1)] (a2 (b4 r7)) z8
lemma tS:H 869010675 F 6:=a5 oA (G H5 (G tR Z)) qS
lemma tT:H 822287473 F 5:=O (M':=771754926) (A':=F) [(11,28),(11,24),(24,17),(24,5),(17,27),(11,26),(3,8),(9,16),(8,12),(3,10),(3,2),(5,25),(2,7),(3,6),(2,4),(0,1)] (a1 (b4 r7)) z8
lemma tU:H 869219571 F 8:=a5 oB (G tS (G Di (G tT (G H2 (G Dg (G z4 (G Dh Z))))))) qT
lemma Dj:H 443129856 F 5:=O (M':=45771) (A':=F) [(7,6),(6,1),(1,0),(0,13),(13,12),(12,28),(9,27),(7,25),(6,22),(3,21),(1,19),(0,16)] (a2 (b5 r7)) d8
lemma Ab:H 6656025 F 5:=O (M':=45771) (A':=F) [(7,6),(6,13),(13,22),(9,21),(7,18),(6,16),(1,4)] (a1 (b5 r7)) d8
lemma Kf:a3 1005567739 (B 4093) 10 []:=e8 Pf (G tA (G Dd Z)) Ix
lemma Kg:a3 1005567739 (B 4094) 10 [4032]:=e8 Pg (G tB (G tC Z)) Iy
lemma Kh:a3 1005567739 (B 4079) 10 [63,4032]:=e8 Ph (G (a8 4079 (a7 De)) (G (a8 4079 (a7 H1)) (G (a8 4079 (a7 H4)) (G tJ (G (a8 4079 (a7 z7)) (G (a8 4079 (a7 H0)) (G (a8 4079 (a7 tK)) (G (a8 4079 (a7 Df)) Z)))))))) Iz
lemma Ki:a3 1005567739 F 10 [1056964608,63,4032]:=e8 Pi (G tQ (G De (G H1 (G tU (G Dj (G C1 (G u7 (G Ab (G G9 (G z7 (G d8 Z))))))))))) Ja
lemma Kj:a3 1005567739 F 10 [63,4032]:=g5 1056964608 (a2 (b2 r8)) Kh Ki
lemma Kk:a3 1005567739 F 10 [4032]:=g5 63 (a1 (b2 r8)) Kg Kj
lemma Kl:a3 1005567739 F 10 []:=g5 4032 (a2 (b3 r8)) Kf Kk
lemma y6:H 1005567739 F 10:=m2 Kl
lemma fJ:H 3185 F 3:=O (M':=455) (A':=F) [(8,11),(7,10),(2,5),(1,4)] (a1 (b3 r8)) t5
lemma fK:H 52613352561 (B 3039) 5:=a5 Wu (G (a8 3039 (a7 fJ)) Z) bB
lemma fL:H 56706990132 (B 2031) 5:=O (M':=52613352561) (A':=(B 3039)) [(30,0),(30,32),(6,34),(6,4),(4,29),(10,28),(6,26),(0,35),(4,11),(0,5),(0,2)] (a2 (b4 r8)) fK
lemma F0:H 57797509173 (B 2031) 7:=a5 Wv (G fL Z) bC
lemma fM:H 58888028214 (B 2031) 7:=O (M':=57797509173) (A':=(B 2031)) [(30,31),(24,25),(0,1)] (a1 (b4 r8)) F0
lemma fN:H 58888031670 (B 2031) 8:=a5 Ww (G fM Z) bD
lemma fO:H 58902187392 (B 2031) 8:=O (M':=58888031670) (A':=(B 2031)) [(5,23),(4,22),(2,20),(1,19)] (a2 (b5 r8)) fN
lemma fP:H 57797726261 (B 2031) 8:=a5 Wx (G F0 Z) bE
lemma fQ:H 58888249398 (B 2031) 8:=O (M':=57797726261) (A':=(B 2031)) [(30,31),(24,25),(12,13),(0,1)] (a1 (b5 r8)) fP
lemma fR:H 57811402805 (B 2031) 8:=a5 Wy (G F0 Z) bF
lemma fS:H 1056694272 (B 2039) 8:=O (M':=528347136) (A':=(B 4023)) [(24,29),(18,23),(12,17)] (a2 (b2 m9)) G7
lemma Ac:H 117440519 F 3:=O (M':=2405) (A':=F) [(0,5),(5,26),(0,25),(2,24),(5,1),(2,6),(1,11),(0,8)] (a1 (b2 m9)) s0
lemma u4:H 117440967 (B 4094) 6:=a5 Wz (G (a8 4094 (a7 Ac)) Z) bG
lemma F1:H 251659215 (B 4094) 7:=a5 Xa (G u4 Z) bH
lemma Ad:H 58902183936 (B 4087) 7:=O (M':=251659215) (A':=(B 4094)) [(25,26),(26,24),(25,9),(25,7),(27,35),(26,8),(25,6),(24,34),(1,2),(9,32),(8,31),(7,29),(6,28),(3,23),(2,22),(1,20),(0,19)] (a2 (b3 m9)) F1
lemma fT:H 49404370944 (B 4087) 6:=O (M':=755159085) (A':=(B 4094)) [(29,35),(27,33),(26,32),(24,31),(5,3),(3,2),(2,0),(0,12),(12,23),(5,21),(3,20),(2,19),(0,13)] (a1 (b3 m9)) z6
lemma fU:H 988520448 (B 4087) 6:=O (M':=3993615) (A':=(B 4094)) [(19,18),(21,2),(2,1),(21,3),(20,29),(19,0),(18,28),(1,14),(0,13),(14,27),(13,12),(12,25),(3,23),(2,22),(1,17),(0,16)] (a2 (b4 m9)) G6
lemma fV:H 64440483840 (B 4087) 6:=O (M':=755159085) (A':=(B 4094)) [(24,27),(24,26),(29,35),(27,34),(26,33),(24,32),(5,0),(0,12),(12,23),(5,22),(3,21),(2,20),(0,16)] (a1 (b4 m9)) z6
lemma fW:H 920346624 (B 4087) 6:=O (M':=721423083) (A':=(B 4094)) [(7,28),(11,6),(6,26),(11,3),(9,1),(7,5),(6,0),(5,27),(3,25),(1,29),(0,24),(11,23),(9,22),(7,20),(6,19),(5,17),(3,16),(1,14),(0,13)] (a2 (b5 m9)) Da
lemma fX:H 67628687360 (B 2039) 10:=a5 Xb (G fS (G (a9 (a1 (b5 m9)) Ad) (G (a9 (a2 (b2 n0)) fT) (G (a9 (a1 (b2 n0)) fU) (G (a9 (a2 (b3 n0)) fV) (G (a9 (a1 (b3 n0)) fW) Z)))))) bI
lemma fY:H 174762 (B 4091) 6:=O (M':=620759397) (A':=(B 4094)) [(17,5),(15,0),(13,2),(6,9),(6,8),(6,7),(5,29),(2,24),(2,3),(0,26),(0,1)] (a2 (b4 n0)) g1
lemma Ae:H 30064885788 (B 3039) 6:=a5 Xc Z bJ
lemma fZ:H 170601 (B 2043) 6:=O (M':=30064885788) (A':=(B 3039)) [(17,34),(11,9),(9,32),(12,33),(11,4),(9,2),(6,3),(4,16),(4,5),(3,14),(2,0),(0,15)] (a1 (b4 n0)) Ae
lemma gA:H 178923 (B 2043) 8:=a5 Xd (G (a9 (a2 (b5 n0)) fY) (G fZ Z)) bK
lemma gB:H 100663686 F 3:=O (M':=455) (A':=F) [(8,2),(8,7),(7,1),(2,26),(2,6),(1,0),(0,25)] (a1 (b5 n0)) t5
lemma y7:H 637536678 (B 4093) 5:=a5 Xe (G (a8 4093 (a7 gB)) Z) bL
lemma gC:H 55834578228 (B 4093) 5:=O (M':=637536678) (A':=(B 4093)) [(2,1),(5,35),(1,34),(2,32),(8,7),(7,10),(5,29),(1,26),(2,25),(1,4)] (a2 (b2 n1)) y7
lemma B5:H 56706993460 (B 4093) 7:=a5 Xf (G gC Z) bM
lemma B6:H 56720624896 (B 4093) 7:=O (M':=56706993460) (A':=(B 4093)) [(5,23),(4,22),(2,20)] (a1 (b2 n1)) B5
lemma Af:H 771754926 (B 4093) 6:=a5 Xg (G y7 (G (a8 4093 (a7 C2)) Z)) bN
lemma gD:H 664537536 (B 4093) 6:=O (M':=771754926) (A':=(B 4093)) [(24,27),(5,2),(2,1),(2,3),(1,23),(1,9),(5,20),(3,19),(2,18),(1,6)] (a2 (b3 n1)) Af
lemma gE:H 1835463 (B 4093) 5:=O (M':=1835463) (A':=(B 4094)) [(18,20),(2,6),(1,7),(0,8)] (a1 (b3 n1)) u8
lemma gF:H 9177315 (B 4093) 5:=O (M':=1835463) (A':=(B 4094)) [(18,23),(18,20),(0,11),(2,6),(2,5),(1,7),(0,8)] (a2 (b4 n1)) u8
lemma w6:H 664537575 (B 4093) 8:=a5 Xh (G gD (G gE (G y7 (G gF (G (a8 4093 (a7 x0)) Z))))) bO
lemma Ag:H 41886157287 (B 4093) 8:=O (M':=664537575) (A':=(B 4093)) [(29,35),(26,32),(25,31),(24,30)] (a1 (b4 n1)) w6
lemma gG:H 771943342 (B 3839) 8:=O (M':=3994575) (A':=(B 4094)) [(18,12),(18,0),(18,6),(12,29),(0,27),(6,26),(18,25),(12,21),(12,17),(6,19),(9,13),(6,11),(0,20),(3,14),(1,8),(0,5)] (a2 (b5 n1)) k6
lemma gH:H 771943342 (B 3967) 8:=O (M':=3994575) (A':=(B 4094)) [(20,14),(8,2),(14,29),(20,27),(2,26),(8,25),(14,21),(14,9),(9,3),(3,17),(2,19),(9,13),(8,7),(7,1),(2,11),(1,18),(3,12),(2,6),(1,0),(0,5)] (a1 (b5 n1)) k6
lemma Ah:H 233016 F 5:=O (M':=45771) (A':=F) [(12,13),(13,17),(12,16),(0,11),(1,10),(1,6),(0,7),(3,9),(1,5),(0,4)] (a2 (b2 n2)) d8
lemma gI:H 3728256 F 5:=O (M':=45771) (A':=F) [(9,7),(7,12),(12,21),(9,3),(7,1),(6,20),(3,19),(1,14),(0,8)] (a1 (b2 n2)) d8
lemma Ai:H 3994575 F 7:=a5 Xi (G gI (G u7 (G x2 (G d8 Z)))) bP
lemma gJ:H 771943342 F 7:=O (M':=3994575) (A':=F) [(20,14),(8,2),(14,29),(20,27),(2,26),(8,25),(14,21),(14,9),(9,3),(3,17),(2,19),(9,13),(8,7),(7,1),(2,11),(1,18),(3,12),(2,6),(1,0),(0,5)] (a2 (b3 n2)) Ai
lemma gK:H 664537536 F 5:=O (M':=771754926) (A':=F) [(24,27),(5,2),(2,1),(2,3),(1,23),(1,9),(5,20),(3,19),(2,18),(1,6)] (a1 (b3 n2)) z8
lemma gL:H 937168320 F 6:=a5 Xj (G gK Z) bQ
lemma gM:H 1040191422 F 6:=O (M':=937168320) (A':=F) [(24,27),(9,5),(9,4),(9,3),(3,2),(9,6),(6,1),(5,23),(4,22),(3,18),(2,20),(1,19)] (a2 (b4 n2)) gL
lemma Aj:H 369188886 F 4:=O (M':=29127) (A':=F) [(7,6),(6,13),(13,12),(12,28),(8,26),(7,25),(6,16),(1,0),(0,4)] (a1 (b4 n2)) m1
lemma gN:H 469876764 F 5:=O (M':=45771) (A':=F) [(3,0),(1,13),(0,12),(13,28),(12,27),(3,26),(1,16),(0,14),(1,7),(3,9),(0,6),(1,4),(0,2)] (a2 (b5 n2)) d8
lemma gO:H 116508 F 5:=O (M':=45771) (A':=F) [(13,16),(12,14),(1,10),(0,8),(1,7),(3,9),(0,6),(1,4),(0,2)] (a1 (b5 n2)) d8
lemma Km:a3 1040445374 (B 3839) 9 []:=e8 Pj (G gG Z) Jb
lemma Kn:a3 1040445374 (B 3967) 9 [4363141380]:=e8 Pk (G gH Z) Jc
lemma Ko:a3 1040445374 F 9 [2181570690,4363141380]:=e8 Pl (G z7 (G Ah (G gJ (G Df (G gM (G Aj (G H0 (G gN (G gO Z))))))))) Jd
lemma Kp:a3 1040445374 F 9 [4363141380]:=g5 2181570690 (a2 (b2 n3)) Kn Ko
lemma Kq:a3 1040445374 F 9 []:=g5 4363141380 (a1 (b2 n3)) Km Kp
lemma F2:H 1040445374 F 9:=m2 Kq
lemma F3:H 234939264 F 5:=O (M':=45771) (A':=F) [(9,7),(9,6),(7,13),(13,12),(12,27),(9,3),(7,1),(7,0),(6,26),(3,25),(1,14),(0,8)] (a2 (b3 n3)) d8
lemma j8:H 234939278 (B 4093) 7:=a5 Xk (G (a8 4093 (a7 F3)) (G (a8 4093 (a7 x2)) (G (a8 4093 (a7 C2)) Z))) bR
lemma Ak:H 738380544 F 5:=O (M':=45771) (A':=F) [(6,9),(6,12),(9,13),(13,29),(12,27),(9,3),(0,1),(7,26),(6,17),(3,14),(1,11),(0,8)] (a1 (b3 n3)) d8
lemma gP:H 771943342 (B 4093) 8:=a5 Xl (G j8 (G (a8 4093 (a7 Ak)) (G (a8 4093 (a7 H3)) (G y7 Z)))) bS
lemma gQ:H 49404373888 (B 4093) 8:=O (M':=771943342) (A':=(B 4093)) [(29,35),(27,33),(26,32),(25,31),(5,23),(3,21),(2,20),(1,19)] (a2 (b4 n3)) gP
lemma y8:H 1056698240 F 9:=O (M':=1040445374) (A':=F) [(5,23),(4,22),(3,21),(2,20),(1,19)] (a1 (b4 n3)) F2
lemma Al:H 889195893 F 6:=a5 Xm (G x0 Z) bT
lemma Am:H 352407573 F 4:=O (M':=29127) (A':=F) [(7,6),(6,13),(13,28),(8,26),(7,24),(6,16),(1,4)] (a2 (b5 n3)) m1
lemma gR:H 620910949 F 5:=O (M':=3993615) (A':=F) [(18,0),(0,12),(12,29),(18,26),(0,24),(18,17),(17,20),(0,11),(12,2),(2,8),(12,14),(11,19),(8,1),(2,13),(1,21),(2,6),(2,3),(1,5),(0,15)] (a1 (b5 n3)) G8
lemma An:H 203889 F 4:=O (M':=29127) (A':=F) [(14,17),(13,16),(8,11),(7,10),(2,5),(1,4)] (a2 (b2 n4)) m1
lemma gS:H 889412981 F 7:=a5 Xn (G Al (G Am (G gR (G An Z)))) bU
lemma gT:H 170601 (B 2047) 5:=O (M':=54093) (A':=(B 4094)) [(3,17),(9,12),(0,11),(3,14),(2,5),(0,8)] (a1 (b2 n4)) t4
lemma gU:H 1023663997 (B 2047) 9:=a5 Xo (G (a8 2047 (a7 gS)) (G (a8 2047 (a7 Ah)) (G gT (G (a8 2047 (a7 x0)) (G (a8 2047 (a7 z7)) Z))))) bV
lemma gV:H 7518027783 (B 4063) 6:=O (M':=620759397) (A':=(B 4094)) [(0,2),(0,5),(2,32),(5,31),(0,30),(0,24),(5,26),(2,29),(0,20),(5,19),(2,18),(5,1),(2,6),(1,8),(0,11)] (a2 (b3 n4)) g1
lemma F4:H 7518027783 F 5:=O (M':=45771) (A':=F) [(15,32),(13,31),(12,30),(9,20),(7,19),(6,18),(2,3)] (a1 (b3 n4)) d8
lemma B7:H 119275527 F 5:=O (M':=45771) (A':=F) [(15,26),(13,25),(12,24),(9,20),(7,19),(6,18),(2,3)] (a2 (b4 n4)) d8
lemma gW:H 6544687104 F 3:=O (M':=2405) (A':=F) [(5,8),(5,2),(2,6),(11,32),(8,31),(6,26),(5,25),(2,20),(0,19)] (a1 (b4 n4)) s0
lemma gX:H 5452595205 F 3:=O (M':=2405) (A':=F) [(5,8),(5,2),(11,32),(8,30),(2,26),(5,24),(2,6)] (a2 (b5 n4)) s0
lemma Ao:H 6543114246 F 3:=O (M':=2405) (A':=F) [(5,8),(5,2),(11,32),(8,31),(2,26),(5,25),(2,6),(0,1)] (a1 (b5 n4)) s0
lemma gY:H 7635468295 F 6:=a5 Xp (G F4 (G B7 (G gW (G gX (G Ao Z))))) bW
lemma Ap:H 391905303 F 6:=O (M':=889195893) (A':=F) [(4,0),(25,2),(4,5),(0,28),(4,24),(5,26),(2,29),(0,22),(4,20),(5,19),(2,18),(5,1),(4,10),(2,6),(1,8),(0,11)] (a2 (b2 n5)) Al
lemma gZ:H 23997186048 F 5:=O (M':=117440967) (A':=F) [(25,24),(25,7),(26,8),(25,6),(24,34),(1,2),(8,32),(7,31),(6,28),(2,22),(1,20),(0,19)] (a1 (b2 n5)) e4
lemma Aq:H 23991418902 F 5:=O (M':=117440967) (A':=F) [(25,24),(25,7),(26,8),(25,6),(24,34),(8,32),(7,31),(6,28),(1,0),(0,4)] (a2 (b3 n5)) e4
lemma B8:H 352322901 F 4:=a5 Xq (G s1 Z) bX
lemma hB:H 374865942 F 4:=O (M':=352322901) (A':=F) [(0,2),(0,25),(4,28),(0,24),(2,26),(4,22),(0,20),(2,19),(4,10),(2,6),(0,8),(0,1)] (a1 (b3 n5)) B8
lemma hC:H 21480079380 F 3:=O (M':=2405) (A':=F) [(6,11),(11,34),(0,32),(6,22),(5,20),(0,8),(0,4)] (a2 (b4 n5)) s0
lemma hE:H 6444023814 F 3:=O (M':=2405) (A':=F) [(0,6),(6,5),(5,11),(11,32),(0,31),(6,20),(5,19),(0,8),(0,1)] (a1 (b4 n5)) s0
lemma hG:H 23997186070 F 6:=a5 Xr (G gZ (G Aq (G hB (G hC (G hE Z))))) bY
lemma hH:H 25087967232 F 6:=O (M':=251659215) (A':=F) [(26,24),(25,27),(25,7),(27,34),(26,8),(25,6),(24,9),(1,0),(0,3),(9,32),(8,31),(7,30),(6,28),(3,22),(2,20),(1,19),(0,18)] (a2 (b5 n5)) k7
lemma hI:H 22900899861 F 5:=O (M':=117440967) (A':=F) [(24,7),(26,8),(25,34),(24,6),(8,32),(7,30),(6,28),(1,4)] (a1 (b5 n5)) e4
lemma Ar:H 22554083349 F 5:=O (M':=45771) (A':=F) [(13,15),(7,9),(15,34),(13,32),(12,30),(9,22),(7,20),(6,18),(1,4),(1,3),(1,2)] (a2 (b2 n6)) d8
lemma w7:H 25087967255 F 8:=a5 Xs (G gY (G Ap (G hG (G hH (G hI (G Ar (G Aq (G F4 (G B7 Z))))))))) bZ
lemma F5:H 25087967232 (B 4087) 7:=O (M':=251659215) (A':=(B 4094)) [(26,24),(25,27),(25,7),(27,34),(26,8),(25,6),(24,9),(1,0),(0,3),(9,32),(8,31),(7,30),(6,28),(3,22),(2,20),(1,19),(0,18)] (a1 (b2 n6)) F1
lemma F6:H 385877463 F 6:=a5 Xt (G e4 (G B8 Z)) cA
lemma F7:H 117469639 F 6:=O (M':=251659215) (A':=F) [(14,3),(3,27),(9,13),(6,25),(3,12),(1,8),(0,26)] (a2 (b3 n6)) k7
lemma As:H 385971671 F 7:=a5 Xu (G F6 (G F7 (G Aj (G H6 Z)))) cB
lemma hJ:H 25087968704 F 7:=O (M':=385971671) (A':=F) [(24,13),(1,26),(0,14),(6,34),(14,32),(13,31),(12,30),(8,4),(7,28),(6,16),(4,22),(2,20),(1,19),(0,18)] (a1 (b3 n6)) As
lemma At:H 23991420310 F 6:=O (M':=385877463) (A':=F) [(6,0),(0,24),(24,34),(7,28),(6,32),(4,8),(1,26),(0,31)] (a2 (b4 n6)) F6
lemma hO:H 22548579669 F 5:=O (M':=117440967) (A':=F) [(25,26),(26,34),(25,32),(24,30),(7,10),(1,4)] (a1 (b4 n6)) e4
lemma hQ:H 7516193223 F 5:=O (M':=117440967) (A':=F) [(26,32),(25,31),(24,30)] (a2 (b5 n6)) e4
lemma Au:H 25087968727 F 9:=a5 Xv (G w7 (G hJ (G F6 (G At (G hO (G hQ Z)))))) cC
lemma hU:H 56706993460 F 5:=O (M':=855641331) (A':=F) [(24,6),(6,0),(0,25),(6,7),(6,1),(25,35),(24,34),(1,28),(1,4),(7,32),(6,26),(0,29),(4,11),(0,5),(1,8),(0,2)] (a1 (b5 n6)) H5
lemma Av:H 58888031670 F 7:=a5 Xw (G At (G Dp (G hU Z))) cD
lemma hV:H 58902187392 F 7:=O (M':=58888031670) (A':=F) [(5,23),(4,22),(2,20),(1,19)] (a2 (b2 n7)) Av
lemma Kr:a3 59992968695 (B 4063) 10 []:=e8 Pm (G Cw (G gV Z)) Je
lemma Ks:a3 59992968695 (B 4079) 10 [67645734912]:=e8 Pn (G C0 (G (a8 4079 (a7 w7)) Z)) Jf
lemma Kt:a3 59992968695 (B 4087) 10 [1056964608,67645734912]:=e8 Po (G F5 (G Ad Z)) Jg
lemma Ku:a3 59992968695 F 10 [16515072,1056964608,67645734912]:=e8 Pp (G Au (G Av (G Cy (G x0 (G Cx (G hV Z)))))) Jh
lemma Kv:a3 59992968695 F 10 [1056964608,67645734912]:=g5 16515072 (a1 (b2 n7)) Kt Ku
lemma Kw:a3 59992968695 F 10 [67645734912]:=g5 1056964608 (a2 (b3 n7)) Ks Kv
lemma Kx:a3 59992968695 F 10 []:=g5 67645734912 (a1 (b3 n7)) Kr Kw
lemma hW:H 59992968695 F 10:=m2 Kx
lemma hX:H 3728256 (B 3583) 6:=O (M':=620759397) (A':=(B 4094)) [(21,20),(21,19),(21,5),(20,29),(19,11),(11,0),(5,24),(5,6),(11,15),(0,26),(0,8),(6,14),(5,13),(2,9),(0,7)] (a2 (b4 n7)) g1
lemma hY:H 783998976 (B 4087) 6:=O (M':=755159085) (A':=(B 4094)) [(24,25),(5,3),(3,2),(2,0),(0,12),(12,23),(5,21),(3,20),(2,19),(0,13)] (a1 (b4 n7)) z6
lemma hZ:H 738380544 (B 4091) 6:=O (M':=620759397) (A':=(B 4094)) [(24,27),(5,0),(0,6),(6,17),(5,15),(2,14),(0,9)] (a2 (b5 n7)) g1
lemma iA:H 2928651 (B 4091) 6:=O (M':=620759397) (A':=(B 4094)) [(21,18),(21,24),(19,26),(18,29),(0,15),(2,13),(5,12),(5,3),(3,6),(2,1),(1,8),(0,11)] (a1 (b5 n7)) g1
lemma iB:H 183040 F 3:=O (M':=2405) (A':=F) [(5,0),(0,6),(6,17),(5,15),(2,14),(0,9)] (a2 (b2 n8)) s0
lemma Aw:H 187245 F 5:=a5 Xx (G iB (G s0 Z)) cE
lemma iC:H 218157901 F 5:=O (M':=187245) (A':=F) [(17,27),(11,26),(9,14),(5,24),(3,12),(2,6)] (a1 (b2 n8)) Aw
lemma iD:H 251719695 F 5:=O (M':=187245) (A':=F) [(12,17),(15,14),(17,27),(15,0),(14,3),(3,5),(12,2),(5,26),(2,25),(0,24),(3,13),(5,1),(3,6),(2,9),(1,11),(0,8)] (a2 (b3 n8)) Aw
lemma u5:H 251720655 F 8:=a5 Xy (G F7 (G k7 (G d8 (G F3 (G iC (G iD (G x2 (G Ac Z)))))))) cF
lemma Ky:a3 801045487 (B 3575) 10 []:=e8 Pq (G (a9 (a1 (b3 n8)) hX) Z) Ji
lemma Kz:a3 801045487 (B 4087) 10 [8726282760]:=e8 Pr (G (a8 4087 (a7 H4)) (G (a8 4087 (a7 Ai)) (G hY (G G5 (G (a8 4087 (a7 B7)) (G (a8 4087 (a7 C1)) Z)))))) Jj
lemma La:a3 801045487 (B 4087) 10 []:=g5 8726282760 (a2 (b4 n8)) Ky Kz
lemma Lb:a3 801045487 (B 4091) 10 [16515072]:=e8 Ps (G hZ (G iA Z)) Jk
lemma Lc:a3 801045487 F 10 [258048,16515072]:=e8 Pt (G u5 (G H4 (G x0 (G Ak (G H3 Z))))) Jl
lemma Ld:a3 801045487 F 10 [16515072]:=g5 258048 (a1 (b4 n8)) Lb Lc
lemma Le:a3 801045487 F 10 []:=g5 16515072 (a2 (b5 n8)) La Ld
lemma F8:H 801045487 F 10:=m2 Le
lemma Ax:H 65514495869 F 10:=O (M':=801045487) (A':=F) [(25,27),(25,26),(29,35),(27,34),(26,33),(25,32),(24,30),(19,22),(13,16),(7,10),(1,4)] (a1 (b5 n8)) F8
lemma iE:H 55834787892 (B 3039) 5:=a5 Xz Z cG
lemma iF:H 64424755260 (B 3039) 8:=a5 Ya (G Ae (G iE Z)) cH
lemma iG:H 357826581 (B 4079) 5:=O (M':=1835463) (A':=(B 4094)) [(1,2),(2,19),(19,28),(18,20),(0,26),(1,24),(2,22),(1,7),(2,6),(1,4),(0,8)] (a2 (b2 n9)) u8
lemma iH:H 1365 F 3:=O (M':=455) (A':=F) [(7,10),(1,4)] (a1 (b2 n9)) t5
lemma iI:H 352322901 (B 4094) 5:=a5 Yb (G (a8 4094 (a7 iH)) Z) cI
lemma iJ:H 374865942 (B 4079) 5:=O (M':=352322901) (A':=(B 4094)) [(0,2),(0,25),(4,28),(0,24),(2,26),(4,22),(0,20),(2,19),(4,10),(2,6),(0,8),(0,1)] (a2 (b3 n9)) iI
lemma iK:H 391905303 (B 3055) 8:=a5 Yc (G (a9 (a1 (b3 n9)) iG) (G (a9 (a2 (b4 n9)) iJ) Z)) cJ
lemma iL:H 511303680 (B 3071) 7:=O (M':=234939278) (A':=(B 4093)) [(8,2),(8,7),(7,13),(13,25),(2,1),(1,9),(14,27),(13,3),(9,28),(8,22),(7,21),(3,20),(2,19),(1,16)] (a1 (b4 n9)) j8
lemma Ay:H 647498112 (B 3967) 5:=O (M':=1835463) (A':=(B 4094)) [(20,8),(8,18),(20,6),(18,29),(0,19),(8,7),(7,1),(6,26),(2,25),(1,23),(0,11)] (a2 (b5 n9)) u8
lemma Az:H 119275968 (B 3967) 5:=O (M':=29127) (A':=(B 4094)) [(8,14),(2,6),(8,0),(0,12),(14,26),(6,25),(12,24),(8,7),(7,1),(6,13),(2,20),(1,19),(0,18)] (a1 (b5 n9)) u6
lemma F9:H 664537536 (B 3959) 7:=a5 Yd (G (a9 (a2 (b2 j9)) Ay) (G (a9 (a1 (b2 j9)) Az) Z)) cK
lemma iM:H 64440241920 (B 3063) 7:=O (M':=664537536) (A':=(B 3959)) [(25,24),(24,26),(29,35),(26,34),(25,33),(24,32),(19,22),(18,21),(7,10),(6,9)] (a2 (b3 j9)) F9
lemma iN:H 822086769 (B 3071) 5:=O (M':=637536678) (A':=(B 4093)) [(11,28),(24,5),(11,26),(8,10),(6,2),(5,25),(2,7),(2,4),(0,1)] (a1 (b3 j9)) y7
lemma Ba:H 889195893 (B 3071) 7:=a5 Ye (G iN (G (a8 3071 (a7 B8)) Z)) cL
lemma iO:H 391905303 (B 3071) 7:=O (M':=889195893) (A':=(B 3071)) [(4,0),(25,2),(4,5),(0,28),(4,24),(5,26),(2,29),(0,22),(4,20),(5,19),(2,18),(5,1),(4,10),(2,6),(1,8),(0,11)] (a2 (b4 j9)) Ba
lemma iP:H 7456512 (B 4091) 6:=O (M':=620759397) (A':=(B 4094)) [(22,21),(21,20),(22,26),(21,24),(20,29),(2,16),(2,8),(0,6),(8,11),(6,15),(5,14),(2,10),(0,9)] (a1 (b4 j9)) g1
lemma iQ:H 436314138 (B 4091) 6:=O (M':=620759397) (A':=(B 4094)) [(28,26),(26,24),(26,27),(24,29),(24,25),(2,0),(2,5),(0,16),(5,15),(2,13),(5,4),(4,8),(2,6),(2,3),(0,11),(0,1)] (a2 (b5 j9)) g1
lemma iR:H 822287473 (B 3071) 6:=O (M':=771754926) (A':=(B 4093)) [(11,28),(11,24),(24,17),(24,5),(17,27),(11,26),(3,8),(9,16),(8,12),(3,10),(3,2),(5,25),(2,7),(3,6),(2,4),(0,1)] (a1 (b5 j9)) Af
lemma iS:H 889412981 (B 3071) 8:=a5 Yf (G Ba (G iR (G (a8 3071 (a7 Am)) (G (a8 3071 (a7 An)) (G (a8 3071 (a7 H6)) Z))))) cM
lemma iT:H 30072227584 (B 4093) 7:=O (M':=234939278) (A':=(B 4093)) [(2,3),(3,1),(1,34),(2,33),(3,32),(2,26),(1,27),(3,25),(2,14),(14,13),(13,22),(1,8),(8,7),(7,21),(3,20),(2,16),(1,10)] (a2 (b2 o1)) j8
lemma G0:H 855641331 (B 3071) 7:=O (M':=56706993460) (A':=(B 4093)) [(25,24),(25,7),(25,5),(7,11),(11,6),(25,29),(24,35),(11,4),(4,1),(7,28),(6,34),(5,2),(4,8),(2,0),(1,26),(0,32)] (a1 (b2 o1)) B5
lemma Bb:H 237177 (B 3071) 7:=O (M':=234939278) (A':=(B 4093)) [(17,27),(16,9),(9,11),(12,10),(12,3),(11,26),(10,8),(9,14),(8,6),(6,5),(6,2),(5,25),(2,7),(3,13),(2,4),(0,1)] (a2 (b3 o1)) j8
lemma iU:H 22548579669 (B 4094) 6:=O (M':=117440967) (A':=(B 4094)) [(25,26),(26,34),(25,32),(24,30),(7,10),(1,4)] (a1 (b3 o1)) u4
lemma Bc:H 23991418902 (B 4094) 6:=O (M':=117440967) (A':=(B 4094)) [(25,24),(25,7),(26,8),(25,6),(24,34),(8,32),(7,31),(6,28),(1,0),(0,4)] (a2 (b4 o1)) u4
lemma Bd:H 486658077 (B 3071) 7:=O (M':=234939278) (A':=(B 4093)) [(8,28),(8,2),(14,27),(8,24),(8,3),(9,16),(8,12),(4,7),(3,13),(2,25),(0,1)] (a1 (b4 o1)) j8
lemma iV:H 503439390 (B 3071) 7:=O (M':=234939278) (A':=(B 4093)) [(8,9),(14,27),(9,28),(8,16),(4,7),(3,13),(2,25)] (a2 (b5 o1)) j8
lemma iW:H 64440487680 (B 3071) 8:=O (M':=3994575) (A':=(B 4094)) [(2,8),(8,18),(20,0),(2,12),(20,6),(0,35),(18,34),(2,21),(2,3),(14,9),(9,33),(12,32),(0,19),(0,1),(9,13),(8,7),(7,23),(6,22),(3,17),(2,16),(1,11),(0,10)] (a1 (b5 o1)) k6
lemma iX:H 56922213749 (B 3071) 8:=O (M':=664537575) (A':=(B 4093)) [(6,0),(18,35),(0,34),(6,32),(24,30),(11,22),(18,29),(11,19),(7,10),(6,25),(5,20),(1,8),(1,4),(0,26)] (a2 (b2 o5)) w6
lemma y9:H 16110120975 (B 4063) 9:=O (M':=755161965) (A':=(B 4094)) [(3,0),(3,2),(0,5),(5,33),(2,32),(3,31),(0,30),(2,27),(0,24),(3,26),(5,29),(2,21),(2,12),(2,14),(12,17),(0,20),(3,19),(5,18),(2,13),(5,1),(3,9),(2,6),(1,8),(0,11)] (a1 (b2 o5)) l9
lemma iY:H 2928651 (B 3583) 6:=O (M':=620759397) (A':=(B 4094)) [(21,18),(21,5),(19,11),(18,29),(11,0),(5,6),(6,24),(11,15),(5,13),(6,12),(5,3),(3,2),(2,1),(1,8),(0,26)] (a2 (b3 o5)) g1
lemma iZ:H 14913024 (B 3583) 6:=O (M':=620759397) (A':=(B 4094)) [(23,29),(22,11),(21,5),(5,24),(5,0),(11,26),(0,8),(0,2),(8,17),(6,16),(5,15),(2,10),(0,9)] (a1 (b3 o5)) g1
lemma jA:H 32723435520 (B 4087) 7:=O (M':=251659215) (A':=(B 4094)) [(25,24),(25,7),(27,9),(26,8),(25,6),(24,34),(1,3),(1,2),(9,33),(8,32),(7,31),(6,28),(3,22),(2,21),(1,20),(0,19)] (a2 (b4 o5)) F1
lemma jB:H 58254 (B 4091) 6:=O (M':=620759397) (A':=(B 4094)) [(15,14),(14,13),(15,0),(14,5),(13,2),(9,6),(6,11),(6,8),(6,7),(5,3),(3,24),(2,29),(0,26),(0,1)] (a1 (b4 o5)) g1
lemma jC:H 45771 (B 4091) 6:=O (M':=620759397) (A':=(B 4094)) [(15,12),(15,0),(13,2),(12,5),(0,9),(9,24),(2,7),(7,26),(5,29),(5,3),(3,6),(2,1),(1,8),(0,11)] (a2 (b5 o5)) g1
lemma jD:H 54093 (B 4091) 5:=O (M':=54093) (A':=(B 4094)) [(2,12),(0,15),(3,14),(3,6),(2,9),(0,8)] (a1 (b5 o5)) t4
lemma G1:H 62415 (B 4091) 8:=a5 Yg (G jB (G jC (G jD Z))) cN
lemma jE:H 58254 (B 3583) 6:=O (M':=620759397) (A':=(B 4094)) [(14,13),(15,0),(14,24),(13,6),(0,9),(9,2),(6,26),(6,8),(6,7),(3,5),(2,29),(0,11),(0,1)] (a2 (b2 o7)) g1
lemma jF:H 45771 (B 3583) 6:=O (M':=620759397) (A':=(B 4094)) [(15,13),(15,0),(13,6),(12,24),(9,5),(5,7),(7,11),(6,29),(5,3),(3,2),(2,1),(1,8),(0,26)] (a1 (b2 o7)) g1
lemma jG:H 54093 (B 3583) 5:=O (M':=54093) (A':=(B 4094)) [(12,6),(6,3),(0,15),(6,9),(3,2),(2,14),(0,8)] (a2 (b3 o7)) t4
lemma Be:H 62415 (B 3583) 8:=a5 Yh (G jE (G jF (G jG Z))) cO
lemma G2:H 255651855 (B 3839) 9:=O (M':=755161965) (A':=(B 4094)) [(25,6),(6,5),(6,11),(5,29),(17,21),(6,9),(12,27),(11,20),(9,19),(5,18),(6,13),(5,1),(3,14),(1,8),(0,26)] (a1 (b3 o7)) l9
lemma jH:H 7516193223 (B 3839) 6:=O (M':=117440967) (A':=(B 4094)) [(0,32),(6,31),(24,30),(6,25),(1,8),(0,26)] (a2 (b4 o7)) u4
lemma jI:H 117440967 (B 3839) 6:=O (M':=117440967) (A':=(B 4094)) [(6,25),(1,8),(0,26)] (a1 (b4 o7)) u4
lemma jJ:H 30064887580 (B 4093) 7:=O (M':=234939278) (A':=(B 4093)) [(2,3),(2,1),(3,34),(1,33),(2,32),(14,13),(13,16),(8,7),(7,10),(1,26),(3,27),(2,25),(1,4)] (a2 (b5 o7)) j8
lemma jK:H 41886157248 (B 3959) 7:=O (M':=664537536) (A':=(B 3959)) [(29,35),(26,32),(25,31),(24,30)] (a1 (b5 o7)) F9
lemma jL:H 23997186048 (B 4087) 6:=O (M':=117440967) (A':=(B 4094)) [(25,24),(25,7),(26,8),(25,6),(24,34),(1,2),(8,32),(7,31),(6,28),(2,22),(1,20),(0,19)] (a2 (b2 o8)) u4
lemma jM:H 40812153216 (B 3967) 5:=O (M':=1835463) (A':=(B 4094)) [(20,8),(8,18),(20,6),(18,35),(0,19),(8,7),(7,1),(6,32),(2,31),(1,23),(0,11)] (a1 (b2 o8)) u8
lemma jN:H 369098774 F 3:=O (M':=455) (A':=F) [(7,8),(8,28),(7,26),(6,25),(1,0),(0,4)] (a2 (b3 o8)) t5
lemma jO:H 369100182 (B 4094) 5:=a5 Yi (G (a8 4094 (a7 jN)) Z) cP
lemma jP:H 374867328 (B 4087) 5:=O (M':=369100182) (A':=(B 4094)) [(4,22),(2,20),(1,19)] (a1 (b3 o8)) jO
lemma jQ:H 15267266574 (B 3966) 5:=a5 Yj (G (a8 3966 (a7 Ao)) Z) cQ
lemma jR:H 7635468288 (B 3959) 5:=O (M':=15267266574) (A':=(B 3966)) [(30,33),(24,27),(2,1),(1,3),(3,20),(2,19),(1,18)] (a2 (b4 o8)) jQ
lemma jS:H 7518028224 (B 3967) 5:=O (M':=29127) (A':=(B 4094)) [(8,14),(2,6),(8,0),(0,12),(14,32),(6,31),(12,30),(8,7),(7,1),(6,13),(2,20),(1,19),(0,18)] (a1 (b4 o8)) u6
lemma jT:H 59992968640 (B 3959) 10:=a5 Yk (G jK (G F9 (G (a9 (a2 (b5 o8)) jL) (G (a9 (a1 (b5 o8)) jM) (G (a9 (a2 (b2 p0)) jP) (G jR (G (a9 (a2 (b2 j9)) Ay) (G (a9 (a1 (b2 j9)) Az) (G (a9 (a1 (b2 p0)) jS) Z))))))))) cR
lemma Bf:H 62415 (B 3967) 7:=O (M':=234939278) (A':=(B 4093)) [(6,0),(12,27),(12,9),(12,3),(9,14),(0,26),(0,8),(6,2),(3,13),(2,25),(0,7),(0,1)] (a2 (b3 p0)) j8
lemma jU:H 352321557 F 3:=O (M':=455) (A':=F) [(7,8),(8,28),(7,26),(6,24),(1,4)] (a1 (b3 p0)) t5
lemma jV:H 22900899861 (B 3055) 6:=a5 Yl (G (a8 3055 (a7 jU)) Z) cS
lemma jW:H 117440967 (B 3965) 6:=O (M':=22900899861) (A':=(B 3055)) [(7,6),(8,32),(25,34),(6,30),(8,26),(7,28),(6,24),(1,4)] (a2 (b4 p0)) jV
lemma jX:H 637689894 (B 3966) 5:=a5 Ym Z cT
lemma jY:H 184595136 (B 3965) 5:=O (M':=637689894) (A':=(B 3966)) [(27,14),(24,17),(17,15),(15,26),(14,12),(13,25),(12,29),(2,1),(1,5),(5,9),(2,7),(1,6)] (a1 (b4 p0)) jX
lemma jZ:H 29127 (B 4093) 5:=O (M':=29127) (A':=(B 4094)) [(12,14),(2,6),(1,7),(0,8)] (a2 (b5 p0)) u6
lemma kA:H 234881934 (B 3967) 5:=O (M':=29127) (A':=(B 4094)) [(8,2),(14,27),(2,26),(8,25),(2,13),(8,7),(7,1),(2,9),(1,12),(2,6),(1,0),(0,3)] (a1 (b5 p0)) u6
lemma kB:H 251720655 (B 3965) 9:=a5 Yn (G (a9 (a2 (b2 p3)) j8) (G (a9 (a1 (b2 p3)) Bf) (G jW (G jY (G (a8 3965 (a7 F3)) (G (a9 (a2 (b3 p3)) jZ) (G (a8 3965 (a7 x2)) (G (a9 (a1 (b3 p3)) kA) (G (a8 3965 (a7 d8)) Z))))))))) cU
lemma kC:H 637536678 (B 3967) 5:=O (M':=1835463) (A':=(B 4094)) [(8,2),(20,29),(2,26),(8,25),(2,19),(8,7),(7,1),(2,11),(1,18),(2,6),(1,0),(0,5)] (a2 (b4 p3)) u8
lemma kD:H 654313959 (B 3966) 8:=a5 Yo (G (a9 (a1 (b4 p3)) u4) (G (a9 (a2 (b5 p3)) Cz) (G (a9 (a1 (b5 p3)) kC) Z))) cV
lemma kE:H 178923 (B 3967) 7:=O (M':=234939278) (A':=(B 4093)) [(12,11),(17,27),(12,6),(12,9),(12,3),(11,26),(9,14),(6,5),(6,8),(6,2),(5,25),(3,13),(2,0),(0,7),(0,1)] (a2 (b2 p4)) j8
lemma kF:H 41886157287 (B 3967) 8:=O (M':=664537575) (A':=(B 4093)) [(18,35),(0,32),(6,31),(24,30),(18,29),(11,19),(6,25),(5,20),(1,8),(0,26)] (a1 (b2 p4)) w6
lemma kG:H 49392315310 (B 3967) 8:=O (M':=3994575) (A':=(B 4094)) [(20,14),(8,2),(14,35),(20,33),(2,32),(8,31),(14,21),(14,9),(9,3),(3,17),(2,19),(9,13),(8,7),(7,1),(2,11),(1,18),(3,12),(2,6),(1,0),(0,5)] (a2 (b3 p4)) k6
lemma kH:H 784001920 (B 3967) 8:=O (M':=3994575) (A':=(B 4094)) [(20,14),(20,8),(14,2),(2,18),(8,12),(20,6),(18,29),(8,21),(14,9),(9,3),(12,27),(0,19),(9,13),(8,7),(7,1),(6,26),(3,25),(2,23),(1,17),(0,11)] (a1 (b3 p4)) k6
lemma kI:H 664537575 (B 3967) 8:=O (M':=664537575) (A':=(B 4093)) [(18,29),(11,19),(6,25),(5,20),(1,8),(0,26)] (a2 (b4 p4)) w6
lemma kJ:H 25087967255 (B 4023) 9:=a5 Yp (G (a9 (a1 (b4 p4)) F5) (G (a8 4023 (a7 F4)) (G (a8 4023 (a7 B7)) (G (a8 4023 (a7 Ar)) Z)))) cW
lemma G3:H 755161965 (B 4031) 9:=O (M':=755161965) (A':=(B 4094)) [(17,27),(11,26),(9,14),(5,24),(3,12),(2,6)] (a2 (b5 p4)) l9
lemma kK:H 50478382063 F 10:=O (M':=801045487) (A':=F) [(29,35),(27,33),(26,32),(25,31),(24,30)] (a1 (b5 p4)) F8
lemma Bg:H 32723558400 F 8:=O (M':=251720655) (A':=F) [(25,27),(27,26),(26,24),(27,9),(26,8),(25,6),(24,34),(6,1),(1,0),(0,13),(13,12),(12,33),(9,32),(8,31),(7,28),(6,22),(3,21),(2,20),(1,19),(0,16)] (a2 (b2 p5)) u5
lemma kL:H 23991420310 (B 4094) 7:=a5 Yq (G Bc Z) cX
lemma kM:H 23997187456 (B 4087) 7:=O (M':=23991420310) (A':=(B 4094)) [(4,22),(2,20),(1,19)] (a1 (b2 p5)) kL
lemma kN:H 25087968704 (B 4087) 8:=a5 Yr (G F5 Z) cY
lemma kO:H 477216768 F 5:=O (M':=45771) (A':=F) [(3,0),(3,9),(3,6),(1,13),(0,12),(13,28),(12,27),(9,26),(7,22),(6,21),(3,20),(1,16),(0,14)] (a2 (b3 p5)) d8
lemma kP:H 374956032 (B 4087) 5:=O (M':=29127) (A':=(B 4094)) [(7,6),(6,1),(1,0),(0,13),(13,12),(12,28),(8,26),(7,25),(6,22),(2,20),(1,19),(0,16)] (a1 (b3 p5)) u6
lemma kQ:H 528347167 (B 4087) 9:=a5 Ys (G (a8 4087 (a7 Ap)) (G (a8 4087 (a7 Ab)) (G G5 (G (a8 4087 (a7 kO)) (G (a8 4087 (a7 Dj)) (G kP (G (a8 4087 (a7 u7)) Z))))))) cZ
lemma Bh:H 16106189775 F 8:=O (M':=251720655) (A':=F) [(27,33),(26,32),(25,31),(24,30)] (a2 (b4 p5)) u5
lemma kR:H 15036113792 (B 4093) 7:=O (M':=234939278) (A':=(B 4093)) [(27,33),(26,32),(25,31),(3,21),(2,20),(1,19)] (a1 (b4 p5)) j8
lemma kS:H 956538489 (B 4093) 8:=O (M':=3994575) (A':=(B 4094)) [(18,19),(19,21),(18,20),(21,29),(20,28),(19,27),(18,24),(12,17),(13,16),(12,14),(0,11),(1,10),(2,6),(1,7),(3,9),(2,5),(1,4),(0,8)] (a2 (b5 p5)) k6
lemma kT:H 56707206452 (B 4093) 8:=a5 Yt (G B5 Z) dA
lemma kU:H 31138633565 F 8:=O (M':=251720655) (A':=F) [(25,27),(25,26),(27,34),(26,33),(25,32),(24,30),(13,16),(7,10),(1,4)] (a1 (b5 p5)) u5
lemma kV:H 31625170973 F 8:=O (M':=251720655) (A':=F) [(27,26),(26,24),(27,9),(26,8),(25,34),(24,6),(6,13),(13,33),(9,32),(8,30),(7,28),(6,16),(1,4)] (a2 (b2 p6)) u5
lemma kW:H 32715694110 F 8:=O (M':=251720655) (A':=F) [(25,27),(27,26),(26,24),(27,9),(26,8),(25,6),(24,34),(6,13),(13,12),(12,33),(9,32),(8,31),(7,28),(6,16),(1,0),(0,4)] (a1 (b2 p6)) u5
lemma kX:H 23991509014 F 6:=O (M':=251659215) (A':=F) [(0,24),(0,7),(6,34),(24,32),(7,9),(6,3),(3,27),(9,31),(0,28),(7,16),(6,14),(0,8),(3,13),(1,26),(0,4)] (a2 (b3 p6)) k7
lemma kY:H 25082033600 (B 4091) 6:=O (M':=869216307) (A':=(B 2047)) [(18,24),(18,12),(24,34),(18,19),(18,1),(24,13),(0,32),(12,31),(19,30),(18,26),(12,14),(0,23),(14,5),(13,29),(12,17),(5,22),(1,28),(0,16),(5,10),(4,8),(1,7),(0,6)] (a1 (b3 p6)) Cu
lemma kZ:H 22900985877 F 6:=O (M':=251659215) (A':=F) [(0,24),(0,7),(6,34),(0,1),(24,32),(24,25),(7,9),(6,3),(3,27),(9,30),(1,28),(7,16),(6,14),(1,8),(3,12),(1,4),(0,26)] (a2 (b4 p6)) k7
lemma lA:H 22548665685 F 6:=O (M':=251659215) (A':=F) [(6,24),(24,34),(0,32),(6,30),(24,16),(16,9),(9,3),(3,27),(3,7),(9,14),(7,12),(6,25),(1,8),(3,10),(1,4),(0,26)] (a1 (b4 p6)) k7
lemma lB:H 7516221895 F 6:=O (M':=251659215) (A':=F) [(0,6),(6,24),(24,32),(0,31),(6,30),(24,14),(14,3),(3,27),(9,13),(6,25),(3,12),(1,8),(0,26)] (a2 (b5 p6)) k7
lemma lC:H 23622321558 F 4:=O (M':=352322901) (A':=F) [(24,6),(6,34),(0,32),(24,31),(6,28),(0,4),(6,10),(6,7),(4,26),(0,8),(0,1)] (a1 (b5 p6)) B8
lemma lD:H 15032386446 F 4:=O (M':=29127) (A':=F) [(8,2),(14,33),(2,32),(8,31),(2,13),(8,7),(7,1),(2,9),(1,12),(2,6),(1,0),(0,3)] (a2 (b2 p7)) m1
lemma lE:H 32212256670 F 5:=a5 Yu (G lC (G lD Z)) dB
lemma lF:H 352408917 F 5:=O (M':=32212256670) (A':=F) [(28,26),(26,24),(28,10),(26,4),(24,34),(16,9),(9,3),(10,33),(10,7),(9,14),(4,1),(7,12),(3,31),(4,8),(3,6),(1,0),(0,32)] (a1 (b2 p7)) lE
lemma lG:H 374956032 F 4:=O (M':=29127) (A':=F) [(7,6),(6,1),(1,0),(0,13),(13,12),(12,28),(8,26),(7,25),(6,22),(2,20),(1,19),(0,16)] (a2 (b3 p7)) m1
lemma lH:H 374957440 (B 4091) 5:=a5 Yv (G (a8 4091 (a7 lG)) Z) dC
lemma lI:H 369190294 (B 4091) 5:=O (M':=374957440) (A':=(B 4091)) [(4,22),(2,20),(1,19)] (a1 (b3 p7)) lH
lemma lJ:H 25082033623 (B 4091) 9:=a5 Yw (G (a8 4091 (a7 As)) (G (a8 4091 (a7 kX)) (G kY (G (a8 4091 (a7 kZ)) (G (a8 4091 (a7 lA)) (G (a8 4091 (a7 F7)) (G (a8 4091 (a7 lB)) (G (a8 4091 (a7 lF)) (G lI Z))))))))) dD
lemma Lf:a3 25088062935 (B 4091) 10 []:=e8 Pu (G lJ Z) Jm
lemma Lg:a3 25088062935 F 10 [258048]:=e8 Pv (G Au Z) Jn
lemma Lh:a3 25088062935 F 10 []:=g5 258048 (a2 (b4 p7)) Lf Lg
lemma lK:H 25088062935 F 10:=m2 Lh
lemma Sj:a3 68719476735 (B 2015) 13 (B 2015):=c1 Nh (G sR Z) Qd
lemma Sk:a3 68719476735 (B 2031) 13 (B 2031):=c1 Ni (G sU (G sV (G (a9 (a1 (b4 p7)) x1) (G (a8 2031 (a7 y6)) (G fO (G fQ (G fR (G (a9 (a2 (b5 p7)) C0) Z)))))))) Qe
lemma Sl:a3 68719476735 (B 2039) 13 (B 2039):=c1 Nj (G fX Z) Qf
lemma Sm:a3 68719476735 (B 2043) 13 (B 2043):=c1 Nk (G gA Z) Qg
lemma Sn:a3 68719476735 (B 2045) 13 (B 2045):=c1 Nl (G (a9 (a1 (b5 p7)) B5) (G (a9 (a2 (b2 p8)) B6) (G (a9 (a1 (b2 p8)) Dd) (G (a9 (a2 (b3 p8)) w6) (G (a9 (a1 (b3 p8)) Ag) (G (a8 2045 (a7 F2)) (G (a9 (a2 (b4 p8)) gQ) Z))))))) Qh
lemma So:a3 68719476735 (B 2046) 13 (B 2046):=c1 Nm (G (a9 (a1 (b4 p8)) l9) Z) Qi
lemma Sp:a3 68719476735 (B 2047) 13 (B 2047):=C3 (k:=10) Nn (G (a8 2047 (a7 y8)) (G (a8 2047 (a7 F2)) (G gU (G (a8 2047 (a7 y6)) (G (a8 2047 (a7 hW)) (G (a8 2047 (a7 F8)) (G (a8 2047 (a7 Ax)) Z))))))) (a2 (b5 p8)) Qj
lemma Sq:a3 68719476735 (B 3039) 13 (B 3039):=c1 No (G iF Z) Qk
lemma Sr:a3 68719476735 (B 3055) 13 (B 3055):=c1 Np (G iK Z) Ql
lemma Ss:a3 68719476735 (B 3063) 13 (B 3063):=c1 Nq (G (a9 (a1 (b5 p8)) iL) (G iM (G (a8 3063 (a7 y6)) (G (a9 (a2 (b2 p9)) iO) Z)))) Qm
lemma Su:a3 68719476735 (B 3067) 13 (B 3067):=c1 Nr (G (a9 (a1 (b2 p9)) iP) (G (a9 (a2 (b3 p9)) iQ) (G (a9 (a1 (b3 p9)) iS) Z))) Qn
lemma Sv:a3 68719476735 (B 3069) 13 (B 3069):=c1 Ns (G (a9 (a2 (b4 p9)) iT) (G (a9 (a1 (b4 p9)) G0) (G (a9 (a2 (b5 p9)) Bb) (G (a9 (a1 (b5 p9)) B6) (G (a8 3069 (a7 y8)) Z))))) Qo
lemma Sw:a3 68719476735 (B 3070) 13 (B 3070):=c1 Nt (G (a9 (a2 (b2 q0)) iU) (G (a9 (a1 (b2 q0)) Bc) (G (a9 (a2 (b3 q0)) Bd) (G (a9 (a1 (b3 q0)) G0) Z)))) Qp
lemma Sx:a3 68719476735 (B 3071) 13 (B 3071):=c1 Nu (G iV (G G0 (G Bd (G Bb (G iW (G (a8 3071 (a7 w7)) (G iX Z))))))) Qq
lemma Sy:a3 68719476735 (B 3551) 13 (B 3551):=c1 Nv (G (a9 (a2 (b4 q0)) y9) Z) Qr
lemma Sz:a3 68719476735 (B 3567) 13 (B 3567):=c1 Nw (G (a9 (a1 (b4 q0)) x1) Z) Qs
lemma Ta:a3 68719476735 (B 3575) 13 (B 3575):=c1 Nx (G (a9 (a2 (b5 q0)) iY) (G (a9 (a1 (b5 q0)) iZ) (G (a9 (a2 (b2 q1)) jA) Z))) Qt
lemma Tb:a3 68719476735 (B 3579) 13 (B 3579):=c1 Ny (G (a9 (a1 (b2 q1)) G1) Z) Qu
lemma Tc:a3 68719476735 (B 3581) 13 (B 3581):=c1 Nz (G (a9 (a2 (b3 q1)) Be) Z) Qv
lemma Td:a3 68719476735 (B 3582) 13 (B 3582):=c1 Oa (G (a9 (a1 (b3 q1)) l9) Z) Qw
lemma Te:a3 68719476735 (B 3583) 13 (B 3583):=c1 Ob (G Be Z) Qx
lemma Tf:a3 68719476735 (B 3807) 13 (B 3807):=c1 Oc (G (a9 (a2 (b4 q1)) y9) Z) Qy
lemma Tg:a3 68719476735 (B 3823) 13 (B 3823):=c1 Od (G (a9 (a1 (b4 q1)) x1) Z) Qz
lemma Th:a3 68719476735 (B 3831) 13 (B 3831):=c1 Oe (G (a9 (a2 (b5 q1)) G2) Z) Ra
lemma Ti:a3 68719476735 (B 3835) 13 (B 3835):=c1 Of (G (a9 (a1 (b5 q1)) G2) Z) Rb
lemma Tj:a3 68719476735 (B 3837) 13 (B 3837):=c1 Og (G (a9 (a2 (b2 q2)) jH) (G (a9 (a1 (b2 q2)) jI) (G (a9 (a2 (b3 q2)) B6) (G (a9 (a1 (b3 q2)) jJ) Z)))) Rc
lemma Tk:a3 68719476735 (B 3838) 13 (B 3838):=c1 Oh (G (a9 (a2 (b4 q2)) l9) Z) Rd
lemma Tl:a3 68719476735 (B 3839) 13 (B 3839):=c1 Oi (G G2 Z) Re
lemma Tm:a3 68719476735 (B 3935) 13 (B 3935):=c1 Oj (G (a9 (a1 (b4 q2)) y9) Z) Rf
lemma Tn:a3 68719476735 (B 3951) 13 (B 3951):=c1 Ok (G (a9 (a2 (b5 q2)) x1) Z) Rg
lemma To:a3 68719476735 (B 3959) 13 (B 3959):=c1 Ol (G jT Z) Rh
lemma Tp:a3 68719476735 (B 3963) 13 (B 3963):=c1 Om (G (a9 (a1 (b5 q2)) G1) Z) Ri
lemma Tq:a3 68719476735 (B 3965) 13 (B 3965):=c1 On (G kB Z) Rj
lemma Tr:a3 68719476735 (B 3966) 13 (B 3966):=c1 Oo (G kD Z) Rk
lemma Ts:a3 68719476735 (B 3967) 13 (B 3967):=c1 Op (G kE (G Bf (G kF (G (a8 3967 (a7 w7)) (G kG (G kH (G kI Z))))))) Rl
lemma Tt:a3 68719476735 (B 3999) 13 (B 3999):=c1 Oq (G (a9 (b2 t9) y9) Z) Rm
lemma Tu:a3 68719476735 (B 4015) 13 (B 4015):=c1 Os (G (a9 (a2 (b3 t9)) x1) Z) Rn
lemma Tv:a3 68719476735 (B 4023) 13 (B 4023):=c1 Ot (G kJ Z) Ro
lemma Tw:a3 68719476735 (B 4027) 13 (B 4027):=c1 Ou (G (a9 (a1 (b3 t9)) G3) Z) Rp
lemma Tx:a3 68719476735 (B 4029) 13 (B 4029):=c1 Ov (G (a9 (a2 (b4 t9)) G3) Z) Rq
lemma Ty:a3 68719476735 (B 4030) 13 (B 4030):=c1 Ow (G (a9 (a1 (b4 t9)) l9) Z) Rr
lemma Tz:a3 68719476735 (B 4031) 13 (B 4031):=c1 Ox (G G3 Z) Rs
lemma Ua:a3 68719476735 (B 4063) 13 (B 4063):=c1 Oy (G y9 Z) Rt
lemma Ub:a3 68719476735 (B 4079) 13 (B 4079):=c1 Oz (G x1 Z) Ru
lemma Uc:a3 68719476735 (B 4087) 13 (B 4087):=C3 (k:=10) Pa (G (a8 4087 (a7 y8)) (G (a8 4087 (a7 y6)) (G (a8 4087 (a7 kK)) (G (a8 4087 (a7 Ax)) (G (a8 4087 (a7 w7)) (G (a8 4087 (a7 Bg)) (G kM (G kN (G kQ Z))))))))) (a2 (b5 t9)) Rv
lemma Ud:a3 68719476735 (B 4091) 13 (B 4091):=c1 Pb (G G1 Z) Rw
lemma Ue:a3 68719476735 (B 4093) 13 (B 4093):=c1 Pc (G (a8 4093 (a7 Bh)) (G kR (G kS (G B6 (G kT (G (a8 4093 (a7 y8)) (G Ag (G w6 Z)))))))) Rx
lemma Uf:a3 68719476735 (B 4094) 13 (B 4094):=c1 Pd (G l9 Z) Ry
lemma Ug:a3 68719476735 (B 4095) 13 (B 4095):=C3 (k:=10) Pe (G w7 (G kU (G Bg (G Bh (G u5 (G y6 (G kV (G kW (G y8 (G lK Z)))))))))) (a1 (b5 t9)) Rz
abbrev M6:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev Gk:List E:=V 68719476735 4635266451 [] F
abbrev Gc:List (List E):=Gk.sublists.filter (fun l=>d6 68719476735 [] l&&X 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fr:Gc.all (fun l=>M6.any (fun m=>l.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fb:F.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=by decide +kernel
theorem Ek {m:ℕ} (h:a3 68719476735 (B m) 13 (B m)) (zs:List ℕ)
  (hk:zs.length<=13) :
  ¬g2 (b7 68719476735) (d1 68719476735) 4635266451 true 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp Fb x (K7 F m x hx)
  simpa [Bool.and_eq_true,e6,and_assoc] using hp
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
theorem Fy
  (every:∀ m ∈ M6,a3 68719476735 (B m) 13 (B m)):A6 68719476735 13:=by
 apply a7
 apply m2
 have chk:Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 []=true:=by decide +kernel
 apply Ff (D0 (A:=F) chk) Z
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Fr l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Ek (every m hm) zs hz hp
lemma Ft:A6 68719476735 13:=Fy (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Sj (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Sk (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Sl (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Sm (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Sn (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) So (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Sp (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Sq (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Sr (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Ss (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Su (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Sv (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Sw (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Sx (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Sy (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Sz (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Ta (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Tb (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Tc (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Td (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Te (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Tf (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Tg (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Th (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Ti (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Tj (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Tk (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Tl (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Tm (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Tn (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) To (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Tp (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Tq (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Tr (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Ts (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Tt (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Tu (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Tv (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Tw (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Tx (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Ty (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Tz (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Ua (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Ub (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Uc (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Ud (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Ue (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Uf (G (P:=fun m:ℕ=>a3 68719476735 (B m) 13 (B m)) Ug Z)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,E2 g)
  (hnc:PEqualNP.NotBracket.notCount C<=1) (hs:C.size<=13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(4635266451:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,d9 d2 (G4 d2) (c5 l7 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Go i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:c5 l7 i=0
      . exact Or.inl hx0
      . by_cases hx1:c5 l7 i=d2
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Fv O7 (Nat.le_of_not_lt h))
 have hfin:c5 (y3 C.gates l7) C.output=e3:=by
  rw [← Gn,c5,Ga,List.map_map]
  congr 1;unfold l7;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hnc':(C.gates.filter h9).length<=(if true then 1 else 0):=by
  rw [← Eb C]
  exact hnc
 have hb:=K5 (Gb C.gates hF C9.1 C9.2.1 true 12 l7 (G4 d2) hnc' O7 Pz hinv C.output hfin) hs
 rw [← C9.2.2] at hb
 exact Ft hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Uq (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hnc:PEqualNP.NotBracket.notCount C<=1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (4635266451:ℕ).testBit (6*u.val+v.val)) C):14<=C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124753__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hnc (by omega) hr
def E4:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[0,9]⟩,⟨.or,[1,8]⟩,⟨.or,[3,12]⟩,⟨.or,[2,6]⟩,⟨.and,[4,10]⟩,⟨.or,[14,15]⟩,⟨.not,[17]⟩,⟨.or,[10,18]⟩,⟨.or,[14,16]⟩,⟨.or,[7,19]⟩,⟨.and,[12,15]⟩,⟨.or,[13,20]⟩,⟨.and,[21,23]⟩,⟨.or,[22,24]⟩],25⟩
theorem Um:PEqualNP.MetaComplexity.FanInTwo E4:=by
 intro g hg
 simp only [E4,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124753__k14_aux
open PEqualNP.Outside.V_meta_124753__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124753__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4635266451 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4635266451 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨E4, Um, ?_, ?_, ?_, ?_⟩, fun C hb hrb hnc hr => Uq C hb hrb hnc hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
