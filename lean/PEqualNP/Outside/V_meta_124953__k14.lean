import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_124953__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def Xg (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def Hp (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Xg bop uop A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def j0:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',Hp bop uop s z s'/\j0 zs s'
variable {bop uop goal}
theorem l4 {zs:List α} {s:Finset α} (h:j0 bop uop goal zs s) :
  s.card ≤ zs.length+1:=by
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
theorem G4 (D:α->Prop) (hd:D goal)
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
theorem C9 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:j0 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=l4 htl;rw [Finset.card_insert_of_notMem hzr] at ht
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
lemma Da (pfx:List ℕ) {xs ys:List ℕ} (h:w1 xs ys) :
  w1 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Eb:∀ (t:ℕ) (P:List ℕ->Prop),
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
theorem u9 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem e1 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem a1 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Gl {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem x3 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma D8 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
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
lemma e9 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma e2 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma w3 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem h8 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a5 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma A9 (x l:ℕ):a5 x l=(x/64^l) % 64:=by
 unfold a5
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma h5 (x:ℕ):a5 x 0=x % 64:=by rw [A9];simp
lemma g9 (x l:ℕ):a5 x (l+1)=a5 (x/64) l:=by
 rw [A9,A9,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma m5 (x y l:ℕ):a5 (x&&&y) l=a5 x l&&&a5 y l:=by
 unfold a5
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma x9 (x y l:ℕ):a5 (x|||y) l=a5 x l|||a5 y l:=by
 unfold a5
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma G7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a5 x l+a5 y l < 64) ->
  x+y < 64^L/\∀ l < L,a5 (x+y) l=a5 x l+a5 y l:=by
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
  have h0:x % 64+y % 64 < 64:=by simpa [h5] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a5 (x/64) l+a5 (y/64) l < 64:=fun l hl=>by
   simpa [g9] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [h5,h5,h5,hmod]
    | succ l=>rw [g9,g9,g9,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma g8:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a5 y l ≤ a5 x l) ->
  x - y < 64^L/\∀ l < L,a5 (x - y) l=a5 x l - a5 y l:=by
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
  have h0:y % 64 ≤ x % 64:=by simpa [h5] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a5 (y/64) l ≤ a5 (x/64) l:=fun l hl=>by
   simpa [g9] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64 ≤ x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,a5 b l ≤ a5 a l)->b ≤ a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64 ≤ a % 64:=by simpa [h5] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [g9] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [h5,h5,h5,hmod]
  | succ l=>rw [g9,g9,g9,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def g2:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g2 L
def k0 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*k0 K rest
lemma u4:∀ (L x:ℕ),x < 64^L ->
  (x&&&g2 L=g2 L<->∀ l < L,32 ≤ a5 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [g2]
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
  unfold g2
  have hm:(32+64*g2 L) % 64=32:=by omega
  have hd:(32+64*g2 L)/64=g2 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32 ≤ v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [h5];exact h0
    | succ l=>rw [g9];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [h5] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [g9] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma H0 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K ≤ 30) (hLb:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 19+K) :
  k0 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a5 (k0 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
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
    | zero=>rw [h5];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [g9]
     have hdiv:((32+K - p.2)+64*k0 K rest)/64=k0 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma x2 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma D9 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u|||v) ≤ 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma D5 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u&&&v) ≤ 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Er {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Do {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Du {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Es {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u|||x)|||(v&&&y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Eu {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u&&&x)|||(v|||y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma t4 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def b5 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d4 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def e3 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma B2 (M a b:ℕ):b5 M a b=b5 M b a:=by
 simp [b5,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma h6 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma i0 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma x8 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma m6 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma H3 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:e3 M' av (a&&&M')) (hb:e3 M' av (b&&&M'))
  (hz:z ∈ b5 M a b) :
  e3 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ b5 M' a' b'):=by
 simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [h6] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,h6];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [i0] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,m6 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,m6 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma H4 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:e3 M' av (a&&&M')) (hz:z ∈ d4 M a) :
  e3 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d4 M' a'):=by
 simp only [d4,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [x8 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def d1 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma i5 (M' w:ℕ):d1 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold d1;simp
end MaskOps
section Encoding
def m1:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*m1 l
theorem D4 (l:List Bool) (i:ℕ):(m1 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [m1]
 | cons b l ih =>
  cases i with
  | zero=>simp only [m1,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [m1];cases b
   . simp
   . simp;omega
def f5 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=m1 (pairs.map fun pq=>w.testBit pq.1)
def g0 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=m1 (pairs.map fun pq=>w.testBit pq.2)
lemma I1 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma i7 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (f5 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [f5,D4,I1]
lemma i6 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (g0 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [g0,D4,I1]
lemma Hq (pairs:List (ℕ×ℕ)) (a b:ℕ):f5 pairs (a&&&b)=f5 pairs a&&&f5 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i7,i7,i7]
 split_ifs <;> simp
lemma Li (pairs:List (ℕ×ℕ)) (a b:ℕ):f5 pairs (a|||b)=f5 pairs a|||f5 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i7,i7,i7]
 split_ifs <;> simp
lemma Hn (pairs:List (ℕ×ℕ)) (a b:ℕ):g0 pairs (a&&&b)=g0 pairs a&&&g0 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i6,i6,i6]
 split_ifs <;> simp
lemma Lh (pairs:List (ℕ×ℕ)) (a b:ℕ):g0 pairs (a|||b)=g0 pairs a|||g0 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i6,i6,i6]
 split_ifs <;> simp
lemma Hr {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  f5 pairs (M^^^a)=(2^pairs.length - 1)^^^f5 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i7,i7]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Ho {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  g0 pairs (M^^^a)=(2^pairs.length - 1)^^^g0 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i6,i6]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def k3 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
lemma I8 (M target:ℕ) (cells:List ℕ) :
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
structure m2 where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
section FastEval
def d6 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def A3 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem k6 (n:ℕ) (f:ℕ->Bool):d6 n f=f n:=by cases n <;> rfl
theorem Xf {α:Type} (n:ℕ) (f:ℕ->α):A3 n f=f n:=by cases n <;> rfl
def d0 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem f3 (x y:Bool):d0 x y=(x||y):=by cases x <;> rfl
def r3 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def t9 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Id (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):r3 ls a b s=true:=by
 unfold r3;simp only [h8]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Gr (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):t9 ls a s=true:=by
 unfold t9;simp only [h8]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def d3 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b4 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (d3 d w) ih) ws
theorem t6 (d:Bool):b4 d []=0:=rfl
theorem i1 (d:Bool) (w:E) (ws:List E):b4 d (w::ws)=(d3 d w)|||b4 d ws:=rfl
theorem J3 (d:Bool) (l1 l2:List E):b4 d (l1++l2)=b4 d l1|||b4 d l2:=by
 induction l1 with
 | nil=>simp [t6]
 | cons x xs ih=>simp [i1,ih,Nat.or_assoc]
theorem A7 (d:Bool) (ws:List E) (r:ℕ) :
  (b4 d ws).testBit r=ws.any (fun w=>(d3 d w).testBit r):=by
 induction ws with
 | nil=>simp [t6]
 | cons w ws ih=>simp [i1,ih]
def u8 (m60:ℕ) (ws:List E):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun b9 sA=>Nat.beq (Nat.lor b9 sA) m60)
  (fun w tl ih =>
   A3 (Nat.land w.hi w.s1) (fun wA =>
   A3 (b4 true tl) (fun suf =>
   fun b9 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (d6 (Nat.lor b9 w.s0) (fun r1 =>
      d6 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (d0
          (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih b9 s1) (Nat.beq (Nat.lor (Nat.lor b9 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih b9 s1) (Nat.beq (Nat.lor (Nat.lor b9 s1) suf) m60))
        (Nat.beq r1 b9))))
     true (Nat.beq (Nat.lor b9 sA) m60))))
  ws
def v2 (m60:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool) (u8 m60 ws 0 0) true (Nat.beq (b4 false ws) m60)
def E6 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Lj (z:ℕ) (ws:List E):E6 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (E6 z xs) true (Nat.beq z x.tt)=_
  rw [h8,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def j2 (cell z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (E6 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem I3 {cell z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map E.tt) :
  j2 cell z ws=true:=by
 unfold j2;simp only [h8,Lj]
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
def y6 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem O9 (xs:List E):∀ acc k,y6 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change y6 xs (x::acc) k=_;rw [ih];simp
def g3 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem J7 (target:ℕ) (ws:List E):g3 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [g3];rfl
  | cons _ _=>simp [g3]
def k4 (target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (d0 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (d0 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def t8 (cell target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (d0 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (d6 (Nat.land a.tt b.tt) fun ab =>
     d6 (Nat.lor a.tt b.tt) fun aob =>
      d0 (Nat.beq a.tt target)
      (d0 (Nat.beq b.tt target)
      (d0 (Nat.beq ab target)
      (d0 (Nat.beq aob target)
      (d0 (Nat.beq ab ngoal)
      (d0 (Nat.beq aob ngoal)
       (d6 (Nat.xor cell a.tt) fun na =>
       d6 (Nat.xor cell b.tt) fun nb =>
        d0 (Nat.beq (Nat.land na b.tt) target)
        (d0 (Nat.beq (Nat.lor na b.tt) target)
        (d0 (Nat.beq (Nat.land a.tt nb) target)
           (Nat.beq (Nat.lor a.tt nb) target))))))))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d6 (Nat.land a.tt b.tt) fun ab =>
      d6 (Nat.lor a.tt b.tt) fun aob =>
       d0 (Nat.beq a.tt target)
       (d0 (Nat.beq b.tt target)
       (d0 (Nat.beq c.tt target)
       (d0 (Nat.beq (Nat.land ab c.tt) target)
       (d0 (Nat.beq (Nat.lor aob c.tt) target)
       (d0 (Nat.beq (Nat.lor ab c.tt) target)
       (d0 (Nat.beq (Nat.land aob c.tt) target)
       (d0 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (d0 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (d0 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def w5 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem O7 (ws:List E):w5 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change w5 _+1=_+1;rw [ih]
def v9 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls z:ℕ) (c:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (v2 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (b4 false c) m60))
  chkT
def V6 (m60 guard:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 (d6 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
  d6 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
  d6 (Nat.xor zlo zhi) fun zs1 =>
  d6 (Nat.land zlo zs1) fun zs0 =>
  d6 (Nat.lor (Nat.lor pmCut (b4 d post)) (Bool.rec (motive:=fun _=>ℕ) zs0 zs1 d)) fun baseZ =>
  y6 mid post fun m=>y6 pre m fun r =>
   d0
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (v9 m60 false (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
      (Nat.beq baseZ m60))
     (Nat.ble (Nat.sub sz 1) maxNext))
   (d0
    (Bool.rec (motive:=fun _=>Bool) false
     (d6 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (v9 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
        (Nat.beq (Nat.lor baseZ sa) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble sz maxNext))
   (d0
    (Bool.rec (motive:=fun _=>Bool) false
     (d6 (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (v9 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
        (Nat.beq (Nat.lor baseZ sb) m60))
       (Nat.beq (Nat.land pzb guard) guard))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (d6 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
      Bool.rec (motive:=fun _=>Bool) false
       (v9 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
       (Nat.beq (Nat.land pzab guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))))
def V7 (cell m60 guard:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 d6 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 d6 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 d6 (Nat.lor x y) fun zc =>
 d6 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (V6 m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
    (j2 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def w4 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 d6 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (V7 cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
   (r3 ls a.tt b.tt tt)
def B6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (sa:ℕ) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   d6 (d3 d b) fun sb =>
    Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut sb)) true
      (w4 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
     true
     (w4 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
  rem mid pmCut
def y5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   d6 (d3 d a) fun sa =>
    Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut sa)) true
     (B6 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
  rem pre preCut
def j4 (pre mid post:List E):List E:=pre.reverse++(mid.reverse++post)
def p9 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List m2 :=
 if chkT then (if Nat.beq (b4 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if v2 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem Fs (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (c:List E) :
  v9 m60 chkT chkS next ls pz c=(p9 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold v9 p9;simp only [h8]
 cases chkT <;> cases chkS <;> cases Nat.beq (b4 false c) m60 <;> cases v2 m60 c <;> simp
def j3 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r post:List E) (isOr:Bool):List m2 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !r3 ls a.tt b.tt tt then [] else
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
 let baseZ:=Nat.lor (Nat.lor pmCut (b4 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then p9 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then p9 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then p9 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then p9 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def m9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  List E->List E->ℕ->List m2
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=d3 d b
  let r:=j4 pre mid post
  j3 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  j3 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  m9 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def i8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List m2
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=d3 d a
  m9 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  i8 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma D3 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem O5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (sa sb pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  w4 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
   (j3 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (j4 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold w4 V7 V6 j3 j4
 simp only [k6,h8,O9,f3,Fs]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases r3 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases j2 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          D3,hd,Bool.and_assoc]
 . cases r3 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases j2 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          D3,hd,Bool.and_assoc]
theorem Gk (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  ∀ rem mid pmCut,
   B6 cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
    (m9 cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change d6 (d3 d b) (fun sb =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (B6 cell m60 guard d maxNext sz ls pz next ws a sa pre post (b::mid) (Nat.lor pmCut sb)) true
     (w4 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
    true
    (w4 cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))=_
  rw [k6,h8,h8,ih,O5,O5]
  simp only [m9,List.any_append]
  cases (j3 cell m60 guard d maxNext sz ls pz ws a b sa (d3 d b) pmCut (j4 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (j3 cell m60 guard d maxNext sz ls pz ws a b sa (d3 d b) pmCut (j4 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem K0 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   y5 cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
    (i8 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change d6 (d3 d a) (fun sa =>
   Bool.rec (motive:=fun _=>Bool)
    (y5 cell m60 guard d maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut sa)) true
    (B6 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))=_
  rw [k6,h8,ih,Gk]
  simp only [i8,List.any_append]
  cases (m9 cell m60 guard d maxNext sz ls pz ws a (d3 d a) pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
def T (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def X (m60 guard binit k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (T l)) guard) guard &&
 Nat.beq (b4 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then v2 m60 l else true)
end FastEval
section Soundness
def y2 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a5 x l ≤ 1/\(a5 x l=1->P l)
structure c3 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=f5 pairs w.tt
 hhi:w.hi=g0 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:y2 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:y2 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma l5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c3 M pairs lanes w) :
  y2 w.c lanes.length (fun l=>d1 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ t4 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,x9]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=D9 ha1 hb1
 refine ⟨h1,fun he=>(i5 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma m4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c3 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i7,i6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma A5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c3 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i7,i6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma x6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:c3 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,i7,i6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Kd {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c3 M pairs lanes a) (hb:c3 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  c3 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [h6,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Hq]
 . rw [ha.hhi,hb.hhi,Hn]
 . refine ⟨t4 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [x9]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=D9 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h6]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨x2 ha.hb.1,fun l hl=>?_⟩
   rw [m5]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=D5 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h6,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Qu {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c3 M pairs lanes a) (hb:c3 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  c3 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [i0,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Li]
 . rw [ha.hhi,hb.hhi,Lh]
 . refine ⟨x2 ha.ha.1,fun l hl=>?_⟩
   rw [m5]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=D5 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i0,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨t4 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [x9]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=D9 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [i0]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,m6 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,m6 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Ke {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:c3 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  c3 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Hr (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Ho (fun pq h=>(hM_p pq h).2)]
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
   dsimp only;rw [x8 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [x8 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Dd {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:c3 M pairs lanes a) (hb:c3 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a5 (a.c&&&b.c) l ≤ a5 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m5,x9]
 . exact Do h1 h2 h3 h4
 . exact Du h1 h2 h3 h4
lemma Hb (M p q a b z:ℕ) (hz:z ∈ b5 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Jj (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d4 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d4,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma v0 (M p q a b z:ℕ) (hz:z ∈ b5 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Gm (M p q a b z:ℕ) (hz:z ∈ b5 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma u7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,c3 M pairs lanes w)
  (h:j0 (b5 M) (d4 M) target zs (ws.map E.tt).toFinset) :
  b4 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [A7,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=G4 (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Hb M pairs[r].1 pairs[r].2) (Jj M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [x6 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d3 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [x6 (hwf w hw)] at hwr;simp [hr] at hwr
lemma u6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,c3 M pairs lanes w)
  (h:j0 (b5 M) (d4 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k+1) :
  b4 false ws=2^pairs.length - 1:=by
 have hcard_le:=l4 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [A7,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=C9 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (v0 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [m4 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d3 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [m4 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Cs {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),j0 (b5 M) (d4 M) target zs s->s.card=zs.length ->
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
  have htcard:=l4 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have hs':s=insert a (insert b rest):=by rw [hs];ext x;simp
    by_cases hreuse:a ∈ rest\/b ∈ rest
    . have hrc:rest.card ≥ zs.length:=by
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
      obtain ⟨w,hw,hd⟩:=C9 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (v0 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases v0 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
              rcases v0 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
                rcases Gm M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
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
    obtain ⟨w,hw,hd⟩:=C9 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (v0 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma B0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List E) (hwf:∀ w ∈ rest,c3 M pairs lanes w)
  (R S:Finset ℕ) (b9 sA:ℕ)
  (hR:R ⊆ (rest.map E.tt).toFinset) (hS:S ⊆ (rest.map E.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),b9.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length ≤ r->b9.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor b9 sA) (b4 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,e2,e2]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,A7,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [x6 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [x6 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(d3 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(d3 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [x6 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Cz {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List E),(ws.map E.tt).Nodup->(∀ w ∈ ws,c3 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (b9 sA:ℕ),
   R ⊆ (ws.map E.tt).toFinset->S ⊆ (ws.map E.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),b9.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length ≤ r->b9.testBit r=false/\sA.testBit r=false) ->
   u8 (2^pairs.length - 1) ws b9 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S b9 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor b9 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,e2];apply Nat.eq_of_testBit_eq;intro r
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
  have hwf_r:∀ x ∈ rest,c3 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (A3 (Nat.land w.hi w.s1) (fun wA=>A3 (b4 true rest) (fun suf =>
   fun b9 sA=>Bool.rec (d6 (Nat.lor b9 w.s0) (fun r1=>d6 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (d0
     (Bool.rec false (u8 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (u8 (2^pairs.length - 1) rest b9 s1) (Nat.beq (Nat.lor (Nat.lor b9 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (u8 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (u8 (2^pairs.length - 1) rest b9 s1) (Nat.beq (Nat.lor (Nat.lor b9 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 b9))))
    true (Nat.beq (Nat.lor b9 sA) (2^pairs.length - 1))))) b9 sA=true
  simp only [Xf,k6,h8]
  by_cases hdone:Nat.beq (Nat.lor b9 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map E.tt).toFinset->A.erase w.tt ⊆ (rest.map E.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length ≤ r->(Nat.lor b9 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [e2,Nat.testBit_lor,m4 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length ≤ r->b9.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [e2,Nat.testBit_lor,e9,A5 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor b9 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [e2,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [e2,Nat.testBit_lor,m4 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),b9.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [e2,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [e2,Nat.testBit_lor,e9,A5 hwf_w];simp [hr,hu1,hu2]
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
       . right;left;rw [e2,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,e2,Nat.testBit_lor,m4 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [e2,Nat.testBit_lor,e9,A5 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=B0 rest hwf_r (R.erase w.tt) (S.erase w.tt) b9 (Nat.lor sA (Nat.land w.hi w.s1))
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
         . left;rw [e2,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [e2,Nat.testBit_lor,m4 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,e2,Nat.testBit_lor,e9,A5 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=B0 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b9 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b9 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,f3,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=B0 rest hwf_r R (S.erase w.tt) b9 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) b9 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=B0 rest hwf_r (R.erase w.tt) S (Nat.lor b9 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor b9 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma C7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,c3 M pairs lanes w)
  (h:j0 (b5 M) (d4 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k) :
  v2 (2^pairs.length - 1) ws=true:=by
 unfold v2;rw [h8]
 by_cases h0:Nat.beq (b4 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=l4 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=u6 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Cs hp zs (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Cz ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma H7 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:j0 (b5 M) (d4 M) target zs (ws.map E.tt).toFinset) (hle:zs.length ≤ 1) :
  k4 target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=x3 hnd h
  simp [k4,f3,ha]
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
     simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [k4,f3,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [k4,f3,Bool.or_eq_true,Nat.beq_eq,e9];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [k4,f3,Bool.or_eq_true,Nat.beq_eq,e2];right;rw [h1,h2,Nat.or_comm,← he]
  . have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=x3 hnd hs'
    simp only [d4,Finset.mem_filter,Finset.mem_singleton] at hz
    have hae:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
    simp [k4,f3,hx,hae]
lemma H8 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:j0 (b5 M) (d4 M) target zs (ws.map E.tt).toFinset) (hle:zs.length ≤ 2) :
  t8 M target (M^^^target) ws=true:=by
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
 by_cases h1:zs.length ≤ 1
 . have hr1:=H7 hnd h h1
   cases ws with
   | nil=>simp [k4] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [t8,k4] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [k4,f3,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [t8,k6,f3,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [k4] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=l4 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨f8,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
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
         simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp [t8,f3,hxt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [t8,k6,f3,Bool.or_eq_true,Nat.beq_eq,e9,e2,w3]
     have hmem_xy:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [← hxyfs] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . have hab_xy:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
        have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
        have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
         first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hz1_op:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
        simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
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
         simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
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
         simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
         have htz:target=z1&&&c\/target=z1|||c:=by
          rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         simp only [t8,k6,f3,Bool.or_eq_true,Nat.beq_eq,e9,e2]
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
       have hrcard:rest1.card ≤ 1:=by
        rcases hok2 with ⟨u,v,huv,rfl,_⟩ | ⟨u,rfl,_⟩
        . have hc2:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair huv]
          rw [Finset.card_insert_of_notMem hzr1] at hc2;omega
        . have hc1:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
          rw [Finset.card_insert_of_notMem hzr1] at hc1;omega
       have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
    | _::_::_::_::_,hc,_=>simp only [List.length_cons] at hc;omega
def d7 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a5 w.c l).sum
lemma Dh {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c3 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d7 ws l ≤ ((ws.map E.tt).toFinset.filter (fun t=>d1 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d7]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c3 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(l5 hwf_w).2 l hl
  simp only [d7,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>d1 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:d1 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d7 at iht;omega
  . have hc0:a5 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
lemma Df {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (post:List E) (c:m2),
   (c ∈ j3 cell m60 guard d maxNext sz ls pz ws a b (d3 d a) (d3 d b)
      (Nat.lor accCut (b4 d l1)) (j4 pre (l1.reverse++acc) post) post false \/
    c ∈ j3 cell m60 guard d maxNext sz ls pz ws a b (d3 d a) (d3 d b)
      (Nat.lor accCut (b4 d l1)) (j4 pre (l1.reverse++acc) post) post true) ->
   c ∈ m9 cell m60 guard d maxNext sz ls pz ws a (d3 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,m9,List.mem_append,List.reverse_nil,t6,e2,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,m9,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d3 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,i1,e2,Nat.or_assoc] using hc
lemma Dg {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 post:List E) (c:m2),
   (c ∈ j3 cell m60 guard d maxNext sz ls pz ws a b (d3 d a) (d3 d b)
      (Nat.lor (Nat.lor accCut (b4 d l0)) (b4 d l1)) (j4 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ j3 cell m60 guard d maxNext sz ls pz ws a b (d3 d a) (d3 d b)
      (Nat.lor (Nat.lor accCut (b4 d l0)) (b4 d l1)) (j4 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ i8 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,i8,List.mem_append,List.reverse_nil,t6,e2,Nat.or_zero] at hc ⊢
  left;exact Df l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,i8,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (d3 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,i1,e2,Nat.or_assoc] using hc
lemma I5 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):d7 l1 l=d7 l2 l :=
 (hp.map _).sum_eq
def i3 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*i3 tt rest
def i4 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*i4 tt rest
lemma Di (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  y2 (i3 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [i3],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold i3
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [h5];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*i3 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e9] using he
    | succ l =>
     rw [g9]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*i3 tt rest)/64 =
       i3 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Dj (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  y2 (i4 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [i4],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold i4
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [h5];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*i4 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e9] using he
    | succ l =>
     rw [g9]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*i4 tt rest)/64 =
       i4 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma J9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,c3 M pairs lanes w) (hlen:ws.length ≤ 63) :
  T ws < 64^lanes.length /\
  ∀ l < lanes.length,a5 (T ws) l=d7 ws l/\d7 ws l ≤ ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [T,d7,A9],by simp [d7]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,c3 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=l5 hwf_w
  have hadd:=G7 lanes.length w.c (T rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a5 (w.c+T rest) l=a5 w.c l+d7 rest l /\
   a5 w.c l+d7 rest l ≤ rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section LiveNB
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def e4:Bool->ℕ->Finset α->Prop
 | _,0,av=>goal ∈ av
 | nb,k+1,av=>e4 nb k av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,e4 nb k (insert z av)) \/
   (nb=true/\∃ a ∈ av,∃ z ∈ uop a,e4 false k (insert z av))
def e6:Bool->ℕ->Finset α->Finset α->Prop
 | _,0,av0,av=>av ⊆ av0
 | used,u+1,av0,av=>e6 used u av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,e6 used u (insert z av0) av) \/
   (used=true/\∃ a ∈ av0,∃ z ∈ uop a,e6 false u (insert z av0) av)
def M3:Bool->Finset α->α->Prop
 | false,A,z=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true,A,z=>∃ a,A={a}/\z ∈ uop a
def h7 (u:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,M3 bop uop u A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def e5:Bool->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nb,z::zs,s =>
   (∃ s',h7 bop uop false s z s'/\e5 nb zs s') \/
   (nb=true/\∃ s',h7 bop uop true s z s'/\e5 false zs s')
variable {bop uop goal}
theorem J0 {nb:Bool} {k n:ℕ} {av:Finset α} (h:e4 bop uop goal nb k av) (hle:k ≤ n) :
  e4 bop uop goal nb n av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact Or.inl ih
theorem C8 {k:ℕ} {av:Finset α} (h:e4 bop uop goal false k av) :
  e4 bop uop goal true k av:=by
 induction k generalizing av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem A6 {nb:Bool} {k:ℕ} {av1 av2:Finset α} (h:e4 bop uop goal nb k av1) (hsub:av1 ⊆ av2) :
  e4 bop uop goal nb k av2:=by
 induction k generalizing nb av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hnb,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hnb,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem C5 {used:Bool} {u:ℕ} {av0 av1 av2:Finset α}
  (h:e6 bop uop used u av0 av1) (hsub:av2 ⊆ av1):e6 bop uop used u av0 av2:=by
 induction u generalizing used av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hu,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hu,a,ha,z,hz,ih tail⟩)
theorem G6 {u:ℕ} {av0 av:Finset α} (h:e6 bop uop false u av0 av) :
  e6 bop uop true u av0 av:=by
 induction u generalizing av0 with
 | zero=>exact h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem H2 {nb:Bool} {u m:ℕ} {av0 av:Finset α}
  (hr:e6 bop uop (!nb) u av0 av) (hb:e4 bop uop goal nb m av) :
  e4 bop uop goal true (u+m) av0:=by
 have go:∀ (used nb':Bool) (u:ℕ) (av0:Finset α),
   (used=true->nb'=false) ->
   e6 bop uop used u av0 av->e4 bop uop goal nb' m av ->
   e4 bop uop goal (used||nb') (u+m) av0:=by
  intro used nb' u;induction u generalizing used with
  | zero =>
   intro av0 _ hr hb
   have hsub:=A6 hb hr
   rw [Nat.zero_add]
   cases used <;> cases nb' <;> simp only [Bool.false_or,Bool.true_or] at *
   . exact hsub
   . exact hsub
   . exact C8 hsub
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
theorem G5 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:e6 bop uop used u av0 av) :
  e6 bop uop used (u+1) av0 av:=Or.inl h
theorem G8 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:e6 bop uop used u av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  e6 bop uop used (u+1) av0 (insert z av):=by
 induction u generalizing used av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hu,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hu,x,hx,w,hw,ih tail⟩)
theorem G9 {u:ℕ} {av0 av:Finset α} (h:e6 bop uop false u av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  e6 bop uop true (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨rfl,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem Cm {used:Bool} {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e6 bop uop used u av0 s) (hs:h7 bop uop false s z s') :
  e6 bop uop used (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact C5 (G8 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
theorem Cn {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e6 bop uop false u av0 s) (hs:h7 bop uop true s z s') :
  e6 bop uop true (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact C5 (G9 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem C6 {zs:List α} {s:Finset α} (h:e5 bop uop goal false zs s) :
  e5 bop uop goal true zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',hs,htl⟩ | ⟨hfl,_⟩
  . exact Or.inl ⟨s',hs,ih htl⟩
  . exact Bool.noConfusion hfl
theorem h9 {nb:Bool} {zs:List α} {s:Finset α}
  (h:e5 bop uop goal nb zs s):j0 bop uop goal zs s:=by
 induction zs generalizing nb s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨_,s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inr hok,hout,hs,rfl⟩,ih htl⟩
theorem Cl {zs:List α} {s:Finset α}
  (h:e5 bop uop goal false zs s):j0 bop (fun _=>∅) goal zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨hfl,_⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact Bool.noConfusion hfl
theorem H5 {nb:Bool} {k:ℕ} {av:Finset α} (h:e4 bop uop goal nb k av) :
  ∃ zs:List α,zs.length ≤ k/\∃ s ⊆ av,e5 bop uop goal nb zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,C6 htr⟩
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
theorem Cr {nb:Bool} {zs:List α} {s:Finset α} (h:e5 bop uop goal nb zs s) :
  e4 bop uop goal nb zs.length s:=by
 induction zs generalizing nb s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩,htl⟩ |
         ⟨hnb,s',⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩,htl⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,A6 hb hsub⟩)
  . subst hnb
    have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    exact Or.inr (Or.inr ⟨rfl,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,A6 hb hsub⟩)
end LiveNB
section PorNB
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def x7 (u:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,M3 bop uop u A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def g5:Bool->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nb,ls,z::zs,s =>
   (∃ s',x7 bop uop false ls s z s'/\g5 nb z zs s') \/
   (nb=true/\∃ s',x7 bop uop true ls s z s'/\g5 false z zs s')
def j8:Bool->List ℕ->Finset ℕ->Finset ℕ->Prop
 | used,[],s0,s=>used=false/\s=s0
 | used,z::zs,s0,s =>
   (∃ sm,h7 bop uop false s0 z sm/\j8 used zs sm s) \/
   (used=true/\∃ sm,h7 bop uop true s0 z sm/\j8 false zs sm s)
variable {bop uop goal}
theorem l3 {nb:Bool} {ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:g5 bop uop goal nb ls zs s):e5 bop uop goal nb zs s:=by
 induction zs generalizing nb ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hnb,s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
  . exact Or.inl ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
  . exact Or.inr ⟨hnb,s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma Dm {u1 u2:Bool} {s0 s1 f8:Finset ℕ} {z1 z2:ℕ}
  (h1:h7 bop uop u1 s0 z1 s1) (h2:h7 bop uop u2 s1 z2 f8)
  (hnot:¬ x7 bop uop u2 z1 s1 z2 f8) :
  (∃ s' ⊆ s0,h7 bop uop u1 s' z1 f8) \/
  (z2 < z1/\∃ sm,h7 bop uop u2 s0 z2 sm/\h7 bop uop u1 sm z1 f8):=by
 rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,j5,hok2,hz2_1,hs1',hs2⟩
 have hne:z1≠z2:=fun he=>hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have hcond:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  hnot ⟨A2,j5,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1 ∉ A2:=fun hm=>hcond (Or.inr (Or.inl hm))
 have hlt:z2 < z1:=by
  have hle:z2 ≤ z1:=Nat.le_of_not_lt (fun h=>hcond (Or.inr (Or.inr h)))
  omega
 have hz1_r2:z1 ∈ j5:=by
  have hm:z1 ∈ A2 ∪ j5:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
 let Q:=j5.erase z1
 have hz1_nQ:z1 ∉ Q:=Finset.notMem_erase z1 j5
 have hr2_eq:j5=insert z1 Q:=(Finset.insert_erase hz1_r2).symm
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
lemma Dn {u1 u2:Bool} {p:List ℕ} {s0 s1 f8:Finset ℕ} {z:ℕ}
  (hdisj:u1=true->u2=false)
  (h1:j8 bop uop u1 p s0 s1) (h2:h7 bop uop u2 s1 z f8) :
  j8 bop uop (u1||u2) (p++[z]) s0 f8:=by
 induction p generalizing u1 s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases u2
  . exact Or.inl ⟨f8,h2,rfl,rfl⟩
  . exact Or.inr ⟨rfl,f8,h2,rfl,rfl⟩
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu1,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu1
    have hu2:u2=false:=hdisj rfl
    subst hu2
    exact Or.inr ⟨rfl,sm,hs,ih (fun h=>Bool.noConfusion h) htr⟩
lemma Ck {used nb:Bool} {p q:List ℕ} {s0 s1:Finset ℕ}
  (hdisj:used=true->nb=false)
  (h1:j8 bop uop used p s0 s1) (h2:e5 bop uop goal nb q s1) :
  e5 bop uop goal true (p++q) s0:=by
 induction p generalizing used s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases nb
  . exact C6 h2
  . exact h2
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu
    have hnb0:nb=false:=hdisj rfl
    subst hnb0
    have htl:e5 bop uop goal false (p++q) sm:=by
     clear hdisj hs ih
     induction p generalizing sm with
     | nil=>rcases htr with ⟨_,rfl⟩;exact h2
     | cons y ps ihp =>
      rcases htr with ⟨sm',hs',htr'⟩ | ⟨hfl,_⟩
      . exact Or.inl ⟨sm',hs',ihp sm' htr'⟩
      . exact Bool.noConfusion hfl
    exact Or.inr ⟨rfl,sm,hs,htl⟩
lemma Ct {used:Bool} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:j8 bop uop used p s0 s) :
  e6 bop uop used p.length av0 s:=by
 have go:∀ (p:List ℕ) (u:ℕ) (u_pre u_rem:Bool) (s1 f8:Finset ℕ),
   (u_pre=true->u_rem=false) ->
   e6 bop uop u_pre u av0 s1->j8 bop uop u_rem p s1 f8 ->
   e6 bop uop (u_pre||u_rem) (u+p.length) av0 f8:=by
  intro p;induction p with
  | nil =>
   intro u u_pre u_rem s1 f8 _ hr htr
   rcases htr with ⟨rfl,rfl⟩
   simpa using hr
  | cons z p ih =>
   intro u u_pre u_rem s1 f8 hdisj hr htr
   rcases htr with ⟨sm,hst,htl⟩ | ⟨hu,sm,hst,htl⟩
   . have hr':=Cm hr hst
     have res:=ih (u+1) u_pre u_rem sm f8 hdisj hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . subst hu
     have hup:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj rfl))
     subst hup
     have hr':=Cn hr hst
     have res:=ih (u+1) true false sm f8 (fun _=>rfl) hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 have hres:=go p 0 false used s0 s (fun h=>Bool.noConfusion h) hsub h
 simpa using hres
lemma Cq {used:Bool} {L:List ℕ} {z1:ℕ} {s0 s:Finset ℕ}
  (h:j8 bop uop used (L++[z1]) s0 s) :
  ∃ u_pre u1 s_prev,(u_pre=true->u1=false)/\(u_pre||u1)=used /\
   j8 bop uop u_pre L s0 s_prev/\h7 bop uop u1 s_prev z1 s:=by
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
lemma Dc {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e5 bop uop goal true zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,e5 bop uop goal true ys s')->¬ w1 ys full_zs) :
  ∀ (sfx pfx:List ℕ) (used:Bool) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   j8 bop uop used pfx s0 s ->
   e5 bop uop goal (!used) sfx s ->
   g5 bop uop goal (!used) (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx used s _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx used s heq_full hlen hreach htr
  have step_case:∀ (u2:Bool) (s_next:Finset ℕ),
    (used=true->u2=false) ->
    h7 bop uop u2 s z2 s_next ->
    e5 bop uop goal (!(used||u2)) sfx s_next ->
    x7 bop uop u2 (pfx.getLastD 0) s z2 s_next /\
    g5 bop uop goal (!(used||u2)) z2 sfx s_next:=by
   intro u2 s_next hdisj2 hst2 htr_tl
   have hpor2:x7 bop uop u2 (pfx.getLastD 0) s z2 s_next:=by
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
     obtain ⟨u_pre,u1,s_prev,hdisj1,hor1,hr_prev,hst1⟩:=Cq hreach
     rcases Dm hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:e6 bop uop u_pre prev_rev.reverse.length av0 s' :=
        C5 (Ct hs0 hr_prev) hs'sub
       have htr_short:e5 bop uop goal (!u_pre) (z1::sfx) s':=by
        subst hor1
        cases u1
        . refine Or.inl ⟨s_next,hst_short,?_⟩
          cases u_pre <;> cases u2 <;> simp at hdisj2 htr_tl ⊢
          . exact htr_tl
          . exact C6 htr_tl
          . exact htr_tl
        . have hup0:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj1 rfl))
          subst hup0
          simp at hdisj2 htr_tl
          subst hdisj2
          exact Or.inr ⟨rfl,s_next,hst_short,by simpa using htr_tl⟩
       have hb_tl:e4 bop uop goal (!u_pre) (1+sfx.length) s':=by
        simpa [Nat.add_comm] using Cr htr_short
       have hinv_u:e6 bop uop (!(!u_pre)) prev_rev.reverse.length av0 s':=by simpa using hr_av
       have hb_all:e4 bop uop goal true (prev_rev.reverse.length+(1+sfx.length)) av0 :=
        H2 hinv_u hb_tl
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=H5 hb_all
       have hlt_t:zs'.length < t:=by
        rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
       exact hmin_len zs' hlt_t s_w hs_w htr_w
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have htr_pair:e5 bop uop goal (!u_pre) (z2::z1::sfx) s_prev:=by
        subst hor1
        cases u_pre <;> cases u1 <;> cases u2 <;> simp at hdisj1 hdisj2 htr_tl ⊢
        . exact Or.inl ⟨sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
        . exact Or.inr ⟨rfl,sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
        . exact Or.inl ⟨sm,hst_a,Or.inr ⟨rfl,s_next,hst_b,htr_tl⟩⟩
        . exact Or.inl ⟨sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
       have htr_ys:e5 bop uop goal true ys s0 :=
        Ck (by cases u_pre <;> simp) hr_prev htr_pair
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:w1 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Da prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':j8 bop uop (used||u2) (pfx++[z2]) s0 s_next :=
    Dn hdisj2 hreach hst2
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
theorem Dp {k:ℕ} {av0:Finset ℕ} (h:e4 bop uop goal true k av0) :
  ∃ zs:List ℕ,zs.length ≤ k/\∃ s ⊆ av0,g5 bop uop goal true 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=H5 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e5 bop uop goal true zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t ≤ k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e5 bop uop goal true zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e5 bop uop goal true zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Eb t (fun xs=>∃ s ⊆ av0,e5 bop uop goal true xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Dc hs hmin_len hlex_min zs [] false s rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end PorNB
section NB1Kernel
theorem Co {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (nb:Bool) (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   e5 (b5 M) (d4 M) target nb zs s ->
   (∀ w ∈ s,e3 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>d1 M' w=true)).card ≤ zs.length /\
    e4 (b5 M') (d4 M') (target&&&M') nb m av:=by
 intro nb zs;induction zs generalizing nb with
 | nil =>
  intro s av htr hinv
  change s={target} at htr;subst htr
  have hnf:d1 M' target=false:=by
   cases h:d1 M' target
   . rfl
   . rcases (i5 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>d1 M' w=true)=∅:=by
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
    have hinv_rest:∀ w ∈ rest,e3 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>d1 M' w=true)).card ≤
      (rest.filter (fun w=>d1 M' w=true)).card +
      (if d1 M' a=true then 1 else 0)+(if d1 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>d1 M' w=true))
      (rest.filter (fun w=>d1 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>d1 M' w=true)).card ≤
       (if d1 M' a=true then 1 else 0)+(if d1 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>d1 M' w=true)).card =
      (rest.filter (fun w=>d1 M' w=true)).card+(if d1 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:d1 M' a=true->d1 M' b=true->d1 M' z=true:=by
     intro hfa hfb
     rw [i5] at hfa hfb ⊢
     simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [h6]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [i0]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:d1 M' a=true\/d1 M' b=true\/d1 M' z=true
    . have hz_in:e3 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (i5 M' a).mp hfa with h0 | h1
         . simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [h6,h0];left;simp
           . rw [i0,h0,Nat.zero_or];exact hb_inv
         . simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [h6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [i0,h1,Nat.or_comm,m6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i5 M' b).mp hfb with h0 | h1
         . simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [h6,h0];left;simp
           . rw [i0,h0,Nat.or_zero];exact ha_inv
         . simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [h6,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [i0,h1,m6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i5 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,e3 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih nb (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:d1 M' a <;> cases hfb:d1 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':d1 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':d1 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':d1 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases H3 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,e3 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih nb (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,e3 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have hinv_rest:∀ w ∈ rest,e3 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:d1 M' z=d1 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,i5,i5,x8 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>d1 M' w=true)).card ≤
      (rest.filter (fun w=>d1 M' w=true)).card+(if d1 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if d1 M' a=true then {a} else ∅)
      (rest.filter (fun w=>d1 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>d1 M' w=true)).card =
      (rest.filter (fun w=>d1 M' w=true)).card+(if d1 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:d1 M' a=true
    . have hz_in:e3 M' av (z&&&M'):=by
       rcases (i5 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,e3 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,C8 hb'⟩
    . rcases H4 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,e3 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,C8 hb'⟩
      . have hinv':∀ w ∈ insert z rest,e3 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases hinv_rest w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) (insert (z&&&M') av) htl hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inr ⟨rfl,a',ha',z&&&M',hz',hb'⟩)⟩
lemma H9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,c3 M pairs lanes w)
  (h:e5 (b5 M) (d4 M) target false zs (ws.map E.tt).toFinset) :
  b4 false ws=2^pairs.length - 1:=by
 have hm:=Cl h
 apply Nat.eq_of_testBit_eq;intro r
 rw [A7,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=G4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (v0 M pairs[r].1 pairs[r].2) (fun _ _ hz=>False.elim (Finset.notMem_empty _ hz)) hm
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [m4 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d3 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [m4 (hwf w hw)] at hwr;simp [hr] at hwr
def k5 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (d0 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def y1 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (d0 (Nat.beq a.tt target)
    (d0 (Nat.beq b.tt target)
    (d0 (Nat.beq (Nat.land a.tt b.tt) target)
       (Nat.beq (Nat.lor a.tt b.tt) target))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (d6 (Nat.land a.tt b.tt) fun ab =>
      d6 (Nat.lor a.tt b.tt) fun aob =>
       d0 (Nat.beq a.tt target)
       (d0 (Nat.beq b.tt target)
       (d0 (Nat.beq c.tt target)
       (d0 (Nat.beq (Nat.land ab c.tt) target)
       (d0 (Nat.beq (Nat.lor aob c.tt) target)
       (d0 (Nat.beq (Nat.lor ab c.tt) target)
       (d0 (Nat.beq (Nat.land aob c.tt) target)
       (d0 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (d0 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (d0 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
lemma H1 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:e5 (b5 M) (d4 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length ≤ 1) :
  k5 target ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=x3 hnd h
  simp [k5,ha]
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
     simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [k5,f3,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [k5,f3,Bool.or_eq_true,Nat.beq_eq,e9];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [k5,f3,Bool.or_eq_true,Nat.beq_eq,e2];right;rw [h1,h2,Nat.or_comm,← he]
  . exact Bool.noConfusion hfl
lemma Dl {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:e5 (b5 M) (d4 M) target false zs (ws.map E.tt).toFinset) (hle:zs.length ≤ 2) :
  y1 target ws=true:=by
 by_cases h1:zs.length ≤ 1
 . have hr1:=H1 hnd h h1
   cases ws with
   | nil=>simp [k5] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [k5,y1] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [k5,f3,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [y1,f3,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h' | h'
      . exact Or.inr (Or.inr (Or.inl h'))
      . exact Or.inr (Or.inr (Or.inr h'))
     | cons _ _=>simp [k5] at hr1
 . have hlen2:zs.length=2:=by omega
   match zs,hlen2,h with
   | [z1,z2],_,h =>
    rcases h with ⟨s1,⟨A1,r1,⟨a,b,hab,rfl,hz1⟩,hout1,hs0,rfl⟩,htl1⟩ | ⟨hfl,_⟩
    . rcases htl1 with ⟨f8,⟨A2,j5,⟨u,v,huv,rfl,hz2⟩,hout2,hs1,rfl⟩,htl2⟩ | ⟨hfl,_⟩
      . change insert z2 j5={target} at htl2
        have hz2_nr2:z2 ∉ j5:=fun hm=>hout2 (hs1 ▸ Finset.mem_union_right _ hm)
        have hr2_0:j5=∅:=by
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
        have hz2_zc:z2 ∈ b5 M z1 c:=by
         have hu:u ∈ ({z1,c}:Finset ℕ):=huv_eq ▸ by simp
         have hv:v ∈ ({z1,c}:Finset ℕ):=huv_eq ▸ by simp
         simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
         rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
         . exact absurd rfl huv
         . exact hz2
         . exact B2 M u v ▸ hz2
         . exact absurd rfl huv
        have hcard_s:(ws.map E.tt).toFinset.card=ws.length:=by
         rw [List.toFinset_card_of_nodup hnd,List.length_map]
        by_cases hc_ab:c=a\/c=b
        ·
         have hs0':(ws.map E.tt).toFinset={a,b}:=by
          rw [hs0];ext x;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];rcases hc_ab with rfl | rfl <;> tauto
         have hlen:ws.length=2:=by rw [← hcard_s,hs0',Finset.card_pair hab]
         have hz2_simpl:z2=a\/z2=b\/z2=(a&&&b)\/z2=(a|||b):=by
          simp only [b5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2_zc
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
          simp only [y1,f3,Bool.or_eq_true,Nat.beq_eq,e9,e2]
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
         have h3:=H8 hnd hsub ht0 ht1 (h9 h) (by omega)
         match ws,hlen3,h3 with
         | [x,y,w],_,h3=>exact h3
      . exact Bool.noConfusion hfl
    . exact Bool.noConfusion hfl
def V4 (m60 guard:ℕ) (maxNext sz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt pz0:ℕ):Bool :=
 (d6 (Nat.xor m60 a.lo) fun zlo =>
  d6 (Nat.xor m60 a.hi) fun zhi =>
  d6 (Nat.land a.hi a.s1) fun zs0 =>
  d6 (Nat.lor (Nat.lor preCut0 (b4 false post)) zs0) fun baseZ0 =>
  y6 pre post fun r =>
   d0
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (next0 tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
      (Nat.beq baseZ0 m60))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (d6 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (next0 tt pza (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::a::r))
        (Nat.beq (Nat.lor baseZ0 a.s0) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble (Nat.succ sz) maxNext)))
def V5 (cell m60 guard:ℕ) (maxNext sz pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E) (tt:ℕ):Bool :=
 d6 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (V4 m60 guard maxNext sz next0 a preCut0 pre post tt pz0)
    (j2 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def B7 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut0:ℕ) (pre post:List E):Bool :=
 d6 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (V5 cell m60 guard maxNext sz pz next0 ws a preCut0 pre post tt)
   (t9 ls a.tt tt)
def E5 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (B7 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post))
  rem pre preCut0
def t5 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (preCut0:ℕ) (r post:List E):List m2 :=
 let tt:=Nat.xor cell a.tt
 if !t9 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !j2 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:E:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (b4 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def q9 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List m2
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  t5 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  q9 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
theorem Ji (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (preCut0:ℕ) (pre post:List E) :
  B7 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post =
   (t5 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any
    (fun s=>next0 s.ls s.pz s.ws):=by
 unfold B7 V5 V4 t5
 simp only [k6,h8,O9,f3]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases t9 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases j2 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,D3,List.any_cons,List.any_nil,Bool.or_false,hd,Bool.and_assoc]
theorem Jh (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut0,
   E5 cell m60 guard maxNext sz ls pz next0 ws rem pre preCut0 =
    (q9 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool)
   (E5 cell m60 guard maxNext sz ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (B7 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post)=_
  rw [h8,ih,Ji]
  simp only [q9,List.any_append]
  cases (t5 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
lemma Eq {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut0:ℕ) (post:List E) (c:m2),
   c ∈ t5 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut0 (b4 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ q9 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut0:=by
 intro l0;induction l0 with
 | nil=>intro acc accCut0 post c hc;simp only [List.nil_append,List.reverse_nil,t6,e2,Nat.or_zero] at hc ⊢;exact List.mem_append_left _ hc
 | cons x l0 ih =>
  intro acc accCut0 post c hc
  simp only [List.cons_append,q9,List.mem_append];right
  apply ih (x::acc) (Nat.lor accCut0 x.s0) post c
  simpa [List.reverse_cons,List.append_assoc,i1,d3,e2,Nat.or_assoc] using hc
structure J where
 nb:Bool
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
def E0 (cell target m60 guard:ℕ) (nk:ℕ) (next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d6 (w5 ws) fun sz =>
  d0 (g3 target ws) (y5 cell m60 guard false (Nat.succ nk) sz ls pz next0 ws ws [] 0)
def E3 (cell target m60 guard:ℕ) (nk:ℕ)
  (next1 next0:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 d6 (w5 ws) fun sz =>
  d6 (Nat.succ nk) fun maxNext =>
   d0 (g3 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (d0 (y5 cell m60 guard true maxNext sz ls pz next1 ws ws [] 0)
        (E5 cell m60 guard maxNext sz ls pz next0 ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false (y5 cell m60 guard false maxNext sz ls pz next1 ws ws [] 0)
      (Nat.beq (b4 false ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def v7 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool) :=
 Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
  (fun _ _ ws=>g3 target ws,fun _ _ ws=>g3 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
    (fun _ _ ws=>k4 target ngoal ws,fun _ _ ws=>k5 target ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
      (fun _ _ ws=>t8 cell target ngoal ws,fun _ _ ws=>y1 target ws)
      (fun k2 _ =>
       Prod.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
        (fun ih1 ih0 =>
         (E3 cell target m60 guard (Nat.succ (Nat.succ k2)) ih1 ih0,
          E0 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0))
        ih)
      k1)
    k)
def N (cell target ngoal m60 guard:ℕ) (nb:Bool) (k ls pz:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
  (v7 cell target ngoal m60 guard k).2
  (v7 cell target ngoal m60 guard k).1
  nb ls pz ws
def g6 (cell m60 guard:ℕ) (nk:ℕ) (st0:J):List J :=
 let sz:=w5 st0.ws
 let maxNext:=Nat.succ nk
 if st0.nb then
  if Nat.beq sz (Nat.succ maxNext) then
   if Nat.beq (b4 false st0.ws) m60 then
    (i8 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩)
   else []
  else
   (i8 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩) ++
   (q9 cell m60 guard maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
 else
  (i8 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
theorem K2 (cell target ngoal m60 guard:ℕ) (k:ℕ) (st0:J) :
  N cell target ngoal m60 guard st0.nb (k+3) st0.ls st0.pz st0.ws =
   (g3 target st0.ws||(g6 cell m60 guard (k+2) st0).any
    (fun s=>N cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)):=by
 cases hnb:st0.nb
 . unfold N g6
   simp only [hnb,Bool.false_eq_true,↓reduceIte]
   change E0 cell target m60 guard (k+2) (v7 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold E0
   simp only [k6,f3,K0,List.any_map,Function.comp_def]
 . unfold N g6
   simp only [hnb,↓reduceIte]
   change E3 cell target m60 guard (k+2)
    (v7 cell target ngoal m60 guard (k+2)).1
    (v7 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold E3
   simp only [k6,f3,h8,K0,Jh]
   congr 1
   cases Nat.beq (w5 st0.ws) (Nat.succ (Nat.succ (k+2)))
   . simp [List.any_append,List.any_map,Function.comp_def]
   . cases Nat.beq (b4 false st0.ws) m60 <;> simp [List.any_map,Function.comp_def]
theorem u5 (cell target ngoal m60 guard k:ℕ) (L:List J)
  (h1:L.all (fun s=>!g3 target s.ws)=true)
  (h2:(L.flatMap (g6 cell m60 guard (k+2))).all
   (fun s=>!N cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!N cell target ngoal m60 guard s.nb (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true];intro s hs
 rw [K2]
 have hng:g3 target s.ws=false:=by simpa using List.all_eq_true.mp h1 s hs
 rw [hng,Bool.false_or,Bool.not_eq_true']
 cases h:(g6 cell m60 guard (k+2) s).any (fun c=>N cell target ngoal m60 guard c.nb (k+2) c.ls c.pz c.ws)
 . rfl
 . exfalso
   obtain ⟨c,hc,hnc⟩:=List.any_eq_true.mp h
   have hm:c ∈ L.flatMap (g6 cell m60 guard (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=List.all_eq_true.mp h2 c hm
   simp [hnc] at this
def i9 (nb:Bool) (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a5 pz l ≤ 62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   e6 (b5 M_l) (d4 M_l) (!nb) u (avM_fn M_l) av /\
   (∀ w ∈ ws,e3 M_l av (w.tt&&&M_l)) /\
   a5 pz l+lb_l+d7 ws l=32+u+k
lemma x5 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ e4 (b5 p.1) (d4 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c3 M pairs lanes w)
  (hinv:i9 nb avM_fn lanes k pz ws)
  (htr:e5 (b5 M) (d4 M) target nb zs (ws.map E.tt).toFinset) (hle:zs.length ≤ k) :
  pz&&&g2 lanes.length=g2 lanes.length:=by
 rw [u4 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map E.tt).toFinset,e3 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Co hsub_l ht0_l ht1_l nb zs (ws.map E.tt).toFinset av htr hav_fs
 have hb_all:=H2 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2 ≤ u+m:=by
  by_contra hlt
  exact hno (J0 hb_all (by omega))
 have hfc:=Dh hnd hwf hl
 omega
lemma Cu {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {nb:Bool} {k pz:ℕ} {ws r:List E} {a b nw:E} (isOr:Bool)
  (hwf_a:c3 M pairs lanes a) (hwf_b:c3 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ b5 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:i9 nb avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32 ≤ a5 pz l)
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
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a5 pz0 l ≤ 62 /\
   a5 pz0 l+a5 nw.c l=a5 pz l+a5 (a.c&&&b.c) l):=by
 have hac_bl:=l5 hwf_a
 have hbc_bl:=l5 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=x2 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact t4 (t4 hwf_a.ha.1 hwf_b.ha.1) (x2 hwf_a.hb.1)
  . exact t4 (x2 hwf_a.ha.1) (t4 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a5 nw.c l ≤ 1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,m5,x9]
  . exact Es h1 h2 h3 h4
  . exact Eu h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a5 (a.c&&&b.c) l ≤ 1:=by
  intro l hl;rw [m5]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (D5 h1 h2).1
 have hadd:=G7 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=g8 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Dd hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,a5 ((pz+(a.c&&&b.c)) - nw.c) l ≤ 62 /\
   31 ≤ a5 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a5 ((pz+(a.c&&&b.c)) - nw.c) l+a5 nw.c l=a5 pz l+a5 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hcz:=hzc_le1 l hl
  have hle_cz:a5 (a.c&&&b.c) l ≤ a5 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e6 (b5 M_l) (d4 M_l) (!nb) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),e3 M_l av' (w.tt&&&M_l)) /\
    a5 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d7 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d7 ws l=a5 a.c l+a5 b.c l+d7 r l:=by
   rw [I5 hperm l];simp only [d7,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d7 (nw::r) l=a5 nw.c l+d7 r l:=by
   simp only [d7,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:a5 a.c l=0/\a5 b.c l=0
  . rcases H3 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,G5 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:a5 (a.c&&&b.c) l=0:=by rw [m5,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,G8 hr_av ha' hb' hab' hz',?_,?_⟩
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
      . have hab0:a5 (a.c&&&b.c) l=0:=by rw [m5,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a5 a.c l=1\/a5 b.c l=1:=by omega
    have hz_in:e3 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (i5 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [h6,h0];left;simp
         . rw [i0,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [h6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [i0,h1,Nat.or_comm,m6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (i5 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [h6,h0];left;simp
         . rw [i0,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [h6,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [i0,h1,m6 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Er hca1 hcb1).2 hone
      rw [m5] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=g8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d7 (nw::b::r) l=a5 b.c l+d7 (nw::r) l:=by
    simp only [d7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d7 (nw::a::r) l=a5 a.c l+d7 (nw::r) l:=by
    simp only [d7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=g8 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d7 (nw::a::b::r) l=a5 a.c l+a5 b.c l+d7 (nw::r) l:=by
    simp only [d7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Cx {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (hwf_a:c3 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d4 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:i9 true avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32 ≤ a5 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  i9 false avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a5 pz0 l ≤ 62/\a5 pz0 l=a5 pz l - a5 a.c l):=by
 have hac_bl:=l5 hwf_a
 have hsub0:=g8 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e6 (b5 M_l) (d4 M_l) true u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),e3 M_l av' (w.tt&&&M_l)) /\
    a5 (pz - a.c) l+lb_l+d7 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d7 ws l=a5 a.c l+d7 r l:=by
   rw [I5 hperm l];simp only [d7,List.map_cons,List.sum_cons]
  have hsum_nwr:d7 (nw::r) l=a5 a.c l+d7 r l:=by
   simp only [d7,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:a5 a.c l=0
  . rcases H4 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,G6 (G5 hr_av),?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,G9 hr_av ha' hz',?_,by omega⟩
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
  . have hca1':a5 a.c l=1:=by omega
    have hz_in:e3 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,x8 (hL_sub _ hmem)]
     rcases (i5 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,av,G6 hr_av,?_,by omega⟩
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
 . have hsa:=g8 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d7 (nw::a::r) l=a5 a.c l+d7 (nw::r) l:=by
    simp only [d7,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Fq {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ e4 (b5 p.1) (d4 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k ls pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,c3 M pairs lanes w)
  (hinv:i9 nb avM_fn lanes (k+3) pz ws)
  (hpor:g5 (b5 M) (d4 M) target nb ls zs (ws.map E.tt).toFinset)
  (hle:zs.length ≤ k+3) (hng:ws.map E.tt≠[target]) :
  ∃ c ∈ g6 M (2^pairs.length - 1) (g2 lanes.length) (k+2) ⟨nb,ls,pz,ws⟩,
   ∃ zs',zs'.length ≤ k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c3 M pairs lanes w) /\
    i9 c.nb avM_fn lanes (k+2) c.pz c.ws /\
    g5 (b5 M) (d4 M) target c.nb c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=l3 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=x3 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  have hge32:∀ l < lanes.length,32 ≤ a5 pz l :=
   (u4 lanes.length pz hinv.1).mp (x5 hL_ok hnd hwf hinv htr hle)
  let m60:=2^pairs.length - 1
  let gd:=g2 lanes.length
  rcases hpor with ⟨s',⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
           ⟨hnb,s',⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩
  . have htl_tr:=l3 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=l4 (h9 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
      (cws.map E.tt).Nodup->(∀ w ∈ cws,c3 M pairs lanes w) ->
      (cws.map E.tt).toFinset=insert z rest ->
      (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
      ⟨cls,cpz,cws⟩ ∈ p9 m60 chkT chkS cls cpz cws:=by
     intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
     unfold p9;cases chkT
     . simp only [Bool.false_eq_true,↓reduceIte]
       cases chkS
       . simp
       . have hd:=C7 hp hnc hwfc (hfc ▸ h9 htl_tr) hle' (hS rfl)
         simp [hd,m60]
     . have h0:=u6 hp hnc hwfc (hfc ▸ h9 htl_tr) hle' (hT rfl)
       simp [h0,m60]
    have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have hb_mem:b_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
    obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
    have hwab:wa≠wb:=fun he=>hab_tt (congrArg E.tt he)
    have go:∀ {d:Bool} {a b:E} {l0 l1 post:List E},
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map E.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ b5 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,c3 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->b4 d cws=m60) ->
      ∃ c ∈ i8 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length ≤ k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,c3 M pairs lanes w) /\
        i9 nb avM_fn lanes (k+2) c.pz c.ws /\
        g5 (b5 M) (d4 M) target nb c.ls zs' (c.ws.map E.tt).toFinset:=by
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
     have hwf_a:c3 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:c3 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,c3 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:j2 M z ws=true :=
      I3 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:r3 ls a.tt b.tt z=true:=Id ls a.tt b.tt z hpor_ab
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
     have hwf_nw:c3 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact Kd hwf_a hwf_b
      . subst hz_eq;exact Qu hwf_a hwf_b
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
     have hli:=Cu (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,c3 M pairs lanes w) /\
       (cws.map E.tt).toFinset=insert z rest/\cws.length ≤ k+3:=by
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
        have hlen_c:(nw::r).length ≤ k+3:=by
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
        have hlen_c:(nw::b::r).length ≤ k+3:=by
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
        have hlen_c:(nw::a::r).length ≤ k+3:=by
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
        have hlen_c:(nw::a::b::r).length ≤ k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
     obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:=h_cws_def
     have hstep_inv':i9 nb avM_fn lanes (k+2) cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=x5 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [u4 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(u4 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hac_bl:=l5 hwf_a;have hbc_bl:=l5 hwf_b
      have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
      have h31_all:∀ j < lanes.length,31 ≤ a5 pz0 j:=by
       intro j hj
       have hrel:a5 pz0 j+a5 nw.c j=a5 pz j+a5 (a.c&&&b.c) j:=(hli.2.2 j hj).2
       have h32:=hge32 j hj
       have hzc1:a5 nw.c j ≤ 1:=((l5 hwf_nw).2 j hj).1
       omega
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcpz_eq <;> rw [hcpz_eq] at h32c
      . exact h32c
      . have hsb:=g8 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsb.2 l hl] at h32c;omega
      . have hsa:=g8 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
      . have hsa:=g8 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        have hsab:=g8 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
         rw [hsa.2 j hj];have:=h31_all j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsab.2 l hl,hsa.2 l hl] at h32c;omega
     have hcut:b4 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (b4 d l0)) (b4 d l1)) (b4 d post)=b4 d r:=by
      simp [r,J3,Nat.or_assoc]
     have hmem_one:⟨z,cpz,cws⟩ ∈ j3 M m60 gd d (k+3) ws.length ls pz ws a b (d3 d a) (d3 d b)
       (Nat.lor (Nat.lor 0 (b4 d l0)) (b4 d l1)) (j4 (l0.reverse++[]) l1.reverse post) post isOr:=by
      have hr_of:j4 (l0.reverse++[]) l1.reverse post=r:=by simp [j4,r,List.append_assoc]
      rw [hr_of]
      unfold j3
      have htt_eq:(if isOr=true then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       rw [hz_eq];cases isOr <;> rfl
      have hpor':r3 ls a.tt b.tt z=true:=hpor_b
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
      have hbz_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b4 d l0)) (b4 d l1)) (b4 d post))
        (if d=true then
         Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else
         Nat.land (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
           (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        d3 d nw|||b4 d r:=by
       rw [hbase_cut,e2,Nat.or_comm];cases d <;> cases isOr <;> rfl
      simp only [List.mem_append,hnw_eq,hbz_eq]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq <;> subst hcws_eq hcpz_eq
      . left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (d3 d nw|||b4 d r) m60=true:=by simpa [Nat.beq_eq,i1] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc
         (fun h=>Bool.noConfusion h)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d3 d nw|||b4 d r) (d3 d b)) m60=true:=by
         rw [Nat.beq_eq];rw [i1,i1] at hcut
         rw [e2,Nat.or_assoc,Nat.or_comm (b4 d r) (d3 d b)];exact hcut
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (d3 d nw|||b4 d r) (d3 d a)) m60=true:=by
         rw [Nat.beq_eq];rw [i1,i1] at hcut
         rw [e2,Nat.or_assoc,Nat.or_comm (b4 d r) (d3 d a)];exact hcut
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
       apply Dg l0 [] 0 l1 post ⟨z,cpz,cws⟩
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
    unfold g6;simp only [O7]
    cases hnb:nb
    . simp only [Bool.false_eq_true,↓reduceIte]
      have hcut_m:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,c3 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->b4 false cws=m60 :=
       fun _ _ hwfc hfc=>H9 hp hwfc (hfc ▸ (hnb ▸ htl_tr))
      obtain ⟨l0,l1,post,hws | hws⟩:=D8 hwa_in hwb_in hwab
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (B2 M wa.tt wb.tt ▸ hz) (by tauto) hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
    . simp only [↓reduceIte]
      split_ifs with htight hcut0
      . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
        have hcut_child:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,c3 M pairs lanes w) ->
          (cws.map E.tt).toFinset=insert z rest->b4 false cws=m60:=by
         intro cws hnc hwfc hfc
         have hwr:ws.length ≤ rest.card+2:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
          have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
          have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have hclen:cws.length=k+3:=by
          rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr];omega
         exact u6 hp hnc hwfc (hfc ▸ h9 htl_tr) hle' hclen
        obtain ⟨l0,l1,post,hws | hws⟩:=D8 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (B2 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . exfalso
        have h0:=u6 hp hnd hwf (h9 htr) hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      . obtain ⟨l0,l1,post,hws | hws⟩:=D8 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair
           (fun _ _ hwfc hfc=>u7 hp hwfc (hfc ▸ h9 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (B2 M wa.tt wb.tt ▸ hz) (by tauto)
           (fun _ _ hwfc hfc=>u7 hp hwfc (hfc ▸ h9 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
  . subst hnb
    have htl_tr:=l3 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=l4 (h9 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
    have hz_props:=Finset.mem_filter.mp hz
    have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
    have hws_le:ws.length ≤ k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
     have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
    have hfr:j2 M z ws=true :=
     I3 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
    have hpor_u:t9 ls a.tt z=true:=Gr ls a.tt z (by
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
    have hwf_a:c3 M pairs lanes a:=hwf a ha_in
    have hwf_r:∀ w ∈ r,c3 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
    let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
    have hwf_nw:c3 M pairs lanes nw:=by
     subst hzeq
     exact Ke (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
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
    have hli:=Cx (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
    have hwfc:∀ w ∈ cws,c3 M pairs lanes w:=by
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
    have hlen_c:cws.length ≤ k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfc,Finset.card_insert_of_notMem hzr];omega
    have hcpz_gd:cpz&&&gd=gd:=x5 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
    have hpz0_gd:(pz - a.c)&&&gd=gd:=by
     rw [u4 lanes.length (pz - a.c) hpz0_lt]
     intro l hl
     have h32c:=(u4 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
     cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
     . exact h32c
     . have hac_bl:=l5 hwf_a
       have hsa:=g8 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
        (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
       rw [hsa.2 l hl] at h32c;omega
    have hcut0:b4 false cws=m60:=H9 hp hwfc (hfc ▸ htl_tr)
    have hbase_cut0:Nat.lor (Nat.lor 0 (b4 false l0)) (b4 false post)=b4 false r:=by
     simp [r,J3]
    have hun:⟨z,cpz,cws⟩ ∈ t5 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (b4 false l0)) r post:=by
     unfold t5
     have hpor':t9 ls a.tt (Nat.xor M a.tt)=true:=by simpa [w3,← hzeq] using hpor_u
     have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
     have hfr':j2 M (Nat.xor M a.tt) ws=true:=by simpa [w3,← hzeq] using hfr
     simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
     have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩:E)=nw:=by
      simp [nw,hzeq]
     have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (b4 false l0)) (b4 false post)) (Nat.land a.hi a.s1)=d3 false nw|||b4 false r:=by
      rw [hbase_cut0,e2,Nat.or_comm];rfl
     rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
     cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
     . left
       have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
       have hcut_b:Nat.beq (d3 false nw|||b4 false r) m60=true:=by simpa [Nat.beq_eq,i1] using hcut0
       simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     . right
       have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
       have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
       have hcut_b:Nat.beq (Nat.lor (d3 false nw|||b4 false r) a.s0) m60=true:=by
        rw [Nat.beq_eq];rw [i1,i1] at hcut0;simp only [d3] at hcut0
        change (nw.s0|||b4 false r)|||a.s0=m60
        rw [Nat.or_assoc,Nat.or_comm (b4 false r) a.s0];exact hcut0
       simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
    have hmem_un:⟨z,cpz,cws⟩ ∈ q9 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
     have htmp:⟨z,cpz,cws⟩ ∈ q9 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
      apply Eq l0 [] 0 post ⟨z,cpz,cws⟩
      simpa [r] using hun
     rwa [← hws] at htmp
    unfold g6;simp only [O7,↓reduceIte]
    have hne_cap:Nat.beq ws.length (k+4)=false:=by
     cases hb:Nat.beq ws.length (k+4)
     . rfl
     . have:=Nat.beq_eq.mp hb;omega
    simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
    exact ⟨⟨false,z,cpz,cws⟩,List.mem_append_right _ (List.mem_map.mpr ⟨⟨z,cpz,cws⟩,hmem_un,rfl⟩),
     zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem Dw {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ e4 (b5 p.1) (d4 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,c3 M pairs lanes w) ->
   i9 nb avM_fn lanes k pz ws ->
   g5 (b5 M) (d4 M) target nb ls zs (ws.map E.tt).toFinset ->
   zs.length ≤ k ->
   N M target (M^^^target) (2^pairs.length - 1) (g2 lanes.length) nb k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=x3 hnd hpor
  cases nb <;> simp [N,v7,J7,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . exact H1 hnd (l3 hpor) hle
   . exact H7 hnd (h9 (l3 hpor)) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . exact Dl hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (l3 hpor) hle
    . exact H8 hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (h9 (l3 hpor)) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    have hst:=K2 M target (M^^^target) (2^pairs.length - 1) (g2 lanes.length) k ⟨nb,ls,pz,ws⟩
    rw [hst,Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [J7,hg]
    . right;rw [List.any_eq_true]
      obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Fq hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c,hc,ih c.nb c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
end NB1Kernel
section CircP
def d9:ℕ:=36
def d5:ℕ:=68719476735
def e7:ℕ:=18086292963
lemma Go:d5=2^d9 - 1:=by decide +kernel
lemma m8 (r:ℕ):d5.testBit r=decide (r < d9):=by
 rw [Go,Nat.testBit_two_pow_sub_one]
def L8:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Ww (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def l9:List (List Bool):=L8.map Ww
def G:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def F5 (M:ℕ):Finset ℕ:=(G.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def w2 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (f5 pairs w.tt)&&Nat.beq w.hi (g0 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (i3 w.tt lanes)&&Nat.beq w.b (i4 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def w9 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=f5 pairs w
 let hi:=g0 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=i3 w lanes
 let b:=i4 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def j1:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then j1 xs acc else j1 xs (x::acc)
lemma J6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:w2 M pairs lanes w=true):c3 M pairs lanes w:=by
 unfold w2 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e9,e2,w3] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Di w.tt lanes
 . rw [hb];exact Dj w.tt lanes
def g1 (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def c8 (E:List (List Bool)) (i:ℕ):ℕ:=m1 (E.map fun w=>w.getD i false)
theorem Ex (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem j9 (E:List (List Bool)) (i r:ℕ) :
  (c8 E i).testBit r=(E.getD r []).getD i false:=by
 rw [c8,D4,Ex]
theorem D7 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem D6 {E:List (List Bool)} {r:ℕ} (h:E.length ≤ r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Ez {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (g1 w g).getD i false=w.getD i false:=by
 simp only [g1,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Ey {w:List Bool} {g:Gate} :
  (g1 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [g1,List.getD_eq_getElem?_getD]
theorem J4 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>g1 w g)).getD r []=if r < E.length then g1 (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem E1 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):c8 (E.map (fun w=>g1 w g)) i=c8 E i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j9,j9,J4]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Ez (by rw [hl _ (D7 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [D6 (Nat.le_of_not_lt h)]
theorem Fr {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L ≤ i):c8 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j9,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (D7 h)];exact hi)
 . rw [D6 (Nat.le_of_not_lt h)];rfl
theorem Ha {E:List (List Bool)} (hN:E.length=d9) (i r:ℕ) (hr:d9 ≤ r) :
  (c8 E i).testBit r=false:=by
 rw [j9,D6 (by omega)];rfl
lemma K1 {x:ℕ} (hx:∀ r,d9 ≤ r->x.testBit r=false):x&&&d5=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,m8]
 by_cases h:r < d9 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma M1 {x:ℕ} (hx:∀ r,d9 ≤ r->x.testBit r=false):x|||d5=d5:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,m8]
 by_cases h:r < d9 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def E2 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2
theorem l7 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d9) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < d9->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (d9 ≤ r->z.testBit r=false)) :
  c8 (E.map (fun w=>g1 w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [j9,J4]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Ey (w:=E.getD r []) (g:=g)
   rw [hl _ (D7 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def y4 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>g1 w g)) E
theorem Gg (gs:List Gate) :
  ∀ E,y4 gs E=E.map (fun w=>gs.foldl g1 w):=by
 induction gs with
 | nil=>intro E;simp [y4]
 | cons g gs ih=>intro E;show y4 gs (E.map (fun w=>g1 w g))=_;rw [ih,List.map_map];rfl
lemma Uc:l9.length=d9:=by decide +kernel
lemma O6:∀ w ∈ l9,w.length=12:=by decide +kernel
lemma D0:e7≠0/\e7≠d5/\e7&&&d5=e7:=by decide +kernel
lemma Hm:(List.range 12).all (fun i =>
  let x:=c8 l9 i
  Nat.beq x 0||Nat.beq x d5||(G.map (fun u=>Nat.land u d5)).contains x)=true:=by decide +kernel
lemma Hl:m1 (L8.map (fun p=>(18086292963:ℕ).testBit (6*p.1.val+p.2.val)))=e7:=by decide +kernel
def m7 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Dt (i j w k:Nat) :
  (m7 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [m7]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m7,if_pos h] using h
   . simp only [m7,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m7,if_pos h] using h.symm
   . simp only [m7,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold m7
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def e8:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>m7 i j (e8 xs w)
def D2:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (D2 xs)
theorem x4 (xs:List (Nat×Nat)) (w k:Nat) :
  (e8 xs w).testBit k=w.testBit (D2 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Dt i j _ k).trans (ih _)
theorem Dr (xs:List (Nat×Nat)):Function.Injective (e8 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(D2 xs).surjective k
 simpa only [x4] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Dq (xs:List (Nat×Nat)) (a b:Nat) :
  e8 xs (a&&&b)=e8 xs a&&&e8 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [x4,Nat.testBit_land]
theorem Dx (xs:List (Nat×Nat)) (a b:Nat) :
  e8 xs (a|||b)=e8 xs a|||e8 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [x4,Nat.testBit_lor]
theorem Ds (xs:List (Nat×Nat)) (a b:Nat) :
  e8 xs (a^^^b)=e8 xs a^^^e8 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [x4,Nat.testBit_xor]
theorem Dk (xs:List (Nat×Nat)):e8 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [x4]
def f1 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def v6:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::v6 xs (am/2) else v6 xs (am/2)
def B (am:ℕ):List ℕ:=v6 G am
theorem Gj {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):f1 M A ⊆ f1 M A':=by
 intro x hx
 simp only [f1,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem J2 (L:List ℕ):∀ (am a:ℕ),a ∈ v6 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [v6] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [v6] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
def c1 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def V (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=k3 M target (List.range d9)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (j1 raw []).map (w9 pairs lanes)
def l6 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ):Bool :=
 let pairs:=k3 M target (List.range d9)
 Nat.beq (Nat.land M d5) M &&
 Nat.beq target (Nat.land e7 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g2 lanes.length) &&
 Nat.beq binit (k0 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e7 p.1) 0&&!Nat.beq (Nat.land e7 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K)) &&
 decide (inpw.map E.tt).Nodup &&
 inpw.all (w2 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def Z (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=k3 M target (List.range d9)
 Nat.beq (Nat.land M d5) M &&
 Nat.beq target (Nat.land e7 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (g2 lanes.length) &&
 Nat.beq binit (k0 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e7 p.1) 0&&!Nat.beq (Nat.land e7 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
theorem Dy (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ) :
  l6 M target ngoal m60 guard binit K lanes inpw A =
   (Z M target ngoal m60 guard binit K lanes &&
   decide (inpw.map E.tt).Nodup &&
   inpw.all (w2 M (k3 M target (List.range d9)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem J1:∀ (xs acc:List ℕ) (y:ℕ),y ∈ j1 xs acc<->y ∈ xs\/y ∈ acc:=by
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
theorem Ea:∀ (xs acc:List ℕ),acc.Nodup->(j1 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [j1];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [j1,if_pos hc];exact ih acc h
  . rw [j1,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Uj (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(w9 pairs lanes w).tt=w:=rfl
theorem Gf (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (w9 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Uj]
theorem J8 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (V M target lanes A).map E.tt =
   j1 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Gf _ _ _
theorem Ft {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  w2 M pairs lanes (w9 pairs lanes y)=true:=by
 have e:w2 M pairs lanes (w9 pairs lanes y) =
   (Nat.beq (Nat.land y M) y&&!Nat.beq y 0&&!Nat.beq y M &&
   Nat.beq (f5 pairs y) (f5 pairs y)&&Nat.beq (g0 pairs y) (g0 pairs y) &&
   Nat.beq (Nat.xor (f5 pairs y) (g0 pairs y)) (Nat.xor (f5 pairs y) (g0 pairs y)) &&
   Nat.beq (Nat.land (f5 pairs y) (Nat.xor (f5 pairs y) (g0 pairs y)))
    (Nat.land (f5 pairs y) (Nat.xor (f5 pairs y) (g0 pairs y))) &&
   Nat.beq (i3 y lanes) (i3 y lanes)&&Nat.beq (i4 y lanes) (i4 y lanes) &&
   Nat.beq (Nat.lor (i3 y lanes) (i4 y lanes))
    (Nat.lor (i3 y lanes) (i4 y lanes))):=rfl
 rw [e,hy,h0,h1]
 simp [Nat.beq_refl]
theorem J5 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ V M target lanes A) :
  ∃ x ∈ A,w=w9 (k3 M target (List.range d9)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [V,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(J1 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem D1 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:Z M target ngoal m60 guard binit K lanes=true) :
  l6 M target ngoal m60 guard binit K lanes (V M target lanes A) A=true:=by
 rw [Dy,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [J8];exact Ea _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=J5 hw
   exact Ft (by rw [e9,e9,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((V M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [J8]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (J1 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=J5 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem F {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=Gl ha hl
theorem a3 {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem a2 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem a9 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=a3 (a3 h)
theorem a7 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=a2 (a3 h)
theorem a8 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=a3 (a2 h)
theorem b2 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=a2 (a2 h)
def B5 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
def U (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (e8 xs M) M' &&
 Nat.beq (e8 xs (Nat.land e7 M)) (Nat.land e7 M') &&
 let L1:=(B5 M A).map (e8 xs)
 let A4:=B5 M' A'
 L1.all (fun x=>A4.contains x)&&A4.all (fun x=>L1.contains x)
theorem Cp {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ B5 M A<->x ∈ f1 M A:=by
 simp only [B5,f1,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',e9]
 have hne:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (Nat.beq_eq.mp hb) h
 simp only [hne]
theorem Cw {l inpw:List E}
  (hsub:l.Sublist inpw) (hnd:(inpw.map E.tt).Nodup)
  (hcov:∀ x ∈ inpw,x.tt ∈ l.map E.tt):l=inpw:=by
 have hle:inpw.length ≤ l.length:=by
  have hcard:(inpw.map E.tt).toFinset.card ≤ (l.map E.tt).toFinset.card :=
   Finset.card_le_card (fun y hy=>List.mem_toFinset.mpr (by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hy)
    exact hcov x hx))
  rw [List.toFinset_card_of_nodup hnd,List.length_map] at hcard
  exact hcard.trans ((List.toFinset_card_le _).trans (by simp))
 exact List.Sublist.eq_of_length hsub (Nat.le_antisymm hsub.length_le hle)
section CircPNB
def i2 (g:Gate):Bool :=
 match g.op with
 | .not=>true
 | _=>false
theorem Cv (C:Circuit) :
  PEqualNP.NotBracket.notCount C=(C.gates.filter i2).length:=by
 unfold PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 rcases g with ⟨op,ins⟩
 cases op <;> rfl
theorem Et {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d9) (av:Finset ℕ) (hinv:∀ i,e3 d5 av (c8 E i))
  (g:Gate) (hg:E2 g) :
  ∃ z,(e3 d5 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ b5 d5 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ d4 d5 a)) /\
   c8 (E.map (fun w=>g1 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Ha hN
 have hmk:∀ r,d9 ≤ r->d5.testBit r=false:=fun r hr=>by rw [m8];simp;omega
 have hmk':∀ r,r < d9->d5.testBit r=true:=fun r hr=>by rw [m8];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d5,Or.inl (Or.inr (Or.inl rfl)),l7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),l7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨d5,Or.inl (Or.inr (Or.inl rfl)),l7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c8 E i,Or.inl (hinv i),l7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j9,GateOp.eval],hi i r⟩
  . refine ⟨c8 E i,Or.inl (hinv i),l7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [j9,GateOp.eval],hi i r⟩
  . refine ⟨d5^^^c8 E i,?_,l7 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d5^^^c8 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d5^^^c8 E i=d5
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,c8 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j9,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c8 E i&&&c8 E j,?_,l7 hl hN _ _ ?_⟩
    . by_cases hz0:c8 E i&&&c8 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c8 E i&&&c8 E j=d5
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,K1 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,K1 (hi i)];exact hinv i
            . by_cases he:c8 E i=c8 E j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j9,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨c8 E i|||c8 E j,?_,l7 hl hN _ _ ?_⟩
    . by_cases hz0:c8 E i|||c8 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c8 E i|||c8 E j=d5
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,M1 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,M1 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:c8 E i=c8 E j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [j9,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨d5^^^c8 E i,?_,l7 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d5^^^c8 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d5^^^c8 E i=d5
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,c8 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,j9,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
theorem Gh (gs:List Gate) (hg:∀ g ∈ gs,E2 g)
  (ht0:e7≠0) (ht1:e7≠d5) :
  ∀ (nb:Bool) (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),
   (gs.filter i2).length ≤ (if nb then 1 else 0) ->
   (∀ w ∈ E,w.length=L)->E.length=d9 ->
   (∀ i,e3 d5 av (c8 E i))->∀ o,c8 (y4 gs E) o=e7 ->
   e4 (b5 d5) (d4 d5) e7 nb gs.length av:=by
 induction gs with
 | nil =>
  intro nb L E av _ _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro nb L E av hnot hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Et hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>g1 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [g1,hl w0 hw0]
  have hN':(E.map (fun w=>g1 w g)).length=d9:=by simp [hN]
  have hnot_tail:(gs.filter i2).length ≤ (if nb then 1 else 0):=by
   have hfc:((g::gs).filter i2).length =
     (if i2 g then 1 else 0)+(gs.filter i2).length:=by
    cases h:i2 g <;> simp [h,Nat.add_comm]
   omega
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hgnot,a,ha,hz⟩
  . have hinv':∀ i,e3 d5 av (c8 (E.map (fun w=>g1 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [E1 hl g hi];exact hinv i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ av hnot_tail hl' hN' hinv' o ho)
  . have hinv':∀ i,e3 d5 (insert z av) (c8 (E.map (fun w=>g1 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [E1 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ (insert z av) hnot_tail hl' hN' hinv' o ho⟩)
  . have hfc:((g::gs).filter i2).length=1+(gs.filter i2).length:=by
     have hng:i2 g=true:=by simp [i2,hgnot]
     simp [hng,Nat.add_comm]
    have hnb_true:nb=true:=by
     cases nb
     . simp only [Bool.false_eq_true,↓reduceIte] at hnot;omega
     . rfl
    subst hnb_true
    have hnot0:(gs.filter i2).length ≤ 0:=by
     simp only [↓reduceIte] at hnot;omega
    have hinv':∀ i,e3 d5 (insert z av) (c8 (E.map (fun w=>g1 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [E1 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨rfl,a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) false (L+1) _ (insert z av) hnot0 hl' hN' hinv' o ho⟩)
theorem Cy (xs:List (Nat×Nat)) (m g:Nat) (nb:Bool) (k:Nat) (s:Finset Nat) :
  e4 (b5 m) (d4 m) g nb k s ->
  e4 (b5 (e8 xs m)) (d4 (e8 xs m))
   (e8 xs g) nb k (s.image (e8 xs)):=by
 let f:=e8 xs
 have fi:Function.Injective f:=Dr xs
 have z0:f 0=0:=Dk xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Dq xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Dx xs a b)))
    . simpa only [Finset.image_insert] using ih nb _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hnb,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Ds xs m a)
    . simpa only [Finset.image_insert] using ih false _ next
def A8 (M:ℕ) (k:ℕ):Prop :=
 ¬ e4 (b5 M) (d4 M) (e7&&&M) true k (F5 M)
def H (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ e4 (b5 M) (d4 M) (e7&&&M) true k (f1 M A)
theorem b7 {M k:ℕ} (h:H M G k):A8 M k:=h
theorem G3 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':H M A' k):H M A k :=
 fun hb=>h' (A6 hb (Gj h))
theorem a6 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':H M A' k):H M A k :=
 G3 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem b8 (am:ℕ) {M k:ℕ} (h:A8 M k):H M (B am) k :=
 G3 (J2 G am) h
def O (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K->S ⊆ f1 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ g5 (b5 M) (d4 M) (e7&&&M) true 0 zs S
theorem t1 {M K:ℕ} {A:List ℕ} (h:O M A K []) :
  H M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Dp hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem e0 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:O M A' K req) (h2:O M A K (w::req)):O M A K req:=by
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
   simp only [f1,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
theorem H6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:l6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (fun l=>c1 M req l&&X m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (T l),l⟩:J))).all
   (fun s=>!N M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  O M A K req:=by
 unfold l6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e9,w3,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=k3 M target (List.range d9)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=I8 M target (List.range d9)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ e4 (b5 p.1) (d4 p.1) (target&&&p.1) true (p.2 - 1) (f1 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e7&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 13+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S hzs_le hS_sub hreq hpor
 rw [← ht_eq] at hpor
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
 have hl_nd:(l.map E.tt).Nodup :=
  hnd_inpw.sublist (List.Sublist.map E.tt List.filter_sublist)
 have hwf_l:∀ w ∈ l,c3 M pairs lanes w:=fun w hw =>
  J6 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [f1,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':g5 (b5 M) (d4 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=l3 hpor'
 have htr_u:=h9 htr'
 have hcard_l:l.length ≤ K+1:=by
  have:=l4 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=H0 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=J9 hwf_l (by omega)
 have hsub_bi:=g8 lanes.length (k0 K lanes) (T l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i9 true (fun M'=>f1 M' A) lanes K (binit - T l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,f1 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
  exact x5 (avM_fn:=fun M'=>f1 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=u7 hpairs hwf_l htr_u
    rw [hl,t6] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d9,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d9
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m8] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d9,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d9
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
         rw [Nat.testBit_land,m8] at this;simp [hb'] at this;exact this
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
 have hok:X m60 guard binit K l=true:=by
  unfold X
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e9]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact u7 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact u6 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact C7 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:c1 M req l=true:=by
  simp only [c1,List.all_eq_true,e9,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>c1 M req l&&X m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=Dw (avM_fn:=fun M'=>f1 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - T l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨true,0,Nat.sub binit (T l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
 change !N M target ngoal m60 guard true K 0 (binit - T l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
def v8:List E->ℕ->List E
 | [],_=>[]
 | w::ws,m=>if m % 2==1 then w::v8 ws (m/2) else v8 ws (m/2)
theorem B1 {α:Type} {l1 l2:List α} {p:α->Bool}
  (heq:l1=l2) (h:l2.all p=true):l1.all p=true:=heq ▸ h
def a4 (M:ℕ) (req:List ℕ):List E->List (List E)
 | []=>[[]]
 | w::ws =>
  let rest:=a4 M req ws
  if req.any (fun r=>Nat.land r M==w.tt) then
   rest.map (w::·)
  else
   rest++rest.map (w::·)
theorem Db {M:ℕ} {req:List ℕ} {I l:List E}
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
theorem d8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a4 M req (V M target lanes A)).filter
   (fun l=>c1 M req l&&X m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (T l),l⟩:J))).all
   (fun s=>!N M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  O M A K req:=by
 have hchkA:=D1 (A:=A) hchk
 apply H6 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((V M target lanes A).map E.tt).Nodup:=by
  unfold l6 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hreq':∀ r ∈ req,Nat.land r M ∈ (V M target lanes A).map E.tt->Nat.land r M ∈ l.map E.tt:=by
  simp only [c1,List.all_eq_true,List.contains_iff_mem] at hreq
  exact fun r hr _=>hreq r hr
 have hmem:l ∈ a4 M req (V M target lanes A):=Db hsub hnd hreq'
 rw [List.all_eq_true] at hRoots
 exact hRoots _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hmem,(Bool.and_eq_true _ _).mpr ⟨hreq,hok⟩⟩))
theorem b3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a4 M [] (V M target lanes A)).filter
   (X m60 guard binit K)).map
   (fun l=>(⟨true,0,Nat.sub binit (T l),l⟩:J))).all
   (fun s=>!N M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  H M A K:=by
 refine t1 (d8 (req:=[]) hchk hL ?_)
 simpa [c1] using hRoots
theorem b6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hOne:(let inpw:=V M target lanes A
       if X m60 guard binit K inpw then
        !N M target ngoal m60 guard true K 0 (Nat.sub binit (T inpw)) inpw
       else true)=true) :
  O M A K A:=by
 have hchkA:=D1 (A:=A) hchk
 apply H6 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((V M target lanes A).map E.tt).Nodup:=by
  unfold l6 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ V M target lanes A,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold l6 at hchkA
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA
  exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map E.tt:=by
  simp only [c1,List.all_eq_true,List.contains_iff_mem] at hreq
  exact hreq
 have hcov:∀ w ∈ V M target lanes A,w.tt ∈ l.map E.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw)
  exact heq ▸ hreq' r hr
 have hleq:l=V M target lanes A:=Cw hsub hnd hcov
 subst hleq
 simpa [hok] using hOne
theorem Fb (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hM:e8 xs M=M')
  (hT:e8 xs (e7&&&M)=e7&&&M')
  (hA:(f1 M A).image (e8 xs)=f1 M' A')
  (h:H M' A' k):H M A k:=by
 intro hb
 have hb':=Cy xs M (e7&&&M) true k (f1 M A) hb
 rw [hM,hT,hA] at hb'
 exact h hb'
theorem Y (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hchk:U xs M M' A A'=true)
  (h:H M' A' k):H M A k:=by
 unfold U at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,e9,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12,h21⟩:=hchk
 apply Fb xs hM hT ?_ h
 ext y
 simp only [Finset.mem_image,← Cp]
 constructor
 . rintro ⟨x,hx,rfl⟩
   exact h12 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
 . intro hy
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (h21 y hy)
   exact ⟨x,hx,rfl⟩
theorem Dz {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:l6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>c1 M req l&&X m60 guard binit K l),
   ∀ zs:List ℕ,zs.length ≤ K->¬ g5 (b5 M) (d4 M) target true 0 zs (l.map E.tt).toFinset) :
  O M A K req:=by
 unfold l6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e9,w3,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=k3 M target (List.range d9)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=I8 M target (List.range d9)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ e4 (b5 p.1) (d4 p.1) (target&&&p.1) true (p.2 - 1) (f1 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e7&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 13+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S hzs_le hS_sub hreq hpor
 rw [← ht_eq] at hpor
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
 have hl_nd:(l.map E.tt).Nodup:=hnd_inpw.sublist (List.Sublist.map E.tt List.filter_sublist)
 have hwf_l:∀ w ∈ l,c3 M pairs lanes w:=fun w hw=>J6 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [f1,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':g5 (b5 M) (d4 M) target true 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=l3 hpor'
 have htr_u:=h9 htr'
 have hcard_l:l.length ≤ K+1:=by
  have:=l4 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=H0 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=J9 hwf_l (by omega)
 have hsub_bi:=g8 lanes.length (k0 K lanes) (T l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i9 true (fun M'=>f1 M' A) lanes K (binit - T l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,f1 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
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
  exact x5 (avM_fn:=fun M'=>f1 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=u7 hpairs hwf_l htr_u
    rw [hl,t6] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d9,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d9
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m8] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d9,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d9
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
         rw [Nat.testBit_land,m8] at this;simp [hb'] at this;exact this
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
 have hok:X m60 guard binit K l=true:=by
  unfold X
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e9]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact u7 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact u6 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact C7 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:c1 M req l=true:=by
  simp only [c1,List.all_eq_true,e9,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>c1 M req l&&X m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
end CircPNB
abbrev Cf:List (ℕ×ℕ):=[]
abbrev rL:List E:=V 28679 24579 Cf G
abbrev rX (k:ℕ) (s:J):Bool:=!N 28679 24579 4100 0xff 0 s.nb k s.ls s.pz s.ws
abbrev b9:List J:=((a4 28679 [] rL).filter (X 0xff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (T l),l⟩)
abbrev A4:List (ℕ×ℕ):=[(116480,4)]
abbrev rM:List E:=V 7456512 50432 A4 (B 3831)
abbrev rY (k:ℕ) (s:J):Bool:=!N 7456512 50432 7406080 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev j5:List J:=((a4 7456512 [] rM).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev Cg:List (ℕ×ℕ):=[(6923904,6)]
abbrev rN:List E:=V 27924211328 17179911296 Cg (B 1911)
abbrev rZ (k:ℕ) (s:J):Bool:=!N 27924211328 17179911296 10744300032 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev sK:List J:=((a4 27924211328 [] rN).filter (X 0x7ffffffff 32 33 7)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev Ch:List (ℕ×ℕ):=[]
abbrev rO:List E:=V 53261 49153 Ch G
abbrev sB (k:ℕ) (s:J):Bool:=!N 53261 49153 4108 0x1ff 0 s.nb k s.ls s.pz s.ws
abbrev sL:List J:=((a4 53261 [] rO).filter (X 0x1ff 0 0 3)).map (fun l=>⟨true,0,Nat.sub 0 (T l),l⟩)
abbrev Ci:List (ℕ×ℕ):=[(53261,4)]
abbrev rP:List E:=V 218157069 67158017 Ci (B 4094)
abbrev sC (k:ℕ) (s:J):Bool:=!N 218157069 67158017 150999052 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev sM:List J:=((a4 218157069 [] rP).filter (X 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev Cj:List (ℕ×ℕ):=[(53261,4)]
abbrev rQ:List E:=V 54093 49473 Cj G
abbrev sD (k:ℕ) (s:J):Bool:=!N 54093 49473 4620 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev sN:List J:=((a4 54093 [] rQ).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev Ak:List (ℕ×ℕ):=[(104000,4)]
abbrev jZ:List E:=V 104025 33857 Ak G
abbrev mD (k:ℕ) (s:J):Bool:=!N 104025 33857 70168 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev oJ:List J:=((a4 104025 [] jZ).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev Al:List (ℕ×ℕ):=[(20724842496,7),(323747859,6),(20406075411,6)]
abbrev kA:List E:=V 20724842515 17482121219 Al (B 1911)
abbrev mE (k:ℕ) (s:J):Bool:=!N 20724842515 17482121219 3242721296 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev oK:List J:=((a4 20724842515 [] kA).filter (X 0xfffffffff 133152 141473 8)).map (fun l=>⟨true,0,Nat.sub 141473 (T l),l⟩)
abbrev Am:List (ℕ×ℕ):=[(28679,4)]
abbrev kB:List E:=V 7516221447 24579 Am (B 4094)
abbrev mF (k:ℕ) (s:J):Bool:=!N 7516221447 24579 7516196868 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev oL:List J:=((a4 7516221447 [] kB).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev An:List (ℕ×ℕ):=[(187478016,7),(187432971,6),(2928651,6)]
abbrev kC:List E:=V 187478027 33857539 An (B 1911)
abbrev mG (k:ℕ) (s:J):Bool:=!N 187478027 33857539 153620488 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev oM:List J:=((a4 187478027 [] kC).filter (X 0xfffffffff 133152 141473 8)).map (fun l=>⟨true,0,Nat.sub 141473 (T l),l⟩)
abbrev Ao:List (ℕ×ℕ):=[(357912576,7),(221564928,7),(477216768,6)]
abbrev kD:List E:=V 494260224 335855616 Ao (B 3831)
abbrev mH (k:ℕ) (s:J):Bool:=!N 494260224 335855616 158404608 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev oN:List J:=((a4 494260224 [] kD).filter (X 0x7ffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (T l),l⟩)
abbrev Ap:List (ℕ×ℕ):=[(20401094675,4)]
abbrev kE:List E:=V 20719861779 17481859075 Ap (B 4094)
abbrev mI (k:ℕ) (s:J):Bool:=!N 20719861779 17481859075 3238002704 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev oO:List J:=((a4 20719861779 [] kE).filter (X 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev Aq:List (ℕ×ℕ):=[(45067,4)]
abbrev kF:List E:=V 184594443 33595395 Aq (B 4094)
abbrev mJ (k:ℕ) (s:J):Bool:=!N 184594443 33595395 150999048 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev oP:List J:=((a4 184594443 [] kF).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev Ar:List (ℕ×ℕ):=[(54093,7),(87381,6),(116508,6),(53261,4)]
abbrev kG:List E:=V 120669 50497 Ar (B 3835)
abbrev mK (k:ℕ) (s:J):Bool:=!N 120669 50497 70172 0xfffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev oQ:List J:=((a4 120669 [] kG).filter (X 0xfffffffff 8521760 9578657 8)).map (fun l=>⟨true,0,Nat.sub 9578657 (T l),l⟩)
abbrev As:List (ℕ×ℕ):=[]
abbrev kH:List E:=V 22548664341 17179885569 As (B 3807)
abbrev mL (k:ℕ) (s:J):Bool:=!N 22548664341 17179885569 5368778772 0x3ffff 0 s.nb k s.ls s.pz s.ws
abbrev oR:List J:=((a4 22548664341 [] kH).filter (X 0x3ffff 0 0 7)).map (fun l=>⟨true,0,Nat.sub 0 (T l),l⟩)
abbrev At:List (ℕ×ℕ):=[(20805,4)]
abbrev kI:List E:=V 87381 17729 At (B 2815)
abbrev mM (k:ℕ) (s:J):Bool:=!N 87381 17729 69652 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev oS:List J:=((a4 87381 [] kI).filter (X 0xfffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (T l),l⟩)
abbrev Au:List (ℕ×ℕ):=[(21474919680,4)]
abbrev kJ:List E:=V 30064887552 17179919616 Au (B 3327)
abbrev mN (k:ℕ) (s:J):Bool:=!N 30064887552 17179919616 12884967936 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev oT:List J:=((a4 30064887552 [] kJ).filter (X 0xfffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (T l),l⟩)
abbrev Av:List (ℕ×ℕ):=[(20805,4)]
abbrev kK:List E:=V 87381 17729 Av (B 3775)
abbrev mO (k:ℕ) (s:J):Bool:=!N 87381 17729 69652 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev oU:List J:=((a4 87381 [] kK).filter (X 0xfffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (T l),l⟩)
abbrev Aw:List (ℕ×ℕ):=[(20805,4)]
abbrev kL:List E:=V 87381 17729 Aw (B 4093)
abbrev mP (k:ℕ) (s:J):Bool:=!N 87381 17729 69652 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev oV:List J:=((a4 87381 [] kL).filter (X 0xfffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev Ax:List (ℕ×ℕ):=[(318844947,6),(184594443,6),(436314138,6)]
abbrev kM:List E:=V 453095451 302030851 Ax (B 1918)
abbrev mQ (k:ℕ) (s:J):Bool:=!N 453095451 302030851 151064600 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev oW:List J:=((a4 453095451 [] kM).filter (X 0xfffffffff 133152 141474 8)).map (fun l=>⟨true,0,Nat.sub 141474 (T l),l⟩)
abbrev Ay:List (ℕ×ℕ):=[]
abbrev kN:List E:=V 419532825 268468225 Ay (B 4094)
abbrev mR (k:ℕ) (s:J):Bool:=!N 419532825 268468225 151064600 0x3ffff 0 s.nb k s.ls s.pz s.ws
abbrev oX:List J:=((a4 419532825 [] kN).filter (X 0x3ffff 0 0 5)).map (fun l=>⟨true,0,Nat.sub 0 (T l),l⟩)
abbrev Az:List (ℕ×ℕ):=[(116480,4)]
abbrev kO:List E:=V 116508 50432 Az G
abbrev mS (k:ℕ) (s:J):Bool:=!N 116508 50432 66076 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev oY:List J:=((a4 116508 [] kO).filter (X 0xfffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev Ba:List (ℕ×ℕ):=[(1863687,6),(5058579,5)]
abbrev kP:List E:=V 6123543 286723 Ba G
abbrev mT (k:ℕ) (s:J):Bool:=!N 6123543 286723 5836820 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev oZ:List J:=((a4 6123543 [] kP).filter (X 0x7ffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (T l),l⟩)
abbrev U6:List (ℕ×ℕ):=[(120669,9)]
abbrev Qm:List E:=V 31138633565 17179919681 U6 (B 3835)
abbrev Tu (k:ℕ) (s:J):Bool:=!N 31138633565 17179919681 13958713884 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Wx:List J:=((a4 31138633565 [] Qm).filter (fun l=>c1 31138633565 [] l&&X 0x7fffffffffffffff 32 32 9 l)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev U7:List (ℕ×ℕ):=[(22548664341,8)]
abbrev Qn:List E:=V 31138633565 17179919681 U7 (B 3838)
abbrev Tv (k:ℕ) (s:J):Bool:=!N 31138633565 17179919681 13958713884 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Wy:List J:=((a4 31138633565 [258048] Qn).filter (fun l=>c1 31138633565 [258048] l&&X 0x7fffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev U8:List (ℕ×ℕ):=[(22548664341,8)]
abbrev Qo:List E:=V 31138633565 17179919681 U8 (B 3807)
abbrev Tw (k:ℕ) (s:J):Bool:=!N 31138633565 17179919681 13958713884 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Wz:List J:=((a4 31138633565 [63,258048] Qo).filter (fun l=>c1 31138633565 [63,258048] l&&X 0x7fffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev U9:List (ℕ×ℕ):=[(87381,8)]
abbrev Qp:List E:=V 31138633565 17179919681 U9 (B 2815)
abbrev Tx (k:ℕ) (s:J):Bool:=!N 31138633565 17179919681 13958713884 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Xa:List J:=((a4 31138633565 [67645734912,63,258048] Qp).filter (fun l=>c1 31138633565 [67645734912,63,258048] l&&X 0x7fffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev V0:List (ℕ×ℕ):=[(30064887552,8)]
abbrev Qq:List E:=V 31138633565 17179919681 V0 (B 3327)
abbrev Ty (k:ℕ) (s:J):Bool:=!N 31138633565 17179919681 13958713884 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Xb:List J:=((a4 31138633565 [17452565520,67645734912,63,258048] Qq).filter (fun l=>c1 31138633565 [17452565520,67645734912,63,258048] l&&X 0x7fffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev V1:List (ℕ×ℕ):=[(87381,8)]
abbrev Qr:List E:=V 31138633565 17179919681 V1 (B 3775)
abbrev Tz (k:ℕ) (s:J):Bool:=!N 31138633565 17179919681 13958713884 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Xc:List J:=((a4 31138633565 [8726282760,17452565520,67645734912,63,258048] Qr).filter (fun l=>c1 31138633565 [8726282760,17452565520,67645734912,63,258048] l&&X 0x7fffffffffffffff 32 33 9 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev V2:List (ℕ×ℕ):=[(22548665685,9)]
abbrev Qs:List E:=V 31138633565 17179919681 V2 (B 3837)
abbrev Ua (k:ℕ) (s:J):Bool:=!N 31138633565 17179919681 13958713884 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Xd:List J:=((a4 31138633565 [1090785345,8726282760,17452565520,67645734912,63,258048] Qs).filter (fun l=>c1 31138633565 [1090785345,8726282760,17452565520,67645734912,63,258048] l&&X 0x7fffffffffffffff 32 32 9 l)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev V3:List (ℕ×ℕ):=[(54093,6),(22548665664,6),(30064887552,6),(22548664341,6),(87381,6),(13958697805,7),(30064887580,7)]
abbrev Qt:List E:=V 31138633565 17179919681 V3 (B 3839)
abbrev Ub (k:ℕ) (s:J):Bool:=!N 31138633565 17179919681 13958713884 0x7fffffffffffffff 2233928386592 s.nb k s.ls s.pz s.ws
abbrev Xe:List J:=((a4 31138633565 [4032,1090785345,8726282760,17452565520,67645734912,63,258048] Qt).filter (fun l=>c1 31138633565 [4032,1090785345,8726282760,17452565520,67645734912,63,258048] l&&X 0x7fffffffffffffff 2233928386592 2373565954275 9 l)).map (fun l=>⟨true,0,Nat.sub 2373565954275 (T l),l⟩)
abbrev Bb:List (ℕ×ℕ):=[(22548579669,6),(26843547225,5)]
abbrev kQ:List E:=V 31138514781 17179870529 Bb (B 4093)
abbrev mU (k:ℕ) (s:J):Bool:=!N 31138514781 17179870529 13958644252 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev pA:List J:=((a4 31138514781 [] kQ).filter (X 0x7ffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (T l),l⟩)
abbrev Bc:List (ℕ×ℕ):=[(469876736,4)]
abbrev kR:List E:=V 30534647808 17515462656 Bc (B 3823)
abbrev mV (k:ℕ) (s:J):Bool:=!N 30534647808 17515462656 13019185152 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev pB:List J:=((a4 30534647808 [] kR).filter (X 0xfffff 32 34 6)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev Bd:List (ℕ×ℕ):=[(20406154432,9),(28998108864,7),(2929344,7),(27917395584,7)]
abbrev Ai:List E:=V 28998219456 17180173504 Bd (B 1917)
abbrev k7 (k:ℕ) (s:J):Bool:=!N 28998219456 17180173504 11818045952 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Bn:List J:=((a4 28998219456 [] Ai).filter (X 0x7fffffffffffffff 8521760 9320673 10)).map (fun l=>⟨true,0,Nat.sub 9320673 (T l),l⟩)
abbrev z4:List J:=[63].map (fun m=>let l:=v8 Ai m;⟨true,0,Nat.sub 9320673 (T l),l⟩)
abbrev r8:List J:=z4.flatMap (g6 28998219456 0x7fffffffffffffff 8521760 9)
abbrev Be:List (ℕ×ℕ):=[(28679,4)]
abbrev kS:List E:=V 117469191 100687875 Be (B 4094)
abbrev mW (k:ℕ) (s:J):Bool:=!N 117469191 100687875 16781316 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev pC:List J:=((a4 117469191 [] kS).filter (X 0x3ffff 32 33 5)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev Bf:List (ℕ×ℕ):=[(184594443,6),(117469191,6)]
abbrev kT:List E:=V 251719695 100720643 Bf (B 1918)
abbrev mX (k:ℕ) (s:J):Bool:=!N 251719695 100720643 150999052 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev pD:List J:=((a4 251719695 [] kT).filter (X 0x7ffffffff 2080 2210 8)).map (fun l=>⟨true,0,Nat.sub 2210 (T l),l⟩)
abbrev Bg:List (ℕ×ℕ):=[(108186,6)]
abbrev kU:List E:=V 6923930 42114 Bg (B 4093)
abbrev mY (k:ℕ) (s:J):Bool:=!N 6923930 42114 6881816 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev pE:List J:=((a4 6923930 [] kU).filter (X 0x7ffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev Bh:List (ℕ×ℕ):=[(116508,6),(108186,6)]
abbrev kV:List E:=V 124830 58754 Bh (B 4093)
abbrev mZ (k:ℕ) (s:J):Bool:=!N 124830 58754 66076 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev pF:List J:=((a4 124830 [] kV).filter (X 0x7ffffffff 2080 2080 6)).map (fun l=>⟨true,0,Nat.sub 2080 (T l),l⟩)
abbrev Bi:List (ℕ×ℕ):=[(7190208,9),(112347,9),(6923930,7),(5059795,7),(2929344,7),(2928651,7)]
abbrev Aj:List E:=V 7190235 304323 Bi (B 1915)
abbrev w8 (k:ℕ) (s:J):Bool:=!N 7190235 304323 6885912 0xffffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev Bo:List J:=((a4 7190235 [] Aj).filter (X 0xffffffffffffffff 34905131040 38177486945 10)).map (fun l=>⟨true,0,Nat.sub 38177486945 (T l),l⟩)
abbrev z5:List J:=[63].map (fun m=>let l:=v8 Aj m;⟨true,0,Nat.sub 38177486945 (T l),l⟩)
abbrev C0:List J:=z5.flatMap (g6 7190235 0xffffffffffffffff 34905131040 9)
abbrev Bj:List (ℕ×ℕ):=[(28998219456,11)]
abbrev kW:List E:=V 28998219483 17180173507 Bj (B 1917)
abbrev nA (k:ℕ) (s:J):Bool:=!N 28998219483 17180173507 11818045976 0x7ffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev pG:List J:=((a4 28998219483 [] kW).filter (X 0x7ffffffffffffffffffffffff 32 32 11)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev Bk:List (ℕ×ℕ):=[(28998219483,12)]
abbrev kX:List E:=V 63366479611 17180306659 Bk (B 1917)
abbrev nB (k:ℕ) (s:J):Bool:=!N 63366479611 17180306659 46186172952 0xfffffffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev pH:List J:=((a4 63366479611 [] kX).filter (X 0xfffffffffffffffffffffffffffffffffffffff 32 31 11)).map (fun l=>⟨true,0,Nat.sub 31 (T l),l⟩)
abbrev Bl:List (ℕ×ℕ):=[(419534400,6),(104025,6),(419432025,5)]
abbrev kY:List E:=V 419534425 268469313 Bl (B 4093)
abbrev nC (k:ℕ) (s:J):Bool:=!N 419534425 268469313 151065112 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev pI:List J:=((a4 419534425 [] kY).filter (X 0x7ffffffff 133152 141409 7)).map (fun l=>⟨true,0,Nat.sub 141409 (T l),l⟩)
abbrev Bm:List (ℕ×ℕ):=[]
abbrev kZ:List E:=V 14176747533 67108865 Bm (B 3823)
abbrev nD (k:ℕ) (s:J):Bool:=!N 14176747533 67108865 14109638668 0x3fff 0 s.nb k s.ls s.pz s.ws
abbrev pJ:List J:=((a4 14176747533 [] kZ).filter (X 0x3fff 0 0 5)).map (fun l=>⟨true,0,Nat.sub 0 (T l),l⟩)
abbrev V8:List (ℕ×ℕ):=[(22900985877,8),(486658077,8),(30534647808,7),(22900899861,6),(469876764,6),(352407573,6),(14176747533,6),(218157069,6),(22900985856,6)]
abbrev aF:List E:=V 31625170973 17515462657 V8 (B 3823)
abbrev cN (k:ℕ) (s:J):Bool:=!N 31625170973 17515462657 14109708316 0xfffffffffffffff 9150170671482912 s.nb k s.ls s.pz s.ws
abbrev eX:List J:=((a4 31625170973 [] aF).filter (X 0xfffffffffffffff 9150170671482912 10007999171930209 9)).map (fun l=>⟨true,0,Nat.sub 10007999171930209 (T l),l⟩)
abbrev V9:List (ℕ×ℕ):=[(87381,6),(22548665664,6),(22548579669,6)]
abbrev aG:List E:=V 22548665685 17179886913 V9 (B 4093)
abbrev cO (k:ℕ) (s:J):Bool:=!N 22548665685 17179886913 5368778772 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev eY:List J:=((a4 22548665685 [] aG).filter (X 0xfffffffff 133152 137313 7)).map (fun l=>⟨true,0,Nat.sub 137313 (T l),l⟩)
abbrev M5:List (ℕ×ℕ):=[(120669,9)]
abbrev Jk:List E:=V 31138633565 17179919681 M5 (B 3581)
abbrev Kn (k:ℕ) (s:J):Bool:=!N 31138633565 17179919681 13958713884 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Me:List J:=((a4 31138633565 [] Jk).filter (fun l=>c1 31138633565 [] l&&X 0x7fffffffffffffff 32 32 9 l)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev M6:List (ℕ×ℕ):=[(22548665685,9)]
abbrev Jl:List E:=V 31138633565 17179919681 M6 (B 3837)
abbrev Ko (k:ℕ) (s:J):Bool:=!N 31138633565 17179919681 13958713884 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Mf:List J:=((a4 31138633565 [8726282760] Jl).filter (fun l=>c1 31138633565 [8726282760] l&&X 0x7fffffffffffffff 32 32 9 l)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev M7:List (ℕ×ℕ):=[(22548665685,8),(26843649625,8),(104025,6),(26843649600,6),(22548579669,6),(87381,6),(22548665664,6),(13958697792,6),(116508,6),(30064887552,6),(54093,6)]
abbrev Jm:List E:=V 31138633565 17179919681 M7 (B 4093)
abbrev Kp (k:ℕ) (s:J):Bool:=!N 31138633565 17179919681 13958713884 0x7fffffffffffffff 37479099070394009632 s.nb k s.ls s.pz s.ws
abbrev Mg:List J:=((a4 31138633565 [4363141380,8726282760] Jm).filter (fun l=>c1 31138633565 [4363141380,8726282760] l&&X 0x7fffffffffffffff 37479099070394009632 40992764608243447905 9 l)).map (fun l=>⟨true,0,Nat.sub 40992764608243447905 (T l),l⟩)
abbrev W0:List (ℕ×ℕ):=[(323747859,7),(20719861779,7),(20406075411,6)]
abbrev aH:List E:=V 20724842515 17482121219 W0 (B 1918)
abbrev cP (k:ℕ) (s:J):Bool:=!N 20724842515 17482121219 3242721296 0xfffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev eZ:List J:=((a4 20724842515 [] aH).filter (X 0xfffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (T l),l⟩)
abbrev W1:List (ℕ×ℕ):=[(20724842515,9)]
abbrev aI:List E:=V 25087967255 17549230083 W1 (B 1918)
abbrev cQ (k:ℕ) (s:J):Bool:=!N 25087967255 17549230083 7538737172 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev fA:List J:=((a4 25087967255 [] aI).filter (X 0x7fffffffffffffff 32 32 9)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev W2:List (ℕ×ℕ):=[(251719695,9)]
abbrev aJ:List E:=V 251720655 100721091 W2 (B 1918)
abbrev cR (k:ℕ) (s:J):Bool:=!N 251720655 100721091 150999564 0xfffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev fB:List J:=((a4 251720655 [] aJ).filter (X 0xfffffffffffffff 32 32 9)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev W3:List (ℕ×ℕ):=[(385970199,9)]
abbrev aK:List E:=V 385971671 369124803 W3 (B 1918)
abbrev cS (k:ℕ) (s:J):Bool:=!N 385971671 369124803 16846868 0x7fffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev fC:List J:=((a4 385971671 [] aK).filter (X 0x7fffffffffffff 32 32 9)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev W4:List (ℕ×ℕ):=[(23622321558,6),(27917289114,6)]
abbrev aL:List E:=V 32212256670 17179870594 W4 (B 1918)
abbrev cT (k:ℕ) (s:J):Bool:=!N 32212256670 17179870594 15032386076 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev fD:List J:=((a4 32212256670 [] aL).filter (X 0x7ffffffff 2080 2145 7)).map (fun l=>⟨true,0,Nat.sub 2145 (T l),l⟩)
abbrev W5:List (ℕ×ℕ):=[(5059776,6)]
abbrev aM:List E:=V 5059795 271555 W5 (B 4093)
abbrev cU (k:ℕ) (s:J):Bool:=!N 5059795 271555 4788240 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev fE:List J:=((a4 5059795 [] aM).filter (X 0x7ffffffff 32 33 7)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev W6:List (ℕ×ℕ):=[(32212256670,8),(124830,8),(27917393946,6),(23622410262,6),(108186,6)]
abbrev aN:List E:=V 32212379550 17179927938 W6 (B 1918)
abbrev cV (k:ℕ) (s:J):Bool:=!N 32212379550 17179927938 15032451612 0xffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev fF:List J:=((a4 32212379550 [] aN).filter (X 0xffffffffffffffff 545392672 596523105 9)).map (fun l=>⟨true,0,Nat.sub 596523105 (T l),l⟩)
abbrev W7:List (ℕ×ℕ):=[(20719939603,9),(20724842515,9),(20406153216,8)]
abbrev aO:List E:=V 20724920339 17482129411 W7 (B 1887)
abbrev cW (k:ℕ) (s:J):Bool:=!N 20724920339 17482129411 3242790928 0xffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev fG:List J:=((a4 20724920339 [] aO).filter (X 0xffffffffffffff 133152 141409 10)).map (fun l=>⟨true,0,Nat.sub 141409 (T l),l⟩)
abbrev W8:List (ℕ×ℕ):=[(20724842496,6),(323747859,6),(20719861779,6),(20406075411,6)]
abbrev aP:List E:=V 20724842515 17482121219 W8 G
abbrev cX (k:ℕ) (s:J):Bool:=!N 20724842515 17482121219 3242721296 0xfffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev fH:List J:=((a4 20724842515 [] aP).filter (X 0xfffffffff 8521760 8788065 7)).map (fun l=>⟨true,0,Nat.sub 8788065 (T l),l⟩)
abbrev W9:List (ℕ×ℕ):=[(37449,4)]
abbrev aQ:List E:=V 45771 41155 W9 G
abbrev cY (k:ℕ) (s:J):Bool:=!N 45771 41155 4616 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev fI:List J:=((a4 45771 [] aQ).filter (X 0x3ffff 32 32 4)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev X0:List (ℕ×ℕ):=[(9850917,6),(1863687,6),(9318435,5)]
abbrev aR:List E:=V 10383399 417827 X0 (B 4094)
abbrev cZ (k:ℕ) (s:J):Bool:=!N 10383399 417827 9965572 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev fJ:List J:=((a4 10383399 [] aR).filter (X 0x7ffffffff 133152 137248 6)).map (fun l=>⟨true,0,Nat.sub 137248 (T l),l⟩)
abbrev M8:List (ℕ×ℕ):=[(29451204288,12)]
abbrev Jn:List E:=V 29451204315 17482163395 M8 (B 1917)
abbrev Kq (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Mh:List J:=((a4 29451204315 [] Jn).filter (fun l=>c1 29451204315 [] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 32 12 l)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev M9:List (ℕ×ℕ):=[(20724920339,11)]
abbrev Jo:List E:=V 29451204315 17482163395 M9 (B 1887)
abbrev Kr (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Mi:List J:=((a4 29451204315 [4032] Jo).filter (fun l=>c1 29451204315 [4032] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 33 12 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev N0:List (ℕ×ℕ):=[(29444124699,11)]
abbrev Jp:List E:=V 29451204315 17482163395 N0 (B 1903)
abbrev Ks (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Mj:List J:=((a4 29451204315 [67645734912,4032] Jp).filter (fun l=>c1 29451204315 [67645734912,4032] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 33 12 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev N1:List (ℕ×ℕ):=[(20724920339,11)]
abbrev Jq:List E:=V 29451204315 17482163395 N1 (B 1911)
abbrev Kt (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Mk:List J:=((a4 29451204315 [1056964608,67645734912,4032] Jq).filter (fun l=>c1 29451204315 [1056964608,67645734912,4032] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 33 12 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev N2:List (ℕ×ℕ):=[(460173339,11)]
abbrev Jr:List E:=V 29451204315 17482163395 N2 (B 1918)
abbrev Ku (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ml:List J:=((a4 29451204315 [16515072,1056964608,67645734912,4032] Jr).filter (fun l=>c1 29451204315 [16515072,1056964608,67645734912,4032] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 33 12 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev N3:List (ℕ×ℕ):=[(7190235,11)]
abbrev Js:List E:=V 29451204315 17482163395 N3 (B 1915)
abbrev Kv (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Mm:List J:=((a4 29451204315 [63,16515072,1056964608,67645734912,4032] Js).filter (fun l=>c1 29451204315 [63,16515072,1056964608,67645734912,4032] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 33 12 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev N4:List (ℕ×ℕ):=[(28998219456,10),(460173339,10),(29444124699,10),(20724842515,8),(27917289114,6),(20719861779,6),(2929355,7),(187432971,6),(108186,6),(20724842496,6),(20406075411,6)]
abbrev M4:List E:=V 29451204315 17482163395 N4 (B 1919)
abbrev d2 (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb k s.ls s.pz s.ws
abbrev O8:List J:=((a4 29451204315 [258048,63,16515072,1056964608,67645734912,4032] M4).filter (fun l=>c1 29451204315 [258048,63,16515072,1056964608,67645734912,4032] l&&X 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 44506430077372868770 12 l)).map (fun l=>⟨true,0,Nat.sub 44506430077372868770 (T l),l⟩)
abbrev y3:List J:=[511].map (fun m=>let l:=v8 M4 m;⟨true,0,Nat.sub 44506430077372868770 (T l),l⟩)
abbrev c5:List J:=y3.flatMap (g6 29451204315 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 11)
abbrev g4:List J:=((c5.drop 1).take 1).flatMap (g6 29451204315 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 10)
abbrev j7:List J:=((c5.drop 6).take 1).flatMap (g6 29451204315 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 10)
abbrev X1:List (ℕ×ℕ):=[(87381,6),(352322901,5)]
abbrev aS:List E:=V 352408917 335562049 X1 (B 4093)
abbrev dA (k:ℕ) (s:J):Bool:=!N 352408917 335562049 16846868 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev fK:List J:=((a4 352408917 [] aS).filter (X 0x7ffffffff 2080 2209 7)).map (fun l=>⟨true,0,Nat.sub 2209 (T l),l⟩)
abbrev X2:List (ℕ×ℕ):=[(54093,6),(45771,5)]
abbrev aT:List E:=V 62415 57795 X2 G
abbrev dB (k:ℕ) (s:J):Bool:=!N 62415 57795 4620 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev fL:List J:=((a4 62415 [] aT).filter (X 0xffffffff 2080 2144 6)).map (fun l=>⟨true,0,Nat.sub 2144 (T l),l⟩)
abbrev X3:List (ℕ×ℕ):=[(3994560,7),(62415,7),(1864135,7),(2929344,6),(3461952,6)]
abbrev aU:List E:=V 3994575 319939 X3 (B 4093)
abbrev dC (k:ℕ) (s:J):Bool:=!N 3994575 319939 3674636 0x7fffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev fM:List J:=((a4 3994575 [] aU).filter (X 0x7fffffffffffffff 545392672 579475553 8)).map (fun l=>⟨true,0,Nat.sub 579475553 (T l),l⟩)
abbrev X4:List (ℕ×ℕ):=[(323826880,8)]
abbrev aV:List E:=V 323826899 302261443 X4 (B 4093)
abbrev dD (k:ℕ) (s:J):Bool:=!N 323826899 302261443 21565456 0x3fffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev fN:List J:=((a4 323826899 [] aV).filter (X 0x3fffffffffffff 32 32 8)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev X5:List (ℕ×ℕ):=[(352407573,7),(218157069,7),(419532825,6),(53261,4)]
abbrev aW:List E:=V 486658077 335593473 X5 (B 4094)
abbrev dE (k:ℕ) (s:J):Bool:=!N 486658077 335593473 151064604 0x7ffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev fO:List J:=((a4 486658077 [] aW).filter (X 0x7ffffffff 8521760 9578593 8)).map (fun l=>⟨true,0,Nat.sub 9578593 (T l),l⟩)
abbrev X6:List (ℕ×ℕ):=[(20724920320,8),(323747859,7),(318844947,6),(20719861779,6)]
abbrev aX:List E:=V 20724920339 17482129411 X6 (B 4079)
abbrev dF (k:ℕ) (s:J):Bool:=!N 20724920339 17482129411 3242790928 0xffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev fP:List J:=((a4 20724920339 [] aX).filter (X 0xffffffffffffff 8521760 9320609 9)).map (fun l=>⟨true,0,Nat.sub 9320609 (T l),l⟩)
abbrev X7:List (ℕ×ℕ):=[(419534400,7),(104025,7),(419532825,6)]
abbrev aY:List E:=V 419534425 268469313 X7 (B 4091)
abbrev dG (k:ℕ) (s:J):Bool:=!N 419534425 268469313 151065112 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev fQ:List J:=((a4 419534425 [] aY).filter (X 0x7ffffffff 133152 141409 8)).map (fun l=>⟨true,0,Nat.sub 141409 (T l),l⟩)
abbrev X8:List (ℕ×ℕ):=[]
abbrev aZ:List E:=V 22554169344 17180147712 X8 (B 3831)
abbrev dH (k:ℕ) (s:J):Bool:=!N 22554169344 17180147712 5374021632 0x3ffff 0 s.nb k s.ls s.pz s.ws
abbrev fR:List J:=((a4 22554169344 [] aZ).filter (X 0x3ffff 0 0 6)).map (fun l=>⟨true,0,Nat.sub 0 (T l),l⟩)
abbrev X9:List (ℕ×ℕ):=[(26843648025,7),(27917393946,7)]
abbrev bA:List E:=V 28991139867 17179910147 X9 (B 3551)
abbrev dI (k:ℕ) (s:J):Bool:=!N 28991139867 17179910147 11811229720 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev fS:List J:=((a4 28991139867 [] bA).filter (X 0x7ffffffff 2080 2145 8)).map (fun l=>⟨true,0,Nat.sub 2145 (T l),l⟩)
abbrev Y0:List (ℕ×ℕ):=[(31138633565,10)]
abbrev bB:List E:=V 67645997055 17180061155 Y0 (B 3839)
abbrev dJ (k:ℕ) (s:J):Bool:=!N 67645997055 17180061155 50465935900 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev fT:List J:=((a4 67645997055 [] bB).filter (X 0x7fffffffffffffffffffffffffffffffffff 32 33 11)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev Y1:List (ℕ×ℕ):=[(67645997055,12),(31146235712,10)]
abbrev bC:List E:=V 67662512127 17180323299 Y1 (B 3839)
abbrev dK (k:ℕ) (s:J):Bool:=!N 67662512127 17180323299 50482188828 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev fU:List J:=((a4 67662512127 [] bC).filter (X 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2080 2208 12)).map (fun l=>⟨true,0,Nat.sub 2208 (T l),l⟩)
abbrev Y2:List (ℕ×ℕ):=[(117440519,4)]
abbrev bD:List E:=V 7633633287 100663299 Y2 (B 1663)
abbrev dL (k:ℕ) (s:J):Bool:=!N 7633633287 100663299 7532969988 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev fV:List J:=((a4 7633633287 [] bD).filter (X 0xfffff 32 35 7)).map (fun l=>⟨true,0,Nat.sub 35 (T l),l⟩)
abbrev Y3:List (ℕ×ℕ):=[(104025,6)]
abbrev bE:List E:=V 112347 42179 Y3 G
abbrev dM (k:ℕ) (s:J):Bool:=!N 112347 42179 70168 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev fW:List J:=((a4 112347 [] bE).filter (X 0x7ffffffff 32 32 6)).map (fun l=>⟨true,0,Nat.sub 32 (T l),l⟩)
abbrev Y4:List (ℕ×ℕ):=[(20724842515,8),(20406076627,7),(20724843712,7),(323749075,7),(20719862995,7)]
abbrev bF:List E:=V 20724843731 17482122435 Y4 G
abbrev dN (k:ℕ) (s:J):Bool:=!N 20724843731 17482122435 3242721296 0x3fffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev fX:List J:=((a4 20724843731 [] bF).filter (X 0x3fffffffffffff 545392672 562436192 8)).map (fun l=>⟨true,0,Nat.sub 562436192 (T l),l⟩)
abbrev Y5:List (ℕ×ℕ):=[(30064885760,4),(53261,4)]
abbrev bG:List E:=V 31138631709 17179918337 Y5 G
abbrev dO (k:ℕ) (s:J):Bool:=!N 31138631709 17179918337 13958713372 0xffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev fY:List J:=((a4 31138631709 [] bG).filter (X 0xffffffff 2080 2145 5)).map (fun l=>⟨true,0,Nat.sub 2145 (T l),l⟩)
abbrev Y6:List (ℕ×ℕ):=[(7518056455,7),(6123543,7),(20406075411,6),(23622410262,6),(24702185472,6),(22554169365,6),(20401172499,6),(1331205,4)]
abbrev bH:List E:=V 24702185495 17180155907 Y6 G
abbrev dP (k:ℕ) (s:J):Bool:=!N 24702185495 17180155907 7522029588 0xfffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev fZ:List J:=((a4 24702185495 [] bH).filter (X 0xfffffffffffffff 142971416741920 160703223310433 8)).map (fun l=>⟨true,0,Nat.sub 160703223310433 (T l),l⟩)
abbrev N5:List (ℕ×ℕ):=[(2928651,7),(436314138,6),(426086400,6),(323825664,6)]
abbrev Jt:List E:=V 460173339 302292995 N5 (B 4091)
abbrev Kw (k:ℕ) (s:J):Bool:=!N 460173339 302292995 157880344 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Mn:List J:=((a4 460173339 [] Jt).filter (fun l=>c1 460173339 [] l&&X 0x7fffffffffffffff 8521760 9054369 8 l)).map (fun l=>⟨true,0,Nat.sub 9054369 (T l),l⟩)
abbrev N6:List (ℕ×ℕ):=[(323747859,7),(419532825,6),(436314138,6),(187478016,6)]
abbrev Ju:List E:=V 460173339 302292995 N6 (B 4079)
abbrev Kx (k:ℕ) (s:J):Bool:=!N 460173339 302292995 157880344 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Mo:List J:=((a4 460173339 [258048] Ju).filter (fun l=>c1 460173339 [258048] l&&X 0x7fffffffffffffff 8521760 9054369 8 l)).map (fun l=>⟨true,0,Nat.sub 9054369 (T l),l⟩)
abbrev N7:List (ℕ×ℕ):=[(460062747,7),(7188507,7),(2928651,6),(323747859,6),(426086425,6),(187478016,6),(323825664,6),(443129856,5)]
abbrev Jv:List E:=V 460173339 302292995 N7 G
abbrev Ky (k:ℕ) (s:J):Bool:=!N 460173339 302292995 157880344 0x7fffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev Mp:List J:=((a4 460173339 [1056964608,258048] Jv).filter (fun l=>c1 460173339 [1056964608,258048] l&&X 0x7fffffffffffffff 142971416741920 156305176799329 8 l)).map (fun l=>⟨true,0,Nat.sub 156305176799329 (T l),l⟩)
abbrev N8:List (ℕ×ℕ):=[(425985600,8)]
abbrev Jw:List E:=V 29451204315 17482163395 N8 (B 4077)
abbrev Kz (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Mq:List J:=((a4 29451204315 [] Jw).filter (fun l=>c1 29451204315 [] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 35 11 l)).map (fun l=>⟨true,0,Nat.sub 35 (T l),l⟩)
abbrev N9:List (ℕ×ℕ):=[(426086400,8)]
abbrev Jx:List E:=V 29451204315 17482163395 N9 (B 3567)
abbrev La (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Mr:List J:=((a4 29451204315 [4032] Jx).filter (fun l=>c1 29451204315 [4032] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 35 11 l)).map (fun l=>⟨true,0,Nat.sub 35 (T l),l⟩)
abbrev O0:List (ℕ×ℕ):=[(20724920339,10)]
abbrev Jy:List E:=V 29451204315 17482163395 O0 (B 4079)
abbrev Lb (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ms:List J:=((a4 29451204315 [8726282760,4032] Jy).filter (fun l=>c1 29451204315 [8726282760,4032] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 33 11 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev O1:List (ℕ×ℕ):=[(26843648025,8)]
abbrev Jz:List E:=V 29451204315 17482163395 O1 (B 3582)
abbrev Lc (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Mt:List J:=((a4 29451204315 [1056964608] Jz).filter (fun l=>c1 29451204315 [1056964608] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 35 11 l)).map (fun l=>⟨true,0,Nat.sub 35 (T l),l⟩)
abbrev O2:List (ℕ×ℕ):=[(20724920339,10)]
abbrev Ka:List E:=V 29451204315 17482163395 O2 (B 4094)
abbrev Ld (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Mu:List J:=((a4 29451204315 [8726282760,1056964608] Ka).filter (fun l=>c1 29451204315 [8726282760,1056964608] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 33 11 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev O3:List (ℕ×ℕ):=[(28998219456,10)]
abbrev Kb:List E:=V 29451204315 17482163395 O3 (B 4093)
abbrev Le (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Mv:List J:=((a4 29451204315 [63,1056964608] Kb).filter (fun l=>c1 29451204315 [63,1056964608] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 33 11 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev O4:List (ℕ×ℕ):=[(460173312,9)]
abbrev Kc:List E:=V 29451204315 17482163395 O4 (B 4087)
abbrev Lf (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Mw:List J:=((a4 29451204315 [4032,63,1056964608] Kc).filter (fun l=>c1 29451204315 [4032,63,1056964608] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 34 11 l)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev K4:List (ℕ×ℕ):=[(28991139867,9)]
abbrev Gs:List E:=V 29451204315 17482163395 K4 (B 3551)
abbrev Hd (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ie:List J:=((a4 29451204315 [16515072,4032,63,1056964608] Gs).filter (fun l=>c1 29451204315 [16515072,4032,63,1056964608] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 34 11 l)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev K5:List (ℕ×ℕ):=[(20406153235,9)]
abbrev Gt:List E:=V 29451204315 17482163395 K5 (B 4063)
abbrev He (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev If:List J:=((a4 29451204315 [8726282760,16515072,4032,63,1056964608] Gt).filter (fun l=>c1 29451204315 [8726282760,16515072,4032,63,1056964608] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 34 11 l)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev K6:List (ℕ×ℕ):=[(419534425,9),(2928651,7),(20724843731,9),(27917395584,7)]
abbrev Gu:List E:=V 29451204315 17482163395 K6 (B 4091)
abbrev Hf (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev Ig:List J:=((a4 29451204315 [67645734912,16515072,4032,63,1056964608] Gu).filter (fun l=>c1 29451204315 [67645734912,16515072,4032,63,1056964608] l&&X 0x7fffffffffffffffffffffffffffffffffff 8521760 9578786 11 l)).map (fun l=>⟨true,0,Nat.sub 9578786 (T l),l⟩)
abbrev K7:List (ℕ×ℕ):=[(26850203200,9)]
abbrev Gv:List E:=V 29451204315 17482163395 K7 (B 3583)
abbrev Hg (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ih:List J:=((a4 29451204315 [258048,67645734912,16515072,4032,63,1056964608] Gv).filter (fun l=>c1 29451204315 [258048,67645734912,16515072,4032,63,1056964608] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 34 11 l)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev K8:List (ℕ×ℕ):=[(20406153235,9)]
abbrev Gw:List E:=V 29451204315 17482163395 K8 (B 3071)
abbrev Hh (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ii:List J:=((a4 29451204315 [8726282760,258048,67645734912,16515072,4032,63,1056964608] Gw).filter (fun l=>c1 29451204315 [8726282760,258048,67645734912,16515072,4032,63,1056964608] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 34 11 l)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev K9:List (ℕ×ℕ):=[(28998219456,10)]
abbrev Gx:List E:=V 29451204315 17482163395 K9 (B 3967)
abbrev Hi (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ij:List J:=((a4 29451204315 [17452565520,8726282760,258048,67645734912,16515072,4032,63,1056964608] Gx).filter (fun l=>c1 29451204315 [17452565520,8726282760,258048,67645734912,16515072,4032,63,1056964608] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 33 11 l)).map (fun l=>⟨true,0,Nat.sub 33 (T l),l⟩)
abbrev L3:List (ℕ×ℕ):=[(20724920320,9)]
abbrev Gy:List E:=V 29451204315 17482163395 L3 (B 4031)
abbrev Hj (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev Ik:List J:=((a4 29451204315 [2181570690,17452565520,8726282760,258048,67645734912,16515072,4032,63,1056964608] Gy).filter (fun l=>c1 29451204315 [2181570690,17452565520,8726282760,258048,67645734912,16515072,4032,63,1056964608] l&&X 0x7fffffffffffffffffffffffffffffffffff 32 34 11 l)).map (fun l=>⟨true,0,Nat.sub 34 (T l),l⟩)
abbrev L5:List (ℕ×ℕ):=[(20724842515,8),(29451202560,9),(29444124699,9),(460173339,9),(28998217755,9),(2929344,6),(323825664,6),(20401172499,6),(27917393946,6),(443129856,5),(419534400,6),(27917289114,5)]
abbrev K3:List E:=V 29451204315 17482163395 L5 G
abbrev v3 (k:ℕ) (s:J):Bool:=!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 2398662340505216616480 s.nb k s.ls s.pz s.ws
abbrev M2:List J:=((a4 29451204315 [1090785345,2181570690,17452565520,8726282760,258048,67645734912,16515072,4032,63,1056964608] K3).filter (fun l=>c1 29451204315 [1090785345,2181570690,17452565520,8726282760,258048,67645734912,16515072,4032,63,1056964608] l&&X 0x7fffffffffffffffffffffffffffffffffff 2398662340505216616480 2847258321902453270691 11 l)).map (fun l=>⟨true,0,Nat.sub 2847258321902453270691 (T l),l⟩)
abbrev y0:List J:=[1023].map (fun m=>let l:=v8 K3 m;⟨true,0,Nat.sub 2847258321902453270691 (T l),l⟩)
abbrev B3:List J:=y0.flatMap (g6 29451204315 0x7fffffffffffffffffffffffffffffffffff 2398662340505216616480 10)
abbrev P0:List (ℕ×ℕ):=[(11814088715,8),(20724842515,9),(27917395610,9),(56908533813,9),(28998219456,10),(39738298405,8)]
abbrev Oh:List E:=V 68719476735 18086292963 P0 (B 1887)
abbrev P1:List (ℕ×ℕ):=[(62159818809,11)]
abbrev Oi:List E:=V 68719476735 18086292963 P1 (B 1903)
abbrev P2:List (ℕ×ℕ):=[(28998219456,10),(28360417280,8),(835129393,9),(187478720,9),(20724842515,9)]
abbrev Oj:List E:=V 68719476735 18086292963 P2 (B 1911)
abbrev P3:List (ℕ×ℕ):=[(7190235,11)]
abbrev Ok:List E:=V 68719476735 18086292963 P3 (B 1915)
abbrev P4:List (ℕ×ℕ):=[(63366479611,12)]
abbrev Ol:List E:=V 68719476735 18086292963 P4 (B 1917)
abbrev P5:List (ℕ×ℕ):=[(56922427445,10),(460173339,10),(62159818809,10),(25087967255,10),(251720655,10),(889412981,10),(32715694110,10)]
abbrev Om:List E:=V 68719476735 18086292963 P5 (B 1918)
abbrev P6:List (ℕ×ℕ):=[(29451204315,13)]
abbrev On:List E:=V 68719476735 18086292963 P6 (B 1919)
abbrev P7:List (ℕ×ℕ):=[(56908533813,9)]
abbrev Oo:List E:=V 68719476735 18086292963 P7 (B 2015)
abbrev P8:List (ℕ×ℕ):=[(971477049,10)]
abbrev Op:List E:=V 68719476735 18086292963 P8 (B 2031)
abbrev P9:List (ℕ×ℕ):=[(971477049,10)]
abbrev Oq:List E:=V 68719476735 18086292963 P9 (B 2039)
abbrev Q0:List (ℕ×ℕ):=[(971477049,10)]
abbrev Os:List E:=V 68719476735 18086292963 Q0 (B 2043)
abbrev Q1:List (ℕ×ℕ):=[(55834791220,8),(11983725,9),(52626398272,8),(52626197617,8),(835132529,9),(60129775104,6)]
abbrev Ot:List E:=V 68719476735 18086292963 Q1 (B 2045)
abbrev Q2:List (ℕ×ℕ):=[(971477049,10)]
abbrev Ou:List E:=V 68719476735 18086292963 Q2 (B 2046)
abbrev Q3:List (ℕ×ℕ):=[(971477049,10)]
abbrev Ov:List E:=V 68719476735 18086292963 Q3 (B 2047)
abbrev Q4:List (ℕ×ℕ):=[(24696156183,9)]
abbrev Ow:List E:=V 68719476735 18086292963 Q4 (B 3039)
abbrev Q5:List (ℕ×ℕ):=[(20724920339,10)]
abbrev Ox:List E:=V 68719476735 18086292963 Q5 (B 3055)
abbrev Q6:List (ℕ×ℕ):=[(460173312,9)]
abbrev Oy:List E:=V 68719476735 18086292963 Q6 (B 3063)
abbrev Q7:List (ℕ×ℕ):=[(24696156183,9)]
abbrev Oz:List E:=V 68719476735 18086292963 Q7 (B 3067)
abbrev Q8:List (ℕ×ℕ):=[(31138633565,10)]
abbrev Pa:List E:=V 68719476735 18086292963 Q8 (B 3069)
abbrev Q9:List (ℕ×ℕ):=[(24696156183,9)]
abbrev Pb:List E:=V 68719476735 18086292963 Q9 (B 3070)
abbrev R0:List (ℕ×ℕ):=[(24696156183,9)]
abbrev Pc:List E:=V 68719476735 18086292963 R0 (B 3071)
abbrev R1:List (ℕ×ℕ):=[(28991139867,9)]
abbrev Pd:List E:=V 68719476735 18086292963 R1 (B 3551)
abbrev R2:List (ℕ×ℕ):=[(419534425,9)]
abbrev Pe:List E:=V 68719476735 18086292963 R2 (B 3567)
abbrev R3:List (ℕ×ℕ):=[(460173312,9)]
abbrev Pf:List E:=V 68719476735 18086292963 R3 (B 3575)
abbrev R4:List (ℕ×ℕ):=[(419534425,9)]
abbrev Pg:List E:=V 68719476735 18086292963 R4 (B 3579)
abbrev R5:List (ℕ×ℕ):=[(419534425,9)]
abbrev Ph:List E:=V 68719476735 18086292963 R5 (B 3581)
abbrev R6:List (ℕ×ℕ):=[(486658077,9)]
abbrev Pi:List E:=V 68719476735 18086292963 R6 (B 3582)
abbrev R7:List (ℕ×ℕ):=[(419534425,9)]
abbrev Pj:List E:=V 68719476735 18086292963 R7 (B 3583)
abbrev R8:List (ℕ×ℕ):=[(67662512127,13)]
abbrev Pk:List E:=V 68719476735 18086292963 R8 (B 3807)
abbrev R9:List (ℕ×ℕ):=[(31625170973,10)]
abbrev Pl:List E:=V 68719476735 18086292963 R9 (B 3823)
abbrev S0:List (ℕ×ℕ):=[(67662512127,13)]
abbrev Pm:List E:=V 68719476735 18086292963 S0 (B 3831)
abbrev S1:List (ℕ×ℕ):=[(67662512127,13)]
abbrev Pn:List E:=V 68719476735 18086292963 S1 (B 3835)
abbrev S2:List (ℕ×ℕ):=[(67662512127,13)]
abbrev Po:List E:=V 68719476735 18086292963 S2 (B 3837)
abbrev S3:List (ℕ×ℕ):=[(67662512127,13)]
abbrev Pp:List E:=V 68719476735 18086292963 S3 (B 3838)
abbrev S4:List (ℕ×ℕ):=[(67662512127,13)]
abbrev Pq:List E:=V 68719476735 18086292963 S4 (B 3839)
abbrev S5:List (ℕ×ℕ):=[(24696156183,9)]
abbrev Pr:List E:=V 68719476735 18086292963 S5 (B 3935)
abbrev S6:List (ℕ×ℕ):=[(20724920339,10)]
abbrev Ps:List E:=V 68719476735 18086292963 S6 (B 3951)
abbrev S7:List (ℕ×ℕ):=[(460173312,9)]
abbrev Pt:List E:=V 68719476735 18086292963 S7 (B 3959)
abbrev S8:List (ℕ×ℕ):=[(460173339,10)]
abbrev Pu:List E:=V 68719476735 18086292963 S8 (B 3963)
abbrev S9:List (ℕ×ℕ):=[(20406154432,8),(23622411670,8),(3994575,9),(20406076627,8),(323826899,9)]
abbrev Pv:List E:=V 68719476735 18086292963 S9 (B 3965)
abbrev T0:List (ℕ×ℕ):=[(460173339,10)]
abbrev Pw:List E:=V 68719476735 18086292963 T0 (B 3966)
abbrev T1:List (ℕ×ℕ):=[(460173339,10)]
abbrev Px:List E:=V 68719476735 18086292963 T1 (B 3967)
abbrev T2:List (ℕ×ℕ):=[(24696156183,9)]
abbrev Py:List E:=V 68719476735 18086292963 T2 (B 3999)
abbrev T3:List (ℕ×ℕ):=[(486658077,9)]
abbrev Pz:List E:=V 68719476735 18086292963 T3 (B 4015)
abbrev T4:List (ℕ×ℕ):=[(460173312,9)]
abbrev Qa:List E:=V 68719476735 18086292963 T4 (B 4023)
abbrev T5:List (ℕ×ℕ):=[(419534425,9)]
abbrev Qb:List E:=V 68719476735 18086292963 T5 (B 4027)
abbrev T6:List (ℕ×ℕ):=[(31138633565,10)]
abbrev Qc:List E:=V 68719476735 18086292963 T6 (B 4029)
abbrev T7:List (ℕ×ℕ):=[(486658077,9)]
abbrev Qd:List E:=V 68719476735 18086292963 T7 (B 4030)
abbrev T8:List (ℕ×ℕ):=[(486658077,9)]
abbrev Qe:List E:=V 68719476735 18086292963 T8 (B 4031)
abbrev T9:List (ℕ×ℕ):=[(24696156183,9)]
abbrev Qf:List E:=V 68719476735 18086292963 T9 (B 4063)
abbrev U0:List (ℕ×ℕ):=[(20724920339,10)]
abbrev Qg:List E:=V 68719476735 18086292963 U0 (B 4079)
abbrev U1:List (ℕ×ℕ):=[(460173312,9)]
abbrev Qh:List E:=V 68719476735 18086292963 U1 (B 4087)
abbrev U2:List (ℕ×ℕ):=[(419534425,9)]
abbrev Qi:List E:=V 68719476735 18086292963 U2 (B 4091)
abbrev U3:List (ℕ×ℕ):=[(31138633565,10)]
abbrev Qj:List E:=V 68719476735 18086292963 U3 (B 4093)
abbrev U4:List (ℕ×ℕ):=[(486658077,9)]
abbrev Qk:List E:=V 68719476735 18086292963 U4 (B 4094)
abbrev U5:List (ℕ×ℕ):=[(29451204315,12)]
abbrev Ql:List E:=V 68719476735 18086292963 U5 (B 4095)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rR:Z 28679 24579 4100 0xff 0 0 3 Cf=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rS:Z 7456512 50432 7406080 0xfffff 32 33 5 A4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rT:Z 27924211328 17179911296 10744300032 0x7ffffffff 32 33 7 Cg=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rU:Z 53261 49153 4108 0x1ff 0 0 3 Ch=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rV:Z 218157069 67158017 150999052 0xfffff 32 34 6 Ci=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rW:Z 54093 49473 4620 0xfffff 32 33 5 Cj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lA:Z 104025 33857 70168 0xfffff 32 33 5 Ak=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lB:Z 20724842515 17482121219 3242721296 0xfffffffff 133152 141473 8 Al=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lC:Z 7516221447 24579 7516196868 0xfffff 32 33 5 Am=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lD:Z 187478027 33857539 153620488 0xfffffffff 133152 141473 8 An=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lE:Z 494260224 335855616 158404608 0x7ffffffff 133152 141409 8 Ao=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lF:Z 20719861779 17481859075 3238002704 0xfffff 32 34 6 Ap=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lG:Z 184594443 33595395 150999048 0xfffff 32 33 5 Aq=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lH:Z 120669 50497 70172 0xfffffffff 8521760 9578657 8 Ar=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lI:Z 22548664341 17179885569 5368778772 0x3ffff 0 0 7 As=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lJ:Z 87381 17729 69652 0xfffff 32 35 7 At=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lK:Z 30064887552 17179919616 12884967936 0xfffff 32 35 7 Au=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lL:Z 87381 17729 69652 0xfffff 32 35 7 Av=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lM:Z 87381 17729 69652 0xfffff 32 33 5 Aw=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lN:Z 453095451 302030851 151064600 0xfffffffff 133152 141474 8 Ax=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lO:Z 419532825 268468225 151064600 0x3ffff 0 0 5 Ay=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lP:Z 116508 50432 66076 0xfffff 32 32 4 Az=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lQ:Z 6123543 286723 5836820 0x7ffffffff 2080 2144 6 Ba=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zw:Z 31138633565 17179919681 13958713884 0x7fffffffffffffff 32 32 9 U6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zx:Z 31138633565 17179919681 13958713884 0x7fffffffffffffff 32 33 9 U7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zy:Z 31138633565 17179919681 13958713884 0x7fffffffffffffff 32 33 9 U8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zz:Z 31138633565 17179919681 13958713884 0x7fffffffffffffff 32 33 9 U9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aA:Z 31138633565 17179919681 13958713884 0x7fffffffffffffff 32 33 9 V0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aB:Z 31138633565 17179919681 13958713884 0x7fffffffffffffff 32 33 9 V1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aC:Z 31138633565 17179919681 13958713884 0x7fffffffffffffff 32 32 9 V2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aD:Z 31138633565 17179919681 13958713884 0x7fffffffffffffff 2233928386592 2373565954275 9 V3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lR:Z 31138514781 17179870529 13958644252 0x7ffffffff 2080 2144 6 Bb=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lS:Z 30534647808 17515462656 13019185152 0xfffff 32 34 6 Bc=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lT:Z 28998219456 17180173504 11818045952 0x7fffffffffffffff 8521760 9320673 10 Bd=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lU:Z 117469191 100687875 16781316 0x3ffff 32 33 5 Be=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lV:Z 251719695 100720643 150999052 0x7ffffffff 2080 2210 8 Bf=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lW:Z 6923930 42114 6881816 0x7ffffffff 32 32 6 Bg=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lX:Z 124830 58754 66076 0x7ffffffff 2080 2080 6 Bh=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lY:Z 7190235 304323 6885912 0xffffffffffffffff 34905131040 38177486945 10 Bi=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lZ:Z 28998219483 17180173507 11818045976 0x7ffffffffffffffffffffffff 32 32 11 Bj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mA:Z 63366479611 17180306659 46186172952 0xfffffffffffffffffffffffffffffffffffffff 32 31 11 Bk=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mB:Z 419534425 268469313 151065112 0x7ffffffff 133152 141409 7 Bl=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mC:Z 14176747533 67108865 14109638668 0x3fff 0 0 5 Bm=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bI:Z 31625170973 17515462657 14109708316 0xfffffffffffffff 9150170671482912 10007999171930209 9 V8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bJ:Z 22548665685 17179886913 5368778772 0xfffffffff 133152 137313 7 V9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ta:Z 31138633565 17179919681 13958713884 0x7fffffffffffffff 32 32 9 M5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tb:Z 31138633565 17179919681 13958713884 0x7fffffffffffffff 32 32 9 M6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tc:Z 31138633565 17179919681 13958713884 0x7fffffffffffffff 37479099070394009632 40992764608243447905 9 M7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bK:Z 20724842515 17482121219 3242721296 0xfffffffff 133152 141409 8 W0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL:Z 25087967255 17549230083 7538737172 0x7fffffffffffffff 32 32 9 W1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bM:Z 251720655 100721091 150999564 0xfffffffffffffff 32 32 9 W2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bN:Z 385971671 369124803 16846868 0x7fffffffffffff 32 32 9 W3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bO:Z 32212256670 17179870594 15032386076 0x7ffffffff 2080 2145 7 W4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bP:Z 5059795 271555 4788240 0x7ffffffff 32 33 7 W5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bQ:Z 32212379550 17179927938 15032451612 0xffffffffffffffff 545392672 596523105 9 W6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bR:Z 20724920339 17482129411 3242790928 0xffffffffffffff 133152 141409 10 W7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bS:Z 20724842515 17482121219 3242721296 0xfffffffff 8521760 8788065 7 W8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bT:Z 45771 41155 4616 0x3ffff 32 32 4 W9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bU:Z 10383399 417827 9965572 0x7ffffffff 133152 137248 6 X0=true:=by decide +kernel
lemma Td:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 32 12 M8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Te:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 33 12 M9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tf:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 33 12 N0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tg:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 33 12 N1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Th:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 33 12 N2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ti:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 33 12 N3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tj:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 44506430077372868770 12 N4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bV:Z 352408917 335562049 16846868 0x7ffffffff 2080 2209 7 X1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bW:Z 62415 57795 4620 0xffffffff 2080 2144 6 X2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bX:Z 3994575 319939 3674636 0x7fffffffffffffff 545392672 579475553 8 X3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bY:Z 323826899 302261443 21565456 0x3fffffffffffff 32 32 8 X4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bZ:Z 486658077 335593473 151064604 0x7ffffffff 8521760 9578593 8 X5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cA:Z 20724920339 17482129411 3242790928 0xffffffffffffff 8521760 9320609 9 X6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cB:Z 419534425 268469313 151065112 0x7ffffffff 133152 141409 8 X7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cC:Z 22554169344 17180147712 5374021632 0x3ffff 0 0 6 X8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cD:Z 28991139867 17179910147 11811229720 0x7ffffffff 2080 2145 8 X9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cE:Z 67645997055 17180061155 50465935900 0x7fffffffffffffffffffffffffffffffffff 32 33 11 Y0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cF:Z 67662512127 17180323299 50482188828 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2080 2208 12 Y1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cG:Z 7633633287 100663299 7532969988 0xfffff 32 35 7 Y2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cH:Z 112347 42179 70168 0x7ffffffff 32 32 6 Y3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cI:Z 20724843731 17482122435 3242721296 0x3fffffffffffff 545392672 562436192 8 Y4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cJ:Z 31138631709 17179918337 13958713372 0xffffffff 2080 2145 5 Y5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cK:Z 24702185495 17180155907 7522029588 0xfffffffffffffff 142971416741920 160703223310433 8 Y6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tk:Z 460173339 302292995 157880344 0x7fffffffffffffff 8521760 9054369 8 N5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tl:Z 460173339 302292995 157880344 0x7fffffffffffffff 8521760 9054369 8 N6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tm:Z 460173339 302292995 157880344 0x7fffffffffffffff 142971416741920 156305176799329 8 N7=true:=by decide +kernel
lemma Tn:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 35 11 N8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma To:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 35 11 N9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tp:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 33 11 O0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tq:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 35 11 O1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tr:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 33 11 O2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ts:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 33 11 O3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tt:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 34 11 O4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kf:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 34 11 K4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kg:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 34 11 K5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kh:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 8521760 9578786 11 K6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ki:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 34 11 K7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kj:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 34 11 K8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kk:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 33 11 K9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kl:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 32 34 11 L3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Km:Z 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 2398662340505216616480 2847258321902453270691 11 L5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qv:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 40325237029 13 P0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qw:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qx:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613566819 13 P2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qy:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 P3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qz:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 P4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ra:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2443359172835 13 P5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rb:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 P6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rc:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 P7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rd:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 P8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Re:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 P9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rf:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 Q0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rg:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 42489764133 13 Q1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rh:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 Q2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ri:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 Q3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rj:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Q4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rk:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 Q5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rl:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Q6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rm:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Q7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rn:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 Q8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ro:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 Q9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rp:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rq:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rr:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rs:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rt:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ru:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rv:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rw:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 R7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rx:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 R8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ry:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 R9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rz:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 S0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sa:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 S1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sb:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 S2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sc:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 S3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sd:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 S4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Se:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 S5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sf:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 S6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sg:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 S7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sh:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 S8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Si:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613828965 13 S9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sj:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 T0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sk:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 T1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sl:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 T2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sm:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 T3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sn:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 T4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma So:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 T5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sp:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 T6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sq:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 T7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sr:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 T8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ss:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 T9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Su:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 U0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sv:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 U1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sw:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 U2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sx:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 U3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sy:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 U4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sz:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 U5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q0:(((U [(12,14),(14,13),(13,16),(12,15),(0,2),(0,1),(2,10),(1,9),(0,8)] 116480 28679 G G&&U [(19,20),(13,14),(7,8)] 6923904 7456512 (B 1911) (B 3831))&&(U [(30,22),(22,18),(21,33),(19,31),(18,34),(12,16),(3,1),(1,0),(3,9),(1,7),(0,10)] 11814088715 27924211328 (B 1887) (B 1911)&&U [(26,27),(27,34),(26,31),(24,15),(24,12),(2,3),(15,30),(14,28),(12,25),(3,22),(2,19),(0,18)] 20724842496 218157069 (B 4087) (B 4094)))&&((U [(15,28),(14,25),(12,24),(3,22),(2,19),(0,18),(3,9),(3,4),(2,1),(1,8),(0,6)] 323747859 54093 G G&&U [(3,0),(0,16),(3,15),(2,12),(0,14),(3,10),(2,9),(0,6)] 104000 53261 G G)&&(U [(15,16),(16,34),(15,31),(12,30),(3,22),(4,19),(0,18),(4,9),(3,1),(1,10),(0,6)] 20406075411 104025 G G&&((B 1911)).all (fun a=>((B 4087)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1:(((U [(22,30),(19,31),(18,34),(4,24),(1,25),(0,28)] 20724842515 20724842515 (B 1887) (B 1911)&&U [(25,26),(3,2),(2,0),(0,21),(0,14),(3,19),(2,18),(0,13)] 187478016 218157069 (B 4087) (B 4094))&&(U [(27,24),(27,30),(25,0),(24,12),(12,32),(0,2),(12,14),(14,21),(0,19),(12,18),(2,31),(2,3),(0,13)] 187432971 7516221447 (B 3967) (B 4094)&&U [(3,2),(2,0),(0,21),(0,14),(3,19),(2,18),(0,13),(3,9),(2,1),(1,8),(0,6)] 2928651 54093 G G))&&((((B 1911)).all (fun a=>((B 4087)).contains a)&&((B 1911)).all (fun a=>((B 3967)).contains a))&&(U [(18,34),(21,33),(19,31),(21,16),(19,10),(18,9),(16,12),(12,7),(10,0),(9,3),(7,1),(0,24),(3,27),(1,25),(0,4)] 27917395610 187478027 (B 1887) (B 1911)&&U [(15,28),(15,3),(3,2),(2,0),(0,27),(15,22),(14,26),(12,24),(3,20),(2,18),(0,16)] 357912576 218157069 (B 4087) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2:(((U [(3,21),(2,20),(0,18)] 221564928 218157069 (B 4087) (B 4094)&&U [(21,22),(16,9),(15,10),(14,8),(10,28),(9,27),(8,26)] 477216768 7456512 (B 3831) (B 3831))&&(((B 3831)).all (fun a=>((B 4087)).contains a)&&((B 3831)).all (fun a=>((B 4087)).contains a)))&&((U [(20,18),(18,21),(21,35),(20,34),(22,32),(18,30),(22,17),(21,5),(20,4),(18,2),(17,26),(2,24),(5,28),(4,27),(5,14),(4,12),(2,16),(0,15)] 56908533813 494260224 (B 2015) (B 3831)&&U [(0,3),(3,2),(2,34),(0,31),(3,30),(3,12),(3,4),(2,1),(1,15),(0,14)] 20401094675 53261 G G)&&(U [(9,6),(15,0),(14,1),(12,4),(9,24),(8,25),(6,28),(4,3),(3,30),(1,31),(1,2),(0,34)] 54093 20719861779 (B 4091) (B 4094)&&U [(14,15),(2,3)] 45067 28679 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3:(((U [(16,14),(16,10),(16,24),(14,8),(14,0),(10,25),(8,1),(6,13),(1,27),(1,4),(1,3),(1,2),(0,15)] 87381 184594443 (B 3839) (B 4094)&&U [(16,15),(15,10),(16,2),(15,0),(10,1),(9,8),(10,14),(9,12),(8,13),(1,32),(0,30),(2,31),(1,4),(0,3)] 116508 7516221447 (B 4091) (B 4094))&&(((B 3835)).all (fun a=>((B 4091)).contains a)&&((B 3835)).all (fun a=>((B 3839)).contains a)))&&((((B 3835)).all (fun a=>((B 4091)).contains a)&&U [(12,16),(4,30),(2,32),(0,34)] 22548664341 22548664341 (B 3838) (B 3807))&&(U [(8,13),(2,12),(1,6)] 20805 28679 G G&&U [(2,12),(14,0),(0,34),(12,32),(0,13),(0,1),(2,16),(1,10),(0,8)] 21474919680 28679 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l8:(((U [(15,28),(15,27),(15,16),(13,25),(12,24),(3,4)] 318844947 184594443 (B 4094) (B 4094)&&U [(2,12),(8,0),(14,28),(12,27),(0,25),(8,15),(6,13),(2,16),(2,4),(2,3),(0,10),(0,1)] 436314138 87381 (B 3967) (B 4093))&&(((B 1918)).all (fun a=>((B 4094)).contains a)&&((B 1918)).all (fun a=>((B 4094)).contains a)))&&((((B 1918)).all (fun a=>((B 3967)).contains a)&&U [(28,34),(4,32),(16,30),(16,14),(16,24),(14,10),(14,0),(10,25),(8,1),(1,13),(4,27),(1,6),(1,3),(1,2),(0,15)] 22548665685 453095451 (B 3837) (B 1918))&&(U [(15,27),(27,34),(3,32),(15,30),(15,12),(15,16),(3,0),(3,14),(12,24),(3,13),(0,25),(3,10),(1,8),(0,6)] 22548665664 184594443 (B 3839) (B 4094)&&U [(0,3),(3,2),(2,12),(12,34),(0,6),(6,33),(3,32),(2,16),(0,10)] 30064887552 54093 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4:(((U [(28,34),(4,32),(16,30),(16,24),(14,0),(4,27),(2,3),(0,15)] 22548664341 419532825 (B 3839) (B 4094)&&U [(3,0),(0,20),(0,15),(0,14),(2,19),(3,18),(0,13),(3,1),(2,9),(1,8),(0,6)] 1863687 54093 G G)&&(U [(16,3),(4,22),(3,19),(4,15),(4,9),(10,18),(9,13),(4,12),(4,2),(3,1),(2,0),(1,14),(0,8)] 5058579 116508 G G&&U [(22,33),(4,32),(16,30),(16,9),(15,18),(4,8),(9,19),(8,1),(4,13),(4,6),(1,20),(1,3),(0,14)] 13958697805 6123543 G G))&&((U [(14,34),(20,33),(2,32),(2,12),(15,18),(14,0),(12,9),(10,13),(9,19),(2,16),(0,22),(2,4),(1,8),(0,3)] 30064887580 6123543 G G&&((B 3839)).all (fun a=>a==4032||((B 3837)).contains a))&&(((B 3839)).all (fun a=>a==1090785345||((B 3775)).contains a)&&((B 3839)).all (fun a=>a==8726282760||((B 3327)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q5:(((((B 3839)).all (fun a=>a==17452565520||((B 2815)).contains a)&&((B 3839)).all (fun a=>a==67645734912||((B 3807)).contains a))&&(((B 3839)).all (fun a=>a==63||((B 3838)).contains a)&&((B 3839)).all (fun a=>a==258048||((B 3835)).contains a)))&&((U [(31,32),(4,2),(3,0),(2,22),(2,14),(0,21),(0,8),(4,19),(3,18),(2,13),(0,7)] 28998219456 31138633565 (B 1919) (B 3839)&&U [(19,35),(32,21),(30,22),(22,31),(22,23),(21,20),(20,33),(19,18),(18,34),(13,17),(14,15),(13,12),(12,16),(5,0),(5,7),(2,9),(0,10)] 39738298405 27924211328 (B 1887) (B 1911))&&(U [(4,16),(28,34),(16,31),(4,30),(16,22),(22,27),(4,3),(4,15),(16,24),(15,19),(3,25),(0,13),(4,18),(3,10),(1,7),(0,6)] 20406154432 453095451 (B 1917) (B 1918)&&U [(14,16),(16,34),(14,32),(12,30),(8,10),(2,4)] 22548579669 87381 (B 4093) (B 4093))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q6:(((U [(15,3),(3,34),(15,33),(9,30),(9,14),(9,2),(6,8),(3,16),(3,4),(2,0),(0,10)] 26843547225 116508 G G&&U [(31,32),(4,3),(3,2),(2,0),(0,22),(0,8),(4,21),(3,19),(2,18),(0,7)] 28998108864 31138514781 (B 4093) (B 4093))&&(U [(14,13),(14,2),(14,1),(13,28),(12,27),(2,26),(1,16),(0,15)] 469876736 28679 G G&&U [(21,19),(19,18),(12,9),(21,33),(19,32),(18,34),(12,7),(13,6),(13,14),(12,16),(9,27),(7,26),(6,28)] 2929344 30534647808 (B 1917) (B 3823)))&&((U [(31,32),(13,10),(13,9),(13,7),(13,14),(10,28),(9,27),(7,26)] 27917395584 30534647808 (B 1917) (B 3823)&&((B 1917)).all (fun a=>((B 4093)).contains a))&&(U [(9,35),(9,21),(9,7),(21,13),(13,31),(13,19),(9,29),(21,28),(19,27),(13,24),(13,10),(15,34),(13,17),(9,22),(10,5),(9,4),(7,3),(5,0),(5,6),(4,12),(3,30),(0,18)] 62159818809 28998219456 (B 1903) (B 1917)&&U [(10,28),(9,27),(7,25)] 28360417280 27924211328 (B 1911) (B 1911))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7:(((U [(13,29),(15,28),(19,21),(21,23),(19,22),(15,25),(13,27),(15,17),(13,16),(12,24),(1,3),(3,5),(1,4)] 835129393 187478027 (B 1911) (B 1911)&&U [(3,9),(1,7),(0,6)] 187478720 187478027 (B 1911) (B 1911))&&(U [(4,2),(3,0),(2,22),(2,14),(0,21),(0,8),(4,19),(3,18),(2,13),(0,7)] 7190208 120669 (B 1915) (B 3835)&&((B 1918)).all (fun a=>((B 4094)).contains a)))&&((U [(16,9),(16,7),(16,3),(10,0),(7,1),(9,2),(10,15),(9,12),(7,13),(6,14),(2,27),(3,24),(2,4),(1,25),(0,26)] 112347 251719695 (B 1915) (B 1918)&&U [(16,10),(10,9),(16,12),(12,7),(10,0),(9,3),(7,1),(0,24),(3,27),(1,25),(0,4)] 108186 184594443 (B 4093) (B 4094))&&(U [(21,22),(10,15),(9,16),(7,13),(3,4)] 6923930 6923930 (B 4091) (B 4093)&&U [(16,10),(16,12),(15,14),(14,13),(13,9),(12,8),(10,0),(9,2),(8,1),(1,30),(0,32),(2,31),(1,4),(0,3)] 116508 7516221447 (B 4093) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8:(((U [(3,9),(9,15),(3,4),(15,22),(4,19),(3,10),(10,16),(10,1),(9,18),(1,12),(3,13),(4,2),(3,6),(2,0),(1,8),(0,14)] 5059795 124830 (B 3967) (B 4093)&&U [(21,18),(21,30),(19,31),(18,34),(15,0),(13,1),(12,4),(4,24),(1,25),(0,28),(4,9),(1,7),(0,6)] 2929344 20719861779 (B 4091) (B 4094))&&(U [(21,18),(21,30),(19,31),(18,34),(15,0),(13,1),(12,4),(4,3),(3,24),(1,25),(0,28)] 2928651 20719861779 (B 4091) (B 4094)&&((B 1915)).all (fun a=>((B 4091)).contains a)))&&((((B 1915)).all (fun a=>((B 3967)).contains a)&&((B 1915)).all (fun a=>((B 4091)).contains a))&&(((B 1915)).all (fun a=>((B 4091)).contains a)&&U [(0,4),(12,16),(6,10),(4,28),(3,27),(0,24)] 419534400 104025 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n0:(((U [(15,3),(3,28),(15,27),(9,24),(9,14),(9,2),(6,8),(3,16),(3,4),(2,0),(0,10)] 419432025 116508 G G&&U [(28,27),(28,10),(27,34),(24,6),(24,9),(6,32),(6,0),(10,30),(9,26),(6,14),(4,16),(3,2),(2,12),(0,15)] 22900985877 419534425 (B 4079) (B 4093))&&(U [(16,24),(10,26),(6,14),(6,2),(4,27),(2,9),(0,15)] 486658077 419534425 (B 3839) (B 4093)&&U [(0,4),(4,3),(6,10),(6,9),(3,34),(0,32),(4,30),(10,28),(9,26),(6,24),(4,12),(3,2),(2,16),(0,15)] 22900899861 104025 G G))&&((U [(28,0),(27,2),(26,1),(12,14),(14,13),(13,16),(12,15),(1,30),(0,32),(2,31),(1,4),(0,3)] 469876764 7516221447 (B 4079) (B 4094)&&U [(10,6),(6,28),(6,0),(10,26),(9,24),(6,14),(4,16),(3,2),(2,12),(0,15)] 352407573 104025 G G)&&(U [(4,3),(3,27),(0,10),(4,9),(10,26),(9,24),(6,14),(4,2),(3,16),(2,12),(0,15)] 218157069 104025 G G&&U [(14,2),(2,34),(14,32),(2,1),(1,31),(14,12),(14,0),(13,28),(12,30),(2,26),(1,24),(0,16)] 22900985856 7516221447 (B 3839) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n1:(((((B 3823)).all (fun a=>((B 4079)).contains a)&&((B 3823)).all (fun a=>((B 3839)).contains a))&&(((B 3823)).all (fun a=>((B 4079)).contains a)&&((B 3823)).all (fun a=>((B 3839)).contains a)))&&((U [(2,0),(0,35),(0,3),(2,4),(0,23),(2,22),(3,20),(4,18),(23,32),(22,30),(20,33),(18,34),(14,17),(14,15),(12,16),(3,26),(4,24),(3,5),(2,27),(0,28)] 56922427445 31625170973 (B 1918) (B 3823)&&U [(16,14),(16,10),(9,8),(14,6),(16,24),(14,18),(14,0),(6,4),(10,25),(9,19),(8,1),(6,13),(4,27),(1,21),(1,3),(1,2),(0,15)] 120669 187478027 (B 3581) (B 1911))&&(U [(14,12),(14,16),(16,2),(14,0),(12,4),(8,6),(6,10),(4,34),(2,32),(0,30)] 22548665664 87381 (B 4093) (B 4093)&&U [(28,34),(27,33),(24,30)] 26843649625 419534425 (B 4093) (B 4093))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n2:(((U [(0,4),(12,16),(6,10),(4,34),(3,33),(0,30)] 26843649600 104025 G G&&U [(32,31),(31,33),(14,13),(13,15),(2,9),(1,8),(0,6)] 13958697792 7516221447 (B 4093) (B 4094))&&(((B 4093)).all (fun a=>a==4363141380||((B 3837)).contains a)&&((B 4093)).all (fun a=>a==8726282760||((B 3581)).contains a)))&&((U [(27,25),(28,34),(27,4),(25,10),(24,16),(10,33),(10,3),(3,15),(16,30),(15,0),(0,22),(10,21),(9,19),(3,18),(6,13),(4,32),(3,2),(2,1),(1,8),(0,14)] 460173339 31138633565 (B 3967) (B 4093)&&U [(9,35),(8,14),(9,32),(8,2),(2,10),(15,34),(14,29),(10,28),(9,27),(8,24),(2,17),(2,6),(4,12),(3,30),(2,5)] 62159818809 31138633565 (B 1919) (B 4093))&&(U [(24,22),(25,15),(24,19),(15,18),(25,14),(24,16),(22,33),(19,32),(18,34),(16,4),(15,1),(14,0),(4,27),(1,26),(0,28)] 323747859 30534647808 (B 1918) (B 3823)&&((B 1918)).all (fun a=>((B 4094)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n3:(((U [(15,28),(15,27),(15,16),(14,26),(13,25),(12,24),(3,4)] 385970199 251719695 (B 1918) (B 1918)&&U [(25,29),(13,17),(7,11),(1,5)] 889412981 385971671 (B 1918) (B 1918))&&(U [(15,27),(27,34),(15,32),(3,31),(15,10),(10,8),(3,7),(10,13),(8,25),(7,1),(3,12),(3,4),(1,24),(1,0),(0,2)] 23622321558 184594443 (B 3967) (B 4094)&&U [(14,32),(32,34),(14,2),(2,33),(14,10),(10,9),(2,7),(10,13),(9,31),(7,1),(2,12),(1,30),(2,4),(1,0),(0,3)] 27917289114 7516221447 (B 3967) (B 4094)))&&((((B 1918)).all (fun a=>((B 3967)).contains a)&&((B 1918)).all (fun a=>((B 3967)).contains a))&&(U [(4,2),(4,0),(2,22),(2,14),(0,19),(0,8),(4,18),(2,13),(0,7)] 5059776 87381 (B 4093) (B 4093)&&U [(15,14),(14,9),(15,19),(15,13),(14,1),(13,7),(9,8),(1,18),(9,12),(8,0),(7,6),(6,3),(0,22),(3,16),(0,4),(1,10),(0,2)] 124830 5059795 (B 3967) (B 4093))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n4:(((U [(15,16),(16,12),(16,9),(15,10),(12,34),(10,33),(9,31),(6,13),(3,4),(0,1)] 27917393946 104025 G G&&U [(16,12),(16,9),(15,34),(9,10),(12,32),(10,31),(9,14),(6,13),(3,2),(2,4),(0,1)] 23622410262 104025 G G)&&(U [(14,15),(8,13),(8,12),(8,9),(6,7),(2,16),(2,3),(0,10),(0,1)] 108186 87381 (B 3967) (B 4093)&&((B 1918)).all (fun a=>((B 3967)).contains a)))&&((((B 1918)).all (fun a=>((B 3967)).contains a)&&U [(10,28),(9,27),(8,26),(7,25)] 32715694110 32212379550 (B 1918) (B 1918))&&(U [(0,4),(22,30),(21,33),(19,31),(18,34),(12,16),(6,10),(4,28),(3,27),(1,25),(0,24)] 29451204288 28998219483 (B 1917) (B 1917)&&U [(19,21),(18,0),(0,34),(0,3),(21,31),(19,30),(18,28),(0,24),(0,16),(1,25),(3,27),(3,12),(3,4),(1,13),(0,15)] 20719939603 187478027 (B 1887) (B 1911))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n5:(((U [(31,32),(4,2),(2,0),(0,22),(0,14),(4,19),(2,18),(0,13)] 20406153216 22548664341 (B 1887) (B 3807)&&U [(9,21),(21,31),(7,19),(13,28),(21,27),(19,25),(7,24),(15,34),(13,10),(10,22),(10,4),(9,3),(7,1),(1,0),(4,12),(3,30),(1,6),(0,18)] 29444124699 28998219456 (B 1903) (B 1917))&&(U [(22,30),(19,31),(18,34),(12,16),(4,24),(1,25),(0,28)] 20724920339 20724920339 (B 1911) (B 1887)&&U [(28,34),(27,22),(25,10),(24,16),(22,33),(16,30),(15,18),(10,4),(9,3),(6,0),(4,31),(3,19),(1,7),(0,13)] 460173339 28998219456 (B 1918) (B 1917)))&&((U [(31,9),(9,32),(9,8),(8,2),(15,34),(14,28),(2,10),(10,27),(9,25),(8,24),(2,13),(4,12),(3,30),(2,1),(1,6)] 29444124699 31138633565 (B 1919) (B 4093)&&U [(0,4),(4,3),(6,10),(6,9),(4,12),(3,16),(0,15),(16,34),(15,31),(12,30),(10,28),(9,25),(6,24),(4,22),(3,19),(0,18)] 20724842496 104025 G G)&&(U [(6,9),(0,34),(2,31),(3,30),(9,28),(8,25),(6,24),(3,12),(3,4),(2,1),(1,14),(0,15)] 20719861779 54093 G G&&U [(2,3),(3,0),(0,14),(14,23),(14,15),(2,20),(3,18),(0,17),(3,8),(3,5),(2,9),(0,6)] 9850917 54093 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma B4:(((U [(0,9),(9,3),(3,15),(3,2),(2,6),(0,14)] 37449 53261 G G&&U [(9,3),(3,15),(15,23),(9,19),(3,18),(6,17),(3,7),(3,5),(0,13)] 9318435 45771 G G)&&(U [(21,20),(20,15),(15,14),(14,9),(15,18),(14,7),(9,23),(7,5),(5,17),(5,6),(2,19),(2,3),(0,13)] 2929355 10383399 (B 3967) (B 4094)&&U [(30,32),(0,26),(1,25),(2,24),(2,12),(1,13),(0,14)] 7633633287 7516221447 (B 4079) (B 4094)))&&((U [(21,27),(21,3),(27,32),(19,26),(19,2),(21,30),(19,24),(2,0),(3,31),(2,18),(0,25),(0,1)] 11998593035 16357785615 (B 3967) (B 4079)&&((B 1919)).all (fun a=>((B 3967)).contains a))&&(((B 1919)).all (fun a=>((B 3967)).contains a)&&U [(18,34),(6,28),(18,30),(21,33),(19,31),(18,22),(12,16),(6,0),(9,3),(7,1),(6,10),(0,24),(3,27),(1,25),(0,4)] 28360418970 11998638795 (B 1919) (B 1919))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n6:(((((B 1919)).all (fun a=>((B 3967)).contains a)&&((B 1919)).all (fun a=>((B 3967)).contains a))&&(((B 1919)).all (fun a=>((B 3967)).contains a)&&((B 1919)).all (fun a=>((B 3967)).contains a)))&&((((B 1919)).all (fun a=>a==258048||((B 1915)).contains a)&&((B 1919)).all (fun a=>a==63||((B 1918)).contains a))&&(((B 1919)).all (fun a=>a==16515072||((B 1911)).contains a)&&((B 1919)).all (fun a=>a==1056964608||((B 1903)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n7:(((((B 1919)).all (fun a=>a==67645734912||((B 1887)).contains a)&&((B 1919)).all (fun a=>a==4032||((B 1917)).contains a))&&(U [(29,28),(29,10),(28,34),(27,4),(24,16),(10,33),(9,3),(3,15),(16,30),(15,0),(0,23),(10,22),(9,21),(3,18),(6,17),(3,8),(4,32),(3,2),(2,5),(0,14)] 971477049 31138633565 (B 2047) (B 4093)&&U [(6,0),(0,28),(6,26),(12,24),(7,10),(7,1),(7,8),(6,13),(1,9),(1,4),(1,3),(1,2),(0,15)] 352322901 45771 G G))&&((U [(2,0),(2,4),(0,35),(4,34),(2,32),(4,26),(2,24),(0,28),(4,17),(8,6),(8,10),(6,11),(0,14),(4,12),(2,16),(0,5)] 55834791220 352408917 (B 4093) (B 4093)&&U [(21,20),(20,23),(15,14),(14,17),(2,5),(5,9),(2,8),(1,7),(0,6)] 3994560 10383399 (B 4093) (B 4094))&&(U [(3,15),(15,20),(9,19),(6,13),(3,18),(1,8),(0,14)] 1864135 62415 G G&&U [(3,2),(3,0),(2,21),(2,14),(0,19),(0,8),(3,18),(2,13),(0,7)] 2929344 54093 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n8:(((U [(3,21),(2,20),(0,18)] 3461952 54093 G G&&U [(19,23),(13,17),(7,11),(1,5)] 11983725 3994575 (B 4093) (B 4093))&&(U [(16,35),(14,4),(4,2),(4,0),(2,34),(16,32),(14,23),(12,30),(0,10),(10,8),(8,22),(4,18),(2,17),(0,11)] 52626398272 22548665685 (B 4093) (B 4093)&&U [(4,2),(2,35),(0,34),(4,30),(12,14),(16,23),(14,22),(12,18),(10,6),(6,11),(6,8),(2,28),(4,24),(2,5),(0,26)] 52626197617 352408917 (B 4093) (B 4093)))&&((U [(25,26),(4,2),(4,0),(2,22),(2,14),(0,19),(0,8),(4,18),(2,13),(0,7)] 323826880 352408917 (B 4093) (B 4093)&&U [(25,29),(19,23),(13,17),(7,11),(1,5)] 835132529 323826899 (B 4093) (B 4093))&&(U [(2,0),(2,3),(0,14),(3,12),(14,35),(12,34),(2,8),(0,6),(8,33),(6,17),(3,16),(2,11),(0,10)] 60129775104 54093 G G&&U [(15,28),(15,27),(15,16),(14,26),(12,24),(3,4)] 352407573 218157069 (B 4094) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n9:(((U [(0,2),(2,3),(3,34),(4,32),(0,31),(2,30),(2,24),(0,13),(3,28),(13,26),(4,27),(4,12),(3,1),(2,16),(1,14),(0,15)] 24696156183 486658077 (B 4063) (B 4094)&&U [(28,27),(28,10),(27,34),(24,6),(24,9),(6,16),(16,12),(12,15),(16,4),(15,31),(12,3),(10,30),(9,25),(6,22),(4,19),(3,18),(0,13)] 20724920320 419534425 (B 4079) (B 4093))&&(U [(22,18),(22,30),(19,31),(18,34),(4,24),(1,25),(0,28)] 323747859 20719861779 (B 4079) (B 4094)&&U [(0,28),(0,3),(0,24),(0,16),(1,25),(3,27),(3,12),(3,4),(1,13),(0,15)] 318844947 184594443 (B 4079) (B 4094)))&&((U [(25,26),(4,3),(3,2),(2,0),(0,22),(0,14),(4,21),(3,19),(2,18),(0,13)] 460173312 486658077 (B 4087) (B 4094)&&U [(26,28),(24,27),(2,16),(2,3),(3,14),(2,12),(0,15),(3,10),(2,9),(0,6)] 419534400 218157069 (B 4091) (B 4094))&&(U [(16,9),(16,3),(10,0),(9,2),(10,15),(9,12),(6,14),(2,27),(3,24),(2,4),(0,26)] 104025 218157069 (B 4091) (B 4094)&&U [(24,27),(4,16),(3,12),(0,15)] 419532825 419532825 (B 4091) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1:(((U [(15,9),(15,3),(9,34),(27,32),(3,31),(15,30),(9,28),(9,10),(10,14),(9,13),(3,2),(4,12),(3,1),(2,24),(1,6)] 24696156183 419534425 (B 3071) (B 4091)&&U [(18,20),(18,33),(20,22),(22,15),(20,4),(18,3),(15,14),(14,0),(12,16),(4,30),(3,32),(0,34)] 26843648025 22554169344 (B 3551) (B 3831))&&(U [(0,3),(3,34),(0,33),(2,31),(12,16),(12,14),(12,13),(2,24),(3,27),(2,4),(0,26),(0,1)] 27917393946 218157069 (B 4063) (B 4094)&&((B 3551)).all (fun a=>((B 4063)).contains a)))&&((U [(16,24),(10,26),(9,2),(2,14),(4,27),(2,6),(0,15)] 419534425 486658077 (B 3583) (B 4094)&&U [(4,22),(3,21),(2,20),(0,18)] 31146235712 31138633565 (B 3839) (B 3839))&&(U [(31,32),(4,2),(4,0),(2,22),(2,14),(0,19),(0,8),(4,18),(2,13),(0,7)] 20406154432 22548665685 (B 4093) (B 4093)&&U [(0,34),(4,32),(2,31),(2,24),(0,28),(4,26),(4,13),(6,10),(6,8),(6,7),(4,12),(2,16),(0,14),(0,1)] 23622411670 352408917 (B 4093) (B 4093))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o3:(((U [(0,4),(4,2),(2,34),(0,31),(4,30),(12,16),(12,14),(16,22),(14,19),(12,18),(6,7),(7,10),(6,8),(4,24),(2,1),(1,28),(0,26)] 20406076627 352408917 (B 4093) (B 4093)&&U [(16,24),(10,26),(6,14),(6,2),(4,27),(2,9),(0,15)] 486658077 419534425 (B 4031) (B 4091))&&(U [(14,26),(13,25),(12,24)] 117440519 28679 G G&&U [(28,27),(28,22),(28,26),(27,32),(26,21),(22,18),(22,2),(22,24),(21,30),(18,0),(2,25),(0,31),(0,1),(2,10),(1,9),(0,6)] 425985600 7633633287 (B 4077) (B 1663)))&&((U [(28,34),(27,32),(24,30),(4,2),(2,0),(0,14),(14,22),(4,21),(2,18),(0,15)] 426086400 22548664341 (B 3567) (B 3807)&&U [(2,33),(14,15),(12,16),(4,30),(2,32),(2,3),(0,34)] 26843648025 22548664341 (B 3582) (B 3807))&&(U [(22,30),(19,31),(18,34),(12,16),(4,24),(1,25),(0,28)] 20724920339 20724920339 (B 4094) (B 4079)&&U [(31,32),(4,2),(3,0),(2,22),(2,14),(0,21),(0,8),(4,19),(3,18),(2,13),(0,7)] 28998219456 31138633565 (B 4093) (B 4093))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o5:(((U [(15,34),(16,31),(12,30),(15,3),(3,4),(4,0),(16,27),(15,22),(0,28),(12,24),(3,19),(4,18),(0,13),(4,9),(3,1),(1,10),(0,6)] 20406153235 419534425 (B 4063) (B 4091)&&U [(15,3),(3,9),(9,16),(9,4),(3,10),(16,34),(15,31),(10,30),(4,22),(10,13),(9,19),(1,7),(4,12),(3,18),(1,0),(0,6)] 20406076627 112347 G G)&&(U [(10,4),(4,16),(4,6),(10,0),(4,12),(10,9),(10,3),(0,15),(16,34),(15,31),(6,30),(12,28),(10,7),(9,25),(7,1),(6,13),(4,24),(3,22),(1,19),(0,18)] 20724843712 112347 G G&&U [(0,6),(6,12),(12,3),(3,15),(15,28),(0,25),(6,24),(12,22),(3,1),(9,19),(1,18),(6,13),(3,10),(2,4),(1,8),(0,14)] 323749075 62415 G G))&&((U [(9,14),(9,8),(8,2),(15,34),(14,31),(3,30),(2,28),(3,13),(9,25),(8,24),(2,12),(3,10),(2,4),(1,6)] 20719862995 62415 G G&&U [(30,33),(16,4),(15,0),(13,1),(4,28),(1,24),(0,25),(4,10),(1,9),(0,7)] 27917395584 20719861779 (B 4091) (B 4094))&&(U [(4,16),(28,34),(16,33),(4,30),(16,22),(22,27),(4,3),(4,15),(16,24),(15,0),(0,21),(3,26),(0,14),(4,18),(3,10),(2,9),(0,6)] 26850203200 486658077 (B 3583) (B 4094)&&U [(0,24),(24,34),(0,31),(12,30),(24,22),(22,3),(0,27),(0,15),(12,4),(15,19),(0,18),(3,28),(12,16),(4,2),(3,13),(2,1),(1,26),(0,14)] 20406153235 486658077 (B 3071) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o8:(((U [(31,32),(4,2),(3,0),(2,22),(2,14),(0,21),(0,8),(4,19),(3,18),(2,13),(0,7)] 28998219456 31138633565 (B 3967) (B 3839)&&U [(28,16),(28,26),(16,34),(26,31),(4,2),(4,24),(2,0),(16,27),(0,30),(14,25),(0,15),(12,3),(4,22),(3,19),(2,18),(0,13)] 20724920320 486658077 (B 4031) (B 4094))&&(U [(4,16),(22,32),(16,31),(14,18),(4,30),(2,19),(0,13)] 7518056455 6123543 G G&&U [(0,12),(12,34),(3,33),(2,32),(0,16)] 30064885760 53261 G G))&&((U [(31,33),(31,32),(4,3),(3,2),(2,0),(0,22),(0,15),(0,14),(4,20),(3,19),(2,18),(0,13)] 24702185472 31138631709 G G&&U [(22,33),(3,15),(16,30),(15,20),(4,32),(3,18),(0,14)] 22554169365 31138631709 G G)&&(U [(12,16),(16,3),(15,34),(3,0),(12,4),(0,31),(4,30),(3,13),(4,9),(3,1),(1,6),(0,10)] 20401172499 104025 G G&&U [(3,15),(15,20),(3,18),(0,14)] 1331205 53261 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p0:(((U [(20,33),(20,0),(0,2),(2,1),(2,4),(22,30),(1,32),(20,28),(19,31),(18,34),(0,14),(14,27),(12,16),(4,25),(2,24),(1,21),(0,15)] 29451202560 24702185495 G G&&U [(15,12),(12,28),(12,3),(15,0),(13,1),(12,16),(0,27),(3,24),(1,25),(0,4)] 436314138 184594443 (B 4091) (B 4094))&&(U [(24,27),(16,4),(15,0),(12,3),(4,22),(3,21),(0,18)] 426086400 419532825 (B 4091) (B 4094)&&U [(10,6),(6,16),(16,12),(12,15),(16,4),(15,28),(12,3),(10,25),(9,24),(6,22),(4,19),(3,18),(0,13)] 323825664 104025 G G))&&((U [(3,24),(0,28),(4,27),(4,12),(3,16),(0,15)] 419532825 419532825 (B 4079) (B 4094)&&U [(0,28),(12,16),(0,24),(3,27),(1,25),(0,4)] 436314138 184594443 (B 4079) (B 4094))&&(U [(4,0),(4,3),(0,16),(4,12),(3,15),(16,27),(15,10),(0,6),(12,9),(10,25),(9,24),(6,21),(4,19),(3,18),(0,13)] 187478016 104025 G G&&U [(14,13),(13,12),(12,20),(12,22),(20,28),(16,27),(14,25),(13,24),(12,21),(2,4),(2,3)] 460062747 6123543 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t7:(((U [(20,21),(14,15),(2,3)] 7188507 6123543 G G&&U [(27,24),(24,22),(28,34),(27,4),(24,16),(22,33),(3,15),(16,30),(15,0),(0,21),(4,32),(3,2),(2,18),(0,14)] 426086425 31138631709 G G)&&(U [(15,16),(16,14),(3,2),(16,9),(15,10),(14,28),(2,8),(10,27),(9,25),(8,22),(4,21),(3,19),(2,13)] 443129856 116508 G G&&(G).all (fun a=>a==1056964608||((B 4079)).contains a)))&&(((G).all (fun a=>a==258048||((B 4091)).contains a)&&U [(18,22),(18,21),(22,34),(21,33),(19,31),(18,30),(3,24),(0,28),(1,25),(4,27),(4,12),(3,16),(1,13),(0,15)] 29444124699 460173339 G G)&&(U [(32,33),(20,21),(14,15),(2,3)] 28998217755 24702185495 G G&&U [(0,6),(6,12),(12,3),(3,15),(15,26),(0,25),(6,24),(12,20),(9,19),(6,13),(3,18),(1,8),(0,14)] 119275975 62415 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hs:(((U [(16,14),(14,13),(13,12),(12,27),(12,22),(16,26),(14,25),(13,24),(12,21),(3,4)] 255590415 6123543 G G&&U [(3,9),(9,16),(4,10),(16,27),(15,25),(3,24),(10,21),(9,2),(2,19),(3,14),(2,8),(4,18),(3,7),(2,6)] 187433664 116508 G G)&&(U [(3,9),(9,27),(15,26),(3,24),(3,6),(9,2),(6,14),(6,8),(3,0),(3,4),(2,16),(0,10)] 218104653 116508 G G&&U [(19,20),(18,0),(0,34),(21,33),(20,31),(19,30),(18,28),(6,10),(6,8),(2,24),(3,27),(2,4),(1,25),(0,26)] 29444015835 255591375 G G))&&((U [(26,28),(20,22),(8,10),(2,4)] 460064475 255591375 G G&&U [(15,3),(3,34),(15,33),(9,31),(9,14),(9,2),(7,8),(3,16),(3,4),(2,1),(1,10)] 27917289114 116508 G G)&&(U [(32,33),(20,21),(2,3)] 28998107163 24702091287 G G&&U [(15,3),(3,9),(9,16),(3,10),(16,34),(15,33),(10,30),(10,14),(9,2),(2,22),(2,8),(4,21),(3,18),(2,6)] 26850100800 116508 G G)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v4:(((U [(0,4),(22,30),(21,33),(19,31),(18,34),(6,10),(4,28),(3,27),(1,25),(0,24)] 29451093696 28998108891 G G&&U [(18,22),(18,20),(0,4),(4,2),(22,34),(20,33),(19,31),(18,30),(2,28),(0,27),(1,25),(4,24),(4,12),(2,16),(2,3),(1,13),(0,14)] 29444014107 6123543 G G)&&(((B 4079)).all (fun a=>a==8726282760||((B 3567)).contains a)&&((B 4079)).all (fun a=>a==4032||((B 4077)).contains a)))&&((((B 4094)).all (fun a=>a==8726282760||((B 3582)).contains a)&&((B 4063)).all (fun a=>a==8726282760||((B 3551)).contains a))&&((G).all (fun a=>a==1090785345||((B 4031)).contains a)&&(G).all (fun a=>a==2181570690||((B 3967)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p3:((((G).all (fun a=>a==17452565520||((B 3071)).contains a)&&(G).all (fun a=>a==8726282760||((B 3583)).contains a))&&((G).all (fun a=>a==258048||((B 4091)).contains a)&&(G).all (fun a=>a==67645734912||((B 4063)).contains a)))&&(((G).all (fun a=>a==16515072||((B 4087)).contains a)&&(G).all (fun a=>a==4032||((B 4093)).contains a))&&((G).all (fun a=>a==63||((B 4094)).contains a)&&(G).all (fun a=>a==1056964608||((B 4079)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4:(((((B 1887)).all (fun a=>((B 2015)).contains a)&&((B 1887)).all (fun a=>((B 1919)).contains a))&&(((B 1911)).all (fun a=>((B 1919)).contains a)&&((B 1918)).all (fun a=>((B 3967)).contains a)))&&((((B 1918)).all (fun a=>((B 1919)).contains a)&&((B 2031)).all (fun a=>((B 2047)).contains a))&&(((B 2039)).all (fun a=>((B 2047)).contains a)&&((B 2043)).all (fun a=>((B 2047)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p5:(((((B 2045)).all (fun a=>((B 4093)).contains a)&&((B 2045)).all (fun a=>((B 4093)).contains a))&&(((B 2045)).all (fun a=>((B 4093)).contains a)&&((B 2045)).all (fun a=>((B 4093)).contains a)))&&((((B 2045)).all (fun a=>((B 4093)).contains a)&&((B 2046)).all (fun a=>((B 2047)).contains a))&&(((B 3039)).all (fun a=>((B 4063)).contains a)&&((B 3055)).all (fun a=>((B 4079)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p6:(((((B 3063)).all (fun a=>((B 4087)).contains a)&&((B 3067)).all (fun a=>((B 3071)).contains a))&&(((B 3069)).all (fun a=>((B 4093)).contains a)&&((B 3070)).all (fun a=>((B 3071)).contains a)))&&((((B 3567)).all (fun a=>((B 3583)).contains a)&&((B 3575)).all (fun a=>((B 4087)).contains a))&&(((B 3579)).all (fun a=>((B 4091)).contains a)&&((B 3581)).all (fun a=>((B 3583)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p7:(((((B 3582)).all (fun a=>((B 4094)).contains a)&&((B 3807)).all (fun a=>((B 3839)).contains a))&&(((B 3831)).all (fun a=>((B 3839)).contains a)&&((B 3835)).all (fun a=>((B 3839)).contains a)))&&((((B 3837)).all (fun a=>((B 3839)).contains a)&&((B 3838)).all (fun a=>((B 3839)).contains a))&&(((B 3935)).all (fun a=>((B 4063)).contains a)&&((B 3951)).all (fun a=>((B 4079)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p8:(((((B 3959)).all (fun a=>((B 4087)).contains a)&&((B 3963)).all (fun a=>((B 3967)).contains a))&&(((B 3965)).all (fun a=>((B 4093)).contains a)&&((B 3965)).all (fun a=>((B 4093)).contains a)))&&((((B 3965)).all (fun a=>((B 4093)).contains a)&&((B 3965)).all (fun a=>((B 4093)).contains a))&&(((B 3965)).all (fun a=>((B 4093)).contains a)&&((B 3966)).all (fun a=>((B 3967)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v5:((((B 3999)).all (fun a=>((B 4063)).contains a)&&(((B 4015)).all (fun a=>((B 4031)).contains a)&&((B 4023)).all (fun a=>((B 4087)).contains a)))&&(((B 4027)).all (fun a=>((B 4091)).contains a)&&(((B 4029)).all (fun a=>((B 4093)).contains a)&&((B 4030)).all (fun a=>((B 4094)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sE:b9.all (rX 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sF:j5.all (rY 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sG:sK.all (rZ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sH:sL.all (sB 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sI:sM.all (sC 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sJ:sN.all (sD 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nG:oJ.all (mD 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nH:oK.all (mE 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nI:oL.all (mF 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nJ:oM.all (mG 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nK:oN.all (mH 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nL:oO.all (mI 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nM:oP.all (mJ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nN:oQ.all (mK 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nO:oR.all (mL 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nP:oS.all (mM 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nQ:oT.all (mN 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nR:oU.all (mO 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nS:oV.all (mP 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nT:oW.all (mQ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nU:oX.all (mR 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nV:oY.all (mS 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nW:oZ.all (mT 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wo:Wx.all (Tu 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wp:Wy.all (Tv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wq:Wz.all (Tw 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wr:Xa.all (Tx 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ws:Xb.all (Ty 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wt:Xc.all (Tz 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wu:Xd.all (Ua 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wv:Xe.all (Ub 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nX:pA.all (mU 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nY:pB.all (mV 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cL:Bn=z4:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nE:z4.all (fun s=>!g3 17180173504 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ud:(r8.take 4).all (k7 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ue:((r8.drop 4).take 5).all (k7 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uf:((r8.drop 9).take 8).all (k7 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ug:(r8.drop 17).all (k7 9)=true:=by decide +kernel
lemma eT:r8.all (k7 9)=true:=u9 r8 (k7 9) 4 Ud (e1 r8 (k7 9) 4 5 Ue (e1 r8 (k7 9) 9 8 Uf Ug))
lemma eV:z4.all (k7 10)=true:=u5 28998219456 17180173504 11818045952 0x7fffffffffffffff 8521760 7 z4 nE eT
lemma nZ:Bn.all (k7 10)=true:=B1 cL eV
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oA:pC.all (mW 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oB:pD.all (mX 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oC:pE.all (mY 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oD:pF.all (mZ 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM:Bo=z5:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nF:z5.all (fun s=>!g3 304323 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uh:(C0.take 9).all (w8 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ui:(C0.drop 9).all (w8 9)=true:=by decide +kernel
lemma eU:C0.all (w8 9)=true:=u9 C0 (w8 9) 9 Uh Ui
lemma eW:z5.all (w8 10)=true:=u5 7190235 304323 6885912 0xffffffffffffffff 34905131040 7 z5 nF eU
lemma oE:Bo.all (w8 10)=true:=B1 cM eW
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oF:pG.all (nA 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oG:pH.all (nB 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oH:pI.all (nC 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oI:pJ.all (nD 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dQ:eX.all (cN 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dR:eY.all (cO 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lk:Me.all (Kn 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ll:Mf.all (Ko 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lm:Mg.all (Kp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dS:eZ.all (cP 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dT:fA.all (cQ 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dU:fB.all (cR 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dV:fC.all (cS 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dW:fD.all (cT 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dX:fE.all (cU 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dY:fF.all (cV 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dZ:fG.all (cW 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eA:fH.all (cX 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eB:fI.all (cY 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eC:fJ.all (cZ 6)=true:=by decide +kernel
lemma Ln:Mh.all (Kq 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lo:Mi.all (Kr 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lp:Mj.all (Ks 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lq:Mk.all (Kt 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lr:Ml.all (Ku 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ls:Mm.all (Kv 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hc:O8=y3:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lg:y3.all (fun s=>!g3 17482163395 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fv:(c5.take 1).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ev:((c5.drop 1).take 1).all (fun s=>!g3 17482163395 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ec:(g4.take 5).all (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ed:((g4.drop 5).take 5).all (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ee:((g4.drop 10).take 5).all (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ef:((g4.drop 15).take 5).all (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eg:((g4.drop 20).take 5).all (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eh:((g4.drop 25).take 5).all (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ei:((g4.drop 30).take 5).all (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ej:(g4.drop 35).all (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Fw:((c5.drop 1).take 1).all (d2 11)=true:=u5 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 8 ((c5.drop 1).take 1) Ev (u9 g4 (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws) 5 Ec (e1 g4 (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws) 5 5 Ed (e1 g4 (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws) 10 5 Ee (e1 g4 (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws) 15 5 Ef (e1 g4 (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws) 20 5 Eg (e1 g4 (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws) 25 5 Eh (e1 g4 (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws) 30 5 Ei Ej)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fx:((c5.drop 2).take 1).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fy:((c5.drop 3).take 1).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fz:((c5.drop 4).take 2).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ew:((c5.drop 6).take 1).all (fun s=>!g3 17482163395 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ek:(j7.take 8).all (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma El:((j7.drop 8).take 8).all (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Em:((j7.drop 16).take 8).all (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma En:((j7.drop 24).take 8).all (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eo:((j7.drop 32).take 8).all (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ep:(j7.drop 40).all (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Ga:((c5.drop 6).take 1).all (d2 11)=true:=u5 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 8 ((c5.drop 6).take 1) Ew (u9 j7 (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws) 8 Ek (e1 j7 (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws) 8 8 El (e1 j7 (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws) 16 8 Em (e1 j7 (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws) 24 8 En (e1 j7 (fun s=>!N 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 s.nb 10 s.ls s.pz s.ws) 32 8 Eo Ep)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gb:((c5.drop 7).take 2).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gc:((c5.drop 9).take 2).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gd:((c5.drop 11).take 1).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ge:((c5.drop 12).take 3).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fc:((c5.drop 15).take 2).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fd:((c5.drop 17).take 4).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fe:((c5.drop 21).take 3).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ff:((c5.drop 24).take 1).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fg:((c5.drop 25).take 1).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fh:((c5.drop 26).take 1).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fi:((c5.drop 27).take 2).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fj:((c5.drop 29).take 1).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fk:((c5.drop 30).take 5).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fl:((c5.drop 35).take 5).all (d2 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fm:(c5.drop 40).all (d2 11)=true:=by decide +kernel
lemma Ht:c5.all (d2 11)=true:=u9 c5 (d2 11) 1 Fv (e1 c5 (d2 11) 1 1 Fw (e1 c5 (d2 11) 2 1 Fx (e1 c5 (d2 11) 3 1 Fy (e1 c5 (d2 11) 4 2 Fz (e1 c5 (d2 11) 6 1 Ga (e1 c5 (d2 11) 7 2 Gb (e1 c5 (d2 11) 9 2 Gc (e1 c5 (d2 11) 11 1 Gd (e1 c5 (d2 11) 12 3 Ge (e1 c5 (d2 11) 15 2 Fc (e1 c5 (d2 11) 17 4 Fd (e1 c5 (d2 11) 21 3 Fe (e1 c5 (d2 11) 24 1 Ff (e1 c5 (d2 11) 25 1 Fg (e1 c5 (d2 11) 26 1 Fh (e1 c5 (d2 11) 27 2 Fi (e1 c5 (d2 11) 29 1 Fj (e1 c5 (d2 11) 30 5 Fk (e1 c5 (d2 11) 35 5 Fl Fm)))))))))))))))))))
lemma Ic:y3.all (d2 12)=true:=u5 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 37479099070394009632 9 y3 Lg Ht
lemma Lt:O8.all (d2 12)=true:=B1 Hc Ic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eD:fK.all (dA 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eE:fL.all (dB 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eF:fM.all (dC 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eG:fN.all (dD 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eH:fO.all (dE 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eI:fP.all (dF 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eJ:fQ.all (dG 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eK:fR.all (dH 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eL:fS.all (dI 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eM:fT.all (dJ 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eN:fU.all (dK 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eO:fV.all (dL 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eP:fW.all (dM 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eQ:fX.all (dN 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eR:fY.all (dO 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eS:fZ.all (dP 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lu:Mn.all (Kw 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lv:Mo.all (Kx 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lw:Mp.all (Ky 8)=true:=by decide +kernel
lemma Lx:Mq.all (Kz 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ly:Mr.all (La 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lz:Ms.all (Lb 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ma:Mt.all (Lc 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mb:Mu.all (Ld 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mc:Mv.all (Le 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Md:Mw.all (Lf 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hu:Ie.all (Hd 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hv:If.all (He 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hw:Ig.all (Hf 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hx:Ih.all (Hg 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hy:Ii.all (Hh 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hz:Ij.all (Hi 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ia:Ik.all (Hj 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gn:M2=y0:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hk:y0.all (fun s=>!g3 17482163395 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fn:(B3.take 28).all (v3 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fo:(B3.drop 28).all (v3 10)=true:=by decide +kernel
lemma Gp:B3.all (v3 10)=true:=u9 B3 (v3 10) 28 Fn Fo
lemma Gq:y0.all (v3 11)=true:=u5 29451204315 17482163395 11969040920 0x7fffffffffffffffffffffffffffffffffff 2398662340505216616480 8 y0 Hk Gp
lemma Ib:M2.all (v3 11)=true:=B1 Gn Gq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uk:(let inpw:=Oh;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 40325237029 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 true 13 0 (Nat.sub 40325237029 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ul:(let inpw:=Oi;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Um:(let inpw:=Oj;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613566819 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 true 13 0 (Nat.sub 613566819 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un:(let inpw:=Ok;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 34 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uo:(let inpw:=Ol;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Up:(let inpw:=Om;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2443359172835 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 true 13 0 (Nat.sub 2443359172835 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uq:(let inpw:=On;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ur:(let inpw:=Oo;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Us:(let inpw:=Op;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ut:(let inpw:=Oq;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uu:(let inpw:=Os;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uv:(let inpw:=Ot;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 42489764133 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 true 13 0 (Nat.sub 42489764133 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uw:(let inpw:=Ou;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ux:(let inpw:=Ov;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uy:(let inpw:=Ow;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uz:(let inpw:=Ox;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Va:(let inpw:=Oy;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vb:(let inpw:=Oz;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vc:(let inpw:=Pa;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vd:(let inpw:=Pb;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ve:(let inpw:=Pc;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vf:(let inpw:=Pd;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vg:(let inpw:=Pe;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vh:(let inpw:=Pf;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vi:(let inpw:=Pg;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vj:(let inpw:=Ph;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vk:(let inpw:=Pi;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vl:(let inpw:=Pj;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vm:(let inpw:=Pk;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vn:(let inpw:=Pl;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vo:(let inpw:=Pm;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vp:(let inpw:=Pn;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vq:(let inpw:=Po;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vr:(let inpw:=Pp;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vs:(let inpw:=Pq;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 32 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vt:(let inpw:=Pr;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vu:(let inpw:=Ps;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vv:(let inpw:=Pt;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vw:(let inpw:=Pu;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vx:(let inpw:=Pv;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613828965 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 true 13 0 (Nat.sub 613828965 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vy:(let inpw:=Pw;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vz:(let inpw:=Px;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wa:(let inpw:=Py;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wb:(let inpw:=Pz;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wc:(let inpw:=Qa;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wd:(let inpw:=Qb;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma We:(let inpw:=Qc;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wf:(let inpw:=Qd;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wg:(let inpw:=Qe;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wh:(let inpw:=Qf;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wi:(let inpw:=Qg;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wj:(let inpw:=Qh;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wk:(let inpw:=Qi;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wl:(let inpw:=Qj;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 35 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wm:(let inpw:=Qk;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 36 (T inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wn:(let inpw:=Ql;if X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 inpw then !N 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 true 13 0 (Nat.sub 33 (T inpw)) inpw else true)=true:=by decide +kernel
lemma s0:H 28679 G 3:=b3 rR a1 sE
lemma s1:H 116480 G 3:=Y (M':=28679) (A':=G) [(12,14),(14,13),(13,16),(12,15),(0,2),(0,1),(2,10),(1,9),(0,8)] (a3 (a9 q0)) s0
lemma f8:H 7456512 (B 3831) 5:=b3 rS (F (b8 3831 (b7 s1)) a1) sF
lemma sO:H 6923904 (B 1911) 5:=Y (M':=7456512) (A':=(B 3831)) [(19,20),(13,14),(7,8)] (a2 (a9 q0)) f8
lemma G2:H 27924211328 (B 1911) 7:=b3 rT (F sO a1) sG
lemma sP:H 11814088715 (B 1887) 7:=Y (M':=27924211328) (A':=(B 1911)) [(30,22),(22,18),(21,33),(19,31),(18,34),(12,16),(3,1),(1,0),(3,9),(1,7),(0,10)] (a3 (a7 q0)) G2
lemma k9:H 53261 G 3:=b3 rU a1 sH
lemma m3:H 218157069 (B 4094) 6:=b3 rV (F (b8 4094 (b7 k9)) a1) sI
lemma sQ:H 20724842496 (B 4087) 6:=Y (M':=218157069) (A':=(B 4094)) [(26,27),(27,34),(26,31),(24,15),(24,12),(2,3),(15,30),(14,28),(12,25),(3,22),(2,19),(0,18)] (a2 (a7 q0)) m3
lemma j6:H 54093 G 5:=b3 rW (F k9 a1) sJ
lemma F6:H 323747859 G 5:=Y (M':=54093) (A':=G) [(15,28),(14,25),(12,24),(3,22),(2,19),(0,18),(3,9),(3,4),(2,1),(1,8),(0,6)] (a3 (a8 q0)) j6
lemma pK:H 104000 G 3:=Y (M':=53261) (A':=G) [(3,0),(0,16),(3,15),(2,12),(0,14),(3,10),(2,9),(0,6)] (a2 (a8 q0)) k9
lemma g7:H 104025 G 5:=b3 lA (F pK a1) nG
lemma z6:H 20406075411 G 5:=Y (M':=104025) (A':=G) [(15,16),(16,34),(15,31),(12,30),(3,22),(4,19),(0,18),(4,9),(3,1),(1,10),(0,6)] (a3 (b2 q0)) g7
lemma Bp:H 20724842515 (B 1911) 8:=b3 lB (F (a6 (a2 (b2 q0)) sQ) (F (b8 1911 (b7 F6)) (F (b8 1911 (b7 z6)) a1))) nH
lemma Bq:H 20724842515 (B 1887) 8:=Y (M':=20724842515) (A':=(B 1911)) [(22,30),(19,31),(18,34),(4,24),(1,25),(0,28)] (a3 (a9 q1)) Bp
lemma pL:H 187478016 (B 4087) 6:=Y (M':=218157069) (A':=(B 4094)) [(25,26),(3,2),(2,0),(0,21),(0,14),(3,19),(2,18),(0,13)] (a2 (a9 q1)) m3
lemma u3:H 7516221447 (B 4094) 5:=b3 lC (F (b8 4094 (b7 s0)) a1) nI
lemma Br:H 187432971 (B 3967) 5:=Y (M':=7516221447) (A':=(B 4094)) [(27,24),(27,30),(25,0),(24,12),(12,32),(0,2),(12,14),(14,21),(0,19),(12,18),(2,31),(2,3),(0,13)] (a3 (a7 q1)) u3
lemma Bs:H 2928651 G 5:=Y (M':=54093) (A':=G) [(3,2),(2,0),(0,21),(0,14),(3,19),(2,18),(0,13),(3,9),(2,1),(1,8),(0,6)] (a2 (a7 q1)) j6
lemma z7:H 187478027 (B 1911) 8:=b3 lD (F (a6 (a3 (a8 q1)) pL) (F (a6 (a2 (a8 q1)) Br) (F (b8 1911 (b7 Bs)) a1))) nJ
lemma pM:H 27917395610 (B 1887) 8:=Y (M':=187478027) (A':=(B 1911)) [(18,34),(21,33),(19,31),(21,16),(19,10),(18,9),(16,12),(12,7),(10,0),(9,3),(7,1),(0,24),(3,27),(1,25),(0,4)] (a3 (b2 q1)) z7
lemma pN:H 357912576 (B 4087) 6:=Y (M':=218157069) (A':=(B 4094)) [(15,28),(15,3),(3,2),(2,0),(0,27),(15,22),(14,26),(12,24),(3,20),(2,18),(0,16)] (a2 (b2 q1)) m3
lemma pO:H 221564928 (B 4087) 6:=Y (M':=218157069) (A':=(B 4094)) [(3,21),(2,20),(0,18)] (a3 (a9 q2)) m3
lemma pP:H 477216768 (B 3831) 5:=Y (M':=7456512) (A':=(B 3831)) [(21,22),(16,9),(15,10),(14,8),(10,28),(9,27),(8,26)] (a2 (a9 q2)) f8
lemma pQ:H 494260224 (B 3831) 8:=b3 lE (F (a6 (a3 (a7 q2)) pN) (F (a6 (a2 (a7 q2)) pO) (F pP a1))) nK
lemma Bt:H 56908533813 (B 2015) 8:=Y (M':=494260224) (A':=(B 3831)) [(20,18),(18,21),(21,35),(20,34),(22,32),(18,30),(22,17),(21,5),(20,4),(18,2),(17,26),(2,24),(5,28),(4,27),(5,14),(4,12),(2,16),(0,15)] (a3 (a8 q2)) pQ
lemma pR:H 20401094675 G 3:=Y (M':=53261) (A':=G) [(0,3),(3,2),(2,34),(0,31),(3,30),(3,12),(3,4),(2,1),(1,15),(0,14)] (a2 (a8 q2)) k9
lemma x0:H 20719861779 (B 4094) 6:=b3 lF (F (b8 4094 (b7 pR)) a1) nL
lemma pS:H 54093 (B 4091) 6:=Y (M':=20719861779) (A':=(B 4094)) [(9,6),(15,0),(14,1),(12,4),(9,24),(8,25),(6,28),(4,3),(3,30),(1,31),(1,2),(0,34)] (a3 (b2 q2)) x0
lemma pT:H 45067 G 3:=Y (M':=28679) (A':=G) [(14,15),(2,3)] (a2 (b2 q2)) s0
lemma k8:H 184594443 (B 4094) 5:=b3 lG (F (b8 4094 (b7 pT)) a1) nM
lemma Bu:H 87381 (B 3839) 5:=Y (M':=184594443) (A':=(B 4094)) [(16,14),(16,10),(16,24),(14,8),(14,0),(10,25),(8,1),(6,13),(1,27),(1,4),(1,3),(1,2),(0,15)] (a3 (a9 q3)) k8
lemma pU:H 116508 (B 4091) 5:=Y (M':=7516221447) (A':=(B 4094)) [(16,15),(15,10),(16,2),(15,0),(10,1),(9,8),(10,14),(9,12),(8,13),(1,32),(0,30),(2,31),(1,4),(0,3)] (a2 (a9 q3)) u3
lemma Bv:H 120669 (B 3835) 8:=b3 lH (F (a6 (a3 (a7 q3)) pS) (F (a6 (a2 (a7 q3)) Bu) (F (a6 (a3 (a8 q3)) pU) (F (b8 3835 (b7 k9)) a1)))) nN
lemma z8:H 22548664341 (B 3807) 7:=b3 lI a1 nO
lemma pV:H 22548664341 (B 3838) 7:=Y (M':=22548664341) (A':=(B 3807)) [(12,16),(4,30),(2,32),(0,34)] (a2 (a8 q3)) z8
lemma F7:H 20805 G 3:=Y (M':=28679) (A':=G) [(8,13),(2,12),(1,6)] (a3 (b2 q3)) s0
lemma pW:H 87381 (B 2815) 7:=b3 lJ (F (b8 2815 (b7 F7)) a1) nP
lemma pX:H 21474919680 G 3:=Y (M':=28679) (A':=G) [(2,12),(14,0),(0,34),(12,32),(0,13),(0,1),(2,16),(1,10),(0,8)] (a2 (b2 q3)) s0
lemma pY:H 30064887552 (B 3327) 7:=b3 lK (F (b8 3327 (b7 pX)) a1) nQ
lemma pZ:H 87381 (B 3775) 7:=b3 lL (F (b8 3775 (b7 F7)) a1) nR
lemma qA:H 318844947 (B 4094) 5:=Y (M':=184594443) (A':=(B 4094)) [(15,28),(15,27),(15,16),(13,25),(12,24),(3,4)] (a3 (a9 l8)) k8
lemma t0:H 87381 (B 4093) 5:=b3 lM (F (b8 4093 (b7 F7)) a1) nS
lemma qB:H 436314138 (B 3967) 5:=Y (M':=87381) (A':=(B 4093)) [(2,12),(8,0),(14,28),(12,27),(0,25),(8,15),(6,13),(2,16),(2,4),(2,3),(0,10),(0,1)] (a2 (a9 l8)) t0
lemma Bw:H 453095451 (B 1918) 8:=b3 lN (F (a6 (a3 (a7 l8)) qA) (F (a6 (a2 (a7 l8)) k8) (F (a6 (a3 (a8 l8)) qB) a1))) nT
lemma Bx:H 22548665685 (B 3837) 8:=Y (M':=453095451) (A':=(B 1918)) [(28,34),(4,32),(16,30),(16,14),(16,24),(14,10),(14,0),(10,25),(8,1),(1,13),(4,27),(1,6),(1,3),(1,2),(0,15)] (a2 (a8 l8)) Bw
lemma qC:H 22548665664 (B 3839) 5:=Y (M':=184594443) (A':=(B 4094)) [(15,27),(27,34),(3,32),(15,30),(15,12),(15,16),(3,0),(3,14),(12,24),(3,13),(0,25),(3,10),(1,8),(0,6)] (a3 (b2 l8)) k8
lemma By:H 30064887552 G 5:=Y (M':=54093) (A':=G) [(0,3),(3,2),(2,12),(12,34),(0,6),(6,33),(3,32),(2,16),(0,10)] (a2 (b2 l8)) j6
lemma z9:H 419532825 (B 4094) 5:=b3 lO a1 nU
lemma qD:H 22548664341 (B 3839) 5:=Y (M':=419532825) (A':=(B 4094)) [(28,34),(4,32),(16,30),(16,24),(14,0),(4,27),(2,3),(0,15)] (a3 (a9 q4)) z9
lemma Bz:H 1863687 G 5:=Y (M':=54093) (A':=G) [(3,0),(0,20),(0,15),(0,14),(2,19),(3,18),(0,13),(3,1),(2,9),(1,8),(0,6)] (a2 (a9 q4)) j6
lemma A0:H 116508 G 4:=b3 lP (F s1 a1) nV
lemma qE:H 5058579 G 4:=Y (M':=116508) (A':=G) [(16,3),(4,22),(3,19),(4,15),(4,9),(10,18),(9,13),(4,12),(4,2),(3,1),(2,0),(1,14),(0,8)] (a3 (a7 q4)) A0
lemma x1:H 6123543 G 6:=b3 lQ (F Bz (F qE a1)) nW
lemma qF:H 13958697805 G 6:=Y (M':=6123543) (A':=G) [(22,33),(4,32),(16,30),(16,9),(15,18),(4,8),(9,19),(8,1),(4,13),(4,6),(1,20),(1,3),(0,14)] (a2 (a7 q4)) x1
lemma qG:H 30064887580 G 6:=Y (M':=6123543) (A':=G) [(14,34),(20,33),(2,32),(2,12),(15,18),(14,0),(12,9),(10,13),(9,19),(2,16),(0,22),(2,4),(1,8),(0,3)] (a3 (a8 q4)) x1
lemma Zl:O 31138633565 (B 3835) 9 []:=d8 Zw (F Bv a1) Wo
lemma Zm:O 31138633565 (B 3838) 9 [258048]:=d8 Zx (F pV a1) Wp
lemma Zn:O 31138633565 (B 3807) 9 [63,258048]:=d8 Zy (F z8 a1) Wq
lemma Zo:O 31138633565 (B 2815) 9 [67645734912,63,258048]:=d8 Zz (F pW a1) Wr
lemma Zp:O 31138633565 (B 3327) 9 [17452565520,67645734912,63,258048]:=d8 aA (F pY a1) Ws
lemma Zq:O 31138633565 (B 3775) 9 [8726282760,17452565520,67645734912,63,258048]:=d8 aB (F pZ a1) Wt
lemma Zr:O 31138633565 (B 3837) 9 [1090785345,8726282760,17452565520,67645734912,63,258048]:=d8 aC (F Bx a1) Wu
lemma Zs:O 31138633565 (B 3839) 9 [4032,1090785345,8726282760,17452565520,67645734912,63,258048]:=d8 aD (F (b8 3839 (b7 j6)) (F qC (F (b8 3839 (b7 By)) (F qD (F Bu (F (b8 3839 (b7 qF)) (F (b8 3839 (b7 qG)) a1))))))) Wv
lemma Zt:O 31138633565 (B 3839) 9 [1090785345,8726282760,17452565520,67645734912,63,258048]:=e0 4032 (a2 (a8 q4)) Zr Zs
lemma Zu:O 31138633565 (B 3839) 9 [8726282760,17452565520,67645734912,63,258048]:=e0 1090785345 (a3 (b2 q4)) Zq Zt
lemma Oc:O 31138633565 (B 3839) 9 [17452565520,67645734912,63,258048]:=e0 8726282760 (a2 (b2 q4)) Zp Zu
lemma Od:O 31138633565 (B 3839) 9 [67645734912,63,258048]:=e0 17452565520 (a3 (a9 q5)) Zo Oc
lemma Oe:O 31138633565 (B 3839) 9 [63,258048]:=e0 67645734912 (a2 (a9 q5)) Zn Od
lemma Of:O 31138633565 (B 3839) 9 [258048]:=e0 63 (a3 (a7 q5)) Zm Oe
lemma Og:O 31138633565 (B 3839) 9 []:=e0 258048 (a2 (a7 q5)) Zl Of
lemma C1:H 31138633565 (B 3839) 9:=t1 Og
lemma F8:H 28998219456 (B 1919) 9:=Y (M':=31138633565) (A':=(B 3839)) [(31,32),(4,2),(3,0),(2,22),(2,14),(0,21),(0,8),(4,19),(3,18),(2,13),(0,7)] (a3 (a8 q5)) C1
lemma qH:H 39738298405 (B 1887) 7:=Y (M':=27924211328) (A':=(B 1911)) [(19,35),(32,21),(30,22),(22,31),(22,23),(21,20),(20,33),(19,18),(18,34),(13,17),(14,15),(13,12),(12,16),(5,0),(5,7),(2,9),(0,10)] (a2 (a8 q5)) G2
lemma qI:H 20406154432 (B 1917) 8:=Y (M':=453095451) (A':=(B 1918)) [(4,16),(28,34),(16,31),(4,30),(16,22),(22,27),(4,3),(4,15),(16,24),(15,19),(3,25),(0,13),(4,18),(3,10),(1,7),(0,6)] (a3 (b2 q5)) Bw
lemma F9:H 22548579669 (B 4093) 5:=Y (M':=87381) (A':=(B 4093)) [(14,16),(16,34),(14,32),(12,30),(8,10),(2,4)] (a2 (b2 q5)) t0
lemma qJ:H 26843547225 G 4:=Y (M':=116508) (A':=G) [(15,3),(3,34),(15,33),(9,30),(9,14),(9,2),(6,8),(3,16),(3,4),(2,0),(0,10)] (a3 (a9 q6)) A0
lemma qK:H 31138514781 (B 4093) 6:=b3 lR (F F9 (F (b8 4093 (b7 qJ)) a1)) nX
lemma qL:H 28998108864 (B 4093) 6:=Y (M':=31138514781) (A':=(B 4093)) [(31,32),(4,3),(3,2),(2,0),(0,22),(0,8),(4,21),(3,19),(2,18),(0,7)] (a2 (a9 q6)) qK
lemma qM:H 469876736 G 3:=Y (M':=28679) (A':=G) [(14,13),(14,2),(14,1),(13,28),(12,27),(2,26),(1,16),(0,15)] (a3 (a7 q6)) s0
lemma C2:H 30534647808 (B 3823) 6:=b3 lS (F (b8 3823 (b7 qM)) a1) nY
lemma qN:H 2929344 (B 1917) 6:=Y (M':=30534647808) (A':=(B 3823)) [(21,19),(19,18),(12,9),(21,33),(19,32),(18,34),(12,7),(13,6),(13,14),(12,16),(9,27),(7,26),(6,28)] (a2 (a7 q6)) C2
lemma qO:H 27917395584 (B 1917) 6:=Y (M':=30534647808) (A':=(B 3823)) [(31,32),(13,10),(13,9),(13,7),(13,14),(10,28),(9,27),(7,26)] (a3 (a8 q6)) C2
lemma C3:H 28998219456 (B 1917) 10:=b3 lT (F qI (F (a6 (a2 (a8 q6)) qL) (F qN (F qO a1)))) nZ
lemma qP:H 62159818809 (B 1903) 10:=Y (M':=28998219456) (A':=(B 1917)) [(9,35),(9,21),(9,7),(21,13),(13,31),(13,19),(9,29),(21,28),(19,27),(13,24),(13,10),(15,34),(13,17),(9,22),(10,5),(9,4),(7,3),(5,0),(5,6),(4,12),(3,30),(0,18)] (a3 (b2 q6)) C3
lemma qQ:H 28360417280 (B 1911) 7:=Y (M':=27924211328) (A':=(B 1911)) [(10,28),(9,27),(7,25)] (a2 (b2 q6)) G2
lemma qR:H 835129393 (B 1911) 8:=Y (M':=187478027) (A':=(B 1911)) [(13,29),(15,28),(19,21),(21,23),(19,22),(15,25),(13,27),(15,17),(13,16),(12,24),(1,3),(3,5),(1,4)] (a3 (a9 q7)) z7
lemma qS:H 187478720 (B 1911) 8:=Y (M':=187478027) (A':=(B 1911)) [(3,9),(1,7),(0,6)] (a2 (a9 q7)) z7
lemma qT:H 7190208 (B 1915) 8:=Y (M':=120669) (A':=(B 3835)) [(4,2),(3,0),(2,22),(2,14),(0,21),(0,8),(4,19),(3,18),(2,13),(0,7)] (a3 (a7 q7)) Bv
lemma qU:H 117469191 (B 4094) 5:=b3 lU (F (b8 4094 (b7 s0)) a1) oA
lemma G0:H 251719695 (B 1918) 8:=b3 lV (F (a6 (a2 (a7 l8)) k8) (F (a6 (a2 (a7 q7)) qU) a1)) oB
lemma qV:H 112347 (B 1915) 8:=Y (M':=251719695) (A':=(B 1918)) [(16,9),(16,7),(16,3),(10,0),(7,1),(9,2),(10,15),(9,12),(7,13),(6,14),(2,27),(3,24),(2,4),(1,25),(0,26)] (a3 (a8 q7)) G0
lemma Ca:H 108186 (B 4093) 5:=Y (M':=184594443) (A':=(B 4094)) [(16,10),(10,9),(16,12),(12,7),(10,0),(9,3),(7,1),(0,24),(3,27),(1,25),(0,4)] (a2 (a8 q7)) k8
lemma qW:H 6923930 (B 4093) 6:=b3 lW (F Ca a1) oC
lemma qX:H 6923930 (B 4091) 6:=Y (M':=6923930) (A':=(B 4093)) [(21,22),(10,15),(9,16),(7,13),(3,4)] (a3 (b2 q7)) qW
lemma Cb:H 116508 (B 4093) 5:=Y (M':=7516221447) (A':=(B 4094)) [(16,10),(16,12),(15,14),(14,13),(13,9),(12,8),(10,0),(9,2),(8,1),(1,30),(0,32),(2,31),(1,4),(0,3)] (a2 (b2 q7)) u3
lemma qY:H 124830 (B 4093) 6:=b3 lX (F Cb (F Ca a1)) oD
lemma qZ:H 5059795 (B 3967) 6:=Y (M':=124830) (A':=(B 4093)) [(3,9),(9,15),(3,4),(15,22),(4,19),(3,10),(10,16),(10,1),(9,18),(1,12),(3,13),(4,2),(3,6),(2,0),(1,8),(0,14)] (a3 (a9 q8)) qY
lemma rA:H 2929344 (B 4091) 6:=Y (M':=20719861779) (A':=(B 4094)) [(21,18),(21,30),(19,31),(18,34),(15,0),(13,1),(12,4),(4,24),(1,25),(0,28),(4,9),(1,7),(0,6)] (a2 (a9 q8)) x0
lemma G1:H 2928651 (B 4091) 6:=Y (M':=20719861779) (A':=(B 4094)) [(21,18),(21,30),(19,31),(18,34),(15,0),(13,1),(12,4),(4,3),(3,24),(1,25),(0,28)] (a3 (a7 q8)) x0
lemma Cc:H 7190235 (B 1915) 10:=b3 lY (F qT (F qV (F (a6 (a2 (a7 q8)) qX) (F (a6 (a3 (a8 q8)) qZ) (F (a6 (a2 (a8 q8)) rA) (F (a6 (a3 (b2 q8)) G1) a1)))))) oE
lemma Cd:H 28998219483 (B 1917) 11:=b3 lZ (F C3 a1) oF
lemma rB:H 63366479611 (B 1917) 11:=b3 mA (F Cd a1) oG
lemma Ce:H 419534400 G 5:=Y (M':=104025) (A':=G) [(0,4),(12,16),(6,10),(4,28),(3,27),(0,24)] (a2 (b2 q8)) g7
lemma rC:H 419432025 G 4:=Y (M':=116508) (A':=G) [(15,3),(3,28),(15,27),(9,24),(9,14),(9,2),(6,8),(3,16),(3,4),(2,0),(0,10)] (a3 (a9 n0)) A0
lemma C4:H 419534425 (B 4093) 7:=b3 mB (F (b8 4093 (b7 Ce)) (F (b8 4093 (b7 g7)) (F (b8 4093 (b7 rC)) a1))) oH
lemma rD:H 22900985877 (B 4079) 7:=Y (M':=419534425) (A':=(B 4093)) [(28,27),(28,10),(27,34),(24,6),(24,9),(6,32),(6,0),(10,30),(9,26),(6,14),(4,16),(3,2),(2,12),(0,15)] (a2 (a9 n0)) C4
lemma rE:H 486658077 (B 3839) 7:=Y (M':=419534425) (A':=(B 4093)) [(16,24),(10,26),(6,14),(6,2),(4,27),(2,9),(0,15)] (a3 (a7 n0)) C4
lemma rF:H 22900899861 G 5:=Y (M':=104025) (A':=G) [(0,4),(4,3),(6,10),(6,9),(3,34),(0,32),(4,30),(10,28),(9,26),(6,24),(4,12),(3,2),(2,16),(0,15)] (a2 (a7 n0)) g7
lemma rG:H 469876764 (B 4079) 5:=Y (M':=7516221447) (A':=(B 4094)) [(28,0),(27,2),(26,1),(12,14),(14,13),(13,16),(12,15),(1,30),(0,32),(2,31),(1,4),(0,3)] (a3 (a8 n0)) u3
lemma rH:H 352407573 G 5:=Y (M':=104025) (A':=G) [(10,6),(6,28),(6,0),(10,26),(9,24),(6,14),(4,16),(3,2),(2,12),(0,15)] (a2 (a8 n0)) g7
lemma rI:H 14176747533 (B 3823) 5:=b3 mC a1 oI
lemma rJ:H 218157069 G 5:=Y (M':=104025) (A':=G) [(4,3),(3,27),(0,10),(4,9),(10,26),(9,24),(6,14),(4,2),(3,16),(2,12),(0,15)] (a3 (b2 n0)) g7
lemma rK:H 22900985856 (B 3839) 5:=Y (M':=7516221447) (A':=(B 4094)) [(14,2),(2,34),(14,32),(2,1),(1,31),(14,12),(14,0),(13,28),(12,30),(2,26),(1,24),(0,16)] (a2 (b2 n0)) u3
lemma Y7:H 31625170973 (B 3823) 9:=b3 bI (F (a6 (a3 (a9 n1)) rD) (F (a6 (a2 (a9 n1)) rE) (F C2 (F (b8 3823 (b7 rF)) (F (a6 (a3 (a7 n1)) rG) (F (b8 3823 (b7 rH)) (F rI (F (b8 3823 (b7 rJ)) (F (a6 (a2 (a7 n1)) rK) a1))))))))) dQ
lemma gA:H 56922427445 (B 1918) 9:=Y (M':=31625170973) (A':=(B 3823)) [(2,0),(0,35),(0,3),(2,4),(0,23),(2,22),(3,20),(4,18),(23,32),(22,30),(20,33),(18,34),(14,17),(14,15),(12,16),(3,26),(4,24),(3,5),(2,27),(0,28)] (a3 (a8 n1)) Y7
lemma gB:H 120669 (B 3581) 8:=Y (M':=187478027) (A':=(B 1911)) [(16,14),(16,10),(9,8),(14,6),(16,24),(14,18),(14,0),(6,4),(10,25),(9,19),(8,1),(6,13),(4,27),(1,21),(1,3),(1,2),(0,15)] (a2 (a8 n1)) z7
lemma Y8:H 22548665664 (B 4093) 5:=Y (M':=87381) (A':=(B 4093)) [(14,12),(14,16),(16,2),(14,0),(12,4),(8,6),(6,10),(4,34),(2,32),(0,30)] (a3 (b2 n1)) t0
lemma E7:H 22548665685 (B 4093) 7:=b3 bJ (F t0 (F Y8 (F F9 a1))) dR
lemma gC:H 26843649625 (B 4093) 7:=Y (M':=419534425) (A':=(B 4093)) [(28,34),(27,33),(24,30)] (a2 (b2 n1)) C4
lemma gD:H 26843649600 G 5:=Y (M':=104025) (A':=G) [(0,4),(12,16),(6,10),(4,34),(3,33),(0,30)] (a3 (a9 n2)) g7
lemma gE:H 13958697792 (B 4093) 5:=Y (M':=7516221447) (A':=(B 4094)) [(32,31),(31,33),(14,13),(13,15),(2,9),(1,8),(0,6)] (a2 (a9 n2)) u3
lemma Mx:O 31138633565 (B 3581) 9 []:=d8 Ta (F gB a1) Lk
lemma My:O 31138633565 (B 3837) 9 [8726282760]:=d8 Tb (F Bx a1) Ll
lemma Mz:O 31138633565 (B 4093) 9 [4363141380,8726282760]:=d8 Tc (F E7 (F gC (F (b8 4093 (b7 g7)) (F (b8 4093 (b7 gD)) (F F9 (F t0 (F Y8 (F gE (F Cb (F (b8 4093 (b7 By)) (F (b8 4093 (b7 j6)) a1))))))))))) Lm
lemma Na:O 31138633565 (B 4093) 9 [8726282760]:=e0 4363141380 (a3 (a7 n2)) My Mz
lemma Nb:O 31138633565 (B 4093) 9 []:=e0 8726282760 (a2 (a7 n2)) Mx Na
lemma r5:H 31138633565 (B 4093) 9:=t1 Nb
lemma y7:H 460173339 (B 3967) 9:=Y (M':=31138633565) (A':=(B 4093)) [(27,25),(28,34),(27,4),(25,10),(24,16),(10,33),(10,3),(3,15),(16,30),(15,0),(0,22),(10,21),(9,19),(3,18),(6,13),(4,32),(3,2),(2,1),(1,8),(0,14)] (a3 (a8 n2)) r5
lemma gF:H 62159818809 (B 1919) 9:=Y (M':=31138633565) (A':=(B 4093)) [(9,35),(8,14),(9,32),(8,2),(2,10),(15,34),(14,29),(10,28),(9,27),(8,24),(2,17),(2,6),(4,12),(3,30),(2,5)] (a2 (a8 n2)) r5
lemma gG:H 323747859 (B 1918) 6:=Y (M':=30534647808) (A':=(B 3823)) [(24,22),(25,15),(24,19),(15,18),(25,14),(24,16),(22,33),(19,32),(18,34),(16,4),(15,1),(14,0),(4,27),(1,26),(0,28)] (a3 (b2 n2)) C2
lemma gH:H 20724842515 (B 1918) 8:=b3 bK (F gG (F (a6 (a2 (b2 n2)) x0) (F (b8 1918 (b7 z6)) a1))) dS
lemma gI:H 25087967255 (B 1918) 9:=b3 bL (F gH a1) dT
lemma gJ:H 251720655 (B 1918) 9:=b3 bM (F G0 a1) dU
lemma gK:H 385970199 (B 1918) 8:=Y (M':=251719695) (A':=(B 1918)) [(15,28),(15,27),(15,16),(14,26),(13,25),(12,24),(3,4)] (a3 (a9 n3)) G0
lemma gL:H 385971671 (B 1918) 9:=b3 bN (F gK a1) dV
lemma gM:H 889412981 (B 1918) 9:=Y (M':=385971671) (A':=(B 1918)) [(25,29),(13,17),(7,11),(1,5)] (a2 (a9 n3)) gL
lemma gN:H 23622321558 (B 3967) 5:=Y (M':=184594443) (A':=(B 4094)) [(15,27),(27,34),(15,32),(3,31),(15,10),(10,8),(3,7),(10,13),(8,25),(7,1),(3,12),(3,4),(1,24),(1,0),(0,2)] (a3 (a7 n3)) k8
lemma Y9:H 27917289114 (B 3967) 5:=Y (M':=7516221447) (A':=(B 4094)) [(14,32),(32,34),(14,2),(2,33),(14,10),(10,9),(2,7),(10,13),(9,31),(7,1),(2,12),(1,30),(2,4),(1,0),(0,3)] (a2 (a7 n3)) u3
lemma gO:H 32212256670 (B 1918) 7:=b3 bO (F (a6 (a3 (a8 n3)) gN) (F (a6 (a2 (a8 n3)) Y9) a1)) dW
lemma gP:H 5059776 (B 4093) 5:=Y (M':=87381) (A':=(B 4093)) [(4,2),(4,0),(2,22),(2,14),(0,19),(0,8),(4,18),(2,13),(0,7)] (a3 (b2 n3)) t0
lemma gQ:H 5059795 (B 4093) 7:=b3 bP (F gP a1) dX
lemma gR:H 124830 (B 3967) 7:=Y (M':=5059795) (A':=(B 4093)) [(15,14),(14,9),(15,19),(15,13),(14,1),(13,7),(9,8),(1,18),(9,12),(8,0),(7,6),(6,3),(0,22),(3,16),(0,4),(1,10),(0,2)] (a2 (b2 n3)) gQ
lemma Z0:H 27917393946 G 5:=Y (M':=104025) (A':=G) [(15,16),(16,12),(16,9),(15,10),(12,34),(10,33),(9,31),(6,13),(3,4),(0,1)] (a3 (a9 n4)) g7
lemma Z1:H 23622410262 G 5:=Y (M':=104025) (A':=G) [(16,12),(16,9),(15,34),(9,10),(12,32),(10,31),(9,14),(6,13),(3,2),(2,4),(0,1)] (a2 (a9 n4)) g7
lemma Z2:H 108186 (B 3967) 5:=Y (M':=87381) (A':=(B 4093)) [(14,15),(8,13),(8,12),(8,9),(6,7),(2,16),(2,3),(0,10),(0,1)] (a3 (a7 n4)) t0
lemma gS:H 32212379550 (B 1918) 9:=b3 bQ (F gO (F (a6 (a2 (a7 n4)) gR) (F (b8 1918 (b7 Z0)) (F (b8 1918 (b7 Z1)) (F (a6 (a3 (a8 n4)) Z2) a1))))) dY
lemma gT:H 32715694110 (B 1918) 9:=Y (M':=32212379550) (A':=(B 1918)) [(10,28),(9,27),(8,26),(7,25)] (a2 (a8 n4)) gS
lemma gU:H 29451204288 (B 1917) 11:=Y (M':=28998219483) (A':=(B 1917)) [(0,4),(22,30),(21,33),(19,31),(18,34),(12,16),(6,10),(4,28),(3,27),(1,25),(0,24)] (a3 (b2 n4)) Cd
lemma gV:H 20719939603 (B 1887) 8:=Y (M':=187478027) (A':=(B 1911)) [(19,21),(18,0),(0,34),(0,3),(21,31),(19,30),(18,28),(0,24),(0,16),(1,25),(3,27),(3,12),(3,4),(1,13),(0,15)] (a2 (b2 n4)) z7
lemma gW:H 20406153216 (B 1887) 7:=Y (M':=22548664341) (A':=(B 3807)) [(31,32),(4,2),(2,0),(0,22),(0,14),(4,19),(2,18),(0,13)] (a3 (a9 n5)) z8
lemma Z3:H 20724920339 (B 1887) 10:=b3 bR (F gV (F Bq (F gW a1))) dZ
lemma gX:H 29444124699 (B 1903) 10:=Y (M':=28998219456) (A':=(B 1917)) [(9,21),(21,31),(7,19),(13,28),(21,27),(19,25),(7,24),(15,34),(13,10),(10,22),(10,4),(9,3),(7,1),(1,0),(4,12),(3,30),(1,6),(0,18)] (a2 (a9 n5)) C3
lemma gY:H 20724920339 (B 1911) 10:=Y (M':=20724920339) (A':=(B 1887)) [(22,30),(19,31),(18,34),(12,16),(4,24),(1,25),(0,28)] (a3 (a7 n5)) Z3
lemma gZ:H 460173339 (B 1918) 10:=Y (M':=28998219456) (A':=(B 1917)) [(28,34),(27,22),(25,10),(24,16),(22,33),(16,30),(15,18),(10,4),(9,3),(6,0),(4,31),(3,19),(1,7),(0,13)] (a2 (a7 n5)) C3
lemma hB:H 29444124699 (B 1919) 9:=Y (M':=31138633565) (A':=(B 4093)) [(31,9),(9,32),(9,8),(8,2),(15,34),(14,28),(2,10),(10,27),(9,25),(8,24),(2,13),(4,12),(3,30),(2,1),(1,6)] (a3 (a8 n5)) r5
lemma Z4:H 20724842496 G 5:=Y (M':=104025) (A':=G) [(0,4),(4,3),(6,10),(6,9),(4,12),(3,16),(0,15),(16,34),(15,31),(12,30),(10,28),(9,25),(6,24),(4,22),(3,19),(0,18)] (a2 (a8 n5)) g7
lemma E8:H 20719861779 G 5:=Y (M':=54093) (A':=G) [(6,9),(0,34),(2,31),(3,30),(9,28),(8,25),(6,24),(3,12),(3,4),(2,1),(1,14),(0,15)] (a3 (b2 n5)) j6
lemma E9:H 20724842515 G 7:=b3 bS (F Z4 (F F6 (F E8 (F z6 a1)))) eA
lemma hC:H 9850917 G 5:=Y (M':=54093) (A':=G) [(2,3),(3,0),(0,14),(14,23),(14,15),(2,20),(3,18),(0,17),(3,8),(3,5),(2,9),(0,6)] (a2 (b2 n5)) j6
lemma hE:H 37449 G 3:=Y (M':=53261) (A':=G) [(0,9),(9,3),(3,15),(3,2),(2,6),(0,14)] (a3 (a9 B4)) k9
lemma F0:H 45771 G 4:=b3 bT (F hE a1) eB
lemma hG:H 9318435 G 4:=Y (M':=45771) (A':=G) [(9,3),(3,15),(15,23),(9,19),(3,18),(6,17),(3,7),(3,5),(0,13)] (a2 (a9 B4)) F0
lemma Z5:H 10383399 (B 4094) 6:=b3 bU (F (b8 4094 (b7 hC)) (F (b8 4094 (b7 Bz)) (F (b8 4094 (b7 hG)) a1))) eC
lemma hH:H 2929355 (B 3967) 6:=Y (M':=10383399) (A':=(B 4094)) [(21,20),(20,15),(15,14),(14,9),(15,18),(14,7),(9,23),(7,5),(5,17),(5,6),(2,19),(2,3),(0,13)] (a3 (a7 B4)) Z5
lemma Nc:O 29451204315 (B 1917) 12 []:=d8 Td (F gU a1) Ln
lemma Nd:O 29451204315 (B 1887) 12 [4032]:=d8 Te (F Z3 a1) Lo
lemma Nf:O 29451204315 (B 1903) 12 [67645734912,4032]:=d8 Tf (F gX a1) Lp
lemma Ng:O 29451204315 (B 1911) 12 [1056964608,67645734912,4032]:=d8 Tg (F gY a1) Lq
lemma Nh:O 29451204315 (B 1918) 12 [16515072,1056964608,67645734912,4032]:=d8 Th (F gZ a1) Lr
lemma Ni:O 29451204315 (B 1915) 12 [63,16515072,1056964608,67645734912,4032]:=d8 Ti (F Cc a1) Ls
lemma Nj:O 29451204315 (B 1919) 12 [258048,63,16515072,1056964608,67645734912,4032]:=d8 Tj (F F8 (F (a6 (a3 (a9 n6)) y7) (F hB (F (b8 1919 (b7 E9)) (F (a6 (a2 (a9 n6)) Y9) (F (b8 1919 (b7 E8)) (F (a6 (a2 (a8 B4)) hH) (F (a6 (a3 (a7 n6)) Br) (F (a6 (a2 (a7 n6)) Z2) (F (b8 1919 (b7 Z4)) (F (b8 1919 (b7 z6)) a1))))))))))) Lt
lemma Nk:O 29451204315 (B 1919) 12 [63,16515072,1056964608,67645734912,4032]:=e0 258048 (a3 (a8 n6)) Ni Nj
lemma Nl:O 29451204315 (B 1919) 12 [16515072,1056964608,67645734912,4032]:=e0 63 (a2 (a8 n6)) Nh Nk
lemma Nm:O 29451204315 (B 1919) 12 [1056964608,67645734912,4032]:=e0 16515072 (a3 (b2 n6)) Ng Nl
lemma Il:O 29451204315 (B 1919) 12 [67645734912,4032]:=e0 1056964608 (a2 (b2 n6)) Nf Nm
lemma Im:O 29451204315 (B 1919) 12 [4032]:=e0 67645734912 (a3 (a9 n7)) Nd Il
lemma In:O 29451204315 (B 1919) 12 []:=e0 4032 (a2 (a9 n7)) Nc Im
lemma hI:H 29451204315 (B 1919) 12:=t1 In
lemma y8:H 971477049 (B 2047) 9:=Y (M':=31138633565) (A':=(B 4093)) [(29,28),(29,10),(28,34),(27,4),(24,16),(10,33),(9,3),(3,15),(16,30),(15,0),(0,23),(10,22),(9,21),(3,18),(6,17),(3,8),(4,32),(3,2),(2,5),(0,14)] (a3 (a7 n7)) r5
lemma hJ:H 352322901 G 4:=Y (M':=45771) (A':=G) [(6,0),(0,28),(6,26),(12,24),(7,10),(7,1),(7,8),(6,13),(1,9),(1,4),(1,3),(1,2),(0,15)] (a2 (a7 n7)) F0
lemma y9:H 352408917 (B 4093) 7:=b3 bV (F t0 (F (b8 4093 (b7 hJ)) a1)) eD
lemma hO:H 55834791220 (B 4093) 7:=Y (M':=352408917) (A':=(B 4093)) [(2,0),(2,4),(0,35),(4,34),(2,32),(4,26),(2,24),(0,28),(4,17),(8,6),(8,10),(6,11),(0,14),(4,12),(2,16),(0,5)] (a3 (a8 n7)) y9
lemma hQ:H 3994560 (B 4093) 6:=Y (M':=10383399) (A':=(B 4094)) [(21,20),(20,23),(15,14),(14,17),(2,5),(5,9),(2,8),(1,7),(0,6)] (a2 (a8 n7)) Z5
lemma B8:H 62415 G 6:=b3 bW (F j6 (F F0 a1)) eE
lemma hU:H 1864135 G 6:=Y (M':=62415) (A':=G) [(3,15),(15,20),(9,19),(6,13),(3,18),(1,8),(0,14)] (a3 (b2 n7)) B8
lemma Z6:H 2929344 G 5:=Y (M':=54093) (A':=G) [(3,2),(3,0),(2,21),(2,14),(0,19),(0,8),(3,18),(2,13),(0,7)] (a2 (b2 n7)) j6
lemma hV:H 3461952 G 5:=Y (M':=54093) (A':=G) [(3,21),(2,20),(0,18)] (a3 (a9 n8)) j6
lemma Z7:H 3994575 (B 4093) 8:=b3 bX (F hQ (F (b8 4093 (b7 B8)) (F (b8 4093 (b7 hU)) (F (b8 4093 (b7 Z6)) (F (b8 4093 (b7 hV)) a1))))) eF
lemma hW:H 11983725 (B 4093) 8:=Y (M':=3994575) (A':=(B 4093)) [(19,23),(13,17),(7,11),(1,5)] (a2 (a9 n8)) Z7
lemma hX:H 52626398272 (B 4093) 7:=Y (M':=22548665685) (A':=(B 4093)) [(16,35),(14,4),(4,2),(4,0),(2,34),(16,32),(14,23),(12,30),(0,10),(10,8),(8,22),(4,18),(2,17),(0,11)] (a3 (a7 n8)) E7
lemma hY:H 52626197617 (B 4093) 7:=Y (M':=352408917) (A':=(B 4093)) [(4,2),(2,35),(0,34),(4,30),(12,14),(16,23),(14,22),(12,18),(10,6),(6,11),(6,8),(2,28),(4,24),(2,5),(0,26)] (a2 (a7 n8)) y9
lemma hZ:H 323826880 (B 4093) 7:=Y (M':=352408917) (A':=(B 4093)) [(25,26),(4,2),(4,0),(2,22),(2,14),(0,19),(0,8),(4,18),(2,13),(0,7)] (a3 (a8 n8)) y9
lemma Z8:H 323826899 (B 4093) 8:=b3 bY (F hZ a1) eG
lemma iA:H 835132529 (B 4093) 8:=Y (M':=323826899) (A':=(B 4093)) [(25,29),(19,23),(13,17),(7,11),(1,5)] (a2 (a8 n8)) Z8
lemma iB:H 60129775104 G 5:=Y (M':=54093) (A':=G) [(2,0),(2,3),(0,14),(3,12),(14,35),(12,34),(2,8),(0,6),(8,33),(6,17),(3,16),(2,11),(0,10)] (a3 (b2 n8)) j6
lemma iC:H 352407573 (B 4094) 6:=Y (M':=218157069) (A':=(B 4094)) [(15,28),(15,27),(15,16),(14,26),(12,24),(3,4)] (a2 (b2 n8)) m3
lemma m0:H 486658077 (B 4094) 8:=b3 bZ (F iC (F m3 (F z9 (F (b8 4094 (b7 k9)) a1)))) eH
lemma B9:H 24696156183 (B 4063) 8:=Y (M':=486658077) (A':=(B 4094)) [(0,2),(2,3),(3,34),(4,32),(0,31),(2,30),(2,24),(0,13),(3,28),(13,26),(4,27),(4,12),(3,1),(2,16),(1,14),(0,15)] (a3 (a9 n9)) m0
lemma iD:H 20724920320 (B 4079) 7:=Y (M':=419534425) (A':=(B 4093)) [(28,27),(28,10),(27,34),(24,6),(24,9),(6,16),(16,12),(12,15),(16,4),(15,31),(12,3),(10,30),(9,25),(6,22),(4,19),(3,18),(0,13)] (a2 (a9 n9)) C4
lemma Z9:H 323747859 (B 4079) 6:=Y (M':=20719861779) (A':=(B 4094)) [(22,18),(22,30),(19,31),(18,34),(4,24),(1,25),(0,28)] (a3 (a7 n9)) x0
lemma iE:H 318844947 (B 4079) 5:=Y (M':=184594443) (A':=(B 4094)) [(0,28),(0,3),(0,24),(0,16),(1,25),(3,27),(3,12),(3,4),(1,13),(0,15)] (a2 (a7 n9)) k8
lemma z3:H 20724920339 (B 4079) 9:=b3 cA (F iD (F Z9 (F iE (F (b8 4079 (b7 E8)) a1)))) eI
lemma w6:H 460173312 (B 4087) 8:=Y (M':=486658077) (A':=(B 4094)) [(25,26),(4,3),(3,2),(2,0),(0,22),(0,14),(4,21),(3,19),(2,18),(0,13)] (a3 (a8 n9)) m0
lemma iF:H 419534400 (B 4091) 6:=Y (M':=218157069) (A':=(B 4094)) [(26,28),(24,27),(2,16),(2,3),(3,14),(2,12),(0,15),(3,10),(2,9),(0,6)] (a2 (a8 n9)) m3
lemma iG:H 104025 (B 4091) 6:=Y (M':=218157069) (A':=(B 4094)) [(16,9),(16,3),(10,0),(9,2),(10,15),(9,12),(6,14),(2,27),(3,24),(2,4),(0,26)] (a3 (b2 n9)) m3
lemma iH:H 419532825 (B 4091) 5:=Y (M':=419532825) (A':=(B 4094)) [(24,27),(4,16),(3,12),(0,15)] (a2 (b2 n9)) z9
lemma u0:H 419534425 (B 4091) 8:=b3 cB (F iF (F iG (F iH a1))) eJ
lemma F1:H 24696156183 (B 3071) 8:=Y (M':=419534425) (A':=(B 4091)) [(15,9),(15,3),(9,34),(27,32),(3,31),(15,30),(9,28),(9,10),(10,14),(9,13),(3,2),(4,12),(3,1),(2,24),(1,6)] (a3 (a9 o1)) u0
lemma iI:H 22554169344 (B 3831) 6:=b3 cC a1 eK
lemma iJ:H 26843648025 (B 3551) 6:=Y (M':=22554169344) (A':=(B 3831)) [(18,20),(18,33),(20,22),(22,15),(20,4),(18,3),(15,14),(14,0),(12,16),(4,30),(3,32),(0,34)] (a2 (a9 o1)) iI
lemma iK:H 27917393946 (B 4063) 6:=Y (M':=218157069) (A':=(B 4094)) [(0,3),(3,34),(0,33),(2,31),(12,16),(12,14),(12,13),(2,24),(3,27),(2,4),(0,26),(0,1)] (a3 (a7 o1)) m3
lemma Aa:H 28991139867 (B 3551) 8:=b3 cD (F iJ (F (a6 (a2 (a7 o1)) iK) a1)) eL
lemma F2:H 419534425 (B 3583) 8:=Y (M':=486658077) (A':=(B 4094)) [(16,24),(10,26),(9,2),(2,14),(4,27),(2,6),(0,15)] (a3 (a8 o1)) m0
lemma iL:H 67645997055 (B 3839) 11:=b3 cE (F C1 a1) eM
lemma iM:H 31146235712 (B 3839) 9:=Y (M':=31138633565) (A':=(B 3839)) [(4,22),(3,21),(2,20),(0,18)] (a2 (a8 o1)) C1
lemma w7:H 67662512127 (B 3839) 12:=b3 cF (F iL (F iM a1)) eN
lemma iN:H 20406154432 (B 4093) 7:=Y (M':=22548665685) (A':=(B 4093)) [(31,32),(4,2),(4,0),(2,22),(2,14),(0,19),(0,8),(4,18),(2,13),(0,7)] (a3 (b2 o1)) E7
lemma iO:H 23622411670 (B 4093) 7:=Y (M':=352408917) (A':=(B 4093)) [(0,34),(4,32),(2,31),(2,24),(0,28),(4,26),(4,13),(6,10),(6,8),(6,7),(4,12),(2,16),(0,14),(0,1)] (a2 (b2 o1)) y9
lemma iP:H 20406076627 (B 4093) 7:=Y (M':=352408917) (A':=(B 4093)) [(0,4),(4,2),(2,34),(0,31),(4,30),(12,16),(12,14),(16,22),(14,19),(12,18),(6,7),(7,10),(6,8),(4,24),(2,1),(1,28),(0,26)] (a3 (a9 o3)) y9
lemma Ab:H 486658077 (B 4031) 8:=Y (M':=419534425) (A':=(B 4091)) [(16,24),(10,26),(6,14),(6,2),(4,27),(2,9),(0,15)] (a2 (a9 o3)) u0
lemma iQ:H 117440519 G 3:=Y (M':=28679) (A':=G) [(14,26),(13,25),(12,24)] (a3 (a7 o3)) s0
lemma iR:H 7633633287 (B 1663) 7:=b3 cG (F (b8 1663 (b7 iQ)) a1) eO
lemma iS:H 425985600 (B 4077) 7:=Y (M':=7633633287) (A':=(B 1663)) [(28,27),(28,22),(28,26),(27,32),(26,21),(22,18),(22,2),(22,24),(21,30),(18,0),(2,25),(0,31),(0,1),(2,10),(1,9),(0,6)] (a2 (a7 o3)) iR
lemma iT:H 426086400 (B 3567) 7:=Y (M':=22548664341) (A':=(B 3807)) [(28,34),(27,32),(24,30),(4,2),(2,0),(0,14),(14,22),(4,21),(2,18),(0,15)] (a3 (a8 o3)) z8
lemma iU:H 26843648025 (B 3582) 7:=Y (M':=22548664341) (A':=(B 3807)) [(2,33),(14,15),(12,16),(4,30),(2,32),(2,3),(0,34)] (a2 (a8 o3)) z8
lemma iV:H 20724920339 (B 4094) 9:=Y (M':=20724920339) (A':=(B 4079)) [(22,30),(19,31),(18,34),(12,16),(4,24),(1,25),(0,28)] (a3 (b2 o3)) z3
lemma iW:H 28998219456 (B 4093) 9:=Y (M':=31138633565) (A':=(B 4093)) [(31,32),(4,2),(3,0),(2,22),(2,14),(0,21),(0,8),(4,19),(3,18),(2,13),(0,7)] (a2 (b2 o3)) r5
lemma iX:H 20406153235 (B 4063) 8:=Y (M':=419534425) (A':=(B 4091)) [(15,34),(16,31),(12,30),(15,3),(3,4),(4,0),(16,27),(15,22),(0,28),(12,24),(3,19),(4,18),(0,13),(4,9),(3,1),(1,10),(0,6)] (a3 (a9 o5)) u0
lemma Ac:H 112347 G 6:=b3 cH (F g7 a1) eP
lemma iY:H 20406076627 G 6:=Y (M':=112347) (A':=G) [(15,3),(3,9),(9,16),(9,4),(3,10),(16,34),(15,31),(10,30),(4,22),(10,13),(9,19),(1,7),(4,12),(3,18),(1,0),(0,6)] (a2 (a9 o5)) Ac
lemma iZ:H 20724843712 G 6:=Y (M':=112347) (A':=G) [(10,4),(4,16),(4,6),(10,0),(4,12),(10,9),(10,3),(0,15),(16,34),(15,31),(6,30),(12,28),(10,7),(9,25),(7,1),(6,13),(4,24),(3,22),(1,19),(0,18)] (a3 (a7 o5)) Ac
lemma jA:H 323749075 G 6:=Y (M':=62415) (A':=G) [(0,6),(6,12),(12,3),(3,15),(15,28),(0,25),(6,24),(12,22),(3,1),(9,19),(1,18),(6,13),(3,10),(2,4),(1,8),(0,14)] (a2 (a7 o5)) B8
lemma jB:H 20719862995 G 6:=Y (M':=62415) (A':=G) [(9,14),(9,8),(8,2),(15,34),(14,31),(3,30),(2,28),(3,13),(9,25),(8,24),(2,12),(3,10),(2,4),(1,6)] (a3 (a8 o5)) B8
lemma jC:H 20724843731 G 8:=b3 cI (F E9 (F iY (F iZ (F jA (F jB a1))))) eQ
lemma jD:H 27917395584 (B 4091) 6:=Y (M':=20719861779) (A':=(B 4094)) [(30,33),(16,4),(15,0),(13,1),(4,28),(1,24),(0,25),(4,10),(1,9),(0,7)] (a2 (a8 o5)) x0
lemma jE:H 26850203200 (B 3583) 8:=Y (M':=486658077) (A':=(B 4094)) [(4,16),(28,34),(16,33),(4,30),(16,22),(22,27),(4,3),(4,15),(16,24),(15,0),(0,21),(3,26),(0,14),(4,18),(3,10),(2,9),(0,6)] (a3 (b2 o5)) m0
lemma jF:H 20406153235 (B 3071) 8:=Y (M':=486658077) (A':=(B 4094)) [(0,24),(24,34),(0,31),(12,30),(24,22),(22,3),(0,27),(0,15),(12,4),(15,19),(0,18),(3,28),(12,16),(4,2),(3,13),(2,1),(1,26),(0,14)] (a2 (b2 o5)) m0
lemma jG:H 28998219456 (B 3967) 9:=Y (M':=31138633565) (A':=(B 3839)) [(31,32),(4,2),(3,0),(2,22),(2,14),(0,21),(0,8),(4,19),(3,18),(2,13),(0,7)] (a3 (a9 o8)) C1
lemma jH:H 20724920320 (B 4031) 8:=Y (M':=486658077) (A':=(B 4094)) [(28,16),(28,26),(16,34),(26,31),(4,2),(4,24),(2,0),(16,27),(0,30),(14,25),(0,15),(12,3),(4,22),(3,19),(2,18),(0,13)] (a2 (a9 o8)) m0
lemma jI:H 7518056455 G 6:=Y (M':=6123543) (A':=G) [(4,16),(22,32),(16,31),(14,18),(4,30),(2,19),(0,13)] (a3 (a7 o8)) x1
lemma jJ:H 30064885760 G 3:=Y (M':=53261) (A':=G) [(0,12),(12,34),(3,33),(2,32),(0,16)] (a2 (a7 o8)) k9
lemma F3:H 31138631709 G 5:=b3 cJ (F jJ (F k9 a1)) eR
lemma jK:H 24702185472 G 5:=Y (M':=31138631709) (A':=G) [(31,33),(31,32),(4,3),(3,2),(2,0),(0,22),(0,15),(0,14),(4,20),(3,19),(2,18),(0,13)] (a3 (a8 o8)) F3
lemma jL:H 22554169365 G 5:=Y (M':=31138631709) (A':=G) [(22,33),(3,15),(16,30),(15,20),(4,32),(3,18),(0,14)] (a2 (a8 o8)) F3
lemma Ad:H 20401172499 G 5:=Y (M':=104025) (A':=G) [(12,16),(16,3),(15,34),(3,0),(12,4),(0,31),(4,30),(3,13),(4,9),(3,1),(1,6),(0,10)] (a3 (b2 o8)) g7
lemma jM:H 1331205 G 3:=Y (M':=53261) (A':=G) [(3,15),(15,20),(3,18),(0,14)] (a2 (b2 o8)) k9
lemma Ae:H 24702185495 G 8:=b3 cK (F jI (F x1 (F z6 (F Z1 (F jK (F jL (F Ad (F jM a1)))))))) eS
lemma jN:H 29451202560 G 8:=Y (M':=24702185495) (A':=G) [(20,33),(20,0),(0,2),(2,1),(2,4),(22,30),(1,32),(20,28),(19,31),(18,34),(0,14),(14,27),(12,16),(4,25),(2,24),(1,21),(0,15)] (a3 (a9 p0)) Ae
lemma jO:H 436314138 (B 4091) 5:=Y (M':=184594443) (A':=(B 4094)) [(15,12),(12,28),(12,3),(15,0),(13,1),(12,16),(0,27),(3,24),(1,25),(0,4)] (a2 (a9 p0)) k8
lemma jP:H 426086400 (B 4091) 5:=Y (M':=419532825) (A':=(B 4094)) [(24,27),(16,4),(15,0),(12,3),(4,22),(3,21),(0,18)] (a3 (a7 p0)) z9
lemma F4:H 323825664 G 5:=Y (M':=104025) (A':=G) [(10,6),(6,16),(16,12),(12,15),(16,4),(15,28),(12,3),(10,25),(9,24),(6,22),(4,19),(3,18),(0,13)] (a2 (a7 p0)) g7
lemma jQ:H 419532825 (B 4079) 5:=Y (M':=419532825) (A':=(B 4094)) [(3,24),(0,28),(4,27),(4,12),(3,16),(0,15)] (a3 (a8 p0)) z9
lemma jR:H 436314138 (B 4079) 5:=Y (M':=184594443) (A':=(B 4094)) [(0,28),(12,16),(0,24),(3,27),(1,25),(0,4)] (a2 (a8 p0)) k8
lemma Af:H 187478016 G 5:=Y (M':=104025) (A':=G) [(4,0),(4,3),(0,16),(4,12),(3,15),(16,27),(15,10),(0,6),(12,9),(10,25),(9,24),(6,21),(4,19),(3,18),(0,13)] (a3 (b2 p0)) g7
lemma jS:H 460062747 G 6:=Y (M':=6123543) (A':=G) [(14,13),(13,12),(12,20),(12,22),(20,28),(16,27),(14,25),(13,24),(12,21),(2,4),(2,3)] (a2 (b2 p0)) x1
lemma jT:H 7188507 G 6:=Y (M':=6123543) (A':=G) [(20,21),(14,15),(2,3)] (a3 (a9 t7)) x1
lemma jU:H 426086425 G 5:=Y (M':=31138631709) (A':=G) [(27,24),(24,22),(28,34),(27,4),(24,16),(22,33),(3,15),(16,30),(15,0),(0,21),(4,32),(3,2),(2,18),(0,14)] (a2 (a9 t7)) F3
lemma Ag:H 443129856 G 4:=Y (M':=116508) (A':=G) [(15,16),(16,14),(3,2),(16,9),(15,10),(14,28),(2,8),(10,27),(9,25),(8,22),(4,21),(3,19),(2,13)] (a3 (a7 t7)) A0
lemma Nn:O 460173339 (B 4091) 8 []:=d8 Tk (F G1 (F jO (F jP (F (b8 4091 (b7 F4)) a1)))) Lu
lemma No:O 460173339 (B 4079) 8 [258048]:=d8 Tl (F Z9 (F jQ (F jR (F (b8 4079 (b7 Af)) a1)))) Lv
lemma Np:O 460173339 G 8 [1056964608,258048]:=d8 Tm (F jS (F jT (F Bs (F F6 (F jU (F Af (F F4 (F Ag a1)))))))) Lw
lemma Nq:O 460173339 G 8 [258048]:=e0 1056964608 (a2 (a7 t7)) No Np
lemma Nr:O 460173339 G 8 []:=e0 258048 (a3 (a8 t7)) Nn Nq
lemma Ah:H 460173339 G 8:=t1 Nr
lemma jV:H 29444124699 G 8:=Y (M':=460173339) (A':=G) [(18,22),(18,21),(22,34),(21,33),(19,31),(18,30),(3,24),(0,28),(1,25),(4,27),(4,12),(3,16),(1,13),(0,15)] (a2 (a8 t7)) Ah
lemma jW:H 28998217755 G 8:=Y (M':=24702185495) (A':=G) [(32,33),(20,21),(14,15),(2,3)] (a3 (b2 t7)) Ae
lemma jX:H 27917289114 G 4:=Y (M':=116508) (A':=G) [(15,3),(3,34),(15,33),(9,31),(9,14),(9,2),(7,8),(3,16),(3,4),(2,1),(1,10)] (a2 (a8 Hs)) A0
lemma Ns:O 29451204315 (B 4077) 11 []:=d8 Tn (F iS a1) Lx
lemma Nt:O 29451204315 (B 3567) 11 [4032]:=d8 To (F iT a1) Ly
lemma Nu:O 29451204315 (B 4079) 11 [8726282760,4032]:=d8 Tp (F z3 a1) Lz
lemma Nv:O 29451204315 (B 4079) 11 [4032]:=e0 8726282760 (a3 (a7 v4)) Nt Nu
lemma Nw:O 29451204315 (B 4079) 11 []:=e0 4032 (a2 (a7 v4)) Ns Nv
lemma Nx:O 29451204315 (B 3582) 11 [1056964608]:=d8 Tq (F iU a1) Ma
lemma Ny:O 29451204315 (B 4094) 11 [8726282760,1056964608]:=d8 Tr (F iV a1) Mb
lemma Nz:O 29451204315 (B 4094) 11 [1056964608]:=e0 8726282760 (a3 (a8 v4)) Nx Ny
lemma Oa:O 29451204315 (B 4093) 11 [63,1056964608]:=d8 Ts (F iW a1) Mc
lemma Ob:O 29451204315 (B 4087) 11 [4032,63,1056964608]:=d8 Tt (F w6 a1) Md
lemma Io:O 29451204315 (B 3551) 11 [16515072,4032,63,1056964608]:=d8 Kf (F Aa a1) Hu
lemma Ip:O 29451204315 (B 4063) 11 [8726282760,16515072,4032,63,1056964608]:=d8 Kg (F iX a1) Hv
lemma Iq:O 29451204315 (B 4063) 11 [16515072,4032,63,1056964608]:=e0 8726282760 (a2 (a8 v4)) Io Ip
lemma Ir:O 29451204315 (B 4091) 11 [67645734912,16515072,4032,63,1056964608]:=d8 Kh (F u0 (F G1 (F (b8 4091 (b7 jC)) (F jD a1)))) Hw
lemma Is:O 29451204315 (B 3583) 11 [258048,67645734912,16515072,4032,63,1056964608]:=d8 Ki (F jE a1) Hx
lemma It:O 29451204315 (B 3071) 11 [8726282760,258048,67645734912,16515072,4032,63,1056964608]:=d8 Kj (F jF a1) Hy
lemma Iu:O 29451204315 (B 3967) 11 [17452565520,8726282760,258048,67645734912,16515072,4032,63,1056964608]:=d8 Kk (F jG a1) Hz
lemma Iv:O 29451204315 (B 4031) 11 [2181570690,17452565520,8726282760,258048,67645734912,16515072,4032,63,1056964608]:=d8 Kl (F jH a1) Ia
lemma Iw:O 29451204315 G 11 [1090785345,2181570690,17452565520,8726282760,258048,67645734912,16515072,4032,63,1056964608]:=d8 Km (F E9 (F jN (F jV (F Ah (F jW (F Z6 (F F4 (F Ad (F Z0 (F Ag (F Ce (F jX a1)))))))))))) Ib
lemma Ix:O 29451204315 G 11 [2181570690,17452565520,8726282760,258048,67645734912,16515072,4032,63,1056964608]:=e0 1090785345 (a3 (b2 v4)) Iv Iw
lemma Iy:O 29451204315 G 11 [17452565520,8726282760,258048,67645734912,16515072,4032,63,1056964608]:=e0 2181570690 (a2 (b2 v4)) Iu Ix
lemma Iz:O 29451204315 G 11 [8726282760,258048,67645734912,16515072,4032,63,1056964608]:=e0 17452565520 (a3 (a9 p3)) It Iy
lemma Ja:O 29451204315 G 11 [258048,67645734912,16515072,4032,63,1056964608]:=e0 8726282760 (a2 (a9 p3)) Is Iz
lemma Jb:O 29451204315 G 11 [67645734912,16515072,4032,63,1056964608]:=e0 258048 (a3 (a7 p3)) Ir Ja
lemma Jc:O 29451204315 G 11 [16515072,4032,63,1056964608]:=e0 67645734912 (a2 (a7 p3)) Iq Jb
lemma Jd:O 29451204315 G 11 [4032,63,1056964608]:=e0 16515072 (a3 (a8 p3)) Ob Jc
lemma Je:O 29451204315 G 11 [63,1056964608]:=e0 4032 (a2 (a8 p3)) Oa Jd
lemma Jf:O 29451204315 G 11 [1056964608]:=e0 63 (a3 (b2 p3)) Nz Je
lemma Jg:O 29451204315 G 11 []:=e0 1056964608 (a2 (b2 p3)) Nw Jf
lemma jY:H 29451204315 G 11:=t1 Jg
lemma Xh:O 68719476735 (B 1887) 13 (B 1887):=b6 Qv (F sP (F Bq (F pM (F (a6 (a3 (a9 p4)) Bt) (F (a6 (a2 (a9 p4)) F8) (F qH a1)))))) Uk
lemma Xi:O 68719476735 (B 1903) 13 (B 1903):=b6 Qw (F qP a1) Ul
lemma Xj:O 68719476735 (B 1911) 13 (B 1911):=b6 Qx (F (a6 (a3 (a7 p4)) F8) (F qQ (F qR (F qS (F Bp a1))))) Um
lemma Xk:O 68719476735 (B 1915) 13 (B 1915):=b6 Qy (F Cc a1) Un
lemma Xl:O 68719476735 (B 1917) 13 (B 1917):=b6 Qz (F rB a1) Uo
lemma Xm:O 68719476735 (B 1918) 13 (B 1918):=b6 Ra (F gA (F (a6 (a2 (a7 p4)) y7) (F (a6 (a3 (a8 p4)) gF) (F gI (F gJ (F gM (F gT a1))))))) Up
lemma Xn:O 68719476735 (B 1919) 13 (B 1919):=b6 Rb (F hI a1) Uq
lemma Xo:O 68719476735 (B 2015) 13 (B 2015):=b6 Rc (F Bt a1) Ur
lemma Xp:O 68719476735 (B 2031) 13 (B 2031):=b6 Rd (F (a6 (a2 (a8 p4)) y8) a1) Us
lemma Xq:O 68719476735 (B 2039) 13 (B 2039):=b6 Re (F (a6 (a3 (b2 p4)) y8) a1) Ut
lemma Xr:O 68719476735 (B 2043) 13 (B 2043):=b6 Rf (F (a6 (a2 (b2 p4)) y8) a1) Uu
lemma Xs:O 68719476735 (B 2045) 13 (B 2045):=b6 Rg (F (a6 (a3 (a9 p5)) hO) (F (a6 (a2 (a9 p5)) hW) (F (a6 (a3 (a7 p5)) hX) (F (a6 (a2 (a7 p5)) hY) (F (a6 (a3 (a8 p5)) iA) (F (b8 2045 (b7 iB)) a1)))))) Uv
lemma Xt:O 68719476735 (B 2046) 13 (B 2046):=b6 Rh (F (a6 (a2 (a8 p5)) y8) a1) Uw
lemma Xu:O 68719476735 (B 2047) 13 (B 2047):=b6 Ri (F y8 a1) Ux
lemma Xv:O 68719476735 (B 3039) 13 (B 3039):=b6 Rj (F (a6 (a3 (b2 p5)) B9) a1) Uy
lemma Xw:O 68719476735 (B 3055) 13 (B 3055):=b6 Rk (F (a6 (a2 (b2 p5)) z3) a1) Uz
lemma Xx:O 68719476735 (B 3063) 13 (B 3063):=b6 Rl (F (a6 (a3 (a9 p6)) w6) a1) Va
lemma Xy:O 68719476735 (B 3067) 13 (B 3067):=b6 Rm (F (a6 (a2 (a9 p6)) F1) a1) Vb
lemma Xz:O 68719476735 (B 3069) 13 (B 3069):=b6 Rn (F (a6 (a3 (a7 p6)) r5) a1) Vc
lemma Ya:O 68719476735 (B 3070) 13 (B 3070):=b6 Ro (F (a6 (a2 (a7 p6)) F1) a1) Vd
lemma Yb:O 68719476735 (B 3071) 13 (B 3071):=b6 Rp (F F1 a1) Ve
lemma Yc:O 68719476735 (B 3551) 13 (B 3551):=b6 Rq (F Aa a1) Vf
lemma Yd:O 68719476735 (B 3567) 13 (B 3567):=b6 Rr (F (a6 (a3 (a8 p6)) F2) a1) Vg
lemma Ye:O 68719476735 (B 3575) 13 (B 3575):=b6 Rs (F (a6 (a2 (a8 p6)) w6) a1) Vh
lemma Yf:O 68719476735 (B 3579) 13 (B 3579):=b6 Rt (F (a6 (a3 (b2 p6)) u0) a1) Vi
lemma Yg:O 68719476735 (B 3581) 13 (B 3581):=b6 Ru (F (a6 (a2 (b2 p6)) F2) a1) Vj
lemma Yh:O 68719476735 (B 3582) 13 (B 3582):=b6 Rv (F (a6 (a3 (a9 p7)) m0) a1) Vk
lemma Yi:O 68719476735 (B 3583) 13 (B 3583):=b6 Rw (F F2 a1) Vl
lemma Yj:O 68719476735 (B 3807) 13 (B 3807):=b6 Rx (F (a6 (a2 (a9 p7)) w7) a1) Vm
lemma Yk:O 68719476735 (B 3823) 13 (B 3823):=b6 Ry (F Y7 a1) Vn
lemma Yl:O 68719476735 (B 3831) 13 (B 3831):=b6 Rz (F (a6 (a3 (a7 p7)) w7) a1) Vo
lemma Ym:O 68719476735 (B 3835) 13 (B 3835):=b6 Sa (F (a6 (a2 (a7 p7)) w7) a1) Vp
lemma Yn:O 68719476735 (B 3837) 13 (B 3837):=b6 Sb (F (a6 (a3 (a8 p7)) w7) a1) Vq
lemma Yo:O 68719476735 (B 3838) 13 (B 3838):=b6 Sc (F (a6 (a2 (a8 p7)) w7) a1) Vr
lemma Yp:O 68719476735 (B 3839) 13 (B 3839):=b6 Sd (F w7 a1) Vs
lemma Yq:O 68719476735 (B 3935) 13 (B 3935):=b6 Se (F (a6 (a3 (b2 p7)) B9) a1) Vt
lemma Yr:O 68719476735 (B 3951) 13 (B 3951):=b6 Sf (F (a6 (a2 (b2 p7)) z3) a1) Vu
lemma Ys:O 68719476735 (B 3959) 13 (B 3959):=b6 Sg (F (a6 (a3 (a9 p8)) w6) a1) Vv
lemma Yt:O 68719476735 (B 3963) 13 (B 3963):=b6 Sh (F (a6 (a2 (a9 p8)) y7) a1) Vw
lemma Yu:O 68719476735 (B 3965) 13 (B 3965):=b6 Si (F (a6 (a3 (a7 p8)) iN) (F (a6 (a2 (a7 p8)) iO) (F (a6 (a3 (a8 p8)) Z7) (F (a6 (a2 (a8 p8)) iP) (F (a6 (a3 (b2 p8)) Z8) a1))))) Vx
lemma Yv:O 68719476735 (B 3966) 13 (B 3966):=b6 Sj (F (a6 (a2 (b2 p8)) y7) a1) Vy
lemma Yw:O 68719476735 (B 3967) 13 (B 3967):=b6 Sk (F y7 a1) Vz
lemma Yx:O 68719476735 (B 3999) 13 (B 3999):=b6 Sl (F (a6 (a9 v5) B9) a1) Wa
lemma Yy:O 68719476735 (B 4015) 13 (B 4015):=b6 Sm (F (a6 (a3 (a7 v5)) Ab) a1) Wb
lemma Yz:O 68719476735 (B 4023) 13 (B 4023):=b6 Sn (F (a6 (a2 (a7 v5)) w6) a1) Wc
lemma Za:O 68719476735 (B 4027) 13 (B 4027):=b6 So (F (a6 (a8 v5) u0) a1) Wd
lemma Zb:O 68719476735 (B 4029) 13 (B 4029):=b6 Sp (F (a6 (a3 (b2 v5)) r5) a1) We
lemma Zc:O 68719476735 (B 4030) 13 (B 4030):=b6 Sq (F (a6 (a2 (b2 v5)) m0) a1) Wf
lemma Zd:O 68719476735 (B 4031) 13 (B 4031):=b6 Sr (F Ab a1) Wg
lemma Ze:O 68719476735 (B 4063) 13 (B 4063):=b6 Ss (F B9 a1) Wh
lemma Zf:O 68719476735 (B 4079) 13 (B 4079):=b6 Su (F z3 a1) Wi
lemma Zg:O 68719476735 (B 4087) 13 (B 4087):=b6 Sv (F w6 a1) Wj
lemma Zh:O 68719476735 (B 4091) 13 (B 4091):=b6 Sw (F u0 a1) Wk
lemma Zi:O 68719476735 (B 4093) 13 (B 4093):=b6 Sx (F r5 a1) Wl
lemma Zj:O 68719476735 (B 4094) 13 (B 4094):=b6 Sy (F m0 a1) Wm
lemma Zk:O 68719476735 (B 4095) 13 (B 4095):=b6 Sz (F jY a1) Wn
abbrev M0:List ℕ:=[1887,1903,1911,1915,1917,1918,1919,2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev Gz:List E:=V 68719476735 18086292963 [] G
abbrev Gi:List (List E):=Gz.sublists.filter (fun l=>c1 68719476735 [] l&&X 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fa:Gi.all (fun l=>M0.any (fun m=>l.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dv:G.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=by decide +kernel
theorem De {m:ℕ} (h:O 68719476735 (B m) 13 (B m)) (zs:List ℕ)
  (hk:zs.length ≤ 13) :
  ¬g5 (b5 68719476735) (d4 68719476735) 18086292963 true 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp Dv x (J2 G m x hx)
  simpa [Bool.and_eq_true,e9,and_assoc] using hp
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
theorem Fu
  (every:∀ m ∈ M0,O 68719476735 (B m) 13 (B m)):A8 68719476735 13:=by
 apply b7
 apply t1
 have chk:Z 68719476735 18086292963 50633183772 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 []=true:=by decide +kernel
 apply Dz (D1 (A:=G) chk) a1
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Fa l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact De (every m hm) zs hz hp
lemma Fp:A8 68719476735 13:=Fu (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Xh (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Xi (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Xj (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Xk (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Xl (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Xm (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Xn (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Xo (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Xp (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Xq (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Xr (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Xs (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Xt (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Xu (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Xv (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Xw (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Xx (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Xy (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Xz (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Ya (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yb (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yc (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yd (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Ye (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yf (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yg (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yh (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yi (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yj (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yk (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yl (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Ym (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yn (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yo (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yp (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yq (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yr (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Ys (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yt (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yu (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yv (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yw (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yx (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yy (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Yz (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Za (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Zb (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Zc (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Zd (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Ze (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Zf (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Zg (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Zh (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Zi (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Zj (F (P:=fun m:ℕ=>O 68719476735 (B m) 13 (B m)) Zk a1))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,E2 g)
  (hnc:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(18086292963:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,e3 d5 (F5 d5) (c8 l9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Hm i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:c8 l9 i=0
      . exact Or.inl hx0
      . by_cases hx1:c8 l9 i=d5
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Fr O6 (Nat.le_of_not_lt h))
 have hfin:c8 (y4 C.gates l9) C.output=e7:=by
  rw [← Hl,c8,Gg,List.map_map]
  congr 1;unfold l9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hnc':(C.gates.filter i2).length ≤ (if true then 1 else 0):=by
  rw [← Cv C]
  exact hnc
 have hb:=J0 (Gh C.gates hF D0.1 D0.2.1 true 12 l9 (F5 d5) hnc' O6 Uc hinv C.output hfin) hs
 rw [← D0.2.2] at hb
 exact Fp hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem aE (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hnc:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (18086292963:ℕ).testBit (6*u.val+v.val)) C):14 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124953__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hnc (by omega) hr
def E4:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[0,6]⟩,⟨.or,[4,10]⟩,⟨.or,[8,13]⟩,⟨.or,[2,9]⟩,⟨.or,[3,12]⟩,⟨.or,[5,14]⟩,⟨.or,[1,12]⟩,⟨.or,[13,18]⟩,⟨.and,[16,17]⟩,⟨.or,[15,20]⟩,⟨.and,[19,21]⟩,⟨.not,[22]⟩,⟨.or,[2,19]⟩,⟨.and,[23,24]⟩],25⟩
theorem Zv:PEqualNP.MetaComplexity.FanInTwo E4:=by
 intro g hg
 simp only [E4,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124953__k14_aux
open PEqualNP.Outside.V_meta_124953__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124953__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18086292963 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18086292963 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨E4, Zv, ?_, ?_, ?_, ?_⟩, fun C hb hrb hnc hr => aE C hb hrb hnc hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
